# L34 · `evalPolyTM` 有限状态化：重写 `phReemit` 相

**产物**：`PvsNP/EvalPolyFin.lean`（新文件，710 行，**零 sorry / 零 admit**）
**gate**：`lake env lean PvsNP/EvalPolyFin.lean` → **EXIT=0**
**commit**：`8e47091`（`reemitTM` 主体）、`be41226`（相位表 + 相位链 + 出口定理）

---

## 0. 一句话结论

L31b 判定的唯一病相 `phReemit`（= `roundMove n`，把计数 `n` 编进状态号 `10…10+n`）已经**换掉**：
新机器 `reemitTM` 固定 8 个状态，`n` 不再是机器的参数，而是**带上的数据**（模板块 `hm^n ++ [hy]`）。
`phasesOfFin` 因此不再依赖 `n`。

| 出口条目 | 状态 | 在哪 |
|---|---|---|
| 1 `reemitTM`（带内模板拷贝机，8 态，步数 + 空间账） | ✅ 成 | `reemitTM` / `reemitTM_run`（§1–7） |
| 2 `phasesOfFin`（相位表去 `n`） | ✅ 成 | `phReemitFin` / `phasesOfFin`（§8） |
| 3 `evalPolyFinTM : TM (Fin K) ΓH` | ⚠️ **未成**（`K` 已定，重标定未落笔，见 §11） | — |
| 4 `evalPolyFin_run`（出口带形与 `evalPolyTM_run` 同一条） | ✅ 成 | `evalPolyFin_run`（§10） |
| 5 `evalPolyFin_steps` / `evalPolyFin_space` | ✅ 成（多项式量级，常数未收紧，见 §12） | 同名定理 |
| 6 本文件 | ✅ | — |

**注意**：第 3 条未成 ⇒ 这份文件目前**还不是**「有限状态」的资格定理，它是**资格定理的全部语义内容**
（机器定义 + 语义等价 + 步数/空间），只差最后一层 `ℕ × ℕ → Fin K` 的状态重标定（§11 把这一步拆成了
三个明确的引理，每一引理都有现成的工具可用）。

---

## 1. 为什么要换（L31b 的机检结论，逐字沿用）

`PvsNP/FiniteState.lean` 已经机检：

- `roundMove_needs_c_states (c j) (hj : j ≤ c) (L) :` 状态 `10+j` 在 `roundMove c` 上**可达**；
- `roundMove_machine_dep (n n') (h : n ≠ n') : roundMove n ≠ roundMove n'`。

`EvalPolyTM.phasesOf n` 的第 3 相是 `phReemit n = phMove n = ⟨roundMove n, …⟩`，
所以整条流水线的**状态集大小依赖 `n`** ⇒ 不是一致的有限状态机。其余各相全是常数表
（`mulU`、`addU 3` 态、`decU 5` 态、`rehead 1` 态），只有这一相有病。

---

## 2. 救法的关键观察（本文件的地基）

`mulU` / `addU` / `roundMove` **从不破坏左带 cargo**，只在它前面**前置 `hz` 空白**：

```
mulOut  a n L     = cfH 9 (hz^{a+n+1} ++ L)        (hw^{a·n} ++ [hz])
addIn   a n c L   = cfH 0 (hz^{a+n+1} ++ L)        (hw^{a·n} ++ hx :: hw^c ++ [hz])
roundOut a n c L  = cfH 9 (hz :: hz^{a+n+1} ++ L)  (hw^{a·n+c} ++ [hz])
roundIn  a n L    = cfH 0 L                        (hw^a ++ hx :: hw^n ++ [hz])
```

⇒ **模板块可以带内常驻**：把它放在 `L` 的最里头（离读头最远），
每一轮只是往它前面再堆一段 `hz`。于是：

- `mulU` / `addU` / `roundMove` 一行不用改（各相定理对 `L` 是泛型的，直接令 `L := hz^D ++ T₀`）；
- 原来那台 `roundMove n` 干的活（把 `hw^{a·n+c}` 段后面补出 `hx :: hw^n` 的形状）
  由新的 `reemitTM` **看着带上的模板块**做，`n` 不进状态号。

记

```
T₀ = hm^n ++ hy :: L₀            -- 模板块（n 个 hm + 一个 hy 作界标），全程不动
入口 cfH 9 (hz^d ++ T₀) (hw^m ++ [hz])
出口 cfH 0 (hz^d ++ T₀) (hw^m ++ hx :: hw^n ++ [hz]) = roundIn m n (hz^d ++ T₀)
```

---

## 3. `reemitTM`：8 个状态，单状态下带内走位

符号表（`ΓH := Fin 10`）不变：

```
hz = 0   空白        ho = 1   旧标记（被搬过的 hm）
hk1 = 2  保留        hx = 3   目的端标记（就是 roundIn 里那个）
hk2 = 4  保留        hy = 5   模板块界标（模板尾）
hj = 6   保留        hm = 7   模板块格
hw = 8   块格        hs = 9   保留
```

状态集（就这 8 个，**没有 `n`**）：

| 状态 | 作用 |
|---|---|
| `9` | 起点：右行**穿过乘积块** `hw^m` |
| `10` | 左行，一直走到模板块尾 `hy`（顺手把 `ho` 归位成 `hm` 之外的事都在这相做完） |
| `11` | 从模板尾右行回块尾 |
| `12` | 右行，穿过已经搬好的 `hw` 前缀 |
| `14` | 右行把这段 `ho` 改写回 `hm`，停在块首 |
| `0` | 交接态（相出口；`idle` 自旋） |
| `1` / `2` | `accept` / `reject`（**不可达**，见下） |

关键转移（逐条机检过）：

```
δ 9  hw = (9,  hw, right)      δ 10 hm = (11, ho, right)     δ 12 hz = (10, hw, right)
δ 9  hz = (10, hx, right)      δ 10 hy = (14, hy, right)     δ 14 ho = (14, hm, right)
δ 9  _  = (0,  _,  stay)       δ 10 _  = (0,  _,  stay)      δ 14 hw = (0,  hw, stay)
                                                              δ 14 hx = (0,  hx, stay)
```

**可证的一个强事实**：`reδ` 的值域是 `{0, 9, 10, 11, 12, 14}` ⊂ `ℕ ∖ {1,2}`
（`reδ_fst_ne_one` / `reδ_fst_ne_two`，`split_ifs <;> simp` 一条就过）。
所以 `1`/`2` 是**死状态**，`reemitTM` 永不 `halted` —— 这正是 `PhaseRun` 需要的
`hout : Y.state = P.out` + `¬ halted` 两条同时成立（用 `run_state_ne`，见 §8）。

---

## 4. 主定理（第 1 条）

```lean
theorem reemitTM_run (m n d : ℕ) (L₀ : List ΓH) :
    ∃ t ≤ reemitSteps m n d,
      reemitTM.run t
        (cfH 9 (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀)))
          (List.replicate m hw ++ [hz]))
      = cfH 0 (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀)))
          (List.replicate m hw ++ (hx :: (List.replicate n hw ++ [hz])))
```

步数账：

```lean
def reemitSteps (m n d : ℕ) : ℕ := 40 * ((n + 1) * (m + n + d + 4)) + 40
theorem reemitSteps_eq (m n d) : reemitSteps m n d = 40 * (n + 1) * (m + n + d + 4) + 40
```

即 **`O(n · (m + n + d))`**：对 `n` 二次、对块宽 `m`、空白带 `d` 各一次。
（`m = a·n` 时是 `O(a·n²)` 量级 —— 这就是 L31b 说的「`O(n·m)` 仍 poly」。）

证明分三段（`phaseA` ▸ `loop` ▸ `finish`）：

- `phaseA`：`m + 1` 步，右行穿过乘积块，在块尾看见 `hz` 时下 `hx` 并掉头；
- `loop`：`n` 次 `trip`，一次 `trip` 把模板里一格 `hm` 搬到目的端变成一格 `hw`
  （单步上界 `4n + 2m + 2d + 6`）；`loop` 的 `zero` 分支**不许 `subst`**（会抹掉 `n`），
  用 `rw [show n = j from by omega]` + `rfl` 收尾；
- `finish`：`3n + m + 2d + 4` 步，把最后那段 `ho` 全改回 `hm` 并停在块首。

空间：三段都是单读头走位，`space ≤ 入口 space + t`（`space_run_le`）。

---

## 5. 相位表（第 2 条）：`n` 彻底消失

```lean
def phReemitFin : Phase where
  M := reemitTM
  out := 0
  hblank := rfl
  idle := …            -- 状态 0 上 δ 0 g = (0,g,stay) 且 ¬halted ⇒ step 是恒等

def phasesOfFin : List ℕ → List Phase
  | [] => []
  | [c] => [phMul, phMove c, phAdd, phRehead, phDec]
  | c :: c' :: rest => phMul :: phMove c :: phAdd :: phReemitFin :: phasesOfFin (c' :: rest)
```

对比 `phasesOf n`：**唯一差别**是第 4 相从 `phReemit n = phMove n` 换成 `phReemitFin`。
`phasesOfFin` 的类型里**没有 `n`** ⇒ 这是构造上的一致性（不是"事后证明"）。

相位长度：`|phasesOfFin cs| = 4|cs| + 1`（`|cs| ≥ 1`），比 `phasesOf` 少一个（末轮不吃重发相）。

---

## 6. 相位链（`chainFinBudget`）

```lean
theorem phases_chainFin (n D : ℕ) (L₀ : List ΓH) :
    ∀ (cs : List ℕ) (a : ℕ), cs ≠ [] →
      ∃ T ≤ chainFinBudget n cs a D + (phasesOfFin cs).length,
        Chain (phasesOfFin cs)
          (roundIn a n (hz^D ++ T₀)) (finalCfg n cs a (hz^D ++ T₀)) T
```

空白带宽度 `D` 是**参数**，每轮按 `D ↦ a + n + 2 + D` 累加（`hz_cons_hz` 就是干这个的：

```lean
theorem hz_cons_hz (k D) (T) :
    hz :: (hz^k ++ (hz^D ++ T)) = hz^(k+1+D) ++ T
```

）。预算：

```lean
def chainFinBudget (n : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | [c], a, _ => lastRoundSteps a n c + decUSteps (hornerVal [c] n a) + 1
  | c :: c' :: rest, a, D =>
      roundSteps a n c + reemitSteps (a*n+c) n (a+n+2+D)
        + chainFinBudget n (c'::rest) (a*n+c) (a+n+2+D)
```

**注意** `roundSteps a n c` 里**仍然包含**旧的 `roundMove` 步数（`iterStepSteps` 的最后一项），
现在这一项是纯**多算**（真正的第 4 相是 `reemitSteps`）。预算因而是上界而非等式 ——
对第 5 条无害，但**不要**拿它当精确账。

---

## 7. 出口定理（第 4 条）

```lean
theorem evalPolyFin_run (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ []) :
    ∃ T ≤ chainFinBudget n coeffs.reverse 0 0 + 2 * (phasesOfFin coeffs.reverse).length,
      (evalPolyFinM coeffs).run T (emb 0 (roundIn 0 n (hm^n ++ hy :: L)))
        = emb (phasesOfFin coeffs.reverse).length
            ⟨0, exitLeft n coeffs.reverse 0 (hm^n ++ hy :: L),
             hdH (hw^{polyEval coeffs n} ++ [hz]), (…).tail⟩
```

与 `evalPolyTM_run` **同一条出口带形**：左带 `exitLeft …`、右带头 `hdH (ho^{polyEval} ++ [hz])`、
状态 `0`，只是外面套了 `emb (|phases|)` 而不是 `emb (|phasesOf n|)`。
`+ 2 * |phases|` 里第一个 `|phases|` 来自 `chainFinBudget` 每轮多留的 1 格（`absurd`/交接），
第二个来自 `serialTM_run` 的跨相步数 —— 都是 `O(|coeffs|)`，不影响多项式。

---

## 8. `PhaseRun` 见证的写法（可复用套路）

```lean
theorem phaseRun_reemitFin (a n c D : ℕ) (L₀ : List ΓH) :
    ∃ t ≤ reemitSteps (a*n+c) n (a+n+2+D),
      PhaseRun phReemitFin
        (roundOut a n c (hz^D ++ T₀))
        (roundIn (a*n+c) n (hz^(a+n+2+D) ++ T₀)) t
```

三段：`reemitTM_run` 给 `t`/`run`；`hz_cons_hz` 把 `roundOut` 的左带
`hz :: hz^{a+n+1} ++ (hz^D ++ T₀)` 化成 `hz^{a+n+2+D} ++ T₀`（**这一步是唯一需要算 `D` 的地方**）；
首达性用 `phaseRun_of` + `run_state_ne`（`reδ` 值域避 `{1,2}`，见 §3）。

---

## 9. ⚠️ 操作陷阱（下次别再踩）

`PvsNP/EvalPolyTM.lean` 的 **`.olean` 是 11-28 的旧货**：`PvsNP.EvalPolyChain` 这个名字在旧 olean 里
**根本不存在**，于是 `open PvsNP.EvalPolyChain` 报 `unknown namespace`，`Phase` / `serialTM` /
`phaseRun_mul` / `finalCfg` 全部 `Unknown identifier`，而 `lake env lean PvsNP/EvalPolyTM.lean`
却 **EXIT=0**（因为 `lean file.lean` 默认**不写** olean）。

修法（已做，只写 olean、不动 `.lean`）：

```sh
lake env lean -o .lake/build/lib/lean/PvsNP/EvalPolyTM.olean PvsNP/EvalPolyTM.lean
```

oleans 从 104 KB 涨到 2.3 MB，之后所有名字才解析得到。
**别的子任务如果报 `Unknown identifier` 而源文件里明明有 —— 先查 olean 时间戳。**

---

## 10. 现在的 `K`（第 3 条的目标）

```
Cmax := coeffs.foldr max 0                       -- 系数最大值（不是 n！）
B    := 128 + Cmax                               -- 每相内态上界
K    := (|phasesOfFin coeffs.reverse| + 1) * B
     = (4|coeffs| + 2) * (128 + Cmax)             -- |coeffs| ≥ 1
```

**关键**：`K` 只依赖**系数表**（机器的固定数据），**不依赖输入长度 `n`** ——
这正是 L31b 要求的那一条。旧的 `evalPolyTM : TM (ℕ × ℕ)` 里 `n` 既进机器又进输入；
新的 `K` 里 `n` 一个都不出现。

数一下 `B` 够不够：`mulU ≤ 99 < 128`、`addU`/`decU`/`rehead` 都是个位数、
`reemitTM < 17 < 128`（`reemitTM_bound` 已证）、`roundMove c` 的态是 `10…10+c`，
故 `≤ 11 + c ≤ 11 + Cmax < 128 + Cmax = B` ✓（用 `rmδ_state_range`）。

---

## 11. 第 3 条**没做完**的部分（精确交底）

`fin_form_of_fintype` 的签名是

```lean
theorem fin_form_of_fintype {Q Γ} [Fintype Q] [DecidableEq Q] (M : TM Q Γ) :
    ∃ N : TM (Fin (Fintype.card Q)) Γ, ∀ x t,
      N.run t (N.init x) = (M.run t (M.init x)).reindex (Fintype.equivFin Q)
```

它要求**状态类型本身已经是有限的**。`serialTM` 的状态是 `ℕ × ℕ`，**无穷**，
所以它**不能**直接套在 `serialTM` 上（L31b 的原文说「用 `serialTM` + `fin_form_of_fintype` 重标定」，
那一步必须先在有限状态型上重建 `serialTM`，不是一条 `exact` 能过的）。

剩下的是三件事，**每件都有现成工具，但都是实打实的引理**：

**(a) 五个内态上界**（`B = 128 + Cmax`）
```lean
theorem mulU_bound  (Cmax) : ∀ q < 128 + Cmax, ∀ g, (MulU.mulU.δ q g).1 < 128 + Cmax
theorem addU_bound  …      -- addU 3 态
theorem decU_bound  …      -- decU 5 态
theorem rehead_bound …     -- rehead 1 态
theorem rm_bound (c) (hc : c ≤ Cmax) : ∀ q < 128 + Cmax, ∀ g, (roundMove c).δ q g).1 < 128 + Cmax
                           -- 由 rmδ_state_range：态 ≤ 11 + c ≤ 11 + Cmax
theorem reemit_bound …     -- 已有（本文件 §3）
```
打法：`by_cases h : q < 128` ⇒ `interval_cases q <;> fin_cases g <;> …`（`decide` 只能证**无 `Cmax`**
的命题，所以先证 `(δ q g).1 = 数字`，再 `omega` 收 `< 128 + Cmax`；`q ≥ 128` 走各机器的
`else (q, g, stay)` 兜底分支，直接 `q < B`）。

**(b) `serialTM_finite`（不变量）**
```lean
theorem serialTM_finite (ph : List Phase) (B : ℕ)
    (hB : ∀ P ∈ ph, P.M.start < B ∧ P.out < B ∧ ∀ q < B, ∀ g, (P.M.δ q g).1 < B) :
    ∀ t (i q : ℕ), i ≤ ph.length → q < B →
      ∃ i' q', (serialTM ph).run t ⟨(i,q), L, g, R⟩ = ⟨(i',q'), L', g', R'⟩ ∧ i' ≤ ph.length ∧ q' < B
```
即 `serialTM.δ` 的每个分支（交接 `(i+1, out)`、越界 `(len, 0)`、相内 `(i, r.1)`）都不出盒。

**(c) 有限机 + 传输**
```lean
def serialTMFin (ph : List Phase) (B : ℕ) : TM (Fin (ph.length + 1) × Fin B) ΓH := …   -- δ 走 Fin.val
theorem serialTMFin_run (…) :
    (serialTMFin ph B).run t ⌜c⌝ = ⌜(serialTM ph).run t c⌝                            -- ⌜·⌝ 是状态嵌入
-- 然后
def evalPolyFinTM (coeffs : List ℕ) : TM (Fin K) ΓH :=
  (serialTMFin (phasesOfFin coeffs.reverse) B).reindex (Fintype.equivFin _)
theorem evalPolyFinTM_run …                                                            -- 由 (b)(c) 转写 evalPolyFin_run
```

`Fintype.card (Fin (l+1) × Fin B) = (l+1) * B = K` ✓。

**为什么这一轮没做完**：这三条加起来 ≈ 180–220 行，且 (a) 的 `interval_cases` 分支数
（`mulU` 撑到百来态 × 10 个符号）在 `maxHeartbeats 1000000` 下要反复试；
本轮上下文已经耗尽，硬凑会写出一堆 `sorry` 或假定理 —— 按规矩**停下来交底**，不污染文件。

---

## 12. 第 5 条老实说：多项式**次数**

`chainFinBudget` 的每一项：

| 项 | 量级 |
|---|---|
| `reemitSteps m n d` | `40(n+1)(m+n+d+4)+40` = `O(n(m+n+d))` |
| `mulSteps a n` | `O(a·n)`（`mulU` 铺块） |
| `roundMoveSteps p c` | 线性于 `p + c` 量级（单状态走位） |
| `addSteps p c` | `2(p+c)+3` |
| `decUSteps p` | 线性 |

`a`（Horner 累加子）沿系数表增长：`a_{k+1} = a_k·n + c_k` ⇒
`a ≤ polyEval coeffs n ≤ (max c)·(n+1)^{|coeffs|}`。

所以**总步数**

```
T ≲ |coeffs| · [ n·(polyEval + n + D) + polyEval·n + polyEval ]
  + decUSteps (polyEval)
```

- 对 `n`：**次数 `≈ 2|coeffs| + 2`**（系数表是机器固定数据 ⇒ 对固定的 `coeffs` 是**常数次数**，
  因而是 `n` 的多项式）；
- 对系数个数 `|coeffs|`：**在指数上**（`(n+1)^{|coeffs|}`）—— 这是 Horner 的 `a·n+c` 的固有代价，
  不是本文件的松弛；
- **常数很松**：`reemitSteps` 里 `40×`，`mulSteps`/`roundMoveSteps` 都按名义步数走，
  `chainFinBudget` 里 `roundSteps` 那一项**重复计了**旧 `roundMove` 的步数（§6 注）。
  真要收紧得把 `iterStepSteps` 拆开、去掉重复项 —— 那是另一轮活。

空间：`evalPolyFin_space` 给 `space ≤ 入口 space + T`，而 `T` 是上面那个多项式
⇒ 空间 = `入口 space + poly`，入口 space = `d + n + 1 + m + 1` 量级。
**这一条没写"多项式"的闭式**，只给了 `≤ 入口 + 步数` —— 因为步数已是多项式，复合起来就是多项式，
但没把常数算出来（第 5 条允许「多项式量级 + 常数未收紧」）。

---

## 13. 出口清单（给下一个接手的）

```lean
-- §1–7  reemitTM 主体
reemitTM                       : TM ℕ ΓH
reemitTM_run                   : ∃ t ≤ reemitSteps m n d, reemitTM.run t 入口 = 出口
reemitSteps_eq                 : reemitSteps m n d = 40(n+1)(m+n+d+4)+40
phaseA / trip / loop / finish / reemit_bound_arith
reemitTM_bound                 : q < 17 → (reemitTM.δ q g).1 < 17
reδ_fst_ne_one / reδ_fst_ne_two

-- §8–9 相位表
phReemitFin                    : Phase
phasesOfFin                    : List ℕ → List Phase            -- 无 n
phasesOfFin_ne_nil
hz_cons_hz
phaseRun_reemitFin

-- §10  链与出口
chainFinBudget                 : ℕ → List ℕ → ℕ → ℕ → ℕ
phases_chainFin
evalPolyFinM                   : List ℕ → TM (ℕ × ℕ) ΓH        -- 名义机（还可再有限状态化）
evalPolyFin_run                -- 第 4 条 ✅
evalPolyFin_steps              -- 第 5 条 ✅（= evalPolyFin_run）
evalPolyFin_space              -- 第 5 条空间面 ✅
```

**下一步（第 3 条）**：按 §11 的 (a)(b)(c) 三件做，落成 `evalPolyFinTM : TM (Fin K) ΓH`
+ `evalPolyFinTM_run`；然后回 `EvalPolyTM.lean` 侧决定是「两套并存」还是「`phasesOf` 直接换掉」
（本文件刻意**没有**改 `EvalPolyTM.lean` 一个字）。
