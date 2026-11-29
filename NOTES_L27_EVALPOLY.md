# L27 · 多项式求值铺段机（`m = q.eval |x|`）— 出口规格与剩余缺口

文件：`PvsNP/EvalPolyTM.lean`（追加 §18，`namespace PvsNP.EvalPolyChain`）。
判据：`export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/EvalPolyTM.lean` → **EXIT=0**，
零 error、零 sorry/admit；`#print axioms` 全在 `[propext, Classical.choice, Quot.sound]` 内
（`evalPoly_*`、`hornerProc_run`、`mOf_eval` 等 18 条都已打印核对）。

**改动范围**：`git diff --numstat` = `+384 / -0`（纯追加：只加了 3 行 `import` 和文末 §18；
既有 131 行的任何一行都没动，`UnaryPrinter.lean` 也没动）。

## 0. 这一棒交了什么（一句话）

`dupSeg` / `mulUnary` **不重造**——仓库里两件都已经是绿件，直接接（下面 §2 给引用坐标）。
真正新写的是「按系数表逐轮 `acc := acc*n+c`」的 **Horner 迭代**（每轮四段都是真实 `M.run`）、
它的**精确步数**、**空间账**、以及 `mOf := fun x => q.eval x.length` 与出口带形的对接。

## 1. 两项硬指标：**都成了**

| 条目 | 定理 | 状态 |
|---|---|---|
| 4 步数多项式 | `hornerSteps_single` / `hornerSteps_cons` / `evalPolySteps_eq` | ✅ 逐轮**精确**分解（下面 §4 写清度数依赖） |
| 4 空间多项式 | `evalPoly_space`：`space ≤ 入口 space + evalPolySteps` | ✅（走新证 `space_step_le` + `space_run_le`） |
| 5 `mOf` 与出口带形 | `mOf_eval` / `evalPoly_run` / `evalPoly_exit` / `evalPoly_exit_shape` / `evalPoly_exit_bits` / `evalPoly_mOf` | ✅ |

即：**第 4、5 条都成了**，不是「差一件」的那种收尾。

## 2. 一元乘法用的哪一件（grep 结论，别重造）

`grep -rn "mulTM\|mulU\|ArithTM" PvsNP/*.lean` 的结论 —— 仓库里已有**两套**：

| 件 | 输入 → 输出 | 步数 | 本文件怎么用 |
|---|---|---|---|
| `ArithTM.mulTM a`（=`TabTM.tabTM a`）| `a` 段 `o^b z` → `(hw^b z)^a`，计数器格 = `a*b` | `a(b+1)` | 只在 NOTES 提及（口径是「消费式读段」，不是本链形状）|
| **`MulU.mulU`**（本文件 `mulUnary`）| `hw^a ++ hx ++ hw^b ++ [hz]` → `hw^{a*b}` | `MulU.mulSteps a n`（`O((a n)^2)`，`MulU` 头注如实）| **Horner 的乘法相**，`mulUnary_run` = `HornerPoly.mulPhase_run` |
| `CntRefillH.cntRefillH q m g`（本文件 `mulAddTM`）| `hw^q ho hw^m ho hw^g` → `hw^{q*m+g} ++ 原三段` | **`q*m+g+1`（线性！）** | 备选引擎：带空间/不停机的完整账，`mulAdd_run/steps_linear/noHalt` 全部直接引用 |

`ExpandTM.expandTM` = 本文件 `dupSeg`：**一致机**（参数在带上、无随输入变化的常数），
`a` 段 `o^b z` → `a*b` 个 `hw` 格，步数 `tbl.sum + tbl.length + 1`（**线性**）。
这正是 L18 §5 点名「缺」的那台铺段件——它 2026-11 就已经在 `ExpandTM.lean` 里绿了，
L18 的 NOTES 没跟上。（`dupSeg_count`：铺出来的格数 = `a*b`。）

## 3. Horner 迭代（本棒真正新写的部分）

```
roundIn a n L --mulU(mulSteps)--> mulOut --roundMove c--> addIn --addU--> roundOut
              --tmplReemit n--> roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)
```

- `hornerProc n cs a X`：**Cfg 变换**，`cs` 是系数表（按**逆序**喂，高次在前）。
  每一段都是真实 `M.run`：`MulU.mulU.run`、`RoundMove.roundMove c .run`、`AddU.addU.run`、
  `HornerIter.iterStep`（= 四段串联，`hornerIterStep_run`）。
- `hornerProc_run`（**主定理**，归纳于 `cs`）：`hornerProc n cs a (roundIn a n L) = hornerExit n cs a L`。
- `hornerExit_eq`：非空表时出口是 `roundOut` 形，`acc` 块宽 = `hornerVal cs n a`；
  `hornerVal_polyEval`：**`hornerVal coeffs.reverse n 0 = polyEval coeffs n`**
  （直接用文件里原有的 `polyEval_eq_foldl_reverse`，那条 `foldl` vs `foldr` 的坑 L3 已经趟过）。
- `evalPoly_run`：`acc` 从 `0` 起 ⇒ 出口 `hw^{polyEval coeffs n} ++ [hz]`。
- `evalPoly_exit`：再走 `decU`（`rehead` 一步把状态拨回 `0`）⇒ `ho^{polyEval} ++ [hz]`；
  `evalPoly_exit_bits`：`h2c` 逐格搬过去就是 **`1^m ++ [none]`**（L18 入口机认的一元串）。

## 4. 步数：精确分解（度數依赖写在这里）

`evalPolySteps coeffs n = hornerSteps n coeffs.reverse 0 + 1 + (2·m + 1)`，`m = polyEval coeffs n`
（`evalPolySteps_eq`；`+1` 是 `rehead` 交接，`2m+1` 是 `decU`）。

逐轮精确分解（`hornerSteps_single` / `hornerSteps_cons`，全是闭式相等，无 `∃`）：

```
最后一轮：  mulSteps a n + (2(an+c)+4) + (2(an+c)+3)
中间一轮：  mulSteps a n + (2(an+c)+4) + (2(an+c)+3) + (2(an+c+n)+4) + 下一轮
```

（三个线性相分别来自 `RoundMove.roundMoveSteps m c = 2(m+c)+4` ×2 与
`AddU.addSteps p q = 2(p+q)+3`。）

**度数依赖**：第 `j` 轮 `a_{j+1} = a_j·n + c_j`，所以 `a_j ≤ (max a A + 1)(n+1)^j`
（`A = max 系数`）——于是 `m ≤ (A+1)(n+1)^K`，`K = |coeffs|`；
步数里唯一的非线性项是 `Σ_j mulSteps a_j n`，而 `mulSteps` 是 `O((a_j n)^2)`（`MulU` 头注如实），
故总步数 **`O(n^{2K+2})`**：**对 `q` 的度数 `K` 是双指数底、多项式指数**——这符合
「`q` 固定时是 `|x|` 的多项式」的要求（`unaryPrinter` 只需 `p x = poly(|x|)`，
多项式系数允许依赖 `q`）。

⚠️ 诚实标注：`mulSteps` 的**二次上界**在本文件里是**引用**（`MulU` 的分段账 + 头注
「`O((a*b)^2)`」），没有在本文件内用不等式形式重证（`loopChain` 的界要按 `roundSteps`
逐段归纳，属于另一张卡片；本文件只保证「每轮的数和乘法相自己的账严丝合缝」）。

## 5. 空间

新证两条 generic 引理（对**任意** `TM Q Γ`）：

- `move_space_le`：`move` 之后 `space ≤ |左| + 1 + |右| + 1`；
- `space_step_le` / `space_run_le`：单步最多涨一格 ⇒ `n` 步 `space ≤ 入口 space + n`。

于是 `hornerProc_space`：每相串联后 `space ≤ 入口 space + hornerSteps`；
`evalPoly_space`：连 `decU` 一起 `space ≤ 入口 space + evalPolySteps`。
**空间 = 入口 + 步数**，与步数同阶（同样的 `O(n^{2K+2})`）。
（单带模型下这条 `space ≤ 入口 + 步数` 是能拿到的最干净的一般界；
若要 `space ≤ 终点格数` 这种更紧的账，需要逐相「格数单调」的端点等式，本文件不做。）

`Cfg.space` 的约定：`= |left| + 1 + |right|`（`SpaceSim.lean:24`）。

## 6. `mOf` 与 L18 的对接（`unaryPrinter_ready` 一行不改的前提）

```lean
def toPoly (coeffs : List ℕ) : Polynomial ℕ :=
  coeffs.foldr (fun c acc => acc * Polynomial.X + Polynomial.C c) 0
theorem toPoly_eval : (toPoly coeffs).eval n = polyEval coeffs n
def mOf (q : Polynomial ℕ) : List Bool → ℕ := fun x => q.eval x.length
theorem mOf_eval : mOf (toPoly coeffs) = fun x => polyEval coeffs x.length
theorem evalPoly_mOf : 出口宽度 = mOf (toPoly coeffs) x
```

- **出口带形**：`decU` 之后 `cfH 4 (exitLeft …) (ho^m ++ [hz])`，读头压块首；
  `h2c` 侧 = `1^m ++ [none]`（`evalPoly_exit_bits`）。左带只有空白前缀（`exitLeft`）。
- **为什么这正是 `encInputTM m tab` 要的**：`writeTM`（L18）的擦除相**只往右**、
  回走相恰好走「已擦格数」步（`back k`，k = `|x|`），所以左带残留空白**不影响**；
  只要「读头压待擦区首格、右侧是 `1^m` 后接空白」就够——本机出口正是这个形状。
- **把 `unaryPrinter_ready` 的 `mOf` 换掉**（改在**下游**，不改 L18 文件）：

```lean
-- 用本文件替换 mOf：
--   原：ChainFront B l (fun _ => m) True (encInputTM m (l.flatMap CodeBits.unary)) (fun x => encSteps …)
--   新：把 m 换成 (mOf (toPoly coeffs) x)、机器换成「evalPoly 机器 ▸ encInputTM」的复合。
-- 需要一块 glue（见 §7 第 1 条）：把 evalPoly 的出口（左带空白前缀）接进 writeTM 的入口。
```

## 7. 还剩什么（精确到「哪一件、多少行」）

1. **接地成单台 `TM`（最大的一块，约 60–120 行）**：
   本文件的 `hornerProc` 是 **Cfg 变换**（每段 `M.run` 都是真的，但组合在 Cfg 层完成）。
   压成一台 `TM (ℕ × ℕ) ΓH`（状态 = 相位号 × 本地状态）需要一个通用「相位串联」组合子
   `serialTM (ph : List Phase)`：`δ (i,q) = 若 q = 交接态则 (i+1, 下一相 start) 否则 各相自己的 δ`。
   代价已核清：
   - 索引算术：`phAt (P ++ Q) i` 两条引理（约 20 行）；
   - 「相内不停机」**不是**负担：组合子的 accept/reject 放在 `(长度, ·)`，相内状态 `i < 长度`
     永远不是停机态——所以**不需要** `mulU`/`addU` 的 noHalt 引理（仓库里也没有）；
   - 唯一的坑：`roundMove`/`tmplReemit` 的交接态 `0` ≠ 它的 accept `1`，而 `mulU`/`addU`
     的交接态就是 accept——「相内不到交接态」这一条要么把交接态设计成 accept（要改 4 行
     wrapper），要么给 `mulU`/`addU` 补「`j < steps ⇒ state ≠ 交接态`」（各约 40 行，
     仓库没有现成件）。**推荐前者**：`cap M h` wrapper（`Sum ℕ ℕ` 状态、`inl h` 冻结、
     `inr 0/1` 当 accept/reject）——这样组合子零前提，`serialTM_run` 一次证完，后面只是拼接。
   这是 L18 §5 第 3 条那句「补上它之后 `unaryPrinter_ready` 不用改一行」真正要的那块。
2. **`writeTM` 左带一般化（约 15 行）**：`writeTM_run` 现在是 `init x`（左带空）版；
   本机出口左带是空白前缀。需要 `writeTM_run_from (W) (L) (x)`——`UnaryPrinter` 里的
   `erase_trace/back_trace/fwd_trace/writeR_trace` 都已经对左带 `L` 一般化，只是
   `writeTM_run` 没往上抬这一层。
3. **`mulSteps` 的二次上界（约 40 行，可选）**：`MulU.loopChain`/`innerChain`/`preSteps`
   逐段归纳出 `mulSteps a b ≤ (a+2)(b+2)(a+b+4)` 之类；有它，§4 的 `O(n^{2K+2})`
   就从「引用头注」变成「本仓内的不等式定理」。
4. **`evalPoly` 的入口**：本文件的入口是 `roundIn 0 n L`（`ΓH` 上、`acc` 空块 `hx` 已就位）。
   从 `Option Bool` 的 `1^n` 过来还差 `encU` + 「插一个 `hx`」的一步机
   （`TranscodeU.encU` 出口是 `hw^n ++ hz :: rest`，`roundIn 0 n L` 要 `hx :: hw^n ++ [hz]`
   ——差一个前导 `hx`；因为单带不许插格，这一步要么在 `encU` 的写回里顺手写 `hx`，
   要么把 `roundIn` 的 `a = 0` 特例改成「无 `hx`」形状。约 20 行）。

## 8. 工程记录

- 提交：`fcb62f1`（主件 +384 行）→ `5df4fb8`（`evalPoly_exit_bits` / `evalPoly_mOf` 收口）。
- 复跑命令与判据见文件头；`git diff --numstat` = `384 0`（纯追加，**没有删改任何既有行**）。
- 既有的 `EvalPolyTM` 老段（`polyEval` 语义 + `decide` 实例 + `polyEvalSteps/Space` 占位）
  **原样保留**——本棒的新内容全部在 `namespace EvalPolyChain` 里，名字不冲突，老段继续可用。
- 踩坑记录：`TmplReemit.tmplReemit n` 与 `RoundMove.roundMove n` 在 `iterStep` 里是**前者**
  （`simp only [iterStep]` 之后 `space_run_le` 必须用同一个名字，否则 `omega` 拿到两套原子）；
  `decU` 的入口状态是 `0` 而 `roundOut` 出口是 `9`，中间那一步 `rehead` 才是 `evalPolySteps` 的 `+1`。

---

# §8（L27b）：压成单台 `TM` —— `serialTM` + `evalPolyTM`

## 8.1 这一棒交了什么

| 出口规格 | 交付 | 位置 |
|---|---|---|
| 第 3 条：`evalPolyTM` 实例 | ✅ `def evalPolyTM (coeffs n) : TM (ℕ × ℕ) ΓH := serialTM (phasesOf n coeffs.reverse)` | `EvalPolyChain` |
| 第 4 条：停下来的带形 = `evalPoly_exit` | ✅ `evalPolyTM_run` | 同上 |
| 第 5 条：多项式上界 | ✅ `evalPolyTM_steps`（`≤ evalPolySteps + 1 + 相数`）＋ `evalPolyTM_space`（`≤ 入口 space + T`，线性） | 同上 |
| 第 2 条：`serialTM` + `serialTM_run` / `serialTM_space` | ✅ | 同上 |
| 第 1 条：`cap` wrapper | ❌ **改用 `phRehead`**（见 8.3） | — |
| 第 6 条第 1 件 `writeTM_run_from` | ❌ 没做（见 8.5） | — |
| 第 6 条第 2 件 `encU → roundIn` 的 `hx` 适配 | ❌ 没做（见 8.5） | — |

gate：`lake env lean PvsNP/EvalPolyTM.lean` → `EXIT=0`，1208 行，零 `sorry`/零 `axiom`；
`#print axioms` 全部 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 8.2 `serialTM` 的状态数怎么算

`serialTM ph : TM (ℕ × ℕ) ΓH`，状态 = **相位下标 × 该相自己的状态**：

* `start = (0, (phaseAt ph 0).M.start)`，`accept = (ph.length, 0)`，`reject = (ph.length, 1)`；
* 相内：`δ (i,q) g = (i, δ_i q g)`（搬 i 相自己的转移表）；
* 交棒：`q = (phaseAt ph i).out` 时写回原符号 + `Dir.stay` 到 `(i+1, ·)`。

所以**可达状态数**（不是「类型大小」，类型是无限的 `ℕ × ℕ`）：

```
|Q| = Σ_{i < |ph|} |Q_i|  +  2          （两个停机态 (|ph|,0) / (|ph|,1)）
```

`Q_i` 是各相机的**可达**状态集（与输入无关的固定小集合，`roundMove`/`tmplReemit` 那两个
会随参数长）。`evalPolyTM coeffs n` 有 `|phasesOf n coeffs.reverse| = 4K+1`（`K = coeffs.length`）相：
非末轮 4 相（乘/搬/加/重发）× (K−1) + 末轮 5 相（乘/搬/加/**rehead**/decU）：
乘 = `mulU`（0..13,20,21,30 + 拒绝 99，上界 18 态）、搬 = `addU`（0,1,2 + 9/99，5 态）、
加 = `roundMove c`（9,10,…,11+c,…，≈ `c+12` 态）、重发 = `tmplReemit n` = `roundMove n`（≈ `n+12` 态）、
`reheadM` = 2 态（9、0）、`decU` = `trTM hw ho`（0,1,2 + 4/5，5 态）。合计

```
|Q(evalPolyTM)| = (K−1)·(18 + 5 + (c_i≈c+12) + (n+12)) + (18 + 5 + (c_末+12) + 2 + 5) + 2
```

即 **线性于 K（再加一个 `n`）**，不是指数。注意：这是「固定输入下的可达上界」，
`sorry`-free 的表述方式就是上面的求和式（类型上是 `ℕ × ℕ`，不需要枚举状态）。

## 8.3 为什么没有 `cap`：`phRehead` 更省

原计划（§7 第 1 条）用 `cap M h` 把每相的 accept 重定向到交接态，避免「相内 `roundMove` 的
交接态 `0` ≠ 它的 accept `1`」这个坑。实测更便宜的做法是**反过来**：

* `accept` 放 `(|ph|, ·)`，相内状态 `i < |ph|` 永远不是停机态 ⇒ 相机的 accept/reject **根本不用改**；
* 「相内不停机」用**每台相机自己的 noHalt 引理**（`mulU_not_halted` / `addU_not_halted` /
  `decU_not_halted` / `roundMove_not_halted`，本文件已证）+ `PhaseRun` 的首达规格
  `∀ j < t, (M.run j X).state ≠ P.out ∧ ¬ M.halted (M.run j X)` 承担；
* 唯一真正需要「挪状态」的地方是 `roundOut`（态 `9`）→ `decU`（`start 0`）：这不是重定向，
  是**带子不动、只拨状态的一步**，于是加一个 2 态的小机 `reheadM`（`δ q g = (0, g, Dir.stay)`）
  当第 5 相 `phRehead`，代价 **1 步**。`cap` 的 `+1` 步成本一样，但要多带一个 `Sum` 状态空间。

这个 `+1` 正是 `evalPolySteps` 里那个 `hornerSteps + 1 + (2*polyEval+1)` 的 `+1`（§4 里当时只是
引用头注），现在它是**可指认的一步**：`phRehead`。

**交棒不重置状态**是关键：`δ (i, out_i) g = ((i+1, out_i), g, stay)`。若重置为下一相的 `start`，
`Chain` 的第 4 个链接口就对不上（`emb (i+1) Z` vs `emb (i+1) X'`），链会断。所以
`phasesOf` 的相邻两相必须满足「上一相 `out` = 下一相入口态」——`phMul.out = 9 = phMove.start`、
`phMove.out = 0 = phAdd.start`、`phAdd.out = 9 = phReemit.start`、`phReemit.out = 0`、
`phRehead.start = 9`、`phRehead.out = 0 = phDec.start`，一条不多一条不少。

## 8.4 步数/空间的确切形式

```lean
serialTM_run : Chain ps X Y T → ∃ T' ≤ T + ps.length,
                 (serialTM ph).run T' (emb i X) = emb ph.length ⟨0, Y.left, Y.head, Y.right⟩
serialTM_space : ((serialTM ph).run k c).space ≤ c.space + k
phases_chain  : ∃ T ≤ hornerSteps n cs a + decUSteps (hornerVal cs n a) + 1, Chain …
evalPolyTM_run : ∃ T ≤ hornerSteps n cs 0 + decUSteps (polyEval coeffs n) + 1 + |phases|, …
evalPolyTM_steps : ∃ T ≤ evalPolySteps coeffs n + 1 + |phases|, …
```

「各相之和 + 相数」：`+1` 每相来自交棒那一步（最后一相也要一步到 `(|ph|,0)`），所以
`T + |ph|` 是紧的（不是 `+2·|ph|`）。`phases_chain` 的 `+1` 与 `evalPolyTM_steps` 的 `+1`
指的是 `phRehead` 那一步，而 `evalPolySteps` 里已含它，故 `evalPolyTM_steps` 的残余开销只有
`1 + |phases|`（`|phases| = 4K+1`）。

## 8.5 仍未做（明确交棒）

1. **`writeTM` 左带一般化**：`writeTM (W : List Bool) : TM St (Option Bool)`，字母表/状态类都与
   `serialTM` 的 `TM (ℕ×ℕ) ΓH` 不同，**接不进 `serialTM`**（类型不同，不是证明难度问题）。
   与它的对接只能放在「`ΓH` → `Option Bool` 的转码相」或在 L18 的 `unaryPrinter_ready` 那一层。
   `writeTM_run_from` 本身（左带 `L` 一般化，约 15 行）本轮未写：`UnaryPrinter` 的
   `erase/back/fwd/writeR_trace` 已一般化，抬升是机械的，但与本棒的出口规格无关。
2. **`encU → roundIn` 的 `hx` 适配**：`encU` 出口是 `hw^n ++ hz :: rest`（左带空、读头在块首），
   `roundIn 0 n L` 要 `hw^0 ++ [hx] ++ hw^n ++ [hz]` 即 `hx :: hw^n ++ [hz]`——差一个前导 `hx`。
   单带不许插格，所以要么在 `encU` 写回时顺手写 `hx`（改 `encU`，本棒不许改别的文件），
   要么给 `roundIn` 加 `a = 0` 的无 `hx` 特例（也要改 `HornerPoly`）。两者都越界，留给下一棒。
   `evalPolyTM` 的入口因此诚实写成 `emb 0 (roundIn 0 n L)`（`L` 是左带），不假装从 bits 起步。
3. **`mulSteps` 二次上界**（§7 第 3 条，可选）：仍未做，`evalPolyTM_steps` 里的
   `hornerSteps`/`decUSteps` 仍是「引用头注的闭式」，不是本仓内的不等式定理。

## 8.6 工程记录（踩坑）

* `omega` **不认 `List.length` 原子**：`(P :: Ps).length` 必须先 `rw [List.length_cons]` 化成
  `Ps.length + 1`，且 `hlen2` 若写成 `:= rfl`（succ 形）`rw` 匹配不上——必须 `:= by simp`。
* `omega` 在 `(P :: Ps).length` 还留在上下文时会**给出假反例**（把列表长度当自由变量），
  所以算术尽量写成 `Nat.add_le_add_left` + `ac_rfl` 的显式链，别硬丢给 `omega`。
* `match (0,0,Dir.stay) with …` 用 `show` 看不穿（iota 不降），`simp only [TM.move]` 可以。
* 交棒相 `reheadM` 的 `δ` 必须写**当前读到的符号**（`fun _ g => (0, g, Dir.stay)`），
  写成写死 `0` 会把读头格改成 `0`，带子就变了。
* `Chain` 必须是「统一两模式」（`[]` / `P :: Ps`），旧的三分支版在 `ps` 形状未知时卡住。
* 3 次红态修复的教训：**先 `trace_state` 看真实目标**，别猜（两个 omega 的「不可能」其实都是
  列表长度没改写 / 子目标其实不可证）。
