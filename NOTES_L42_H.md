# L42-H：`H` 站（`oneEntry n ↦ 1^{polyEval [c₀,c₁] n}`）笔记

`PvsNP/SliceFamilyH.lean`（1450 行，`lake env lean` **EXIT=0**，零 `sorry`）。

**L57 状态：`H` 站接线全绿** —— `cleanTM/cleanStation`（缺口①）、`HTM/HStation`（缺口③，`In = oneEntry`、
`Out = oneEntry ∘ polyEval`）、`hTM_run_exact`（缺口②，精确格局）、`KHh = c₀+c₁+35`。

## 1. 接口口径（上一棒留下的二选一，选 ②）

`Station` 的 `oneEntry n = ⟨[], some false, 1^n ++ [none]⟩` 头在**栅栏** `Z` 上；
而 `opnTM` 的入口头在**首个 `1`** 上。本段的选择：**② 把 `mul` 的入口直接定成 `1^n Z`**
（即 `⟨1^n ++ [zz], zz, []⟩`，正是 `mark` 段的出口），不去改 `opn`。
`oneEntry` 与「`1^n Z`」之间的换算由 `mark` 段负责（`markStation : oneEntry n ↦ ⟨1^n++[zz], zz, []⟩`，`n+3` 步）。
好处：每段入口都是上一段的出口，`Station.comp` 直接串，不用搬栅栏。

符号：`oo = some true`（令牌/产物 `1`）、`none`（已消耗 = 空白，可作 padding）、`zz = some false`（栅栏/墙）。

## 2. `mulC c₁`：`1^n Z ↦ B^n Z 1^{c₁·n}`（已完成）

* 机器：`mulTM c1 : TM (MQ c1) (Option Bool)`，`MQ c1 = Fin (c1+1) ⊕ Fin 12`
  （`Fin (c1+1)` = 冲压计数器，`Fin 12` = 控制相位 0..11）。
* 入口 `In n = ⟨replicate n oo ++ [zz], zz, []⟩`；出口
  `Out n = ⟨replicate n none ++ [zz], zz, replicate (c1*n) oo ++ [zz]⟩`（左侧令牌全变空白，积区吐 `c₁n` 个 `1`）。
* 相位：0/1 左行吞令牌 → 3 判定（`oo` 吞、否则收手）→ 4/5 右行到右墙 → 6 + 计数器冲压 `c₁` 个 `1`
  （每格 2 步：先在墙位写 `oo` 右移，再在空白写 `zz` 停）→ 8 左行回 `M`。
* 引理：`mul_push`（`2k` 步推墙）、`mul_head`（回合前半 `2(m+1)+5` 步）、`mul_emit`（回合后半 `2P+3c₁+4` 步）、
  `mul_round`、`mulRounds`/`mul_run_all`（全部回合）、`mul_prologue`（2 步序章）、
  `mul_detect3/4`、`mul_run`（精确步数）、`mulStation`（`exit` + `safe`，`safe` 走
  `safe_of_not_halted_pred` + 一条「倒数第 2 步状态 = `mc 3`」，**没有**做逐步可达性归纳）。
* 步数 `mulSteps c1 n = 2 + mulRounds c1 n 0 + 4`，回合
  `mulRounds c1 (m+1) P = (2(m+1) + 2P + 3c₁ + 9) + mulRounds c1 m (P+c₁)`；
  **次数 Θ(c₁·n²)**（每回合建 `2(m+1)+2P` 步、`P` 每回合涨 `c₁`）。状态数 `c₁ + 13`。

## 3. `addC c₀`：`B^n Z 1^p ↦ B^n Z 1^{p+c₀}`（已完成，保守版）

* 机器：`addTM c0 : TM (MA c0) (Option Bool)`，`MA c0 = Fin (c0+1) ⊕ Fin 6`。
* 入口 = `mul` 的出口；出口 `⟨replicate n none ++ [zz], zz, replicate (p+c0) oo ++ [zz]⟩`。
* 步数 `2*p + 3*c0 + 5`（`p = c₁n`），线性；状态数 `c₀ + 7`。
* `addStation c0 c1 : Station (addTM c0) (mulOut) (…同上…) (fun n => 2*(c1*n) + 3*c0 + 5)`。

## 4. 串起来：`hTM` / `KH` / `hSteps` / `hStation`

```lean
def hTM (c0 c1 : ℕ) : TM (MQ c1 ⊕ MA c0) (Option Bool) := (mulTM c1).seq (addTM c0)
def KH  (c0 c1 : ℕ) : ℕ := (c1 + 13) + (c0 + 7)          -- = c₀ + c₁ + 20
def hSteps (c0 c1 n : ℕ) : ℕ := mulSteps c1 n + 1 + (2*(c1*n) + 3*c0 + 5)
theorem hStation (c0 c1 : ℕ) : Station (hTM c0 c1) (In) (Out) (hSteps c0 c1)
theorem hTM_run  (c0 c1 n : ℕ) : ∃ L a R, run (hSteps c0 c1 n) … = ⟨accept, L, a, R⟩ ∧ PaddedTape (Out n) …
theorem markMulStation (c1 : ℕ) : Station (markTM.seq (mulTM c1)) oneEntry mulOut (fun n => (n+3) + 1 + mulSteps c1 n)
```

`Station.comp` 每接一次 +1 步（所以 `hSteps` 里那个 `+1`）。

**`KH` 没有用 `Fintype.card`/`reindex` 收成 `Fin KH`**：`Station` 对任意 `Q`（只要 `DecidableEq`）都成立，
上层 `frontTM` 的 `QH` 是裸类型参数，不需要 `Fin`。真要用 `Fin KH` 的话
`KH c0 c1 = (c1+13) + (c0+7)`，`Fintype.card_sum` 一步就能算出来（`reindex_run` 搬轨迹）。

## 5. 收尾段 `cleanC`（已完成）：`B^n Z 1^k Z ↦ oneEntry k`

规格（= `hStation` 的 `Out` → `polyEntry` 的 `In`）：

```
In  n = ⟨B^n ++ [Z], Z, 1^k ++ [Z]⟩        k = c₀ + c₁n
Out n = oneEntry k = ⟨[], Z, 1^k ++ [␣]⟩
```

**只擦两堵墙，不搬一个 `1`**。左带 `B^n` 本来就是空白，`PaddedTape` 允许远端空白，
所以把最左那堵墙擦成 `none` 即可（实际左带变成 `B^{n+1}`，与 `[]` 只差远端空白）。

* 机器 `cleanTM : TM (Fin 10) (Option Bool)`，`8` 接受 / `9` 拒绝。
* 两趟「出门 → 擦墙 → 回家」，靠「扫到下一个 `Z` 就停」认路（墙擦掉后中墙是唯一的 `Z`）：

| 相位 | 状态 | 动作 | 步数 |
|---|---|---|---|
| 左出 | `0` | 左移一格离开中墙 | 1 |
| 左扫 | `1` | 左行 while `≠ Z`（全是 `B`）→ 转 `2` | `n+1` |
| 擦左墙 | `2` | 写 `none`、右移 | 1 |
| 回中 | `3` | 右行 while `≠ Z`（全是空白）→ 转 `4` | `n+1` |
| 右出 | `4` | 右移一格离开中墙 | 1 |
| 右扫 | `5` | 右行 while `≠ Z`（全是 `1`）→ 转 `6` | `k+1` |
| 擦右墙 | `6` | 写 `none`、左移 | 1 |
| 回中 | `7` | 左行 while `≠ Z` → 转 `8`（接受） | `k+1` |

* **步数 `2n + 4 + (2k + 4)`，`n=0`/`k=0` 都成立**（两个退化格各 4 步，公式统一：
  `clean_left` 给 `2n+4`、`clean_right` 给 `2k+4`，靠 `rcases` 分 `n=0` / `k=0` 但**总数不分裂**）。
* 引理：`walkL_plain`（通用：「左移过 `pre`、落 `Z`」不带 `hZ` 那一步，`pre.length+1` 步）、
  `clean_left`、`clean_right_pre`（`2k+3` 步，头在中墙、状态 `7`，安全面就用它）、`clean_right`、
  `cleanTM_run`、`cleanStation`。
* `safe` 走 `safe_of_not_halted_pred`，只需「第 `p-1` 步状态 = `7`」——由 `clean_left ▸ clean_right_pre` 直接给。

## 6. 对外 `H`：`HStation`（`sliceChainFront` 吃的那个口）

```lean
def HTM (c0 c1 : ℕ) : TM ((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10) (Option Bool) :=
  (markTM.seq (hTM c0 c1)).seq cleanTM

def KHh (c0 c1 : ℕ) : ℕ := 5 + KH c0 c1 + 10            -- = c₀ + c₁ + 35（KHh_eq）
def hHSteps (c0 c1 n : ℕ) : ℕ :=
  (n + 3) + 1 + hSteps c0 c1 n + 1 + (2 * n + 4 + (2 * (c0 + c1 * n) + 4))

theorem HStation (c0 c1 : ℕ) :
    Station (HTM c0 c1) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval [c0, c1] n)) (fun n => hHSteps c0 c1 n) :=
  Station.comp (Station.comp markStation (hStation c0 c1)) (cleanStation c0 c1)

theorem HStation_run (c0 c1 n) : ∃ L a R, … = ⟨accept, L, a, R⟩ ∧ PaddedTape (oneEntry …) ⟨L,a,R⟩
```

这就是 `SliceFamilyFront.sliceChainFront` 的 `hH` 槽：`Station H (fun n => oneEntry n)
(fun n => oneEntry (polyEval coeffs n)) hsteps`（`H := HTM c0 c1`、`coeffs := [c0,c1]`）。
自检：把 `HStation c0 c1` 喂给 `sliceChainFront`，编译器只报 `DecidableEq` 实例项的差别，
机器/带形/步数三槽逐字吻合（真用时 `QH` 是抽象参数、`DecidableEq QH` 是假设，不吃这个差别）。

**`p`（精确步数）展开**：

```
hHSteps c0 c1 n = (n+3) + 1 + [mulSteps c1 n + 1 + (2·c₁n + 3c₀ + 5)] + 1 + [2n+4 + (2(c₀+c₁n)+4)]
     = mulSteps c1 n + 2·c₁n + 4n + 3c₀ + 20      （两个交接 `+1`）
```

`mulSteps c1 n = 2 + mulRounds c1 n 0 + 4`，`mulRounds` 每回合涨 `2(m+1)+2P+3c₁+9`、`P` 涨 `c₁`
→ 主体 **Θ(c₁n²)**；其余线性。状态数 **`KHh = c₀ + c₁ + 35`**，只依赖码。

## 7. `hTM_run_exact`（精确最终格局，不再是 `∃`）

```lean
theorem hTM_run_exact (c0 c1 n : ℕ) :
    (hTM c0 c1).run (hSteps c0 c1 n) (ofTap (hTM c0 c1).start ⟨1^n ++ [Z], Z, []⟩)
      = ⟨(hTM c0 c1).accept, B^n ++ [Z], Z, 1^{c₀+c₁n} ++ [Z]⟩
```

**上一棒卡住的点已打通**，关键两条：
1. `TM.seq_run_append_cfg_free` 的隐含参数顺序是 `(c₀ : Cfg) (k n : ℕ) (h1) (hacc)`
   （`h1 : ∀ j < k, ¬ M.halted (M.run j c₀)`），不是 `(h1)` 紧跟 config。
2. 该引理的结论里 `k`/`n` 段的 config 打印成 `Sum.inl c₀.state`、`(M.run k c₀).left` 这类**投影形式**，
   所以 `rw` 不能用「字面 config」版本直接匹配：先把 `hmid`（`mul_run_final`）用 `rw … at hseq`
   在这些投影项上改写掉，再用 `show … from hseq` 换成字面形式，最后 `rw [hadd]`（`add_run`）收尾。
   `ofTap`/`hTM.start` 的展开用 `show` 顶掉（`hTM.start = Sum.inl (mulTM c1).start` 是 `rfl`）。

## 8. 复杂度小结

| 段 | 步数 | 状态数 |
|---|---|---|
| `mark` | `n + 3` | 4 |
| `mul` | Θ(c₁·n²) | `c₁ + 13` |
| `add` | `2c₁n + 3c₀ + 5` | `c₀ + 7` |
| `clean` | `2n+4+2k+4`（线性） | 10 |

整链 **poly**：步数 `O(c₁n²)`（`hHSteps`）、状态数 `c₀+c₁+35`（`KHh`），满足 `SliceFamilyFront` 对 `H` 的 `hsteps` 增长要求
（`coeffs` 是常数，码里带 `c₀,c₁`）。

## 9. 雷区（本轮踩过的）

* `::` 与 `++` 混写的括号：`zz :: List.replicate P oo ++ [zz]` 解析成 `(zz :: replicate P oo) ++ [zz]`，
  跟 `run_walk*` 产出的 `zz :: (replicate P oo ++ [zz])` **不是同一个项**，`rw` 匹配不上。
  统一写成 `zz :: (List.replicate P oo ++ [zz])`，或在 `rw` 前 `List.cons_append` 归一并随手 `rfl`。
* `TM.run_add` 的嵌套方向：`run (m+n) c = run n (run m c)` —— **第一段在最内层**先跑。
  拆步时 `rw [TM.run_add]` 之后按**正序**（第一段先）`rw`，`run_one` 只在全是 `run 1` 的段里才敢批量用。
* `simp [TM.halted, mulTM]` 会展开整台机器的 `δ`，在有自由变量时炸 `decide`；
  停机判定只 `simp [mc]`/`simp [an]`，先把 `accept/reject` 用 `rfl` 引理换成 `mc 7`/`mc 9` 再 simp。

## 10. L57 新踩的坑（`clean` / `seq_run_append_cfg_free`）

* **`Cfg.left` 是「近邻优先」**：`⟨replicate n none ++ [zz], zz, …⟩` 的实际物理带是
  `Z(wall) B^n | head(zz) | …`——左墙在**最远**那头，不是「紧贴读头」。本段一开始按「两堵墙紧挨着」
  写，步数公式全错；按近邻优先重画后 `clean_left` 的退化格（`n=0`）才对上统一公式。
* **退化格与统一步数**：`run_walkLne` / `run_walkRne` 的 `pre = replicate i …` 形状天然把 `i=0`
  算成 2 步（`hS` 走一格 + `hZ` 停一格），而 `i=0` 的「已在墙上」路径是 1 步。所以**先用 `rcases`
  把 `i=0` 单独 4 步算掉**，`i+1` 分支再用 helper，最后两边的**总数**仍能写成同一个闭式。
* `walkL_plain`（新通用件）：左移过 `pre`（全是非 `Z`）后**落在** `Z` 上、状态不变，
  `pre.length + 1` 步——就是 `run_walkLne` 不要最后那步 `hZ`。擦墙后「回中」用它最省事。
* 擦墙状态必须与「扫」状态分开：`run_walk*ne` 的 `hZ` 只许 `stay`，所以「写 `none` + 移动」
  要**另起一个状态**（本文件 `clean` 的 `2`/`6` 就是这个用法）。
* `seq_run_append_cfg_free` 的投影形式坑：见 §7（`rw … at hseq` + `show … from hseq`）。
