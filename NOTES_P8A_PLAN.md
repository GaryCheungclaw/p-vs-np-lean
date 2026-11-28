# P8a 侦察（10 分钟）→ 计划

基线 `76c2eee`。只新建 `PvsNP/ChkStateH.lean` + 本文件。

## 1. 能复用的（grep 结论）

| 件 | 位置 | 能不能直接用 |
|---|---|---|
| `scanGen`（读一元段 + 记成计数块） | `HeadTM3.lean:995` | ❌ 只在 `TM ℕ`、`δ q ho = (q, μ, right)` 且**段内符号只有 ho/hz**；它把 ho 改写成 μ（破坏段）、且索引靠 `q` 自增（无上界、无「超长」出口）。判等需要**带上界的三出口**（等于/超长/不足），套不上。可抄**证法**（归纳 + `run_add`）。 |
| `read3TM_spec` / `fetch3H` | `Read3TM.lean` / `Fetch3H.lean` | ❌ 三块固定几何（`hw^a z hw^b z hw^c z`），出口唯一（`3`），无判等。 |
| `headTM4_spec_real` / `tabTM_spec` | `HeadTM4.lean` / `TabTM.lean` | ❌ 跳段/通段，不是判等。 |
| `mulTM` / `copyTM` | `ArithTM.lean` | ❌ 复制一元段，不是判等。 |
| `bgtTM` / `shellTM` / `probeR` | `BudgetLoopH.lean` | ✅ 出口编号（`inr 1/2/3` = 继续/接受/拒绝）与单步证法（`unfold TM.step; rw [if_neg …, δ…]; simp [TM.move]`）**照抄**。 |

**全仓 grep `eq|cmp|compare`**：只有 `CmpSafe.lean` / `CmpUnary.lean`（比较**两个自然数**的语义引理，不是机器）、`Clock.HaltsInTime`（语义层）。⇒ **没有「读一元段 + 判等」的现成机器，必须新造。**

## 2. 要新造的：`chkStateTM a r`

状态用**归纳族** `QCS a r`（比 `Fin (a+r+…)` 平铺好写，`deriving DecidableEq`）：

```
p1 (Fin (a+3))  -- 第 1 趟：k = 已数 ho 数（0=未染色入口，1..a+1，a+2=超长饱和）
b1a / b1p       -- 回扫：撞边界标记 hx → 恢复 ho，去 ex2（接受）/ p2 0（第 2 趟）
p2 (Fin (r+3))  -- 第 2 趟，同 p1
b2r / b2c       -- 回扫 → ex3（拒绝）/ ex1（继续）
ex (Fin 4)      -- 出口：1=继续 2=接受 3=拒绝（与 shellTM 四出口编号对齐）
```

- 入口：`⟨p1 0, L, ho, ho^(q+1) ++ hz :: t⟩`（头在状态段左端）。
- 左端格染成 `hx`（边界标记，回扫时靠它定位；**出口前恢复成 ho**）⇒ 出口带子**原样**，只有状态变。
- 判据：数到 hz 时 `已数 = a+1 ⟺ q = a`；`a+2` 饱和态 = 「比 a 长」⇒ 不等。
- 三出口：`ex 2 / ex 3 / ex 1`，几何统一 = `⟨ex _, L, ho, ho^(q+1) ++ hz :: t⟩`（= 入口位置）。

## 3. 步数闭式（已按几何算好，待 `decide` 复核）

- 命中 `a`：`2q+4`（染 1 + 走 q + 判 1 + 回扫 q+2）；
- 不命中：`4q+8`（= 第 1 趟 2q+4 + 第 2 趟 2q+4）。

## 4. 交付清单

`chkState_run_{accept,reject,cont}` / `chkState_steps` / `chkState_space` / `chkState_noHalt` / 3 个 `decide`。

## 5. 实际交付（`PvsNP/ChkStateH.lean`，全绿 / 零 sorry / 零 admit）

* **`QCS a r`** 状态族（`p1/p2 : Fin (_+3)` 两趟计数器、`b1a/b1p/b2r/b2c` 回扫、`ex : Fin 4` 出口
  `1=继续 2=接受 3=拒绝`，与 `shellTM` 四出口编号同构）+ **`chkStateTM a r`**。
* 件：`step_dye1/2`、`step_walk1/2`（饱和 `min`）、`step_v1/v2_match·nomatch`（判定）、
  `step_back_left/hx`、`scan1/scan2`（一趟数完到 `hz`）、`backw/back`（走回左端并把 `hx` 恢复成 `ho`）。
* **三条出口**（几何统一 = 入口位置、带子原样）：
  - `chkState_run_accept`：`q = a` ⇒ `2q+4` 步 → `ex 2`；
  - `chkState_run_reject`：`q ≠ a ∧ q = r` ⇒ `4q+8` 步 → `ex 3`；
  - `chkState_run_cont`：`q ≠ a ∧ q ≠ r` ⇒ `4q+8` 步 → `ex 1`；
  - `chkState_steps`：三条并排（步数闭式 + 终点逐字）。
* **空间**：`move_cellCount_le` / `step_cellCount_le` / `run_cellCount_le`
  ⇒ `chkState_space`（`i ≤ 4q+8` 内 ≤ 初始带长 + `4q+8`）、`chkState_space_bound`（≤ `5q+|L|+|t|+10`）。
  ⚠️ 这条用了 `Classical.choice`（`by_cases`/`simp` 带进来的），其余只有 `propext`/`Quot.sound`。
  *（更尖的「带长恒定」还没证：需要「全程头不贴边」的不变量，本轮的界够用但要写清楚。）*
* **不停机**：`scan1_safe` / `scan2_safe` / `backw_safe` / `back_safe`（每段之内不进停机态）
  + **`chkState_noHalt_accept`**（接受路 `i < 2q+4` 全程不停）+ `chkState_noHalt`（两趟扫描段打包）。
  ⚠️ **拒绝/继续两条路的全程不停机还没拼**（段件齐了，缺的是同样的 offset 拼接，见下）。
* **`decide` 三例**（`a=2,r=5`）：`chkState_accept_demo`（q=2，8 步）、`chkState_reject_demo`（q=5，28 步）、
  `chkState_cont_demo`（q=0，8 步）——**内核实算复验了步数闭式与出口几何**。

## 6. 没做的 / 下一步入口

1. `reject`/`cont` 两条路的 `noHalt` 拼接（`b1p→p2 0`、`b2r/b2c→出口` 的段件已有）。
2. **接回 `BudgetLoopH`**：`shellTM` 只有两个出口（`R.accept→预算`、`R.reject→循环接受`），
   `chkStateTM` 有三个 ⇒ 需要新外壳 `shellTM3`（把 `ex 1/2/3` 分别接到「继续预算 / 循环接受 / 循环拒绝」），
   再给「预算 × 判决」联合定理。`ChkStateH` 的段件与 `BudgetLoopH` 的 `bgtTM` 可以直接拼。
3. 空间界的「带长恒定」加强版。
