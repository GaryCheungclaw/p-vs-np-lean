# L133 · `dV6b = dV6 + b` 版 `hzeroM` 收口 + `sliceFamilyCorrectOn_v6b`

状态：`lake env lean PvsNP/SliceFamilyV6B.lean` **EXIT=0**（零 sorry / 零假定理 / 未改任何已存在 `.lean`）。

## 1. `dV6b` 的精确形式

```lean
-- PvsNP/SliceFamilyZeroMNum.lean:122
noncomputable def dV6b (c1 csp ksp : ℕ) (tab : List Bool) (b : ℕ) : ℕ :=
  SliceFamilyV6.dV6 c1 csp ksp tab + b

-- PvsNP/SliceFamilyV6.lean:206
noncomputable def dV6 (c1 csp ksp : ℕ) (tab : List Bool) : ℕ :=
  SliceFamilyNorm.normE [0, c1] tab + SliceFamilyPsp.PspE 0 c1 csp ksp + 1
```

即

```
dV6b(c1,csp,ksp,tab,b) = normE[0,c1](tab) + PspE(0,c1,csp,ksp) + 1 + b
```

`tab = l.flatMap CodeBits.unary`，`b` 是 `B` 在空输入上的内层停机界（`CleanHaltsPTB B 0 b 1`）。
两笔账（`SliceFamilyZeroMNum.space_fix` / `step_fix`）已机检对 `dV6 + b` 成立。

## 2. `hzeroM` 零残余（`hzeroM_pin_budget`，:234）

结论（`↔ RejB B []`）不再有 `htrace` 输入，只剩**一条数值前提 `hp`**：

```lean
hp : 1 + (l.sum + l.length)
     + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n) ctsteps [] + 3
     ≤ dV6 c1 csp ksp (l.flatMap CodeBits.unary)
```

本文件新证（都已 EXIT=0、无 sorry）：

| 定理 | 作用 |
|---|---|
| `tab_length` | `|flatMap unary l| = l.sum + l.length` |
| `normE_ge` | `2·(1+|tab|)+6 ≤ normE cs tab`（空间账的引擎） |
| `loopZero_accept_time` | 干净拒绝 ⇒ 枚举相在 `t+1` 步接受（带时刻版） |
| `chain_accept_time` | 零预算链在显式时刻 `T0 = K+4+(t+1)` 接受（`t ≤ b`） |
| `comp_accept_and_space` | 复合机 `p x + 1 + N` 步接受 + 全程空间 `≤ (K+2+N)+Bf` |

装配：`step_fix`（步数，`K+2 ≤ dV6` 由 `hp` 给）+ `chainTM_space_zero_budget`
（空间 `K+2+t ≤ dV6+b`）+ `normE_ge`/`tab_length`（把 `2|tab|+...` 塞进 `normE`）
⇒ `hzeroM_pin_of_trace` 的 `htrace` 被显式轨迹 `T0` 填满。

## 3. `sliceFamilyCorrectOn_v6b`（:365）

与 `SliceFamilyV6.sliceFamilyCorrectOn_v6` 同形，`sel` 的预算换成 **`dV6b … (b 0)`**：

```lean
PvsNP.SliceFamilySelW.selW Bof l (HofPin 0 c1) (SliceFamilyV4.ctTMOf l hl)
  (dV6b c1 csp ksp (l.flatMap CodeBits.unary) (b 0))
```

正分支走 `correct_pos_v6`（`d = dV6`）+ `OAcceptsInSpace_mono_d` 抬到 `dV6b`；
「接受 ⇒ 语言」那半各 `d` 都免费（`accepts_q`）；零分支用 `hzeroM_pin_budget`
（`b` 取 `b 0`，因 `|x| = 0`）。

## 4. 前提清单前后对比

`sliceFamilyCorrectOn_v6`（L128 版）的 `hzeroM` 槽：

```lean
hzeroM : ∀ W ∈ OracleP A, ∀ q x, coeffsOf q = [0,c1] → q.eval |x| = 0 →
  OAcceptsInSpace (sliceMachine … (dV6 …)) … ↔ RejB (Bof W) []
```
→ 一条**整机等价**要被外部供给（本质未证）。

`sliceFamilyCorrectOn_v6b` 现在换成：

```lean
hp : ∀ W ∈ OracleP A, ∀ q, coeffsOf q = [0,c1] →
  1 + (l.sum + l.length)
    + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n)
        (SliceFamilyCT.ctSteps (SliceFamilyCT.tabOf l).length) [] + 3
    ≤ dV6 c1 csp ksp (l.flatMap CodeBits.unary)
```
→ **纯数值**的前端步数账（只问「钉死前端在空输入上的步数装不装进 `dV6`」），
机器语义（零预算链的实际接受 ⟺ `RejB`）已由 `hzeroM_pin_budget` 内部消掉。

其余前提（`hCTsp` / `hblank` / `hne` / `hsA` / `hsR` / `hbrW` / `hclean` / `hb` / `hWit`）
与 L128 的 `sliceFamilyCorrectOn_v6` **逐字相同**。

## 5. 差的（诚实记录）

- `hp` 仍是输入：要把 `frontSteps` 与 `normE` 的增长对上（`frontSteps ≲ poly(|tab|)`），
  需要一个 `frontSteps` 的多项式上界（目前不在库里）。这是 v6b 唯一剩下的数值前提。
- `dV6b` 用 `b 0`（空输入停机界）已够；若将来要「同一个 `d` 对所有 `x` 一致」，
  需 `b 0` 的上界或把 `b` 也折进 `d` 的增长。
