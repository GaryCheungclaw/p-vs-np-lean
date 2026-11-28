import PvsNP.WallRoundH
import PvsNP.StepLoopH

/-!
# P31 第十六棒 A —— `RoundIterate`：整圈迭代 `k` 圈的闭式与成形（交接卡）

`WallRoundH.wallToWall_run` 交出了从墙到墙的**一圈**：入口 `stateIn n q q'` + 参数区
`pRegion W g' q'' d`，出口 `stateIn (n+q-q'') q'' q''` + 同一个参数区 —— 即三元组按

```
(n, q, q')  ↦  (n + q - q'',  q'',  q'')
```

滚一格（`q''` 既是本圈第三分量、又是本圈的参数）。本文件把这条滚动写成**显式转移函数**
（`realStep` / `rollFun`），给出 `k` 次像的闭式（`roundIterate` + `roundIterate_closed`），
并把「跑 `k` 圈 = `costSum` 步」的机器级复合、以及交接给最终装配的形状定理一次交清。

## 交付

| 内容 | 定理 |
|---|---|
| ① 显式转移 `realStep (n,q,q') = (n+q-q'', q', q'')` + 良定义 | `realStep`、`realStep_key`、`realStep_precond`、`rollFun_idem` |
| ② `k` 次像的闭式（`k ≥ 1` 就是一圈后的带形） | `roundIterate`、`roundIterate_closed`、`roundIterate_closed_explicit` |
| ② 机器级：`k` 圈 = `costSum` 步 | `roundIterate_run`、`roundIterate_run_closed` |
| ③ 跑满 `K` 圈后状态段 / 参数区的完整形状 | `rounds_full_shape`、`stateIn_roll_nf`、`stateOut_roll`、`pRegion_roll` |
| ③ 接预算钟 `StepLoopH.blh3_budget_joint` | `rounds_cost_eq_budget`、`rounds_budget_joint_shape`、`rounds_via_roundSystem` |

## 两条「守恒」把 `k` 圈压成 1 圈

* **总量守恒**：`realStep` 保住前两分量之和 —— `(n+q-q'') + q'' = n + q`（要前提
  `q'' ≤ n+q`，即 `wallToWall_run` 的 `hc`）。于是**一圈之后的入口前提自动成立**
  （`realStep_precond`），不用每圈重给。
* **一步到不动点**：`rollFun` 幂等（`rollFun_idem`）—— 一圈之后第三分量已经等于 `q''`，
  再滚就是把 `n+q-k` 原样写回。所以 `k ≥ 1` 圈的像 **就是**一圈的像（`roundIterate_closed`），
  圈数只影响**步数**（`costSum`），不影响带形。这与 `WallRoundH` 的出口「同形」对账一致。

## 如实交代的第三处几何缺口（前两处在 `NOTES_P31_WALLROUND.md`）

`WallRoundH` 的一圈出口把**模拟区**写成 `cellsOf W vsL ++ cell W g' ++ headcell W u`
（标记 `hhd` 在 `u` 那块上），而一圈**入口**要的是
`cellsOf W vsL ++ headcell W v ++ cell W u`（标记在 `v` 那块上）。两块只是首符号不同
（`cell = hz :: cbody`、`headcell = hhd :: cbody`），所以迭代时**还差一条「搬标记」腿**
`cell a ++ headcell b ↦ headcell a ++ cell b`（空间中性，见 `marker_swap_length`）。
本文件只给形状与长度的对账（`marker_swap_length`、`cell_ne_headcell`），不建这条腿 ——
这是留给最终装配的一条**已知、可量**的小机（`2·W` 步量级）。

零 sorry、零 admit；不改任何已绿件。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace PvsNP
namespace RoundIterate

open PvsNP.HeadTM3
open PvsNP.ApplyTM (hhd)
open PvsNP.RoundDrv (stateIn stateOut)
open PvsNP.RearmCount (rearmTape stateOut_eq_rearmTape)
open PvsNP.RearmCountLoop (pRegionC pRegionC_zero)
open PvsNP.ApplyTM (cellsOf cell headcell cbody)

/-! ## 1. 显式转移函数：三元组滚动一步 -/

/-- 一圈的三元组滚动：`(n,q,q') ↦ (n+q-q'', q', q'')`，其中第三分量 `q'` **就是**本圈的
`q''`（`WallRoundH` 的入口/出口同形，出口第三分量 = 本圈 `q''`）。 -/
def realStep (n q q' : ℕ) : ℕ × ℕ × ℕ := (n + q - q', q', q')

@[simp] theorem realStep_fst (n q q' : ℕ) : (realStep n q q').1 = n + q - q' := rfl
@[simp] theorem realStep_snd (n q q' : ℕ) : (realStep n q q').2.1 = q' := rfl
@[simp] theorem realStep_thd (n q q' : ℕ) : (realStep n q q').2.2 = q' := rfl

/-- 第一分量不借位出界：`n+q-q' ≤ n+q`（无条件）。 -/
theorem realStep_fst_le (n q q' : ℕ) : (realStep n q q').1 ≤ n + q := by
  simp

/-- **总量守恒**（前提 `q' ≤ n+q`，即 `wallToWall_run` 的 `hc`）：
`(n+q-q') + q' = n + q`。这是「整圈就是一步模拟」的算术核心。 -/
theorem realStep_key (n q q' : ℕ) (h : q' ≤ n + q) : (realStep n q q').1 + q' = n + q := by
  simp [Nat.sub_add_cancel h]

/-- 守恒的带形说法：新入口的「前两分量之和」= 旧入口的和。 -/
theorem realStep_total (n q q' : ℕ) (h : q' ≤ n + q) :
    (realStep n q q').1 + (realStep n q q').2.1 = n + q := by
  simpa using realStep_key n q q' h

/-- **下一圈的入口前提自动成立**：`q'' ≤ n+q` 守恒（`WallRoundH.wallToWall_run` 的 `hc`
只需第一圈给一次）。 -/
theorem realStep_precond (n q q' : ℕ) (h : q' ≤ n + q) :
    (realStep n q q').2.2 ≤ (realStep n q q').1 + (realStep n q q').2.1 := by
  have := realStep_total n q q' h
  simp only [realStep_thd]
  omega

/-- 出口第二、三分量相等（正是 `stateIn _ q'' q''` 的形状）。 -/
theorem realStep_snd_eq_thd (n q q' : ℕ) :
    (realStep n q q').2.1 = (realStep n q q').2.2 := rfl

/-- **一步到不动点**：三元组进正规形 `(·, q', q')` 之后再滚就不动（`n+q'-q' = n`）。 -/
theorem realStep_fixed (n q' : ℕ) : realStep n q' q' = (n, q', q') := by
  simp [realStep]

/-! ## 2. 迭代：`k` 次像及其闭式 -/

/-- 按 `realStep` 把三元组滚成函数（供 `Nat.iterate` 用）。 -/
def rollFun (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := realStep p.1 p.2.1 p.2.2

@[simp] theorem rollFun_apply (n q q' : ℕ) : rollFun (n, q, q') = realStep n q q' := rfl

/-- **幂等**：滚一次之后再滚不动（正规形 `(·,q',q')` 是不动点）。 -/
theorem rollFun_idem (p : ℕ × ℕ × ℕ) : rollFun (rollFun p) = rollFun p := by
  obtain ⟨a, b, c⟩ := p
  simp [rollFun, realStep]

/-- `k` 圈后的三元组：`rollFun` 的 `k` 次像。 -/
def roundIterate (K : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := rollFun^[K] p

@[simp] theorem roundIterate_zero (p : ℕ × ℕ × ℕ) : roundIterate 0 p = p := rfl

theorem roundIterate_succ (K : ℕ) (p : ℕ × ℕ × ℕ) :
    roundIterate (K + 1) p = rollFun (roundIterate K p) :=
  Function.iterate_succ_apply' rollFun K p

theorem roundIterate_one (p : ℕ × ℕ × ℕ) : roundIterate 1 p = rollFun p := rfl

/-- **闭式**：`k ≥ 1` 圈后的三元组**就是**一圈后的三元组（幂等的推论）。 -/
theorem roundIterate_closed (p : ℕ × ℕ × ℕ) : ∀ K, 1 ≤ K → roundIterate K p = rollFun p
  | 0, h => absurd h (by omega)
  | 1, _ => roundIterate_one p
  | K + 2, _ => by
    show roundIterate ((K + 1) + 1) p = rollFun p
    rw [roundIterate_succ,
      roundIterate_closed p (K + 1) (by omega), rollFun_idem]

/-- **闭式（逐字）**：`k ≥ 1` 圈后三元组 = `(n+q-q'', q'', q'')`。 -/
theorem roundIterate_closed_explicit (K n q q' : ℕ) (hK : 1 ≤ K) :
    roundIterate K (n, q, q') = (n + q - q', q', q') := by
  rw [roundIterate_closed (n, q, q') K hK]
  rfl

/-- 已经在正规形上的三元组是**不动点**（任意圈数都不动）。 -/
theorem roundIterate_canonical (p : ℕ × ℕ × ℕ) (h : p.2.1 = p.2.2) :
    ∀ K, roundIterate K p = p := by
  intro K
  have hfix : rollFun p = p := by
    obtain ⟨a, b, c⟩ := p
    have h' : b = c := h
    subst h'
    simp [rollFun, realStep]
  induction K with
  | zero => rfl
  | succ K ih => rw [roundIterate_succ, ih, hfix]

/-! ## 3. 跑满 `K` 圈后的形状：状态段 / 参数区 / 收数带逐字 -/

/-- **状态段正规形**（`stateIn_nf` 的写法）：`k ≥ 1` 圈后段子长这样。 -/
theorem stateIn_roll_nf (n q k : ℕ) :
    stateIn (n + q - k) k k
      = hz :: (List.replicate k hw ++ hz :: (List.replicate (k + 1) ho
          ++ List.replicate (n + q - k) hz)) :=
  PvsNP.RoundDrv.stateIn_nf (n + q - k) k k

/-- **状态段长度逐字**：`n+q+k+3`（= 入口 `stateIn n q k` 的长度），`k` 圈不变
（前提 `k ≤ n+q`，即 `WallRoundH` 的 `hc`）。 -/
theorem stateIn_roll_length (n q k : ℕ) (hk : k ≤ n + q) :
    (stateIn (n + q - k) k k).length = n + q + k + 3 := by
  rw [stateIn_roll_nf]
  simp [List.length_append]
  omega

/-- **带长不变**（前提 `k ≤ n+q`）：跑 `k` 圈不涨不缩带子。 -/
theorem stateIn_roll_length_eq (n q k : ℕ) (hk : k ≤ n + q) :
    (stateIn (n + q - k) k k).length = (stateIn n q k).length := by
  rw [stateIn_roll_length n q k hk, PvsNP.RoundDrv.stateIn_length]

/-- **收数带形也不随圈数变**：`stateOut` 两边同形（前提 `k ≤ n+q`）。
`stateOut (n+q-k) k k` 与 `stateOut n q k` 逐字相等 —— 即第 ④ 段（`cntRearmTM`）的入口
带子在每一圈都一样，圈数只推三元组的第一分量。 -/
theorem stateOut_roll (n q k : ℕ) (hk : k ≤ n + q) :
    stateOut (n + q - k) k k = stateOut n q k := by
  rw [stateOut_eq_rearmTape, stateOut_eq_rearmTape, Nat.sub_add_cancel hk]

/-- **参数区不动**：`pRegion` 只认第三分量（`q'' = k`），滚动不动它。 -/
theorem pRegion_roll (W g' n q k : ℕ) (d : Dir) :
    PvsNP.UniformStep.pRegion W g' (realStep n q k).2.2 d
      = PvsNP.UniformStep.pRegion W g' k d := by
  rw [realStep_thd]

/-- 参数区接回：`pRegionC W g' 0 k d = pRegion W g' k d`（`WallRoundH.wallToWall_region`）。 -/
theorem pRegionC_roll (W g' k : ℕ) (d : Dir) :
    pRegionC W g' 0 k d = PvsNP.UniformStep.pRegion W g' k d :=
  pRegionC_zero W g' k d

/-! ## 4. 机器级：跑 `K` 圈 = `costSum` 步（圈入口带形族） -/

/-- 一圈的入口格局族：左带 = 状态段 `stateIn (三元组)`、读头在墙 `hs`，
右带 = `reg`（模拟区 ++ 参数区 ++ 尾部，本文件原样带着走）。状态标签外部给，
因为一圈由四台机分工，最终装配会把它裹成一台整圈机。 -/
def wallEntry {Q : Type} (s : Q) (p : ℕ × ℕ × ℕ) (reg : List ΓH) : Cfg Q ΓH :=
  ⟨s, stateIn p.1 p.2.1 p.2.2, hs, reg⟩

@[simp] theorem wallEntry_fst {Q : Type} (s : Q) (p : ℕ × ℕ × ℕ) (reg : List ΓH) :
    (wallEntry s p reg).left = stateIn p.1 p.2.1 p.2.2 := rfl

/-- 第 `r` 圈入口的状态段（`r ≥ 1` 时就是正规形）。 -/
theorem wallEntry_tail {Q : Type} (s : Q) (reg : List ΓH) (n q k r : ℕ) (hr : 1 ≤ r) :
    wallEntry s (roundIterate r (n, q, k)) reg
      = wallEntry s (realStep n q k) reg := by
  rw [roundIterate_closed (n, q, k) r hr]
  rfl

/-- **② 机器级主定理**：给定每圈都从第 `r` 圈入口走 `cost r` 步到第 `r+1` 圈入口
（这一条最终由 `WallRoundH.wallToWall_run` 逐圈供给），则 `costSum cost K` 步后
停在**第 `K` 圈入口**。对 `K` 归纳，纯 `TM.run_add` 记账，与机器无关。 -/
theorem roundIterate_run {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q) (reg : List ΓH)
    (n q k : ℕ) (cost : ℕ → ℕ)
    (h : ∀ r, R.run (cost r) (wallEntry s (roundIterate r (n, q, k)) reg)
      = wallEntry s (roundIterate (r + 1) (n, q, k)) reg) :
    ∀ K, R.run (PvsNP.StepLoopH.costSum cost K) (wallEntry s (n, q, k) reg)
      = wallEntry s (roundIterate K (n, q, k)) reg := by
  intro K
  induction K with
  | zero => rfl
  | succ K ih =>
    show R.run (PvsNP.StepLoopH.costSum cost K + cost K) (wallEntry s (n, q, k) reg)
      = wallEntry s (roundIterate (K + 1) (n, q, k)) reg
    rw [TM.run_add, ih, h K, roundIterate_succ]

/-- **② 闭式收口**：`K ≥ 1` 圈后入口带形逐字 = `stateIn (n+q-k) k k`（`k ≤ n+q`）。 -/
theorem roundIterate_run_closed {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q)
    (reg : List ΓH) (n q k : ℕ) (cost : ℕ → ℕ)
    (h : ∀ r, R.run (cost r) (wallEntry s (roundIterate r (n, q, k)) reg)
      = wallEntry s (roundIterate (r + 1) (n, q, k)) reg)
    (K : ℕ) (hK : 1 ≤ K) :
    R.run (PvsNP.StepLoopH.costSum cost K) (wallEntry s (n, q, k) reg)
      = ⟨s, stateIn (n + q - k) k k, hs, reg⟩ := by
  rw [roundIterate_run R s reg n q k cost h K]
  rw [roundIterate_closed_explicit K n q k hK]
  rfl

/-- **③ 完整形状**（最终装配要的那一条）：跑满 `K ≥ 1` 圈后 ——

* 状态段 = `stateIn (n+q-k) k k`（正规形见 `stateIn_roll_nf`，带长 `n+q+k+3`）；
* 参数区 = `pRegion W g' k d`（**原封不动**：`pRegionC W g' 0 k d = pRegion W g' k d`）；
* 读头在墙 `hs`，模拟区/尾部 `reg` 原样。

一条式子把「状态段推一格、参数区不动」说全，接下一圈/接收尾都靠它。 -/
theorem rounds_full_shape {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q)
    (W g' u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH) (n q k : ℕ) (cost : ℕ → ℕ)
    (h : ∀ r, R.run (cost r)
        (wallEntry s (roundIterate r (n, q, k))
          (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegionC W g' 0 k Dir.right ++ hz :: rest)))
      = wallEntry s (roundIterate (r + 1) (n, q, k))
          (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegionC W g' 0 k Dir.right ++ hz :: rest)))
    (K : ℕ) (hK : 1 ≤ K) :
    R.run (PvsNP.StepLoopH.costSum cost K)
        (wallEntry s (n, q, k)
          (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegionC W g' 0 k Dir.right ++ hz :: rest)))
      = ⟨s, stateIn (n + q - k) k k, hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (PvsNP.UniformStep.pRegion W g' k Dir.right ++ hz :: rest)⟩ := by
  rw [roundIterate_run_closed R s _ n q k cost h K hK, pRegionC_zero]

/-! ## 5. 接预算钟 `StepLoopH.blh3_budget_joint`

`blh3_budget_joint` 的记账和我们这条滚动**同型**：都是一格一格吃、总量守恒

* 它：从 `c0` 格已消耗 + `n0` 格预算出发，走 `g ≤ n0` 圈 ⇒ 已消耗 `c0+g`、剩 `n0-g`，
  步数闭式 `g * (4*q+12) + 2*c0*g + g*(g-1)`（`budgetCostSum`）；
* 我们：`n+q` 是总量，三元组第一分量从 `n` 走到 `n+q-k`，第三分量 `k` 就是「本圈吃掉的
  预算/计数」——`realStep_key` 就是它的守恒律。

所以最终装配把**圈数 `K` 取成预算钟的预算格数 `n0`**（`c0 = 0` 起步）时，两边步数闭式
**逐字是同一条式子**（`rounds_cost_eq_budget`）：`K*(4q+12) + K*(K-1)`。下面三条把接口钉死。 -/

/-- **③ 步数闭式对接**：把每圈成本取成预算钟的 `budgetCost q 0`，`K` 圈总成本 = 
`blh3_budget_joint` 在 `c0 = 0`、`n0 = K` 时的步数（`budgetCostSum` 逐字）。 -/
theorem rounds_cost_eq_budget (q K : ℕ) :
    PvsNP.StepLoopH.costSum (PvsNP.StepLoopH.budgetCost q 0) K
      = K * (4 * q + 12) + K * (K - 1) := by
  rw [PvsNP.StepLoopH.budgetCostSum]
  omega

/-- **③ 预算圈数 ⇔ 滚动圈数**：预算钟走 `K` 圈的步数，正是我们的 `roundIterate_run` 在
`cost := budgetCost q 0` 下的步数 —— 一条 `run` 等式把两个接口焊在一起。 -/
theorem rounds_budget_joint_shape {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q)
    (reg : List ΓH) (n q k K : ℕ)
    (h : ∀ r, R.run (PvsNP.StepLoopH.budgetCost q 0 r)
        (wallEntry s (roundIterate r (n, q, k)) reg)
      = wallEntry s (roundIterate (r + 1) (n, q, k)) reg)
    (hK : 1 ≤ K) :
    R.run (K * (4 * q + 12) + K * (K - 1)) (wallEntry s (n, q, k) reg)
      = ⟨s, stateIn (n + q - k) k k, hs, reg⟩ := by
  rw [← rounds_cost_eq_budget q K]
  exact roundIterate_run_closed R s reg n q k (PvsNP.StepLoopH.budgetCost q 0) h K hK

/-- **③ 接 `RoundSystem.gRounds_run` 的槽位**：若整圈机的入口带形恰是 `wallEntry (轨)`,
则 `g` 圈后 `loopCfg` = `stateIn (轨 g)`，总步数 = `g*(steps+hsteps)`。最终装配只要把
一圈机的 `entry` 字段填成这条轨即可直接套 `gRounds_run`。 -/
theorem rounds_via_roundSystem {Q : Type} [DecidableEq Q]
    (S : PvsNP.StepLoopH.RoundSystem Q) (s : Q) (reg : List ΓH) (n q k : ℕ)
    (h : ∀ r, S.entry r = wallEntry s (roundIterate r (n, q, k)) reg) (g : ℕ) :
    S.loopCfg g = wallEntry s (roundIterate g (n, q, k)) reg
      ∧ S.R.run S.steps (S.loopCfg g) = S.exit g
      ∧ S.totalSteps g = g * S.steps + g * S.hsteps := by
  obtain ⟨h1, h2, h3⟩ := PvsNP.StepLoopH.RoundSystem.gRounds_run S g
  exact ⟨by rw [h1, h g], h2, h3⟩

/-! ## 6. 第三处缺口：模拟区的「标记搬块」（只对账，不建机）

一圈入口要 `headcell W v ++ cell W u`（标记在 `v` 块），出口给
`cell W g' ++ headcell W u`（标记在 `u` 块）。两块只差首符号（`hz` vs `hhd`），
所以迭代还差一条**搬标记**腿 `cell a ++ headcell b ↦ headcell a ++ cell b`。
下面把这块对账钉死：两块**不同**（`cell_ne_headcell`）、但**等长**（空间中性）。 -/

/-- 块的两个标记符号不同：`cell` 头是 `hz`、`headcell` 头是 `hhd`。 -/
theorem cell_ne_headcell (W v : ℕ) : cell W v ≠ headcell W v := by
  intro h
  have h2 : (hz : ΓH) = hhd := by simpa [cell, headcell] using congrArg List.head? h
  exact absurd h2 (by decide)

/-- 单块长度都是 `W`（`v+2 ≤ W`）。 -/
theorem headcell_length (W v : ℕ) (h : v + 2 ≤ W) : (headcell W v).length = W := by
  rw [headcell, List.length_cons, PvsNP.ApplyTM.cbody_length W v h]
  omega

/-- **搬标记是空间中性的**：`headcell a ++ cell b` 与 `cell a ++ headcell b` 等长
（都是 `2W`）—— 所以补这条腿不破空间账，只需 `2W` 步量级。 -/
theorem marker_swap_length (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    (headcell W a ++ cell W b).length = (cell W a ++ headcell W b).length := by
  rw [List.length_append, List.length_append,
    headcell_length W a ha, PvsNP.ApplyTM.cell_length W a ha,
    headcell_length W b hb, PvsNP.ApplyTM.cell_length W b hb]

end RoundIterate
end PvsNP

#print axioms PvsNP.RoundIterate.realStep_key
#print axioms PvsNP.RoundIterate.realStep_precond
#print axioms PvsNP.RoundIterate.rollFun_idem
#print axioms PvsNP.RoundIterate.roundIterate_closed
#print axioms PvsNP.RoundIterate.roundIterate_canonical
#print axioms PvsNP.RoundIterate.stateIn_roll_length
#print axioms PvsNP.RoundIterate.stateOut_roll
#print axioms PvsNP.RoundIterate.roundIterate_run
#print axioms PvsNP.RoundIterate.rounds_full_shape
#print axioms PvsNP.RoundIterate.rounds_cost_eq_budget
#print axioms PvsNP.RoundIterate.rounds_budget_joint_shape
#print axioms PvsNP.RoundIterate.rounds_via_roundSystem
#print axioms PvsNP.RoundIterate.marker_swap_length
