import PvsNP.RoundLoop
import PvsNP.SegTransport

/-!
# P30 第十一棒 B：`g` 圈循环外壳（抽象版）`StepLoopH`

入口形状 / 步数见三条主定理：`gRounds_run`（抽象 `g` 圈，步数 = 圈数 × 每圈步数
+ 交接次数 × 每次交接步数，见 `totalSteps`）、`blh3_budget_joint`（预算格递减 +
一圈推进的联合归纳）、`exitSplit_halt_run`（预算耗尽后一步停机、真假两出口逐字）。

三块内容：

1. **抽象圈机框架** `RoundSystem`：一台「一圈机」`R`（入口带形 `entry k` → 出口带形
   `exit k`，同族、`steps` 步、途中不停机）+ 一台「交接机」`T`（`exit k` → `entry (k+1)`，
   `hsteps` 步、途中不停机）。对圈数 `g` 归纳得 `gRounds_run`：出口 = 第 `g` 圈的带形，
   总步数 `totalSteps`。机器级再拼一层 `roundSeq_run`（`TM.seq`：一圈 + 一次交接 =
   一台复合机，成本 `steps + 1 + hsteps`）。`SegTransport` 的搬段机是这个交接槽的候选
   实现（`segTransport_roundtrip`），本文件只认槽位、不选实现。

2. **预算钟接入**：`BudgetLoopH3.blh3_round_cont` 的每回合接力与第 1 块合成一条联合
   归纳 `blh3_budget_joint`：从 `c0` 个已消耗格、`n0` 格预算出发，走 `g ≤ n0` 圈后
   已消耗 `c0 + g`、预算剩 `n0 - g`；步数闭式见 `budgetCostSum`（成本序列 `budgetCost`）。
   变成本的一般形状由 `varRounds_run` / `varCfg` / `costSum` 给出。

3. **出口**：`RoundLoop.exitSplitTM` 接在耗尽点后面：`exitSplit_halt_run`（一步停机、
   `left/head/right` 三条逐字、接受 ⟺ 格是 `ho`、拒绝 ⟺ 格不是 `ho`）；再给整段
   `blh3_exhaust_then_exit`（`BudgetLoopH3.blh3_reject_exhaust` 的出口带子原样交给分流机，
   一步停、三条逐字、两出口之一）。换手只是「同带子换状态」，见 `handoff` / `exitEntry`。

零 sorry、零 admit；不改任何已绿件。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace PvsNP
namespace StepLoopH

open PvsNP.HeadTM3 (ΓH hz ho hx hw hs)

/-! ## 0. 工具：不停机 ⟺ 两个出口都不在；换手 -/

/-- `¬ M.halted c` 拆成两条状态不等式（`TM.halted` 是析取）。 -/
theorem not_halted_pair {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (c : Cfg Q ΓH)
    (h : ¬ M.halted c) : c.state ≠ M.accept ∧ c.state ≠ M.reject := by
  constructor
  · intro hh; exact h (Or.inl hh)
  · intro hh; exact h (Or.inr hh)

/-- 换手：同一条带子，状态换成 `T.start`（交接机 / 分流机的落点）。 -/
def handoff {Q : Type} (T : TM Q ΓH) (c : Cfg Q ΓH) : Cfg Q ΓH :=
  ⟨T.start, c.left, c.head, c.right⟩

/-! ## 1. 抽象圈机框架：`RoundSystem` 与 `gRounds_run` -/

/-- 抽象「圈系统」：一圈机 `R` + 交接机 `T`，入口/出口带形同族。

* 入口 / 出口带形字段 entry k / exit k（entry 的状态恒为 `R.start`，
  这是「机器级一圈」可重入的前提，见 `roundSeq_run`）；
* 一圈三字段 round_run / round_accept / round_noHalt：一圈恰好 steps 步、停在 `R.accept`、
  途中不停机；
* blank_eq 字段：两台机空格一致（`TM.seq` 的拼装前提）；
* 交接两字段 hand_run / hand_noHalt：交接从 `T.start` 起步（`handoff`，即 `TM.seq`
  的交接落点），恰好 hsteps 步回到下一圈入口，途中不停机。 -/
structure RoundSystem (Q : Type) [DecidableEq Q] where
  /-- 一圈机 -/
  R : TM Q ΓH
  /-- 交接机 -/
  T : TM Q ΓH
  /-- 每圈步数 -/
  steps : ℕ
  /-- 每次交接步数 -/
  hsteps : ℕ
  /-- 第 `k` 圈入口带形 -/
  entry : ℕ → Cfg Q ΓH
  /-- 第 `k` 圈出口带形 -/
  exit : ℕ → Cfg Q ΓH
  /-- 两台机空格一致 -/
  blank_eq : R.blank = T.blank
  /-- 入口状态恒为 `R.start`（一圈机可重入） -/
  entry_start : ∀ k, (entry k).state = R.start
  /-- 一圈：`steps` 步，入口 → 出口 -/
  round_run : ∀ k, R.run steps (entry k) = exit k
  /-- 一圈的出口在 `R.accept` 上 -/
  round_accept : ∀ k, (exit k).state = R.accept
  /-- 一圈途中不停机 -/
  round_noHalt : ∀ k j, j < steps → ¬ R.halted (R.run j (entry k))
  /-- 交接：`exit k` 的带子从 `T.start` 起步，`hsteps` 步到下一圈入口 -/
  hand_run : ∀ k, T.run hsteps (handoff T (exit k)) = entry (k + 1)
  /-- 交接途中不停机 -/
  hand_noHalt : ∀ k j, j < hsteps → ¬ T.halted (T.run j (handoff T (exit k)))

namespace RoundSystem

variable {Q : Type} [DecidableEq Q]

/-- 第 `k` 圈入口（沿「一圈 + 一次交接」的链走到的那一格）。 -/
def loopCfg (S : RoundSystem Q) : ℕ → Cfg Q ΓH
  | 0 => S.entry 0
  | k + 1 => S.T.run S.hsteps (handoff S.T (S.R.run S.steps (S.loopCfg k)))

/-- 总步数：圈数 × 每圈步数 + 交接次数 × 每次交接步数。 -/
def totalSteps (S : RoundSystem Q) (g : ℕ) : ℕ := g * S.steps + g * S.hsteps

theorem loopCfg_zero (S : RoundSystem Q) : S.loopCfg 0 = S.entry 0 := rfl

theorem loopCfg_succ (S : RoundSystem Q) (k : ℕ) :
    S.loopCfg (k + 1) = S.T.run S.hsteps (handoff S.T (S.R.run S.steps (S.loopCfg k))) := rfl

/-- `loopCfg` 逐点等于入口带形（对 `k` 归纳；本文件所有圈数归纳的骨架）。 -/
theorem loopCfg_entry (S : RoundSystem Q) : ∀ k, S.loopCfg k = S.entry k
  | 0 => rfl
  | k + 1 => by
    rw [loopCfg_succ, loopCfg_entry S k, S.round_run k, S.hand_run k]

/-- **一圈接一圈的步进**：第 `k+1` 圈入口 = 第 `k` 圈出口过一遍交接机。 -/
theorem loopCfg_succ_exit (S : RoundSystem Q) (k : ℕ) :
    S.loopCfg (k + 1) = S.T.run S.hsteps (handoff S.T (S.exit k)) := by
  rw [loopCfg_succ, loopCfg_entry S k, S.round_run k]

/-- **`g` 圈归纳主定理**：入口 = 第 `g` 圈入口、出口 = 第 `g` 圈的带形，
总步数 = `totalSteps g`（= 圈数 × 每圈步数 + 圈数 × 每次交接步数）。 -/
theorem gRounds_run (S : RoundSystem Q) (g : ℕ) :
    S.loopCfg g = S.entry g
      ∧ S.R.run S.steps (S.loopCfg g) = S.exit g
      ∧ S.totalSteps g = g * S.steps + g * S.hsteps := by
  refine ⟨loopCfg_entry S g, ?_, rfl⟩
  rw [loopCfg_entry S g, S.round_run g]

/-- 归纳步：`(g+1)` 圈的总步数 = `g` 圈 + 一圈 + 一次交接。 -/
theorem totalSteps_succ (S : RoundSystem Q) (g : ℕ) :
    S.totalSteps (g + 1) = S.totalSteps g + (S.steps + S.hsteps) := by
  unfold totalSteps; ring

/-- 圈内不停机（任意一圈）。 -/
theorem loop_round_noHalt (S : RoundSystem Q) (k j : ℕ) (h : j < S.steps) :
    ¬ S.R.halted (S.R.run j (S.loopCfg k)) := by
  rw [loopCfg_entry S k]
  exact S.round_noHalt k j h

/-- 交接中不停机（任意一次）。 -/
theorem loop_hand_noHalt (S : RoundSystem Q) (k j : ℕ) (h : j < S.hsteps) :
    ¬ S.T.halted (S.T.run j (handoff S.T (S.exit k))) :=
  S.hand_noHalt k j h

/-- 单圈推进子：一圈 + 一次交接（成本 `steps` + `hsteps` 步）。 -/
def oneRound (S : RoundSystem Q) (c : Cfg Q ΓH) : Cfg Q ΓH :=
  S.T.run S.hsteps (handoff S.T (S.R.run S.steps c))

/-- **整圈循环 = 单圈推进子的 `g` 次迭代**（与 `loopCfg` 是同一个东西的两种说法）。 -/
theorem gRounds_iterate (S : RoundSystem Q) (g : ℕ) :
    S.loopCfg g = (S.oneRound^[g]) (S.entry 0) := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-! ### 机器级一圈：`TM.seq` 拼装（一台机 = 一圈 + 一次交接） -/

/-- 把 `Q` 侧格局抬进复合机的 `inl`（一圈机入口）。 -/
def up (S : RoundSystem Q) (c : Cfg Q ΓH) : Cfg (Q ⊕ Q) ΓH :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 把 `Q` 侧格局抬进复合机的 `inr`（交接机出口）。 -/
def upInr (S : RoundSystem Q) (c : Cfg Q ΓH) : Cfg (Q ⊕ Q) ΓH :=
  ⟨Sum.inr c.state, c.left, c.head, c.right⟩

/-- **`TM.seq` 拼装的一圈**：复合机 `R.seq T` 从 `inl` 入口走 `steps + 1 + hsteps` 步
（一圈 + 交接 + 交接那一步）回到 `inr` 下一圈入口，带形逐字 = `entry (k+1)`。 -/
theorem roundSeq_run (S : RoundSystem Q) (k : ℕ) :
    (S.R.seq S.T).run (S.steps + 1 + S.hsteps) (S.up (S.entry k))
      = S.upInr (S.entry (k + 1)) := by
  have h := PvsNP.TM.seq_run_accept_from' (M := S.R) (N := S.T) S.blank_eq
    (S.entry k) (S.exit k) (t := S.steps) (S.round_run k)
    (fun i hi => not_halted_pair S.R _ (S.round_noHalt k i hi))
    (S.round_accept k) S.hsteps
    (fun i hi => not_halted_pair S.T _ (S.hand_noHalt k i hi))
  show (S.R.seq S.T).run (S.steps + 1 + S.hsteps)
      ⟨Sum.inl (S.entry k).state, (S.entry k).left, (S.entry k).head, (S.entry k).right⟩
    = ⟨Sum.inr (S.entry (k + 1)).state, (S.entry (k + 1)).left, (S.entry (k + 1)).head,
        (S.entry (k + 1)).right⟩
  have hh := S.hand_run k
  simp only [handoff] at hh
  rw [h, hh]

end RoundSystem

/-! ## 2. 变成本循环：`varCfg` / `costSum` / `varRounds_run` -/

/-- 变成本循环的第 `k` 圈入口（第 `i` 圈成本 `cost i`）。 -/
def varCfg {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cost : ℕ → ℕ)
    (entry : ℕ → Cfg Q ΓH) : ℕ → Cfg Q ΓH
  | 0 => entry 0
  | k + 1 => R.run (cost k) (varCfg R cost entry k)

/-- 前 `k` 圈的总成本。 -/
def costSum (cost : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => costSum cost k + cost k

/-- 变成本循环的第 `k` 圈入口就是 `entry k`。 -/
theorem varCfg_eq {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cost : ℕ → ℕ)
    (entry : ℕ → Cfg Q ΓH) (hR : ∀ k, R.run (cost k) (entry k) = entry (k + 1)) :
    ∀ k, varCfg R cost entry k = entry k
  | 0 => rfl
  | k + 1 => by rw [varCfg, varCfg_eq R cost entry hR k, hR k]

/-- **变成本 `g` 圈**：成本序列一致时，`costSum cost g` 步把入口送到第 `g` 圈入口。 -/
theorem varRounds_run {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cost : ℕ → ℕ)
    (entry : ℕ → Cfg Q ΓH) (hR : ∀ k, R.run (cost k) (entry k) = entry (k + 1)) :
    ∀ g, R.run (costSum cost g) (entry 0) = entry g
  | 0 => rfl
  | g + 1 => by
    show R.run (costSum cost g + cost g) (entry 0) = entry (g + 1)
    rw [TM.run_add, varRounds_run R cost entry hR g, hR g]

/-- 预算钟的成本序列（`BudgetLoopH3.blh3_round_cont` 的步数形状）。 -/
def budgetCost (q c0 : ℕ) : ℕ → ℕ := fun i => 4 * q + 2 * (c0 + i) + 12

/-- `g * (g-1) + g = g * g`（`+g` 形式的闭式是 `budgetCostSum` 的干净版本）。 -/
theorem mul_pred_add_self (g : ℕ) : g * (g - 1) + g = g * g := by
  cases g with
  | zero => simp
  | succ k =>
    have h : k + 1 - 1 = k := by omega
    rw [h]; ring

/-- `budgetCost` 前缀和的 `+g` 形式（归纳全程无自然数减法）。 -/
theorem budgetCostSum_add (q c0 : ℕ) : ∀ g,
    costSum (budgetCost q c0) g + g = g * (4 * q + 12) + 2 * c0 * g + g * g
  | 0 => by simp [costSum]
  | g + 1 => by
    show costSum (budgetCost q c0) g + budgetCost q c0 g + (g + 1)
      = (g + 1) * (4 * q + 12) + 2 * c0 * (g + 1) + (g + 1) * (g + 1)
    have ih := budgetCostSum_add q c0 g
    have hcost : budgetCost q c0 g = 4 * q + 2 * (c0 + g) + 12 := rfl
    rw [hcost]
    have : costSum (budgetCost q c0) g + (4 * q + 2 * (c0 + g) + 12) + (g + 1)
        = (costSum (budgetCost q c0) g + g) + (4 * q + 2 * (c0 + g) + 12) + 1 := by ring
    rw [this, ih]
    ring

/-- `budgetCost` 前缀和闭式（与 `BudgetLoopH3.blh3_consume_from` 的步数闭式一致）。 -/
theorem budgetCostSum (q c0 : ℕ) (g : ℕ) :
    costSum (budgetCost q c0) g = g * (4 * q + 12) + 2 * c0 * g + g * (g - 1) := by
  have h := budgetCostSum_add q c0 g
  have h2 : g * g = g * (g - 1) + g := (mul_pred_add_self g).symm
  rw [h2] at h
  have h3 : (costSum (budgetCost q c0) g + g)
      = (g * (4 * q + 12) + 2 * c0 * g + g * (g - 1)) + g := by
    rw [h]; ring
  exact Nat.add_right_cancel h3

/-! ## 3. 预算格递减 + 一圈推进：`blh3` 的联合归纳 -/

open PvsNP.BudgetLoopH2 PvsNP.BudgetLoopH3

variable {a r : ℕ}

/-- 预算格递减的归纳步算术：`(g+1)` 圈 = `g` 圈 + 第一个未消耗格上的那圈。 -/
theorem budget_step_arith (c0 q g : ℕ) :
    (g + 1) * (4 * q + 12) + 2 * c0 * (g + 1) + (g + 1) * ((g + 1) - 1)
      = (g * (4 * q + 12) + 2 * c0 * g + g * (g - 1))
        + (4 * q + 2 * (c0 + g) + 12) := by
  have hs : costSum (budgetCost q c0) (g + 1)
      = costSum (budgetCost q c0) g + budgetCost q c0 g := rfl
  rw [budgetCostSum q c0 (g + 1), budgetCostSum q c0 g] at hs
  have hc : budgetCost q c0 g = 4 * q + 2 * (c0 + g) + 12 := rfl
  rw [hc] at hs
  exact hs

/-- **预算格递减 + 一圈推进（联合归纳）**：从 `c0` 个已消耗格、`n0` 格预算出发，
走 `g ≤ n0` 圈后：已消耗 `c0 + g` 格、预算剩 `n0 - g` 格，带形仍在同族里
（第 ④ 段的交接机 `SegTransport` 就是在这种带形上把状态段搬边）。

步数闭式见 `budgetCostSum`（成本序列就是 `budgetCost`）。 -/
theorem blh3_budget_joint (c0 n0 q : ℕ) (hne : q ≠ a) (hne2 : q ≠ r) (L0 t : List ΓH)
    (g : ℕ) (hg : g ≤ n0) :
    (budgetLoopH3 a r).run (g * (4 * q + 12) + 2 * c0 * g + g * (g - 1))
        ⟨Sum.inl (PvsNP.ChkStateH.QCS.p1 ⟨0, by omega⟩),
          List.replicate c0 hz ++ List.replicate n0 hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (PvsNP.ChkStateH.QCS.p1 ⟨0, by omega⟩),
          List.replicate (c0 + g) hz ++ List.replicate (n0 - g) hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩ := by
  induction g with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
    rfl
  | succ g ih =>
    have hg' : g ≤ n0 := by omega
    have hprev := ih hg'
    have hsplit := budget_step_arith c0 q g
    rw [hsplit, TM.run_add, hprev]
    have hstep := PvsNP.BudgetLoopH3.blh3_round_cont (a := a) (r := r)
      (c0 + g) (n0 - g) q (by omega) hne hne2 L0 t
    rw [hstep]
    simp only [show c0 + g + 1 = c0 + (g + 1) from by omega,
      show n0 - g - 1 = n0 - (g + 1) from by omega]

/-- **预算走完**：`n0` 圈后到达 `BudgetLoopH3.blh3_exhaust` 的入口形状（预算全 `hz`）。 -/
theorem blh3_budget_done (c0 n0 q : ℕ) (hne : q ≠ a) (hne2 : q ≠ r) (L0 t : List ΓH) :
    (budgetLoopH3 a r).run (n0 * (4 * q + 12) + 2 * c0 * n0 + n0 * (n0 - 1))
        ⟨Sum.inl (PvsNP.ChkStateH.QCS.p1 ⟨0, by omega⟩),
          List.replicate c0 hz ++ List.replicate n0 hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (PvsNP.ChkStateH.QCS.p1 ⟨0, by omega⟩),
          List.replicate (c0 + n0) hz ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩ := by
  have h := blh3_budget_joint (a := a) (r := r) c0 n0 q hne hne2 L0 t n0 le_rfl
  simpa using h

/-! ## 4. 出口：耗尽 ⇒ 一步停机 + 真假两出口逐字 -/

open PvsNP.RoundLoop

/-- 分流机入口：同一条带子，状态换成 `0`（`exitSplitTM` 的读态）。 -/
def exitEntry (L : List ΓH) (g : ΓH) (Rr : List ΓH) : Cfg (Fin 3) ΓH := ⟨0, L, g, Rr⟩

theorem exitEntry_state (L : List ΓH) (g : ΓH) (Rr : List ΓH) :
    (exitEntry L g Rr).state = (0 : Fin 3) := rfl

/-- **耗尽 ⇒ 停机 + 真假两出口逐字**：分流机从读态走一步必停；`left/head/right`
三条逐字不动；接受 ⟺ 读完的格是 `ho`，拒绝 ⟺ 不是 `ho`。 -/
theorem exitSplit_halt_run (L : List ΓH) (g : ΓH) (Rr : List ΓH) :
    exitSplitTM.halted (exitSplitTM.run 1 (exitEntry L g Rr))
      ∧ (exitSplitTM.run 1 (exitEntry L g Rr)).left = L
      ∧ (exitSplitTM.run 1 (exitEntry L g Rr)).head = g
      ∧ (exitSplitTM.run 1 (exitEntry L g Rr)).right = Rr
      ∧ ((exitSplitTM.run 1 (exitEntry L g Rr)).state = (1 : Fin 3) ↔ g = ho)
      ∧ ((exitSplitTM.run 1 (exitEntry L g Rr)).state = (2 : Fin 3) ↔ g ≠ ho) := by
  simp only [exitEntry]
  have hd := exitSplit_drain L g Rr
  refine ⟨exitSplit_halts_one L g Rr, hd.1, hd.2.1, hd.2.2.1, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hne
      have h2 := hd.2.2.2.2 hne
      rw [h2] at h
      exact absurd h (by decide)
    · intro hg
      exact hd.2.2.2.1 hg
  · constructor
    · intro h
      by_contra hh
      have h1 := hd.2.2.2.1 hh
      rw [h1] at h
      exact absurd h (by decide)
    · intro hg
      exact hd.2.2.2.2 hg

/-- **预算耗尽 → 分流出口**：`blh3` 跑到预算尽（`BudgetLoopH3.blh3_reject_exhaust`
的出口），同一段带子交给分流机：一步停机、三条逐字、落在一个出口上。 -/
theorem blh3_exhaust_then_exit (g q : ℕ) (hne : q ≠ a) (hne2 : q ≠ r) (L0 t : List ΓH) :
    (budgetLoopH3 a r).run (g * (4 * q + 12) + g * (g - 1) + (4 * q + g + 11))
        ⟨Sum.inl (PvsNP.ChkStateH.QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inr 3, L0, ho, List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t)⟩
    ∧ exitSplitTM.halted
        (exitSplitTM.run 1 (exitEntry L0 ho
          (List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t))))
    ∧ (exitSplitTM.run 1 (exitEntry L0 ho
          (List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t)))).left = L0
    ∧ (exitSplitTM.run 1 (exitEntry L0 ho
          (List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t)))).head = ho
    ∧ (exitSplitTM.run 1 (exitEntry L0 ho
          (List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t)))).right
        = List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t)
    ∧ ((exitSplitTM.run 1 (exitEntry L0 ho
          (List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t)))).state = (1 : Fin 3)
        ∨ (exitSplitTM.run 1 (exitEntry L0 ho
          (List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t)))).state
          = (2 : Fin 3)) := by
  have hrun := PvsNP.BudgetLoopH3.blh3_reject_exhaust (a := a) (r := r) g q hne hne2 L0 t
  have hx := exitSplit_halt_run L0 ho
    (List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t))
  exact ⟨hrun, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
    exitSplit_dichotomy L0 ho _⟩

/-! ## 5. `decide` 实例 -/

/-- 耗尽后格是 `ho` ⇒ 一步接受，带子不动。 -/
theorem exitEntry_demo_ho :
    exitSplitTM.run 1 (exitEntry [hz, hx] ho [hw]) = ⟨(1 : Fin 3), [hz, hx], ho, [hw]⟩ := by
  decide

/-- 耗尽后格是 `hz` ⇒ 一步拒绝，带子不动。 -/
theorem exitEntry_demo_hz :
    exitSplitTM.run 1 (exitEntry [ho, hs] hz [hw, hx])
      = ⟨(2 : Fin 3), [ho, hs], hz, [hw, hx]⟩ := by
  decide

/-! ## 6. 公理审计 -/

#print axioms PvsNP.StepLoopH.not_halted_pair
#print axioms PvsNP.StepLoopH.RoundSystem.loopCfg_entry
#print axioms PvsNP.StepLoopH.RoundSystem.gRounds_run
#print axioms PvsNP.StepLoopH.RoundSystem.totalSteps_succ
#print axioms PvsNP.StepLoopH.RoundSystem.gRounds_iterate
#print axioms PvsNP.StepLoopH.RoundSystem.roundSeq_run
#print axioms PvsNP.StepLoopH.varRounds_run
#print axioms PvsNP.StepLoopH.budgetCostSum
#print axioms PvsNP.StepLoopH.blh3_budget_joint
#print axioms PvsNP.StepLoopH.blh3_budget_done
#print axioms PvsNP.StepLoopH.exitSplit_halt_run
#print axioms PvsNP.StepLoopH.blh3_exhaust_then_exit
#print axioms PvsNP.StepLoopH.exitEntry_demo_ho
#print axioms PvsNP.StepLoopH.exitEntry_demo_hz

end StepLoopH
end PvsNP
