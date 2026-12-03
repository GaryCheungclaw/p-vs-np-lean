/-
# L289 · `PSPACE ⊆ DSPACEStrict`：缺口拆到底，只剩「一台限步模拟器」

`AUDIT_REVIEW §2`（高风险 2）与 `PspaceOracle.lean §4` 把 `PSPACE ⊆ DSPACEStrict` 钉成
`PSPACEHalting`。本文件把这条义务再往下拆一层，并给出**新证完的数学核心**与**更窄的机器义务**：

## §1 超时 ⇒ 永不停机（限步模拟可以安全判拒）

* `never_halted_of_no_halt_configCount`：若一个空间 `S` 内的轨迹跑满 `configCount` 步
  **一次都没停**，那么它**永远**不停。（鸽笼重复 + `halts_within_budget`。）
  这就是「时钟模拟器超时后返回拒绝」的**正确性依据**：超时不是猜，是真判据。

## §2 任务点名要的两条引理

* `configCount_repeat`：空间 `S` 内的轨迹在 `configCount` 步内必出现重复格局。
* `acceptsInSpace_stabilizes`：任何 `T ≥ configCount` 的步数预算给出**同一个**接受判定。

## §3 缺口是真的（不能纯语义绕开）

`weakly_not_strictly_exists`：**显式机器 + 显式语言**，
`InSpaceWeakly` 成立而 `InSpaceStrictly` 不成立（死循环机，状态 `0` 永远打转）。
所以 `PSPACEHalting` 不是记账疏忽，是真实的「造机器」缺口。

## §4 缺口的最窄形式（本文件的主定理）

* `VerdictSimulates s`：存在一台**全停机**、空间 `|x|^d' + d'` 的机器，
  其接受判定与 `s.M` 在 `s` 自己的预算下**逐点相同**。
* `pspace_subset_dspaceStrict_of_verdictSim`：`(∀ s, VerdictSimulates s) ⇒ PSPACE ⊆ DSPACEStrict`。
* `pspaceHalting_iff_verdictSim`：**该义务与 `PSPACEHalting` 等价** —— 即在这条路线上
  不可能再弱（任何足以推出结论的假设都 ≥ 它），但它的形式**最窄**：没有 `steps`、
  没有 `hfit`、没有逐步空间账，只剩「一台全停机机器 + 判定一致」两件事。
* `verdictSim_pad`：该义务可以**免费正规化**到 `K, M' ≥ 3`（状态/字母表至少 3），
  和 `Budget.lean` 的枚举预算口径对齐 —— 交给下一轮造机器的人时不必自己垫字母表。

判据：零 sorry / 零 admit / 零 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

import PvsNP.PspaceOracle
import PvsNP.TimeBridge

namespace PvsNP

/-! ## §1 超时 ⇒ 永不停机 -/

/-- **超时 ⇒ 永不停机**：空间压在 `S` 内、跑满 `configCount k m S` 步都没停过，
则这台机器在该输入上**永远**不会停机。

证明只用两条已有事实：鸽笼（`exists_repeat_of_space`）给出重复格局 `i < j ≤ configCount`，
时间桥（`halts_within_budget`）说明「若某步停机，则在预算内就停」——与「预算内没停」矛盾。 -/
theorem never_halted_of_no_halt_configCount {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (S : ℕ)
    (hspace : ∀ i, i ≤ configCount k m S → (M.run i (M.init x)).space ≤ S)
    (hno : ∀ i, i ≤ configCount k m S → ¬ M.halted (M.run i (M.init x))) :
    ∀ t, ¬ M.halted (M.run t (M.init x)) := by
  obtain ⟨i, j, hij, hjN, hrep⟩ := exists_repeat_of_space M (M.init x) hspace
  have hp : 0 < j - i := by omega
  have hone : i + (j - i) = j := Nat.add_sub_cancel' (le_of_lt hij)
  have hrep' : M.run i (M.init x) = M.run (i + (j - i)) (M.init x) := by
    rw [hone]; exact hrep
  have hbudget : i + (j - i) ≤ configCount k m S := by rw [hone]; exact hjN
  intro t ht
  obtain ⟨t', ht', hhalt, -⟩ :=
    halts_within_budget M hp hbudget hrep' (t := t) (h := ht)
  exact hno t' ht' hhalt

/-! ## §2 任务点名要的两条引理 -/

/-- **`configCount` 步内必重复**（鸽笼，包一层名字）：空间 `S` 内的轨迹跑到
`configCount k m S` 步，一定有两个时刻落在同一个格局上。 -/
theorem configCount_repeat {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ)
    (hspace : ∀ i, i ≤ configCount k m S → (M.run i (M.init x)).space ≤ S) :
    ∃ i j : ℕ, i < j ∧ j ≤ configCount k m S ∧
      M.run i (M.init x) = M.run j (M.init x) :=
  exists_repeat_of_space M (M.init x) hspace

/-- **判定稳定**：步数预算一旦超过 `configCount k m S`，接受判定就冻结
（`acceptsInSpace` 用的正是 `configCount` 这个预算）。 -/
theorem acceptsInSpace_stabilizes {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    (S T : ℕ) (hT : configCount k m S ≤ T) :
    M.acceptsInSpaceBound x S T = acceptsInSpace M x S := by
  unfold acceptsInSpace
  exact acceptsInSpaceBound_configCount M x S T hT

/-! ## §3 缺口是真的：弱口径 ⇏ 严格口径（显式反例）

死循环机：状态 `0` 原地不动，`1` 同时充当接受/拒绝态（永远到不了）。
它在任何预算下都**不接受**任何输入，但**永不停机** —— 所以「同一台机」上
`InSpaceWeakly` 成立而 `InSpaceStrictly` 不成立。 -/

/-- 死循环机（`Fin 2 / Fin 2`，`δ ≡ (0, 0, stay)`）。 -/
def loopTM : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

/-- 走一步状态仍是 `0`。 -/
theorem loopTM_step_state {c : Cfg (Fin 2) (Fin 2)} (h : c.state = 0) :
    (loopTM.step c).state = 0 := by
  have hnh : ¬ loopTM.halted c := by
    intro hh
    rcases hh with hh | hh <;> (rw [h] at hh; exact absurd hh (by decide))
  rw [TM.step, if_neg hnh]
  simp [loopTM, TM.move]

/-- 轨迹的状态恒为 `0`。 -/
theorem loopTM_run_state (x : List Bool) : ∀ t : ℕ, (loopTM.run t (loopTM.init x)).state = 0 := by
  intro t
  induction t with
  | zero => cases x <;> rfl
  | succ t ih =>
      rw [run_succ_step]
      exact loopTM_step_state ih

/-- 死循环机永不停机。 -/
theorem loopTM_never_halted (x : List Bool) :
    ∀ t : ℕ, ¬ loopTM.halted (loopTM.run t (loopTM.init x)) := by
  intro t h
  have h0 := loopTM_run_state x t
  rcases h with h | h <;> (rw [h0] at h; exact absurd h (by decide))

/-- `runInSpace` 给出的任何格局状态都是 `0`（对任意起点，只要状态是 `0`）。 -/
theorem loopTM_runInSpace_state {S : ℕ} :
    ∀ (t : ℕ) {c : Cfg (Fin 2) (Fin 2)}, c.state = 0 →
      ∀ {c' : Cfg (Fin 2) (Fin 2)}, loopTM.runInSpace S t c = some c' → c'.state = 0 := by
  intro t
  induction t with
  | zero =>
      intro c hc c' h
      rw [runInSpace_zero] at h
      by_cases hs : c.space ≤ S
      · rw [if_pos hs] at h
        rw [← Option.some.inj h]
        exact hc
      · rw [if_neg hs] at h
        exact absurd h (by simp)
  | succ t ih =>
      intro c hc c' h
      rw [runInSpace_succ] at h
      by_cases hs : c.space ≤ S
      · rw [if_pos hs] at h
        by_cases hh : loopTM.halted c
        · rw [if_pos hh] at h
          rw [← Option.some.inj h]
          exact hc
        · rw [if_neg hh] at h
          exact ih (loopTM_step_state hc) h
      · rw [if_neg hs] at h
        exact absurd h (by simp)

/-- 死循环机在任何预算下都判「拒绝」。 -/
theorem loopTM_accepts_false (x : List Bool) (S : ℕ) : acceptsInSpace loopTM x S = false := by
  unfold acceptsInSpace TM.acceptsInSpaceBound
  cases h : loopTM.runInSpace S (configCount 2 2 S) (loopTM.init x) with
  | none => rfl
  | some c =>
      have h0 : c.state = 0 :=
        loopTM_runInSpace_state _ (by cases x <;> rfl : (loopTM.init x).state = 0) h
      show decide (c.state = loopTM.accept) = false
      rw [h0]
      exact decide_eq_false (by decide : (0 : Fin 2) ≠ 1)

/-- **弱口径 ⇏ 严格口径**（显式反例：死循环机 + 空语言 + 零预算）。 -/
theorem weakly_not_strictly_exists :
    ∃ (M : TM (Fin 2) (Fin 2)) (L : Language) (S : ℕ → ℕ),
      InSpaceWeakly M L S ∧ ¬ InSpaceStrictly M L S := by
  refine ⟨loopTM, (∅ : Language), (fun _ => 0), ?_, ?_⟩
  · intro x
    rw [loopTM_accepts_false x]
    simp
  · intro h
    obtain ⟨hhalt, -⟩ := h []
    obtain ⟨t, -, htime, -⟩ := (haltsInSpace_iff_steps loopTM [] 0).1 hhalt
    exact loopTM_never_halted [] t htime

/-! ## §4 缺口的最窄形式 -/

/-- **限步模拟义务**（最窄形式）：给定 `PSPACE` 见证机 `s`，存在一台**全停机**的
多项式空间机器 `N`，其接受判定与 `s.M` 在 `s` 自己的预算下逐点相同。

注意这里**没有** `steps`、**没有**逐步空间账、**没有** `hfit` —— 只剩
「全停机」与「判定一致」两件事，是这条链上能写出的最窄机器义务。 -/
def VerdictSimulates (s : SpaceDecider) : Prop :=
  ∃ (K M' : ℕ) (N : TM (Fin K) (Fin M')) (d' : ℕ),
    (∀ x : List Bool, HaltsInSpace N x (x.length ^ d' + d')) ∧
      (∀ x : List Bool, (acceptsInSpace N x (x.length ^ d' + d') = true ↔
        acceptsInSpace s.M x (x.length ^ s.d + s.d) = true))

/-- 对所有 `SpaceDecider` 都存在这样一台限步模拟器。 -/
def PSPACEVerdictSim : Prop := ∀ s : SpaceDecider, VerdictSimulates s

/-- **主定理（限步模拟 ⇒ 严格空间类）**：`PSPACEVerdictSim ⇒ PSPACE ⊆ DSPACEStrict`。 -/
theorem pspace_subset_dspaceStrict_of_verdictSim (h : PSPACEVerdictSim) :
    PSPACE ⊆ DSPACEStrict := by
  rintro L ⟨s, hs⟩
  obtain ⟨K, M', N, d', hhal, hverd⟩ := h s
  refine mem_dspaceStrict_of_halting N L d' hhal (fun x => ?_)
  exact (hs x).trans (hverd x).symm

/-- **不丢东西**：限步模拟义务与 `PSPACEHalting` **等价**。

即：在这条路线上已经不可能再弱 —— 任何足以推出 `PSPACE ⊆ DSPACEStrict` 的假设都 ≥ 它；
但它的形式最窄（只有「全停机」+「判定一致」）。真正要弱化只能换路线（例如 Savitch），
或者把这一台机器拆成「单步解释器 + 计数器 + 复合」三台（逐步合成，见 `Interp.lean §4`）。 -/
theorem pspaceHalting_iff_verdictSim : PSPACEHalting ↔ PSPACEVerdictSim := by
  constructor
  · intro h s
    have hL : ({x : List Bool | acceptsInSpace s.M x (x.length ^ s.d + s.d) = true} :
        Language) ∈ PSPACE :=
      ⟨s, fun x => Iff.rfl⟩
    obtain ⟨s', hhal, hw⟩ := h _ hL
    exact ⟨s'.k, s'.m, s'.M, s'.d, hhal, fun x => (hw x).symm⟩
  · intro h L hL
    obtain ⟨s, hs⟩ := hL
    obtain ⟨K, M', N, d', hhal, hverd⟩ := h s
    exact ⟨⟨K, M', N, d'⟩, hhal, fun x => (hs x).trans (hverd x).symm⟩

/-- **缺口的第三种写法**：`PSPACE ⊆ DSPACEStrict` ⟺ 每台 `SpaceDecider` 有限步模拟器。 -/
theorem pspace_subset_dspaceStrict_iff_verdictSim :
    PSPACE ⊆ DSPACEStrict ↔ PSPACEVerdictSim :=
  pspace_subset_dspaceStrict_iff.trans pspaceHalting_iff_verdictSim

/-- 接到主链：限步模拟义务 ⇒ `PSPACE ⊆ OracleP codeOracle2`。 -/
theorem pspace_subset_oracleP_codeOracle2_of_verdictSim (h : PSPACEVerdictSim) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_oracleP_codeOracle2_of_dspaceStrict (pspace_subset_dspaceStrict_of_verdictSim h)

/-! ## §5 义务可以免费正规化（状态 / 字母表垫到 ≥ 3） -/

/-- **搬运保持停机**：把机器沿 `padTM` 搬进更大的 `(Fin K, Fin M')` 后，
同样的空间界内仍然停机（轨迹/空间/停机三条账全部由 `mapTM_*` 给出）。 -/
theorem padTM_haltsInSpace {k m K M' : ℕ} (M : TM (Fin k) (Fin m))
    (hK : k ≤ K) (hM : m ≤ M') (x : List Bool) {S : ℕ} (h : HaltsInSpace M x S) :
    HaltsInSpace (padTM M hK hM) x S := by
  obtain ⟨t, ht, hhalt, hspace⟩ := (haltsInSpace_iff_steps M x S).1 h
  have hrun : ∀ i : ℕ, (padTM M hK hM).run i ((padTM M hK hM).init x)
      = mapCfg (finPad hK (Nat.zero_lt_of_lt M.start.isLt))
          (finPad hM (Nat.zero_lt_of_lt M.blank.isLt)) (M.run i (M.init x)) := by
    intro i
    have hinit := mapTM_init (rq := finPad hK (Nat.zero_lt_of_lt M.start.isLt))
      (rg := finPad hM (Nat.zero_lt_of_lt M.blank.isLt)) M x
    have hrun' := mapTM_run (rq := finPad hK (Nat.zero_lt_of_lt M.start.isLt))
      (rg := finPad hM (Nat.zero_lt_of_lt M.blank.isLt)) M i (M.init x)
    show (mapTM _ _ M).run i ((mapTM _ _ M).init x) = _
    rw [hinit, hrun']
  refine (haltsInSpace_iff_steps (padTM M hK hM) x S).2
    ⟨t, le_trans ht (configCount_le_configCount hK hM), ?_, ?_⟩
  · show (padTM M hK hM).halted ((padTM M hK hM).run t ((padTM M hK hM).init x))
    rw [hrun t]
    exact (mapTM_halted (rq := finPad hK (Nat.zero_lt_of_lt M.start.isLt))
      (rg := finPad hM (Nat.zero_lt_of_lt M.blank.isLt)) M (M.run t (M.init x))).mpr hhalt
  · intro i hi
    show ((padTM M hK hM).run i ((padTM M hK hM).init x)).space ≤ S
    rw [hrun i, mapCfg_space]
    exact hspace i hi

/-- **正规化**：义务可以免费垫到 `K, M' ≥ 3`（`Budget.lean` 的枚举预算口径正好要这个）。 -/
theorem verdictSim_pad (h : PSPACEVerdictSim) :
    ∀ s : SpaceDecider, ∃ (K M' : ℕ) (N : TM (Fin K) (Fin M')) (d' : ℕ),
      3 ≤ K ∧ 3 ≤ M' ∧
        (∀ x : List Bool, HaltsInSpace N x (x.length ^ d' + d')) ∧
        (∀ x : List Bool, (acceptsInSpace N x (x.length ^ d' + d') = true ↔
          acceptsInSpace s.M x (x.length ^ s.d + s.d) = true)) := by
  intro s
  obtain ⟨K, M', N, d', hhal, hverd⟩ := h s
  refine ⟨max K 3, max M' 3, padTM N (le_max_left _ _) (le_max_left _ _), d',
    le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro x
    exact padTM_haltsInSpace N (le_max_left _ _) (le_max_left _ _) x (hhal x)
  · intro x
    rw [padTM_acceptsInSpace N (le_max_left _ _) (le_max_left _ _) x]
    exact hverd x

end PvsNP

#print axioms PvsNP.never_halted_of_no_halt_configCount
#print axioms PvsNP.configCount_repeat
#print axioms PvsNP.acceptsInSpace_stabilizes
#print axioms PvsNP.loopTM_never_halted
#print axioms PvsNP.loopTM_accepts_false
#print axioms PvsNP.weakly_not_strictly_exists
#print axioms PvsNP.pspace_subset_dspaceStrict_of_verdictSim
#print axioms PvsNP.pspaceHalting_iff_verdictSim
#print axioms PvsNP.pspace_subset_dspaceStrict_iff_verdictSim
#print axioms PvsNP.pspace_subset_oracleP_codeOracle2_of_verdictSim
#print axioms PvsNP.padTM_haltsInSpace
#print axioms PvsNP.verdictSim_pad
