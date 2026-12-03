import PvsNP.HaltTag

/-!
# N44 一般 `StepData`：`∀ s, Nonempty (StepData s)` 是**假的**，并给出精确的缺口

## 结论先说

`StepData`（`HaltTag.lean §6`）的所有字段都只谈 **`s.M` 自己的轨迹**（`encF s.M` 是 `s.M`
的 tag 编码，`simMT s.M` 是 `s.M` 加 tag，**不含**任何新构造的模拟机）：

* `hhalt` 就是「`s.M` 在 `Tbudget` 步时已停机」；
* `hspaceLap` 就是「`s.M` 在 `Tbudget+L` 步内不超 `W`（多项式）」；
* `hne` 就是「`s.M` 的 accept ≠ reject」。

因此把 HaltTag 的 tag 接到 PointerLayout 的指针机上**不能**解决问题 —— 指针机根本不在
`StepData` 的字段里。任务里「把 tag 加到指针机上」的路线在类型层面就不适用。

本文件给出三条**独立的**反例（每条只打一条字段，互不依赖），于是
`¬ (∀ s : SpaceDecider, Nonempty (StepData s))`：

1. `degDec`：`accept = reject` ⇒ `hne` 不可能（`degDec_no_stepData`）；
2. `loopDec`：永不停机、空间恒 0 ⇒ `hhalt` 不可能（`loopDec_no_stepData`）；
3. `rgtDec`：一直右移、空间线性涨 ⇒ `hspaceLap` 不可能（`rgtDec_no_stepData`）。

第 3 条还说明：**光把 `hne`/`hhalt` 从接口里删掉也救不了** —— 只要 `hspaceLap` 覆盖到
`t = Tbudget`（这是它能用的最强位置），就要求 `s.M` 在指数步数内保持多项式空间，
右移机直接违反；而且 `W` 必须 ≤ `|x|^d'+d'`，这是硬上限。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件；不改已有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

noncomputable section

variable {k m : ℕ}

/-! ## §1 反例一：`accept = reject` ⇒ `hne` 不可能 -/

/-- 单状态、「全接受/全拒绝」退化机（`accept = reject = start`）。 -/
def degM : TM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

/-- 退化的 `SpaceDecider`（结构里没有「accept ≠ reject」的约束）。 -/
def degDec : SpaceDecider := ⟨1, 1, degM, 0⟩

/-- **反例一**：`hne` 字段在这里是 `0 ≠ 0`，直接假。 -/
theorem degDec_no_stepData : ¬ Nonempty (StepData degDec) := by
  rintro ⟨D⟩
  exact D.hne rfl

/-! ## §2 `StepData` 的两条必要后果（只读字段，不谈任何模拟机）

这两条是把 `hhalt`/`hspaceLap` 翻译成「关于 `s.M` 本身」的命题，反例二、三直接用。 -/

/-- **必要后果（停机）**：`StepData s` ⇒ `s.M` 在 `Tbudget` 步时停机。 -/
theorem stepData_halts {s : SpaceDecider} (D : StepData s) (x : List Bool) :
    s.M.halted (s.M.run (Tbudget s x) (s.M.init x)) :=
  (encF_halted_iff s.M D.hne _).1 (D.hhalt x)

/-- **必要后果（空间）**：`StepData s` ⇒ `s.M` 跑 `Tbudget + L` 步后仍在 `|x|^d' + d'` 内。 -/
theorem stepData_space {s : SpaceDecider} (D : StepData s) (x : List Bool) :
    (s.M.run (Tbudget s x + D.L x) (s.M.init x)).space ≤ x.length ^ D.d' + D.d' := by
  have h := D.hspaceLap x (Tbudget s x) (D.L x) le_rfl le_rfl
  rw [encF_run s.M D.hne, cfgMap_space, encH_space] at h
  rw [← TM.run_add] at h
  exact le_trans h (D.hW x)

/-! ## §3 反例二：永不停机、空间恒 0 ⇒ `hhalt` 不可能 -/

/-- 三态二符号：状态 0 是起点且**永远自环**（`δ` 恒回 0、`stay`），1/2 是 accept/reject。 -/
def loopM3 : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (0, a, Dir.stay)

theorem loopM3_hne : loopM3.reject ≠ loopM3.accept := by decide

/-- 状态 0 一步之后还是状态 0。 -/
theorem loopM3_step_state (c : Cfg (Fin 3) (Fin 2)) (h : c.state = 0) :
    (loopM3.step c).state = 0 := by
  have hh : ¬ loopM3.halted c := by
    intro hc
    rcases hc with h1 | h2
    · rw [h] at h1; exact absurd h1 (by decide)
    · rw [h] at h2; exact absurd h2 (by decide)
  unfold TM.step
  rw [if_neg hh]
  simp [loopM3, TM.move]

/-- 任意步数之后状态都是 0（因此从不停机）。 -/
theorem loopM3_run_state (t : ℕ) (c : Cfg (Fin 3) (Fin 2)) (h : c.state = 0) :
    (loopM3.run t c).state = 0 := by
  induction t generalizing c with
  | zero => exact h
  | succ t ih => exact ih (loopM3.step c) (loopM3_step_state c h)

/-- `loopM3` 从不停机。 -/
theorem loopM3_not_halted (t : ℕ) (x : List Bool) :
    ¬ loopM3.halted (loopM3.run t (loopM3.init x)) := by
  intro hh
  have h0 : (loopM3.run t (loopM3.init x)).state = 0 :=
    loopM3_run_state t _ (by cases x <;> rfl)
  rcases hh with h1 | h2
  · rw [h0] at h1; exact absurd h1 (by decide)
  · rw [h0] at h2; exact absurd h2 (by decide)

/-- 永不停机的 `SpaceDecider`（预算 `d = 0`）。 -/
def loopDec : SpaceDecider := ⟨3, 2, loopM3, 0⟩

/-- **反例二**：`hhalt` 要求 `s.M` 在 `Tbudget` 步停机，但 `loopM3` 永不停机。 -/
theorem loopDec_no_stepData : ¬ Nonempty (StepData loopDec) := by
  rintro ⟨D⟩
  exact loopM3_not_halted (Tbudget loopDec []) [] (stepData_halts D [])

/-! ## §4 反例三：右移机的空间下界（与 `hspaceLap` 的多项式界冲突） -/

/-- 三态二符号：状态 0 一直右移，1/2 是 accept/reject。 -/
def rgtM : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a => (q, a, Dir.right)

/-- 状态 0 一步：状态还是 0，`left` 长度 +1（头往右走一格，必然多压一格）。 -/
theorem rgtM_step (c : Cfg (Fin 3) (Fin 2)) (h : c.state = 0) :
    (rgtM.step c).state = 0 ∧ (rgtM.step c).left.length = c.left.length + 1 := by
  have hh : ¬ rgtM.halted c := by
    intro hc
    rcases hc with h1 | h2
    · rw [h] at h1; exact absurd h1 (by decide)
    · rw [h] at h2; exact absurd h2 (by decide)
  unfold TM.step
  rw [if_neg hh]
  cases hr : c.right <;>
    simp [rgtM, TM.move, h]

/-- `t` 步之后：状态 0，`left` 长度 = 初始 + t。 -/
theorem rgtM_run (t : ℕ) (c : Cfg (Fin 3) (Fin 2)) (h : c.state = 0) :
    (rgtM.run t c).state = 0 ∧ (rgtM.run t c).left.length = c.left.length + t := by
  induction t generalizing c with
  | zero => exact ⟨h, by simp [TM.run]⟩
  | succ t ih =>
      obtain ⟨hs, hl⟩ := rgtM_step c h
      have hp := ih (rgtM.step c) hs
      exact ⟨hp.1, by
        show (rgtM.run t (rgtM.step c)).left.length = c.left.length + (t + 1)
        rw [hp.2, hl]; omega⟩

/-- **空间下界**：右移机跑 `t` 步后，带长至少 `t + 1`（头走过 `t` 格）。 -/
theorem rgtM_space_ge (t : ℕ) (x : List Bool) :
    t + 1 ≤ (rgtM.run t (rgtM.init x)).space := by
  have hinit : (rgtM.init x).state = 0 ∧ (rgtM.init x).left.length = 0 := by
    cases x <;> exact ⟨rfl, rfl⟩
  have hleft := (rgtM_run t (rgtM.init x) hinit.1).2
  rw [hinit.2] at hleft
  unfold Cfg.space
  omega

/-- 右移机的判定器（预算 `d = 1`，即 `Mbudget = |x| + 1`）。 -/
def rgtDec : SpaceDecider := ⟨3, 2, rgtM, 1⟩

/-- `Tbudget rgtDec x = 3·(n+2)·3^(n+1) + 1`（`n = |x|`，逐字）。 -/
theorem rgtDec_Tbudget (n : ℕ) :
    Tbudget rgtDec (List.replicate n true) = 3 * (n + 2) * 3 ^ (n + 1) + 1 := by
  unfold Tbudget Mbudget configCount
  rw [List.length_replicate]
  simp only [rgtDec]
  norm_num

/-! ### 算术：`n = 2^(d'+1)` 时，多项式 `n^d' + d'` 严格小于 `Tbudget + 2` -/

theorem succ_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have h : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      rw [h]; omega

theorem mul_succ_le_two_pow (j : ℕ) : j * (j + 1) ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hpow : 2 ^ (j + 1 + 1) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
        rw [pow_succ]; ring
      have hk : j + 1 ≤ 2 ^ j := succ_le_two_pow j
      have h2 : 2 * (j + 1) ≤ 2 ^ (j + 1) := by
        have h : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
        rw [h]; omega
      have hexp : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
      rw [hexp, hpow]; omega

/-- **关键算术**：`n = 2^(d'+1)` ⇒ `n^d' + d' < 3·(n+2)·3^(n+1) + 3`。 -/
theorem poly_lt_budget (d' : ℕ) :
    (2 ^ (d' + 1)) ^ d' + d'
      < 3 * (2 ^ (d' + 1) + 2) * 3 ^ (2 ^ (d' + 1) + 1) + 3 := by
  set n := 2 ^ (d' + 1) with hn
  have hn2 : 2 ≤ n := by
    have h1 : 1 ≤ d' + 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d' + 1) := Nat.pow_le_pow_right (by norm_num) h1
  have hexp : n ^ d' = 2 ^ (d' * (d' + 1)) := by
    rw [hn, ← pow_mul]; ring_nf
  have hkey : d' * (d' + 1) ≤ n + 1 := by
    have h := mul_succ_le_two_pow d'
    rw [hn]
    omega
  have h1 : n ^ d' ≤ 3 ^ (n + 1) := by
    rw [hexp]
    calc 2 ^ (d' * (d' + 1)) ≤ 3 ^ (d' * (d' + 1)) :=
          Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) hkey
  have h2 : d' ≤ 3 ^ (n + 1) := by
    have hdn : d' ≤ n := by
      have hm := mul_succ_le_two_pow d'
      rw [← hn] at hm
      have hle : d' ≤ d' * (d' + 1) := Nat.le_mul_of_pos_right d' (by omega)
      exact le_trans hle hm
    have hchain : n ≤ 3 ^ (n + 1) := by
      have h1 : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by norm_num) n
      have h3 : 3 ^ n ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      exact le_trans h1 (le_trans h2 h3)
    exact le_trans hdn hchain
  have hX : 0 < 3 ^ (n + 1) := pow_pos (by norm_num) _
  calc n ^ d' + d' ≤ 3 ^ (n + 1) + 3 ^ (n + 1) := Nat.add_le_add h1 h2
    _ = 2 * 3 ^ (n + 1) := by ring
    _ ≤ 3 * (n + 2) * 3 ^ (n + 1) := by
        have hle : 2 ≤ 3 * (n + 2) := by omega
        calc 2 * 3 ^ (n + 1) ≤ (3 * (n + 2)) * 3 ^ (n + 1) :=
              Nat.mul_le_mul_right _ hle
          _ = 3 * (n + 2) * 3 ^ (n + 1) := by ring
    _ < 3 * (n + 2) * 3 ^ (n + 1) + 3 := by omega

/-- **反例三**：右移机在 `Tbudget + L` 步后空间已指数大，`hspaceLap` 的多项式 `W` 不可能。 -/
theorem rgtDec_no_stepData : ¬ Nonempty (StepData rgtDec) := by
  rintro ⟨D⟩
  set n := 2 ^ (D.d' + 1) with hn
  set x : List Bool := List.replicate n true with hx
  have hlen : x.length = n := by rw [hx]; exact List.length_replicate
  have hspace := stepData_space D x
  rw [hlen] at hspace
  have hge := rgtM_space_ge (Tbudget rgtDec x + D.L x) x
  have hT : Tbudget rgtDec x = 3 * (n + 2) * 3 ^ (n + 1) + 1 := by
    rw [hx]; exact rgtDec_Tbudget n
  have h1 : Tbudget rgtDec x + D.L x + 1 ≤ n ^ D.d' + D.d' := le_trans hge hspace
  have hTeq : Tbudget rgtDec x + 2 = 3 * (n + 2) * 3 ^ (n + 1) + 3 := by
    have := hT
    omega
  have harith := poly_lt_budget D.d'
  rw [← hn] at harith
  have h2 : n ^ D.d' + D.d' < Tbudget rgtDec x + 2 := by
    rw [hTeq]; exact harith
  have hL : 1 ≤ D.L x := D.hL x
  omega

/-! ## §5 主结论：全称命题是假的 -/

/-- **`∀ s, Nonempty (StepData s)` 不成立**（三条反例任取一条即可）。 -/
theorem not_forall_stepData : ¬ (∀ s : SpaceDecider, Nonempty (StepData s)) :=
  fun h => degDec_no_stepData (h degDec)

/-! ## §6 诚实的碎片：`StepData` 恰好需要「预算内停机 + 不越预算」

既然接口字段全部关于 `s.M` 本身，能证的就不是「接指针机」，而是
「`s.M` 在预算内停机且全程不超预算 ⇒ `StepData`」。这条对整个
「规矩的判定器」类成立，并且 `pickDec` 是它的特例（见 `HaltTag.pickDec_stepData`）。

反过来，这个前提本身对 `loopDec` 就假 —— 所以**这条路不可能无条件**，
不是工艺问题，是接口选错了对象：真正的模拟机义务（`StepSimGap`/`StepTrace`）
必须让 `hhalt`/`hspaceLap` 谈 **新造的 `N`**，而不是 `simMT s.M`。 -/

/-- `configCount` 对状态数单调。 -/
theorem configCount_le_of_le_k {k K m S : ℕ} (h : k ≤ K) :
    configCount k m S ≤ configCount K m S := by
  unfold configCount
  have hmul := Nat.mul_le_mul_right ((S + 1) * (m + 1) ^ S) h
  exact Nat.add_le_add_right (by simpa [mul_assoc] using hmul) 1

/-- **充分条件（一般机器）**：`s.M` 在 `Tbudget` 内停机、且全程不超自己的预算
⇒ `StepData s` 可满足。取 `d' = max s.d 1`、`W x = |x|^d' + d'`、`L ≡ 1`。 -/
theorem stepData_of_halting_in_budget {s : SpaceDecider}
    (hne : s.M.reject ≠ s.M.accept)
    (hhal : ∀ x : List Bool, s.M.halted (s.M.run (Tbudget s x) (s.M.init x)))
    (hbud : ∀ (x : List Bool) (i : ℕ), i ≤ Tbudget s x →
      (s.M.run i (s.M.init x)).space ≤ Mbudget s x) :
    Nonempty (StepData s) := by
  refine ⟨{
    hne := hne
    d' := max s.d 1
    hd := le_max_left _ _
    W := fun x => x.length ^ max s.d 1 + max s.d 1
    hW := fun _ => le_rfl
    L := fun _ => 1
    hL := fun _ => Nat.one_pos
    hfit := ?_
    hlap := ?_
    hspaceLap := ?_
    hhalt := ?_
    hover := ?_ }⟩
  · intro x
    rw [Nat.mul_one]
    calc Tbudget s x ≤ configCount s.k s.m (x.length ^ max s.d 1 + max s.d 1) :=
          configCount_le_of_le (Mbudget_le_poly s x)
      _ ≤ configCount (3 * s.k) s.m (x.length ^ max s.d 1 + max s.d 1) :=
          configCount_le_of_le_k (by omega)
  · intro x t _
    rw [encF_run s.M hne]
    rfl
  · intro x t i ht hi
    rw [encF_run s.M hne, cfgMap_space, encH_space]
    rw [← TM.run_add]
    have hti : t + i ≤ Tbudget s x + 1 := by omega
    rcases Nat.lt_or_ge (t + i) (Tbudget s x + 1) with hlt | hge
    · have hle : t + i ≤ Tbudget s x := by omega
      have h1 := hbud x (t + i) hle
      have hM := Mbudget_le_poly s x
      omega
    · have heq : t + i = Tbudget s x + 1 := by omega
      rw [heq, TM.run_add, TM.run_of_halted s.M (hhal x) 1]
      have h1 := hbud x (Tbudget s x) le_rfl
      have hM := Mbudget_le_poly s x
      omega
  · intro x
    exact (encF_halted_iff s.M hne _).2 (hhal x)
  · intro x hov
    exact absurd (fun i hi => hbud x i hi) hov

/-- **条件式头条**：若每个判定器都在预算内停机且不越预算，则 `PSPACE ⊆ DSPACEStrict`。
（这是这条路线能拿到的最强条件形式；前提本身对 `loopDec` 为假，见下。） -/
theorem pspace_subset_dspaceStrict_of_all_halting
    (h : ∀ s : SpaceDecider, s.M.reject ≠ s.M.accept ∧
      (∀ x, s.M.halted (s.M.run (Tbudget s x) (s.M.init x))) ∧
      (∀ (x : List Bool) (i : ℕ), i ≤ Tbudget s x →
        (s.M.run i (s.M.init x)).space ≤ Mbudget s x)) :
    PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_stepData
    (fun s => stepData_of_halting_in_budget (h s).1 (h s).2.1 (h s).2.2)

/-- **前提本身不可无条件**：`loopDec` 就不在预算内停机。
所以「无条件 `PSPACE ⊆ DSPACEStrict`」不可能从 `StepData` 这一族字段得到。 -/
theorem not_forall_halting_in_budget :
    ¬ (∀ s : SpaceDecider, ∀ x, s.M.halted (s.M.run (Tbudget s x) (s.M.init x))) :=
  fun h => loopM3_not_halted (Tbudget loopDec []) [] (h loopDec [])

/-- **新定理的非平凡实例**：同一个 `pickDec` 也能由 `stepData_of_halting_in_budget`
重新得到（说明这条充分条件不是空真）。 -/
theorem pickDec_stepData_again : Nonempty (StepData pickDec) :=
  stepData_of_halting_in_budget pickM_hne
    (fun x => pickM_halted_run _ (one_le_Tbudget pickDec x) _)
    (fun x i _ => by
      show (pickM.run i (pickM.init x)).space ≤ Mbudget pickDec x
      rw [pickM_run_space, show Mbudget pickDec x = x.length + 1 from by
        simp [Mbudget, pickDec]]
      have h := pickDec_init_space_le x
      omega)

/-! ### `#eval`：几台反例机的具体数字（防退化证据） -/

-- 永不停机机的预算（`d = 0` ⇒ `Mbudget = 1`，`Tbudget = 19`，但它一步也不停）
#eval ("Tbudget loopDec []", Tbudget loopDec [])
-- 右移机 `n = 4` 时：`Tbudget = 3*6*3^5+1 = 4375`，而 20 步后带长已经是 21
#eval ("Tbudget rgtDec n=4", Tbudget rgtDec (List.replicate 4 true))
#eval ("rgt space@20", (rgtM.run 20 (rgtM.init (List.replicate 4 true))).space)
-- 退化机的 accept/reject（相等）
#eval ("deg accept/reject", degM.accept.val, degM.reject.val)

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.degDec_no_stepData
#print axioms PvsNP.stepData_halts
#print axioms PvsNP.stepData_space
#print axioms PvsNP.loopM3_not_halted
#print axioms PvsNP.loopDec_no_stepData
#print axioms PvsNP.rgtM_space_ge
#print axioms PvsNP.poly_lt_budget
#print axioms PvsNP.rgtDec_no_stepData
#print axioms PvsNP.not_forall_stepData
#print axioms PvsNP.stepData_of_halting_in_budget
#print axioms PvsNP.pspace_subset_dspaceStrict_of_all_halting
#print axioms PvsNP.not_forall_halting_in_budget
#print axioms PvsNP.pickDec_stepData_again
