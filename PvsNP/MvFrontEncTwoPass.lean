import PvsNP.MvFrontEncStack
import PvsNP.SliceFamilyFront

/-!
# L245 · `hnd` 无条件化：`ins` 相全程 `ph = ins` 且 `s.ph = run`

**只新增本文件，不改任何已存在 `.lean`。** 详见 `NOTES_L245.md`。

L242（`32da374`）交付的 `expandOneDone_run` 把「前 `S` 步不进 `StPh.done`」（`hnd`）
留作**显式假设**，即 `Station.safe` 尚未兑现。本卡把 `hnd` **无条件化**：

1. `exStep_ex_run_ph`：`ex` 相前 4 步 `ph = StPh.ex`；
2. **`exStep_ins_run_ph`**：`ins` 相 `|R|+1+3` 步内**全程** `ph = StPh.ins ∧ s.ph = ShPh.run`
   （L242 §3 明确点名的「加强归纳」）；
3. `exStep_run5_shape`：`exStepTM` 跑满 5 步（4 步 `ex` + 1 步切换）落在 `ins` 相入口形状；
4. **`exStep_run_ne_done`**：整段 `4+1+(|R|+1+3)` 步内 `ph ≠ StPh.done`（`hnd` 的无条件版）；
5. **`expandOneDone_run'`**：`expandOneDone_run` 的 `hnd` 已内证版（`S+3` 步闭式）。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace MvFrontEncTwoPass

open PvsNP.TM
open PvsNP.BlockSim (Blk4)
open PvsNP.InterpBTranscribeWide (ESt EPh)
open PvsNP.InterpBTranscribeFin4
  (exStepTM ESSt ShSt ShPh StPh exStep_four_run exStep_step_rd exStep_step_w1
   exStep_step_w2 exStep_step_w3 exStep_step_fin_cons exStep_ins_cons exStep_ins_nil
   exStep_ins_blank)
open PvsNP.MvFrontEncTape (quad expandOneTM expandOne_run)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

variable {Γ : Type} [DecidableEq Γ]

/-! ## 1. `ex` 相前 4 步：`ph = StPh.ex` -/

/-- **`ex` 相前 4 步都是 `StPh.ex`**（读 + 写 3 格；第 5 步才切换 `ins`）。 -/
theorem exStep_ex_run_ph (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ)
    (a0 : Γ) (L : List Γ) (c g : Γ) (R : List Γ) :
    ∀ j, j ≤ 4 →
      ((exStepTM blk ι blank).run j
        ⟨⟨⟨a0, EPh.rd⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ex⟩, L, c,
          blank :: blank :: blank :: (g :: R)⟩).state.ph = StPh.ex := by
  intro j hj
  interval_cases j
  · rfl
  · rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
    rw [exStep_step_rd ⟨blank, blank, blank, ShPh.run⟩ a0 L c blank
      (blank :: blank :: (g :: R))]
    rfl
  · rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
    rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
    rw [exStep_step_rd ⟨blank, blank, blank, ShPh.run⟩ a0 L c blank
      (blank :: blank :: (g :: R))]
    rw [exStep_step_w1 ⟨blank, blank, blank, ShPh.run⟩ c
      (ι (blk c).c0 :: L) blank blank (blank :: (g :: R))]
    rfl
  · rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run]
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
    rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
    rw [exStep_step_rd ⟨blank, blank, blank, ShPh.run⟩ a0 L c blank
      (blank :: blank :: (g :: R))]
    rw [exStep_step_w1 ⟨blank, blank, blank, ShPh.run⟩ c
      (ι (blk c).c0 :: L) blank blank (blank :: (g :: R))]
    rw [exStep_step_w2 ⟨blank, blank, blank, ShPh.run⟩ c
      (ι (blk c).c1 :: ι (blk c).c0 :: L) blank blank (g :: R)]
    rfl
  · rw [exStep_four_run a0 L c blank blank blank (g :: R)]

/-! ## 2. `ins` 相全程不变式（L242 §3 点名的加强归纳）

关键观察：`ins` 相每一步都把「读到的符号」推进延迟线，`s.ph` 只在延迟线全空
**且**当前格空白时翻 `done`；本段的不变式只需 `ph = ins ∧ s.ph = run` 两项。 -/

/-- **`ins` 相 `run` 全程 `ph = StPh.ins ∧ s.ph = ShPh.run`**（`j ≤ |R|+1+3`）。
这就是 `exStep_ins_run` 的**加强**：不仅知出口，还知途中每一刻的相位。 -/
theorem exStep_ins_run_ph (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ)
    (e : ESt Γ) (a b d : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    ∀ j, j ≤ R.length + 1 + 3 →
      ((exStepTM blk ι blank).run j
        ⟨⟨e, ⟨a, b, d, ShPh.run⟩, StPh.ins⟩, L, g, R⟩).state.ph = StPh.ins ∧
      ((exStepTM blk ι blank).run j
        ⟨⟨e, ⟨a, b, d, ShPh.run⟩, StPh.ins⟩, L, g, R⟩).state.s.ph = ShPh.run := by
  induction R generalizing a b d L g with
  | nil =>
    intro j hj
    simp only [List.length_nil, Nat.zero_add] at hj
    have hnb1 : ¬ (b = blank ∧ d = blank ∧ g = blank) := by
      rintro ⟨-, -, h⟩; exact hg h
    have hnb2 : ¬ (d = blank ∧ g = blank ∧ blank = blank) := by
      rintro ⟨h1, h2, -⟩; exact hg h2
    have hnb3 : ¬ (g = blank ∧ blank = blank ∧ blank = blank) := by
      rintro ⟨h, -, -⟩; exact hg h
    interval_cases j
    · exact ⟨rfl, rfl⟩
    · rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [exStep_ins_nil e a b d L g hg]
      exact ⟨rfl, rfl⟩
    · rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [exStep_ins_nil e a b d L g hg]
      rw [exStep_ins_blank e b d g (a :: L) hnb1]
      exact ⟨rfl, rfl⟩
    · rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run]
      rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [exStep_ins_nil e a b d L g hg]
      rw [exStep_ins_blank e b d g (a :: L) hnb1]
      rw [exStep_ins_blank e d g blank (b :: a :: L) hnb2]
      exact ⟨rfl, rfl⟩
    · rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run]
      rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run]
      rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [exStep_ins_nil e a b d L g hg]
      rw [exStep_ins_blank e b d g (a :: L) hnb1]
      rw [exStep_ins_blank e d g blank (b :: a :: L) hnb2]
      rw [exStep_ins_blank e g blank blank (d :: b :: a :: L) hnb3]
      exact ⟨rfl, rfl⟩
  | cons g₁ r ih =>
    intro j hj
    have hg₁ : g₁ ≠ blank := hR g₁ (by simp)
    have hR' : ∀ x ∈ r, x ≠ blank := fun x hx => hR x (List.mem_cons_of_mem g₁ hx)
    have hj' : j ≤ (r.length + 1 + 3) + 1 := by
      simp only [List.length_cons] at hj
      omega
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0; exact ⟨rfl, rfl⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      subst hk
      have hk' : k ≤ r.length + 1 + 3 := by omega
      rw [show k.succ = k + 1 from rfl, TM.run]
      rw [exStep_ins_cons e a b d L g g₁ r hg]
      exact ih b d g (a :: L) g₁ hg₁ hR' k hk'

/-! ## 3. 跑满 5 步后的形状：`ins` 相入口 -/

/-- **5 步形状**：`4` 步 `ex` + `1` 步切换后，状态 = `ins` 相入口
（`e = ⟨c, done⟩`、延迟线全空、`s.ph = run`），头为 `g`、右带 `R`，左带为某 `L'`。 -/
theorem exStep_run5_shape (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ)
    (a0 : Γ) (L : List Γ) (c g : Γ) (R : List Γ) :
    ∃ L' : List Γ,
      (exStepTM blk ι blank).run 5
        ⟨⟨⟨a0, EPh.rd⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ex⟩, L, c,
          blank :: blank :: blank :: (g :: R)⟩
      = ⟨⟨⟨c, EPh.done⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩, L', g, R⟩ := by
  refine ⟨ι (blk c).c3 :: ι (blk c).c2 :: ι (blk c).c1 :: ι (blk c).c0 :: L, ?_⟩
  rw [show (5 : ℕ) = 4 + 1 from rfl]
  rw [PvsNP.TM.run_add (M := exStepTM blk ι blank) 4 1]
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [exStep_four_run a0 L c blank blank blank (g :: R)]
  rw [exStep_step_fin_cons ⟨blank, blank, blank, ShPh.run⟩ c
    (ι (blk c).c2 :: ι (blk c).c1 :: ι (blk c).c0 :: L) (ι (blk c).c3) g R]
  rfl

/-! ## 4. `hnd` 的无条件版 -/

/-- **整段不进 `StPh.done`**（`hnd` 无条件化）：`4+1+(|R|+1+3)` 步内相位都不等于 `done`。

前 4 步在 `ex` 相（§1），第 5 步切 `ins`，之后 `ins` 相全程 `ph = ins`（§2）⇒ 恒 `≠ done`。 -/
theorem exStep_run_ne_done (a0 : Option Bool) (L : List (Option Bool)) (c g : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) (hR : ∀ x ∈ R, x ≠ none) :
    ∀ j, j ≤ 4 + 1 + (R.length + 1 + 3) →
      ((exStepTM quad id none).run j
        ⟨⟨⟨a0, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, L, c,
          none :: none :: none :: (g :: R)⟩).state.ph ≠ StPh.done := by
  intro j hj
  rcases lt_or_ge j 5 with hlt | hge
  · have h4 : j ≤ 4 := by omega
    rw [exStep_ex_run_ph quad id none a0 L c g R j h4]
    intro h; cases h
  · obtain ⟨k, hk⟩ : ∃ k, j = 5 + k := ⟨j - 5, by omega⟩
    subst hk
    obtain ⟨L', hL'⟩ := exStep_run5_shape quad id none a0 L c g R
    rw [PvsNP.TM.run_add (M := exStepTM quad id none) 5 k, hL']
    have hk' : k ≤ R.length + 1 + 3 := by omega
    have hins := (exStep_ins_run_ph quad id none ⟨c, EPh.done⟩ none none none L' g R hg hR k hk').1
    rw [hins]
    intro h; cases h

/-- **`hnd` 的 `<` 版、直接落在 `expandOneTM` 上**（供 `expandOneDone_run` 逐字对接）。 -/
theorem exStep_run_ne_done' (a0 : Option Bool) (L : List (Option Bool)) (c g : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) (hR : ∀ x ∈ R, x ≠ none) :
    ∀ j, j < 4 + 1 + (R.length + 1 + 3) →
      ((expandOneTM).run j
        ⟨⟨⟨a0, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, L, c,
          none :: none :: none :: (g :: R)⟩).state.ph ≠ StPh.done := by
  intro j hj
  simpa only [expandOneTM] using exStep_run_ne_done a0 L c g R hg hR j (le_of_lt hj)

/-! ## 5. `expandOneDone_run` 的 `hnd`-内证版 -/

/-- **单符号「读→写 4 格→后缀右移 3→收尾→accept」整段闭式（`hnd` 已内证）**。

与 L242 `expandOneDone_run` 同结论，但 `hnd` 不再是假设（由 `exStep_run_ne_done` 给出）。 -/
theorem expandOneDone_run' (a0 : Option Bool) (L : List (Option Bool)) (c : Option Bool)
    (g : Option Bool) (R : List (Option Bool)) (hg : g ≠ none) (hc : c ≠ none)
    (hR : ∀ x ∈ R, x ≠ none) :
    (PvsNP.MvFrontEncStack.finTM quad id none).run (4 + 1 + (R.length + 1 + 3) + 3)
        ⟨⟨⟨a0, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, L, c,
          none :: none :: none :: (g :: R)⟩
      = ⟨(PvsNP.MvFrontEncStack.finTM quad id none).accept,
          (g :: R).reverse ++ [none, none, none] ++ PvsNP.BlockSim.encLeft4 quad [c] ++ L,
          none, []⟩ :=
  PvsNP.MvFrontEncStack.expandOneDone_run a0 L c g R hg hc hR
    (exStep_run_ne_done' a0 L c g R hg hR)


/-! ## 6. 收尾 3 步的「不停机」（`Station.safe` 的尾部） -/

/-- 收尾 3 步内（`k < 3`）都**不是** `accept`：
`k=0,1` 相位仍是 `ins`；`k=2` 相位 `done` 但 `e.a = c ≠ ⊥`（`accept` 要 `e.a = ⊥`）。 -/
theorem expandOneDone_tail3_safe (c : Option Bool) (hc : c ≠ none) (L : List (Option Bool)) :
    ∀ k, k < 3 →
      ((PvsNP.MvFrontEncStack.finTM quad id none).run k
        ⟨⟨⟨c, EPh.done⟩, ⟨none, none, none, ShPh.run⟩, StPh.ins⟩, L, none, []⟩).state ≠
      (PvsNP.MvFrontEncStack.finTM quad id none).accept := by
  intro k hk
  interval_cases k
  · intro h
    have h2 := congrArg (fun x => x.ph) h
    simp [PvsNP.MvFrontEncStack.finTM] at h2
  · rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
    rw [PvsNP.MvFrontEncStack.fin_step_eq quad id none ⟨c, EPh.done⟩
      ⟨none, none, none, ShPh.run⟩ StPh.ins (by simp) L none []]
    rw [PvsNP.MvFrontEncStack.exStep_ins_flush_done quad id none ⟨c, EPh.done⟩ L none [] rfl]
    intro h
    have h2 := congrArg (fun x => x.ph) h
    simp [PvsNP.MvFrontEncStack.finTM] at h2
  · rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
    rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
    rw [PvsNP.MvFrontEncStack.fin_step_eq quad id none ⟨c, EPh.done⟩
      ⟨none, none, none, ShPh.run⟩ StPh.ins (by simp) L none []]
    rw [PvsNP.MvFrontEncStack.exStep_ins_flush_done quad id none ⟨c, EPh.done⟩ L none [] rfl]
    rw [PvsNP.MvFrontEncStack.fin_step_eq quad id none ⟨c, EPh.done⟩
      ⟨none, none, none, ShPh.done⟩ StPh.ins (by simp) L none []]
    rw [PvsNP.MvFrontEncStack.exStep_ins_done_step quad id none ⟨c, EPh.done⟩
      ⟨none, none, none, ShPh.done⟩ rfl L none []]
    intro h
    have h2 := congrArg (fun x => x.e.a) h
    simp [PvsNP.MvFrontEncStack.finTM] at h2
    exact hc h2

/-! ## 7. 单符号 `Station` 三字段（`blank_none` / `exit` / `safe`） -/

/-- 单符号站输入族：`n` = 未处理后缀长度（后缀 `n` 个非空白符号 `some true`）。 -/
def ssIn (c g : Option Bool) (n : ℕ) : PvsNP.EnumChainFull.Triple :=
  ⟨[], c, none :: none :: none :: (g :: List.replicate n (some true))⟩

/-- 单符号站输出带形（`encLeft4 quad [c]` 形态）。 -/
def ssOut (c g : Option Bool) (n : ℕ) : PvsNP.EnumChainFull.Triple :=
  ⟨(g :: List.replicate n (some true)).reverse ++ [none, none, none] ++
      PvsNP.BlockSim.encLeft4 quad [c], none, []⟩

/-- 单符号站步数：`S + 3`（`S = 4+1+(n+1+3)`）。 -/
def ssSteps (n : ℕ) : ℕ := 4 + 1 + (n + 1 + 3) + 3

/-- 入口格局展开（`ofTap`/`ssIn` 的定义式，`rfl` 可证）。 -/
theorem ssIn_cfg (c g : Option Bool) (n : ℕ) :
    PvsNP.EnumChainFull.ofTap (PvsNP.MvFrontEncStack.finTM quad id none).start (ssIn c g n)
      = ⟨⟨⟨none, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, [], c,
          none :: none :: none :: (g :: List.replicate n (some true))⟩ := rfl

/-- `accept` 的相位是 `done`（`finTM` 的停机态）。 -/
theorem finTM_accept_ph :
    (PvsNP.MvFrontEncStack.finTM quad id none).accept.ph = StPh.done := rfl

theorem finTM_reject_ph :
    (PvsNP.MvFrontEncStack.finTM quad id none).reject.ph = StPh.done := rfl

/-- **单符号站的三字段齐**（`c ≠ ⊥`、`g ≠ ⊥`）：`expandOneDoneTM` 是一台合法的单段前端机。 -/
theorem singleSymbol_station (c g : Option Bool) (hc : c ≠ none) (hg : g ≠ none) :
    PvsNP.SliceFamilyFront.Station PvsNP.MvFrontEncStack.expandOneDoneTM
      (ssIn c g) (ssOut c g) ssSteps where
  blank_none := PvsNP.MvFrontEncStack.expandOneDone_blank
  exit := by
    intro n
    have hR : ∀ x ∈ List.replicate n (some true), x ≠ none := by
      intro x hx
      simp only [List.mem_replicate] at hx
      obtain ⟨-, rfl⟩ := hx
      simp
    have hrun := expandOneDone_run' none [] c g (List.replicate n (some true)) hg hc hR
    refine ⟨(ssOut c g n).left, none, [], ?_, PvsNP.SliceFamilyFront.pad_refl _⟩
    rw [show PvsNP.MvFrontEncStack.expandOneDoneTM =
      PvsNP.MvFrontEncStack.finTM quad id none from rfl]
    rw [ssIn_cfg]
    simpa [ssSteps, ssOut, List.append_nil] using hrun
  safe := by
    intro n j hj
    have hR : ∀ x ∈ List.replicate n (some true), x ≠ none := by
      intro x hx
      simp only [List.mem_replicate] at hx
      obtain ⟨-, rfl⟩ := hx
      simp
    rw [show PvsNP.MvFrontEncStack.expandOneDoneTM =
      PvsNP.MvFrontEncStack.finTM quad id none from rfl]
    simp only [ssSteps, PvsNP.EnumChainFull.ofTap] at hj
    simp only [ssIn]
    rw [show PvsNP.EnumChainFull.ofTap (PvsNP.MvFrontEncStack.finTM quad id none).start
        ⟨[], c, none :: none :: none :: (g :: List.replicate n (some true))⟩
        = ⟨⟨⟨none, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, [], c,
            none :: none :: none :: (g :: List.replicate n (some true))⟩ from rfl]
    rcases Nat.lt_or_ge j (4 + 1 + (n + 1 + 3) + 1) with hA | hB
    · -- `j ≤ S`：前 `S` 步与 `exStepTM` 同步，`ph ≠ done` ⇒ 未停机
      have hnd := exStep_run_ne_done none [] c g (List.replicate n (some true)) hg hR
      rw [PvsNP.MvFrontEncStack.fin_run_eq_of_never_done quad id none j _
        (fun i hi => hnd i (by simp only [List.length_replicate] at *; omega))]
      constructor
      · intro h
        have h2 := congrArg (fun x => x.ph) h
        rw [finTM_accept_ph] at h2
        exact hnd j (by simp only [List.length_replicate]; omega) h2
      · intro h
        have h2 := congrArg (fun x => x.ph) h
        rw [finTM_reject_ph] at h2
        exact hnd j (by simp only [List.length_replicate]; omega) h2
    · -- `S < j < S+3`：收尾 3 步
      obtain ⟨k, hk, hkl⟩ : ∃ k, j = (4 + 1 + (n + 1 + 3)) + k ∧ k < 3 :=
        ⟨j - (4 + 1 + (n + 1 + 3)), by omega, by omega⟩
      have hS := expandOneDone_tail3_safe c hc
        (([none, none, none] ++ (g :: List.replicate n (some true))).reverse ++
          (id (quad c).c3 :: id (quad c).c2 :: id (quad c).c1 :: id (quad c).c0 :: [])) k hkl
      rw [hk, PvsNP.TM.run_add (M := PvsNP.MvFrontEncStack.finTM quad id none)
        (4 + 1 + (n + 1 + 3)) k]
      rw [PvsNP.MvFrontEncStack.fin_run_eq_of_never_done quad id none
        (4 + 1 + (n + 1 + 3)) _
        (fun i hi => exStep_run_ne_done none [] c g (List.replicate n (some true)) hg hR i
          (by simp only [List.length_replicate] at *; omega))]
      have hstep := PvsNP.InterpBTranscribeFin4.exStep_run (blk := quad) (ι := id) (blank := none)
        none [] c none none none g (List.replicate n (some true)) hg hR
      simp only [List.length_replicate] at hstep
      rw [hstep]
      refine ⟨hS, ?_⟩
      intro h
      have hr : (PvsNP.MvFrontEncStack.finTM quad id none).reject
          = (PvsNP.MvFrontEncStack.finTM quad id none).accept := rfl
      exact hS (hr ▸ h)

end MvFrontEncTwoPass
end PvsNP

#print axioms PvsNP.MvFrontEncTwoPass.exStep_ex_run_ph
#print axioms PvsNP.MvFrontEncTwoPass.exStep_ins_run_ph
#print axioms PvsNP.MvFrontEncTwoPass.exStep_run5_shape
#print axioms PvsNP.MvFrontEncTwoPass.exStep_run_ne_done
#print axioms PvsNP.MvFrontEncTwoPass.exStep_run_ne_done'
#print axioms PvsNP.MvFrontEncTwoPass.expandOneDone_run'
#print axioms PvsNP.MvFrontEncTwoPass.expandOneDone_tail3_safe
#print axioms PvsNP.MvFrontEncTwoPass.singleSymbol_station
