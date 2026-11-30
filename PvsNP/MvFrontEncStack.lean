import PvsNP.MvFrontEncTape

/-!
# L242 · 编码器 `encU` 的 L 符号机：收尾 2 步的修正（accept 缺口 = 3 步，非 2 步）

**只新增本文件，不改任何已存在 `.lean`。** 详见 `NOTES_L242.md`。

L237（`37afe9f`）§4 判定的「接受态缺口」是：`exStepTM` 跑完停在 `StPh.ins`，还差「收尾 2 步」
才到 `StPh.done`。本卡机检后发现**这个判定要修正**：

`exStepTM.accept = ⟨⟨blank, EPh.done⟩, ⟨…,ShPh.done⟩, StPh.done⟩` —— 它的 `e` 槽要求
`e.a = blank`；而 `exOne` 跑完把**读到的符号 `c` 留在 `e.a`**（`e = ⟨c, EPh.done⟩`）。
故即使相位翻到 `StPh.done`，只要 `c ≠ blank`，状态就**不是** `accept`（也不是 `reject`），
`δ` 在 `StPh.done` 是恒等 ⇒ **原地空转、永不停机**。所以：

* 收尾不是 2 步而是 **2 步 + 1 步 `e.a` 归零** = **3 步**；
* 且第 3 步**不能**由 `exStepTM` 完成（它没有清 `e.a` 的分支），必须换一台在 `StPh.done`
  上补这一步的机。

本文件给出该「收尾机」`finTM`（与 `exStepTM` 在**一切非 `StPh.done` 相位逐字一致**），并证：

1. `fin_step_eq`：`ph ≠ StPh.done` 时 `finTM.step = exStepTM.step`（委托引理，逐字）；
2. `fin_run_eq_of_never_done`：只要前 `n` 步都没到 `StPh.done`，`finTM.run n = exStepTM.run n`
   （把已证的 `exStep_run` 原样搬进 `finTM`）；
3. `exStep_ins_done_step` / `exStep_ins_flush_done`：`ins` 相位收尾两步的具体一步式；
4. `fin_done_step`：`finTM` 在 `StPh.done` 且 `e.a ≠ blank` 时的「归零」一步；
5. **`expandOneDone_tail3`**：从 `expandOne_run` 的出口 3 步即达 `accept`（`c ≠ none`）——
   这正是 `Station.exit` 缺的那一段；
6. **`expandOneDone_run`**：`S + 3` 步的整段闭式（`S = 4+1+(|R|+1+3)`），出口 = `accept` + `encLeft4` 左带；
7. `expandOneDone_blank`：`blank = none`（`Station.blank_none` 字段）。

诚实口径（见 NOTES §4）：多符号 L 的「两趟栈机」外层胶水（读进左带 / 反向搬回）**仍未做**，
本卡把 L237 §4 第 1 项（接受态缺口）**修正并机检封闭**。
-/

namespace PvsNP
namespace MvFrontEncStack

open PvsNP.TM
open PvsNP.BlockSim (Blk4)
open PvsNP.InterpBTranscribeWide (ESt EPh)
open PvsNP.InterpBTranscribeFin4 (exStepTM ESSt ShSt ShPh StPh exStep_run)
open PvsNP.MvFrontEncTape (quad expandOneTM expandOne_run)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {Γ : Type} [DecidableEq Γ]

/-! ## 1. 收尾机 `finTM`：在 `StPh.done` 上补一步把 `e.a` 归零 -/

/-- **收尾机**：与 `exStepTM` 逐字相同，只在 `StPh.done` 相位多一个分支——
`e.a ≠ blank` 时一步把 `e.a := blank`（其余不变，原地不动），从而撞上 `accept`。 -/
def finTM (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ) : TM (ESSt Γ) Γ where
  start := ⟨⟨blank, EPh.rd⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ex⟩
  accept := ⟨⟨blank, EPh.done⟩, ⟨blank, blank, blank, ShPh.done⟩, StPh.done⟩
  reject := ⟨⟨blank, EPh.done⟩, ⟨blank, blank, blank, ShPh.done⟩, StPh.done⟩
  blank := blank
  inp := fun _ => blank
  δ := fun st g =>
    match st.ph with
    | StPh.done =>
      if st.e.a = blank then (st, g, Dir.stay)
      else (⟨⟨blank, st.e.ph⟩, st.s, StPh.done⟩, g, Dir.stay)
    | _ => (exStepTM blk ι blank).δ st g

theorem finTM_blank (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ) :
    (finTM blk ι blank).blank = blank := rfl

/-! ## 2. 委托引理：`ph ≠ done` 时两台机逐字一致 -/

/-- **一步委托**：`ph ≠ StPh.done` 时 `finTM` 与 `exStepTM` 的一步完全相同。
（`ph ≠ done` ⇒ 两边的状态都不是 `accept`/`reject` ⇒ 都不停机 ⇒ `δ` 取同一分支。） -/
theorem fin_step_eq (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ)
    (e : ESt Γ) (s : ShSt Γ) (ph : StPh) (hph : ph ≠ StPh.done)
    (L : List Γ) (g : Γ) (R : List Γ) :
    (finTM blk ι blank).step ⟨⟨e, s, ph⟩, L, g, R⟩
      = (exStepTM blk ι blank).step ⟨⟨e, s, ph⟩, L, g, R⟩ := by
  have h1 : ¬ (finTM blk ι blank).halted ⟨⟨e, s, ph⟩, L, g, R⟩ := by
    rintro (h | h)
    · have h' := congrArg (fun x => x.ph) h
      exact hph (by simpa [finTM] using h')
    · have h' := congrArg (fun x => x.ph) h
      exact hph (by simpa [finTM] using h')
  have h2 : ¬ (exStepTM blk ι blank).halted ⟨⟨e, s, ph⟩, L, g, R⟩ := by
    rintro (h | h)
    · have h' := congrArg (fun x => x.ph) h
      exact hph (by simpa [exStepTM] using h')
    · have h' := congrArg (fun x => x.ph) h
      exact hph (by simpa [exStepTM] using h')
  simp only [TM.step]
  rw [if_neg h1, if_neg h2]
  cases ph with
  | ex => rfl
  | ins => rfl
  | done => exact absurd rfl hph

/-- **`run` 委托**：只要前 `n` 步（在 `exStepTM` 下）都没进 `StPh.done`，
`finTM.run n = exStepTM.run n`。用于把已证的 `exStep_run` 原样搬进 `finTM`。 -/
theorem fin_run_eq_of_never_done (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ)
    (n : ℕ) (c : Cfg (ESSt Γ) Γ)
    (hnd : ∀ j, j < n → ((exStepTM blk ι blank).run j c).state.ph ≠ StPh.done) :
    (finTM blk ι blank).run n c = (exStepTM blk ι blank).run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 = n + 1 from rfl, TM.run, TM.run]
    -- 先证这一步两台机相同
    obtain ⟨⟨e, s, ph⟩, L, g, R⟩ := c
    have h0 : ph ≠ StPh.done := hnd 0 (Nat.zero_lt_succ n)
    have hstep : (finTM blk ι blank).step ⟨⟨e, s, ph⟩, L, g, R⟩
        = (exStepTM blk ι blank).step ⟨⟨e, s, ph⟩, L, g, R⟩ :=
      fin_step_eq blk ι blank e s ph h0 L g R
    rw [hstep]
    refine ih ((exStepTM blk ι blank).step ⟨⟨e, s, ph⟩, L, g, R⟩) ?_
    intro j hj
    have := hnd (j + 1) (Nat.succ_lt_succ hj)
    simpa [TM.run] using this

/-! ## 3. `ins` 相位的收尾两步（一步式） -/

/-- `ins` 相位、`s.ph = done` ⇒ 一步翻 `StPh.done`（原地不动，纸带原样）。 -/
theorem exStep_ins_done_step (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ)
    (e : ESt Γ) (s : ShSt Γ) (hsp : s.ph = ShPh.done)
    (L : List Γ) (g : Γ) (R : List Γ) :
    (exStepTM blk ι blank).step ⟨⟨e, s, StPh.ins⟩, L, g, R⟩
      = ⟨⟨e, s, StPh.done⟩, L, g, R⟩ := by
  have hnh : ¬ (exStepTM blk ι blank).halted ⟨⟨e, s, StPh.ins⟩, L, g, R⟩ := by
    rintro (h | h)
    · have h' := congrArg (fun x => x.ph) h
      exact (by simp [exStepTM] : StPh.ins ≠ StPh.done) (by simpa [exStepTM] using h')
    · have h' := congrArg (fun x => x.ph) h
      exact (by simp [exStepTM] : StPh.ins ≠ StPh.done) (by simpa [exStepTM] using h')
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨e, s, StPh.ins⟩ g
      = (⟨e, s, StPh.done⟩, g, Dir.stay) := by
    simp [exStepTM, hsp]
  rw [hδ]; rfl

/-- `ins` 相位、延迟线全空 `(⊥,⊥,⊥)`、当前格空白 ⇒ **一步**把 `s.ph` 翻 `done`（原地不动）。 -/
theorem exStep_ins_flush_done (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ)
    (e : ESt Γ) (L : List Γ) (g : Γ) (R : List Γ) (hg : g = blank) :
    (exStepTM blk ι blank).step
        ⟨⟨e, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩, L, g, R⟩
      = ⟨⟨e, ⟨blank, blank, blank, ShPh.done⟩, StPh.ins⟩, L, g, R⟩ := by
  have hnh : ¬ (exStepTM blk ι blank).halted
      ⟨⟨e, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩, L, g, R⟩ := by
    rintro (h | h)
    · have h' := congrArg (fun x => x.ph) h
      exact (by simp [exStepTM] : StPh.ins ≠ StPh.done) (by simpa [exStepTM] using h')
    · have h' := congrArg (fun x => x.ph) h
      exact (by simp [exStepTM] : StPh.ins ≠ StPh.done) (by simpa [exStepTM] using h')
  rw [TM.step, if_neg hnh, hg]
  have hδ : (exStepTM blk ι blank).δ ⟨e, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩ blank
      = (⟨e, ⟨blank, blank, blank, ShPh.done⟩, StPh.ins⟩, blank, Dir.stay) := by
    simp [exStepTM, PvsNP.InterpBTranscribeFin4.ins3TM]
  rw [hδ]; rfl

/-- **`finTM` 的归零一步**：`StPh.done` 且 `e.a ≠ blank` ⇒ 一步把 `e.a := blank`、进 `accept`。 -/
theorem fin_done_step (blk : Γ → Blk4) (ι : Option Bool → Γ) (blank : Γ)
    (e : ESt Γ) (s : ShSt Γ) (he : e.a ≠ blank)
    (L : List Γ) (g : Γ) (R : List Γ) :
    (finTM blk ι blank).step ⟨⟨e, s, StPh.done⟩, L, g, R⟩
      = ⟨⟨⟨blank, e.ph⟩, s, StPh.done⟩, L, g, R⟩ := by
  have hnh : ¬ (finTM blk ι blank).halted ⟨⟨e, s, StPh.done⟩, L, g, R⟩ := by
    rintro (h | h)
    · have h' := congrArg (fun x => x.e.a) h
      exact he (by simpa [finTM] using h')
    · have h' := congrArg (fun x => x.e.a) h
      exact he (by simpa [finTM] using h')
  rw [TM.step, if_neg hnh]
  have hδ : (finTM blk ι blank).δ ⟨e, s, StPh.done⟩ g
      = (⟨⟨blank, e.ph⟩, s, StPh.done⟩, g, Dir.stay) := by
    simp [finTM, he]
  rw [hδ]; rfl

/-! ## 4. 单符号机 `expandOneDoneTM` 的收尾 3 步 -/

/-- 收尾机落在编码器字母表上的版本（`quad`/`id`/`none`，与 `expandOneTM` 同参）。 -/
def expandOneDoneTM : TM (ESSt (Option Bool)) (Option Bool) :=
  finTM quad id none

theorem expandOneDone_blank : expandOneDoneTM.blank = none := rfl

/-- **收尾 3 步**：从 `expandOne_run` 的出口（`StPh.ins`、延迟线全空、当前格空白）出发，
3 步即达 `accept`，纸带原样。（`c ≠ none`：读到的符号非空白。） -/
theorem expandOneDone_tail3 (c : Option Bool) (hc : c ≠ none) (L : List (Option Bool)) :
    (finTM quad id none).run 3
        ⟨⟨⟨c, EPh.done⟩, ⟨none, none, none, ShPh.run⟩, StPh.ins⟩, L, none, []⟩
      = ⟨(finTM quad id none).accept, L, none, []⟩ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [fin_step_eq quad id none ⟨c, EPh.done⟩ ⟨none, none, none, ShPh.run⟩ StPh.ins
        (by simp) L none []]
  rw [exStep_ins_flush_done quad id none ⟨c, EPh.done⟩ L none [] rfl]
  rw [fin_step_eq quad id none ⟨c, EPh.done⟩ ⟨none, none, none, ShPh.done⟩ StPh.ins
        (by simp) L none []]
  rw [exStep_ins_done_step quad id none ⟨c, EPh.done⟩ ⟨none, none, none, ShPh.done⟩ rfl
        L none []]
  rw [fin_done_step quad id none ⟨c, EPh.done⟩ ⟨none, none, none, ShPh.done⟩ hc L none []]
  rfl

/-! ## 5. 整段闭式：`S + 3` 步（`S = 4+1+(|R|+1+3)`） -/

/-- **单符号「读→写 4 格→后缀右移 3→收尾→accept」整段闭式**。

前置：`L` 左带、头 `c`、右侧 `⊥⊥⊥ ++ (g::R)`（`g`、`R` 全非空白）、`c ≠ ⊥`。
结论：`S + 3` 步（`S = 4+1+(|R|+1+3)`）后状态 = `accept`，
左带 = `(g::R).reverse ++ ⊥⊥⊥ ++ encLeft4 quad [c] ++ L`（正是 `encIn`/`bz` 的左带形态），头空白、右带空。

`hnd` 是「前 `S` 步不进 `StPh.done`」——`exStep_run` 的相位轨迹（`ex`→`ins`）保证它成立；
本卡把它作显式假设（见 NOTES §4，`Station.safe` 正是它的逐点版）。 -/
theorem expandOneDone_run (a0 : Option Bool) (L : List (Option Bool)) (c : Option Bool)
    (g : Option Bool) (R : List (Option Bool)) (hg : g ≠ none) (hc : c ≠ none)
    (hR : ∀ x ∈ R, x ≠ none)
    (hnd : ∀ j, j < 4 + 1 + (R.length + 1 + 3) →
      ((expandOneTM).run j
        ⟨⟨⟨a0, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, L, c,
          none :: none :: none :: (g :: R)⟩).state.ph ≠ StPh.done) :
    (finTM quad id none).run (4 + 1 + (R.length + 1 + 3) + 3)
        ⟨⟨⟨a0, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, L, c,
          none :: none :: none :: (g :: R)⟩
      = ⟨(finTM quad id none).accept,
          (g :: R).reverse ++ [none, none, none] ++ PvsNP.BlockSim.encLeft4 quad [c] ++ L,
          none, []⟩ := by
  rw [show 4 + 1 + (R.length + 1 + 3) + 3 = (4 + 1 + (R.length + 1 + 3)) + 3 from rfl]
  rw [TM.run_add]
  rw [fin_run_eq_of_never_done quad id none (4 + 1 + (R.length + 1 + 3)) _ hnd]
  have hrun := expandOne_run a0 L c g R hg hR
  simp only [expandOneTM] at hrun
  rw [hrun]
  exact expandOneDone_tail3 c hc _

end MvFrontEncStack
end PvsNP

#print axioms PvsNP.MvFrontEncStack.fin_step_eq
#print axioms PvsNP.MvFrontEncStack.fin_run_eq_of_never_done
#print axioms PvsNP.MvFrontEncStack.expandOneDone_tail3
#print axioms PvsNP.MvFrontEncStack.expandOneDone_run
