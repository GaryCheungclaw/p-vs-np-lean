import PvsNP.InterpBTranscribeFin4

/-!
# L226 · 单符号整步 `exStepTM`（写 4 格 + 后缀右移 3 格合一）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L226.md`。

L223（`ee489e1` / `f9fe643`）里 `exOne`（4 步写回 4 格）与 `ins3TM`（后缀右移 3 格）
是**两台独立的机**。本文件把它们并进**一台合并状态机** `exStepTM`：

* 状态 = `⟨e : ESt Γ, s : ShSt Γ, ph : StPh⟩`：`ph = .ex` 跑 `exOne` 的相位、`.ins` 跑 `ins3` 的相位；
* 相位切换：`exOne` 写完第 4 格（`e.ph = done`）后**一步**「原地写、右移、切 `.ins`、延迟线清空」，
  把后缀交给 `ins3`；
* 单符号整步 `exStep_run`（`|R|+9` 步，`R` = 去掉第一个后缀符号后的尾巴）：
  纸带 `L.reverse ++ (blk c).toList.map ι ++ ⊥⊥⊥ ++ (g::R) ++ [⊥]`，
  即**写出 4 格 + 后缀整体右移 3 格**——一次处理一个符号。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-! ## §1 合并状态机 `exStepTM` -/

/-- 合并相位：`ex` = `exOne` 段，`ins` = `ins3` 段，`done` = 停机。 -/
inductive StPh
  | ex | ins | done
  deriving DecidableEq, Repr

/-- 合并状态：`exOne` 的状态 `e` + `ins3` 的状态 `s` + 相位。 -/
structure ESSt (Γ : Type) where
  e : ESt Γ
  s : ShSt Γ
  ph : StPh
  deriving DecidableEq

/-- **合并机**：`ex` 相位跑 `exOne` 的 `δ`；`e.ph = done` 时一步右移切 `ins`；
`ins` 相位跑 `ins3TM` 的 `δ`；`s.ph = done` 时切 `StPh.done`。 -/
def exStepTM {Γ : Type} [DecidableEq Γ] (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ)
    (blank : Γ) : TM (ESSt Γ) Γ where
  start := ⟨⟨blank, EPh.rd⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ex⟩
  accept := ⟨⟨blank, EPh.done⟩, ⟨blank, blank, blank, ShPh.done⟩, StPh.done⟩
  reject := ⟨⟨blank, EPh.done⟩, ⟨blank, blank, blank, ShPh.done⟩, StPh.done⟩
  blank := blank
  inp := fun _ => blank
  δ := fun st g =>
    match st.ph with
    | StPh.ex =>
        match st.e.ph with
        | EPh.done =>
            (⟨st.e, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩, g, Dir.right)
        | _ =>
            let ⟨e', a', d⟩ := (exOne blk ι blank).δ st.e g
            (⟨e', st.s, StPh.ex⟩, a', d)
    | StPh.ins =>
        if st.s.ph = ShPh.done then (⟨st.e, st.s, StPh.done⟩, g, Dir.stay)
        else
          let ⟨s', a', d⟩ := (ins3TM blank).δ st.s g
          (⟨st.e, s', StPh.ins⟩, a', d)
    | StPh.done => (st, g, Dir.stay)

section Step

variable {Γ : Type} [DecidableEq Γ] {blk : Γ → BlockSim.Blk4}
  {ι : Option Bool → Γ} {blank : Γ}

/-- 相位非 `done` ⇒ 不停机。 -/
theorem exStep_not_halted (e : ESt Γ) (s : ShSt Γ) (ph : StPh) (hph : ph ≠ StPh.done)
    (L : List Γ) (g : Γ) (R : List Γ) :
    ¬ (exStepTM blk ι blank).halted ⟨⟨e, s, ph⟩, L, g, R⟩ := by
  rintro (h | h)
  · have h' : ph = StPh.done := by
      have := congrArg ESSt.ph h; simpa [exStepTM] using this
    exact hph h'
  · have h' : ph = StPh.done := by
      have := congrArg ESSt.ph h; simpa [exStepTM] using this
    exact hph h'

/-! ### `ex` 相位：`exOne` 的 4 步（状态上抬） -/

theorem exStep_step_rd (s : ShSt Γ) (a0 : Γ) (L : List Γ) (c b1 : Γ) (r : List Γ) :
    (exStepTM blk ι blank).step ⟨⟨⟨a0, EPh.rd⟩, s, StPh.ex⟩, L, c, b1 :: r⟩
      = ⟨⟨⟨c, EPh.w1⟩, s, StPh.ex⟩, ι (blk c).c0 :: L, b1, r⟩ := by
  have hnh := exStep_not_halted (blk := blk) (ι := ι) (blank := blank)
    ⟨a0, EPh.rd⟩ s StPh.ex (by simp) L c (b1 :: r)
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨⟨a0, EPh.rd⟩, s, StPh.ex⟩ c
      = (⟨⟨c, EPh.w1⟩, s, StPh.ex⟩, ι (blk c).c0, Dir.right) := by
    simp [exStepTM, exOne]
  rw [hδ]; rfl

theorem exStep_step_w1 (s : ShSt Γ) (c : Γ) (L : List Γ) (b1 b2 : Γ) (r : List Γ) :
    (exStepTM blk ι blank).step ⟨⟨⟨c, EPh.w1⟩, s, StPh.ex⟩, L, b1, b2 :: r⟩
      = ⟨⟨⟨c, EPh.w2⟩, s, StPh.ex⟩, ι (blk c).c1 :: L, b2, r⟩ := by
  have hnh := exStep_not_halted (blk := blk) (ι := ι) (blank := blank)
    ⟨c, EPh.w1⟩ s StPh.ex (by simp) L b1 (b2 :: r)
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨⟨c, EPh.w1⟩, s, StPh.ex⟩ b1
      = (⟨⟨c, EPh.w2⟩, s, StPh.ex⟩, ι (blk c).c1, Dir.right) := by
    simp [exStepTM, exOne]
  rw [hδ]; rfl

theorem exStep_step_w2 (s : ShSt Γ) (c : Γ) (L : List Γ) (b1 b2 : Γ) (r : List Γ) :
    (exStepTM blk ι blank).step ⟨⟨⟨c, EPh.w2⟩, s, StPh.ex⟩, L, b1, b2 :: r⟩
      = ⟨⟨⟨c, EPh.w3⟩, s, StPh.ex⟩, ι (blk c).c2 :: L, b2, r⟩ := by
  have hnh := exStep_not_halted (blk := blk) (ι := ι) (blank := blank)
    ⟨c, EPh.w2⟩ s StPh.ex (by simp) L b1 (b2 :: r)
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨⟨c, EPh.w2⟩, s, StPh.ex⟩ b1
      = (⟨⟨c, EPh.w3⟩, s, StPh.ex⟩, ι (blk c).c2, Dir.right) := by
    simp [exStepTM, exOne]
  rw [hδ]; rfl

theorem exStep_step_w3 (s : ShSt Γ) (c : Γ) (L : List Γ) (b3 : Γ) (r : List Γ) :
    (exStepTM blk ι blank).step ⟨⟨⟨c, EPh.w3⟩, s, StPh.ex⟩, L, b3, r⟩
      = ⟨⟨⟨c, EPh.done⟩, s, StPh.ex⟩, L, ι (blk c).c3, r⟩ := by
  have hnh := exStep_not_halted (blk := blk) (ι := ι) (blank := blank)
    ⟨c, EPh.w3⟩ s StPh.ex (by simp) L b3 r
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨⟨c, EPh.w3⟩, s, StPh.ex⟩ b3
      = (⟨⟨c, EPh.done⟩, s, StPh.ex⟩, ι (blk c).c3, Dir.stay) := by
    simp [exStepTM, exOne]
  rw [hδ]; rfl

/-! ### 相位切换：写完 4 格后一步「右移 + 切 `.ins` + 清空延迟线」 -/

theorem exStep_step_fin_cons (s : ShSt Γ) (c : Γ) (L : List Γ) (g b : Γ) (R : List Γ) :
    (exStepTM blk ι blank).step ⟨⟨⟨c, EPh.done⟩, s, StPh.ex⟩, L, g, b :: R⟩
      = ⟨⟨⟨c, EPh.done⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩, g :: L, b, R⟩ := by
  have hnh := exStep_not_halted (blk := blk) (ι := ι) (blank := blank)
    ⟨c, EPh.done⟩ s StPh.ex (by simp) L g (b :: R)
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨⟨c, EPh.done⟩, s, StPh.ex⟩ g
      = (⟨⟨c, EPh.done⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩, g, Dir.right) := by
    simp [exStepTM]
  rw [hδ]; rfl

theorem exStep_step_fin_nil (s : ShSt Γ) (c : Γ) (L : List Γ) (g : Γ) :
    (exStepTM blk ι blank).step ⟨⟨⟨c, EPh.done⟩, s, StPh.ex⟩, L, g, []⟩
      = ⟨⟨⟨c, EPh.done⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩, g :: L, blank, []⟩ := by
  have hnh := exStep_not_halted (blk := blk) (ι := ι) (blank := blank)
    ⟨c, EPh.done⟩ s StPh.ex (by simp) L g []
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨⟨c, EPh.done⟩, s, StPh.ex⟩ g
      = (⟨⟨c, EPh.done⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩, g, Dir.right) := by
    simp [exStepTM]
  rw [hδ]; rfl

/-! ### `ins` 相位：`ins3TM` 的步（状态上抬） -/

theorem exStep_ins_cons (e : ESt Γ) (a b c : Γ) (L : List Γ) (g g₁ : Γ) (r : List Γ)
    (hg : g ≠ blank) :
    (exStepTM blk ι blank).step ⟨⟨e, ⟨a, b, c, ShPh.run⟩, StPh.ins⟩, L, g, g₁ :: r⟩
      = ⟨⟨e, ⟨b, c, g, ShPh.run⟩, StPh.ins⟩, a :: L, g₁, r⟩ := by
  have hnh := exStep_not_halted (blk := blk) (ι := ι) (blank := blank)
    e ⟨a, b, c, ShPh.run⟩ StPh.ins (by simp) L g (g₁ :: r)
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨e, ⟨a, b, c, ShPh.run⟩, StPh.ins⟩ g
      = (⟨e, ⟨b, c, g, ShPh.run⟩, StPh.ins⟩, a, Dir.right) := by
    simp [exStepTM, ins3TM, hg]
  rw [hδ]; rfl

theorem exStep_ins_nil (e : ESt Γ) (a b c : Γ) (L : List Γ) (g : Γ) (hg : g ≠ blank) :
    (exStepTM blk ι blank).step ⟨⟨e, ⟨a, b, c, ShPh.run⟩, StPh.ins⟩, L, g, []⟩
      = ⟨⟨e, ⟨b, c, g, ShPh.run⟩, StPh.ins⟩, a :: L, blank, []⟩ := by
  have hnh := exStep_not_halted (blk := blk) (ι := ι) (blank := blank)
    e ⟨a, b, c, ShPh.run⟩ StPh.ins (by simp) L g []
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨e, ⟨a, b, c, ShPh.run⟩, StPh.ins⟩ g
      = (⟨e, ⟨b, c, g, ShPh.run⟩, StPh.ins⟩, a, Dir.right) := by
    simp [exStepTM, ins3TM, hg]
  rw [hδ]; rfl

theorem exStep_ins_blank (e : ESt Γ) (a b c : Γ) (L : List Γ)
    (hnb : ¬ (a = blank ∧ b = blank ∧ c = blank)) :
    (exStepTM blk ι blank).step ⟨⟨e, ⟨a, b, c, ShPh.run⟩, StPh.ins⟩, L, blank, []⟩
      = ⟨⟨e, ⟨b, c, blank, ShPh.run⟩, StPh.ins⟩, a :: L, blank, []⟩ := by
  have hnh := exStep_not_halted (blk := blk) (ι := ι) (blank := blank)
    e ⟨a, b, c, ShPh.run⟩ StPh.ins (by simp) L blank []
  rw [TM.step, if_neg hnh]
  have hδ : (exStepTM blk ι blank).δ ⟨e, ⟨a, b, c, ShPh.run⟩, StPh.ins⟩ blank
      = (⟨e, ⟨b, c, blank, ShPh.run⟩, StPh.ins⟩, a, Dir.right) := by
    simp [exStepTM, ins3TM, hnb]
  rw [hδ]; rfl

theorem exStep_ins_flush3 (e : ESt Γ) (a b c : Γ) (L : List Γ) (hc : c ≠ blank) :
    (exStepTM blk ι blank).run 3 ⟨⟨e, ⟨a, b, c, ShPh.run⟩, StPh.ins⟩, L, blank, []⟩
      = ⟨⟨e, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩, c :: b :: a :: L, blank, []⟩ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [exStep_ins_blank e a b c L (by rintro ⟨-, -, h⟩; exact hc h)]
  rw [exStep_ins_blank e b c blank (a :: L) (by rintro ⟨-, h, -⟩; exact hc h)]
  rw [exStep_ins_blank e c blank blank (b :: a :: L) (by rintro ⟨h, -, -⟩; exact hc h)]
  rfl

/-! ### `run` 闭式：`ex` 相 4 步 + 切换 1 步 + `ins` 相

`ins` 相位走的是 `ins3TM` 的步，只是状态上抬，故 `exStep_ins_run` 逐行复刻 `ins3_run`。 -/

/-- `ins` 相位 `run` 闭式（`ins3_run` 的状态上抬版）。 -/
theorem exStep_ins_run (e : ESt Γ) (a b c : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    (exStepTM blk ι blank).run (R.length + 1 + 3)
        ⟨⟨e, ⟨a, b, c, ShPh.run⟩, StPh.ins⟩, L, g, R⟩
      = ⟨⟨e, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩,
          ([a, b, c] ++ (g :: R)).reverse ++ L, blank, []⟩ := by
  induction R generalizing a b c L g with
  | nil =>
      rw [show ([] : List Γ).length + 1 + 3 = 3 + 1 from rfl, TM.run]
      rw [exStep_ins_nil e a b c L g hg]
      rw [exStep_ins_flush3 e b c g (a :: L) hg]
      simp
  | cons g₁ R' ih =>
      rw [show (g₁ :: R').length + 1 + 3 = (R'.length + 1 + 3) + 1 from rfl, TM.run]
      rw [exStep_ins_cons e a b c L g g₁ R' hg]
      rw [ih b c g (a :: L) g₁ (hR g₁ (by simp)) (fun x hx => hR x (List.mem_cons_of_mem g₁ hx))]
      simp [List.reverse_cons, List.append_assoc]

/-- `ex` 相位 4 步（`ex_one_run` 的状态上抬版）。 -/
theorem exStep_four_run (a0 : Γ) (L : List Γ) (c b1 b2 b3 : Γ) (R : List Γ) :
    (exStepTM blk ι blank).run 4
        ⟨⟨⟨a0, EPh.rd⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ex⟩, L, c,
          b1 :: b2 :: b3 :: R⟩
      = ⟨⟨⟨c, EPh.done⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ex⟩,
          ι (blk c).c2 :: ι (blk c).c1 :: ι (blk c).c0 :: L, ι (blk c).c3, R⟩ := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run]
  rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [exStep_step_rd ⟨blank, blank, blank, ShPh.run⟩ a0 L c b1 (b2 :: b3 :: R)]
  rw [exStep_step_w1 ⟨blank, blank, blank, ShPh.run⟩ c (ι (blk c).c0 :: L) b1 b2 (b3 :: R)]
  rw [exStep_step_w2 ⟨blank, blank, blank, ShPh.run⟩ c
        (ι (blk c).c1 :: ι (blk c).c0 :: L) b2 b3 R]
  rw [exStep_step_w3 ⟨blank, blank, blank, ShPh.run⟩ c
        (ι (blk c).c2 :: ι (blk c).c1 :: ι (blk c).c0 :: L) b3 R]
  rfl

/-- `run 1` 就是一步（合并机）。 -/
theorem exStep_run_one (c : Cfg (ESSt Γ) Γ) :
    (exStepTM blk ι blank).run 1 c = (exStepTM blk ι blank).step c := rfl

/-- **单符号整步 `run` 闭式**：`4 + 1 + (|R|+1+3)` 步读 `c`、写 4 格、后缀 `g :: R` 右移 3 格。 -/
theorem exStep_run (a0 : Γ) (L : List Γ) (c b1 b2 b3 g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    (exStepTM blk ι blank).run (4 + 1 + (R.length + 1 + 3))
        ⟨⟨⟨a0, EPh.rd⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ex⟩, L, c,
          b1 :: b2 :: b3 :: (g :: R)⟩
      = ⟨⟨⟨c, EPh.done⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ins⟩,
          ([blank, blank, blank] ++ (g :: R)).reverse ++
            (ι (blk c).c3 :: ι (blk c).c2 :: ι (blk c).c1 :: ι (blk c).c0 :: L),
          blank, []⟩ := by
  rw [show 4 + 1 + (R.length + 1 + 3) = 4 + (1 + (R.length + 1 + 3)) from by omega]
  rw [TM.run_add (M := exStepTM blk ι blank) 4 (1 + (R.length + 1 + 3))]
  rw [exStep_four_run (blk := blk) (ι := ι) (blank := blank) a0 L c b1 b2 b3 (g :: R)]
  rw [TM.run_add (M := exStepTM blk ι blank) 1 (R.length + 1 + 3)]
  rw [exStep_run_one (blk := blk) (ι := ι) (blank := blank)]
  rw [exStep_step_fin_cons ⟨blank, blank, blank, ShPh.run⟩ c
        (ι (blk c).c2 :: ι (blk c).c1 :: ι (blk c).c0 :: L) (ι (blk c).c3) g R]
  rw [exStep_ins_run (blk := blk) (ι := ι) (blank := blank) ⟨c, EPh.done⟩
        blank blank blank
        (ι (blk c).c3 :: ι (blk c).c2 :: ι (blk c).c1 :: ι (blk c).c0 :: L) g R hg hR]

/-- **单符号整步的纸带效果**：`L.reverse ++ (blk c).toList.map ι ++ ⊥⊥⊥ ++ (g::R) ++ [⊥]`。 -/
theorem exStep_allCells (a0 : Γ) (L : List Γ) (c b1 b2 b3 g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    PvsNP.InterpBTranscribe.allCells
        ((exStepTM blk ι blank).run (4 + 1 + (R.length + 1 + 3))
          ⟨⟨⟨a0, EPh.rd⟩, ⟨blank, blank, blank, ShPh.run⟩, StPh.ex⟩, L, c,
            b1 :: b2 :: b3 :: (g :: R)⟩)
      = L.reverse ++ (BlockSim.Blk4.toList (blk c)).map ι ++ [blank, blank, blank] ++
          (g :: R) ++ [blank] := by
  rw [exStep_run (blk := blk) (ι := ι) (blank := blank) a0 L c b1 b2 b3 g R hg hR]
  simp [PvsNP.InterpBTranscribe.allCells, BlockSim.Blk4.toList, List.reverse_cons,
    List.append_assoc]

/-- 单符号整步的步数账：`|R|+9 ≤ 2·(|R|+1) + 8`（每符号摊销）。 -/
theorem exStep_cost (R : List Γ) : 4 + 1 + (R.length + 1 + 3) ≤ 2 * (R.length + 1) + 8 := by
  omega

end Step

end InterpBTranscribeFin4
end PvsNP
