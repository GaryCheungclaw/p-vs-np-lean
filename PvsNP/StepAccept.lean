/-
# L7bg · 57 步落 accept（补齐 `Sum.inl accP` 端到端缺口）

交接卡：`CARD_L7bg_落accept.md`。只新增本文件，不改已有件；只做右向。

## 为什么要换口径（路 B）

`StepTMV2.pdelta` 把「子机 accept」解释成**相位跃迁**：

* 子机 `accept` ⇒ 结果仍是运行态 `Sum.inr ⟨next p, start⟩`；
* 只有子机 `reject` ⇒ 才落 `Sum.inl badP`。

而 `stepV2Shift` 里 `accP = badP = .phShift`，于是

* `phaseTM.accept = phaseTM.reject`（字面相同，见 `accept_eq_reject`）；
* 任何 `Sum.inl` 态都只能由 reject 分支产生（`pdelta_inl`）。

所以「落 `Sum.inl accP`」这条口径在这台机器上**永远无法区分接受与拒绝**，
也不是流水线的真实观测点。流水线的语义是「跑完 57 步、带面被改写成一个格」，
故接受应当写成**构型谓词**：

`IsAccepting`: 相位回到 `phShift` 起点、读头停在固定位置（`left.length = 2`）的 `sep` 上。

本文件的交付：57 步后该谓词成立，且该处整机**不停机**（`halted` 判不了它），
这正面说明为什么必须用构型谓词而不是 `TM.accept`。
-/
import PvsNP.StepV2Compose

namespace PvsNP
namespace StepAccept

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2
open PvsNP.StepV2Shift
open PvsNP.StepV2Compose

set_option autoImplicit false
set_option maxRecDepth 40000

abbrev G : Type := Option V3Sym

/-! ## 1. 口径：`Sum.inl` 为什么不能当接受 -/

/-- `stepV2Shift` 的「接受相位」与「坏相位」是同一个。 -/
theorem accP_eq_badP (v s' : ℕ) :
    (stepV2Shift v s').accP = (stepV2Shift v s').badP := rfl

/-- 因此整机的 `accept` 与 `reject` 字面相同：`TM.halted` 判不出接受。 -/
theorem accept_eq_reject (v s' : ℕ) :
    (phaseTM (stepV2Shift v s')).accept = (phaseTM (stepV2Shift v s')).reject := rfl

/-- `pdelta` 的接受分支永远回运行态（相位前进），绝不产生 `Sum.inl`。 -/
theorem pdelta_accept {S : PhaseSys G} (p : S.P) (q : S.Q p) (a : G)
    (h : ((S.M p).δ q a).1 = (S.M p).accept) :
    (pdelta S (runSt p q) a).1 = runSt (S.next p) (S.M (S.next p)).start := by
  have hp : runSt p q = Sum.inr ⟨p, q⟩ := rfl
  rw [hp]
  simp only [pdelta, h, ite_true]
  rfl

/-- `Sum.inl` 态的一步：原地自环进 `Sum.inl badP`（即「停机标签」侧）。 -/
theorem pdelta_inl (S : PhaseSys G) (x : S.P) (a : G) :
    pdelta S (Sum.inl x) a = (Sum.inl S.badP, a, Dir.stay) := rfl

/-! ## 2. 接受判据（构型谓词） -/

/-- **接受构型**：相位回到 `phShift` 起点、读头在固定位置（左带长为 2）的 `sep` 上。 -/
def IsAccepting (v s' : ℕ) (c : Cfg (St (stepV2Shift v s')) G) : Prop :=
  c.state = runSt PhS.phShift ShiftRightV3TM.tm.start ∧
  c.left.length = 2 ∧
  c.head = some V3Sym.sep

instance (v s' : ℕ) (c : Cfg (St (stepV2Shift v s')) G) : Decidable (IsAccepting v s' c) := by
  unfold IsAccepting
  infer_instance

/-- 展开/消去用。 -/
@[simp] theorem isAccepting_iff {v s' : ℕ} {c : Cfg (St (stepV2Shift v s')) G} :
    IsAccepting v s' c ↔
      c.state = runSt PhS.phShift ShiftRightV3TM.tm.start ∧
      c.left.length = 2 ∧
      c.head = some V3Sym.sep := Iff.rfl

/-! ## 3. 主定理：57 步后接受 -/

/-- **`stepV2_accept_right`（57 步）**：从 `entryS` 起跑 57 步即落接受构型。 -/
theorem stepV2_accept_right (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    IsAccepting v s' ((phaseTM (stepV2Shift v s')).run 57 (entryS v s')) := by
  unfold IsAccepting
  rw [stepV2_shift_right_run v s' hv hs]
  exact ⟨rfl, by simp [ShiftRightV3TM.emb], rfl⟩

/-- 分量形式：状态 / 读头位置 / 读头符号三条同时成立。 -/
theorem stepV2_accept_right_parts (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ((phaseTM (stepV2Shift v s')).run 57 (entryS v s')).state
        = runSt PhS.phShift ShiftRightV3TM.tm.start ∧
    ((phaseTM (stepV2Shift v s')).run 57 (entryS v s')).left.length = 2 ∧
    ((phaseTM (stepV2Shift v s')).run 57 (entryS v s')).head = some V3Sym.sep :=
  stepV2_accept_right v s' hv hs

/-- 接受处的整条带面：`start · (b v · sep) · hd · E`（读头在 `sep` 上）。 -/
theorem accept_tape_shape (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftRightV3TM.tapeΓ ((phaseTM (stepV2Shift v s')).run 57 (entryS v s'))
      = some V3Sym.start ::
          (ShiftRightV3TM.emb [V3Sym.b v] ++
            some V3Sym.sep :: some V3Sym.hd :: exitTail s') := by
  rw [stepV2_shift_right_run v s' hv hs]
  simp [ShiftRightV3TM.tapeΓ, ShiftRightV3TM.emb]

/-! ## 4. 接受处不停机：`TM.accept` 口径确实不够用 -/

/-- 接受构型处整机**不是**停机态（相位仍是运行态 `Sum.inr`）。 -/
theorem accept_not_halted (v s' : ℕ) :
    ¬ (phaseTM (stepV2Shift v s')).halted
        ⟨runSt PhS.phShift ShiftRightV3TM.tm.start,
          ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start],
          some V3Sym.sep,
          some V3Sym.hd :: exitTail s'⟩ := by
  simp [TM.halted, phaseTM, runSt]

/-- 推论：57 步落点也不停机 ⇒ `haltsWithin` / `acceptsAt` 都认证不了它。 -/
theorem accept_not_halted_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ¬ (phaseTM (stepV2Shift v s')).halted
        ((phaseTM (stepV2Shift v s')).run 57 (entryS v s')) := by
  rw [stepV2_shift_right_run v s' hv hs]
  exact accept_not_halted v s'

/-! ## 5. 小测（`decide`） -/

/-- 小测：`v = s' = 1` 时 57 步后满足接受判据。 -/
example : IsAccepting 1 1 ((phaseTM (stepV2Shift 1 1)).run 57 (entryS 1 1)) :=
  stepV2_accept_right 1 1 (by decide) (by decide)

/-- 小测：接受处读头在 `sep` 上、左带长 2。 -/
example : ((phaseTM (stepV2Shift 1 1)).run 57 (entryS 1 1)).left.length = 2 :=
  (stepV2_accept_right_parts 1 1 (by decide) (by decide)).2.1

/-! ## 6. 公理表 -/

#print axioms accP_eq_badP
#print axioms accept_eq_reject
#print axioms pdelta_accept
#print axioms pdelta_inl
#print axioms stepV2_accept_right
#print axioms stepV2_accept_right_parts
#print axioms accept_tape_shape
#print axioms accept_not_halted
#print axioms accept_not_halted_run

end StepAccept
end PvsNP
