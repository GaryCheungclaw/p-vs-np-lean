/-
# L7at · 整步烟测 v3（k=1）

结论先说：**读机与写机串不上**。`read3FixedTM` 的状态空间是 `QF 1`、出口带面是原始
V3 zipper（头停在 `sep`）；而 `writeRewindShift` 的入口状态是 `Sum.inl (Sum.inl _)`
的三连机起始态、入口带面是 `initCfg`（头停最左 `start`）。两者状态类型不同、带面形态不同，
`SeqTM.seqTM` 的交接前提（`c₁.state = M₂.start` 且带面相等）无法成立——
需要额外的「桥」机器/引理，不在本卡弹药内。

因此按卡内 fallback 做**两两组合**：`writeRewindShift ⋯ writeStateRewindShift`，
并把「读三字段」作为独立定理（`read3_three_fields`）给出。交接前提以显式假设
`hhand` 记档（不隐藏）。
-/
import PvsNP.Read3Fixed
import PvsNP.WriteRewindShift
import PvsNP.WriteStateTriple

namespace PvsNP
namespace StepSmokeV3

open PvsNP.TapeV3
open PvsNP.WriteHeadV3TM

/-- 本文件统一用 `Option V3Sym` 作带字母（不用 `TapeV3.MyG`）。 -/
abbrev MyG : Type := Option V3Sym

/-- 读机 k=1 实例：`7*1+10 = 17` 步后三字段 `(q',a',d)` 到手、相位 `phDone`。 -/
theorem read3_three_fields (nq na nq' na' nd : ℕ) (La R : List Read3Fixed.Γ) :
    (Read3Fixed.read3FixedTM 1).run 17
        ⟨Read3Fixed.startQf 1,
          Read3Fixed.pref 1 nq' (some V3Sym.sep)
            (Read3Fixed.pref 1 na (some V3Sym.sep) La),
          some V3Sym.sep,
          Read3Fixed.cellm 1 na' ++ (Read3Fixed.cellm 1 nd ++ R)⟩
      = ⟨(Read3Fields.mkVal 1 (nq' % 2 ^ 1), Read3Fields.mkVal 1 (na' % 2 ^ 1), Read3Fields.mkVal 1 (nd % 2 ^ 1),
            Read3Fixed.phDone, Read3Fixed.mkCnt 1 0),
          Read3Fixed.pref 1 na' (some V3Sym.sep)
            (Read3Fixed.pref 1 nq' (some V3Sym.sep)
              (Read3Fixed.pref 1 na (some V3Sym.sep) La)),
          some V3Sym.sep,
          Read3Fixed.cellm 1 nd ++ R⟩ := by
  have h := Read3Fixed.read3Fixed_full 1 nq na nq' na' nd (by norm_num) La R
  simpa using h

/-- 写头值三连（k=1）。 -/
abbrev stepHead (v : ℕ) := WriteRewindShift.writeRewindShift 1 v

/-- 写状态三连（k=1）。 -/
abbrev stepState (s : ℕ) := WriteStateTriple.writeStateRewindShift 1 s

/-- 两两组合烟测机：先写头值、再写状态（k=1）。 -/
def stepSmoke (v s : ℕ) := SeqTM.seqTM (stepHead v) (stepState s)

/-- 写头值段步数（照抄 `writeRewindShift_run` 的显式形态，不化简）。 -/
def tHead (v : ℕ) (L : List ℕ) : ℕ :=
  (prehd 1 L).length + 1 + (bits 1 v).length + 1 +
    (((bits 1 v).reverse.map bitSym ++
      (some V3Sym.hd :: (cells 1 L.reverse).reverse.map some)).length + 2) +
    1 + (L.length * (1 + 1) + 4 * 1 + 5)

/-- 写状态段步数。 -/
def tState (s : ℕ) (L : List ℕ) (h y : ℕ) (R : List ℕ) : ℕ :=
  WriteStateTriple.steps 1 s L h y R

/-- **主定理**：两两组合，恰 `tHead + 1 + tState` 步后，带面 = 写状态机的记录面
`emb (encodeV3 1 ⟨h::L, y, R, s⟩)`；交接面以 `hhand` 显式记档。 -/
theorem stepSmoke_run (v s : ℕ) (L R : List ℕ) (h y : ℕ)
    (hwf : SeqTM.WF (stepState s))
    (c₀ : Cfg ((WriteHeadV3TM.Q 1 ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) MyG)
    (c₁ : Cfg ((WriteHeadV3TM.Q 1 ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) MyG)
    (h1 : (stepHead v).run (tHead v L) c₀ = c₁)
    (hacc : c₁.state = (stepHead v).accept)
    (hfirst : ∀ k < tHead v L, ((stepHead v).run k c₀).state ≠ (stepHead v).accept)
    (hhand : (⟨(stepState s).start, c₁.left, c₁.head, c₁.right⟩ :
        Cfg ((WriteStateV3TM.Q 1 ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) MyG)
      = WriteStateTriple.entryCfg 1 s L R h y) :
    (stepSmoke v s).run (tHead v L + 1 + tState s L h y R)
        (SeqTM.mapState Sum.inl c₀)
      = SeqTM.mapState Sum.inr
          ((stepState s).run (tState s L h y R)
            (WriteStateTriple.entryCfg 1 s L R h y)) ∧
    WriteStateTriple.tape
        ((stepSmoke v s).run (tHead v L + 1 + tState s L h y R)
          (SeqTM.mapState Sum.inl c₀))
      = ShiftRightV3TM.emb (encodeV3 1 ⟨h :: L, y, R, s⟩) := by
  have hne : (stepHead v).accept ≠ (stepHead v).reject := by
    simp [stepHead, WriteRewindShift.writeRewindShift]
  have hrun := SeqTM.seqTM_run (M₁ := stepHead v) (M₂ := stepState s) rfl hwf hne
    c₀ (tHead v L) (tState s L h y R) c₁ h1 hacc hfirst
  constructor
  · rw [stepSmoke, hrun, hhand]
  · rw [stepSmoke, hrun, hhand]
    simp only [SeqTM.mapState, WriteStateTriple.tape]
    exact (WriteStateTriple.writeStateRewindShift_run 1 s L R h y).2

/-- `decide` 小测：k=1 的读段步数确为 17。 -/
example : 7 * 1 + 10 = 17 := by decide

#print axioms stepSmoke_run
#print axioms read3_three_fields

end StepSmokeV3
end PvsNP
