/-
# L11f · `realTM15`：把 `back` 边接回 **Ph13 的** `bkShift`（修 L11a 的 24 点偏差）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 一句话
`realTM15` = `realTM14` 只换 `back` 一条边：`back → Ph13.bkShift`（状态字 `100+cid`、`Dir.right`），
不再经 `delta12 → delta10` 落到 **Ph10 的** `bkShift`（`76+cid`）。相差正好 **24**。
`init` 边与 `realTM14` 完全一致；其余相位要么委托 `delta12`（经 `lift3_13`）、要么走 `delta13`
（`bkShift` / `bkJoin` 两支），逐字不变。

## 主验收
1. `delta15_back` + `back_target_ph13`（`100+cid`）vs `back_target_ph10`（`76+cid`），`back_fix_gap`：`100+cid ≠ 76+cid`。
2. `delta15_eq_delta14_elsewhere`：除 `back` 外与 `delta14` 逐字一致。
3. `entry_run15`：入口闭式 `2·|x| + 5` 到 `popTst`（入口链不经过 `back`）。
-/

import PvsNP.SavitchDriverEntry
import PvsNP.SavitchBackMerge
import PvsNP.SavitchDepth2

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDriverBackFix

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverEntry

/-! ## §1 新 δ（只换 `back` 一条边）与 `realTM15` -/

/-- δ：`init` 同 `delta14`（读头格进进位、`stay`、转 `test`）；
**`back` 改走 Ph13 的 `bkShift`**（写回进位格、`right`、状态字 `100+cid`）；
其余 `Ph11` 相位委托 `delta12`（经 `lift3_13`）；`bkShift`/`bkJoin` 走 `delta13`。 -/
def delta15 (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .p11 (.p10 .init) => (st13 (.p11 (.p10 .test)) (sgOf g), g, Dir.stay)
  | .p11 (.p10 .back) => (st13 .bkShift (carryOf13 q), g, Dir.right)
  | .p11 p => lift3_13 (delta12 (st11 p (carryOf13 q)) g)
  | _ => delta13 q g

/-- **真机器 `realTM15`**：`Fin 108` 状态，`realTM14` 只换 `back` 一条边。 -/
def realTM15 : TM (Fin 108) Alph where
  start := st13 (.p11 (.p10 .init)) .bl
  accept := st13 (.p11 (.p10 .halt)) .z1
  reject := st13 (.p11 (.p10 .halt)) .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta15

theorem not_halted15 {p : Ph13} (hp : p ≠ .p11 (.p10 .halt)) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM15.halted (⟨st13 p c, l, a, r⟩ : Cfg (Fin 108) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z1 from hh)).1
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z0 from hh)).1

/-! ## §2 `back` 支 + 偏差见证（`100+cid` vs `76+cid`，差 24） -/

/-- `init`：读头格进进位、`stay`、转 `test`（与 `delta14_init` 逐字相同）。 -/
theorem delta15_init (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .init)) c) g
      = (st13 (.p11 (.p10 .test)) (sgOf g), g, Dir.stay) := by
  simp [delta15, phOf13_st, carryOf13_st]

/-- **修好的 `back` 边**：落 **Ph13 的** `bkShift`（不是 `delta14` 那条经 `delta12` 的路）。 -/
theorem delta15_back (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .back)) c) g = (st13 .bkShift c, g, Dir.right) := by
  simp [delta15, phOf13_st, carryOf13_st]

/-- `back` 的正确落点（Ph13 新相）：状态字 `100 + carryIdx c`。 -/
theorem back_target_ph13 (c : SG) : (st13 .bkShift c).val = 100 + carryIdx c :=
  st13_bkShift c

/-- `realTM14` 的错误落点（Ph10 旧相，`delta12 → delta10`）：状态字 `76 + carryIdx c`。 -/
theorem back_target_ph10 (c : SG) :
    (st13 (.p11 (.p10 .bkShift)) c).val = 76 + carryIdx c := by
  rw [st13_val]
  rfl

/-- **差 24**：两个落点状态字永不相同。 -/
theorem back_fix_gap (c : SG) : 100 + carryIdx c ≠ 76 + carryIdx c := by
  omega

/-- 状态层面的 `≠`：`st13 .bkShift c` 与 `st13 (.p11 (.p10 .bkShift)) c'` 不可能是同一状态。 -/
theorem back_state_gap {c c' : SG} : st13 .bkShift c ≠ st13 (.p11 (.p10 .bkShift)) c' := by
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-! ## §3 其余与 `delta14` 逐字一致（按相位分案） -/

theorem delta15_eq_delta14_elsewhere (q : Fin 108) (g : Alph)
    (hq : phOf13 q ≠ .p11 (.p10 .back)) : delta15 q g = delta14 q g := by
  cases h : phOf13 q with
  | p11 p =>
      cases p with
      | postPush => simp [delta15, delta14, h]
      | p10 p =>
          cases p <;> first
            | exact absurd h hq
            | simp [delta15, delta14, h]
  | bkShift => simp [delta15, delta14, h]
  | bkJoin => simp [delta15, delta14, h]

/-! ## §4 δ 的单支（除 `back` 外都经 `delta14` 的已证支） -/

theorem delta15_test (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .test)) c) g
      = (st13 (.p11 (.p10 .descend)) c, g, Dir.stay) := by
  rw [delta15_eq_delta14_elsewhere _ g (by rw [phOf13_st]; decide)]
  exact delta14_test c g

theorem delta15_descend (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .descend)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, g, Dir.stay) := by
  rw [delta15_eq_delta14_elsewhere _ g (by rw [phOf13_st]; decide)]
  exact delta14_descend c g

theorem delta15_postPush (c : SG) (g : Alph) :
    delta15 (st13 (.p11 .postPush) c) g
      = (st13 (.p11 (.p10 .popTst)) c, g, Dir.stay) := by
  rw [delta15_eq_delta14_elsewhere _ g (by rw [phOf13_st]; decide)]
  exact delta14_postPush c g

theorem delta15_pushRd_blank (c : SG) :
    delta15 (st13 (.p11 (.p10 .pushRd)) c) blankA
      = (st13 (.p11 .postPush) c, blankA, Dir.stay) := by
  rw [delta15_eq_delta14_elsewhere _ blankA (by rw [phOf13_st]; decide)]
  exact delta14_pushRd_blank c

theorem delta15_pushRd_nonblank (c : SG) (g : Alph) (h : g ≠ blankA) :
    delta15 (st13 (.p11 (.p10 .pushRd)) c) g
      = (st13 (.p11 (.p10 .pushWr)) (sgOf g), g, Dir.stay) := by
  rw [delta15_eq_delta14_elsewhere _ g (by rw [phOf13_st]; decide)]
  exact delta14_pushRd_nonblank c g h

theorem delta15_pushWr (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .pushWr)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, symOf c, Dir.right) := by
  rw [delta15_eq_delta14_elsewhere _ g (by rw [phOf13_st]; decide)]
  exact delta14_pushWr c g

/-! ## §5 单步定理（逐字带面） -/

theorem step_init15 (ck : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .init)) ck, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .test)) (sgOf g), l, g, r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .init)) (by decide) ck l g r
  have hδ : delta15 (st13 (.p11 (.p10 .init)) ck) g
      = (st13 (.p11 (.p10 .test)) (sgOf g), g, Dir.stay) := delta15_init ck g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_test15 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .descend)) c, l, g, r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .test)) (by decide) c l g r
  have hδ : delta15 (st13 (.p11 (.p10 .test)) c) g
      = (st13 (.p11 (.p10 .descend)) c, g, Dir.stay) := delta15_test c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_descend15 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .descend)) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushRd)) c, l, g, r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .descend)) (by decide) c l g r
  have hδ : delta15 (st13 (.p11 (.p10 .descend)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, g, Dir.stay) := delta15_descend c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_postPush15 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15.step (⟨st13 (.p11 .postPush) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .popTst)) c, l, g, r⟩ := by
  have hlt := not_halted15 (p := .p11 .postPush) (by decide) c l g r
  have hδ : delta15 (st13 (.p11 .postPush) c) g
      = (st13 (.p11 (.p10 .popTst)) c, g, Dir.stay) := delta15_postPush c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_pushRd_blank15 (c : SG) (l : List Alph) (r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .pushRd)) c, l, blankA, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 .postPush) c, l, blankA, r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .pushRd)) (by decide) c l blankA r
  have hδ : delta15 (st13 (.p11 (.p10 .pushRd)) c) blankA
      = (st13 (.p11 .postPush) c, blankA, Dir.stay) := delta15_pushRd_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_pushRd_cons15 (c : SG) (L : List Alph) (g : Alph) (r : List Alph)
    (h : g ≠ blankA) :
    realTM15.step (⟨st13 (.p11 (.p10 .pushRd)) c, L, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushWr)) (sgOf g), L, g, r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .pushRd)) (by decide) c L g r
  have hδ : delta15 (st13 (.p11 (.p10 .pushRd)) c) g
      = (st13 (.p11 (.p10 .pushWr)) (sgOf g), g, Dir.stay) :=
    delta15_pushRd_nonblank c g h
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_pushWr15 (c : SG) (L : List Alph) (g : Alph) (r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .pushWr)) c, L, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushRd)) c, symOf c :: L, headAlph r, r.tail⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .pushWr)) (by decide) c L g r
  have hδ : delta15 (st13 (.p11 (.p10 .pushWr)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, symOf c, Dir.right) := delta15_pushWr c g
  simp only [TM.step, hlt, ite_false]
  cases r with
  | nil => simp [TM.move, hδ, realTM15, headAlph]
  | cons b t => simp [TM.move, hδ, realTM15, headAlph]

/-! ## §6 消费整段（`2·|F|` 步，归纳；与 L11a 同构） -/

theorem inp_ne_blank15 (b : Bool) : realTM15.inp b ≠ blankA := by
  cases b <;> simp [realTM15, symOf_ne_blank]

theorem map_inp_ne_blank15 (x : List Bool) :
    ∀ a ∈ x.map realTM15.inp, a ≠ blankA := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  exact inp_ne_blank15 b

theorem consume_run15 (F : List Alph) (L : List Alph) (c : SG)
    (hall : ∀ x ∈ F, x ≠ blankA) :
    realTM15.run (2 * F.length)
        (⟨st13 (.p11 (.p10 .pushRd)) c, L, headAlph F, F.tail⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushRd)) (lastCarryA c F), F.reverse ++ L, blankA, []⟩ := by
  induction F generalizing L c with
  | nil => rfl
  | cons a t ih =>
      have hne : a ≠ blankA := hall a (by simp)
      have ht : ∀ x ∈ t, x ≠ blankA := fun x hx => hall x (by simp [hx])
      have hlen : 2 * (a :: t).length = 2 + 2 * t.length := by
        simp only [List.length_cons]; ring
      rw [hlen, TM.run_add realTM15 2 (2 * t.length)]
      show realTM15.run (2 * t.length)
        (realTM15.step (realTM15.step
          (⟨st13 (.p11 (.p10 .pushRd)) c, L, a, t⟩ : Cfg (Fin 108) Alph))) = _
      rw [step_pushRd_cons15 c L a t hne, step_pushWr15 (sgOf a) L a t,
        symOf_sgOf a hne]
      rw [ih (a :: L) (sgOf a) ht]
      simp [lastCarryA, lastSym, List.reverse_cons, List.append_assoc]

/-! ## §7 入口 `2·|x| + 5` 到 `popTst` -/

theorem entry_three_aux15 (g : Alph) (r : List Alph) :
    realTM15.run 3
        (⟨st13 (.p11 (.p10 .init)) .bl, [], g, r⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushRd)) (sgOf g), [], g, r⟩ := by
  show realTM15.step (realTM15.step (realTM15.step
      (⟨st13 (.p11 (.p10 .init)) .bl, [], g, r⟩ : Cfg (Fin 108) Alph))) = _
  rw [step_init15, step_test15, step_descend15]

theorem consume_to_popTst15 (F : List Alph) (c : SG) (hne : F ≠ [])
    (hall : ∀ x ∈ F, x ≠ blankA) :
    realTM15.run (2 * F.length + 2)
        (⟨st13 (.p11 (.p10 .pushRd)) c, [], headAlph F, F.tail⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popTst)) (lastCarryA c F), F.reverse, blankA, []⟩ := by
  rw [show 2 * F.length + 2 = (2 * F.length + 1) + 1 from by omega,
      TM.run_add realTM15 (2 * F.length + 1) 1,
      TM.run_add realTM15 (2 * F.length) 1,
      consume_run15 F [] c hall]
  rw [List.append_nil]
  show realTM15.step (realTM15.step
      (⟨st13 (.p11 (.p10 .pushRd)) (lastCarryA c F), F.reverse, blankA, []⟩
        : Cfg (Fin 108) Alph)) = _
  rw [step_pushRd_blank15, step_postPush15]

/-- **主验收 `entry_run15`**：`run (2·|x| + 5) (init x)` = `popTst` 构型，
左带 `(x.map inp).reverse`、头空白、右带空。入口链不经过 `back`。 -/
theorem entry_run15 (x : List Bool) :
    realTM15.run (2 * x.length + 5) (realTM15.init x) =
      ⟨st13 (.p11 (.p10 .popTst)) (lastSym (x.map realTM15.inp)),
       (x.map realTM15.inp).reverse, blankA, []⟩ := by
  cases x with
  | nil =>
      rw [show realTM15.init ([] : List Bool)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], blankA, []⟩
                : Cfg (Fin 108) Alph) from rfl,
          show 2 * ([] : List Bool).length + 5 = 3 + 2 from rfl,
          TM.run_add realTM15 3 2,
          entry_three_aux15 blankA []]
      show realTM15.step (realTM15.step
          (⟨st13 (.p11 (.p10 .pushRd)) (sgOf blankA), [], blankA, []⟩
            : Cfg (Fin 108) Alph)) = _
      rw [step_pushRd_blank15, step_postPush15]
      simp [lastSym, sgOf_blank]
  | cons b bs =>
      have hlen : (realTM15.inp b :: bs.map realTM15.inp).length
          = (b :: bs).length := by simp
      rw [show realTM15.init (b :: bs)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], realTM15.inp b,
                bs.map realTM15.inp⟩ : Cfg (Fin 108) Alph) from rfl,
          show 2 * (b :: bs).length + 5
              = 3 + (2 * (realTM15.inp b :: bs.map realTM15.inp).length + 2) from by
            rw [hlen]; omega,
          TM.run_add realTM15 3
            (2 * (realTM15.inp b :: bs.map realTM15.inp).length + 2),
          entry_three_aux15 (realTM15.inp b) (bs.map realTM15.inp)]
      show realTM15.run (2 * (realTM15.inp b :: bs.map realTM15.inp).length + 2)
          (⟨st13 (.p11 (.p10 .pushRd)) (sgOf (realTM15.inp b)), [],
            headAlph (realTM15.inp b :: bs.map realTM15.inp),
            (realTM15.inp b :: bs.map realTM15.inp).tail⟩
              : Cfg (Fin 108) Alph) = _
      rw [consume_to_popTst15 (realTM15.inp b :: bs.map realTM15.inp)
            (sgOf (realTM15.inp b)) (by simp) (map_inp_ne_blank15 (b :: bs))]
      rw [lastCarryA_eq_lastSym (realTM15.inp b :: bs.map realTM15.inp) (by simp)
            (sgOf (realTM15.inp b))]
      simp

/-! ## §8 具体数值（`#eval` + 定理） -/

#eval (realTM15.run 7 (realTM15.init [true])).state.val
#eval (realTM15.run 9 (realTM15.init [true, false])).state.val
#eval (realTM15.run 5 (realTM15.init ([] : List Bool))).state.val
#eval (st13 .bkShift SG.bl).val
#eval (st13 (.p11 (.p10 .bkShift)) SG.bl).val

/-- 两条 `back` 落点状态字（字面）：Ph13 修好支 `100`，Ph10 旧支 `76`。 -/
theorem back_landing_vals :
    (st13 .bkShift SG.bl).val = 100 ∧
    (st13 (.p11 (.p10 .bkShift)) SG.bl).val = 76 := by
  constructor <;> decide

/-- `x = []`：5 步到 `popTst`，状态字 64。 -/
theorem entry_run15_nil :
    (realTM15.run 5 (realTM15.init ([] : List Bool))).state.val = 64 := by
  have h := entry_run15 ([] : List Bool)
  rw [show 2 * ([] : List Bool).length + 5 = 5 from rfl] at h
  rw [h]
  simp [lastSym]
  decide

/-- `x = [true]`：7 步到 `popTst`，状态字 67（进位 `z1`）。 -/
theorem entry_run15_one :
    (realTM15.run 7 (realTM15.init [true])).state.val = 67 := by
  have h := entry_run15 [true]
  rw [show 2 * ([true] : List Bool).length + 5 = 7 from rfl] at h
  rw [h]
  simp [realTM15, lastSym]
  decide

/-- `x = [true, false]`：9 步到 `popTst`，状态字 66（进位 `z0`）。 -/
theorem entry_run15_two :
    (realTM15.run 9 (realTM15.init [true, false])).state.val = 66 := by
  have h := entry_run15 [true, false]
  rw [show 2 * ([true, false] : List Bool).length + 5 = 9 from rfl] at h
  rw [h]
  simp [realTM15, lastSym]
  decide

/-- **7 ≠ 5 / 9 ≠ 7**：步数按每符 2 步增长（具体数）。 -/
theorem steps15_spec :
    2 * ([true] : List Bool).length + 5 = 7 ∧
    2 * ([true, false] : List Bool).length + 5 = 9 ∧
    2 * ([] : List Bool).length + 5 = 5 := by
  decide

/-! ## §9 公理自检 -/

#print axioms delta15_back
#print axioms back_target_ph13
#print axioms back_target_ph10
#print axioms back_fix_gap
#print axioms back_state_gap
#print axioms delta15_eq_delta14_elsewhere
#print axioms delta15_test
#print axioms delta15_pushWr
#print axioms step_pushWr15
#print axioms consume_run15
#print axioms entry_run15
#print axioms back_landing_vals
#print axioms entry_run15_one
#print axioms steps15_spec

end SavitchDriverBackFix
end PvsNP
