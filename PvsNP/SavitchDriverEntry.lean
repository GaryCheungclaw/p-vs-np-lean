/-
# L11a · 驱动入口（load）：`realTM14`，`init → test → descend → pushRd` 全通，
入口闭式 `2|x| + 5` 步到 `popTst`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 一句话
`realTM14` = `realTM13` 只换 `init` 一条边：读头格符号进进位、`stay`、转 `test`；
其余相位全部委托 `delta12`（它带正确的 `test→descend→pushRd`、`postPush→popTst`
控制边），经 `lift3_13` 抬到 `Fin 108`；`bkShift` / `bkJoin` 两支仍走 `delta13`。

## 入口闭式（验收）
`run (2·|x| + 5) (init x)` = `popTst` 构型，左带 `(x.map inp).reverse`、头空白、右带空。
`|x| = 0` 走 5 步，`|x| = 1` 走 7 步，`|x| = 2` 走 9 步。

## 与卡片的偏差（诚实标注）
1. 卡片 `entry_three` 的出口进位写成 `lastSym (x.map inp)`，**对 |x| ≥ 2 不成立**：
   3 步只换状态字、还没消费输入，进位是**首**符的 `sgOf`。本文件按事实写
   `sgOf (headAlph (x.map inp))`；`lastSym` 只在**消费完**之后出现（`consume_run` / `entry_run`）。
2. `lastSym` 用递归定义（`[] ↦ bl`、`[a] ↦ sgOf a`、`a::b::t ↦ lastSym (b::t)`），
   与 `sgOf ∘ getLastD blankA` 等价、归纳时免引理。`consume_run` 里的进位用折叠加法器
   `lastCarryA c F`（`[] ↦ c`，即「没消费就原样」），非空时 `= lastSym F`。
-/

import PvsNP.SavitchBackMerge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDriverEntry

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge

/-! ## §1 辅助：`headAlph` / `lastSym` / `lastCarryA` / `symOf_sgOf` -/

/-- 段头格（空段给空白）。 -/
def headAlph : List Alph → Alph
  | [] => blankA
  | a :: _ => a

@[simp] theorem headAlph_cons (a : Alph) (t : List Alph) : headAlph (a :: t) = a := rfl
@[simp] theorem headAlph_nil : headAlph ([] : List Alph) = blankA := rfl

/-- 段末符（空段给 `bl`，与 `sgOf blankA = bl` 一致）。 -/
def lastSym : List Alph → SG
  | [] => SG.bl
  | [a] => sgOf a
  | a :: b :: t => lastSym (b :: t)

@[simp] theorem lastSym_nil : lastSym ([] : List Alph) = SG.bl := rfl
@[simp] theorem lastSym_single (a : Alph) : lastSym [a] = sgOf a := rfl
@[simp] theorem lastSym_cons_cons (a b : Alph) (t : List Alph) :
    lastSym (a :: b :: t) = lastSym (b :: t) := rfl

/-- 折叠加法器：消费 `F` 后的进位（`[]` 原样返回 `c`）。 -/
def lastCarryA (c : SG) : List Alph → SG
  | [] => c
  | a :: t => lastCarryA (sgOf a) t

theorem lastCarryA_cons (c : SG) (a : Alph) (t : List Alph) :
    lastCarryA c (a :: t) = lastCarryA (sgOf a) t := rfl

/-- 非空段上折叠进位就是「末符」。 -/
theorem lastCarryA_eq_lastSym : ∀ (F : List Alph), F ≠ [] → ∀ (c : SG),
    lastCarryA c F = lastSym F
  | [], h, _ => absurd rfl h
  | [a], _, c => rfl
  | a :: b :: t, _, c => by
      show lastCarryA (sgOf a) (b :: t) = lastSym (a :: b :: t)
      rw [show lastSym (a :: b :: t) = lastSym (b :: t) from rfl]
      exact lastCarryA_eq_lastSym (b :: t) (by simp) (sgOf a)

theorem sgOf_blank : sgOf blankA = SG.bl := by
  decide

theorem symOf_sgOf : ∀ (a : Alph), a ≠ blankA → symOf (sgOf a) = a
  | ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, _ => rfl
  | ⟨2, _⟩, _ => rfl
  | ⟨3, _⟩, _ => rfl
  | ⟨4, _⟩, h => absurd rfl h

/-! ## §2 新机器 `realTM14`（同 `Fin 108`，只换 `init` 一条边） -/

/-- δ：`init` 改成「读头格进进位、`stay`、转 `test`」；其余 `Ph11` 相位委托 `delta12`
（带 `test→descend→pushRd`、`postPush→popTst` 控制边），经 `lift3_13` 抬到 `Fin 108`；
`bkShift` / `bkJoin` 两支仍走 `delta13`。 -/
def delta14 (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .p11 (.p10 .init) => (st13 (.p11 (.p10 .test)) (sgOf g), g, Dir.stay)
  | .p11 p => lift3_13 (delta12 (st11 p (carryOf13 q)) g)
  | _ => delta13 q g

/-- **真机器 `realTM14`**：`Fin 108` 状态，`realTM13` 只换入口一条边。 -/
def realTM14 : TM (Fin 108) Alph where
  start := st13 (.p11 (.p10 .init)) .bl
  accept := st13 (.p11 (.p10 .halt)) .z1
  reject := st13 (.p11 (.p10 .halt)) .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta14

theorem not_halted14 {p : Ph13} (hp : p ≠ .p11 (.p10 .halt)) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM14.halted (⟨st13 p c, l, a, r⟩ : Cfg (Fin 108) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z1 from hh)).1
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z0 from hh)).1

/-! ## §3 δ 的单支（逐字） -/

/-- `init`：读头格进进位、`stay`、转 `test`。 -/
theorem delta14_init (c : SG) (g : Alph) :
    delta14 (st13 (.p11 (.p10 .init)) c) g
      = (st13 (.p11 (.p10 .test)) (sgOf g), g, Dir.stay) := by
  simp [delta14, phOf13_st, carryOf13_st]

/-- 其余 `Ph11` 相位（除 `init`）委托 `delta12`（经 `lift3_13`）。 -/
theorem delta14_p11 (p : Ph11) (hp : p ≠ .p10 .init) (c : SG) (g : Alph) :
    delta14 (st13 (.p11 p) c) g = lift3_13 (delta12 (st11 p c) g) := by
  cases p with
  | postPush => simp [delta14, phOf13_st, carryOf13_st]
  | p10 p => cases p <;> simp_all [delta14, phOf13_st, carryOf13_st]

theorem delta14_test (c : SG) (g : Alph) :
    delta14 (st13 (.p11 (.p10 .test)) c) g
      = (st13 (.p11 (.p10 .descend)) c, g, Dir.stay) := by
  rw [delta14_p11 (.p10 .test) (by decide) c g, delta12_test]
  simp [lift3_13, st13_lift]

theorem delta14_descend (c : SG) (g : Alph) :
    delta14 (st13 (.p11 (.p10 .descend)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, g, Dir.stay) := by
  rw [delta14_p11 (.p10 .descend) (by decide) c g, delta12_descend]
  simp [lift3_13, st13_lift]

theorem delta14_postPush (c : SG) (g : Alph) :
    delta14 (st13 (.p11 .postPush) c) g
      = (st13 (.p11 (.p10 .popTst)) c, g, Dir.stay) := by
  rw [delta14_p11 .postPush (by decide) c g, delta12_postPush]
  simp [lift3_13, st13_lift]

theorem delta14_pushRd_blank (c : SG) :
    delta14 (st13 (.p11 (.p10 .pushRd)) c) blankA
      = (st13 (.p11 .postPush) c, blankA, Dir.stay) := by
  rw [delta14_p11 (.p10 .pushRd) (by decide) c blankA, delta12_pushRd_blank]
  simp [lift3_13, st13_lift]

theorem delta14_pushRd_nonblank (c : SG) (g : Alph) (h : g ≠ blankA) :
    delta14 (st13 (.p11 (.p10 .pushRd)) c) g
      = (st13 (.p11 (.p10 .pushWr)) (sgOf g), g, Dir.stay) := by
  rw [delta14_p11 (.p10 .pushRd) (by decide) c g, delta12_pushRd_nonblank c g h]
  simp [lift3_13, st13_lift]

/-- `delta12` 的 `pushWr` 边（对任意头格 `g` 都成立：`delta10` 的 `pushWr` 不看 `g`）。 -/
theorem delta12_pushWr_any (c : SG) (g : Alph) :
    delta12 (st11 (.p10 .pushWr) c) g = (st11 (.p10 .pushRd) c, symOf c, Dir.right) := by
  have hq : phOf11 (st11 (.p10 .pushWr) c) = .p10 .pushWr := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .pushWr) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .pushWr c) g = (st10 .pushRd c, symOf c, Dir.right) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .pushRd c, symOf c, Dir.right)
      = (st11 (.p10 .pushRd) c, symOf c, Dir.right) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

theorem delta14_pushWr (c : SG) (g : Alph) :
    delta14 (st13 (.p11 (.p10 .pushWr)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, symOf c, Dir.right) := by
  rw [delta14_p11 (.p10 .pushWr) (by decide) c g, delta12_pushWr_any]
  simp [lift3_13, st13_lift]

/-! ## §4 单步定理（逐字带面） -/

theorem step_init14 (ck : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM14.step (⟨st13 (.p11 (.p10 .init)) ck, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .test)) (sgOf g), l, g, r⟩ := by
  have hlt := not_halted14 (p := .p11 (.p10 .init)) (by decide) ck l g r
  have hδ : delta14 (st13 (.p11 (.p10 .init)) ck) g
      = (st13 (.p11 (.p10 .test)) (sgOf g), g, Dir.stay) := delta14_init ck g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM14]

theorem step_test14 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM14.step (⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .descend)) c, l, g, r⟩ := by
  have hlt := not_halted14 (p := .p11 (.p10 .test)) (by decide) c l g r
  have hδ : delta14 (st13 (.p11 (.p10 .test)) c) g
      = (st13 (.p11 (.p10 .descend)) c, g, Dir.stay) := delta14_test c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM14]

theorem step_descend14 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM14.step (⟨st13 (.p11 (.p10 .descend)) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushRd)) c, l, g, r⟩ := by
  have hlt := not_halted14 (p := .p11 (.p10 .descend)) (by decide) c l g r
  have hδ : delta14 (st13 (.p11 (.p10 .descend)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, g, Dir.stay) := delta14_descend c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM14]

theorem step_postPush14 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM14.step (⟨st13 (.p11 .postPush) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .popTst)) c, l, g, r⟩ := by
  have hlt := not_halted14 (p := .p11 .postPush) (by decide) c l g r
  have hδ : delta14 (st13 (.p11 .postPush) c) g
      = (st13 (.p11 (.p10 .popTst)) c, g, Dir.stay) := delta14_postPush c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM14]

theorem step_pushRd_blank14 (c : SG) (l : List Alph) (r : List Alph) :
    realTM14.step (⟨st13 (.p11 (.p10 .pushRd)) c, l, blankA, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 .postPush) c, l, blankA, r⟩ := by
  have hlt := not_halted14 (p := .p11 (.p10 .pushRd)) (by decide) c l blankA r
  have hδ : delta14 (st13 (.p11 (.p10 .pushRd)) c) blankA
      = (st13 (.p11 .postPush) c, blankA, Dir.stay) := delta14_pushRd_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM14]

theorem step_pushRd_cons14 (c : SG) (L : List Alph) (g : Alph) (r : List Alph)
    (h : g ≠ blankA) :
    realTM14.step (⟨st13 (.p11 (.p10 .pushRd)) c, L, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushWr)) (sgOf g), L, g, r⟩ := by
  have hlt := not_halted14 (p := .p11 (.p10 .pushRd)) (by decide) c L g r
  have hδ : delta14 (st13 (.p11 (.p10 .pushRd)) c) g
      = (st13 (.p11 (.p10 .pushWr)) (sgOf g), g, Dir.stay) :=
    delta14_pushRd_nonblank c g h
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM14]

theorem step_pushWr14 (c : SG) (L : List Alph) (g : Alph) (r : List Alph) :
    realTM14.step (⟨st13 (.p11 (.p10 .pushWr)) c, L, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushRd)) c, symOf c :: L, headAlph r, r.tail⟩ := by
  have hlt := not_halted14 (p := .p11 (.p10 .pushWr)) (by decide) c L g r
  have hδ : delta14 (st13 (.p11 (.p10 .pushWr)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, symOf c, Dir.right) := delta14_pushWr c g
  simp only [TM.step, hlt, ite_false]
  cases r with
  | nil => simp [TM.move, hδ, realTM14, headAlph]
  | cons b t => simp [TM.move, hδ, realTM14, headAlph]

/-! ## §5 消费整段：`pushRd/pushWr` 逐符把输入压到左带（`2·|F|` 步，归纳） -/

/-- 输入编码出的符号都不是空白。 -/
theorem inp_ne_blank (b : Bool) : realTM14.inp b ≠ blankA := by
  cases b <;> simp [realTM14, symOf_ne_blank]

theorem map_inp_ne_blank (x : List Bool) :
    ∀ a ∈ x.map realTM14.inp, a ≠ blankA := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  exact inp_ne_blank b

/-- **消费整段**：从 `pushRd` 入口起 `2·|F|` 个真步，整段 `F` 倒压到左带
（栈面 `F.reverse ++ L`）、进位 `lastCarryA c F`、头空白、右带空。 -/
theorem consume_run (F : List Alph) (L : List Alph) (c : SG)
    (hall : ∀ x ∈ F, x ≠ blankA) :
    realTM14.run (2 * F.length)
        (⟨st13 (.p11 (.p10 .pushRd)) c, L, headAlph F, F.tail⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushRd)) (lastCarryA c F), F.reverse ++ L, blankA, []⟩ := by
  induction F generalizing L c with
  | nil => rfl
  | cons a t ih =>
      have hne : a ≠ blankA := hall a (by simp)
      have ht : ∀ x ∈ t, x ≠ blankA := fun x hx => hall x (by simp [hx])
      have hlen : 2 * (a :: t).length = 2 + 2 * t.length := by
        simp only [List.length_cons]; ring
      rw [hlen, TM.run_add realTM14 2 (2 * t.length)]
      show realTM14.run (2 * t.length)
        (realTM14.step (realTM14.step
          (⟨st13 (.p11 (.p10 .pushRd)) c, L, a, t⟩ : Cfg (Fin 108) Alph))) = _
      rw [step_pushRd_cons14 c L a t hne, step_pushWr14 (sgOf a) L a t,
        symOf_sgOf a hne]
      rw [ih (a :: L) (sgOf a) ht]
      simp [lastCarryA, lastSym, List.reverse_cons, List.append_assoc]

/-! ## §6 入口：`init → test → descend → pushRd`（3 步） -/

theorem entry_three_aux (g : Alph) (r : List Alph) :
    realTM14.run 3
        (⟨st13 (.p11 (.p10 .init)) .bl, [], g, r⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushRd)) (sgOf g), [], g, r⟩ := by
  show realTM14.step (realTM14.step (realTM14.step
      (⟨st13 (.p11 (.p10 .init)) .bl, [], g, r⟩ : Cfg (Fin 108) Alph))) = _
  rw [step_init14, step_test14, step_descend14]

/-- **入口 3 步**：`init x` 走 3 步落到 `pushRd` 入口面，进位 = 首符的 `sgOf`。
（**注意**：卡片写 `lastSym (x.map inp)` 是错的，3 步还没消费输入。） -/
theorem entry_three (x : List Bool) :
    realTM14.run 3 (realTM14.init x) =
      ⟨st13 (.p11 (.p10 .pushRd)) (sgOf (headAlph (x.map realTM14.inp))),
       [], headAlph (x.map realTM14.inp), (x.map realTM14.inp).drop 1⟩ := by
  cases x with
  | nil =>
      rw [show realTM14.init ([] : List Bool)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], blankA, []⟩
                : Cfg (Fin 108) Alph) from rfl,
          entry_three_aux blankA []]
      simp
  | cons b bs =>
      rw [show realTM14.init (b :: bs)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], realTM14.inp b,
                bs.map realTM14.inp⟩ : Cfg (Fin 108) Alph) from rfl,
          entry_three_aux (realTM14.inp b) (bs.map realTM14.inp)]
      rfl

/-! ## §7 主验收：入口闭式 `2|x| + 5` -/

/-- 消费完 + 撞空白 + `postPush`：`2·|F| + 2` 步到 `popTst`。 -/
theorem consume_to_popTst (F : List Alph) (c : SG) (hne : F ≠ [])
    (hall : ∀ x ∈ F, x ≠ blankA) :
    realTM14.run (2 * F.length + 2)
        (⟨st13 (.p11 (.p10 .pushRd)) c, [], headAlph F, F.tail⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popTst)) (lastCarryA c F), F.reverse, blankA, []⟩ := by
  rw [show 2 * F.length + 2 = (2 * F.length + 1) + 1 from by omega,
      TM.run_add realTM14 (2 * F.length + 1) 1,
      TM.run_add realTM14 (2 * F.length) 1,
      consume_run F [] c hall]
  rw [List.append_nil]
  show realTM14.step (realTM14.step
      (⟨st13 (.p11 (.p10 .pushRd)) (lastCarryA c F), F.reverse, blankA, []⟩
        : Cfg (Fin 108) Alph)) = _
  rw [step_pushRd_blank14, step_postPush14]

/-- **主验收 `entry_run`**：`run (2·|x| + 5) (init x)` = `popTst` 构型，
左带 `(x.map inp).reverse`、头空白、右带空。 -/
theorem entry_run (x : List Bool) :
    realTM14.run (2 * x.length + 5) (realTM14.init x) =
      ⟨st13 (.p11 (.p10 .popTst)) (lastSym (x.map realTM14.inp)),
       (x.map realTM14.inp).reverse, blankA, []⟩ := by
  cases x with
  | nil =>
      rw [show realTM14.init ([] : List Bool)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], blankA, []⟩
                : Cfg (Fin 108) Alph) from rfl,
          show 2 * ([] : List Bool).length + 5 = 3 + 2 from rfl,
          TM.run_add realTM14 3 2,
          entry_three_aux blankA []]
      show realTM14.step (realTM14.step
          (⟨st13 (.p11 (.p10 .pushRd)) (sgOf blankA), [], blankA, []⟩
            : Cfg (Fin 108) Alph)) = _
      rw [step_pushRd_blank14, step_postPush14]
      simp [lastSym, sgOf_blank]
  | cons b bs =>
      have hlen : (realTM14.inp b :: bs.map realTM14.inp).length
          = (b :: bs).length := by simp
      rw [show realTM14.init (b :: bs)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], realTM14.inp b,
                bs.map realTM14.inp⟩ : Cfg (Fin 108) Alph) from rfl,
          show 2 * (b :: bs).length + 5
              = 3 + (2 * (realTM14.inp b :: bs.map realTM14.inp).length + 2) from by
            rw [hlen]; omega,
          TM.run_add realTM14 3
            (2 * (realTM14.inp b :: bs.map realTM14.inp).length + 2),
          entry_three_aux (realTM14.inp b) (bs.map realTM14.inp)]
      show realTM14.run (2 * (realTM14.inp b :: bs.map realTM14.inp).length + 2)
          (⟨st13 (.p11 (.p10 .pushRd)) (sgOf (realTM14.inp b)), [],
            headAlph (realTM14.inp b :: bs.map realTM14.inp),
            (realTM14.inp b :: bs.map realTM14.inp).tail⟩
              : Cfg (Fin 108) Alph) = _
      rw [consume_to_popTst (realTM14.inp b :: bs.map realTM14.inp) (sgOf (realTM14.inp b))
            (by simp) (map_inp_ne_blank (b :: bs))]
      rw [lastCarryA_eq_lastSym (realTM14.inp b :: bs.map realTM14.inp) (by simp)
            (sgOf (realTM14.inp b))]
      simp

/-! ## §8 具体数值（`#eval` + 定理） -/

#eval (realTM14.run 7 (realTM14.init [true])).state.val
#eval (realTM14.run 7 (realTM14.init [true])).left
#eval (realTM14.run 9 (realTM14.init [true, false])).state.val
#eval (realTM14.run 9 (realTM14.init [true, false])).left
#eval (realTM14.run 5 (realTM14.init ([] : List Bool))).state.val

theorem entry_cfg_nil :
    realTM14.run 5 (realTM14.init ([] : List Bool)) =
      ⟨st13 (.p11 (.p10 .popTst)) SG.bl, [], blankA, []⟩ := by
  simpa [lastSym, sgOf_blank] using entry_run ([] : List Bool)

theorem entry_cfg_one :
    realTM14.run 7 (realTM14.init [true]) =
      ⟨st13 (.p11 (.p10 .popTst)) SG.z1, [symOf SG.z1], blankA, []⟩ := by
  simpa [realTM14, lastSym, sgOf_symOf] using entry_run [true]

theorem entry_cfg_two :
    realTM14.run 9 (realTM14.init [true, false]) =
      ⟨st13 (.p11 (.p10 .popTst)) SG.z0, [symOf SG.z0, symOf SG.z1], blankA, []⟩ := by
  simpa [realTM14, lastSym, sgOf_symOf] using entry_run [true, false]

/-- `x = []`：5 步到 `popTst`，状态字 64（`16*4+0`），左带空。 -/
theorem entry_run_nil :
    (realTM14.run 5 (realTM14.init ([] : List Bool))).state.val = 64 ∧
    (realTM14.run 5 (realTM14.init ([] : List Bool))).left = ([] : List Alph) := by
  rw [entry_cfg_nil]
  exact ⟨by decide, rfl⟩

/-- `x = [true]`：7 步到 `popTst`，状态字 67（`16*4+3`），左带 `[3]`，头空白。 -/
theorem entry_run_one :
    (realTM14.run 7 (realTM14.init [true])).state.val = 67 ∧
    (realTM14.run 7 (realTM14.init [true])).left = [(3 : Alph)] ∧
    (realTM14.run 7 (realTM14.init [true])).head = blankA := by
  rw [entry_cfg_one]
  exact ⟨by decide, by decide, rfl⟩

/-- `x = [true, false]`：9 步到 `popTst`，状态字 66（`16*4+2`），左带 `[2, 3]`。 -/
theorem entry_run_two :
    (realTM14.run 9 (realTM14.init [true, false])).state.val = 66 ∧
    (realTM14.run 9 (realTM14.init [true, false])).left = [(2 : Alph), (3 : Alph)] := by
  rw [entry_cfg_two]
  exact ⟨by decide, by decide⟩

/-! ## §9 `≠` 证据（具体数） -/

/-- **67 ≠ 64**：`|x| = 1` 与 `|x| = 0` 的终点状态字不同（进位 `z1` vs `bl`）。 -/
theorem val_one_ne_nil :
    (realTM14.run 7 (realTM14.init [true])).state.val ≠
    (realTM14.run 5 (realTM14.init ([] : List Bool))).state.val := by
  have h1 : (realTM14.run 7 (realTM14.init [true])).state.val = 67 := entry_run_one.1
  have h2 : (realTM14.run 5 (realTM14.init ([] : List Bool))).state.val = 64 :=
    entry_run_nil.1
  rw [h1, h2]
  decide

/-- **9 ≠ 7**：两符号比一符号多走正好 2 步（每符 2 步）。 -/
theorem steps_two_ne_one :
    2 * ([true, false] : List Bool).length + 5 ≠ 2 * ([true] : List Bool).length + 5 := by
  decide

/-! ## §10 结论：到 `popTst` 且非停机 -/

theorem entry_reaches_popTst (x : List Bool) :
    (realTM14.run (2 * x.length + 5) (realTM14.init x)).state =
      st13 (.p11 (.p10 .popTst)) (lastSym (x.map realTM14.inp)) := by
  rw [entry_run]

theorem entry_not_halted (x : List Bool) :
    ¬ realTM14.halted (realTM14.run (2 * x.length + 5) (realTM14.init x)) := by
  rw [entry_run]
  exact not_halted14 (p := .p11 (.p10 .popTst)) (by decide) _ _ _ _

/-! ## §11 公理自检 -/

#print axioms delta14_init
#print axioms delta14_p11
#print axioms delta14_test
#print axioms delta14_pushWr
#print axioms step_init14
#print axioms step_postPush14
#print axioms step_pushWr14
#print axioms consume_run
#print axioms entry_three
#print axioms entry_run
#print axioms entry_run_one
#print axioms val_one_ne_nil
#print axioms steps_two_ne_one
#print axioms entry_reaches_popTst
#print axioms entry_not_halted

end SavitchDriverEntry
end PvsNP
