/-
# L7ei · 真合取：把「只读末位」改成逐位相与（`realTM5`）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 病根与修法

`realTM4`（`SavitchReject`）的 `init` 每读一格就把进位符**覆盖**成 `sgOf g`，
所以一到 `.test` 手上只剩**最后一位** ⇒ `[F,T]` 也被接受，不是合取。

`realTM5` 把这一步换成**累积相与** `acc`：
- 进位符 = `.bl`（未读）时，`acc .bl s = s` —— 第一位**记进**进位符（不丢失）；
- 之后每位 `acc c s = if c = z1 ∧ s = z1 then z1 else z0` —— **与**上一位的结果相与。

于是 `init` 扫完时进位符 = `b1 ∧ b2 ∧ …`（真合取），`.test` 按它分派：
`z0 ⇒ .halt z0`（拒绝）/ 其余 `⇒ .halt z1`（接受）。`test` 头格 `md` 的切分入口保留。

**状态空间仍是字面 `Fin 36`**（9 相位 × 4 进位符，`pushRd/pushWr` 仍恒等），`d = 15` 不变。
本卡验收：四个实例全对（本体机器 `realTM5`），其中 `[F,T]` **翻成拒绝**。
-/

import PvsNP.SavitchReject

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchPairRead

open SavitchStackTM SavitchRealTM SavitchRealTMPop SavitchDecidePhases SavitchReject

/-! ## §1 累积相与 `acc` 与真机器 `realTM5` -/

/-- **累积相与**：`.bl` 是「未读」中性元（第一位原样记入）；其余按 `z1 ∧ z1 = z1`、
其它一律 `z0` 相与。读到的第一位不再被后来的位覆盖。 -/
def acc : SG → SG → SG
  | .bl, s => s
  | .z1, .z1 => .z1
  | _, _ => .z0

theorem acc_bl (s : SG) : acc SG.bl s = s := by cases s <;> rfl
theorem acc_tt : acc SG.z1 SG.z1 = SG.z1 := rfl
theorem acc_tf : acc SG.z1 SG.z0 = SG.z0 := rfl
theorem acc_ft : acc SG.z0 SG.z1 = SG.z0 := rfl
theorem acc_ff : acc SG.z0 SG.z0 = SG.z0 := rfl

/-- δ：`init` **逐位相与**累进（不再覆盖）；`init`/`test`/`descend` 其余与 `realTM4` 同口径；
`push*/pop*/back` 沿用恒等（本卡不动）。 -/
def delta5 (q : Fin 36) (g : Alph) : Fin 36 × Alph × Dir :=
  match phOf2 q with
  | .init =>
      if g = blankA then (st2 .test (carryOf2 q), g, .stay)
      else (st2 .init (acc (carryOf2 q) (sgOf g)), g, .right)
  | .test =>
      if g = symOf SG.md then (st2 .descend (carryOf2 q), g, .stay)
      else if carryOf2 q = SG.z0 then (st2 .halt SG.z0, g, .stay)
      else (st2 .halt SG.z1, g, .stay)
  | .descend => (st2 .test (sgOf g), g, .left)
  | _ => (q, g, .stay)

/-- **真机器 `realTM5`**：`Fin 36` 状态、`Fin 5` 字母表（状态空间与 `realTM4` 同）。 -/
def realTM5 : TM (Fin 36) Alph where
  start := st2 .init .bl
  accept := st2 .halt SG.z1
  reject := st2 .halt SG.z0
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta5

/-- 状态数字面 `36`（9 相位 × 4 进位符，δ 内容无关）。 -/
theorem state_count5 : Fintype.card (Fin 36) = 36 := Fintype.card_fin 36
def stateCount5 (_n : ℕ) : ℕ := 36
theorem stateCount5_eq (n : ℕ) : stateCount5 n = 36 := rfl

theorem accept5 : realTM5.accept = st2 .halt SG.z1 := rfl
theorem reject5 : realTM5.reject = st2 .halt SG.z0 := rfl

theorem not_halted_of_ph5 {p : Ph2} (hp : p ≠ .halt)
    (c : SG) (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM5.halted ⟨st2 p c, l, a, r⟩ := by
  intro hh
  rcases hh with hh | hh
  · have h' : st2 p c = st2 .halt SG.z1 := hh
    exact hp (st2_inj h').1
  · have h' : st2 p c = st2 .halt SG.z0 := hh
    exact hp (st2_inj h').1

theorem inp_ne_blank5 (b : Bool) : realTM5.inp b ≠ blankA := by cases b <;> decide
theorem blank_ne_md5 : blankA ≠ symOf SG.md := by decide

/-! ## §2 `init`：扫带面，逐位相与 -/

/-- `init` 读空白：写回、`stay`、转 `.test`，**累积结果原样带过去**。 -/
theorem init_step_blank5 (c : SG) (l r : List Alph) :
    realTM5.step ⟨st2 .init c, l, blankA, r⟩ = ⟨st2 .test c, l, blankA, r⟩ := by
  have hlt := not_halted_of_ph5 (p := .init) (by decide) c l blankA r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM5, delta5, phOf2_st, carryOf2_st, TM.move]

/-- `init` 读非空白且右带空：写回、`right`，进位符 := `acc c (sgOf a)`（相与，不覆盖）。 -/
theorem init_step_nonblank_nil5 (c : SG) (l : List Alph) (a : Alph) (ha : a ≠ blankA) :
    realTM5.step ⟨st2 .init c, l, a, []⟩
      = ⟨st2 .init (acc c (sgOf a)), a :: l, blankA, []⟩ := by
  have hlt := not_halted_of_ph5 (p := .init) (by decide) c l a []
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM5, delta5, phOf2_st, carryOf2_st, TM.move, ha]

/-- `init` 读非空白且右带有：写回、`right`，进位符 := `acc c (sgOf a)`（相与，不覆盖）。 -/
theorem init_step_nonblank_cons5 (c : SG) (l : List Alph) (a : Alph) (ha : a ≠ blankA)
    (b : Alph) (r' : List Alph) :
    realTM5.step ⟨st2 .init c, l, a, b :: r'⟩
      = ⟨st2 .init (acc c (sgOf a)), a :: l, b, r'⟩ := by
  have hlt := not_halted_of_ph5 (p := .init) (by decide) c l a (b :: r')
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM5, delta5, phOf2_st, carryOf2_st, TM.move, ha]

/-! ## §3 `test`：按累积进位分真/假（头格 `md` 仍 ⇒ `.descend`） -/

/-- `test` 拒绝支：头格 ≠ `md` 且进位符 = `z0` ⇒ `.halt .z0`。 -/
theorem test_step_reject5 (l : List Alph) (g : Alph) (r : List Alph)
    (hg : g ≠ symOf SG.md) :
    realTM5.step ⟨st2 .test SG.z0, l, g, r⟩ = ⟨st2 .halt SG.z0, l, g, r⟩ := by
  have hlt := not_halted_of_ph5 (p := .test) (by decide) SG.z0 l g r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM5, delta5, phOf2_st, carryOf2_st, TM.move, hg]

/-- `test` 接受支：头格 ≠ `md` 且进位符 = `z1` ⇒ `.halt .z1`。 -/
theorem test_step_accept5 (l : List Alph) (g : Alph) (r : List Alph)
    (hg : g ≠ symOf SG.md) :
    realTM5.step ⟨st2 .test SG.z1, l, g, r⟩ = ⟨st2 .halt SG.z1, l, g, r⟩ := by
  have hlt := not_halted_of_ph5 (p := .test) (by decide) SG.z1 l g r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM5, delta5, phOf2_st, carryOf2_st, TM.move, hg]

/-- 空白头格的便捷版（`g = blankA`）。 -/
theorem test_blank_reject5 (l r : List Alph) :
    realTM5.step ⟨st2 .test SG.z0, l, blankA, r⟩ = ⟨st2 .halt SG.z0, l, blankA, r⟩ :=
  test_step_reject5 l blankA r blank_ne_md5

theorem test_blank_accept5 (l r : List Alph) :
    realTM5.step ⟨st2 .test SG.z1, l, blankA, r⟩ = ⟨st2 .halt SG.z1, l, blankA, r⟩ :=
  test_step_accept5 l blankA r blank_ne_md5

theorem sgOf_inp_false5 : sgOf (realTM5.inp false) = SG.z0 := by
  simp [realTM5, sgOf_symOf]

theorem sgOf_inp_true5 : sgOf (realTM5.inp true) = SG.z1 := by
  simp [realTM5, sgOf_symOf]

/-! ## §4 两位输入：3 步到 `.test`，进位 = `acc (sgOf b1) (sgOf b2)`（真合取） -/

/-- `[b1,b2]` 跑 3 步：扫两位（首位记入、次位相与）后落 `.test`，进位符逐字 = 相与结果。 -/
theorem run_three_two5 (b1 b2 : Bool) :
    realTM5.run 3 (realTM5.init [b1, b2]) =
      ⟨st2 .test (acc (sgOf (realTM5.inp b1)) (sgOf (realTM5.inp b2))),
       [realTM5.inp b2, realTM5.inp b1], blankA, []⟩ := by
  have h1 : realTM5.inp b1 ≠ blankA := inp_ne_blank5 b1
  have h2 : realTM5.inp b2 ≠ blankA := inp_ne_blank5 b2
  rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add,
      show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  simp only [TM.run]
  rw [show realTM5.init [b1, b2]
        = ⟨st2 .init SG.bl, [], realTM5.inp b1, [realTM5.inp b2]⟩ from rfl]
  rw [init_step_nonblank_cons5 SG.bl [] (realTM5.inp b1) h1 (realTM5.inp b2) [], acc_bl]
  rw [init_step_nonblank_nil5 (sgOf (realTM5.inp b1)) [realTM5.inp b1] (realTM5.inp b2) h2]
  rw [init_step_blank5 (acc (sgOf (realTM5.inp b1)) (sgOf (realTM5.inp b2)))
        [realTM5.inp b2, realTM5.inp b1] []]

/-! ## §5 四个实例（本体 `realTM5`，第 4 步落停机态） -/

/-- `[true,true]` ⇒ 接受（`z1`）。 -/
theorem accepts_tt5 :
    (realTM5.run 4 (realTM5.init [true, true])).state = realTM5.accept := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add]
  show (realTM5.step (realTM5.run 3 (realTM5.init [true, true]))).state = realTM5.accept
  rw [run_three_two5, sgOf_inp_true5, acc_tt, test_blank_accept5]
  rfl

/-- `[true,false]` ⇒ 拒绝（`z0`）。 -/
theorem rejects_tf5 :
    (realTM5.run 4 (realTM5.init [true, false])).state = realTM5.reject := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add]
  show (realTM5.step (realTM5.run 3 (realTM5.init [true, false]))).state = realTM5.reject
  rw [run_three_two5, sgOf_inp_true5, sgOf_inp_false5, acc_tf, test_blank_reject5]
  rfl

/-- **`[false,true]` ⇒ 拒绝（`z0`）——本卡唯一验收：翻过来了。** -/
theorem rejects_ft5 :
    (realTM5.run 4 (realTM5.init [false, true])).state = realTM5.reject := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add]
  show (realTM5.step (realTM5.run 3 (realTM5.init [false, true]))).state = realTM5.reject
  rw [run_three_two5, sgOf_inp_false5, sgOf_inp_true5, acc_ft, test_blank_reject5]
  rfl

/-- `[false,false]` ⇒ 拒绝（`z0`）。 -/
theorem rejects_ff5 :
    (realTM5.run 4 (realTM5.init [false, false])).state = realTM5.reject := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add]
  show (realTM5.step (realTM5.run 3 (realTM5.init [false, false]))).state = realTM5.reject
  rw [run_three_two5, sgOf_inp_false5, acc_ff, test_blank_reject5]
  rfl

/-- 单符号仍与 `realTM4` 同口径：`[true]` 接受、`[false]` 拒绝（3 步）。 -/
theorem accepts_true5 :
    (realTM5.run 3 (realTM5.init [true])).state = realTM5.accept := by
  simp only [TM.run]
  rw [show realTM5.init [true] = ⟨st2 .init SG.bl, [], realTM5.inp true, []⟩ from rfl]
  rw [init_step_nonblank_nil5 SG.bl [] (realTM5.inp true) (inp_ne_blank5 true), acc_bl]
  rw [init_step_blank5 (sgOf (realTM5.inp true)) [realTM5.inp true] []]
  rw [sgOf_inp_true5, test_blank_accept5]
  rfl

/-! ## §6 自检（`#eval` 硬核四个实例） -/

#eval (realTM5.run 4 (realTM5.init [true, true])).state == realTM5.accept
#eval (realTM5.run 4 (realTM5.init [true, false])).state == realTM5.reject
#eval (realTM5.run 4 (realTM5.init [false, true])).state == realTM5.reject
#eval (realTM5.run 4 (realTM5.init [false, false])).state == realTM5.reject
#eval (realTM5.run 4 (realTM5.init [false, true])).state
#eval (realTM5.run 3 (realTM5.init [true])).state == realTM5.accept
#eval stateCount5 100
#eval acc SG.z1 SG.z0

example : stateCount5 7 = 36 := rfl
example : realTM5.accept = st2 .halt SG.z1 := accept5

/-! ## §7 公理自检 -/

#print axioms acc_bl
#print axioms init_step_blank5
#print axioms init_step_nonblank_cons5
#print axioms init_step_nonblank_nil5
#print axioms test_step_reject5
#print axioms test_step_accept5
#print axioms run_three_two5
#print axioms accepts_tt5
#print axioms rejects_tf5
#print axioms rejects_ft5
#print axioms rejects_ff5
#print axioms accepts_true5

end SavitchPairRead
end PvsNP
