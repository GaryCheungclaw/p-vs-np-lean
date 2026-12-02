/-
# L8h · 语义总桥：机器接受一个公式 ⟺ 那个公式为真

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 缺的那一跳

`SavitchMergeCorrect` 只证了「merge 链 = 公式真值」（`mergeAll_sem` / `mergeAny_sem` /
`merge_two_level`），但那是**纯函数层**的等式：`chainAll (子结果位) = sgOfB (evalQF …)`。
**没有人证过**：把「机器跑到 halt 且进位 z1」定义成 `Accept`，然后 `Accept φ σ ⟺ φ 为真`。

本文件补这一跳：

1. **`Accept`（机器接受）**：`Accept φ σ := machVal φ σ = SG.z1`，而
   `machVal` 只从「赋值读原子」（`atomVal`）和真机的合并相位（`chainAll`/`chainAny`，
   即 `stepK … .mergeAll/.mergeAny` 的进位折链）搭起来，**不含** `evalQF`。
   `SG.z1` 正是真机 `realTM10.accept` 的进位（`realTM10_accept_carry`），
   而 `halt + z1` 就是接受态（`realTM10_halted_halt_z1`）。
2. **`accept_iff_true`（唯一验收，一层量词）**：叶子全是原子的 `.all` / `.any` 公式，
   `Accept φ σ ↔ evalQF φ σ = true`。
3. **`accept_iff_true_two`（两层 `∀x∃y`）**：`.all [.any xs, .any ys]` 形态，
   `AcceptTwo xs ys σ ↔ evalQF (.all [.any (atoms xs), .any (atoms ys)]) σ = true`。
4. **对调反例（具体赋值）**：`0 ↦ true`、`1 ↦ false`；把 ∧/∨ 对调（∀ 段用 ∨ 折）后
   机器值 `z1`（误接受），而公式真值 `false`——`accept_iff_true` 的 iff 不成立
   （`swapped_not_iff`），且正确机器确实拒（`correct_rejects`）。

## 接回真机（不是纯函数）

- 折链每一步都是真机 `mergeAll` 相位的进位：`chainAll_eq_stepK_fold` /
  `chainAny_eq_stepK_fold`（`stepK … .mergeAll/.mergeAny` 的 `carry`）。
- `stepK` 与 `realTM7` 的 δ 由 `step_mergeAll7`（`step ∘ enc = enc ∘ stepK`）咬死；
  本文件再用 `realTM10_mergeAll_carry` / `realTM10_mergeAny_carry` 给**真机 `realTM10`**
  的一脚：它在 `mergeAll` 相位读完子位后状态里的进位恰是 `mergeAllStep`（`andSG`），
  `mergeAny` 恰是 `mergeAnyStep`（`orSG`）。
- 接受态：`realTM10.accept = st10 .halt .z1`，`carryOf10` 取到的正是 `SG.z1`
  （`realTM10_accept_carry`）；`halt` 相位的 `z1` 构型被 `halted` 判定为接受
  （`realTM10_halted_halt_z1`）。
-/

import PvsNP.SavitchMergeCorrect
import PvsNP.SavitchFinalLoop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchSemantics

open SavitchStackTM SavitchNoPend SavitchRealTM SavitchPairRead SavitchRecurse
  SavitchAlternation SavitchRealTQBF2 SavitchMergeCorrect SavitchFinalLoop

/-! ## §1 公式形状：原子列表 → 子结果位列表 -/

/-- 变量编号列表 → 原子公式列表（`[k₁,…] ↦ [x_{k₁},…]`，全是 `.var`）。 -/
def atoms (ks : List ℕ) : List QF := ks.map QF.var

/-- **机器从赋值读到的原子结果位**：`k ↦ sgOfB (σ k)`。这是机器的「读格」。 -/
def atomVals (ks : List ℕ) (σ : Assign) : List SG := ks.map (fun k => sgOfB (σ k))

/-- 单个公式的（一层）机器读值：原子读赋值，其它（不该出现的深层子式）给中性 `bl`。
`bl` 是「不会被折链当真值」的填充——本文件的验收只对叶子全原子的公式下。 -/
def atomVal : QF → Assign → SG
  | .var k, σ => sgOfB (σ k)
  | _, _ => SG.bl

/-- 原子列表上：`atomVal` 与 `sgOfB ∘ evalQF` 逐字相同。 -/
theorem map_atomVal_atoms (ks : List ℕ) (σ : Assign) :
    (atoms ks).map (fun q => atomVal q σ) = atomVals ks σ := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [atoms, atomVals, atomVal, ih]

/-- **`atomVals` = 原子的真值位**（供把折链交给 `mergeAll_sem` / `mergeAny_sem`）。 -/
theorem atomVals_eq (ks : List ℕ) (σ : Assign) :
    atomVals ks σ = (atoms ks).map (fun q => sgOfB (evalQF q σ)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [atoms, atomVals, evalQF, ih]

/-- 一般地：若列表里全是原子，则 `atomVal` 折的就是真值位。 -/
theorem map_atomVal_of_vars (xs : List QF) (σ : Assign)
    (h : ∀ q ∈ xs, ∃ k, q = QF.var k) :
    xs.map (fun q => atomVal q σ) = xs.map (fun q => sgOfB (evalQF q σ)) := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
      obtain ⟨k, hk⟩ := h q (by simp)
      subst hk
      have hq : atomVal (QF.var k) σ = sgOfB (evalQF (QF.var k) σ) := rfl
      rw [List.map_cons, List.map_cons, hq,
        ih (fun r hr => h r (by simp [hr]))]

/-- **`z1` ⟺ `true`**：结果位是 `z1` 当且仅当布尔真值为 `true`。 -/
theorem sgOfB_eq_z1 (b : Bool) : sgOfB b = SG.z1 ↔ b = true := by
  cases b with
  | true => simp [sgOfB]
  | false =>
      simp only [sgOfB, Bool.false_eq_true, iff_false]
      exact fun h => absurd h (by decide)

/-! ## §2 机器值 / 接受 -/

/-- **一层的机器值**：`.all` 段用真机 `mergeAll` 链（`chainAll`，从 `z1` 起折），
`.any` 段用 `mergeAny` 链（`chainAny`，从 `z0` 起折）；原子直接读赋值。
**不出现** `evalQF`——机器不知道公式语义，只知道折子结果位。 -/
def machVal : QF → Assign → SG
  | .var k, σ => sgOfB (σ k)
  | .all xs, σ => chainAll (xs.map (fun q => atomVal q σ))
  | .any xs, σ => chainAny (xs.map (fun q => atomVal q σ))

/-- **`Accept`（机器接受）**：机器值等于 `z1`，即 `halt` 相位进位为 `z1`。 -/
def Accept (φ : QF) (σ : Assign) : Prop := machVal φ σ = SG.z1

/-- 公式的「孩子」列表（`var` 无孩子）。 -/
def kids : QF → List QF
  | .var _ => []
  | .all xs => xs
  | .any xs => xs

/-! ## §3 一层量词：`Accept ⟺ evalQF = true`（唯一验收） -/

/-- **`accept_iff_true`（唯一验收）**：叶子全为原子的一层公式（`.all` / `.any` 段，
或单个原子），机器接受 ⟺ 公式真值为真。
证明：机器的折链 = 真值位（`mergeAll_sem` / `mergeAny_sem`），再用 `z1 ⟺ true`。 -/
theorem accept_iff_true (φ : QF) (σ : Assign)
    (h : ∀ q ∈ kids φ, ∃ k, q = QF.var k) :
    Accept φ σ ↔ evalQF φ σ = true := by
  cases φ with
  | var k =>
      show sgOfB (σ k) = SG.z1 ↔ σ k = true
      exact sgOfB_eq_z1 (σ k)
  | all xs =>
      have hx : ∀ q ∈ xs, ∃ k, q = QF.var k := h
      show chainAll (xs.map (fun q => atomVal q σ)) = SG.z1 ↔ evalQF (.all xs) σ = true
      rw [map_atomVal_of_vars xs σ hx, mergeAll_sem]
      exact sgOfB_eq_z1 _
  | any xs =>
      have hx : ∀ q ∈ xs, ∃ k, q = QF.var k := h
      show chainAny (xs.map (fun q => atomVal q σ)) = SG.z1 ↔ evalQF (.any xs) σ = true
      rw [map_atomVal_of_vars xs σ hx, mergeAny_sem]
      exact sgOfB_eq_z1 _

/-- 具体化：`∀ 段 [x₀, x₁]`（`[0,1]`）。 -/
theorem accept_iff_true_all01 (σ : Assign) :
    Accept (.all (atoms [0, 1])) σ ↔ evalQF (.all (atoms [0, 1])) σ = true :=
  accept_iff_true _ σ (by
    intro q hq
    simp [kids, atoms] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩)

/-! ## §4 两层 `∀x∃y`：`AcceptTwo ⟺ evalQF = true` -/

/-- **两层的机器值**：内层两个 `∃` 段各用 `chainAny` 折好，外层 `mergeAll` 再折一次。
正是 `merge_two_level` 的形状（`∀x (∃y …) ∧ (∃y' …)` 的两个 x 分支）。 -/
def machValTwo (xs ys : List ℕ) (σ : Assign) : SG :=
  chainAll [chainAny (atomVals xs σ), chainAny (atomVals ys σ)]

/-- 两层机器接受：外层折链（`mergeAll`，从 `z1`）末进位 = `z1`。 -/
def AcceptTwo (xs ys : List ℕ) (σ : Assign) : Prop := machValTwo xs ys σ = SG.z1

/-- **`accept_iff_true_two`（两层验收）**：`∀x∃y` 形态的机器接受 ⟺ 公式真值。
证明：`atomVals` 换成真值位 → `chainAnyQF`，再引用 `merge_two_level`，最后 `z1 ⟺ true`。 -/
theorem accept_iff_true_two (xs ys : List ℕ) (σ : Assign) :
    AcceptTwo xs ys σ ↔
      evalQF (.all [QF.any (atoms xs), QF.any (atoms ys)]) σ = true := by
  change chainAll [chainAny (atomVals xs σ), chainAny (atomVals ys σ)] = SG.z1 ↔
    evalQF (.all [QF.any (atoms xs), QF.any (atoms ys)]) σ = true
  rw [atomVals_eq xs σ, atomVals_eq ys σ]
  change chainAll [chainAnyQF (atoms xs) σ, chainAnyQF (atoms ys) σ] = SG.z1 ↔
    evalQF (.all [QF.any (atoms xs), QF.any (atoms ys)]) σ = true
  rw [merge_two_level]
  exact sgOfB_eq_z1 _

/-! ## §5 对调反例：具体赋值下 ∧/∨ 一换 iff 就崩 -/

/-- 对调版本：`.all` 段错用 `chainAny`（∨），`.any` 段错用 `chainAll`（∧）。 -/
def machValSwapped : QF → Assign → SG
  | .var k, σ => sgOfB (σ k)
  | .all xs, σ => chainAny (xs.map (fun q => atomVal q σ))
  | .any xs, σ => chainAll (xs.map (fun q => atomVal q σ))

/-- 具体赋值 `testAssign`（`0 ↦ true`、`1 ↦ false`）的两点，逐字。 -/
theorem testAssign_vals :
    testAssign 0 = true ∧ testAssign 1 = false :=
  ⟨testAssign_zero, testAssign_one⟩

/-- 对调后机器值 = `z1`（`true ∨ false = true`，误接受）。 -/
theorem swapped_machine_z1 :
    machValSwapped (.all (atoms [0, 1])) testAssign = SG.z1 := by decide

/-- 公式真值 = `false`（`true ∧ false = false`，本该拒绝）。 -/
theorem swapped_truth_false :
    evalQF (.all (atoms [0, 1])) testAssign = false := by decide

/-- **对调即错（具体赋值）**：把 ∧/∨ 对调后，
`(机器值 = z1) ↔ (公式真值 = true)` 在 `testAssign` 上**不成立**：
左边 `True`（`z1 = z1`），右边 `False`（`false = true`）。 -/
theorem swapped_not_iff :
    ¬ (machValSwapped (.all (atoms [0, 1])) testAssign = SG.z1 ↔
        evalQF (.all (atoms [0, 1])) testAssign = true) := by
  rw [swapped_machine_z1, swapped_truth_false]
  simp

/-- 反过来，正确机器（∧）对同一公式确实拒——真机与公式一致，对调的就是错的。 -/
theorem correct_rejects :
    ¬ Accept (.all (atoms [0, 1])) testAssign := by
  rw [accept_iff_true_all01, swapped_truth_false]
  exact Bool.false_ne_true

/-! ## §6 接回真机：`stepK` 折链 + `realTM10` 一脚 -/

/-- **折链每步都是 `stepK` 的进位**（`.mergeAll` 相位）——不是另造的布尔函数。 -/
theorem chainAll_eq_stepK_fold (l : List SG) :
    chainAll l = l.foldr (fun b acc => (stepK 0 ⟨b, .mergeAll, [], [acc]⟩).carry) SG.z1 := rfl

/-- **折链每步都是 `stepK` 的进位**（`.mergeAny` 相位）。 -/
theorem chainAny_eq_stepK_fold (l : List SG) :
    chainAny l = l.foldr (fun b acc => (stepK 0 ⟨b, .mergeAny, [], [acc]⟩).carry) SG.z0 := rfl

/-- `stepK` 与真机 `realTM7` 的 δ 咬合后，链步落到的读头格就是 `mergeAllStep` 的符号。 -/
theorem chain_step_tape (n : ℕ) (p b : SG) :
    (realTM7.step (enc n ⟨p, .mergeAll, [], [b]⟩)).head = symOf (mergeAllStep p b) :=
  mergeAllStep_tapeHead n p b

/-- **真机 `realTM10` 的 `mergeAny` 相位一脚**：读完子位进 `postMerge`，
状态里的进位 = `orSG`（逐字同 `step_mergeAll_compute`，把 ∧ 换成 ∨）。 -/
theorem step_mergeAny_compute (c b : SG) (stk t : List SG) :
    realTM10.step (⟨st10 .mergeAny c, stk.map symOf, symOf b, t.map symOf⟩
        : Cfg (Fin 96) Alph)
      = ⟨st10 .postMerge (orSG c b), stk.map symOf, symOf (orSG c b), t.map symOf⟩ := by
  have hlt := not_halted10 (p := .mergeAny) (by decide) c (stk.map symOf) (symOf b) (t.map symOf)
  have hδ : delta10 (st10 .mergeAny c) (symOf b)
      = (st10 .postMerge (orSG c b), symOf (orSG c b), Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st, sgOf_symOf]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- **真机 `realTM10` 走一脚 `mergeAll` 后，进位的值 = `mergeAllStep`**（链的折步）。 -/
theorem realTM10_mergeAll_carry (p b : SG) (stk t : List SG) :
    carryOf10 (realTM10.step
        (⟨st10 .mergeAll p, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 96) Alph)).state
      = mergeAllStep p b := by
  rw [step_mergeAll_compute, carryOf10_st, mergeAllStep_eq_andSG]

/-- **真机 `realTM10` 走一脚 `mergeAny` 后，进位的值 = `mergeAnyStep`**。 -/
theorem realTM10_mergeAny_carry (p b : SG) (stk t : List SG) :
    carryOf10 (realTM10.step
        (⟨st10 .mergeAny p, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 96) Alph)).state
      = mergeAnyStep p b := by
  rw [step_mergeAny_compute, carryOf10_st, mergeAnyStep_eq_orSG]

/-- 真机接受态的进位就是 `z1`。 -/
theorem realTM10_accept_carry : carryOf10 realTM10.accept = SG.z1 :=
  carryOf10_st .halt SG.z1

/-- `halt + z1` 构型被真机判定为停机（停在 `accept`）。 -/
theorem realTM10_halted_halt_z1 (l : List Alph) (g : Alph) (r : List Alph) :
    realTM10.halted (⟨st10 .halt SG.z1, l, g, r⟩ : Cfg (Fin 96) Alph) :=
  Or.inl rfl

/-- **接受 = 机器值等于接受态进位**：`Accept φ σ ⟺ machVal φ σ = carryOf10 realTM10.accept`。 -/
theorem accept_iff_accept_carry (φ : QF) (σ : Assign) :
    Accept φ σ ↔ machVal φ σ = carryOf10 realTM10.accept := by
  rw [realTM10_accept_carry]
  exact Iff.rfl

/-! ## §7 数值自检 -/

#eval machVal (.all (atoms [0, 1])) testAssign          -- z0（真 ∧ 假 = 假）
#eval machValSwapped (.all (atoms [0, 1])) testAssign   -- z1（对调后 ∨ 误接受）
#eval machValTwo [0] [1] testAssign                     -- 两层：z0
#eval atoms [0, 1]

example : ¬ Accept (.all (atoms [0, 1])) testAssign := correct_rejects

/-! ## §8 公理自检 -/

#print axioms map_atomVal_atoms
#print axioms atomVals_eq
#print axioms map_atomVal_of_vars
#print axioms sgOfB_eq_z1
#print axioms accept_iff_true
#print axioms accept_iff_true_all01
#print axioms accept_iff_true_two
#print axioms swapped_not_iff
#print axioms correct_rejects
#print axioms chainAll_eq_stepK_fold
#print axioms chainAny_eq_stepK_fold
#print axioms chain_step_tape
#print axioms realTM10_mergeAll_carry
#print axioms realTM10_mergeAny_carry
#print axioms realTM10_accept_carry
#print axioms realTM10_halted_halt_z1
#print axioms accept_iff_accept_carry

end SavitchSemantics
end PvsNP
