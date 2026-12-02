/-
# L8d · 合并语义正确：`merge` 的结果等于公式真值

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 为什么要有这份

`SavitchRealTQBF2` 的 `mergeAll`（τ=`z1`，∧）/`mergeAny`（τ=`z0`，∨）只证了
「同一父累加位、同一子结果位，两条支路的结果**不同**」（`merge_two_branches`）。
那是「两支确实不同」，**不是**「merge 的结果等于公式的真值」。机器跑得动 ≠ 语义对。

本文件补的正是这一条：

1. **真值定义** `evalQF : QF → Assign → Bool`——标准递归语义：`∀` 段取 `all`（与），
   `∃` 段取 `any`（或），叶子取赋值。
2. **`mergeAll_sem` / `mergeAny_sem`（唯一验收）**：把子结果位列表按**真机 `merge` 相位**
   （`stepK … .mergeAll` / `.mergeAny`，即 `realTM7` 的 δ）折成的链，其结果**逐字等于**
   `sgOfB (evalQF (∀ 段) σ)` / `sgOfB (evalQF (∃ 段) σ)`。
3. **`merge_two_level`**：两层交替 `∀x∃y φ`（内层是 `∃` 段、外层是 `∀` 段）时，
   merge 链的结果 = `evalQF (.all [.any …])` 的真值。
4. **对调反例**：给**具体赋值**（`0 ↦ true`、`1 ↦ false`），
   `∀` 段用 `∨` 折（把 ∧/∨ 对调）得到 `z1`，而公式真值是 `z0`——两者不等。

## 与机器怎么接

`mergeAllStep p b` 不是拍脑袋的布尔函数，它就是真机 `mergeAll` 相位的**进位结果**：

`mergeAllStep p b = (stepK 0 ⟨p, .mergeAll, [], [b]⟩).carry`

而 `stepK` 与 `realTM7` 的 δ 由 `SavitchRealTQBF2.step_eq` 咬死
（`step ∘ enc = enc ∘ stepK`），本文再给一条**带面**的桥
（`mergeAllStep_tapeHead`）：真机走一步 `mergeAll` 后，读头格恰好是 `symOf (andSG p b)`。
所以「链 = 真值」这句里的链，每一步都是真机器的一步。

## 帧 / τ 位的来处

`SavitchAlternation.frameT τ n l r c = md :: τ :: l ++ r ++ c` 把量词类型放在**独立第 1 格**
（`z1` = ∀/∧、`z0` = ∃/∨）；`mergeOfType τ p b = if τ = z1 then acc p b else orr p b`。
本文证 `andSG = acc`、`orSG = orr`（在 `{z0,z1}` 上），
所以「τ 位 → 相位 → 合并函数」这条链的两端（TQBF2 的真机 δ 与 Alternation 的
`acc`/`orr`）是同一个函数，语义没有断点。
-/

import PvsNP.SavitchRealTQBF2

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchMergeCorrect

open SavitchStackTM SavitchNoPend SavitchRealTM SavitchPairRead SavitchRecurse SavitchAlternation
  SavitchRealTQBF2

/-! ## §1 公式与真值（标准递归语义） -/

/-- 赋值：变量编号 → 真值。 -/
abbrev Assign : Type := ℕ → Bool

/-- 量词块公式：叶子是变量；`all` = ∀ 段（其子式全真才真），`any` = ∃ 段（有一真即真）。
段 = 兄弟子式列表（Savitch 递归里一层的分叉就是这一段）。 -/
inductive QF
  | var (k : ℕ)
  | all (xs : List QF)
  | any (xs : List QF)
  deriving Repr

mutual
  /-- **真值**：`∀` 段取 `all`（`true` 起始的与链）、`∃` 段取 `any`（`false` 起始的或链）。 -/
  def evalQF : QF → Assign → Bool
    | .var k, σ => σ k
    | .all xs, σ => evalAll xs σ
    | .any xs, σ => evalAny xs σ

  def evalAll : List QF → Assign → Bool
    | [], _ => true
    | q :: qs, σ => evalQF q σ && evalAll qs σ

  def evalAny : List QF → Assign → Bool
    | [], _ => false
    | q :: qs, σ => evalQF q σ || evalAny qs σ
end

/-- `evalAll` 就是 `true` 起始的 `&&` 折（与 `List.foldr` 对齐，供链引理用）。 -/
theorem evalAll_eq_foldr (xs : List QF) (σ : Assign) :
    evalAll xs σ = xs.foldr (fun q acc => evalQF q σ && acc) true := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.foldr_cons]
      rw [show evalAll (q :: qs) σ = (evalQF q σ && evalAll qs σ) from rfl, ih]

/-- `evalAny` 就是 `false` 起始的 `||` 折。 -/
theorem evalAny_eq_foldr (xs : List QF) (σ : Assign) :
    evalAny xs σ = xs.foldr (fun q acc => evalQF q σ || acc) false := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.foldr_cons]
      rw [show evalAny (q :: qs) σ = (evalQF q σ || evalAny qs σ) from rfl, ih]

/-! ## §2 布尔 ↔ 符号：`andSG`/`orSG` 与 `acc`/`orr` 是同一个函数 -/

/-- 布尔 → 结果位：`true ↦ z1`、`false ↦ z0`。 -/
def sgOfB : Bool → SG
  | true => .z1
  | false => .z0

theorem sgOfB_true : sgOfB true = SG.z1 := rfl
theorem sgOfB_false : sgOfB false = SG.z0 := rfl
theorem sgOfB_inj : ∀ a b : Bool, sgOfB a = sgOfB b → a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **∧ 在结果位上是布尔的与**（`andSG` 只在 `z1,z1` 给 `z1`，其余 `z0`）。 -/
theorem sgOfB_and (a b : Bool) : andSG (sgOfB a) (sgOfB b) = sgOfB (a && b) := by
  cases a <;> cases b <;> rfl

/-- **∨ 在结果位上是布尔的或**（`orSG` 只在 `z0,z0` 给 `z0`，其余 `z1`）。 -/
theorem sgOfB_or (a b : Bool) : orSG (sgOfB a) (sgOfB b) = sgOfB (a || b) := by
  cases a <;> cases b <;> rfl

/-- `andSG` 与 `SavitchPairRead.acc` 在 `{z0,z1}` 上逐字相同
（`acc` 多一个 `.bl` 中性元，结果位不会出现 `.bl`）。 -/
theorem andSG_eq_acc {a b : SG} (ha : a = SG.z0 ∨ a = SG.z1) (hb : b = SG.z0 ∨ b = SG.z1) :
    andSG a b = acc a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl

/-- `orSG` 与 `SavitchRecurse.orr` 在 `{z0,z1}` 上逐字相同。 -/
theorem orSG_eq_orr {a b : SG} (ha : a = SG.z0 ∨ a = SG.z1) (hb : b = SG.z0 ∨ b = SG.z1) :
    orSG a b = orr a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl

/-! ## §3 机器 `merge` 一步 = 合成函数（接回 `stepK` / `realTM7`） -/

/-- **真机 `mergeAll` 相位**的进位结果：读子位 `child`、与父累加位 `parent` 相与。
定义直接用 `stepK`（`SavitchRealTQBF2` 的设计单步），不是另造的布尔函数。 -/
def mergeAllStep (parent child : SG) : SG :=
  (stepK 0 ⟨parent, .mergeAll, [], [child]⟩).carry

/-- **真机 `mergeAny` 相位**的进位结果。 -/
def mergeAnyStep (parent child : SG) : SG :=
  (stepK 0 ⟨parent, .mergeAny, [], [child]⟩).carry

theorem mergeAllStep_eq_andSG (p b : SG) : mergeAllStep p b = andSG p b := rfl
theorem mergeAnyStep_eq_orSG (p b : SG) : mergeAnyStep p b = orSG p b := rfl

/-- **带面桥**：真机走一步 `mergeAll`（`realTM7` 的 δ）后，读头格 = `symOf (andSG p b)`。
即 §2/§4 里折的 `andSG`，正是真机器那一格写下的东西。 -/
theorem mergeAllStep_tapeHead (n : ℕ) (p b : SG) :
    (realTM7.step (enc n ⟨p, .mergeAll, [], [b]⟩)).head = symOf (andSG p b) := by
  rw [step_mergeAll7]
  rfl

/-- **带面桥（∨）**：真机走一步 `mergeAny` 后，读头格 = `symOf (orSG p b)`。 -/
theorem mergeAnyStep_tapeHead (n : ℕ) (p b : SG) :
    (realTM7.step (enc n ⟨p, .mergeAny, [], [b]⟩)).head = symOf (orSG p b) := by
  rw [step_mergeAny7]
  rfl

/-- 真机单步进位 = 合成函数（`stepK` 层的同一句话，供链引理直接引用）。 -/
theorem mergeAllStep_carry (n : ℕ) (p b : SG) :
    (stepK n ⟨p, .mergeAll, [], [b]⟩).carry = andSG p b := rfl

theorem mergeAnyStep_carry (n : ℕ) (p b : SG) :
    (stepK n ⟨p, .mergeAny, [], [b]⟩).carry = orSG p b := rfl

/-! ## §4 merge 链 = 真值（唯一验收） -/

/-- **`mergeAll` 链**：从 `z1` 起，逐个用真机 `mergeAll` 相位折子结果位。
`foldr` 即「从最右一支往回折」——与真机递归返回的顺序一致。 -/
def chainAll (l : List SG) : SG := l.foldr mergeAllStep SG.z1

/-- **`mergeAny` 链**：从 `z0` 起，逐个用真机 `mergeAny` 相位折。 -/
def chainAny (l : List SG) : SG := l.foldr mergeAnyStep SG.z0

/-- 折链的布尔版：`foldr mergeAllStep (sgOfB init)` = `sgOfB` 的与链。 -/
theorem foldr_mergeAll_map (l : List Bool) (init : Bool) :
    (l.map sgOfB).foldr mergeAllStep (sgOfB init) = sgOfB (l.foldr (fun a b => a && b) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x t ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [mergeAllStep_eq_andSG, ih, sgOfB_and]

theorem foldr_mergeAny_map (l : List Bool) (init : Bool) :
    (l.map sgOfB).foldr mergeAnyStep (sgOfB init) = sgOfB (l.foldr (fun a b => a || b) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x t ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [mergeAnyStep_eq_orSG, ih, sgOfB_or]

theorem map_sgOfB (xs : List QF) (σ : Assign) :
    xs.map (fun q => sgOfB (evalQF q σ)) = (xs.map (fun q => evalQF q σ)).map sgOfB := by
  induction xs with
  | nil => rfl
  | cons q qs ih => simp only [List.map_cons, ih]

/-- 带任意起始位的版本（起始位给定为 `z1` / `z0`）。 -/
theorem foldr_mergeAll_map' (l : List Bool) {init : SG} (hinit : init = SG.z1) :
    (l.map sgOfB).foldr mergeAllStep init = sgOfB (l.foldr (fun a b => a && b) true) := by
  subst hinit; exact foldr_mergeAll_map l true

theorem foldr_mergeAny_map' (l : List Bool) {init : SG} (hinit : init = SG.z0) :
    (l.map sgOfB).foldr mergeAnyStep init = sgOfB (l.foldr (fun a b => a || b) false) := by
  subst hinit; exact foldr_mergeAny_map l false

/-- **验收（∀ 段）**：把 ∀ 段的子结果位（真机 `mergeAll` 链）折完，
结果**逐字等于**公式 `evalQF (.all xs) σ` 的真值位。 -/
theorem mergeAll_sem (xs : List QF) (σ : Assign) :
    chainAll (xs.map (fun q => sgOfB (evalQF q σ))) = sgOfB (evalQF (.all xs) σ) := by
  have hmap := map_sgOfB xs σ
  calc chainAll (xs.map (fun q => sgOfB (evalQF q σ)))
      = List.foldr mergeAllStep SG.z1
          ((xs.map (fun q => evalQF q σ)).map sgOfB) := by rw [chainAll, hmap]
    _ = sgOfB ((xs.map (fun q => evalQF q σ)).foldr (fun a b => a && b) true) :=
          foldr_mergeAll_map' _ rfl
    _ = sgOfB (evalQF (.all xs) σ) := by
          congr 1
          rw [List.foldr_map]
          simp only [evalQF]
          rw [← evalAll_eq_foldr]

/-- **验收（∃ 段）**：∃ 段的 `mergeAny` 链 = `evalQF (.any xs) σ`。 -/
theorem mergeAny_sem (xs : List QF) (σ : Assign) :
    chainAny (xs.map (fun q => sgOfB (evalQF q σ))) = sgOfB (evalQF (.any xs) σ) := by
  have hmap := map_sgOfB xs σ
  calc chainAny (xs.map (fun q => sgOfB (evalQF q σ)))
      = List.foldr mergeAnyStep SG.z0
          ((xs.map (fun q => evalQF q σ)).map sgOfB) := by rw [chainAny, hmap]
    _ = sgOfB ((xs.map (fun q => evalQF q σ)).foldr (fun a b => a || b) false) :=
          foldr_mergeAny_map' _ rfl
    _ = sgOfB (evalQF (.any xs) σ) := by
          congr 1
          rw [List.foldr_map]
          simp only [evalQF]
          rw [← evalAny_eq_foldr]

/-- 包装：链作用在「已折好的子结果位」上（子式真值先取好），就是真值。 -/
def chainAllQF (xs : List QF) (σ : Assign) : SG :=
  chainAll (xs.map (fun q => sgOfB (evalQF q σ)))

def chainAnyQF (xs : List QF) (σ : Assign) : SG :=
  chainAny (xs.map (fun q => sgOfB (evalQF q σ)))

theorem chainAllQF_eq (xs : List QF) (σ : Assign) :
    chainAllQF xs σ = sgOfB (evalQF (.all xs) σ) := mergeAll_sem xs σ

theorem chainAnyQF_eq (xs : List QF) (σ : Assign) :
    chainAnyQF xs σ = sgOfB (evalQF (.any xs) σ) := mergeAny_sem xs σ

/-! ## §5 两层交替 `∀x ∃y φ` -/

/-- **`merge_two_level`（验收 3）**：内层两个 ∃ 段先各自 `mergeAny` 折好，
外层用 `mergeAll` 再折一次；结果 = `evalQF (.all [.any xs, .any ys]) σ` 的真值位。
即 `∀ … (∃ …) ∧ (∃ …)` 这种两层交替，merge 链的语义与公式真值一致。
下面 `chainAll_pair` 是两个真值位经 `mergeAll` 链（`z1` 起始）折 = 布尔与。 -/
theorem chainAll_pair (a b : Bool) : chainAll [sgOfB a, sgOfB b] = sgOfB (a && b) := by
  cases a <;> cases b <;> rfl

theorem merge_two_level (xs ys : List QF) (σ : Assign) :
    chainAll [chainAnyQF xs σ, chainAnyQF ys σ]
      = sgOfB (evalQF (.all [.any xs, .any ys]) σ) := by
  rw [chainAnyQF_eq, chainAnyQF_eq, chainAll_pair]
  congr 1
  simp only [evalQF, evalAll, Bool.and_true]

/-! ## §6 对调反例：具体赋值，∧/∨ 一换结果就错 -/

/-- 具体赋值：变量 `0 ↦ true`、变量 `1 ↦ false`（其余随意）。 -/
def testAssign : Assign := fun k => k == 0

theorem testAssign_zero : testAssign 0 = true := rfl
theorem testAssign_one : testAssign 1 = false := rfl

/-- 公式 `∀ 段 [x₀, x₁]` 在 `testAssign` 下 = `true && (false && true) = false → z0`。 -/
theorem testAll_truth :
    sgOfB (evalQF (.all [.var 0, .var 1]) testAssign) = SG.z0 := by decide

/-- **对调反例（具体值）**：同一段 `[x₀ ↦ true, x₁ ↦ false]`，
用 `mergeAll`（∧，正确）得 `z0`（= 真值），用 `mergeAny`（∨，对调后）得 `z1`——**不同**。 -/
theorem swap_gives_different :
    chainAllQF [.var 0, .var 1] testAssign = SG.z0 ∧
    chainAnyQF [.var 0, .var 1] testAssign = SG.z1 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **对调即错**：把 `∀` 段改用 `∨` 折，结果 `z1` ≠ 公式真值 `z0`。
语义真的被区分开了（不是两条支路「恰好」不同，而是错的那条确实不等于真值）。 -/
theorem swap_all_wrong :
    chainAnyQF [.var 0, .var 1] testAssign
      ≠ sgOfB (evalQF (.all [.var 0, .var 1]) testAssign) := by
  rw [swap_gives_different.2, testAll_truth]
  decide

/-- τ 位确实选门：`z1 ↦ mergeAll`（∧）、`z0 ↦ mergeAny`（∨）。
配合 `swap_all_wrong`，τ 位选错（`z0` 用在 ∀ 段）就得到非真值。 -/
theorem tau_selects_phase :
    mergePhase SG.z1 = .mergeAll ∧ mergePhase SG.z0 = .mergeAny :=
  ⟨mergePhase_forall, mergePhase_exists⟩

/-- τ 位选的合并函数与 `SavitchPairRead.acc` / `SavitchRecurse.orr` 逐字一致
（只对结果位 `z0`/`z1` 说，`.bl` 不会出现在结果里）。 -/
theorem mergeOfType_eq_andSG {p b : SG} (hp : p = SG.z0 ∨ p = SG.z1)
    (hb : b = SG.z0 ∨ b = SG.z1) : mergeOfType SG.z1 p b = andSG p b := by
  rw [mergeOfType_forall]
  exact (andSG_eq_acc hp hb).symm

theorem mergeOfType_eq_orSG {p b : SG} (hp : p = SG.z0 ∨ p = SG.z1)
    (hb : b = SG.z0 ∨ b = SG.z1) : mergeOfType SG.z0 p b = orSG p b := by
  rw [mergeOfType_exists]
  exact (orSG_eq_orr hp hb).symm

/-! ## §7 数值自检 -/

#eval (chainAll [SG.z1, SG.z0])          -- z0（真 ∧ 假 = 假）
#eval (chainAny [SG.z1, SG.z0])          -- z1（真 ∨ 假 = 真）
#eval (chainAllQF [.var 0, .var 1] testAssign)   -- z0
#eval (chainAnyQF [.var 0, .var 1] testAssign)   -- z1
#eval (chainAll [chainAnyQF [.var 0] testAssign, chainAnyQF [.var 1] testAssign])

example : chainAllQF [.var 0, .var 1] testAssign ≠ chainAnyQF [.var 0, .var 1] testAssign := by
  decide

/-! ## §8 公理自检 -/

#print axioms evalAll_eq_foldr
#print axioms sgOfB_and
#print axioms andSG_eq_acc
#print axioms mergeAllStep_tapeHead
#print axioms mergeAnyStep_tapeHead
#print axioms foldr_mergeAll_map
#print axioms mergeAll_sem
#print axioms mergeAny_sem
#print axioms merge_two_level
#print axioms swap_gives_different
#print axioms swap_all_wrong
#print axioms tau_selects_phase
#print axioms mergeOfType_eq_andSG

end SavitchMergeCorrect
end PvsNP
