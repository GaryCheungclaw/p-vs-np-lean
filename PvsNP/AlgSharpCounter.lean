/-
  PvsNP/AlgSharpCounter.lean

  锋利版**严格弱于**软版的机器检查证据（S2-N53）。

  `AlgSharp.lean` §3 里「`AlgebrizingSharp S → Algebrizing S` 不成立」只是一句注释。
  本文件把它变成一条真定理：造出一个具体的命题族 `S`，使得

      AlgebrizingSharp S  ∧  ¬ Algebrizing S.

  构造（`botStatement`）：`S A := (A = ⊥)`，其中 `⊥` 是恒 `false` 的 oracle。

  * 锋利版成立：`⊥` 在立方体点上等于 `f`，只能是「`f` 处处于 `false`」，
    于是 `f` 是常 `false` 函数，而常 `false` 的 `f` 的代数 oracle 恰好又是 `⊥`。
    所以锋利版「搬运」的结论 `S (algOracleBit … f)` 自动成立。
  * 软版不成立：取 `A = ⊥`（`S A` 成立），而 `algOracleBit 2 1 0 (fun _ => true)`
    在查询串 `[false]` 上回答 `true ≠ false`，故它不是 `⊥`，`S` 在它上面为假。

  一句话含义：软版的前提「任意 `A` 上 `S` 成立」不允许我们把 `A` 换成 `⊥`
  以外的东西，于是它对「只在一个退化 oracle 上成立」的命题族无效；
  而锋利版只要求「`A` 是扩展者时」才搬，这种命题族能通过。
  这说明锋利版（`ExtendsOnCube` 口径）**仍不是** AW 的真正定义：
  真正的 AW 定义里 `A` 本身是被代数化后的对象（`A = algOracleBit … f`），
  本构造用一个完全非代数的 `⊥` 就绕开了软版。

  零 `sorry` / `admit` / 新 `axiom`（公理只有 propext / Classical.choice / Quot.sound）。
-/
import PvsNP.AlgSharp

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 恒 `false` 的 oracle 及其命题族 -/

/-- 恒 `false` 的 oracle（`List Bool → Bool` 的「底」元素）。 -/
def botOracle : List Bool → Bool := fun _ => false

/-- **候选反例命题族**：`S A` 说 `A` 恰是恒 `false` 的 oracle。 -/
def botStatement : OracleStatement := fun A => A = botOracle

/-! ## §2 常 `false` 函数的代数 oracle 就是 `botOracle` -/

/-- `f` 恒 `false` 时它的低次扩展是零多项式。 -/
theorem extPoly_const_false {m : ℕ} (p : ℕ) [Fact p.Prime] :
    extPoly (m := m) (ZMod p) (fun _ : Fin m → Bool => false) = 0 := by
  simp [extPoly, mulExt]

/-- 常 `false` 的 `f` 的位编码代数 oracle，就是 `botOracle`（恒 `false`）。 -/
theorem algOracleBit_const_false (p nbits m : ℕ) [Fact p.Prime] :
    algOracleBit p nbits m (fun _ : Fin m → Bool => false) = botOracle := by
  funext w
  show algOracleBit p nbits m (fun _ : Fin m → Bool => false) w = false
  unfold algOracleBit
  cases h : decQuery p nbits m w with
  | none => rfl
  | some xj =>
      obtain ⟨x, j⟩ := xj
      rw [extPoly_const_false]
      simp

/-! ## §3 锋利版成立 -/

/-- **`botStatement` 满足锋利版代数化。**

    `ExtendsOnCube A … f` 且 `A = ⊥` ⟹ 对所有立方体点 `x` 有 `false = f x`，
    即 `f` 恒 `false`；再代入 §2，`algOracleBit … f = ⊥`。 -/
theorem botStatement_algebrizingSharp : AlgebrizingSharp botStatement := by
  intro A p nbits m _ f hExt hA
  have hA' : A = botOracle := hA
  have hf : f = fun _ : Fin m → Bool => false := by
    funext x
    have h := hExt x
    rw [hA'] at h
    simpa [botOracle] using h.symm
  show algOracleBit p nbits m f = botOracle
  rw [hf, algOracleBit_const_false]

/-! ## §4 软版不成立 -/

/-- `algOracleBit 2 1 0 (fun _ => true)` 在查询串 `[false]` 上回答 `true`。 -/
theorem algOracleBit_true_query :
    algOracleBit 2 1 0 (fun _ : Fin 0 → Bool => true) [false] = true := by
  have hcube := algOracleBit_cube (p := 2) (nbits := 1) (m := 0)
    (by norm_num) (by norm_num) (f := fun _ : Fin 0 → Bool => true)
    (x := fun i => i.elim0) (j := 0) (by norm_num)
  have henc : encQuery 2 1 0 (cubePt (R := ZMod 2) (fun i : Fin 0 => i.elim0)) 0 = [false] := by
    simp [encQuery]
  rw [henc] at hcube
  rw [hcube]
  simp only [ite_true]
  rw [show (1 : ZMod 2).val = 1 from ZMod.val_one'' (by norm_num)]
  norm_num

/-- **`botStatement` 不满足软版代数化。**

    取 `A = ⊥`（`S A` 成立），`f := fun _ => true`，`p := 2, nbits := 1, m := 0`。
    §4 的引理说代数 oracle 在 `[false]` 上回答 `true`，而 `botOracle [false] = false`。 -/
theorem botStatement_not_algebrizing : ¬ Algebrizing botStatement := by
  intro h
  have hS : botStatement botOracle := rfl
  have hconcl : botStatement (algOracleBit 2 1 0 (fun _ : Fin 0 → Bool => true)) :=
    h botOracle 2 1 0 (fun _ : Fin 0 → Bool => true) hS
  have hpt : algOracleBit 2 1 0 (fun _ : Fin 0 → Bool => true) [false]
      = botOracle [false] := congrFun hconcl [false]
  rw [algOracleBit_true_query] at hpt
  simp [botOracle] at hpt

/-! ## §5 主定理：锋利版严格弱于软版 -/

/-- **锋利版 ⟹ 软版 是假的**（存在反例 `S = botStatement`）。 -/
theorem sharp_not_imply_weak :
    ∃ S : OracleStatement, AlgebrizingSharp S ∧ ¬ Algebrizing S :=
  ⟨botStatement, botStatement_algebrizingSharp, botStatement_not_algebrizing⟩

end PvsNP
