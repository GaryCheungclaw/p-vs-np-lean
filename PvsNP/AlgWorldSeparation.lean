/-
  PvsNP/AlgWorldSeparation.lean  （S2-N109）

  代数化屏障定义的两处缺陷 + 一个「世界分离」最小件。

  §1 `AlgebrizingPos`：补 `0 < nbits` 的严格版；机检 `Algebrizing S → AlgebrizingPos S`。
  §2 `nbits = 0` 坍缩（缺陷 A 硬证据）：查询编码恒空串；非空串答 `false`；
     只保留 `f 零向量` 一位，故 `algOracleBit p 0 m f = algOracleBit p 0 m g ↔
     f 0⃗ = g 0⃗`。⚠️ R1 原话「任意 `f g` 逐点相等」是假的，
     反例 `r1_pointwise_equal_claim_false`（`f` 常 false、`g` 常 true）。
  §3 `exists_world_separating_statement`：**形状正确、内容空洞**，钉死
     「缺的是求值机，不是缺逻辑」，**不是**屏障。卡里 ③ 符号写反且原样不可满足，
     见 `separation_shape_unsatisfiable`。
  §4 **此定理平凡可证，故 `Algebrizing`（软版 L1）不能承载 AW；
     `AlgStatement.lean:82` 的注释登记有误。**

  零 `sorry` / `admit` / 新 `axiom`；不修改任何已存在文件。
-/
import PvsNP.AlgAW

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 补上 `0 < nbits` 的严格版 -/

/-- 与 `Algebrizing` 同形，但只在 `0 < nbits` 时要求搬运。
    不改旧定义的原因：`nbits = 0` 时位编码口径退化（§2），软版把退化情形也算进去了。 -/
def AlgebrizingPos (S : OracleStatement) : Prop :=
  ∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime]
      (f : (Fin m → Bool) → Bool),
    0 < nbits → S A → S (algOracleBit p nbits m f)

/-- 软版蕴含严格版。反过来**不成立**，见 `algebrizingPos_not_impl_algebrizing`。 -/
theorem algebrizing_implies_algebrizingPos {S : OracleStatement} (h : Algebrizing S) :
    AlgebrizingPos S :=
  fun A p nbits m _ f _ hA => h A p nbits m f hA

/-! ## §2 `nbits = 0` 的坍缩（缺陷 A 的硬证据） -/

@[simp] theorem encQuery_zero (p m : ℕ) (x : Fin m → ZMod p) (j : ℕ) :
    encQuery p 0 m x j = [] := by
  simp [encQuery]

theorem decQuery_some_length {p nbits m : ℕ} {w : List Bool}
    {r : (Fin m → ZMod p) × ℕ} (h : decQuery p nbits m w = some r) :
    w.length = (m + 1) * nbits := by
  by_cases hlen : w.length = (m + 1) * nbits
  · exact hlen
  · rw [decQuery, dif_neg hlen] at h
    exact absurd h (by simp)

theorem algOracleBit_zero_apply_of_ne_nil {p m : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) {w : List Bool} (hw : w ≠ []) :
    algOracleBit p 0 m f w = false := by
  unfold algOracleBit
  cases h : decQuery p 0 m w with
  | none => rfl
  | some r =>
      exfalso
      apply hw
      have hlen : w.length = 0 := by simpa using decQuery_some_length h
      exact List.eq_nil_of_length_eq_zero hlen

theorem decQuery_zero_nil {p m : ℕ} [Fact p.Prime] :
    decQuery p 0 m ([] : List Bool) = some ((fun _ : Fin m => (0 : ZMod p)), 0) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  simp only [decQuery]
  rw [dif_pos (by simp : ([] : List Bool).length = (m + 1) * 0)]
  rw [dif_pos (by intro i; simpa using hp)]
  simp

theorem extPoly_eval_zero_pt {m p : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) :
    MvPolynomial.eval (fun _ : Fin m => (0 : ZMod p)) (extPoly (m := m) (ZMod p) f)
      = if f (fun _ : Fin m => false) then (1 : ZMod p) else 0 := by
  have hx : (fun _ : Fin m => (0 : ZMod p)) = cubePt (R := ZMod p) (fun _ : Fin m => false) := by
    funext i; simp [cubePt]
  rw [hx]
  exact extPoly_eval_cube (R := ZMod p) f (fun _ : Fin m => false)

/-- **`nbits = 0` 的空串回答**：只剩 `f` 在零向量上的一位。 -/
theorem algOracleBit_zero_nil {p m : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) :
    algOracleBit p 0 m f [] =
      (if f (fun _ : Fin m => false) then (1 : ZMod p) else 0).val.testBit 0 := by
  unfold algOracleBit
  rw [decQuery_zero_nil]
  simp only
  rw [extPoly_eval_zero_pt]

theorem zmod_bit0_of_bool {p : ℕ} [Fact p.Prime] (b : Bool) :
    ((if b then (1 : ZMod p) else 0).val.testBit 0) = b := by
  haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  cases b with
  | false => simp
  | true =>
      rw [if_pos rfl, ZMod.val_one p]
      decide

/-- **坍缩主定理**：`nbits = 0` 时两 oracle 相等 ↔ `f g` 零向量相等（`f` 被压成一位）。 -/
theorem algOracleBit_zero_eq_iff {p m : ℕ} [Fact p.Prime]
    (f g : (Fin m → Bool) → Bool) :
    algOracleBit p 0 m f = algOracleBit p 0 m g ↔
      f (fun _ : Fin m => false) = g (fun _ : Fin m => false) := by
  constructor
  · intro h
    have hnil := congrFun h []
    rw [algOracleBit_zero_nil, algOracleBit_zero_nil,
      zmod_bit0_of_bool, zmod_bit0_of_bool] at hnil
    exact hnil
  · intro hfg
    funext w
    by_cases hw : w = []
    · subst hw
      rw [algOracleBit_zero_nil, algOracleBit_zero_nil, hfg]
    · rw [algOracleBit_zero_apply_of_ne_nil f hw,
        algOracleBit_zero_apply_of_ne_nil g hw]

/-- **证伪 R1 原话**：`nbits = 0` 时并非对任意 `f g` 逐点相等。
    反例：`f` 常 false、`g` 常 true，空串上取值分别为 false、true。 -/
theorem r1_pointwise_equal_claim_false :
    ¬ (∀ (f g : (Fin 0 → Bool) → Bool),
        algOracleBit 2 0 0 f = algOracleBit 2 0 0 g) := by
  intro h
  have hiff := (algOracleBit_zero_eq_iff (p := 2) (m := 0)
    (fun _ : Fin 0 → Bool => false) (fun _ : Fin 0 → Bool => true)).mp (h _ _)
  simpa using hiff

/-- **严格性**：严格版不蕴含软版。反例 `S A := (A [] = false)`：`nbits > 0` 时恒真
    （`algOracleBit_nil`），但 `nbits = 0`、`f` 常 true 时 oracle 空串答 true。
    故「新谓词更严」应读作「定义上排除退化情形」；对 `S` 的要求其实更松。 -/
theorem algebrizingPos_not_impl_algebrizing :
    ∃ S : OracleStatement, AlgebrizingPos S ∧ ¬ Algebrizing S := by
  refine ⟨fun O => O [] = false, ?_, ?_⟩
  · intro A p nbits m inst f hnb hA
    exact algOracleBit_nil hnb f
  · intro h
    have hbot : (fun _ : List Bool => false) [] = false := rfl
    have hc := h (fun _ : List Bool => false) 2 0 0 (fun _ : Fin 0 → Bool => true) hbot
    change algOracleBit 2 0 0 (fun _ : Fin 0 → Bool => true) [] = false at hc
    rw [algOracleBit_zero_nil, zmod_bit0_of_bool] at hc
    exact Bool.noConfusion hc

/-! ## §3 一个「世界分离」最小件（**内容空洞**）

⚠️ **警告（交付时必须原样保留）**：本节**形状正确、内容空洞**——它只说明
代数世界里成立的命题族可在非代数 `⊤` 处失败（对 `S := (· ≠ ⊤)` 是定义级的：
`⊤ [] = true`，代数 oracle 答 `false`）。它钉死「缺的是求值机，不是缺逻辑」，**不许**说成屏障。

⚠️ **卡 ③ 符号写反**：取 `S := (· ≠ top)` 其实给 `¬ S top ∧ S bot`；且**任何**
对所有正位宽代数 oracle 成立的 `S` 必然在 `⊥` 上成立（恒 false 的 `f` 的代数
oracle 就是 `⊥`），故卡里 `S top ∧ ¬ S bot` 的合取**不可满足**。下面是纠正版。 -/

/-- **纠正版**世界分离件：`S := (· ≠ topOracle)` 在正位宽代数 oracle 上恒成立、
在 `⊥` 上成立、在 `⊤` 上失败。结论全由 `algOracleBit_ne_top` 给出。 -/
theorem exists_world_separating_statement :
    ∃ S : OracleStatement,
      AlgebrizingPos S ∧
      (∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime]
          (f : (Fin m → Bool) → Bool),
        0 < nbits → S (algOracleBit p nbits m f)) ∧
      ¬ S topOracle ∧ S botOracle := by
  refine ⟨fun O => O ≠ topOracle, ?_, ?_, ?_, ?_⟩
  · intro A p nbits m inst f hnb hA
    exact algOracleBit_ne_top p nbits m hnb f
  · intro A p nbits m inst f hnb
    exact algOracleBit_ne_top p nbits m hnb f
  · intro h
    exact h rfl
  · intro h
    have hpt := congrFun h []
    simp [botOracle, topOracle] at hpt

/-- **卡 ③ 原样形状不可满足**（机检）：恒 false 的 `f` 的代数 oracle 恰是 `⊥`。 -/
theorem separation_shape_unsatisfiable :
    ¬ ∃ S : OracleStatement,
      (∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime]
          (f : (Fin m → Bool) → Bool),
        0 < nbits → S (algOracleBit p nbits m f)) ∧
      S topOracle ∧ ¬ S botOracle := by
  rintro ⟨S, hAlg, _hTop, hNotBot⟩
  apply hNotBot
  have h := hAlg topOracle 2 1 0 (fun _ : Fin 0 → Bool => false) (by norm_num)
  rwa [algOracleBit_const_false] at h

/-! ## §4 缺陷 B：那条「登记为 AW 实质内容」的命题平凡为真 -/

/-- **平凡证法**：把 `AlgStatement` 里登记成 `def`（「不可断言」）的命题直接证出来。
    取 `S := fun _ => False` 三行即可——软版 L1 太弱，收 `False` 这种退化命题。 -/
theorem algebrizing_not_impl_relativizing_trivially :
    Algebrizing_not_impl_relativizing := by
  refine ⟨fun _ => False, ?_, ?_⟩
  · intro A p nbits m inst f h
    exact h
  · intro h
    exact h (fun _ => false)

end PvsNP
