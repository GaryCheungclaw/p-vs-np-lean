/-
  PvsNP/AlgCollapseInstance.lean  （CARD A1）

  **本卡不改变 `BarrierSummary` 的结论。** 这一条仍是**条件式**：
  `alg_collapse_world_exists` 在本文件里既没被证明、也没被否定。
  文件头把这件事逐块拆开，正文只交付「能机检的那部分」。

  ## 陈述解剖：`alg_collapse_world_exists` 的三块

  原陈述（`PvsNP/AlgBarrierConditional.lean` §8，`def` 不是定理）：

      def alg_collapse_world_exists : Prop :=
        ∃ A : List Bool → Bool, AlgCollapseWitness A ∧ OracleP A = OracleNP A

  拆成三块：

  * **块 ①：∃ 世界。** 一个 oracle `A : List Bool → Bool`。
    这一块**有实例**：任何具体 oracle 都行（如全 `false`）。

  * **块 ②：代数化算子（“落在像里”）。** `AlgCollapseWitness A`，即
    `∃ p nbits m (inst : Fact p.Prime) f, 0 < nbits ∧ A = algOracleBit p nbits m f`。
    这一块也**有实例**：本节 `alg_witness_instance` 机检出
    `AlgCollapseWitness (algOracleBit 2 2 2 andF)`。
    注意 `algOracleBit` 的像**不是**全部 oracle：它只回答
    「(点, 第 j 位)」这种编码查询，回答 = `f` 的多线性扩展在该点的第 `j` 位，
    解码失败一律 `false`。所以块 ② 是一个**真限制**，不是空话。

  * **块 ③：坍缩条件 `OracleP A = OracleNP A`。** 由于
    `OracleNP A = OracleP A ∪ OracleNPSlice A`（定义即如此），这条**等价于**

        OracleNPSlice A ⊆ OracleP A

    （`collapse_iff_slice_subset`）。对块 ② 里的具体 `A = algOracleBit …`，
    这就是一个**相对化的 `NP ⊆ P` 断言**：在该代数世界里的搜索问题要能在
    代数世界的 poly 时间内解决。**这一块没有实例**，也**没有反例**——
    本文件不证它，也不否定它。

  ## 结论形态（如实）

  * 走的是 **(A) 的“弱化版 + 解剖”**：块 ①②有真实例（机检），块 ③ =
    `missing_piece`，**未证**。因此本文件给出的最强陈述是
    `missing_piece ↔ alg_collapse_world_exists`（`missing_piece_iff`），
    把缺口收敛成一条**纯净的切片包含式**，不再夹带 `AlgCollapseWitness` 的打包。
  * 本文件**不**声称 `alg_collapse_world_exists` 成立；`BarrierSummary` 的
    「条件式（部分）」口径保持不变（未改动任何已有文件）。
  * 若将来有人证出 `missing_piece`（或证出 `¬ missing_piece`），
    那是 `AlgBarrierConditional.lean` 与 `BarrierSummary.lean` 口径需要更新的信号，
    但本卡**逐字不动**那两个文件。

  ## 数字（`≠`）

  `two_worlds_differ`：同一个代数 oracle（`p=2, nbits=2, m=2, f=AND`）在两条
  立方体点查询上分别答 `true` / `false` —— 即
  `algOracleBit … = true ≠ false = algOracleBit …`。这同时说明
  块 ② 的像里**不全是常值 oracle**（常值 oracle 下坍缩会退化成 `P = NP`）。

  零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.AlgBarrierConditional

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 块 ③ 的纯形式：坍缩 ⟺ 切片包含 -/

/-- **块 ③ 解剖**：`P^A = NP^A` 等价于「NP 切片被 `P^A` 吞掉」。
    因为 `OracleNP A` 按定义就是 `OracleP A ∪ OracleNPSlice A`。 -/
theorem collapse_iff_slice_subset (A : List Bool → Bool) :
    OracleP A = OracleNP A ↔ OracleNPSlice A ⊆ OracleP A := by
  constructor
  · intro h L hL
    have hNP : L ∈ OracleNP A := Or.inr hL
    rwa [← h] at hNP
  · intro h
    apply Set.eq_of_subset_of_subset
    · intro L hL
      exact Or.inl hL
    · intro L hL
      rcases hL with h1 | h2
      · exact h1
      · exact h h2

/-- 反向用法：只要在某个 oracle 处切片被吞，该处就是坍缩世界。 -/
theorem collapse_of_slice_subset (A : List Bool → Bool)
    (h : OracleNPSlice A ⊆ OracleP A) : OracleP A = OracleNP A :=
  (collapse_iff_slice_subset A).mpr h

/-! ## §2 缺口收敛：`alg_collapse_world_exists` ⟺ 一条纯净的切片包含式

把 §1 与 `AlgCollapseWitness` 的展开拼起来：原缺口的全部内容就是

    ∃ p nbits m f, 0 < nbits ∧ OracleNPSlice (algOracleBit p nbits m f)
                                    ⊆ OracleP (algOracleBit p nbits m f)

`AlgCollapseWitness` 的打包、`∃ A` 的世界量化，全部消掉了。 -/

/-- **主解剖定理**：`alg_collapse_world_exists` 等价于「某个正位宽代数 oracle 处
    NP 切片被 P 吞掉」。方向都能走，且不引入任何新前提。 -/
theorem alg_collapse_world_exists_iff :
    alg_collapse_world_exists ↔
      ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool),
        0 < nbits ∧
          OracleNPSlice (@algOracleBit p nbits m inst f) ⊆
            OracleP (@algOracleBit p nbits m inst f) := by
  constructor
  · rintro ⟨A, hw, h⟩
    obtain ⟨p, nbits, m, inst, f, hnb, rfl⟩ := hw
    exact ⟨p, nbits, m, inst, f, hnb, (collapse_iff_slice_subset _).mp h⟩
  · rintro ⟨p, nbits, m, inst, f, hnb, hsub⟩
    exact ⟨@algOracleBit p nbits m inst f,
      ⟨p, nbits, m, inst, f, hnb, rfl⟩,
      (collapse_iff_slice_subset _).mpr hsub⟩

/-- **缺的那一块**（`def`，不断言）：某个正位宽代数 oracle 处 NP 切片被 P 吞掉。
    它与 `alg_collapse_world_exists` **等价**（上一条定理），但形状更纯：
    只谈集合包含，不再谈「见证落在像里」的打包。 -/
def missing_piece : Prop :=
  ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool),
    0 < nbits ∧
      OracleNPSlice (@algOracleBit p nbits m inst f) ⊆
        OracleP (@algOracleBit p nbits m inst f)

/-- `missing_piece` 就是原缺口（方向已机检；本文件两边都不证）。 -/
theorem missing_piece_iff : missing_piece ↔ alg_collapse_world_exists :=
  alg_collapse_world_exists_iff.symm

/-! ## §3 块 ② 的真实例 + 具体的 `≠`

取最小的非平凡代数 oracle：`p = 2`（域 `ℤ/2`）、`nbits = 2`（2 位编码）、
`m = 2`（2 个变量）、`f = AND`。按 `algOracleBit_cube`，
在立方体点 `x` 上第 `0` 位答的是 `f x` 的 `1/0` 化。 -/

/-- 两变量合取：`f(x₀,x₁) = x₀ ∧ x₁`。 -/
def andF : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1

/-- 立方体点 `(true, true)`。 -/
def xTT : Fin 2 → Bool := fun _ => true

/-- 立方体点 `(true, false)`（第 0 坐标真、第 1 坐标假）。 -/
def xFT : Fin 2 → Bool := fun i => decide (i = 0)

/-- `ZMod p` 里 `if b then 1 else 0` 的 `val` 就是 `if b then 1 else 0`（`p` 素数）。 -/
theorem zmod_val_if (p : ℕ) [Fact p.Prime] (b : Bool) :
    ((if b then (1 : ZMod p) else 0)).val = (if b then 1 else 0) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  cases b with
  | false => simp
  | true =>
    show ((1 : ZMod p)).val = 1
    have h1 : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by norm_num
    rw [h1, ZMod.val_cast_of_lt (by omega)]

/-- 块 ② 的**真实例**：`algOracleBit 2 2 2 andF` 确实落在代数化的像里，位宽为正。 -/
theorem alg_witness_instance : AlgCollapseWitness (algOracleBit 2 2 2 andF) :=
  ⟨2, 2, 2, inferInstance, andF, by norm_num, rfl⟩

/-- 在 `(true,true)` 处第 0 位 = `true`。 -/
theorem algOracle_and_tt :
    algOracleBit 2 2 2 andF (encQuery 2 2 2 (cubePt (R := ZMod 2) xTT) 0) = true := by
  rw [algOracleBit_cube (p := 2) (nbits := 2) (m := 2) (hp := by norm_num)
    (hnb := by norm_num) (f := andF) (x := xTT) (j := 0) (hj := by norm_num)]
  rw [zmod_val_if]
  decide

/-- 在 `(true,false)` 处第 0 位 = `false`。 -/
theorem algOracle_and_ft :
    algOracleBit 2 2 2 andF (encQuery 2 2 2 (cubePt (R := ZMod 2) xFT) 0) = false := by
  rw [algOracleBit_cube (p := 2) (nbits := 2) (m := 2) (hp := by norm_num)
    (hnb := by norm_num) (f := andF) (x := xFT) (j := 0) (hj := by norm_num)]
  rw [zmod_val_if]
  decide

/-- **数字**：同一个代数 oracle 在两条查询上行为不同（`true ≠ false`）。
    这条同时排除了「像里只有常值 oracle」的退化读法。 -/
theorem two_worlds_differ :
    algOracleBit 2 2 2 andF (encQuery 2 2 2 (cubePt (R := ZMod 2) xTT) 0) ≠
      algOracleBit 2 2 2 andF (encQuery 2 2 2 (cubePt (R := ZMod 2) xFT) 0) := by
  rw [algOracle_and_tt, algOracle_and_ft]
  decide

/-! ## §4 块 ③ 为什么在这里没接上（诚实边界，`Prop` 级说明）

对具体实例 `A = algOracleBit 2 2 2 andF`，块 ③ 变成

    OracleNPSlice A ⊆ OracleP A

这是**该代数世界里的 `NP ⊆ P`**：切片里的语言由 `W ∈ P^A` 与多项式长证书
`∃ y, |y| = q(|x|), y ∈ W` 定义；要把它放进 `P^A`，就得在 `A` 的 poly 时间内
枚举 `2^{q(|x|)}` 个候选——这正是 `P` vs `NP` 在 `A` 处的相对化版本。
本库对该 `A` 既没有正例（`bgs_collapse` 的见证是 `upspaceOracle`，
**没人**证明它是某个 `algOracleBit`，见 `AlgBarrierConditional` §7 账本），
也没有反例（`bgs_separation` 只给一个**别的** oracle）。所以块 ③ 原样留给
`missing_piece`，不在本文件里假装接上。 -/

/-! ## §5 公理自检 -/

#print axioms collapse_iff_slice_subset
#print axioms collapse_of_slice_subset
#print axioms alg_collapse_world_exists_iff
#print axioms missing_piece_iff
#print axioms alg_witness_instance
#print axioms two_worlds_differ

end PvsNP
