/-
  PvsNP/AlgOracleExt.lean  （CARD A3 · 扩定义）

  **原命题仍条件式，这是扩定义版。** `BarrierSummary` / `AlgStatement` 的旧口径
  **逐字不变**；本文件只在**新定义**下给出新命题，绝不能说成「原命题已证」。
  要改旧口径必须 Gary 拍板。

  ## 为什么扩（背景，来自 A2）
  `AlgImageUpspace.upspace_not_in_image` 无条件证明了：`upspaceOracle` **不在**
  `algOracleBit` 的像里。原因很实在——`algOracleBit` 的 true 点被锁死在单一长度层
  `N = (m+1)·nbits`（`algOracle_true_imp_length`），而 `upspaceOracle` 的 true 点
  在长度上无界（`upspace_true_unbounded`）。所以 `alg_collapse_world_exists`
  按**现定义**接不上 `bgs_collapse` 的见证：不是难，是定义太窄。

  ## 本卡的新定义（与旧定义不相交使用，旧定义原封不动）
  `AlgOracleExt`：一族按**长度层**给的 oracle。第 `n` 层就是对长度恰为 `n` 的位串
  给出的任意布尔函数 `(Fin n → Bool) → Bool`；整机 oracle 由 `toOracle` 按
  `w.length` 取对应层。这是能容纳 `upspaceOracle` 的**最小形状**。

  ⚠️ 代价：这一放宽把每层的「代数性」丢了，故新像**严格大于**旧像
  （`ext_strictly_wider`）。因此「ext 版坍缩存在」**不蕴含**原
  `alg_collapse_world_exists`，只是去掉「见证落在 `algOracleBit` 像里」的
  无约束版本（`collapse_ext_iff` 逐字说明）。扩定义后能拿到的最强东西。

  ## 交付
  §1  `AlgOracleExt` / `toOracle` / `ofOracle`（旧像嵌入新像）
  §2  `upspace_in_ext`：`upspaceOracle` 在新像里（验收 1）
  §3  `Collapse` 与 `alg_collapse_world_exists_ext`：`UpspaceSliceGap → ∃ e, Collapse e`
  §4  数字：每层真值个数（`N=6` 层 64 条；旧定义只能一层），跨层 `≠`
  §5  公理自检

  零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.AlgImageUpspace
import PvsNP.AlgCollapseInstance
import PvsNP.AlgStatement

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 新定义：按长度分层的 oracle 族 -/

/-- **扩定义**：一族按长度层给的 oracle。第 `n` 层是 `(Fin n → Bool) → Bool`。
    与旧的 `algOracleBit`（单层 `N = (m+1)·nbits`）不相交使用；旧定义一字未动。 -/
structure AlgOracleExt where
  layer : (n : ℕ) → (Fin n → Bool) → Bool

namespace AlgOracleExt

/-- 整数 oracle：按 `w.length` 取对应层，层内用 `w.get` 逐位读出。 -/
def toOracle (e : AlgOracleExt) : List Bool → Bool :=
  fun w => e.layer w.length (fun i => w.get i)

/-- 把**任意**旧 oracle 铺到每一层（旧像 ⊆ 新像的嵌入）。 -/
def ofOracle (A : List Bool → Bool) : AlgOracleExt where
  layer := fun _ v => A (List.ofFn v)

/-- 嵌入是忠实的：`ofOracle A` 的整机 oracle 就是 `A` 本身。 -/
theorem ofOracle_toOracle (A : List Bool → Bool) : (ofOracle A).toOracle = A := by
  funext w
  simp [toOracle, ofOracle]

end AlgOracleExt

/-! ## §2 验收 1：`upspaceOracle` 进得来 -/

/-- **`upspaceOracle` 在新像里**（A2 说它在旧像里不存在，这里说明扩定义确实够用）。 -/
theorem upspace_in_ext : ∃ e : AlgOracleExt, e.toOracle = upspaceOracle :=
  ⟨AlgOracleExt.ofOracle upspaceOracle, AlgOracleExt.ofOracle_toOracle _⟩

/-! ## §3 验收 3：坍缩在扩定义下的版本 -/

/-- 扩定义下的坍缩：整机 oracle 处 `P = NP`。 -/
def Collapse (e : AlgOracleExt) : Prop := OracleP e.toOracle = OracleNP e.toOracle

/-- **口径定理**：扩定义下的坍缩存在性 = 无条件的「某 oracle 坍缩存在」。
    换句话说：扩定义唯一去掉的就是「见证必须落在 `algOracleBit` 像里」这一条，
    代数性不再被要求——所以它比原 `alg_collapse_world_exists` **弱**，不等价。 -/
theorem collapse_ext_iff :
    (∃ e : AlgOracleExt, Collapse e) ↔ ∃ A : List Bool → Bool, OracleP A = OracleNP A := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.toOracle, he⟩
  · rintro ⟨A, hA⟩
    exact ⟨AlgOracleExt.ofOracle A, by
      rw [Collapse, AlgOracleExt.ofOracle_toOracle]; exact hA⟩

/-- **塌缩版（扩定义后）**：沿用与旧口径**同一个**前提 `UpspaceSliceGap`
    （`bgs_collapse` 的入口），在新定义下拿到坍缩见证 `e`。
    注意：前提没变、结论说的是新定义；原命题的口径不受影响。 -/
theorem alg_collapse_world_exists_ext (hSlice : UpspaceSliceGap) :
    ∃ e : AlgOracleExt, Collapse e := by
  obtain ⟨A, hA⟩ := bgs_collapse hSlice
  exact ⟨AlgOracleExt.ofOracle A, by
    rw [Collapse, AlgOracleExt.ofOracle_toOracle]; exact hA⟩

/-- 更直接的版本：若 `upspaceOracle` 本身坍缩，则**见证的整机 oracle 就是它**。
    这是扩定义带来的新东西：旧定义下这个见证根本不存在（A2）。 -/
theorem collapse_witness_upspace
    (h : OracleP upspaceOracle = OracleNP upspaceOracle) :
    ∃ e : AlgOracleExt, e.toOracle = upspaceOracle ∧ Collapse e :=
  ⟨AlgOracleExt.ofOracle upspaceOracle, AlgOracleExt.ofOracle_toOracle _,
    by rw [Collapse, AlgOracleExt.ofOracle_toOracle]; exact h⟩

/-! ## §4 数字与 `≠`

第 `n` 层的真值个数：对该层全部 `2^n` 个布尔向量数 `true`。 -/

/-- 第 `n` 层上取 `true` 的布尔向量个数。 -/
def layerTrueCount (e : AlgOracleExt) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin n → Bool => e.layer n v)).card

/-- 每层至多 `2^n` 条真值（层的大小）。 -/
theorem layerTrueCount_le (e : AlgOracleExt) (n : ℕ) : layerTrueCount e n ≤ 2 ^ n := by
  unfold layerTrueCount
  calc (Finset.univ.filter (fun v : Fin n → Bool => e.layer n v)).card
      ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = Fintype.card (Fin n → Bool) := rfl
    _ = 2 ^ n := by simp

/-- 演示用的可计算 oracle：只在第 `6` 层全取 `true`，其余层全 `false`。 -/
def demoExt : AlgOracleExt where
  layer := fun n _ => decide (n = 6)

/-- `N = 6` 那层：`2^6 = 64` 条全真。 -/
theorem demo_layer6_count : layerTrueCount demoExt 6 = 64 := by decide

/-- 第 `5` 层：0 条（层内全 `false`）。 -/
theorem demo_layer5_count : layerTrueCount demoExt 5 = 0 := by decide

#eval layerTrueCount demoExt 6   -- 64
#eval layerTrueCount demoExt 5   -- 0
#eval layerTrueCount demoExt 0   -- 0

/-! ### `≠` 1：旧定义只能一层，新定义可以跨层（扩了的硬证据） -/

/-- 旧定义：任何两条 true 点的长度相同（单一层）。 -/
theorem old_single_layer (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) {w₁ w₂ : List Bool}
    (h₁ : algOracleBit p nbits m f w₁ = true)
    (h₂ : algOracleBit p nbits m f w₂ = true) : w₁.length = w₂.length := by
  rw [algOracle_true_imp_length p nbits m f h₁, algOracle_true_imp_length p nbits m f h₂]

/-- 新定义：存在一个 oracle，两个**不同长度**的点上都取 `true`（跨层）。 -/
theorem ext_two_layers : ∃ e : AlgOracleExt, ∃ w₁ w₂ : List Bool,
    w₁.length ≠ w₂.length ∧ e.toOracle w₁ = true ∧ e.toOracle w₂ = true := by
  classical
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective acceptAllD1
  refine ⟨AlgOracleExt.ofOracle upspaceOracle, tagEncode i (List.replicate 3 false),
    tagEncode i (List.replicate 4 false), by simp [tagEncode], ?_, ?_⟩
  · rw [AlgOracleExt.ofOracle_toOracle]
    exact (upspaceOracle_tag_iff i _).2 (by rw [hi]; exact acceptAllD1_accepts _)
  · rw [AlgOracleExt.ofOracle_toOracle]
    exact (upspaceOracle_tag_iff i _).2 (by rw [hi]; exact acceptAllD1_accepts _)

/-- **`≠` 2（像严格变大）**：有一个新 oracle **不是**任何旧 `algOracleBit`
    （由 A2 的 `upspace_not_witness` 直接搬到新定义）。 -/
theorem ext_strictly_wider : ∃ e : AlgOracleExt, ¬ AlgCollapseWitness e.toOracle :=
  ⟨AlgOracleExt.ofOracle upspaceOracle,
    by rw [AlgOracleExt.ofOracle_toOracle]; exact upspace_not_witness⟩

/-- **`≠` 3（计数具体值）**：`64 ≠ 0`，同一 oracle 的不同层真值个数不同。 -/
theorem demo_layers_differ : layerTrueCount demoExt 6 ≠ layerTrueCount demoExt 5 := by
  rw [demo_layer6_count, demo_layer5_count]
  decide

/-! ## §5 公理自检 -/

#print axioms AlgOracleExt.ofOracle_toOracle
#print axioms upspace_in_ext
#print axioms collapse_ext_iff
#print axioms alg_collapse_world_exists_ext
#print axioms collapse_witness_upspace
#print axioms layerTrueCount_le
#print axioms demo_layer6_count
#print axioms demo_layer5_count
#print axioms old_single_layer
#print axioms ext_two_layers
#print axioms ext_strictly_wider
#print axioms demo_layers_differ

end PvsNP
