/-
  PvsNP/AlgCollapseWorld.lean  （CARD A44 — 代数坍缩世界：试 `alg_collapse_world_exists`）

  ## 口径（先说结论，别被标题骗）
  **本卡没有证成 `alg_collapse_world_exists`，也没有证否它。** 走的是卡片允许的
  **第三条路（条件降到更弱一层）+ 机器可检验的结构性障碍**。具体交付：

  * §1 **像的形状（判定引理）**：`algOracleBit p nbits m f` 的像有一个铁一样的
    形状约束 —— **只在唯一一个长度上可能答 `true`**：
    `w.length ≠ (m+1)*nbits ⟹ A w = false`（`algOracleBit_eq_false_of_length_ne`）。
    由此：像里每个 oracle 都**在空串上答 `false`**（`algCollapseWitness_nil_false`），
    且**所有真输入等长**（`algCollapseWitness_single_length`）。这就是像的判定条件
    （必要，不充分）：`A` 在空串为真、或在两个不同长度上为真 ⇒ `A` **不在像里**
    （`not_algCollapseWitness_of_nil_true` / `..._of_true_two_lengths`）。
    这两个条件是**机器可检验的反例装置**：任何「把 BGS 见证塞进像里」的尝试，
    都必须先把见证压成单长度、且空串为假。

  * §2 **像里最简单的成员是空 oracle**：`algOracleBit 2 1 1 (fun _ => false)` 逐点等于
    `fun _ => false`（`emptyOracle_eq_alg`），所以 `AlgCollapseWitness emptyOracle`
    **无条件成立**。也就是说 `alg_collapse_world_exists` 的候选见证里有一个写明的：
    「空 oracle 塌缩」。像里还有个为真点（`trueOracle`），两者在同一查询上
    `true ≠ false` —— 这说明像不是常值退化（数字 `≠`）。

  * §3 **缺口降一层（本卡主定理）**：定义
    `ImageOracleNeutral A := OracleP A = P ∧ OracleNP A = NP`（「A 对 P/NP 完全中立」）。
    则 **`OracleP A = OracleNP A ↔ P = NP`**（`neutral_collapse_iff_P_eq_NP`，集合级重写）。
    因此
      - 在某个中立的代数见证处塌缩 **⟺** `P = NP`（`..._iff_P_eq_NP_of_neutral`），
        即：**这个缺口不是技术缺口，它逐字等于 P = NP**；
      - 反过来 `P = NP` ⇒ 空 oracle（代数见证）塌缩 ⇒ `¬ Algebrizing sepStatement`
        （`barrier_of_empty_oracle_collapse_of_P_eq_NP`）。
    这就是「条件降到更弱一层」的准确含义：不再要求「∃ 某个塌缩的代数世界」，
    只要「空 oracle 塌缩」这一条**单实例**命题（`emptyOracleCollapse`），
    并给出它与 P = NP 的等价链条（在中立性前提下）。

  * §4 **诚实登记**：中立性 `ImageOracleNeutral` 本身**没证**。它拆成两半：
    ① `OracleP A ⊆ P`（oracle 模拟：查询可多项式时间算 ⇒ 模拟器可消去查询），
    ② `OracleNP A ⊆ NP`（切片验证者 ⇒ NP 验证者；这里卡在 `NPViaVerifier` 用
    `pair x y` 的配对解码机上）。这两条正好是本仓库已登记的两个老缺口
    （`PvsNP/OraclePInSpace.lean` 的 `OraclePSimObligation` 一族、
    `PvsNP/Complexity.lean` 里「配对解码 TM 待建」那条注释）。所以第三道屏障的
    缺口**不是代数化特有的**，它归约到两条既有的模拟/配对缺口；本文件不假装接上。

  零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/
import PvsNP.AlgCollapseInstance

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 像的形状：单长度支撑

`decQuery` 先卡长度：长度不是 `(m+1)*nbits` 一律 `none`，而 `algOracleBit` 对 `none`
答 `false`。于是像里的 oracle **只在一个长度上可能为真**。 -/

/-- 长度不对 ⇒ 解码失败。 -/
theorem decQuery_eq_none_of_length_ne {p nbits m : ℕ} {w : List Bool}
    (h : w.length ≠ (m+1)*nbits) : decQuery p nbits m w = none := by
  simp [decQuery, h]

/-- **像的长度刚性**：长度不是 `(m+1)*nbits`，答案钉死 `false`。 -/
theorem algOracleBit_eq_false_of_length_ne {p nbits m : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) {w : List Bool} (h : w.length ≠ (m+1)*nbits) :
    algOracleBit p nbits m f w = false := by
  unfold algOracleBit
  rw [decQuery_eq_none_of_length_ne h]

/-- 正位宽时，像里的 oracle 在**空串**上答 `false`（因为 `(m+1)*nbits > 0`）。 -/
theorem algOracleBit_nil_eq_false {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) : algOracleBit p nbits m f [] = false := by
  apply algOracleBit_eq_false_of_length_ne
  have hp : 0 < (m + 1) * nbits := Nat.mul_pos (Nat.succ_pos m) hnb
  simpa using hp.ne'

/-- **像的判定（必要条件的正面写法）**：`true` 只能出现在唯一长度 `(m+1)*nbits` 上。 -/
theorem algOracleBit_true_length {p nbits m : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) {w : List Bool}
    (h : algOracleBit p nbits m f w = true) : w.length = (m+1)*nbits := by
  by_contra hne
  rw [algOracleBit_eq_false_of_length_ne f hne] at h
  exact Bool.false_ne_true h

/-- **像里所有真输入等长**（单长度支撑）。 -/
theorem algOracleBit_true_same_length {p nbits m : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) {u v : List Bool}
    (hu : algOracleBit p nbits m f u = true) (hv : algOracleBit p nbits m f v = true) :
    u.length = v.length := by
  rw [algOracleBit_true_length f hu, algOracleBit_true_length f hv]

/-! ## §2 判定引理搬到 `AlgCollapseWitness` 上

见证就是「某个 `algOracleBit …`」，所以 §1 的形状约束直接变成对见证的**必要检验**。 -/

/-- **见证在空串上必答 `false`**。 -/
theorem algCollapseWitness_nil_false {A : List Bool → Bool} (h : AlgCollapseWitness A) :
    A [] = false := by
  obtain ⟨p, nbits, m, inst, f, hnb, rfl⟩ := h
  exact @algOracleBit_nil_eq_false p nbits m inst hnb f

/-- **见证的真输入全等长**（单长度支撑，`#check` 级接口）。 -/
theorem algCollapseWitness_single_length {A : List Bool → Bool} (h : AlgCollapseWitness A)
    {u v : List Bool} (hu : A u = true) (hv : A v = true) : u.length = v.length := by
  obtain ⟨p, nbits, m, inst, f, hnb, rfl⟩ := h
  exact @algOracleBit_true_same_length p nbits m inst f u v hu hv

/-- **反例装置 ①**：在空串上为真的 oracle **不在像里**。
    （任何「空串必须为真」的候选见证，一进来就被这条挡掉。） -/
theorem not_algCollapseWitness_of_nil_true {A : List Bool → Bool} (h : A [] = true) :
    ¬ AlgCollapseWitness A := by
  intro hw
  have hf := algCollapseWitness_nil_false hw
  rw [hf] at h
  exact Bool.false_ne_true h

/-- **反例装置 ②**：在两个不同长度上都为真的 oracle **不在像里**。
    这就是「位宽填充 / 分块重编码 / 直和」都会撞上的墙：像只容得下一个长度，
    任何把支撑摊到多个长度的改造都出像。 -/
theorem not_algCollapseWitness_of_true_two_lengths {A : List Bool → Bool} {u v : List Bool}
    (hu : A u = true) (hv : A v = true) (hlen : u.length ≠ v.length) :
    ¬ AlgCollapseWitness A := by
  intro hw
  exact hlen (algCollapseWitness_single_length hw hu hv)

/-! ### 两个具体的「出像」实例（都可机检） -/

/-- 只在空串为真。 -/
def nilOnlyOracle : List Bool → Bool := fun w => decide (w = [])

theorem nilOnlyOracle_nil : nilOnlyOracle [] = true := by decide

/-- 空串为真 ⇒ 不是见证。 -/
theorem nilOnlyOracle_not_witness : ¬ AlgCollapseWitness nilOnlyOracle :=
  not_algCollapseWitness_of_nil_true nilOnlyOracle_nil

/-- 在长度 `0` 与 `1` 上都为真。 -/
def shortLengthOracle : List Bool → Bool :=
  fun w => decide (w.length = 0) || decide (w.length = 1)

theorem shortLengthOracle_nil : shortLengthOracle [] = true := by decide

theorem shortLengthOracle_one : shortLengthOracle [true] = true := by decide

/-- 跨两个长度为真 ⇒ 不是见证。 -/
theorem shortLengthOracle_not_witness : ¬ AlgCollapseWitness shortLengthOracle :=
  not_algCollapseWitness_of_true_two_lengths shortLengthOracle_nil shortLengthOracle_one
    (by decide)

/-! ## §3 像里最简单的见证：空 oracle

`p = 2, nbits = 1, m = 1, f ≡ false`：低次扩展是零多项式，于是像里那个成员逐点
为 `false` —— 与「全空 oracle」**逐字相等**。因此 `AlgCollapseWitness` 至少有一个
写明的实例，`alg_collapse_world_exists` 的 ∃ 因此可以收敛到「空 oracle 塌缩」。 -/

/-- 布尔函数恒假时，其低次扩展是零多项式。 -/
theorem extPoly_false_eq_zero {p : ℕ} [Fact p.Prime] {m : ℕ} :
    extPoly (m := m) (ZMod p) (fun _ : Fin m → Bool => false) = 0 :=
  eq_zero_of_multilinear_of_cube_zero (R := ZMod p) m _
    (extPoly_multilinear (ZMod p) (fun _ : Fin m → Bool => false))
    (fun x => by rw [extPoly_eval_cube]; simp)

/-- 低次扩展为零 ⇒ 该 oracle 逐点为 `false`。 -/
theorem algOracleBit_eq_false_of_extPoly_eq_zero {p nbits m : ℕ} [Fact p.Prime]
    {f : (Fin m → Bool) → Bool} (h : extPoly (m := m) (ZMod p) f = 0) (w : List Bool) :
    algOracleBit p nbits m f w = false := by
  unfold algOracleBit
  cases hq : decQuery p nbits m w with
  | none => rfl
  | some xj =>
      obtain ⟨x, j⟩ := xj
      rw [h]
      simp

/-- 空 oracle。 -/
def emptyOracle : List Bool → Bool := fun _ => false

/-- **像里的空 oracle**：`algOracleBit 2 1 1 (f ≡ false)` 就是 `fun _ => false`。 -/
theorem emptyOracle_eq_alg :
    emptyOracle = @algOracleBit 2 1 1 inferInstance (fun _ : Fin 1 → Bool => false) := by
  funext w
  show false = @algOracleBit 2 1 1 inferInstance (fun _ : Fin 1 → Bool => false) w
  exact (@algOracleBit_eq_false_of_extPoly_eq_zero 2 1 1 inferInstance _
    (extPoly_false_eq_zero (p := 2) (m := 1)) w).symm

/-- **无条件**：空 oracle 是一个合法的代数坍缩见证。 -/
theorem emptyOracle_is_witness : AlgCollapseWitness emptyOracle :=
  ⟨2, 1, 1, inferInstance, (fun _ : Fin 1 → Bool => false), by norm_num, emptyOracle_eq_alg⟩

/-- 把 ∃ 收敛到单实例：`alg_collapse_world_exists` 由「空 oracle 塌缩」蕴含。 -/
theorem alg_collapse_world_exists_of_emptyOracle
    (h : OracleP emptyOracle = OracleNP emptyOracle) : alg_collapse_world_exists :=
  ⟨emptyOracle, emptyOracle_is_witness, h⟩

/-! ## §4 缺口降一层：中立见证处塌缩 ⟺ `P = NP`

「A 对 P/NP 完全中立」= `P^A = P` 且 `NP^A = NP`。这是像里 oracle 的**合理**性质
（像里每个 oracle 都由有限数据决定，查询答案可多项式时间算出——见 §5 的缺口登记），
但本文件**不证**它。它的作用是：把「代数坍缩世界存在」这条缺口**逐字**化成 `P = NP`。 -/

/-- 中立性：oracle 不改变 P / NP。 -/
def ImageOracleNeutral (A : List Bool → Bool) : Prop := OracleP A = P ∧ OracleNP A = NP

/-- **主定理（集合级重写）**：中立见证处，塌缩就是 `P = NP`。 -/
theorem neutral_collapse_iff_P_eq_NP {A : List Bool → Bool} (h : ImageOracleNeutral A) :
    (OracleP A = OracleNP A ↔ P = NP) := by
  obtain ⟨hP, hN⟩ := h
  rw [hP, hN]

/-- 缺口的精确重量：在中立代数见证处证出塌缩，就等于证出 `P = NP`。 -/
theorem neutral_witness_collapse_gives_P_eq_NP {A : List Bool → Bool}
    (h : ImageOracleNeutral A) (hc : OracleP A = OracleNP A) : P = NP :=
  (neutral_collapse_iff_P_eq_NP h).1 hc

/-- 在中立性前提下，`alg_collapse_world_exists` **等价于** `P = NP`。
    这正是「把条件降到更弱一层」的机器可检验形态：不是技术缺口，就是原问题。 -/
theorem alg_collapse_world_exists_iff_P_eq_NP_of_neutral
    (hneutral : ∀ A : List Bool → Bool, AlgCollapseWitness A → ImageOracleNeutral A) :
    alg_collapse_world_exists ↔ P = NP := by
  constructor
  · rintro ⟨A, hw, hc⟩
    exact (neutral_collapse_iff_P_eq_NP (hneutral A hw)).1 hc
  · intro hP
    exact ⟨emptyOracle, emptyOracle_is_witness,
      (neutral_collapse_iff_P_eq_NP (hneutral emptyOracle emptyOracle_is_witness)).2 hP⟩

/-! ### 单实例收敛：把 ∃ 钉成一个写明的 oracle

`alg_collapse_world_exists` 是 ∃-形状（任意参数）。像里已经有写明的成员（空 oracle），
所以整个 ∃ **蕴含于**下面这条单实例命题。注意方向：作为命题它**更强**（更容易被证否），
它的价值是把目标从「在无穷多个参数里撞」收敛成一条可机检、可攻击的单点断言。
真正「把假设降一层」的是下面 §4.3 的 `AlgebrizingOn`。 -/

/-- 单实例条件：写明的空 oracle 塌缩。 -/
def emptyOracleCollapse : Prop := OracleP emptyOracle = OracleNP emptyOracle

/-- 单实例 ⇒ 原缺口（无条件）。 -/
theorem alg_collapse_world_exists_of_emptyOracleCollapse (h : emptyOracleCollapse) :
    alg_collapse_world_exists :=
  alg_collapse_world_exists_of_emptyOracle h

/-- 单实例塌缩 ⇒ 无条件地得到 `¬ Algebrizing sepStatement`（引用屏障主定理）。 -/
theorem barrier_of_emptyOracleCollapse (h : emptyOracleCollapse) :
    ¬ Algebrizing sepStatement :=
  algebrization_barrier_of_collapse_world emptyOracle emptyOracle_is_witness h

/-- 中立性下，∃-形状与原缺口**等价于**单实例条件：整条缺口塌成一句话。
    （等价性说明：中立性下「某个见证塌缩」⟺ `P = NP` ⟺ 空 oracle 塌缩。 -/
theorem emptyOracleCollapse_iff_of_neutral
    (hneutral : ∀ A : List Bool → Bool, AlgCollapseWitness A → ImageOracleNeutral A) :
    alg_collapse_world_exists ↔ emptyOracleCollapse := by
  constructor
  · intro hW
    have hP : P = NP := (alg_collapse_world_exists_iff_P_eq_NP_of_neutral hneutral).1 hW
    exact (neutral_collapse_iff_P_eq_NP (hneutral emptyOracle emptyOracle_is_witness)).2 hP
  · exact alg_collapse_world_exists_of_emptyOracleCollapse

/-- **`P = NP` ⇒ 屏障成立**（经由空 oracle）：`P = NP` 时中立代数见证塌缩，
    逆否引擎立刻给出 `¬ Algebrizing sepStatement`。这条把「代数量」与 `P = NP`
    的方向钉死（另一方向见 `neutral_witness_collapse_gives_P_eq_NP`）。 -/
theorem barrier_of_P_eq_NP (hneutral : ∀ A : List Bool → Bool, AlgCollapseWitness A →
    ImageOracleNeutral A) (hP : P = NP) : ¬ Algebrizing sepStatement :=
  barrier_of_emptyOracleCollapse
    ((neutral_collapse_iff_P_eq_NP (hneutral emptyOracle emptyOracle_is_witness)).2 hP)

/-! ### 4.3 真正的「条件降一层」：只要对**一个**代数 oracle 要求代数化

`Algebrizing S` 要求把 `S` 搬到**任意**代数 oracle。这里给出弱版：只对落在子族 `F`
里的代数 oracle 要求搬运。`F` 加在前提里 ⇒ 假设**更弱**（`Algebrizing S →
AlgebrizingOn F S`，§2 那台逆否引擎照样转）。取 `F := {空 oracle}`，屏障仍然成立 ——
这就是「第三道屏障不需要完整代数化，只要对空 oracle 这一点代数化」。 -/

/-- **子族版代数化（弱于 `Algebrizing`：多了一个 `F` 前提）**。 -/
def AlgebrizingOn (F : (List Bool → Bool) → Prop) (S : OracleStatement) : Prop :=
  ∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool),
    F (algOracleBit p nbits m f) → S A → S (algOracleBit p nbits m f)

/-- 完整的代数化 ⇒ 任意子族上的代数化（假设只变弱）。 -/
theorem Algebrizing.algebrizingOn {S : OracleStatement} (h : Algebrizing S)
    (F : (List Bool → Bool) → Prop) : AlgebrizingOn F S :=
  fun A p nbits m _ f _ hS => h A p nbits m f hS

/-- **条件降一层后的屏障**：只要「相对空 oracle 代数化」+「空 oracle 塌缩」就矛盾。
    对比 `algebrization_barrier_of_one_alg_world`：那里假设完整 `Algebrizing`（∀ 代数
    oracle）；这里只假设 `AlgebrizingOn {空 oracle}` —— **严格更弱的假设**，结论不变。 -/
theorem barrier_of_algebrizingOn_emptyOracle
    (hAlg : AlgebrizingOn (fun A => A = emptyOracle) sepStatement)
    (hc : emptyOracleCollapse) : False := by
  obtain ⟨B, hB⟩ := bgs_separation
  have hS : sepStatement (algOracleBit 2 1 1 (fun _ : Fin 1 → Bool => false)) :=
    hAlg B 2 1 1 (fun _ : Fin 1 → Bool => false) emptyOracle_eq_alg.symm hB
  exact hS (emptyOracle_eq_alg ▸ hc)

/-- 同一件事的「屏障形状」：弱代数化 + 空 oracle 塌缩 ⇒ 不存在完整代数化证明。 -/
theorem not_algebrizing_of_algebrizingOn_emptyOracle
    (hAlg : AlgebrizingOn (fun A => A = emptyOracle) sepStatement)
    (hc : emptyOracleCollapse) : ¬ Algebrizing sepStatement :=
  fun h => barrier_of_algebrizingOn_emptyOracle hAlg hc

/-! ## §5 数字（`≠`）与诚实边界 -/

/-- 像里还有为真的成员：`f ≡ true` 在立方体点上第 `0` 位答 `true`。 -/
theorem trueOracle_true_at_query :
    algOracleBit 2 1 1 (fun _ => true)
        (encQuery 2 1 1 (cubePt (R := ZMod 2) (fun _ => true)) 0) = true := by
  rw [algOracleBit_cube (p := 2) (nbits := 1) (m := 1) (hp := by norm_num)
    (hnb := by norm_num) (f := fun _ => true) (x := fun _ => true) (j := 0) (hj := by norm_num)]
  rw [zmod_val_if]
  decide

/-- **`≠`（语义）**：同一个查询上，像里两个成员分别答 `true` / `false`。
    所以像**不是**常值退化（常值 oracle 下塌缩会掉进 `P = NP` 的坑）。 -/
theorem image_members_differ :
    algOracleBit 2 1 1 (fun _ => true)
        (encQuery 2 1 1 (cubePt (R := ZMod 2) (fun _ => true)) 0) ≠
      emptyOracle (encQuery 2 1 1 (cubePt (R := ZMod 2) (fun _ => true)) 0) := by
  rw [trueOracle_true_at_query]
  simp [emptyOracle]

/-- **`≠`（长度）**：两组参数的单长度支撑不同：`2 ≠ 6`。 -/
theorem single_length_supports_differ : (1 + 1) * 1 ≠ (2 + 1) * 2 := by decide

/-- **缺的那一层（`def`，不断言）**：像里所有 oracle 都对 P / NP 中立。
    本文件**不证**它、也**不否定**它；§4 已机检它 ⇔ `alg_collapse_world_exists ↔ P = NP`。
    它的两半分别对应仓库两个既有缺口：
    `OracleP A ⊆ P`（oracle 模拟 / `OraclePSimObligation`）与
    `OracleNPSlice A ⊆ NP`（切片验证者 → NP 验证者，卡在配对解码机）。 -/
def ImageNeutralityConjecture : Prop :=
  ∀ A : List Bool → Bool, AlgCollapseWitness A → ImageOracleNeutral A

/-- 缺口的「官方重量」：`ImageNeutralityConjecture` 下，`alg_collapse_world_exists`
    既不多也不少，正好是 `P = NP`。 -/
theorem gap_weighs_exactly_P_eq_NP (h : ImageNeutralityConjecture) :
    alg_collapse_world_exists ↔ P = NP :=
  alg_collapse_world_exists_iff_P_eq_NP_of_neutral h

/-! ## §6 公理自检 -/

#print axioms decQuery_eq_none_of_length_ne
#print axioms algOracleBit_eq_false_of_length_ne
#print axioms algOracleBit_nil_eq_false
#print axioms algOracleBit_true_length
#print axioms algOracleBit_true_same_length
#print axioms algCollapseWitness_nil_false
#print axioms algCollapseWitness_single_length
#print axioms not_algCollapseWitness_of_nil_true
#print axioms not_algCollapseWitness_of_true_two_lengths
#print axioms nilOnlyOracle_not_witness
#print axioms shortLengthOracle_not_witness
#print axioms extPoly_false_eq_zero
#print axioms algOracleBit_eq_false_of_extPoly_eq_zero
#print axioms emptyOracle_eq_alg
#print axioms emptyOracle_is_witness
#print axioms alg_collapse_world_exists_of_emptyOracle
#print axioms neutral_collapse_iff_P_eq_NP
#print axioms neutral_witness_collapse_gives_P_eq_NP
#print axioms alg_collapse_world_exists_iff_P_eq_NP_of_neutral
#print axioms alg_collapse_world_exists_of_emptyOracleCollapse
#print axioms barrier_of_emptyOracleCollapse
#print axioms emptyOracleCollapse_iff_of_neutral
#print axioms barrier_of_P_eq_NP
#print axioms Algebrizing.algebrizingOn
#print axioms barrier_of_algebrizingOn_emptyOracle
#print axioms not_algebrizing_of_algebrizingOn_emptyOracle
#print axioms trueOracle_true_at_query
#print axioms image_members_differ
#print axioms single_length_supports_differ
#print axioms gap_weighs_exactly_P_eq_NP

end PvsNP
