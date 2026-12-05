/-
  PvsNP/PackingBridge.lean — 「cap3 ≤ 3 重半径 1 填充」包含关系的机检版

  ## 文献口径（逐字见 `paper/definition_align.md` §1）

  Krotov–Potapov, IEEE Trans. Inform. Theory 67(6):3585–3598, 2021：
  **λ 重 r-填充**是 **多重集** C，使 H(n,q) 的**每个**顶点 x 的闭球 B_r(x) 里
  C 的元素（**计重数**）不超过 λ；`P_λ^q(n,r)` 是它的最大基数。

  ⚠️ 口径提醒：「任意两点汉明距离 ≥ 3」是 **λ = 1**（普通 1 重）填充的等价刻画；
  λ = 3 **不是**这个条件 —— 3 重填充允许一个半径 1 球里最多 3 个点，
  两点距离可以是 1 或 2。我们的对象对上的是 **λ = 3 的球负载口径**（`Packing3`），
  不是最小距离 ≥ 3（那是更强的 `Packing1`，本文件不用）。
  另外文献用多重集，我们只对**集合**陈述：投影像是集合，且我们只走上界方向，
  集合（重数 1）填充类是多重集填充类的子类，上界照样继承。

  ## 主结论（全部机检，零 sorry / 零新 axiom）

  `Definable3N n A`（宽 ≤3 CNF 可定义）＋ `A ⊆ OddSetN n`（全奇重量）
  ⇒ `Packing3 (n−1) (proj '' A)`，其中 `projN x = x / 2` 去掉第 0 坐标
  （Q_n → Q_{n−1}，与文献的索引平移 n' = n−1 对齐）。

  证明路线：
  1. 每个 `z < 2^{n-1}` 有唯一偶重量提升 `u = liftEven n z = (z, w(z) mod 2)` ∈ Q_n；
  2. `A` 全奇 ⇒ `u ∉ A` ⇒ `nbN n A u ≤ 3`（`PigeonholeN.nbN_le_three`，已机检）；
  3. 关键双射：`flipN u i ∈ A`（i = 0,…,n−1）与 `B_1(z) ∩ proj(A)` 一一对应
     （i = 0 ↦ z；i ≥ 1 ↦ z ⊕ e_{i−1}），故 `B_1(z)` 的负载**恰等于** `nbN n A u`。

  于是 `cap3(n) ≤ P_3^2(n−1,1)` 的「包含关系」那一半在 Lean 里闭合。
  最后一条定理 `card_le_of_packing_bound` 把它包成接口：**要接文献的数值界
  （Krotov–Potapov Thm 4/5，λ=3）仍差一条外部信条**——「任意 3 重半径 1 填充的
  基数 ≤ M」这件事本身没有形式化在本仓库里。本文件不引入任何 axiom。
-/
import Mathlib.Tactic
import PvsNP.PigeonholeN
import PvsNP.Width3Capacity7Witness

namespace PvsNP.PackingBridge

open Finset
open PvsNP.EvenCovered
open PvsNP.PigeonholeN

set_option linter.unusedVariables false
set_option maxRecDepth 10000

/-! ## §1 定义：投影、闭球、3 重半径 1 填充 -/

/-- 投影 `Q_n → Q_{n−1}`：去掉第 0 坐标（最低位），`x ↦ x / 2`。 -/
def projN (x : Nat) : Nat := x / 2

/-- `Q_k` 中以 `z` 为心、半径 1 的**闭球**：`{z} ∪ {z ⊕ e_j : j < k}`。
    （Hamming 图上距离 ≤ 1 的全部顶点；中心计 0 距离。） -/
def ballN (k z : Nat) : Finset Nat :=
  insert z ((Finset.range k).image (fun j => flipN z j))

/-- **3 重半径 1 填充**（文献 Krotov–Potapov 的 λ=3, r=1，集合情形）。

    定义（按文献口径，勿写成「距离 ≥ 3」）：对 `Q_k` 的**每个**顶点 `z`，
    闭球 `B_1(z)` 内 `B` 的点数 ≤ 3。 -/
def Packing3 (k : Nat) (B : Finset Nat) : Prop :=
  ∀ z, z < 2 ^ k → (B ∩ ballN k z).card ≤ 3

theorem mem_ballN_self {k z : Nat} : z ∈ ballN k z := by
  simp [ballN]

theorem mem_ballN_flip {k z j : Nat} (hj : j < k) : flipN z j ∈ ballN k z := by
  simp only [ballN, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  exact Or.inr ⟨j, hj, rfl⟩

/-! ## §2 位运算与重量的小引理 -/

/-- 第 `i+1` 位就是 `x/2` 的第 `i` 位。 -/
theorem bitN_succ (a i : Nat) : bitN a (i + 1) = bitN (a / 2) i := by
  unfold bitN
  rw [show 2 ^ (i + 1) = 2 * 2 ^ i from by rw [Nat.pow_succ']]
  rw [← Nat.div_div_eq_div_mul]

/-- 重量按最低位劈开：`w_n(a) = a₀ + w_{n−1}(a/2)`。 -/
theorem weightN_succ (n a : Nat) :
    weightN (n + 1) a = bitN a 0 + weightN n (a / 2) := by
  unfold weightN
  rw [Finset.sum_range_succ']
  rw [Nat.add_comm]
  exact congrArg (fun t => bitN a 0 + t)
    (Finset.sum_congr rfl (fun i _ => bitN_succ a i))

/-- `(2z + b)` 的第 0 位就是 `b`（`b ≤ 1`）。 -/
theorem bitN_two_mul_add_zero {b z : Nat} (hb : b ≤ 1) :
    bitN (2 * z + b) 0 = b := by
  unfold bitN
  rw [pow_zero, Nat.div_one]
  have h2 : 2 * z + b = b + z * 2 := by omega
  rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- `(x ⊕ 1) / 2 = x / 2`（翻最低位不改变商）。 -/
theorem xor_one_div_two (x : Nat) : (x ^^^ 1) / 2 = x / 2 := by
  rw [Nat.xor_div_two]
  rw [show (1 : Nat) / 2 = 0 from by norm_num]
  exact Nat.xor_zero (x / 2)

/-- `2^i / 2 = 2^{i−1}`（i ≥ 1）。 -/
theorem pow_two_div_two {i : Nat} (hi : 1 ≤ i) : 2 ^ i / 2 = 2 ^ (i - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [show m + 1 - 1 = m from by omega]
  rw [Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]

/-- `(x ⊕ 2^i) / 2 = (x/2) ⊕ 2^{i−1}`（i ≥ 1）。 -/
theorem xor_pow_div_two {x i : Nat} (hi : 1 ≤ i) :
    (x ^^^ 2 ^ i) / 2 = (x / 2) ^^^ 2 ^ (i - 1) := by
  rw [Nat.xor_div_two, pow_two_div_two hi]

/-! ## §3 提升映射 `liftOdd / liftEven`

    对 `z ∈ Q_{n−1}`，`liftOdd n z = (z, 1 − w(z) mod 2)` 是 Q_n 中投影为 z 的
    **唯一奇重量点**；`liftEven n z = flipN (liftOdd n z) 0 = (z, w(z) mod 2)`
    是**唯一偶重量点**。 -/

/-- `(z, 1 − w(z) mod 2)`：投影为 `z` 的奇重量点。 -/
def liftOdd (n z : Nat) : Nat := 2 * z + (1 - weightN (n - 1) z % 2)

/-- `(z, w(z) mod 2)`：投影为 `z` 的偶重量点。 -/
def liftEven (n z : Nat) : Nat := flipN (liftOdd n z) 0

theorem liftOdd_div_two (n z : Nat) : liftOdd n z / 2 = z := by
  unfold liftOdd
  have hb : 1 - weightN (n - 1) z % 2 ≤ 1 := Nat.sub_le _ _
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem liftEven_div_two (n z : Nat) : liftEven n z / 2 = z := by
  unfold liftEven flipN
  rw [pow_zero, xor_one_div_two, liftOdd_div_two]

theorem liftOdd_lt {n z : Nat} (hn : 1 ≤ n) (hz : z < 2 ^ (n - 1)) :
    liftOdd n z < 2 ^ n := by
  have hP : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h : n = (n - 1) + 1 := by omega
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (fun k => 2 ^ k) h
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
      _ = 2 * 2 ^ (n - 1) := Nat.mul_comm _ _
  rw [hP]
  unfold liftOdd
  have hb : 1 - weightN (n - 1) z % 2 ≤ 1 := Nat.sub_le _ _
  omega

theorem liftEven_lt {n z : Nat} (hn : 1 ≤ n) (hz : z < 2 ^ (n - 1)) :
    liftEven n z < 2 ^ n := by
  unfold liftEven
  exact flipN_lt_pow (liftOdd_lt hn hz) hn

/-- 奇重量点**恰是**某个 `liftOdd`：`a = liftOdd n (a/2)`。 -/
theorem odd_eq_liftOdd {n a : Nat} (hn : 1 ≤ n) (hodd : weightN n a % 2 = 1) :
    a = liftOdd n (a / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsplit : weightN (m + 1) a = bitN a 0 + weightN m (a / 2) := weightN_succ m a
  have hbit0 : bitN a 0 = a % 2 := by unfold bitN; rw [pow_zero, Nat.div_one]
  have hmod : a % 2 = 1 - weightN m (a / 2) % 2 := by
    have h := hodd
    rw [hsplit, hbit0] at h
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (weightN m (a / 2)) with hw0 | hw1 <;> omega
  have hdecomp : a = 2 * (a / 2) + a % 2 := by
    have := Nat.div_add_mod a 2
    omega
  calc a = 2 * (a / 2) + a % 2 := hdecomp
    _ = 2 * (a / 2) + (1 - weightN m (a / 2) % 2) := by rw [hmod]
    _ = liftOdd (m + 1) (a / 2) := by
        unfold liftOdd
        rw [show m + 1 - 1 = m from by omega]

/-- `liftOdd` 的重量是奇。 -/
theorem weightN_liftOdd (n z : Nat) (hn : 1 ≤ n) :
    weightN n (liftOdd n z) % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsplit : weightN (m + 1) (liftOdd (m + 1) z)
      = bitN (liftOdd (m + 1) z) 0 + weightN m (liftOdd (m + 1) z / 2) :=
    weightN_succ m _
  have hb : 1 - weightN m z % 2 ≤ 1 := Nat.sub_le _ _
  have hb0 : bitN (liftOdd (m + 1) z) 0 = 1 - weightN m z % 2 := by
    unfold liftOdd
    rw [show m + 1 - 1 = m from by omega]
    exact bitN_two_mul_add_zero hb
  have hdiv : liftOdd (m + 1) z / 2 = z := liftOdd_div_two _ _
  rw [hsplit, hb0, hdiv]
  -- 目标：`((1 − W%2) + W) % 2 = 1`，W = weightN m z
  have key : ((1 - weightN m z % 2) + weightN m z) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (weightN m z) with h | h
    · have hval : (1 - weightN m z % 2) + weightN m z
          = 1 + (weightN m z / 2) * 2 := by
        have hW' : weightN m z = 2 * (weightN m z / 2) + weightN m z % 2 := by
          have := Nat.div_add_mod (weightN m z) 2
          omega
        have := Nat.mod_lt (weightN m z) (by norm_num : 0 < 2)
        omega
      rw [hval]
      exact (Nat.add_mul_mod_self_right 1 (weightN m z / 2) 2).trans
        (Nat.mod_eq_of_lt (by norm_num : 1 < 2))
    · rw [h]
      simp only [Nat.sub_self, Nat.zero_add]
      exact h
  exact key

/-- `liftEven` 的重量是偶。 -/
theorem weightN_liftEven (n z : Nat) (hn : 1 ≤ n) :
    weightN n (liftEven n z) % 2 = 0 := by
  unfold liftEven
  rw [weightN_flip_parity (by omega : 0 < n), weightN_liftOdd n z hn]

/-- 投影在奇重量点上单射（`a/2` 加上奇偶性唯一确定 `a`）。 -/
theorem projN_inj_on_odd {n : Nat} (hn : 1 ≤ n) {a b : Nat}
    (ha : weightN n a % 2 = 1) (hb : weightN n b % 2 = 1)
    (h : projN a = projN b) : a = b := by
  have ha' : a = liftOdd n (a / 2) := odd_eq_liftOdd hn ha
  have hb' : b = liftOdd n (b / 2) := odd_eq_liftOdd hn hb
  have hab : a / 2 = b / 2 := h
  rw [ha', hb', hab]

/-! ## §4 投影的 flip 计算 -/

/-- `proj (flip u 0) = u / 2`：翻最低位不动投影。 -/
theorem projN_flipN_zero {u z : Nat} (hu : u / 2 = z) :
    projN (flipN u 0) = z := by
  unfold projN flipN
  rw [pow_zero, xor_one_div_two, hu]

/-- `proj (flip u i) = flip z (i−1)`（i ≥ 1，`u/2 = z`）。 -/
theorem projN_flipN_succ {u z i : Nat} (hu : u / 2 = z) (hi : 1 ≤ i) :
    projN (flipN u i) = flipN z (i - 1) := by
  unfold projN flipN
  rw [xor_pow_div_two hi, hu]

/-! ## §5 主定理：可定义 ⇒ 投影像是 3 重半径 1 填充 -/

/-- **主定理**：`A` 全奇重量且宽 ≤3 CNF 可定义 ⇒ `proj '' A` 是 `Q_{n−1}` 上的
    3 重半径 1 填充（球负载 ≤ 3）。

    证明即 §3 的双射：对每个中心 `z`，取偶重量提升 `u = liftEven n z`；
    `B_1(z) ∩ proj(A)` 与 `{i < n : flip u i ∈ A}` 等势，后者 = `nb(u) ≤ 3`。 -/
theorem packing3_image_projN {n : Nat} (hn : 1 ≤ n) (A : Finset Nat)
    (hA : A ⊆ OddSetN n) (hdef : Definable3N n A) :
    Packing3 (n - 1) (A.image projN) := by
  intro z hz
  set u := liftEven n z with hu
  have hu2 : u / 2 = z := by rw [hu]; exact liftEven_div_two n z
  have hu32 : u < 2 ^ n := by rw [hu]; exact liftEven_lt hn hz
  have huEven : weightN n u % 2 = 0 := by rw [hu]; exact weightN_liftEven n z hn
  have huA : u ∉ A := by
    intro h
    have hodd : weightN n u % 2 = 1 := (mem_OddSetN.mp (hA h)).2
    omega
  have hnb : nbN n A u ≤ 3 := nbN_le_three n A hA hdef u hu32 huA
  -- 目标球 ⊆ 源集合的像
  have hsub : (A.image projN) ∩ ballN (n - 1) z ⊆
      (((Finset.range n).filter (fun i => flipN u i ∈ A)).image
        (fun i => projN (flipN u i))) := by
    intro y hy
    obtain ⟨hyImg, hyBall⟩ := Finset.mem_inter.mp hy
    obtain ⟨a, haA, hay⟩ := Finset.mem_image.mp hyImg
    have haOdd : weightN n a % 2 = 1 := (mem_OddSetN.mp (hA haA)).2
    have hay' : a / 2 = y := hay
    have haEq : a = liftOdd n y := by
      have h1 : a = liftOdd n (a / 2) := odd_eq_liftOdd hn haOdd
      rw [hay'] at h1
      exact h1
    simp only [ballN, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hyBall
    rcases hyBall with hyz | ⟨j, hj, hjy⟩
    · -- y = z：用 i = 0
      refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hflip : flipN u 0 = liftOdd n z := by
          rw [hu]; unfold liftEven; rw [flipN_flipN]
        rw [hflip]
        have hzl : liftOdd n z = a := by
          rw [hyz] at haEq
          exact haEq.symm
        rw [hzl]
        exact haA
      · rw [projN_flipN_zero hu2]
        exact hyz.symm
    · -- y = flip z j：用 i = j+1
      refine Finset.mem_image.mpr ⟨j + 1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hproj : projN (flipN u (j + 1)) = y := by
          rw [projN_flipN_succ hu2 (by omega)]
          rw [show j + 1 - 1 = j from by omega]
          exact hjy
        have hoddflip : weightN n (flipN u (j + 1)) % 2 = 1 := by
          rw [weightN_flip_parity (by omega : j + 1 < n), huEven]
        have heq : flipN u (j + 1) = a :=
          projN_inj_on_odd hn hoddflip haOdd (by rw [hproj, hay])
        rw [heq]
        exact haA
      · rw [projN_flipN_succ hu2 (by omega)]
        rw [show j + 1 - 1 = j from by omega]
        exact hjy
  have hcard : ((A.image projN) ∩ ballN (n - 1) z).card ≤ nbN n A u := by
    calc ((A.image projN) ∩ ballN (n - 1) z).card
        ≤ (((Finset.range n).filter (fun i => flipN u i ∈ A)).image
            (fun i => projN (flipN u i))).card := Finset.card_le_card hsub
      _ ≤ ((Finset.range n).filter (fun i => flipN u i ∈ A)).card := Finset.card_image_le
      _ = nbN n A u := rfl
  exact le_trans hcard hnb

/-! ## §6 与文献界的接口（**差一条外部信条**）

    本仓库没有形式化 Krotov–Potapov 的 `P_3^2(k,1)` 上界定理本身。
    下面把它写成**假设**（不多不少一条），从而 `cap3(n) ≤ M` 形式的结论
    在 Lean 里是干净的：只要把那一条信条补上即可。 -/

/-- **接口**：若「`Q_{n−1}` 上任意 3 重半径 1 填充的基数 ≤ M」（= 文献界，
    本仓库未证），则宽 3 CNF 可定义的奇点集基数 ≤ M。
    —— 这正是 `cap3(n) ≤ P_3^2(n−1,1)` 的形式包装，`M := P_3^2(n−1,1)`。 -/
theorem card_le_of_packing_bound {n M : Nat} (hn : 1 ≤ n)
    (hbound : ∀ B : Finset Nat, Packing3 (n - 1) B → B.card ≤ M)
    {A : Finset Nat} (hA : A ⊆ OddSetN n) (hdef : Definable3N n A) :
    A.card ≤ M := by
  have hp := packing3_image_projN hn A hA hdef
  have hcard : (A.image projN).card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact projN_inj_on_odd hn (mem_OddSetN.mp (hA ha)).2 (mem_OddSetN.mp (hA hb)).2 hab
  calc A.card = (A.image projN).card := hcard.symm
    _ ≤ M := hbound _ hp

/-! ## §7 具体验算（n = 5, 6, 7；数字见 `paper/definition_align.md` §5）

    - n = 5：|A| = 8，投影后 8 点，球负载直方图 {1:2, 2:4, 3:10}，max = 3，
      负载总和 = 40 = 5·8；
    - n = 6：|A| = 16，投影后 16 点，**全部 32 个球负载恰为 3**（完美 3 重），
      负载总和 = 96 = 6·16；
    - n = 7：|A| = 24，投影后 24 点，负载直方图 {0:8, 3:56}，max = 3，
      负载总和 = 168 = 7·24。
    这三个都是 `packing3_image_projN` 的实例，且说明界 3 是紧的（不是 ≤ 2 混过）。 -/

namespace Concrete

/-- n = 5 的可定义奇点见证。 -/
def A5 : Finset Nat := {4, 7, 8, 11, 14, 16, 19, 21}

theorem A5_odd : A5 ⊆ OddSetN 5 := by decide
theorem A5_definable : Definable3N 5 A5 := by decide
theorem A5_packing : Packing3 (5 - 1) (A5.image projN) :=
  packing3_image_projN (by norm_num) A5 A5_odd A5_definable
theorem A5_card : (A5.image projN).card = 8 := by decide
/-- 中心 z = 0 处负载 = 3：界 3 被取到。 -/
theorem A5_load_zero : ((A5.image projN) ∩ ballN 4 0).card = 3 := by decide
/-- 负载总和 = n·|A| = 5·8 = 40（双计数恒等式的实例）。 -/
theorem A5_load_sum :
    ∑ z ∈ Finset.range 16, ((A5.image projN) ∩ ballN 4 z).card = 40 := by decide

/-- n = 6 的可定义奇点见证。 -/
def A6 : Finset Nat :=
  {8, 11, 13, 14, 16, 19, 21, 22, 32, 35, 37, 38, 56, 59, 61, 62}

theorem A6_odd : A6 ⊆ OddSetN 6 := by decide
theorem A6_definable : Definable3N 6 A6 := by decide
theorem A6_packing : Packing3 (6 - 1) (A6.image projN) :=
  packing3_image_projN (by norm_num) A6 A6_odd A6_definable
theorem A6_card : (A6.image projN).card = 16 := by decide
/-- 全部 32 个球负载**恰为 3**（完美 3 重填充）。 -/
theorem A6_load_all : ∀ z ∈ Finset.range 32, ((A6.image projN) ∩ ballN 5 z).card = 3 := by
  decide
/-- 负载总和 = 6·16 = 96。 -/
theorem A6_load_sum :
    ∑ z ∈ Finset.range 32, ((A6.image projN) ∩ ballN 5 z).card = 96 := by decide

/-- n = 7 的可定义奇点见证（`Width3Capacity7Witness` 的 24 点模型集）。 -/
def A7 : Finset Nat :=
  {1, 2, 13, 14, 21, 22, 25, 26, 35, 47, 55, 59, 64, 76, 84, 88,
    97, 98, 109, 110, 117, 118, 121, 122}

theorem A7_odd : A7 ⊆ OddSetN 7 := by decide

/-- 可定义性直接取 `Width3Capacity7` 的机检定理（同一套定义，rfl 级兼容）。 -/
theorem A7_definable : Definable3N 7 A7 := by
  have h := PvsNP.Width3Capacity7.definable_of_term
    PvsNP.Width3Capacity7.WitnessClauses7 (by decide) (by decide)
  rw [PvsNP.Width3Capacity7.witness_models7] at h
  exact h

theorem A7_packing : Packing3 (7 - 1) (A7.image projN) :=
  packing3_image_projN (by norm_num) A7 A7_odd A7_definable
theorem A7_card : (A7.image projN).card = 24 := by decide
/-- 中心 z = 0 处负载 = 3：界 3 被取到。 -/
theorem A7_load_zero : ((A7.image projN) ∩ ballN 6 0).card = 3 := by decide
/-- 负载总和 = 7·24 = 168。 -/
theorem A7_load_sum :
    ∑ z ∈ Finset.range 64, ((A7.image projN) ∩ ballN 6 z).card = 168 := by decide

end Concrete

end PvsNP.PackingBridge
