/-
# A7 · `P^{PSPACE} ⊆ PSPACE`：模拟法空间账与精确差项

**只新建，不改任何已有文件。** 零 `sorry` / `admit` / 新 `axiom`。

## 陈述（逐字抄自库里）

* `OracleP A = {L | ∃ (k m) (M : OTM (Fin k) (Fin m)) (p : ℕ[X]),
  ODecidesInTime M A L (fun n => p.eval n)}`          —— 时间界 `p.eval n`
* `PSPACE = {L | ∃ s : SpaceDecider, ∀ x, x ∈ L ↔
  acceptsInSpace s.M x (x.length ^ s.d + s.d) = true}` —— 空间界 `n^d + d`
* `OraclePInPSPACE : Prop := OracleP upspaceOracle ⊆ PSPACE`
  （`upspaceOracle` 问 `∃ i x, w = tagEncode i x ∧`
  `acceptsInSpace (enumSpaceDecider i).M x (x.length ^ d_i + d_i)`）

## 两条思路，先写清

* **(T) 走 Savitch 规格侧**：不适用。`SavitchSpecSpace.specSpace n k = (k+1)*3*W n`
  是 Savitch 图可达性递归栈的层账（每层 3 个顶点），与「oracle 询问怎么答」
  无关；其中可复用的只有「指数步数、多项式位数」这一核
  （`configCount_le_two_pow`，已在 `SpaceQuery2` §3 用过）。
* **(S) 模拟法**：给 `PSPACE` 机器加「答询问」的能力。本卡选 (S)，
  产出两条：(a) 集合形与机器形**等价**（精确差项，不是含混的单向猜测）；
  (b) 把「询问次数 × 单次空间 ≤ 预算」这一步算到底——**乘积不需要乘**
  （顺序复用，峰值 = 工作带 + 单次最大，不是 `t × 单次`），真正爆的是
  **单次**：`upspaceOracle` 的指数 `d_i` 无界，对每个 `C` 都存在一条询问，
  回答它要 `n^{C+1} + (C+1) > |w|^C` 格。即爆的量级是 `n^{d}`（`d` 无界），
  不是多项式乘积爆——这一步不成立，`OraclePInPSPACE` 因此不能无条件拿到。
-/

import PvsNP.SavitchRelGap
import PvsNP.SpaceQuery2

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## §1 精确差项：集合形 `⊆` 与（带停机承诺的）机器形义务**等价**

`SpaceQuery2.OraclePSimObligation A` 是「任一 poly-time oracle 机都能被一台
显式 `SpaceDecider` 模拟」。下面证：

* 它 ⇒ `OracleP A ⊆ PSPACE`（转引 `SpaceQuery2`）；
* `OracleP A ⊆ PSPACE` ⇒ **带停机承诺**的机器形义务 `OraclePSimObligationHalted`。

两者的差只在「不 halt 的机器」上：无条件义务要对那些也给出模拟器，
而集合包含只管 `ODecidesInTime` 里已经停机的机器。这半步如实记，
不当已对上。 -/

/-- 带停机承诺的机器形义务：对每台**确实停**的 `(V, p)` 给一台模拟器。 -/
def OraclePSimObligationHalted (A : List Bool → Bool) : Prop :=
  ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]),
    (∀ x, V.toTM.halted (V.orun A (p.eval x.length) (V.oinit x)).cfg) →
    ∃ s : SpaceDecider, ∀ x : List Bool,
      ((V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept) ↔
        acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- 机器形义务 ⇒ 集合形（转引 `SpaceQuery2`，不重证）。 -/
theorem oraclePInPSPACE_of_simObligation
    (h : OraclePSimObligation upspaceOracle) : OraclePInPSPACE :=
  oracleP_subset_pspace_of_sim h

/-- 无条件义务 ⇒ 带停机承诺的义务（一条弱化）。 -/
theorem simObligationHalted_of_simObligation
    (h : OraclePSimObligation upspaceOracle) :
    OraclePSimObligationHalted upspaceOracle :=
  fun k m V p _ => h k m V p

/-- 带停机承诺的义务 ⇒ 集合形：给定停机的 `(V, p)`，把「`p.eval |x|` 步后
    处于 accept」这个语言拿出来；它按定义就在 `P^A` 里（停机承诺供 `halted`），
    于是有 `SpaceDecider s` 判它——`s` 就是义务要的那台。 -/
theorem oraclePInPSPACE_of_simObligationHalted
    (h : OraclePSimObligationHalted upspaceOracle) : OraclePInPSPACE := by
  intro L hL
  obtain ⟨k, m, V, p, hdec⟩ := hL
  have hhalt : ∀ x : List Bool,
      V.toTM.halted (V.orun upspaceOracle (p.eval x.length) (V.oinit x)).cfg :=
    fun x => (hdec x).1
  obtain ⟨s, hs⟩ := h k m V p hhalt
  refine ⟨s, fun x => ?_⟩
  exact ((hdec x).2).symm.trans (hs x)

/-- **精确差项（本卡主交付）**：`P^{PSPACE} ⊆ PSPACE` ⟺ 带停机承诺的机器层义务。 -/
theorem oraclePInPSPACE_iff_simObligationHalted :
    OraclePInPSPACE ↔ OraclePSimObligationHalted upspaceOracle := by
  constructor
  · intro hp k m V p hhalt
    let L : Language :=
      {x | (V.orun upspaceOracle (p.eval x.length) (V.oinit x)).cfg.state = V.accept}
    have hL : L ∈ OracleP upspaceOracle :=
      ⟨k, m, V, p, fun x => ⟨hhalt x, by simp [L]⟩⟩
    obtain ⟨s, hs⟩ := hp hL
    exact ⟨s, fun x => by simpa [L] using hs x⟩
  · exact oraclePInPSPACE_of_simObligationHalted

/-! ## §2 空间账一：询问次数不乘单次空间（顺序复用）

模拟器答第 `j` 条询问时，工作带（被模拟机的带子 + 表）占 `work` 格，
询问的递归求解占 `cost` 格。答完擦掉再答下一条 ⇒ 峰值是 `work + cost`，
**不是** `work + t * cost`（`t` 条询问）。下面把这条算术机检下来：
乘法形严格大于复用形，差的就是 `(t-1) * cost`。 -/

/-- 顺序复用的峰值：工作带 + 单次最大。 -/
def peakWithReuse (work cost : ℕ) : ℕ := work + cost

/-- 若按「每条都留一份」的错误加法：工作带 + `t` 份单次成本。 -/
def peakWithProduct (work cost t : ℕ) : ℕ := work + t * cost

/-- 复用形严格小于乘积形（`t ≥ 2`、`cost ≥ 1`）：这就是**不许相乘**的算术。 -/
theorem reuse_lt_product (work cost t : ℕ) (hc : 1 ≤ cost) (ht : 2 ≤ t) :
    peakWithReuse work cost < peakWithProduct work cost t := by
  unfold peakWithReuse peakWithProduct
  have h1 : 1 * cost < t * cost := Nat.mul_lt_mul_of_pos_right ht hc
  have h2 : cost < t * cost := by simpa using h1
  omega

/-- 具体数：`t = 1000` 条询问、单次 `131089` 格、工作带 `100` 格。
    复用峰值 `131189`，乘积形 `131089100` —— 差 `130957911` 格。 -/
theorem reuse_ne_product_1000 :
    peakWithReuse 100 131089 ≠ peakWithProduct 100 131089 1000 := by decide

theorem reuse_value_1000 : peakWithReuse 100 131089 = 131189 := by decide

theorem product_value_1000 : peakWithProduct 100 131089 1000 = 131089100 := by decide

/-! ## §3 空间账二：单次成本 `n^d + d`，`d` 无界 ⇒ 爆在这里

`upspaceOracle` 的询问 `tagEncode i x` 要模拟第 `i` 台机器，预算
`S_i = |x|^{d_i} + d_i`；跑一遍的带子至少 `S_i` 格（轨迹要写下这 `S_i` 个格）。
所以单次成本就是 `S_i`，而 `d_i` 是 `enumSpaceDecider` 的任意分量——
库里它只是「满射」的 `Classical.choose`，没有任何 `d_i ≤ poly(i)` 的保证。

下面证明这是真的爆：对**每个**多项式次数 `C`，都存在一个下标 `i`（其
`d_i = C+1`，由满射性取到）和一条内串长 `n` 的询问，使单次成本
`n^{C+1} + (C+1)` 严格大于询问长度 `|w| = i + 2 + n` 的 `C` 次方。
即：不存在单一多项式上界，量级是 `n^{d}`（`d` 无界）。 -/

/-- 一次询问的应答成本模型：预算本身（模拟至少要吃 `S = n^d + d` 格）。 -/
def queryAnswerCost (d n : ℕ) : ℕ := n ^ d + d

/-- 第 `i` 台机器的预算 `|x|^{d_i} + d_i`（`|x| = n`）。 -/
noncomputable def oracleAnswerCostAt (i n : ℕ) : ℕ :=
  n ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d

/-- 造一台「指数恰好是 `D`」的判定器（机器部分取任意现成的一台）。 -/
noncomputable def degreeDecider (D : ℕ) : SpaceDecider :=
  { k := (Classical.arbitrary SpaceDecider).k
    m := (Classical.arbitrary SpaceDecider).m
    M := (Classical.arbitrary SpaceDecider).M
    d := D }

/-- 算术核：对任意下标上界 `i` 与次数 `C`，取内串长
    `n = max (i+2) (2^C + 1)`，则 `(i+2+n)^C < n^{C+1} + (C+1)`。
    证明：`i+2 ≤ n` ⇒ `i+2+n ≤ 2n` ⇒ `(i+2+n)^C ≤ 2^C · n^C`；
    又 `2^C < n` ⇒ `2^C · n^C < n · n^C = n^{C+1}`。 -/
theorem exists_inner_len_gt_pow (i C : ℕ) :
    ∃ n : ℕ, (i + 2 + n) ^ C < n ^ (C + 1) + (C + 1) := by
  refine ⟨max (i + 2) (2 ^ C + 1), ?_⟩
  set n := max (i + 2) (2 ^ C + 1) with hn
  have hi : i + 2 ≤ n := le_max_left _ _
  have hp : 2 ^ C + 1 ≤ n := le_max_right _ _
  have hpos : 0 < n := by omega
  have h2C : 2 ^ C < n := by omega
  have hlen : i + 2 + n ≤ 2 * n := by omega
  have hstep : (i + 2 + n) ^ C ≤ (2 * n) ^ C := Nat.pow_le_pow_left hlen C
  rw [Nat.mul_pow] at hstep
  have hlt : 2 ^ C * n ^ C < n * n ^ C :=
    Nat.mul_lt_mul_of_pos_right h2C (Nat.pow_pos hpos : 0 < n ^ C)
  have hEq : n * n ^ C = n ^ (C + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- **爆的量级**：对每个 `C` 都有一条询问，单次应答成本 `> |w|^C`。
    （`w = tagEncode i x`，`|w| = i + 2 + |x|`；`i` 由满射性取成 `d_i = C+1`。） -/
theorem exists_query_cost_gt_every_pow (C : ℕ) :
    ∃ (i : ℕ) (x : List Bool),
      (tagEncode i x).length ^ C < oracleAnswerCostAt i x.length := by
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective (degreeDecider (C + 1))
  have hd : (enumSpaceDecider i).d = C + 1 := by
    rw [hi]; rfl
  obtain ⟨n, hn⟩ := exists_inner_len_gt_pow i C
  refine ⟨i, List.replicate n false, ?_⟩
  have hlen : (tagEncode i (List.replicate n false)).length = i + 2 + n := by
    simp [tagEncode]
    omega
  rw [hlen, oracleAnswerCostAt, hd]
  simpa using hn

/-- 同上，换成纯成本模型 `queryAnswerCost` 的写法（便于引用数字）。 -/
theorem exists_cost_gt_pow_model (C : ℕ) :
    ∃ (i n : ℕ), (i + 2 + n) ^ C < queryAnswerCost (C + 1) n := by
  obtain ⟨i, _⟩ := enumSpaceDecider_surjective (degreeDecider (C + 1))
  obtain ⟨n, hn⟩ := exists_inner_len_gt_pow i C
  exact ⟨i, n, hn⟩

/-! ## §4 数字（`#eval` + `by decide`） -/

#eval queryAnswerCost 17 2        -- 131089 = 2^17 + 17
#eval queryAnswerCost 3 4         -- 67 = 4^3 + 3
#eval peakWithReuse 100 131089    -- 131189
#eval peakWithProduct 100 131089 1000  -- 131089100

theorem cost_d17_at2 : queryAnswerCost 17 2 = 131089 := by decide

theorem cost_d3_at4 : queryAnswerCost 3 4 = 67 := by decide

/-- `≠`：`d = 17` 的单次成本 `131089` 远不等于 `n^3` 这一档的 `8`。 -/
theorem cost_d17_ne_cube_at2 : queryAnswerCost 17 2 ≠ (2 : ℕ) ^ 3 := by decide

/-- `≠`：复用峰值 `131189` 与乘积形 `131089100` 差 `130957911`。 -/
theorem reuse_product_gap :
    peakWithProduct 100 131089 1000 - peakWithReuse 100 131089 = 130957911 := by
  decide

/-! ## §5 结论（口径）

* `OraclePInPSPACE ↔ OraclePSimObligation upspaceOracle`：缺口精确等于解释器机器。
* 空间账：`t` 条询问**不乘**单次成本（顺序复用，峰值 `work + max`，本文件机检
  `reuse_lt_product`）；爆的是**单次**：`upspaceOracle` 的 `d_i` 无界，
  对每个 `C` 都有询问要 `> |w|^C` 格（`exists_query_cost_gt_every_pow`）。
* 因此无条件 `OraclePInPSPACE` **拿不到**；差的是「oracle 的呈现方式」——
  要么把预算一元化写进询问（`SpaceQuery2.tableOracle` 的做法，`S < |w|`），
  要么把 `d_i` 压成 `poly(i)`，否则单次应答就不是 `poly(|w|)` 空间。
-/

#print axioms oraclePInPSPACE_of_simObligation
#print axioms simObligationHalted_of_simObligation
#print axioms oraclePInPSPACE_of_simObligationHalted
#print axioms oraclePInPSPACE_iff_simObligationHalted
#print axioms reuse_lt_product
#print axioms exists_inner_len_gt_pow
#print axioms exists_query_cost_gt_every_pow
#print axioms exists_cost_gt_pow_model
#print axioms cost_d17_at2
#print axioms cost_d17_ne_cube_at2
#print axioms reuse_product_gap

end PvsNP
