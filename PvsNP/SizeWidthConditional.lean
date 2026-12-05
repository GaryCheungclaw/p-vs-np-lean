/-
  PvsNP/SizeWidthConditional.lean

  ## 第 4 周降级件：宽度-规模权衡的**条件式**版本（不假装无条件）

  `ResolutionWidth.lean` 已经机检了「BW tradeoff 套到 `php n` 上退化」这件事。
  本文件把那条**文献定理本身**写成显式假设，然后在假设下把「宽度下界 ⇒ 规模下界」
  推成条件式定理。所有结论的第一个参数都是假设 `SizeWidthTradeoff`：
  本文件**没有任何无条件规模下界**，也没有新增 `axiom`（假设是 `def ... : Prop`，
  需要时显式传参），零 `sorry`。

  假设的形态（Ben-Sasson–Wigderson 2001, *Short proofs are narrow*）：

  * `SizeWidthTradeoff`：`IsRefutation π φ → 2 ^ (proofWidth π - axiomWidth φ) ≤ proofSize π`。
  * 这是论文里 **tree-like resolution 的线性形式**（`s ≥ 2^(w(π) − w(φ))`）。
  * ⚠️ 对一般 dag-like resolution，文献只证了平方松弛版
    `s ≥ 2^{Ω((w − w(φ))² / n)}`；本模型里的证明是 dag-like 的列表，
    所以这条假设对一般 resolution 是**严格加强**。它成立与否这里不判，
    引用它得到的任何结论都必须带着它。
  * 另一个常见写法（`∀ w, proofWidth π ≤ w → 2^(w − w(φ)) ≤ proofSize π`）
    记为 `SizeWidthTradeoffWide`，它蕴含上面的窄版（`wide_implies_narrow`）。

  条件式主定理（§3）：

    `size_lower_of_excess : SizeWidthTradeoff → IsRefutation π φ →
       axiomWidth φ + k ≤ proofWidth π → 2 ^ k ≤ proofSize π`

  PHP 实例（§4）：`axiomWidth (php n) = max n 2`，于是
  「宽度比公理宽 `k` ⇒ 规模 ≥ `2^k`」。但本仓库已证的宽度下界只有
  `n ≤ proofWidth π`（`php_width_ge`，即超出量 `k = 0`），所以 PHP 上这条
  条件式定理只能读出常数 `1`（`php_proven_width_gives_constant`）：
  **还差的正是「正的宽度超出量」**——需要 `proofWidth ≥ n + Ω(n)` 才能得到
  `2^Ω(n)`，而已知 `php n` 有宽度 O(n) 的窄反驳，所以这条路线在 PHP 上是死的
  （与 `ResolutionWidth.lean` §5 的结论一致）。

  §5 给 `k = 0` 的边界：界退化为 `1 ≤ proofSize π`，它**不需要**假设
  （`zero_excess_bound_unconditional`），因此不是规模下界；`php 1` 上实际
  `proofSize = 6` 而条件式界只读 `1`，说明界不紧、也不含指数信息。

  §1 口径与两个结构引理  §2 假设  §3 条件式主定理  §4 PHP 实例  §5 边界  §6 缺口 + `#eval`
-/
import PvsNP.ResolutionWidth

namespace PvsNP.SizeWidthConditional

open PvsNP.ProofAnalysis PvsNP.PHP PvsNP.ResolutionWidth

/-! ## §1 口径与两个结构引理

`proofSize` / `proofWidth` / `axiomWidth` / `IsRefutation` 全部沿用
`ProofAnalysis.lean` 与 `ResolutionWidth.lean` 的定义：
规模 = 每步「左句长 + 右句长 + 结论句长」的总和；证明宽度 = 证明中所有子句宽度的
最大值；公理宽度 = 公式里最宽子句的宽度。 -/

/-- `ValidFrom` 里出现的每一步都是合法的（对 `IsRefutation` 取 `Legal` 用）。 -/
theorem legal_of_mem_validFrom {avail : CNF} {steps : List ResStep} {s : ResStep}
    (hv : ValidFrom avail steps) (hs : s ∈ steps) : s.Legal := by
  induction steps generalizing avail with
  | nil => simp at hs
  | cons t rest ih =>
      simp only [ValidFrom] at hv
      obtain ⟨hleg, -, -, hrest⟩ := hv
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hleg
      · exact ih hrest hs'

/-- **反驳的规模为正**：末步结论是空句，但它的左父句含 pivot 正文字，非空。 -/
theorem proofSize_pos {φ : CNF} {π : ResProof} (h : IsRefutation π φ) : 0 < proofSize π := by
  obtain ⟨s, hmem, -⟩ := mem_of_lastOut h.2
  have hleg : s.Legal := legal_of_mem_validFrom h.1 hmem
  have hlen : 0 < s.left.length :=
    List.length_pos_of_ne_nil (List.ne_nil_of_mem hleg.1)
  have hstep : 0 < s.left.length + s.right.length + s.out.length := by omega
  have hle : s.left.length + s.right.length + s.out.length ≤ proofSize π := by
    unfold proofSize
    exact le_sum_of_mem (List.mem_map.mpr ⟨s, hmem, rfl⟩)
  omega

/-- 反驳的规模至少 1（`proofSize_pos` 的 `≤` 形态）。 -/
theorem one_le_proofSize {φ : CNF} {π : ResProof} (h : IsRefutation π φ) :
    1 ≤ proofSize π :=
  proofSize_pos h

/-! ## §2 假设：BW 宽度-规模权衡

**这是文献定理，本仓库未证**。用 `def ... : Prop` 而不是 `axiom`：任何定理都得
把它当参数显式接住，谁引用谁负责。 -/

/-- **BW 权衡（tree-like 线性形式，未证，作为显式假设）**：

`2 ^ (proofWidth π − axiomWidth φ) ≤ proofSize π`，即「证明比公理宽 `k` ⇒ 规模 ≥ `2^k`」。
Ben-Sasson–Wigderson (J. ACM 2001) 对 tree-like resolution 证明了这个线性形式；
一般 dag-like resolution 已知的只是平方松弛版。本仓库不证它。 -/
def SizeWidthTradeoff : Prop :=
  ∀ (φ : CNF) (π : ResProof), IsRefutation π φ →
    2 ^ (proofWidth π - axiomWidth φ) ≤ proofSize π

/-- 同一假设的「任意上界 `w`」写法：证明宽度不超过 `w`，就付 `2^(w − w(φ))`。
比 `SizeWidthTradeoff` 强（后者只是 `w := proofWidth π` 的实例）。 -/
def SizeWidthTradeoffWide : Prop :=
  ∀ (φ : CNF) (π : ResProof) (w : ℕ), IsRefutation π φ →
    proofWidth π ≤ w → 2 ^ (w - axiomWidth φ) ≤ proofSize π

/-- 「任意 `w`」写法蕴含窄版（取 `w = proofWidth π`）。 -/
theorem wide_implies_narrow (h : SizeWidthTradeoffWide) : SizeWidthTradeoff :=
  fun φ π href => h φ π (proofWidth π) href le_rfl

/-! ## §3 条件式主定理：宽度超出量 ⇒ 规模下界 -/

/-- **条件式主定理**：在 BW 假设下，若反驳 π 的宽度至少比公理宽 `k`，则规模 ≥ `2^k`。 -/
theorem size_lower_of_excess (hBW : SizeWidthTradeoff) {φ : CNF} {π : ResProof} {k : ℕ}
    (href : IsRefutation π φ) (hk : axiomWidth φ + k ≤ proofWidth π) :
    2 ^ k ≤ proofSize π := by
  have hpow : 2 ^ k ≤ 2 ^ (proofWidth π - axiomWidth φ) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_trans hpow (hBW φ π href)

/-- 取 `k` 为实际超出量：假设的直接读数（`k = proofWidth π − axiomWidth φ`）。 -/
theorem size_lower_at_gap (hBW : SizeWidthTradeoff) {φ : CNF} {π : ResProof}
    (href : IsRefutation π φ) :
    2 ^ (proofWidth π - axiomWidth φ) ≤ proofSize π :=
  hBW φ π href

/-- 下界对 `k` 单调：`k` 越大结论越强（推论，用于把常数界升级）。 -/
theorem size_lower_mono {π : ResProof} {k l : ℕ} (hkl : k ≤ l)
    (h : 2 ^ l ≤ proofSize π) : 2 ^ k ≤ proofSize π :=
  le_trans (Nat.pow_le_pow_right (by norm_num) hkl) h

/-! ## §4 PHP 实例

`axiomWidth (php n) = max n 2`（`axiomWidth_php`，`n ≥ 1`）。于是「宽度超出
`max n 2 + k` ⇒ 规模 ≥ `2^k`」。本仓库能证的宽度下界只是 `n ≤ proofWidth π`，
在 `n ≥ 2` 时超出量恰为 `0`，条件式定理只读出常数 `1`。 -/

/-- **PHP 条件式规模下界**：宽度比 `max n 2` 宽 `k` ⇒ 规模 ≥ `2^k`。 -/
theorem php_size_lower_conditional (hBW : SizeWidthTradeoff) {n k : ℕ} (hn : 2 ≤ n)
    {π : ResProof} (href : IsRefutation π (php n))
    (hk : max n 2 + k ≤ proofWidth π) : 2 ^ k ≤ proofSize π := by
  refine size_lower_of_excess hBW href ?_
  simpa [axiomWidth_php (by omega : 1 ≤ n)] using hk

/-- 用 `n + k` 写的版本（`n ≥ 2` 时 `max n 2 = n`）。 -/
theorem php_size_lower_conditional' (hBW : SizeWidthTradeoff) {n k : ℕ} (hn : 2 ≤ n)
    {π : ResProof} (href : IsRefutation π (php n)) (hk : n + k ≤ proofWidth π) :
    2 ^ k ≤ proofSize π := by
  refine php_size_lower_conditional hBW hn href ?_
  have hmax : max n 2 = n := by omega
  omega

/-- 假设在 `php n` 上的直接读数（`k` 取实际超出量）。 -/
theorem php_size_lower_at_gap (hBW : SizeWidthTradeoff) {n : ℕ} (hn : 2 ≤ n)
    {π : ResProof} (href : IsRefutation π (php n)) :
    2 ^ (proofWidth π - max n 2) ≤ proofSize π := by
  have h := hBW (php n) π href
  simpa [axiomWidth_php (by omega : 1 ≤ n)] using h

/-- **已证宽度下界对应的超出量为 0**：`n ≥ 2` 时 `n − max n 2 = 0`。 -/
theorem php_known_gap_yields_one {n : ℕ} (hn : 2 ≤ n) : 2 ^ (n - max n 2) = 1 := by
  have hmax : max n 2 = n := by omega
  rw [hmax, Nat.sub_self, pow_zero]

/-- **`php n` 上条件式定理给出什么**：只给常数 `1 ≤ proofSize π`（`n ≥ 2`）。 -/
theorem php_proven_width_gives_constant (hBW : SizeWidthTradeoff) {n : ℕ} (hn : 2 ≤ n)
    {π : ResProof} (href : IsRefutation π (php n)) : 1 ≤ proofSize π := by
  have h := php_size_lower_at_gap hBW hn href
  have hg : n - max n 2 ≤ proofWidth π - max n 2 :=
    Nat.sub_le_sub_right (php_width_ge href) _
  have h1 : 2 ^ (n - max n 2) ≤ 2 ^ (proofWidth π - max n 2) :=
    Nat.pow_le_pow_right (by norm_num) hg
  have h2 := le_trans h1 h
  rwa [php_known_gap_yields_one hn] at h2

/-- 同一个常数界也能从 `k = 0` 的实例读出（与 `php_width_ge` 对接）。 -/
theorem php_conditional_zero (hBW : SizeWidthTradeoff) {n : ℕ} (hn : 2 ≤ n)
    {π : ResProof} (href : IsRefutation π (php n)) : 2 ^ 0 ≤ proofSize π := by
  refine php_size_lower_conditional hBW hn href ?_
  have hmax : max n 2 = n := by omega
  simpa [hmax] using php_width_ge href

/-! ## §5 边界与反例：`k = 0` 时界为 1，不是规模下界

`k = 0` 时结论是 `2^0 = 1 ≤ proofSize π`。它对任何反驳都真，**不需要** BW 假设，
所以这条界没有任何规模内容；而且它在具体实例上不紧（`php 1` 实际规模 6）。 -/

/-- `k = 0` 的结论**无条件成立**：不需要 `SizeWidthTradeoff`。 -/
theorem zero_excess_bound_unconditional {φ : CNF} {π : ResProof}
    (h : IsRefutation π φ) : 2 ^ 0 ≤ proofSize π := by
  simpa using one_le_proofSize h

/-- 条件式界只有在 `k ≥ 1` 时才大于 1（即 `k = 0` 时是空真/常数界）。 -/
theorem one_lt_two_pow_iff {k : ℕ} : 1 < 2 ^ k ↔ 0 < k := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk] at h; simp at h
    · exact hk
  · intro hk
    exact one_lt_pow' (by norm_num) (Nat.ne_of_gt hk)

/-- `php 1` 的 `phpOneProof`：证明宽度与公理宽度都等于 2，超出量为 0。 -/
theorem php_one_widths : proofWidth phpOneProof = 2 ∧ axiomWidth (php 1) = 2 := by
  constructor <;> decide

/-- 在 `php 1` 这个真实例上，条件式界的读数是常数 `1`（而实际规模是 6）。 -/
theorem php_one_bound_reads_one :
    2 ^ (proofWidth phpOneProof - axiomWidth (php 1)) = 1 ∧ proofSize phpOneProof = 6 := by
  constructor
  · rw [php_one_widths.1, php_one_widths.2, Nat.sub_self, pow_zero]
  · exact php_one_proofSize

/-- `php 1` 上这个常数界严格小于实际规模：界不紧、不含指数信息。 -/
theorem php_one_bound_loose : 2 ^ (proofWidth phpOneProof - axiomWidth (php 1)) < proofSize phpOneProof := by
  rw [php_one_bound_reads_one.1, php_one_bound_reads_one.2]
  norm_num

/-! ## §6 缺口账

* `SizeWidthTradeoff` 本仓库未证；它是 tree-like resolution 的线性形式，
  对一般 dag-like resolution 是加强（文献只有平方松弛）。任何使用处都必须
  显式传参。本文件没有任何无条件规模下界。
* PHP 上已证的宽度下界是 `n ≤ proofWidth π`（`php_width_ge`），超出量 `k = 0`，
  条件式定理只能读出 `1 ≤ proofSize π`。要得 `2^Ω(n)` 需要
  `proofWidth π ≥ n + Ω(n)`——即**正的宽度超出量**；而已知 `php n` 存在宽度
  `O(n)` 的窄反驳，所以这条路线在 PHP 上不可能走通（与 `ResolutionWidth.lean`
  §5 一致）。真正能到指数的是 Haken 1985 的随机限制 + union bound 路线。
* 边界 `k = 0` 见 §5：界退化到 `1`，且该界无条件成立，因此**不能**当作
  「PHP 需要非平凡规模」的证据。 -/

/-! ## §7 `#eval` 实测 -/

-- 1) `php 1`：宽度 2、公理宽度 2、规模 6 ⇒ 超出量 0，条件式界读数 1
#eval (proofWidth phpOneProof, axiomWidth (php 1), proofSize phpOneProof)
#eval 2 ^ (proofWidth phpOneProof - axiomWidth (php 1))
-- 2) `php 3` 的公理宽度 = max 3 2 = 3（已证 `axiomWidth_php`，这里数值对账）
#eval (axiomWidth (php 3), max 3 2)
-- 3) 一般公式的超出量读数：超出 4 ⇒ 界 16（只作算术对账，不是定理）
#eval 2 ^ (4 + 6 - 6)

end PvsNP.SizeWidthConditional
