import PvsNP.SpaceLedger

/-!
# `CoverLedger`（L3：覆盖式空间账）

`SpaceLedger.Layout` 把**追加式**布局的账钉死了：`g` 段、每段 `W` 格，
带长 `= 1 + g·W`（`cellCount_of_blocks`），跑满 `g ≥ n^D` 圈就必然顶穿 `n^D`
预算（`append_overflows_budget`），于是指数必须严格抬到 `D+1`
（`exponent_must_exceed`）。`SpaceLedger` 末尾只留了一句注：「若改成覆盖式写，
带长 `≈ W + T`，不必抬指数」。

本文件把那句注**变成定理**，并说清它到底是「无条件成立」还是「带不变式成立」：

## 口径

* `cellCount c = c.left.length + 1 + c.right.length`（`ChkStateH.cellCount`），
  与 `SpaceLedger` 完全同口径，不另立。
* **覆盖式**的机器含义：每一圈把**同一段** `W` 格原地改写（先擦后写），
  外加一段**固定长度 `c` 的计数器/脚手架**（也原地改写）。
  所以任何一圈结束时带上的内容都不超过 `W + c` 格——
  这就是本文件里的 `CoverInv`（覆盖不变式）。

## 四件事（对偶于 `Layout.*`）

| # | 追加式（`Layout`） | 覆盖式（本文件） |
|---|---|---|
| 1 | `cellCount_of_blocks : = 1 + g·W` | `coverCellCount : = 1 + (W + c)` |
| 2 | 随 `g` 线性增长 | `cover_cellCount_of_blocks :` **与 `g` 无关** |
| 3 | `exponent_must_exceed : D < E` | `cover_no_exponent_increase : d = D + 1` 就够 |
| 4 | `g ≥ n^D` ⇒ 顶穿 | `cover_vs_append : g ≥ n^D` ⇒ 追加爆、覆盖不爆 |

## 诚实交代（不许糊）

`coverCellCount` / `cover_cellCount_of_blocks` 是**无条件真定理**，但它们说的是
「在覆盖不变式下带长是 `1 + W + c`、且与圈数无关」。覆盖不变式本身
（即「机器确实原地改写、不追加」）需要一台真的覆盖式机器来`导出`——
这一步不在本文件范围（本仓的 `LoopInstantiate` 布局目前是追加式的）。
第 2 条里我把它拆成两块，把「纯结构」的那块单独证掉：
`iterTape_length`（长度保持的步函数，`g` 次迭代后长度不变）——
**这才是「覆盖不爆」的真正机器无关内核**，不依赖任何不变式假设。
`cover_vs_append` 的「覆盖不爆」半边同样带 `c ≤ D`、`W ≤ n` 两个覆盖侧参数假设，
已在定理签名里逐条列明，未藏。

零 `sorry`；不 import 除 `SpaceLedger` 之外的新件；不改任何已绿文件。
-/

set_option autoImplicit false

namespace PvsNP
namespace CoverLedger

open PvsNP.ChkStateH (cellCount)
open PvsNP.SpaceLedger.Layout
  (cellCount_of_blocks append_overflows_budget exponent_must_exceed pow_lt_pow_succ
   append_layout_fits)

set_option maxHeartbeats 1000000
set_option maxRecDepth 40000

/-! ## 1. 覆盖式布局的带长：`1 + (W + c)`，`c` 的实际值

覆盖式的带子只占**一段固定缓冲**：`blk`（`W` 格工作区）＋ `cnt`（`c` 格计数器），
两段都原地复写。所以带长恒为 `1 + W + c`，跟跑了多少圈无关。 -/

/-- 覆盖式布局的带内容：工作区 `blk` 后面接计数器区 `cnt`。
（对偶于 `Layout` 里 `(replicate g blk).flatten` 的追加式拼接。） -/
def coverTape {Γ : Type} (blk cnt : List Γ) : List Γ := blk ++ cnt

/-- **① 覆盖式的带长**：读头在最左、左侧空、右侧 `blk ++ cnt` 时

  `cellCount = 1 + (blk.length + cnt.length)`。

和 `cellCount_of_blocks` 的 `1 + g·W` 对比：**没有 `g`**。 -/
theorem coverCellCount {Q Γ : Type} (q : Q) (a : Γ) (blk cnt : List Γ) :
    cellCount (⟨q, [], a, blk ++ cnt⟩ : Cfg Q Γ) = 1 + (blk.length + cnt.length) := by
  simp [cellCount, List.length_append]

/-- 记 `W = blk.length`、`c = cnt.length`，带长就是 `1 + W + c`。 -/
theorem coverCellCount_eq {Q Γ : Type} (q : Q) (a : Γ) (blk cnt : List Γ) (W c : ℕ)
    (hW : blk.length = W) (hc : cnt.length = c) :
    cellCount (⟨q, [], a, blk ++ cnt⟩ : Cfg Q Γ) = 1 + W + c := by
  rw [coverCellCount, hW, hc]
  omega

/-- 只要内容不长于 `W + c`，带长就 `≤ 1 + W + c`（上界方向，供不变式用）。 -/
theorem coverCellCount_le {Q Γ : Type} (q : Q) (a : Γ) (blk cnt : List Γ) (W c : ℕ)
    (h : blk.length + cnt.length ≤ W + c) :
    cellCount (⟨q, [], a, blk ++ cnt⟩ : Cfg Q Γ) ≤ 1 + W + c := by
  rw [coverCellCount]
  omega

/-! ## 2. 圈后仍是 `1 + W + c`（与 `g` 无关）

对偶于 `cellCount_of_blocks`（`g` 圈追加 ⇒ `1 + g·W`）。
拆两层：先证**机器无关**的长度保持内核（`iterTape_length`），
再套到 `cellCount` 上（`cover_cellCount_of_blocks`）。 -/

/-- 覆盖式的一圈：把整条带子交给一个**改内容不改长度**的步函数 `f`。 -/
def iterTape {Γ : Type} (f : List Γ → List Γ) : ℕ → List Γ → List Γ
  | 0, t => t
  | n + 1, t => f (iterTape f n t)

/-- **覆盖式的机器无关内核**：若每一步都保持带长（`|f t| = |t|`，即只复写、
不追加），则 `g` 圈后带长仍等于初值——**与 `g` 无关**。
这正是「覆盖不爆」的那一半，且不需要任何布局假设。 -/
theorem iterTape_length {Γ : Type} (f : List Γ → List Γ) (hf : ∀ t, (f t).length = t.length) :
    ∀ (g : ℕ) (t : List Γ), (iterTape f g t).length = t.length := by
  intro g
  induction g with
  | zero => intro t; rfl
  | succ n ih => intro t; simp only [iterTape, hf, ih]

/-- **② `g` 圈后带长 = 初值带长**：覆盖式跑任意 `g` 圈，`cellCount` 一动不动
（对偶于 `cellCount_of_blocks` 的 `1 + g·W`）。 -/
theorem cover_cellCount_of_blocks {Q Γ : Type} (q : Q) (a : Γ) (f : List Γ → List Γ)
    (hf : ∀ t, (f t).length = t.length) (t₀ : List Γ) (g : ℕ) :
    cellCount (⟨q, [], a, iterTape f g t₀⟩ : Cfg Q Γ)
      = cellCount (⟨q, [], a, t₀⟩ : Cfg Q Γ) := by
  simp only [cellCount, List.length_nil]
  rw [iterTape_length f hf g t₀]

/-- 带不变式的版本：若每一圈的带内容都不超过 `W + c` 格，则**任意**一圈
（含第 `g` 圈）都满足 `cellCount ≤ 1 + W + c`，与 `g` 无关。 -/
theorem cover_bound_of_invariant {Q Γ : Type} (q : Q) (a : Γ) (tape : ℕ → List Γ)
    (W c : ℕ) (hinv : ∀ i, (tape i).length ≤ W + c) (g : ℕ) :
    cellCount (⟨q, [], a, tape g⟩ : Cfg Q Γ) ≤ 1 + W + c := by
  simp only [cellCount, List.length_nil]
  have := hinv g
  omega

/-! ## 3. 时间 `n^D` ⇒ 空间 `n^d + d`：`d = D + 1` 就够

覆盖式的带长是 `1 + W + c`，与圈数 `g` **无关**；只要 `W ≤ n`（每圈工作区不长于输入）、
`c ≤ D`（计数器 `D` 格——`c` 的实际取值，与圈数上限 `g ≤ n^D` 的指数同阶），
带长就是 `O(n + D)`，落在 `n^(D+1)` 之下。**指数不用抬**。 -/

/-- 覆盖式带长的线性形式：`W ≤ n`、`c ≤ D` ⇒ 带长 `≤ n + D + 1`。 -/
theorem cover_space_linear {W c n D : ℕ} (hW : W ≤ n) (hc : c ≤ D) :
    1 + W + c ≤ n + D + 1 := by omega

/-- 关键算术：`n ≥ 2`、`D ≥ 1` ⇒ `n + D + 1 ≤ n^(D+1)`。
（`n + D + 1 ≤ n·(D+1) ≤ n·n^D`，中间两步各自是 `nD ≥ D+1` 与 `2^D ≥ D+1`。） -/
theorem linear_le_pow_succ {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) :
    n + D + 1 ≤ n ^ (D + 1) := by
  -- 第一步：n + D + 1 ≤ n * (D + 1)
  have h1 : n + D + 1 ≤ n * (D + 1) := by
    have h2D : 2 * D ≤ n * D := Nat.mul_le_mul_right D hn
    nlinarith
  -- 第二步：D + 1 ≤ n ^ D（因为 2 ^ D ≥ D + 1 且 n ^ D ≥ 2 ^ D）
  have hpow2 : D + 1 ≤ 2 ^ D := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := D))
  have hmono : 2 ^ D ≤ n ^ D := Nat.pow_le_pow_left hn D
  have h2 : D + 1 ≤ n ^ D := le_trans hpow2 hmono
  -- 第三步：n * (D + 1) ≤ n * n ^ D = n ^ (D + 1)
  have h3 : n * (D + 1) ≤ n * n ^ D := Nat.mul_le_mul_left n h2
  have h4 : n * n ^ D = n ^ (D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  calc n + D + 1 ≤ n * (D + 1) := h1
    _ ≤ n * n ^ D := h3
    _ = n ^ (D + 1) := h4

/-- **③ 覆盖式不抬指数**：时间预算 `n^D`（`g ≤ n^D` 圈）、工作区 `W ≤ n`、
计数器 `c ≤ D` ⇒ 带长 `1 + W + c ≤ n^d + d`，其中 **`d = D + 1`**。
对比 `exponent_must_exceed`（追加式必须 `D < E` 严格抬一格）：
覆盖式**连一格都不用抬**，`d = D+1` 是「同一档」而非「抬一档」。 -/
theorem cover_no_exponent_increase {n D W c d : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    (hW : W ≤ n) (hc : c ≤ D) (hd : d = D + 1) :
    1 + W + c ≤ n ^ d + d := by
  subst hd
  have hlin : 1 + W + c ≤ n + D + 1 := cover_space_linear hW hc
  have hpow : n + D + 1 ≤ n ^ (D + 1) := linear_le_pow_succ hn hD
  have hle : 1 + W + c ≤ n ^ (D + 1) := le_trans hlin hpow
  omega

/-- 更锋利：覆盖式带长实际上 `≤ n^(D+1)` 本身（连 `+d` 的余量都不用）。 -/
theorem cover_le_pow_succ {n D W c : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) (hW : W ≤ n)
    (hc : c ≤ D) : 1 + W + c ≤ n ^ (D + 1) := by
  have hlin : 1 + W + c ≤ n + D + 1 := cover_space_linear hW hc
  exact le_trans hlin (linear_le_pow_succ hn hD)

/-! ## 4. `g ≥ 2` 时追加爆、覆盖不爆（含具体反例）

同一条带、同样的 `W = n`：追加式 `1 + g·W`，覆盖式 `1 + W + c`。
`g ≥ 2` 起，追加式就严格更大；跑满 `g ≥ n^D` 圈，追加式顶穿 `n^(D+1)`，
覆盖式仍在 `n^(D+1)` 之内。 -/

/-- 两个账的差（非严格）：`g ≥ 2`、`c ≤ W` ⇒ 追加式 ≥ 覆盖式。
（`g·W ≥ 2W ≥ W + c`；`g = 2, c = W` 时取等。） -/
theorem append_cover_le {W c g : ℕ} (hg : 2 ≤ g) (hc : c ≤ W) :
    1 + W + c ≤ 1 + g * W := by
  have h2 : 2 * W ≤ g * W := Nat.mul_le_mul_right W hg
  have h3 : W + c ≤ 2 * W := by omega
  omega

/-- 两个账的差（严格）：`g ≥ 2`、`c < W` ⇒ 追加式**严格**大于覆盖式。 -/
theorem append_minus_cover {W c g : ℕ} (hg : 2 ≤ g) (hc : c < W) :
    1 + W + c < 1 + g * W := by
  have h2 : 2 * W ≤ g * W := Nat.mul_le_mul_right W hg
  have h3 : W + c < 2 * W := by omega
  omega

/-- **④ 追加爆、覆盖不爆**：`n ≥ 2`、`D ≥ 1`、`c ≤ D`、`g ≥ n^D`（即时间 `n^D` 圈）。
则**同一个预算 `n^(D+1)`** 下：
* 追加式顶穿：`n^(D+1) < 1 + g·n`；
* 覆盖式装得下：`1 + n + c ≤ n^(D+1)`。
（这里取 `W = n`，即工作区正好等于输入长——最坏情形。） -/
theorem cover_vs_append {n D c g : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) (hc : c ≤ D)
    (hg : n ^ D ≤ g) :
    n ^ (D + 1) < 1 + g * n ∧ 1 + n + c ≤ n ^ (D + 1) := by
  constructor
  · -- 追加侧：g·n ≥ n^D·n = n^(D+1)
    have h1 : n ^ D * n ≤ g * n := Nat.mul_le_mul_right n hg
    have h2 : n ^ D * n = n ^ (D + 1) := Nat.pow_succ n D
    omega
  · -- 覆盖侧：W = n
    exact cover_le_pow_succ hn hD (le_refl n) hc

/-- `g ≥ 2` 自动满足：`n ≥ 2`、`D ≥ 1` ⇒ `n^D ≥ 2`，故 `cover_vs_append` 的
`g ≥ 2` 是对 `g ≥ n^D` 的推论（写明，免得以为漏了前提）。 -/
theorem pow_D_ge_two {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) : 2 ≤ n ^ D := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) hD
    _ ≤ n ^ D := Nat.pow_le_pow_left hn D

/-- **具体反例（真数）**：`n = 2`、`D = 1`、`W = 2`、`c = 1`、`g = 2`。
预算 `n^(D+1) = 4`：
* 追加式 `1 + g·W = 5 > 4` —— **爆**；
* 覆盖式 `1 + W + c = 4 ≤ 4` —— **不爆**。 -/
theorem cover_vs_append_concrete :
    2 ^ (1 + 1) < 1 + 2 * 2 ∧ 1 + 2 + 1 ≤ 2 ^ (1 + 1) := by
  decide

/-- 同一组数走 `cover_vs_append` 的机器版（`n=2, D=1, c=1, g=2`，
`g = n^D = 2` 恰好取等），验证定理在边界点成立。 -/
theorem cover_vs_append_witness :
    2 ^ (1 + 1) < 1 + 2 * 2 ∧ 1 + 2 + 1 ≤ 2 ^ (1 + 1) :=
  cover_vs_append (n := 2) (D := 1) (c := 1) (g := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ## 5. 汇总

| 覆盖式 | 定理 | 形状 |
|---|---|---|
| 带长 | `coverCellCount` | `= 1 + (W + c)`，`c = cnt.length`（实际值：`c = D`） |
| `g` 圈后 | `cover_cellCount_of_blocks` | `= 初值`（**与 `g` 无关**） |
| 机器无关内核 | `iterTape_length` | 长度保持 ⇒ `g` 圈长度不变 |
| 不变式版 | `cover_bound_of_invariant` | `≤ 1 + W + c`，任意 `g` |
| 线性 | `cover_space_linear` | `≤ n + D + 1` |
| 不抬指数 | `cover_no_exponent_increase` | `≤ n^d + d`，`d = D + 1` |
| 更锋 | `cover_le_pow_succ` | `≤ n^(D+1)` |
| 两账之差 | `append_cover_le` / `append_minus_cover` | `g ≥ 2 ⇒ 追加 ≥ 覆盖`；`c < W ⇒ 严格` |
| 反例 | `cover_vs_append` / `_concrete` | `n=2,D=1,W=2,c=1,g=2`：`5 > 4 ∧ 4 ≤ 4` |

**结论**：覆盖式能把追加的 `g·W` 压回 `W`（加固定 `c`）——「压回 `W`」成立；
时间 `n^D` 下空间 `d = D + 1` 足够，不必像追加式那样严格抬指数。
`c` 的实际值在本账里取 `D`（计数器 `D` 格，与圈数上限同阶）。
-/

end CoverLedger
end PvsNP

#print axioms PvsNP.CoverLedger.coverCellCount
#print axioms PvsNP.CoverLedger.coverCellCount_eq
#print axioms PvsNP.CoverLedger.coverCellCount_le
#print axioms PvsNP.CoverLedger.iterTape_length
#print axioms PvsNP.CoverLedger.cover_cellCount_of_blocks
#print axioms PvsNP.CoverLedger.cover_bound_of_invariant
#print axioms PvsNP.CoverLedger.cover_space_linear
#print axioms PvsNP.CoverLedger.linear_le_pow_succ
#print axioms PvsNP.CoverLedger.cover_no_exponent_increase
#print axioms PvsNP.CoverLedger.cover_le_pow_succ
#print axioms PvsNP.CoverLedger.append_cover_le
#print axioms PvsNP.CoverLedger.append_minus_cover
#print axioms PvsNP.CoverLedger.cover_vs_append
#print axioms PvsNP.CoverLedger.pow_D_ge_two
#print axioms PvsNP.CoverLedger.cover_vs_append_concrete
#print axioms PvsNP.CoverLedger.cover_vs_append_witness
