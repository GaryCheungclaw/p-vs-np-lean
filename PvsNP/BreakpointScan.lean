/-
  PvsNP/BreakpointScan.lean — M2b：Williams 链条的参数断点扫描

  ## 这张卡要回答什么

  Williams 链条（`WilliamsTHR.fast_thr_sat_implies_separation` /
  `WilliamsHardened.williams_acc0_hardened`）里有三个自由指数：

  * `d`：算法的规模门槛 `size ≤ n^d`（`FastTHRSATAt` 里的 `∀ d` 那一维）；
  * `k`：SAT 节省指数 `2^n / (n+2)^k`；
  * `c`：见证规模指数 `Sew n = n^c`（引擎里 `m n = n^c`）。

  本文件不证新分离，而是把「哪组 `(d,k,c)` 能让链条走通」变成**三条可直接
  检验的门**，逐条给出证明，然后对 `d = 1..4`、`k = 1..6`、`c = 1..3`
  扫一张表，并给出闭式刻画。

  ## 三条门（每条都有出处，不是随手写的谓词）

  | 门 | 内容 | 出处 |
  |---|---|---|
  | `SavingOK k`   | `1 ≤ k`（否则 `2^n/(n+2)^0 = 2^n`，无严格节省） | `saving_beats_brute` / `no_saving_at_k0` |
  | `TierGapExists c` | 存在 `NT` 使 `NEXP ⊄ NTIME(2^(n^c)/n^c)` | `tierGapExists_iff`（`c ≥ 1` 时 ⟺ `c = 1`） |
  | `SizeOK d c`   | `SrC c n = n^(c+2) ≤ (n^c)^d`（`∀ n ≥ 2`） | `sizeOK_iff`（⟺ `c + 2 ≤ c * d`） |

  `SrC c n = n^(c+2)` 是**标准模型**：`c = 1` 时正是
  `WilliamsArith.arithTableWitness` 的 `Sr n = n^3`、`sizeLimit m = m^3`（`d = 3`）。

  ## 结论（先说结果，见 §5）

  ```
  ChainRuns d k c  ⟺  1 ≤ k ∧ c = 1 ∧ 3 ≤ d        （c ≥ 1 时）
  ```

  也就是说：

  * **`d` 的断点是真的算术断点**：`d ≤ 2` 时无论 `k` 多大、`c` 取几，
    归约电路 `n^(c+2)` 都装不进门槛 `(n^c)^d`（`n^(c+2) ≤ n^(cd) ⟺ c+2 ≤ cd`；
    `c = 1` 时就是 `3 ≤ d`）。**节省再快也救不了类太小。**
  * **`c` 的断点有两层**：
    1. 算术层：`c` 越大 `SizeOK` 越松（`c = 2` 时 `d = 2` 就够），
       所以 `c` 本身不是规模断点；
    2. 模型层：本仓库的 `NEXP` 是**单指数**族（`∃ k, NTIME(2^(n+k+1))`），
       于是对**任何** `NT` 都有 `NEXP ⊆ NTIME(2^(n^2)/n^2)`（`nexp_in_fast_two`
       的一般化 `nexp_in_fast_pow`），`c ≥ 2` 的层级缺口**无条件不存在**；
       只有 `c = 1` 档有模型（`WilliamsHardened.tierGapOne_satisfiable`）。
       ⚠️ 诚实备注：这是**形式化口径的产物**（真数学里非确定时间层级定理
       给出每个 `c` 的缺口），不是 P/NP 层面的数学事实。本文件把它明确写出来，
       不掩盖。
  * **`k` 的断点只是定义**：`k ≥ 1` 是「有节省」的字面意思
    （`k = 0` 时 `2^n/(n+2)^0 = 2^n < 2^n` 为假）。

  ## 纪律
  零 `sorry` / 零 `admit` / 零新增 `axiom`。只 import 已编译模块。
  单文件编译：`lake env lean PvsNP/BreakpointScan.lean`。
-/

import PvsNP.WilliamsHardened

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace BreakpointScan

open PvsNP.RouteWilliams3

/-! ## §1 三个参数与三条门 -/

/-- 见证规模：`Sew n = n^c`（引擎 `m n = n^c` 的同款形状）。 -/
def SewC (c : Nat) : Nat → Nat := fun n => n ^ c

/-- 归约电路规模（标准模型）：`Sr n = n^(c+2)`。
    `c = 1` 时就是 `WilliamsArith.arithTableWitness.Sr = (·)^3`。 -/
def SrC (c : Nat) : Nat → Nat := fun n => n ^ (c + 2)

/-- 门 1：节省指数至少 1（`2^n/(n+2)^k` 必须**严格**小于 `2^n`）。 -/
def SavingOK (k : Nat) : Prop := 1 ≤ k

/-- 门 2：`c` 档的层级缺口**存在**（存在某个 `NT` 使 `NEXP ⊄ NTIME(2^(n^c)/n^c)`）。
    这是引擎里 `hTier : ¬ InFastEv NT (fun n => 2^(n^c)/n^c)` 那一格的可满足性。 -/
def TierGapExists (c : Nat) : Prop :=
  ∃ NT : (Nat → Nat) → BinLang → Prop,
    ¬ PvsNP.WilliamsEngine.InFastEv NT (fun n => 2 ^ (n ^ c) / n ^ c)

/-- 门 3：归约电路 `SrC c` 装得进算法的规模门槛 `(n^c)^d`（逐点 `n ≥ 2` 版）。 -/
def SizeOK (d c : Nat) : Prop := ∀ n : Nat, 2 ≤ n → SrC c n ≤ (n ^ c) ^ d

/-- **链条在这组参数下走通**（三条门全过）。 -/
def ChainRuns (d k c : Nat) : Prop := SavingOK k ∧ TierGapExists c ∧ SizeOK d c

/-! ## §2 门 1（`k`）：严格节省 ⟺ `k ≥ 1`

`k = 0` 时界就是 `2^n` 本身，没有严格性；`k ≥ 1` 时 `(n+2)^k ≥ 2 > 1`，
除法严格降下来。 -/

/-- **`k ≥ 1` ⇒ 严格快于暴力**（`n ≥ 2`）。 -/
theorem saving_beats_brute (k n : Nat) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    2 ^ n / (n + 2) ^ k < 2 ^ n := by
  have hM : 1 < (n + 2) ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    have h1 : 1 ≤ (n + 2) ^ j := Nat.one_le_pow j (n + 2) (by omega)
    nlinarith
  exact Nat.div_lt_self (Nat.two_pow_pos n) hM

/-- **`k = 0` 没有节省**：界恰是 `2^n`，不严格。 -/
theorem no_saving_at_k0 (n : Nat) :
    ¬ (2 ^ n / (n + 2) ^ 0 < 2 ^ n) := by
  simp

/-! ## §3 门 2（`c`）：层级缺口只可能在 `c = 1` 档存在

两半：
* `c ≥ 2` ⇒ **任何** `NT` 都有 `InFastEv`（单指数 `NEXP` 撞上 `2^(n^c)/n^c`）；
* `c = 1` ⇒ 有模型（`WilliamsHardened.tierNT`）。

前半是 `WilliamsHardened.nexp_in_fast_two`（`c = 2` 固定）的 `c ≥ 2` 一般化。 -/

/-- 单指数 `NEXP` 无条件装进**每一档** `2^(n^c)/n^c`（`c ≥ 2`）。

    证明与 `nexp_in_fast_two` 同构：取 `g n = 2^(n+k+1)`，只需
    `2^(n+k+1) · n^c ≤ 2^(n^c)`；`n^c ≤ 2^(c·n)`，且
    `n + k + 1 + c·n ≤ n^c` 对 `n ≥ k + c + 8` 成立
    （`c = 2` 时是 `3n + k + 1 ≤ n²`；`c ≥ 3` 时 `c·n ≤ n²`、`3n² ≤ n³ ≤ n^c`）。 -/
theorem nexp_in_fast_pow (NT : (Nat → Nat) → BinLang → Prop) :
    ∀ c : Nat, 2 ≤ c →
      PvsNP.WilliamsEngine.InFastEv NT (fun n => 2 ^ (n ^ c) / n ^ c) := by
  intro c hc L hL
  obtain ⟨k, hk⟩ := hL
  refine ⟨fun n => 2 ^ (n + k + 1), k + c + 8, hk, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hncpos : 0 < n ^ c := pow_pos hn0 c
  show 2 ^ (n + k + 1) ≤ 2 ^ (n ^ c) / n ^ c
  rw [Nat.le_div_iff_mul_le hncpos]
  -- 目标：`2^(n+k+1) * n^c ≤ 2^(n^c)`
  have hnc2 : n ^ c ≤ 2 ^ (c * n) := by
    have h1 : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
    calc n ^ c ≤ (2 ^ n) ^ c := Nat.pow_le_pow_left h1 c
      _ = 2 ^ (n * c) := by rw [pow_mul]
      _ = 2 ^ (c * n) := by rw [Nat.mul_comm]
  have hbig : n + k + 1 + c * n ≤ n ^ c := by
    rcases Nat.lt_or_ge c 3 with h3 | h3
    · -- `c = 2`：`3n + k + 1 ≤ n²`
      have hc2 : c = 2 := by omega
      subst hc2
      have h4 : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have h1 : 3 * n + k + 1 ≤ 4 * n := by omega
      have h2 : n + k + 1 + 2 * n = 3 * n + k + 1 := by ring
      rw [h2]
      calc 3 * n + k + 1 ≤ 4 * n := h1
        _ ≤ n * n := h4
        _ = n ^ 2 := by ring
    · -- `c ≥ 3`：`n ≤ n²`、`k+1 ≤ n²`、`c·n ≤ n²`、`3n² ≤ n³ ≤ n^c`
      have hn3 : 3 ≤ n := by omega
      have hcn : c ≤ n := by omega
      have hcn2 : c * n ≤ n ^ 2 := by
        calc c * n ≤ n * n := Nat.mul_le_mul_right n hcn
          _ = n ^ 2 := by ring
      have hn2 : n ≤ n ^ 2 := by
        calc n = n * 1 := by ring
          _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
          _ = n ^ 2 := by ring
      have hk1n : k + 1 ≤ n ^ 2 := le_trans (by omega) hn2
      have h3n : 3 * n ^ 2 ≤ n ^ 3 := by
        calc 3 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn3
          _ = n ^ 3 := by ring
      have hpow : n ^ 3 ≤ n ^ c := Nat.pow_le_pow_right hn0 h3
      calc n + k + 1 + c * n = (n + (k + 1)) + c * n := by ring
        _ ≤ (n ^ 2 + n ^ 2) + n ^ 2 := by nlinarith
        _ = 3 * n ^ 2 := by ring
        _ ≤ n ^ 3 := h3n
        _ ≤ n ^ c := hpow
  calc 2 ^ (n + k + 1) * n ^ c
      ≤ 2 ^ (n + k + 1) * 2 ^ (c * n) := Nat.mul_le_mul_left _ hnc2
    _ = 2 ^ (n + k + 1 + c * n) := by rw [← pow_add]
    _ ≤ 2 ^ (n ^ c) := Nat.pow_le_pow_right (by norm_num) hbig

/-- **`c = 1` 档的缺口确实存在**（模型 `tierNT`，`WilliamsHardened` 已证）。 -/
theorem tierGapExists_one : TierGapExists 1 := by
  refine ⟨PvsNP.WilliamsHardened.tierNT, ?_⟩
  have h : (fun n => 2 ^ (n ^ 1) / n ^ 1) = (fun n => 2 ^ n / n) := by
    funext n; rw [pow_one]
  rw [h]
  exact PvsNP.WilliamsHardened.tierGapOne_satisfiable

/-- **门 2 的闭式**（`c ≥ 1`）：层级缺口存在 ⟺ `c = 1`。
    `⇐` 是 `tierNT` 模型；`⇒` 是 `nexp_in_fast_pow`（`c ≥ 2` 时缺口对任何
    `NT` 都不存在）。 -/
theorem tierGapExists_iff (c : Nat) (hc : 1 ≤ c) : TierGapExists c ↔ c = 1 := by
  constructor
  · rintro ⟨NT, hNT⟩
    by_contra hne
    have h2 : 2 ≤ c := by omega
    exact hNT (nexp_in_fast_pow NT c h2)
  · intro h
    subst h
    exact tierGapExists_one

/-! ## §4 门 3（`d`）：`SrC c n ≤ (n^c)^d`（`∀ n ≥ 2`）⟺ `c + 2 ≤ c * d`

两个方向都由幂的严格单调性给出，取 `n = 2` 就够（`2^a ≤ 2^b ⟺ a ≤ b`）。 -/

/-- **门 3 的闭式**：`SizeOK d c ⟺ c + 2 ≤ c * d`。 -/
theorem sizeOK_iff (d c : Nat) (hc : 1 ≤ c) : SizeOK d c ↔ c + 2 ≤ c * d := by
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    -- `h2 : 2^(c+2) ≤ (2^c)^d = 2^(c*d)`
    have hrhs : (2 ^ c) ^ d = 2 ^ (c * d) := by rw [pow_mul]
    have hlhs : SrC c 2 = 2 ^ (c + 2) := rfl
    rw [hlhs, hrhs] at h2
    by_contra hcon
    have hlt : c * d < c + 2 := Nat.lt_of_not_le hcon
    exact absurd h2 (Nat.not_le.mpr (Nat.pow_lt_pow_right (by norm_num) hlt))
  · intro h n hn
    have hpow : n ^ (c + 2) ≤ n ^ (c * d) := Nat.pow_le_pow_right (by omega) h
    calc SrC c n = n ^ (c + 2) := rfl
      _ ≤ n ^ (c * d) := hpow
      _ = (n ^ c) ^ d := by rw [pow_mul]

/-- `d` 断点的真身（`c = 1` 行）：`SizeOK d 1 ⟺ 3 ≤ d`。 -/
theorem sizeOK_one_iff (d : Nat) : SizeOK d 1 ↔ 3 ≤ d := by
  have h := sizeOK_iff d 1 (by norm_num)
  constructor
  · intro hs
    have := h.mp hs
    omega
  · intro hd
    apply h.mpr
    omega

/-- **最反直觉的一行**：`c = 2` 时 `d = 2` 就装得下规模
    （`c + 2 = 4 ≤ 2 * 2`），所以「`d` 太小」不是 `c ≥ 2` 失败的根因。 -/
theorem size_passes_at_d2_c2 : SizeOK 2 2 :=
  (sizeOK_iff 2 2 (by norm_num)).mpr (by norm_num)

/-! ## §5 主刻画

`ChainRuns d k c` 的三条门逐条换成闭式，得到分界。 -/

/-- **必要+充分条件链**：`ChainRuns d k c ⟺ 1 ≤ k ∧ c = 1 ∧ c + 2 ≤ c * d`。 -/
theorem chainRuns_iff (d k c : Nat) (hc : 1 ≤ c) :
    ChainRuns d k c ↔ (1 ≤ k ∧ c = 1 ∧ c + 2 ≤ c * d) := by
  constructor
  · rintro ⟨hk, ht, hs⟩
    exact ⟨hk, (tierGapExists_iff c hc).mp ht, (sizeOK_iff d c hc).mp hs⟩
  · rintro ⟨hk, hc1, hs⟩
    exact ⟨hk, (tierGapExists_iff c hc).mpr hc1, (sizeOK_iff d c hc).mpr hs⟩

/-- **`breakpoint_characterization`**：可行参数组的闭式。

    `ChainRuns d k c ⟺ 1 ≤ k ∧ c = 1 ∧ 3 ≤ d`（`c ≥ 1`）。

    读法：三个断点互相独立，且**都不受另外两个参数影响**：
    * `k = 0` 一定断（无节省）；
    * `c ≥ 2` 一定断（单指数 `NEXP` 没有 `c ≥ 2` 档的层级缺口）；
    * `d ≤ 2` 一定断（`n^3` 装不进 `n^d`），且这与 `k`、`c` 取值无关——
      `k = 6` 的超级 SAT 算法配上 `d = 2` 依然断。 -/
theorem breakpoint_characterization (d k c : Nat) (hc : 1 ≤ c) :
    ChainRuns d k c ↔ (1 ≤ k ∧ c = 1 ∧ 3 ≤ d) := by
  rw [chainRuns_iff d k c hc]
  constructor
  · rintro ⟨hk, hc1, hs⟩
    refine ⟨hk, hc1, ?_⟩
    subst hc1
    simpa using hs
  · rintro ⟨hk, hc1, hd⟩
    refine ⟨hk, hc1, ?_⟩
    subst hc1
    simpa using hd

/-- 推论：`d ≤ 2` 必断（与 `k`、`c` 无关）。 -/
theorem no_chain_below_d3 (d k c : Nat) (hd : d ≤ 2) (hc : 1 ≤ c) :
    ¬ ChainRuns d k c := by
  intro h
  have := (breakpoint_characterization d k c hc).mp h
  omega

/-- 推论：`c ≥ 2` 必断（与 `d`、`k` 无关）。 -/
theorem no_chain_at_c_ge_two (d k c : Nat) (hc : 2 ≤ c) : ¬ ChainRuns d k c := by
  intro h
  have h1 : 1 ≤ c := by omega
  have := (breakpoint_characterization d k c h1).mp h
  omega

/-- 推论：`k = 0` 必断（与 `d`、`c` 无关）。 -/
theorem no_chain_at_k0 (d c : Nat) : ¬ ChainRuns d 0 c := by
  rintro ⟨hk, -, -⟩
  exact absurd hk (by simp [SavingOK])

/-- **链在这组参数下真的走通**：`(d,k,c) = (3,1,1)`——
    正是 `WilliamsArith.arithTableWitness` 所在的那个点。 -/
theorem chainRuns_311 : ChainRuns 3 1 1 := by
  refine ⟨by norm_num [SavingOK], tierGapExists_one, ?_⟩
  intro n _
  have h : SrC 1 n = n ^ 3 := rfl
  rw [h]
  show n ^ 3 ≤ (n ^ 1) ^ 3
  rw [pow_one]

/-- 与已提交的具体算术表对齐：`c = 1`、`d = 3` 的点就是 `arithTableWitness`。 -/
theorem witness_is_the_311_point :
    PvsNP.WilliamsArith.arithTableWitness.c = 1 ∧
    PvsNP.WilliamsArith.arithTableWitness.saving = 1 ∧
    (∀ n : Nat, PvsNP.WilliamsArith.arithTableWitness.Sr n = SrC 1 n) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- 反直觉对照 1：`d = 4`、`k = 6`（最高节省）、`c = 2`——还是断。 -/
theorem max_saving_still_breaks_at_c2 :
    SavingOK 6 ∧ SizeOK 4 2 ∧ ¬ ChainRuns 4 6 2 := by
  refine ⟨by norm_num [SavingOK], ?_, no_chain_at_c_ge_two 4 6 2 (by norm_num)⟩
  intro n hn
  show SrC 2 n ≤ (n ^ 2) ^ 4
  calc SrC 2 n = n ^ 4 := rfl
    _ ≤ n ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = (n ^ 2) ^ 4 := by rw [← pow_mul]

/-- 反直觉对照 2：`d = 1`、`k = 6`、`c = 1`——节省再大也断。 -/
theorem huge_saving_still_breaks_at_d1 :
    SavingOK 6 ∧ ¬ ChainRuns 1 6 1 :=
  ⟨by norm_num [SavingOK], no_chain_below_d3 1 6 1 (by norm_num) (by norm_num)⟩

/-! ## §6 时间侧（`hFits`）不是断点

`hFits`/`hCost` 那两格是 `n + Sew n ≤ 2^(n^c)/(n^c+2)^k` 与
`n + Sew n + time n ≤ 2^n/n`：指数压过多项式，只在**门槛 `N₀`**（数值）
上分界，不在 `(d,k,c)` 上分界。

这里给 `k = 1`（界最宽的一档）的 `∀ c ≥ 1` 证明，并把 `k = 2..6` 交给
§8 的 `#eval` 数值表（一般 `k` 的渐近证明本文件不做，不虚报）。 -/

/-- `hFits` 在 `k = 1` 时对一切 `c ≥ 1` 成立（只要 `n^c ≥ 8`）。 -/
theorem hFits_k1_holds (c n : Nat) (hc : 1 ≤ c) (hn : 8 ≤ n ^ c) :
    n + SewC c n ≤ 2 ^ (n ^ c) / (n ^ c + 2) ^ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
  rw [pow_one]
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [Nat.zero_pow (by omega : 0 < j + 1)] at hn
      omega
    · exact hpos
  have hnle : n ≤ n ^ (j + 1) := by
    calc n = n * 1 := by ring
      _ ≤ n * n ^ j := Nat.mul_le_mul_left n (Nat.one_le_pow j n hn0)
      _ = n ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
  have h2m : n + n ^ (j + 1) ≤ 2 * n ^ (j + 1) := by omega
  have hkey := PvsNP.WilliamsTHR.two_mul_quad_le_pow (n ^ (j + 1)) hn
  rw [Nat.le_div_iff_mul_le (by
    have : 0 < n ^ (j + 1) := pow_pos hn0 _
    omega)]
  show (n + n ^ (j + 1)) * (n ^ (j + 1) + 2) ≤ 2 ^ (n ^ (j + 1))
  calc (n + n ^ (j + 1)) * (n ^ (j + 1) + 2)
      ≤ (2 * n ^ (j + 1)) * (n ^ (j + 1) + 2) := Nat.mul_le_mul_right _ h2m
    _ = 2 * (n ^ (j + 1) * (n ^ (j + 1) + 2)) := by ring
    _ ≤ 2 ^ (n ^ (j + 1)) := hkey

/-! ## §7 扫描表：`d = 1..4`、`k = 1..6`、`c = 1..3`

`ChainRuns` 里有 `∃ NT, ...`（函数空间上的存在量词），**不可判定**，
所以 `#eval` 用一个可判定的闭式代理 `FeasibleClosed`；`feasibleClosed_iff`
机器证明它和 `ChainRuns` 逐点等价（`c ≥ 1` 时），表因此不是「另写一个算法」。 -/

/-- 可判定的闭式代理：`1 ≤ k ∧ c = 1 ∧ c + 2 ≤ c * d`。 -/
def FeasibleClosed (d k c : Nat) : Bool :=
  decide (1 ≤ k) && decide (c = 1) && decide (c + 2 ≤ c * d)

/-- **表与定理一致**：`FeasibleClosed d k c = true ⟺ ChainRuns d k c`（`c ≥ 1`）。 -/
theorem feasibleClosed_iff (d k c : Nat) (hc : 1 ≤ c) :
    FeasibleClosed d k c = true ↔ ChainRuns d k c := by
  unfold FeasibleClosed
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff]
  constructor
  · rintro ⟨⟨hk, hc1⟩, hs⟩
    exact (breakpoint_characterization d k c hc).mpr
      ⟨hk, hc1, by subst hc1; simpa using hs⟩
  · intro h
    obtain ⟨hk, hc1, hd⟩ := (breakpoint_characterization d k c hc).mp h
    exact ⟨⟨hk, hc1⟩, by subst hc1; simpa using hd⟩

/-- 扫描网格：`d = 1..4`、`k = 1..6`、`c = 1..3`（72 组）。 -/
def scanGrid : List (Nat × Nat × Nat) :=
  List.flatMap (fun i =>
    List.flatMap (fun j =>
      List.map (fun l => (1 + i, 1 + j, 1 + l)) (List.range 3)) (List.range 6)) (List.range 4)

/-- 一行的可读输出：`(d, k, c, 可行?, 失败原因)`。 -/
def scanRow (t : Nat × Nat × Nat) : Nat × Nat × Nat × Bool × String :=
  let d := t.1
  let k := t.2.1
  let c := t.2.2
  let ok := FeasibleClosed d k c
  let why :=
    if ok then "OK"
    else if ¬ (1 ≤ k) then "SAVING(k=0)"
    else if c ≠ 1 then "TIER(c>=2)"
    else "SIZE(d<=2)"
  (d, k, c, ok, why)

#eval scanGrid.map scanRow

/-- 可行组数（`d ∈ {3,4}` × `k ∈ 1..6` × `c = 1` = 2·6·1）。 -/
def feasibleCount : Nat :=
  (scanGrid.map scanRow).filter (fun r => r.2.2.2.1) |>.length

#eval feasibleCount
#eval scanGrid.length

/-- 一般版的可行性推论：过门 ⇒ `d ≥ 3 ∧ c = 1`。 -/
theorem feasible_implies (d k c : Nat) (hc : 1 ≤ c) (h : ChainRuns d k c) :
    3 ≤ d ∧ c = 1 := by
  obtain ⟨-, hc1, hd⟩ := (breakpoint_characterization d k c hc).mp h
  exact ⟨hd, hc1⟩

/-- 机器检验：网格 72 组，其中恰好 12 组可行。 -/
theorem scan_summary :
    scanGrid.length = 72 ∧ feasibleCount = 12 := by
  refine ⟨by decide, by decide⟩

/-! ### §7.1 失败行的「为什么」逐条对上（不是「算出来 false」）

三条 `no_chain_*` 定理就是原因表：`d ≤ 2` / `c ≥ 2` / `k = 0`。 -/

/-- 表中失败的每一行**都不是**「行」：它满足的必然条件被某条定理否掉。
    等价说法：`FeasibleClosed = false` ⇒ 链条不走。 -/
theorem scan_failure_reason (d k c : Nat) (hc : 1 ≤ c)
    (hbad : FeasibleClosed d k c = false) : ¬ ChainRuns d k c := by
  intro h
  have hf : FeasibleClosed d k c = true := (feasibleClosed_iff d k c hc).mpr h
  rw [hf] at hbad
  exact Bool.noConfusion hbad

/-! ## §8 数值表：`hFits`（`k = 1..6`、`c = 1..3`）不出现断点

只做数值确认：`n = 8..14`，`n + n^c` 与 `2^(n^c)/(n^c+2)^k`。
（`k = 1` 的全称版是 §6 的 `hFits_k1_holds`；`k ≥ 2` 这里只给数据。） -/

/-- `(n, c, k, 满足?)`（只留布尔，避免打印几百位整数）。 -/
def fitsRow (n c k : Nat) : Nat × Nat × Nat × Bool :=
  let m := n ^ c
  (n, c, k, decide (n + m ≤ 2 ^ m / (m + 2) ^ k))

#eval List.flatMap (fun n =>
    List.flatMap (fun c =>
      List.map (fun k => fitsRow n c k) [1, 2, 3]) [1, 2]) [8, 9, 10, 11, 12, 13, 14]

-- `c = 3`、`n = 8` 时 `m = 512`，`2^512` 超出编译器默认指数阈值；
-- 该档只做小 `n`（`n ≤ 6`）的检查，不在本表里。

/-- **`hFits` 的断点在 `n` 上，不在 `(d,k,c)` 上**：`k = 2`、`c = 1` 时
    `n = 8` 过不了（`16 > 2`），`n = 13` 过了（`26 ≤ 8192/225`）。
    这两行同时是“真的失败”与“真的过”，不是只挑通过行。 -/
theorem hFits_k2_c1_threshold :
    ¬ (8 + 8 ^ 1 ≤ 2 ^ 8 / (8 + 2) ^ 2) ∧
      (13 + 13 ^ 1 ≤ 2 ^ 13 / (13 + 2) ^ 2) := by
  decide

/-- `k = 1` 的样本行全部通过（全称版是 §6 的 `hFits_k1_holds`）。 -/
def fitsDemo : List (Nat × Nat × Nat) :=
  [(8,1,1),(9,1,1),(10,1,1),(12,1,1),(8,2,1),(9,2,1),(10,2,1),(12,2,1)]

/-- 数值确认：这些行全部满足 `hFits`。 -/
theorem fits_demo_ok :
    (fitsDemo.map (fun t => fitsRow t.1 t.2.1 t.2.2)).all (fun r => r.2.2.2) = true := by
  decide

/-! ## §9 收尾审计 -/

#print axioms saving_beats_brute
#print axioms no_saving_at_k0
#print axioms nexp_in_fast_pow
#print axioms tierGapExists_one
#print axioms tierGapExists_iff
#print axioms sizeOK_iff
#print axioms breakpoint_characterization
#print axioms no_chain_below_d3
#print axioms no_chain_at_c_ge_two
#print axioms no_chain_at_k0
#print axioms chainRuns_311
#print axioms feasibleClosed_iff
#print axioms scan_summary
#print axioms hFits_k1_holds
#print axioms hFits_k2_c1_threshold
#print axioms scan_failure_reason

end BreakpointScan
end PvsNP
