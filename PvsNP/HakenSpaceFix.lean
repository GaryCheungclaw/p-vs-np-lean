/-
  PvsNP/HakenSpaceFix.lean — 维度修正：限制族必须铺满 `php n` 的**全部**变元 `v = n(n+1)`

  ## 0. 旧版错在哪（维度错误）

  `HakenWidthWFix.php_size_lower_noDrop` 与 `_wip/HakenNoDropWn` 把限制族写成

      ρ : Fin (3 ^ n) → Partial,       B = 2 ^ (n-1)  或  2 ^ n

  这把两个数混为一谈：

  * `n` 是**洞数**（`php n` 有 n+1 只鸽子、n 个洞）；
  * 限制作用的对象却是 `php n` 的**全部变元**，共 `v = n(n+1)` 个（洞 × 鸽子全配对）。

  所以「全三值限制族」的大小是 `3^v = 3^(n(n+1))`，不是 `3^n`。用 `Fin (3^n)` 做索引
  等于声称只有 n 个变元，剩余 `v - n` 个变元从未被限制——计数 `hcard`、`hno` 全建立在
  错误的分母上。一句话：`3^n` 是「n 个变元」的族，`php n` 需要「n(n+1) 个变元」的族。

  ## 1. 为什么 `B = 3^(v-n)`（W = n 时）

  `wideSet W ρ c` 的口径是 `W ≤ clauseWidth (restrictClause (ρ i) c)`。取 W = n：

  * 宽度 n 的子句要「限制后仍宽」，其 n 个变元一个都不能被赋值——
    赋 `some _` 要么把文字删掉（假）要么整句满足（真），宽度立刻掉到 < n；
    只有三值里的 `none` 保住宽度；
  * 于是「让这条子句保持宽」的限制：该子句 n 个变元唯一取 `none`，
    其余 `v - n` 个变元在 3 个值里任意取，计数恰为 `3^(v-n)`。

  这正是 Haken 计数 `3^{v-W}` 在 `W = n` 的值（一般形 `2^W · 3^{v-W}` 里，
  这里口径是 `wideSurvivesB` 的严格 `W ≤ 宽度`，故前因子退化为 1）。
  旧版 `2^n` / `2^(n-1)` 只在族大小也是 `3^n` 的自洽世界里成立，维度一改就不够看。

  ## 2. 本文件给什么

  * §1 记号：`vOf n = n(n+1)`、`iotaOf n = Fin (3^v)`、`bOf n = 3^(v-n)`、`tOf n = n/4`。
  * §2 `hcard_space`：`4 · 3^(v-n) · 2^(n/4) ≤ 3^v`。
    等价于 `4 · 2^(n/4) ≤ 3^n`（两边同除 `3^(v-n)`；`v-n+n = v`）。
    `n = 4k`、`k ≥ 2`：基例 `k = 2` 是 `4·2^2 = 16 ≤ 6561 = 3^8`；
    复用 `HakenIterate.four_mul_two_pow_le_three_pow`（`4·2^(5k) ≤ 3^(4k)`）
    再配 `2^k ≤ 2^(5k)`。
  * §3 `hno_space`：把 `HakenNoDropCount.hno_all`（`4·|noDrop| ≤ 3^v`，`v = n(n+1)`）
    原样搬进本文件的记号。
  * §4 主定理 `php_size_lower_noDrop_space`：喂
    `HakenNoDropCount.size_lower_of_iteration_noDrop_hnoAll`，
    得 `2^(n/4) ≤ proofSize π`；条件 `hB`、`hnotbad` 显式留在签名里。

  ## 3. 诚实条款（还差什么）

  * `hno` 已被本文件（经 `hno_all`）**证掉**：全族上 `4·2^v ≤ 3^v`（`v ≥ 6`）是纯算术。
  * `hB` 仍是**假设**，并且对真实 `php n` 子句**不是自动的**：
    `phpVar p h = Nat.pair p h` 的最大值约 `2n²` 而 `v = n²+n`，当 `n ≥ 2` 时确有
    变元编号 `≥ v`；这些变元不在限制范围内（`toPartial` 在窗口外恒 `none`），
    它们所在文字永不被限制删去，于是那条子句的宽存留集是 `3^(v - j)`（j = 句内
    窗口内变元数），当 `j < n` 时**大于** `3^(v-n)`。所以 `hB` 是要单独处理的
    计数/编码义务（或需要把 `php` 变元编码压进 `Fin v` 后再谈）。
  * `hnotbad`（`¬ BadBound`）是迭代/坏集结构假设，同样原样保留。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；只读 import 三个既有文件；只写本文件。
-/

import PvsNP.HakenWidthWFix
import PvsNP.HakenNoDropCount
import PvsNP.HakenMeasure

namespace PvsNP.HakenSpaceFix

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure

/-! ## §1 记号：`v = n(n+1)`、`ι = Fin (3^v)`、`B = 3^(v-n)`、`t = n/4` -/

/-- 变元数：`v = n(n+1)`（n+1 只鸽子 × n 个洞）。 -/
def vOf (n : ℕ) : ℕ := n * (n + 1)

/-- 全三值限制族：`ι = Fin (3^v)`。（用 `abbrev`，好让 `Fintype`/`DecidableEq` 实例能透出来。） -/
abbrev iotaOf (n : ℕ) : Type := Fin (3 ^ vOf n)

/-- 单句宽存留集的界：`B = 3^(v-n)`（W = n，见文件头 §1 的推导）。 -/
def bOf (n : ℕ) : ℕ := 3 ^ (vOf n - n)

/-- 指数：`t = n/4`。 -/
def tOf (n : ℕ) : ℕ := n / 4

/-- `n ≤ v = n(n+1)`（`n ≥ 0` 时恒真，n = 0 时也取等）。 -/
theorem le_vOf (n : ℕ) : n ≤ vOf n := by
  unfold vOf
  exact Nat.le_mul_of_pos_right n (Nat.succ_pos n)

/-- `v - n + n = v`：`hcard` 里除 `3^(v-n)` 用的恒等式。 -/
theorem vOf_sub_add (n : ℕ) : vOf n - n + n = vOf n :=
  Nat.sub_add_cancel (le_vOf n)

/-- `ι` 的基数就是 `3^v`。 -/
theorem card_iotaOf (n : ℕ) : Fintype.card (iotaOf n) = 3 ^ vOf n :=
  Fintype.card_fin _

/-! ## §2 算术：`4 · 2^(n/4) ≤ 3^n` 与 `hcard_space` -/

/-- `n = 4k`、`k ≥ 2` 时 `4 · 2^(n/4) ≤ 3^n`。
    证明走 `4·2^k ≤ 4·2^(5k) ≤ 3^(4k)`：前者是 `k ≤ 5k` 的单调性，
    后者是既有的 `four_mul_two_pow_le_three_pow`（基例 `k = 2`：`4096 ≤ 6561`）。 -/
theorem four_mul_two_pow_div_four_le_three_pow {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) :
    4 * 2 ^ (n / 4) ≤ 3 ^ n := by
  have hn4 : n / 4 = k := by omega
  rw [hn4, hn]
  calc 4 * 2 ^ k ≤ 4 * 2 ^ (5 * k) :=
        Nat.mul_le_mul_left 4 (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ 3 ^ (4 * k) := PvsNP.HakenIterate.four_mul_two_pow_le_three_pow k hk

/-- **`hcard_space`（任务书第 2 条）**：`4 · 3^(v-n) · 2^(n/4) ≤ 3^v`。
    两边同除 `3^(v-n)` 后就是 `4 · 2^(n/4) ≤ 3^n`（用 `v - n + n = v`）。 -/
theorem hcard_space {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) :
    4 * 3 ^ (vOf n - n) * 2 ^ (n / 4) ≤ 3 ^ vOf n := by
  have hle := le_vOf n
  have harith := four_mul_two_pow_div_four_le_three_pow hk hn
  calc 4 * 3 ^ (vOf n - n) * 2 ^ (n / 4)
      = 3 ^ (vOf n - n) * (4 * 2 ^ (n / 4)) := by ring
    _ ≤ 3 ^ (vOf n - n) * 3 ^ n := Nat.mul_le_mul_left _ harith
    _ = 3 ^ (vOf n - n + n) := by rw [pow_add]
    _ = 3 ^ vOf n := by rw [Nat.sub_add_cancel hle]

/-- `hcard` 的 `Fintype.card` 形态：直接可喂 `size_lower_of_iteration_noDrop`。 -/
theorem hcard_space_card {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) :
    4 * bOf n * 2 ^ tOf n ≤ Fintype.card (iotaOf n) := by
  simpa [bOf, tOf, vOf] using hcard_space hk hn

/-! ## §3 `hno`：`hno_all` 搬进 `v = n(n+1)` 的记号 -/

/-- **`hno_space`**：全三值族上「至多 1/4 的限制 μ 不降」——
    即 `4 · |noDropSet| ≤ |ι| = 3^v`。这就是 `HakenNoDropCount.hno_all`，
    在 `v = n(n+1)` 的记号下原样复述（`rhoOf n` 铺的正是 `3^v` 条限制）。 -/
theorem hno_space (n : ℕ) (hn : 2 ≤ n) :
    4 * (noDropSet n (fun _ => (none : Option Bool))
          (PvsNP.HakenNoDropCount.rhoOf n)).card
      ≤ Fintype.card (iotaOf n) := by
  have h := PvsNP.HakenNoDropCount.hno_all n hn
  have hc : Fintype.card (Fin (3 ^ (n * (n + 1)))) = 3 ^ vOf n := by
    simp [vOf]
  rw [hc] at h
  rw [card_iotaOf]
  exact h

/-- `noDrop` 计数在 `v` 记号下的显式值：`|noDropSet| = 2^v`。
    由 `HakenNoDropCount.card_noDropSet` 直接读出。 -/
theorem card_noDropSet_space (n : ℕ) :
    (noDropSet n (fun _ => (none : Option Bool))
      (PvsNP.HakenNoDropCount.rhoOf n)).card = 2 ^ vOf n := by
  simpa only [vOf] using PvsNP.HakenNoDropCount.card_noDropSet n

/-! ## §4 主定理：`W = n`、`B = 3^(v-n)`、`t = n/4` 的实例化 -/

/-- **PHP 空间口径的 noDrop 下界（条件式）**：

    `n = 4k`、`k ≥ 2`。若
    * `π` 是 `php n` 的反驳；
    * 每条子句在 `W = n` 口径下的宽存留集 ≤ `B = 3^(v-n)`（`v = n(n+1)`）；
    * 坏集不满员（`¬ BadBound n ρ₀ n π ρ`，`ρ = rhoOf n`、`ρ₀ = 空限制`），

    则 `2^(n/4) ≤ proofSize π`。

    `hcard` 由 `hcard_space_card` 给（`4·3^(v-n)·2^(n/4) ≤ 3^v`），
    `hno` 由 `hno_all` 给（`4·|noDrop| ≤ 3^v`），`hpos` 由 `3^(v-n) > 0`。
    条件 `hB`、`hnotbad` 全部显式，不再藏在任何默认值里。 -/
theorem php_size_lower_noDrop_space {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {π : ResProof}
    (href : IsRefutation π (php n))
    (hB : ∀ c ∈ clausesOf π,
      (wideSet n (PvsNP.HakenNoDropCount.rhoOf n) c).card ≤ 3 ^ (vOf n - n))
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n (fun _ => (none : Option Bool)) n π
      (PvsNP.HakenNoDropCount.rhoOf n)) :
    2 ^ (n / 4) ≤ proofSize π := by
  have hn2 : 2 ≤ n := by omega
  exact PvsNP.HakenNoDropCount.size_lower_of_iteration_noDrop_hnoAll
    (n := n) (W := n) (t := n / 4) (B := 3 ^ (vOf n - n)) hn2
    href (fun c hc => hB c hc) (hcard_space_card hk hn) (by positivity) hnotbad

/-- 同一主定理的 `bOf`/`tOf` 写法（签名与 §1 记号对齐，便于其它文件引用）。 -/
theorem php_size_lower_noDrop_space' {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {π : ResProof}
    (href : IsRefutation π (php n))
    (hB : ∀ c ∈ clausesOf π,
      (wideSet n (PvsNP.HakenNoDropCount.rhoOf n) c).card ≤ bOf n)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n (fun _ => (none : Option Bool)) n π
      (PvsNP.HakenNoDropCount.rhoOf n)) :
    2 ^ tOf n ≤ proofSize π := by
  have h := php_size_lower_noDrop_space hk hn href (fun c hc => hB c hc) hnotbad
  simpa only [tOf] using h

/-! ## §5 具体数字核对（`#eval`，非证明） -/

-- n = 8（k = 2）：v = 72；两边同除 3^64 后 4·2^2 = 16 ≤ 6561 = 3^8
#eval (8 * 9, 3 ^ 8, 4 * 2 ^ (8 / 4))
-- n = 8 的 hcard 直接判定：4·3^64·4 ≤ 3^72
#eval (decide (4 * 3 ^ (8 * 9 - 8) * 2 ^ (8 / 4) ≤ 3 ^ (8 * 9)))
-- n = 12（k = 3）：4·2^3 = 32 ≤ 531441 = 3^12
#eval (12 * 13, 3 ^ 12, 4 * 2 ^ (12 / 4))
-- noDrop 计数在 v 记号下的显式值：n = 2 → v = 6，|noDrop| = 64，全族 729
#eval (2 ^ 6, 3 ^ 6, 4 * 2 ^ 6)

end PvsNP.HakenSpaceFix
