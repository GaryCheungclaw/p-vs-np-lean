/-
  PvsNP/HakenSpaceV3.lean — 窗口修正版：`v = (n+1)^2`，`php n` 的全部变元进窗口

  ## 0. 旧版（HakenSpaceFix）的窗口错在哪

  `HakenSpaceFix` 取 `vOf n = n(n+1)`（n+1 只鸽子 × n 个洞）作为「变元数」。
  但 `phpVar p h = Nat.pair p h` 是 **Cantor 配对，二次增长**，编号并不落在
  `0 … n(n+1)-1` 这么小的窗口里：

  * `phpVar 2 1 = 7`，而旧窗口 `(2+1)·2 = 6` —— 变元 7 已经**在窗口外**（一般地
    `phpVar p h` 最大约 `2n² > n²+n = n(n+1)`，n ≥ 2 时必然有变元越窗）；
  * 窗口外的坐标 `toPartial` 恒返回 `none`，永远不被任何限制赋到 `some _`，于是那些
    变元所在的子句「保宽」存留集比 `3^(v-n)` **大**（多出 `3^(越窗变元数)` 倍）；
    `hB`（每条子句宽存留集 ≤ `B = 3^(v-n)`）因此**不成立**——旧文件的 `hB` 是假前提。

  ## 1. 正确的窗口：`v = (n+1)^2`

  `HakenEncode.phpVar_lt_sq` 已证：`p,h ≤ n ⇒ phpVar p h < (n+1)^2`。
  `php n` 的鸽子子句用 `p < n+1, h < n`；洞子句用 `p,q < n+1, h < n`，
  全部满足 `≤ n`，故 **`php n` 的每一个字面量变元都 `< vOf n = (n+1)^2`**
  （本文件 `php_vars_lt_vOf3`）。窗口从此覆盖全部子句变元，不再有窗口外变元。

  比值/结论不变：`hcard` 仍是 `4·3^(v-n)·2^(n/4) ≤ 3^v`，两边同除 `3^(v-n)`
  得 `4·2^(n/4) ≤ 3^n`，与 `v` 的具体取值无关（只用到 `v-n+n = v`）。

  ## 2. 限制族与 noDrop 的诚实计数（对任务书的一处修正）

  窗口有 `v = (n+1)^2 = n(n+1) + (n+1)` 个坐标：

  * **用的** `n(n+1)` 个（`h < n` 的配对，正是 `HakenNoDropCount` 的 `toPartial` 域）；
  * **自由列** `n+1` 个（`h = n` 的配对，不出现在 `php n` 任何子句里）。

  任务书说「noDrop 限制数 = 2^v」。自由列不出现在子句里、也不影响 `pinned`/`μ`，
  每格可取 `none / some false / some true` 三值，所以**真实**计数是

      |noDropSet| = 2^(n(n+1)) · 3^(n+1)   （> 2^v，**不是** 2^v）。

  但 `hno` 仍然成立，而且是被这个更大的数证成的：

      4·|noDrop| = 4·2^(n(n+1))·3^(n+1) ≤ 3^(n(n+1))·3^(n+1) = 3^v
      ⇐ 4·2^(n(n+1)) ≤ 3^(n(n+1))      （n ≥ 2 ⇒ n(n+1) ≥ 6，纯算术）

  任务书里的 `4·2^v ≤ 3^v`（`v ≥ 9`）也照样证了（`four_mul_two_pow_vOf_le`），但它弱于
  真实计数：`2^v ≤ |noDrop|`，方向不对，**不能**单独喂 `hno`；本文件用 `hno_all3`。

  ## 3. 本文件给什么

  * §1 `vOf n = (n+1)^2`；`php_vars_lt_vOf3`：`php n` 的每个子句变元 < `vOf n`。
  * §2 族 `ι3 = (Fin (n(n+1)) → RV) × (Fin (n+1) → RV)`，`rhoOf3` 只读用的坐标；
    `Fintype.card ι3 = 3^v`。
  * §3 `card_noDropSet3 = 2^(n(n+1))·3^(n+1)`、`four_mul_two_pow_vOf_le`、`hno_all3`。
  * §4 `hcard_space3`（`4·3^(v-n)·2^(n/4) ≤ 3^v`）与其 `Fintype.card` 形态。
  * §5 主定理 `php_size_lower_space3 : 2^(n/4) ≤ proofSize π`；
    `hB`（WideSet 线供给）与 `hnotbad` 显式留假设。

  诚实条款：`hB` **未证**，留作假设（WideSet 线；窗口修正后口径自洽：宽 n 子句的
  n 个变元互异且都在窗内，保宽 ⇔ 这 n 格全取 `none`，其余 `v-n` 格任意，恰 `3^(v-n)`）。
  `hnotbad` 同旧文件。零 `sorry`、零新增 `axiom`；只读 import 三个既有文件；只写本文件。
-/

import PvsNP.HakenSpaceFix
import PvsNP.HakenEncode
import PvsNP.HakenNoDropCount

set_option linter.unusedVariables false

namespace PvsNP.HakenSpaceV3

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure

/-! ## §1 窗口 `vOf n = (n+1)^2`，以及 `php n` 的变元全部入窗 -/

/-- 编码使用的窗口宽度：`v = (n+1)^2`（与 `HakenEncode.vOf` 同一定义）。 -/
def vOf (n : ℕ) : ℕ := (n + 1) ^ 2

/-- `n ≤ (n+1)^2`：`hcard` 里 `3^(v-n)·3^n = 3^v` 需要的整除/减法前提。 -/
theorem le_vOf3 (n : ℕ) : n ≤ vOf n := by
  have h : n + 1 ≤ (n + 1) ^ 2 := by
    rw [pow_two]
    calc n + 1 = (n + 1) * 1 := by ring
      _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  calc n ≤ n + 1 := by omega
    _ ≤ (n + 1) ^ 2 := h

/-- 减法恒等式：`v - n + n = v`。 -/
theorem vOf3_sub_add (n : ℕ) : vOf n - n + n = vOf n :=
  Nat.sub_add_cancel (le_vOf3 n)

/-- 单个配对的变元在窗内：`phpVar_lt_sq` 的 `vOf` 写法（直接用 `HakenEncode.phpVar_lt_sq`）。 -/
theorem php_var_lt_vOf3 {p h n : ℕ} (hp : p ≤ n) (hh : h ≤ n) :
    phpVar p h < vOf n := by
  have h := PvsNP.HakenEncode.phpVar_lt_sq hp hh
  simpa [vOf] using h

/-- **§1 主引理：`php n` 的每个子句变元都 `< vOf n`**（不再有窗口外变元）。

    鸽子子句：`p < n+1, h < n`；洞子句：`p,q < n+1, h < n`。
    全部满足 `≤ n`，用 `phpVar_lt_sq`。 -/
theorem php_vars_lt_vOf3 {n : ℕ} {c : Clause} (hc : c ∈ php n) {l : Lit}
    (hl : l ∈ c) : l.1 < vOf n := by
  unfold PvsNP.PHP.php at hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · -- 鸽子子句 `(phpVar p 0 ∨ … ∨ phpVar p (n-1))`
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    unfold PvsNP.PHP.pigeonClause at hl
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
    exact php_var_lt_vOf3 (p := p) (h := h) (n := n)
      (by have := List.mem_range.mp hp; omega)
      (by have := List.mem_range.mp hh; omega)
  · -- 洞子句 `¬(p,h) ∨ ¬(q,h)`
    obtain ⟨h, hh, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have hq' : q < n + 1 := List.mem_range.mp (List.mem_filter.mp hq).1
    unfold PvsNP.PHP.holeClause at hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · exact php_var_lt_vOf3 (p := p) (h := h) (n := n)
        (by have := List.mem_range.mp hp; omega) (by have := List.mem_range.mp hh; omega)
    · exact php_var_lt_vOf3 (p := q) (h := h) (n := n) (by omega)
        (by have := List.mem_range.mp hh; omega)

/-! ## §2 限制族：用的 `n(n+1)` 个坐标 × 自由列的 `n+1` 个坐标 -/

/-- 限制索引：`(用 → RV) × (自由列 → RV)`，基数 `3^(n(n+1))·3^(n+1) = 3^v`。 -/
abbrev iotaOf3 (n : ℕ) : Type :=
  (Fin (n * (n + 1)) → PvsNP.HakenSurvival.RV) ×
    (Fin (n + 1) → PvsNP.HakenSurvival.RV)

/-- 标准限制族：只用「用的坐标」，经 `HakenNoDropCount.toPartial` 铺成 `Partial`
    （自由列不参与任何子句/测度）。 -/
noncomputable def rhoOf3 (n : ℕ) : iotaOf3 n → Partial :=
  fun i => PvsNP.HakenNoDropCount.toPartial i.1

/-- 族的大小：`|ι3| = 3^(n(n+1))·3^(n+1) = 3^((n+1)^2) = 3^v`。 -/
theorem card_iotaOf3 (n : ℕ) : Fintype.card (iotaOf3 n) = 3 ^ vOf n := by
  have h1 : Nat.card (Fin (n * (n + 1)) → PvsNP.HakenSurvival.RV)
      = 3 ^ (n * (n + 1)) := PvsNP.HakenSurvival.card_space (n * (n + 1))
  have h2 : Nat.card (Fin (n + 1) → PvsNP.HakenSurvival.RV)
      = 3 ^ (n + 1) := PvsNP.HakenSurvival.card_space (n + 1)
  rw [← Nat.card_eq_fintype_card]
  unfold iotaOf3 vOf
  rw [Nat.card_prod, h1, h2, ← pow_add]
  congr 1
  ring

/-! ## §3 noDrop 的精确基数与 `hno` -/

/-- noDrop 子类型与「用的部分全非 `some true` × 自由列任意」的乘积双向对应
    （自由列不影响 `μ`，故不约束）。 -/
noncomputable def noDropEquiv (n : ℕ) :
    {i : iotaOf3 n //
        noDropB n (fun _ => (none : Option Bool)) (rhoOf3 n i) = true} ≃
      ({g : Fin (n * (n + 1)) → PvsNP.HakenSurvival.RV // ∀ x, g x ≠ some true} ×
        (Fin (n + 1) → PvsNP.HakenSurvival.RV)) :=
  { toFun := fun i =>
      ⟨⟨i.1.1, (PvsNP.HakenNoDropCount.noDropB_toPartial_iff (n := n)
        (g := i.1.1)).mp i.2⟩, i.1.2⟩
    invFun := fun x =>
      ⟨(x.1.1, x.2), (PvsNP.HakenNoDropCount.noDropB_toPartial_iff (n := n)
        (g := x.1.1)).mpr x.1.2⟩
    left_inv := fun i => by
      apply Subtype.ext
      cases i.1 with
      | mk gu gf => rfl
    right_inv := fun x => by
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · rfl }

/-- **精确计数**：`|noDropSet| = 2^(n(n+1)) · 3^(n+1)`
    （用的坐标各 2 种「非 true」，自由列各 3 种任意）。 -/
theorem card_noDropSet3 (n : ℕ) :
    (noDropSet n (fun _ => (none : Option Bool)) (rhoOf3 n)).card
      = 2 ^ (n * (n + 1)) * 3 ^ (n + 1) := by
  classical
  let ρ₀ : Partial := fun _ => (none : Option Bool)
  have hsp : Nat.card {i : iotaOf3 n // noDropB n ρ₀ (rhoOf3 n i) = true}
      = (noDropSet n ρ₀ (rhoOf3 n)).card :=
    Nat.subtype_card (noDropSet n ρ₀ (rhoOf3 n)) (fun i => by simp [noDropSet])
  rw [← hsp, Nat.card_congr (noDropEquiv n)]
  rw [Nat.card_prod,
      PvsNP.HakenSurvival.card_surv_local (n * (n + 1)) (fun _ => true),
      PvsNP.HakenSurvival.card_space (n + 1)]

/-- 任务书第 2 条的纯算术面：`4·2^v ≤ 3^v`，`v = (n+1)^2 ≥ 9`
    （基例 `4·2^9 = 2048 ≤ 19683 = 3^9`，之后每步 `×2` 对 `×3`）。 -/
theorem four_mul_two_pow_vOf_le (n : ℕ) (hn : 2 ≤ n) :
    4 * 2 ^ vOf n ≤ 3 ^ vOf n := by
  have hv : 6 ≤ vOf n := by
    have h3 : 3 ≤ n + 1 := by omega
    have h9 : 9 ≤ (n + 1) ^ 2 := by
      rw [pow_two]
      calc 9 = 3 * 3 := by norm_num
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul h3 h3
    unfold vOf
    omega
  exact PvsNP.HakenNoDropCount.four_mul_two_pow_le_three_pow_of_ge hv

/-- **`hno_all3`**：标准族上 `4·|noDropSet| ≤ |ι3| = 3^v`（用真实计数，
    自由列的 `3^(n+1)` 两边约掉）。 -/
theorem hno_all3 (n : ℕ) (hn : 2 ≤ n) :
    4 * (noDropSet n (fun _ => (none : Option Bool)) (rhoOf3 n)).card
      ≤ Fintype.card (iotaOf3 n) := by
  have hkey : 4 * 2 ^ (n * (n + 1)) ≤ 3 ^ (n * (n + 1)) :=
    PvsNP.HakenNoDropCount.four_mul_two_pow_le_three_pow_of_ge
      (PvsNP.HakenNoDropCount.six_le_vars hn)
  have hcnt : (noDropSet n (fun _ => (none : Option Bool)) (rhoOf3 n)).card
      = 2 ^ (n * (n + 1)) * 3 ^ (n + 1) := card_noDropSet3 n
  have hcardv : Fintype.card (iotaOf3 n) = 3 ^ (n * (n + 1)) * 3 ^ (n + 1) := by
    rw [card_iotaOf3 n]
    have hexp : vOf n = n * (n + 1) + (n + 1) := by
      unfold vOf
      ring
    rw [hexp, pow_add]
  rw [hcnt, hcardv]
  calc 4 * (2 ^ (n * (n + 1)) * 3 ^ (n + 1))
      = (4 * 2 ^ (n * (n + 1))) * 3 ^ (n + 1) := by rw [← mul_assoc]
    _ ≤ 3 ^ (n * (n + 1)) * 3 ^ (n + 1) := Nat.mul_le_mul_right _ hkey

/-! ## §4 `hcard`：`4·3^(v-n)·2^(n/4) ≤ 3^v` -/

/-- 单句宽存留集的界：`B = 3^(v-n)`。 -/
def bOf3 (n : ℕ) : ℕ := 3 ^ (vOf n - n)

/-- 指数：`t = n/4`。 -/
def tOf3 (n : ℕ) : ℕ := n / 4

/-- **`hcard_space3`**：`4·3^(v-n)·2^(n/4) ≤ 3^v`（`n = 4k`、`k ≥ 2`）。
    两边同除 `3^(v-n)` 即 `4·2^(n/4) ≤ 3^n`；`v` 只经 `v-n+n = v` 进入。 -/
theorem hcard_space3 {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) :
    4 * 3 ^ (vOf n - n) * 2 ^ (n / 4) ≤ 3 ^ vOf n := by
  have harith := PvsNP.HakenSpaceFix.four_mul_two_pow_div_four_le_three_pow hk hn
  calc 4 * 3 ^ (vOf n - n) * 2 ^ (n / 4)
      = 3 ^ (vOf n - n) * (4 * 2 ^ (n / 4)) := by ring
    _ ≤ 3 ^ (vOf n - n) * 3 ^ n := Nat.mul_le_mul_left _ harith
    _ = 3 ^ (vOf n - n + n) := by rw [pow_add]
    _ = 3 ^ vOf n := by rw [Nat.sub_add_cancel (le_vOf3 n)]

/-- `hcard` 的 `Fintype.card` 形态（直接喂主定理）。 -/
theorem hcard_space3_card {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) :
    4 * bOf3 n * 2 ^ tOf3 n ≤ Fintype.card (iotaOf3 n) := by
  have h : 4 * 3 ^ (vOf n - n) * 2 ^ (n / 4) ≤ 3 ^ vOf n := hcard_space3 hk hn
  rw [card_iotaOf3 n]
  simpa [bOf3, tOf3] using h

/-! ## §5 主定理：`2^(n/4) ≤ proofSize π` -/

/-- **PHP 空间口径的 noDrop 下界（条件式，窗口 `v = (n+1)^2`）**：

    `n = 4k`、`k ≥ 2`。若
    * `π` 是 `php n` 的反驳；
    * 每条子句在 `W = n` 口径下的宽存留集 ≤ `B = 3^(v-n)`（`hB`，WideSet 线供给）；
    * 坏集不满员（`hnotbad`），

    则 `2^(n/4) ≤ proofSize π`。

    `hcard` 由 `hcard_space3_card`、`hno` 由 `hno_all3`（真实 noDrop 计数）、
    `hpos` 由 `3^(v-n) > 0` 给出。`hB`、`hnotbad` 全部显式。 -/
theorem php_size_lower_space3 {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {π : ResProof}
    (href : IsRefutation π (php n))
    (hB : ∀ c ∈ clausesOf π,
      (wideSet n (rhoOf3 n) c).card ≤ 3 ^ (vOf n - n))
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n (fun _ => (none : Option Bool)) n π
      (rhoOf3 n)) :
    2 ^ (n / 4) ≤ proofSize π := by
  have hn2 : 2 ≤ n := by omega
  exact PvsNP.HakenWidthWFix.size_lower_of_iteration_noDrop
    (ι := iotaOf3 n) n (fun _ => (none : Option Bool)) n (php n) π (rhoOf3 n)
    (B := 3 ^ (vOf n - n)) (t := n / 4)
    href hB (hcard_space3_card hk hn) (by positivity) (hno_all3 n hn2) hnotbad

/-- 同一主定理的 `bOf3`/`tOf3` 写法（签名与 §4 记号对齐，便于其它文件引用）。 -/
theorem php_size_lower_space3' {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {π : ResProof}
    (href : IsRefutation π (php n))
    (hB : ∀ c ∈ clausesOf π, (wideSet n (rhoOf3 n) c).card ≤ bOf3 n)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n (fun _ => (none : Option Bool)) n π
      (rhoOf3 n)) :
    2 ^ tOf3 n ≤ proofSize π := by
  have h := php_size_lower_space3 hk hn href (fun c hc => hB c hc) hnotbad
  simpa only [tOf3] using h

/-! ## §6 具体数字核对（`#eval`，非证明） -/

-- 旧窗口 3·2 = 6 漏掉 phpVar 2 1 = 7；新窗口 (2+1)^2 = 9 覆盖它
#eval (PvsNP.PHP.phpVar 2 1, (2 + 1) * 2, PvsNP.HakenSpaceV3.vOf 2)
-- 任务书算术面：4·2^9 = 2048 ≤ 19683 = 3^9
#eval (decide (4 * 2 ^ PvsNP.HakenSpaceV3.vOf 2 ≤ 3 ^ PvsNP.HakenSpaceV3.vOf 2))
-- 真实 noDrop 计数（n = 2）：2^6·3^3 = 1728；全族 3^9 = 19683；4·1728 = 6912 ≤ 19683
#eval (2 ^ (2 * 3) * 3 ^ 3, 3 ^ PvsNP.HakenSpaceV3.vOf 2, decide (4 * (2 ^ (2 * 3) * 3 ^ 3) ≤ 3 ^ PvsNP.HakenSpaceV3.vOf 2))
-- n = 8（k = 2）：v = 81；hcard 两边同除 3^73 后 4·2^2 = 16 ≤ 6561 = 3^8
#eval (PvsNP.HakenSpaceV3.vOf 8, 3 ^ 8, 4 * 2 ^ (8 / 4))

end PvsNP.HakenSpaceV3
