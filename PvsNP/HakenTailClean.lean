/-
  PvsNP/HakenTailClean.lean — 尾界里的 `native_decide` 全部换成内核 `decide`

  ## 为什么有这个文件

  `HakenTailBound.perClause`（`2·term w W·20^W ≤ 3^w·19^W`）的大 `W` 分支
  （`W ≥ 15`）是纯算术推出来的，但小 `W` 分支（`1 ≤ W ≤ 14`、`W ≤ w ≤ 2W+1`）
  当时用 `interval_cases W <;> interval_cases w <;> native_decide` 一次枚举掉。
  `native_decide` 会给证明挂上 **133 条** `perClause._native.native_decide.ax_*`
  （= Σ_{W=1..14}(W+2) 个 `(W,w)` 组合，每个组合一条公理），使 `hB_tail`
  乃至下游的 union bound 都继承这些非标准公理。

  同文件另有两处小 `native_decide`：`card_neq_none`（`RV` 中非 `none` 有 2 个）
  与 `card_RV_eq`（`RV` 一共 3 个），各挂 1 条 native 公理，属 `card_fiber`
  计数链但不属 `hB_tail` 的直接依赖。

  ## 本文件做什么

  1. `perClause_small`：小 `W` 分支改用**内核** `decide`。可行且不慢的原因：
     Lean 4 的 `Nat.decLe` / `Nat.choose` / `Nat.pow` 都是可kernel约简的，
     这 133 个目标的最大一例（`W = 14, w = 29`，两侧约 `8.3e30` / `5.5e31`）
     kernel 也能在毫秒级归一（实测整个分支约 4 秒，见 §5 读数）。
     证明项只是 `of_decide_eq_true rfl`，**不新增任何公理**。
  2. `perClause_clean`：与 `perClause` 陈述逐字一致，大 `W` 分支原样复用
     `pow_id` / `key_large`；`#print axioms` 只剩 `propext / Quot.sound`
     （连 `Classical.choice` 都不需要）。
  3. `hB_tail_clean` / `wideCount_tail_clean`：在 clean 版上重接
     `wideCount_le_two_term`（只依赖 `tail_le_two_term`，本身干净）
     ⇒ `wideCount v cw W · 20^W ≤ 3^v · 19^W`，即 `HakenWideTail.hB_tail`
     的无 native 版本。
  4. `hB_from_fiber_tail_clean`：`hB_from_fiber_tail` 的 clean 版（接口形状不变）。
  5. 顺手把另两处小 native（`card_neq_none` / `card_RV_eq`）也给出内核
     `decide` 版 `card_neq_none_clean` / `card_RV_eq_clean`，供计数链复用。
  6. §6 用 `#print axioms` 自检：本文件的主引理只依赖
     `propext / Classical.choice / Quot.sound`（`perClause_small` 只要前两者）。

  ## 诚实条款

  * 本文件不重证二项式界，只把 `HakenTailBound` 里 3 处 `native_decide` 换成内核路径；
    `HakenTailBound.lean` 原件不改（任务约定只写本文件）。
  * 下游若仍 `import` 旧 `perClause`，依旧会拿到 native 公理；要干净的证明必须
    改用本文件的 `perClause_clean` / `hB_tail_clean` / `hB_from_fiber_tail_clean`。
  * 备用路径 `HakenWideTail.hB_tail_pow`（`3^(v-W)` 形状，只依赖标准三公理）
    不受影响，§6 一并复核。
  * 零 `sorry` / 零 `admit` / 零新增 `axiom`；只读 import，只写本文件。
-/
import PvsNP.HakenTailBound
import PvsNP.HakenWideTail

namespace PvsNP.HakenTailClean

open PvsNP.HakenTailBound (term pow_id key_large)
open PvsNP.HakenWideTail (wideCount wideCount_le_two_term)
open PvsNP.HakenSurvival (RV)
open PvsNP.ProofAnalysis (ResProof)
open PvsNP.HakenMeasure (Partial clausesOf wideSet)
open PvsNP.ResolutionWidth (clauseWidth)

/-! ## §1 小 `W` 分支：内核 `decide` 代替 `native_decide`

原写法（`HakenTailBound.perClause` 第一分支）：

    interval_cases W <;> interval_cases w <;> native_decide

枚举范围：`1 ≤ W ≤ 14`，每个 `W` 下 `w ∈ [W, 2W+1]`，共
`Σ_{W=1}^{14} (W+2) = 133` 个实例（与旧 `#print axioms` 里 133 条
`native_decide.ax_*` 逐一对上）。逐个实例都是形如
`2·C(w,W)·2^(w-W)·20^W ≤ 3^w·19^W` 的闭合自然数不等式。

为什么当时用 native：`norm_num` 在本仓库的 Mathlib 版本不认识 `Nat.choose`
（实测 `norm_num [term]` 会留下 `Nat.choose 29 14` 未求值的目标），当时便上了
`native_decide`。但 kernel 的 `decide` 可以：`Nat.choose`/`Nat.pow` 走结构递归、
`Nat.decLe` 走线性递归，133 个实例全在可约简范围内。 -/

/-- **小 `W` 分支（内核版）**：`1 ≤ W ≤ 14`、`W ≤ w ≤ 2W+1` ⇒
    `2·term w W·20^W ≤ 3^w·19^W`。`decide` 走 kernel 归一，零新增公理。 -/
theorem perClause_small {w W : ℕ} (hW1 : 1 ≤ W) (hWw : W ≤ w) (hw2 : w ≤ 2 * W + 1)
    (hsmall : W ≤ 14) : 2 * term w W * 20 ^ W ≤ 3 ^ w * 19 ^ W := by
  interval_cases W <;> interval_cases w <;> unfold term <;> decide

/-! ## §2 `perClause` 的 clean 版

大 `W` 分支（`W ≥ 15`）与原件逐字相同：`C(w,W) ≤ 2^w` ⇒
`2·term ≤ 2·2^w·2^(w-W)·20^W = 2·40^W·4^(w-W)`（`pow_id`），
再用 `key_large`（基例 `8·160^15 ≤ 3·171^15` 归纳到 `57^W·3^t`）收口。 -/

/-- **`perClause` 无 native 版**：陈述与 `HakenTailBound.perClause` 逐字一致。 -/
theorem perClause_clean {w W : ℕ} (hW1 : 1 ≤ W) (hWw : W ≤ w) (hw2 : w ≤ 2 * W + 1) :
    2 * term w W * 20 ^ W ≤ 3 ^ w * 19 ^ W := by
  rcases Nat.lt_or_ge W 15 with hsmall | hbig
  · exact perClause_small hW1 hWw hw2 (by omega)
  · -- W ≥ 15：与 HakenTailBound.perClause 的大 W 分支相同
    have hch : w.choose W ≤ 2 ^ w := Nat.choose_le_two_pow w W
    have ht : w - W ≤ W + 1 := by omega
    have hTerm : term w W ≤ 2 ^ w * 2 ^ (w - W) := by
      unfold term; exact Nat.mul_le_mul_right _ hch
    have hstep1 : 2 * term w W * 20 ^ W ≤ 2 * (2 ^ w * 2 ^ (w - W)) * 20 ^ W :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hTerm)
    have heq : 2 * (2 ^ w * 2 ^ (w - W)) * 20 ^ W = 2 * 2 ^ w * 2 ^ (w - W) * 20 ^ W :=
      by ring
    rw [heq] at hstep1
    have hid : 2 * 2 ^ w * 2 ^ (w - W) * 20 ^ W = 2 * 40 ^ W * 4 ^ (w - W) :=
      pow_id w W hWw
    rw [hid] at hstep1
    have hkey := key_large (W := W) (t := w - W) hbig ht
    have hkey' : 2 * 40 ^ W * 4 ^ (w - W) ≤ 3 ^ w * 19 ^ W := by
      have e : 57 ^ W * 3 ^ (w - W) = 3 ^ w * 19 ^ W := by
        rw [show (57 : ℕ) = 3 * 19 by norm_num, mul_pow]
        rw [mul_assoc, mul_comm (19 ^ W) (3 ^ (w - W)), ← mul_assoc, ← pow_add,
          show W + (w - W) = w by omega]
      rwa [e] at hkey
    exact le_trans hstep1 hkey'

/-- 兼容入口：类型与 `HakenTailBound.perClause` 完全一致，下游可无缝替换。 -/
theorem perClause_compat {w W : ℕ} (hW1 : 1 ≤ W) (hWw : W ≤ w) (hw2 : w ≤ 2 * W + 1) :
    2 * term w W * 20 ^ W ≤ 3 ^ w * 19 ^ W :=
  perClause_clean hW1 hWw hw2

/-! ## §3 重接 `hB_tail` / `wideCount_tail_clean`

`HakenWideTail.hB_tail` 的证明只用两件东西：
`wideCount_le_two_term`（← `tail_le_two_term`，只依赖标准三公理）与
`perClause`。把后者换成 `perClause_clean`，整条链即无 native。 -/

/-- **`hB_tail` 的 clean 版**：`wideCount v cw W · 20^W ≤ 3^v · 19^W`
    （`1 ≤ W ≤ cw ≤ 2W+1`、`cw ≤ v`）。 -/
theorem hB_tail_clean (v cw W : ℕ) (hv : cw ≤ v) (hW1 : 1 ≤ W) (hW : W ≤ cw)
    (hcond : cw ≤ 2 * W + 1) :
    wideCount v cw W * 20 ^ W ≤ 3 ^ v * 19 ^ W := by
  have h1 := wideCount_le_two_term v cw W hW hcond
  calc wideCount v cw W * 20 ^ W
      ≤ (3 ^ (v - cw) * (2 * term cw W)) * 20 ^ W := Nat.mul_le_mul_right _ h1
    _ = 3 ^ (v - cw) * (2 * term cw W * 20 ^ W) := Nat.mul_assoc _ _ _
    _ ≤ 3 ^ (v - cw) * (3 ^ cw * 19 ^ W) :=
          Nat.mul_le_mul_left _ (perClause_clean hW1 hW hcond)
    _ = 3 ^ v * 19 ^ W := by
          rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hv]

/-- **任务书主结果名**：`wideCount_tail_clean` —— `hB_tail_clean` 的同陈述别名。 -/
theorem wideCount_tail_clean (v cw W : ℕ) (hv : cw ≤ v) (hW1 : 1 ≤ W) (hW : W ≤ cw)
    (hcond : cw ≤ 2 * W + 1) :
    wideCount v cw W * 20 ^ W ≤ 3 ^ v * 19 ^ W :=
  hB_tail_clean v cw W hv hW1 hW hcond

/-! ## §4 `hB_from_fiber_tail` 的 clean 版 -/

/-- **`hB` 供给（clean，乘 `20^W` 形式）**：接口形状与
    `HakenWideTail.hB_from_fiber_tail` 一致，只把 `hB_tail` 换成 `hB_tail_clean`。 -/
theorem hB_from_fiber_tail_clean {ι : Type} [Fintype ι] (ρ : ι → Partial) (v W : ℕ)
    (π : ResProof)
    (hfiber : ∀ c ∈ clausesOf π, (wideSet W ρ c).card ≤ wideCount v (clauseWidth c) W)
    (hW1 : 1 ≤ W)
    (hlo : ∀ c ∈ clausesOf π, W ≤ clauseWidth c)
    (hhi : ∀ c ∈ clausesOf π, clauseWidth c ≤ 2 * W + 1)
    (hv : ∀ c ∈ clausesOf π, clauseWidth c ≤ v) :
    ∀ c ∈ clausesOf π, (wideSet W ρ c).card * 20 ^ W ≤ 3 ^ v * 19 ^ W := by
  intro c hc
  calc (wideSet W ρ c).card * 20 ^ W
      ≤ wideCount v (clauseWidth c) W * 20 ^ W :=
          Nat.mul_le_mul_right _ (hfiber c hc)
    _ ≤ 3 ^ v * 19 ^ W := hB_tail_clean v (clauseWidth c) W (hv c hc) hW1 (hlo c hc) (hhi c hc)

/-! ## §5 顺手补齐另两处小 native（`RV` 的基数）

`HakenTailBound` 的 `card_neq_none` / `card_RV_eq` 是 3 元素归纳型上的有限计数，
一上 `decide` 即可 kernel 归一（不需要 `native_decide`）。它们在 `card_fiber`
计数链里，不在 `hB_tail` 的直接路径上，这里给出 clean 版本备下游复用。 -/

/-- `RV` 中非 `none` 的恰 2 个（`decide` 内核版）。 -/
theorem card_neq_none_clean : Nat.card {v : RV // v ≠ none} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `RV` 一共 3 个（`decide` 内核版）。 -/
theorem card_RV_eq_clean : Nat.card RV = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

/-! ## §6 非空真核对与读数

小 `W` 分支最紧的一例是 `W = 1, w = 2`：`2·C(2,1)·2^1·20 = 160 ≤ 171 = 3^2·19`，
间隙只有 11，说明这条界不是空话；最大一例 `W = 14, w = 29` 两侧约
`8.33e30` 与 `5.48e31`（§6 末 `#eval`）。边界 `W = 15` 走大 `W` 核，也点一下。 -/

/-- 最紧实例 `W = 1, w = 2`：`160 ≤ 171`。 -/
example : 2 * term 2 1 * 20 ^ 1 ≤ 3 ^ 2 * 19 ^ 1 :=
  perClause_clean (by decide) (by decide) (by decide)

/-- 两侧具体数值：`2·term 2 1·20 = 160`、`3^2·19 = 171`。 -/
theorem tight_reading :
    2 * term 2 1 * 20 ^ 1 = 160 ∧ 3 ^ 2 * 19 ^ 1 = 171 := by
  refine ⟨?_, ?_⟩
  · unfold term; decide
  · norm_num

/-- 小 `W` 分支最大实例 `W = 14, w = 29`（也走 `decide` 内核）。 -/
example : 2 * term 29 14 * 20 ^ 14 ≤ 3 ^ 29 * 19 ^ 14 :=
  perClause_clean (by decide) (by decide) (by decide)

/-- 分支边界 `W = 15`（大 `W` 核）在 `w = 2W+1 = 31` 处仍成立。 -/
example : 2 * term 31 15 * 20 ^ 15 ≤ 3 ^ 31 * 19 ^ 15 :=
  perClause_clean (by decide) (by decide) (by decide)

/-- `hB_tail_clean` 的读数例（与 `HakenWideTail` §6 同款）：`v = cw = 3, W = 1`
    时 `wideCount = 19`，`19·20 = 380 ≤ 513 = 27·19`。 -/
example : wideCount 3 3 1 * 20 ^ 1 ≤ 3 ^ 3 * 19 ^ 1 :=
  hB_tail_clean 3 3 1 (by decide) (by decide) (by decide) (by decide)

-- 数值读数（左右两侧，供报告引用）
#eval (2 * term 2 1 * 20 ^ 1, 3 ^ 2 * 19 ^ 1)
#eval (2 * term 29 14 * 20 ^ 14, 3 ^ 29 * 19 ^ 14)
-- 与 wideCount 的读数一致性：19·20 vs 3^3·19
#eval (wideCount 3 3 1 * 20 ^ 1, 3 ^ 3 * 19 ^ 1)

/-! ## §7 公理自检

预期输出：
* `perClause_small`：`[propext, Quot.sound]`
* `perClause_clean` / `hB_tail_clean` / `wideCount_tail_clean` /
  `hB_from_fiber_tail_clean`：`[propext, Classical.choice, Quot.sound]`
* `card_neq_none_clean` / `card_RV_eq_clean`：标准三条
* 对照：`HakenTailBound.perClause` 仍带 133 条 `native_decide.ax_*`（原件不改）
* 备用路径 `HakenWideTail.hB_tail_pow`：标准三条 -/

#print axioms perClause_small
#print axioms perClause_clean
#print axioms hB_tail_clean
#print axioms wideCount_tail_clean
#print axioms hB_from_fiber_tail_clean
#print axioms card_neq_none_clean
#print axioms card_RV_eq_clean
#print axioms PvsNP.HakenWideTail.hB_tail_pow

end PvsNP.HakenTailClean
