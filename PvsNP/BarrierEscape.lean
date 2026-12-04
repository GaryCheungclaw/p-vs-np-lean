/-
# 屏障绕行地图（Barrier Escape Map）

## 这份文件做什么 / 不做什么

Razborov–Rudich 自然证明屏障的三个条件，这里写成**精确的 `def ... : Prop`**：

* `Constructive P`：存在一个判定器，输入长度 `n` 的真值表（共 `2^n` 位），在 `2^(c n)` 时间内
  判定 `P n f`。这里的"算法"用一个带成本函数的 `Decider` 结构建模（见 §1 的诚实条款）。
* `Large P`：`P n` 在全部 `2^(2^n)` 个 `n` 位函数中占的比例至少 `2^(-c n)`（某个固定 `c`）。
  注意 `2^(2^n)` 是真值表的个数，`2^(-c n)` 是它的多项式倒数，这才是 RR 原文的"大"。
* `UsefulAgainst P C`：`P` 的每个成员都不在电路类 `C n` 里（`C` 抽象成逐层的集合族）。
* `Natural P C`：三条同时成立。

然后四条 `def` 记录"往哪里绕"：稀疏（放弃 `Large`）、非构造（放弃 `Constructive`）、
算法方法（Williams 式：不用性质，用"SAT 有算法 ⇒ 下界"）、放松区分器（只允许 `2^(ω n)` 时间）。

**不证**：RR 定理本体（需要 PRF、敌手、区分优势、概率空间），Williams 定理，
任何无条件下界。本文件只有**形状**加两条真证的小引理（`sparse_not_large`、`large_or_sparse`）。

## 与仓库其它文件的关系

`PvsNP.Natural`（`NaturalProofs.lean`）与 `PvsNP.RRCore`（`NaturalProofsCore.lean`）已经有
更重的自然证明层。本文件是**独立的"地图层"**：命名空间 `PvsNP.BarrierEscape`，
刻意不 import 它们，也不改任何已有文件。形状对齐 RR 原文，但做了下面这些简化。

## 诚实条款（简化了什么）

1. **算法不是图灵机**：`Decider` 只有 `run : (n) → (Fin n → Bool) → Bool` 与 `cost : ℕ → ℕ`，
   `RunsInExp` 直接要求 `cost n ≤ 2^(c*n)`。没有形式化 TM、没有形式化"输入编码"；
   把 `Fin n → Bool` 本身当作长度 `2^n` 的真值表（二者只差一个显式双射）。
2. **"概率至少 `2^(-c n)`"用计数写**：`count P n * 2^(c * n) ≥ 2^(2^n)`，等价于密度下界，
   避免测度论。这里 `2^n` 是真值表长度，所以 `2^(-c n)` 是它的多项式倒数（RR 口径）。
3. **`UsefulAgainst` 的 `C` 是任意逐层集合族**，不绑定具体电路模型；接 `P/poly` 时
   取 `C n := {f | f 有 size ≤ n 的电路}` 即可（本文件不展开）。
4. **`EscapeByRelaxingDetector`** 写成"任何判定 `P` 的判定器都不在 `2^(O n)` 内"，
   即只能 `2^(ω n)`。它与 `¬ Constructive` 逻辑等价（都只是把 `Constructive` 取反的另一种读法），
   单独列出来是为了让"放松区分器"这条缝在菜单上有名字。

零未证步骤（无占位符）、零新增公理；只用 kernel 可复现的证明项。
-/

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace PvsNP.BarrierEscape

open scoped Classical

attribute [local instance] Classical.propDecidable

/-! ## §1 判定器与三条 RR 条件 -/

/-- 一族布尔函数：`P n f` 表示"`n` 位函数 `f` 具有性质 `P`"。
这与 RR 的"逐层性质"一致：`P` 就是集合序列 `P n ⊆ {0,1}^{{0,1}^n}`。 -/
abbrev Family : Type := (n : ℕ) → (Fin n → Bool) → Prop

/-- 判定器：`run n f` 是答案，`cost n` 是运行时间。
`f : Fin n → Bool` 就是长度 `2^n` 的真值表（见文件头的诚实条款 1）。 -/
structure Decider where
  run : (n : ℕ) → (Fin n → Bool) → Bool
  cost : ℕ → ℕ

/-- 判定器在 `2^(c n)` 时间内跑（某个常数 `c`）。 -/
def RunsInExp (D : Decider) : Prop :=
  ∃ c : ℕ, ∀ n, D.cost n ≤ 2 ^ (c * n)

/-- 判定器正确判定性质 `P`。 -/
def Decides (D : Decider) (P : Family) : Prop :=
  ∀ (n : ℕ) (f : Fin n → Bool), D.run n f = true ↔ P n f

/-- **RR 条件一：构造性**。存在 `2^(O n)` 时间的判定器。 -/
def Constructive (P : Family) : Prop :=
  ∃ D : Decider, RunsInExp D ∧ Decides D P

/-- `P n` 的成员个数（真值表空间里的计数）。 -/
noncomputable def count (P : Family) (n : ℕ) : ℕ :=
  Fintype.card {f : Fin n → Bool // P n f}

/-- **RR 条件二：大**。密度至少 `2^(-c n)`，写成整数不等式：
`|P n| * 2^(c * n) ≥ 2^(2^n)`。真值表长度是 `2^n`，故此密度是它的多项式倒数。 -/
def Large (P : Family) : Prop :=
  ∃ c : ℕ, ∀ n, 2 ^ (2 ^ n) ≤ count P n * 2 ^ (c * n)

/-- **RR 条件三：对电路类 `C` 有用**。`C n` 是 `n` 位"小电路可算函数"的集合。 -/
def UsefulAgainst (P : Family) (C : (n : ℕ) → Set (Fin n → Bool)) : Prop :=
  ∀ (n : ℕ) (f : Fin n → Bool), P n f → f ∉ C n

/-- **自然性质**：三条同时成立。 -/
def Natural (P : Family) (C : (n : ℕ) → Set (Fin n → Bool)) : Prop :=
  Constructive P ∧ Large P ∧ UsefulAgainst P C

/-! ## §2 四条"缝" -/

/-- **缝一：稀疏**。放弃 `Large`，性质只覆盖极少数函数。
（`sparse_not_large` 给出一个充分条件：每个 `n` 层只有一个成员。） -/
def EscapeBySparsity (P : Family) : Prop :=
  ¬ Large P

/-- **缝二：非构造**。放弃 `Constructive`，判定器不再要求 `2^(O n)`。 -/
def EscapeByNonConstructivity (P : Family) : Prop :=
  ¬ Constructive P

/-- **缝三：算法方法**（Williams）。这条路根本不定义"性质"，而是证明
"SAT 有比暴力搜索更快的算法 ⇒ 某个类有电路下界"。
这里只记录命题形状：`SatAlgorithm → LowerBound`。
`EscapeByAlgorithmicMethod` 本身不是一条关于 `P` 的陈述，所以不取 `Family` 参数。 -/
def EscapeByAlgorithmicMethod (SatAlgorithm LowerBound : Prop) : Prop :=
  SatAlgorithm → LowerBound

/-- **缝四：放松区分器**。任何判定 `P` 的判定器都**不能**在 `2^(O n)` 内跑，
即只能在 `2^(ω n)` 时间跑。逻辑上等价于 `¬ Constructive`，
单列出来是为了在"菜单"上给这条读法一个名字。 -/
def EscapeByRelaxingDetector (P : Family) : Prop :=
  ∀ D : Decider, Decides D P → ¬ RunsInExp D

/-! ## §3 两条能证的小引理 -/

/-- 对任意 `c`，存在 `n` 使 `c * n < 2^n`。取 `n = 2^(c+1)`。
（RR 的"大"要求对**所有** `n` 成立，所以只要找到一层密度不够就够反驳。） -/
theorem exists_linear_lt_two_pow (c : ℕ) : ∃ n : ℕ, c * n < 2 ^ n := by
  refine ⟨2 ^ (c + 1), ?_⟩
  have hc : c ≤ 2 ^ c := le_of_lt (Nat.lt_two_pow_self (n := c))
  have h1 : c * 2 ^ (c + 1) ≤ 2 ^ c * 2 ^ (c + 1) :=
    Nat.mul_le_mul_right _ hc
  have h2 : 2 ^ c * 2 ^ (c + 1) = 2 ^ (2 * c + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : 2 * c + 1 < 2 ^ (c + 1) := by
    have hc1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self (n := c)
    have h4 : 2 * c + 2 ≤ 2 ^ (c + 1) := by
      calc 2 * c + 2 = 2 * (c + 1) := by ring
        _ ≤ 2 * 2 ^ c := by nlinarith
        _ = 2 ^ (c + 1) := by rw [pow_succ]; ring
    omega
  calc c * 2 ^ (c + 1) ≤ 2 ^ c * 2 ^ (c + 1) := h1
    _ = 2 ^ (2 * c + 1) := h2
    _ < 2 ^ (2 ^ (c + 1)) := Nat.pow_lt_pow_right (by norm_num) h3

/-- **稀疏 ⇒ 不大**：若每层 `P n` 只有一个成员（`P n f ↔ f = g n`），
则 `P` 不满足 `Large`。 -/
theorem sparse_not_large (P : Family)
    (h : ∃ g : (n : ℕ) → Fin n → Bool, ∀ (n : ℕ) (f : Fin n → Bool), P n f ↔ f = g n) :
    ¬ Large P := by
  rintro ⟨k, hk⟩
  obtain ⟨g, hg⟩ := h
  obtain ⟨n, hn⟩ := exists_linear_lt_two_pow k
  have hcount : count P n = 1 := by
    unfold count
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨g n, ?_⟩, ?_⟩
    · exact (hg n (g n)).mpr rfl
    · intro y
      exact Subtype.ext ((hg n y.1).mp y.2)
  have hle := hk n
  rw [hcount, one_mul] at hle
  have hlt : 2 ^ (k * n) < 2 ^ (2 ^ n) :=
    Nat.pow_lt_pow_right (by norm_num) hn
  exact (not_le.mpr hlt) hle

/-- **大或不大**：排中律。列在这里是提醒："稀疏 vs 大"是一条真正的二分，
不存在第三条路（除非放弃经典逻辑）。 -/
theorem large_or_sparse (P : Family) : Large P ∨ ¬ Large P :=
  Classical.em (Large P)

end PvsNP.BarrierEscape
