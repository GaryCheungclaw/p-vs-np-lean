/-
  PvsNP/ACC0Nondegenerate.lean  —  E12：给 `ACCSATAlgorithm.sizeLimit` 去空洞化

  ## 这个文件补的洞

  E11（`PvsNP/ACC0ToWilliams3.lean` §4.3）机器检验了：

    `ACCSATAlgorithm` 只约束 `correct` 与 `time_spec`，`sizeLimit` 是
    完全自由的字段 —— 存在 `sizeLimit ≡ 0` 的合法实例。因此 W3 主定理里的

      `hSize : ∀ n, Sr n ≤ hAlg.sizeLimit (n ^ c)`

    在旧接口下可以被「门槛恒 0」这种退化实例变成空话（只要 `Sr` 有一处 ≥ 1
    就假；而 `Sr ≡ 0` 又让 `hSize` 变成恒真废话）。

  本文件**不改** `RouteWilliams3.lean`，而是在它上面加一层：

    * `Nondegenerate A`：门槛下界 `1 ≤ sizeLimit n`、单调、上界 `sizeLimit n ≤ 2^n`；
    * 机器检验的反例：旧接口确实允许 `sizeLimit ≡ 0`（`¬ Nondegenerate`）；
    * `Nondegenerate` 本身可居住（玩具实例，防空真）；
    * 在 `Narrow` 规模界下的 `hSize` 传递链（照 E11 的 `hSize_of_bound` 拼），
      并给出一个**不需要额外数值假设**的切片（深度 0）；
    * 诚实账：`Nondegenerate` 只是**必要条件**，不是 `hSize` 的充分条件。

  ## 纪律
  只 import `PvsNP.RouteWilliams3`；零 `sorry` / `admit` / 新增 `axiom`。
  单文件编译：`lake env lean PvsNP/ACC0Nondegenerate.lean`。
-/

import PvsNP.RouteWilliams3

set_option linter.unusedVariables false

namespace PvsNP
namespace ACC0Nondegenerate

open RouteWilliams3

/-! ## §1 非退化谓词

  三条字段的含义：

  * `lower`：门槛至少为 1。这排除 `sizeLimit ≡ 0`，也让「常数规模的
    refute 电路」有一个可用的最小门槛；
  * `mono` ：门槛随变量数单调不减（Williams 的参数里门槛是 `poly(n)`，
    自然单调；写成谓词是为了让接口可检验，而不是默认成立）；
  * `upper`：门槛不超过 `2^n`。这一条是**与时间上界相容**的形式：
    变量数为 `n` 的电路最多有 `2^n` 个可能的真值表/输入，
    门槛超过 `2^n` 的「保证」在 SAT 算法里没有意义（算法不可能在
    `2^n/(n+2)^k` 的时间里逐个检查超过 `2^n` 个候选）。

  注意：这三条**不**蕴含 `hSize`。见 §5 的机器检验反例。 -/

/-- `ACCSATAlgorithm` 的非退化条件：门槛有正下界、单调、且不超过 `2^n`。 -/
structure Nondegenerate {C : CircuitClass} (A : ACCSATAlgorithm C) : Prop where
  /-- 门槛至少为 1（排除 `sizeLimit ≡ 0`）。 -/
  lower : ∀ n : Nat, 1 ≤ A.sizeLimit n
  /-- 门槛单调不减。 -/
  mono : ∀ a b : Nat, a ≤ b → A.sizeLimit a ≤ A.sizeLimit b
  /-- 门槛不超过 `2^n`（与 `2^n/(n+2)^k` 的时间上界相容）。 -/
  upper : ∀ n : Nat, A.sizeLimit n ≤ 2 ^ n

/-- 非退化直接排除「门槛恒 0」。 -/
theorem Nondegenerate.ne_zero {C : CircuitClass} {A : ACCSATAlgorithm C}
    (hA : Nondegenerate A) : ¬ ∀ n : Nat, A.sizeLimit n = 0 := by
  intro h
  have h0 : 1 ≤ A.sizeLimit 0 := hA.lower 0
  rw [h 0] at h0
  exact Nat.not_succ_le_zero 0 h0

/-- 非退化的门槛在每一点都非零。 -/
theorem Nondegenerate.pos {C : CircuitClass} {A : ACCSATAlgorithm C}
    (hA : Nondegenerate A) (n : Nat) : 0 < A.sizeLimit n :=
  Nat.lt_of_lt_of_le (by decide : 0 < 1) (hA.lower n)

/-! ## §2 旧接口允许退化：机器检验的反例

  关键点：下面两个实例在**同一个电路类**上，`time` 与 `decide` 完全一样，
  只有 `sizeLimit` 不同。旧接口两条都收，所以 `sizeLimit` 的退化
  不是「电路类太怪」造成的，而是接口本身没有约束。 -/

/-- 玩具电路类：只有一个电路（`Unit`），恒真、规模 0。
    它足以承载 `correct` / `time_spec` 的证明，又小到能手工检查。 -/
abbrev toyClass : CircuitClass where
  Circuit := fun _ => Unit
  size := fun _ _ => 0
  eval := fun _ _ _ => true
  truthTable := fun n _ => List.replicate (2 ^ n) true
  truthTable_length := by
    intro n c
    simp

/-- 非退化玩具算法：门槛恒 1（满足 `1 ≤ 1 ≤ 2^n`），时间 0。 -/
def toyAlg : ACCSATAlgorithm toyClass where
  sizeLimit := fun _ => 1
  time := fun _ => 0
  saving := 1
  saving_pos := Nat.le_refl 1
  decide := fun _ _ => true
  correct := by
    intro n c _
    constructor
    · intro _
      exact ⟨List.replicate n false, by simp, rfl⟩
    · intro _
      rfl
  time_spec := by
    intro n
    exact Nat.zero_le _

/-- 退化玩具算法：与 `toyAlg` 同 `time` / 同 `decide`，只把门槛改成 0。 -/
def toyAlgZero : ACCSATAlgorithm toyClass where
  sizeLimit := fun _ => 0
  time := fun _ => 0
  saving := 1
  saving_pos := Nat.le_refl 1
  decide := fun _ _ => true
  correct := by
    intro n c _
    constructor
    · intro _
      exact ⟨List.replicate n false, by simp, rfl⟩
    · intro _
      rfl
  time_spec := by
    intro n
    exact Nat.zero_le _

/-- `toyAlg` 满足 `Nondegenerate`（非空性：谓词不是恒假）。 -/
theorem toyAlg_nondegenerate : Nondegenerate toyAlg where
  lower := fun _ => Nat.le_refl 1
  mono := fun _ _ _ => Nat.le_refl 1
  upper := fun n => Nat.one_le_two_pow

/-- `toyAlgZero` 满足旧接口但不满足 `Nondegenerate`。 -/
theorem toyAlgZero_not_nondegenerate : ¬ Nondegenerate toyAlgZero := by
  intro h
  have h0 : 1 ≤ toyAlgZero.sizeLimit 0 := h.lower 0
  simp [toyAlgZero] at h0

/-- **反例定理（机器检验）**：存在满足旧接口、`sizeLimit ≡ 0`、
    因而 `¬ Nondegenerate` 的实例。 -/
theorem exists_degenerate_instance :
    ∃ (C : CircuitClass) (A : ACCSATAlgorithm C),
      (∀ n : Nat, A.sizeLimit n = 0) ∧ ¬ Nondegenerate A :=
  ⟨toyClass, toyAlgZero, fun _ => rfl, toyAlgZero_not_nondegenerate⟩

/-- **接口欠定**：同一个电路类上，`time` 与 `decide` 完全相同的两个实例，
    一个非退化、一个退化。所以 `Nondegenerate` 是记录的性质，
    不是「计算内容」的推论，旧接口无法自动排除退化。 -/
theorem interface_underdetermines :
    toyAlg.time = toyAlgZero.time ∧
    (∀ (n : Nat) (c : toyClass.Circuit n),
      toyAlg.decide n c = toyAlgZero.decide n c) ∧
    Nondegenerate toyAlg ∧ ¬ Nondegenerate toyAlgZero :=
  ⟨rfl, fun _ _ => rfl, toyAlg_nondegenerate, toyAlgZero_not_nondegenerate⟩

/-! ## §3 `hSize` 的传递链（`Narrow` 形态）

  E11 的 `hSize_of_bound` 是纯算术：

      `Sr n ≤ B n` 与 `B n ≤ sizeLimit (n^c)` ⇒ `Sr n ≤ sizeLimit (n^c)`。

  在 `Narrow` 前提（深度 `≤ D`、扇入 `≤ F`）下，E8 的规模界给出
  `B n = (F+1)^D`，于是 `hSize` 归结为一条**数值支配**假设。
  这是 E11 的原样拼法；本文件把它与非退化谓词并排放在一起，
  并补一个不需要数值支配的切片（`D = 0`）。

  诚实提醒：`hdom` 仍然不能从 `Nondegenerate` 推出 —— 非退化只给
  `1 ≤ sizeLimit (n^c) ≤ 2^(n^c)`，不给 `(F+1)^D` 的支配。见 §5。 -/

/-- `hSize` 的 `Narrow` 传递链：`Sr` 被窄性界 `(F+1)^D` 控制，
    且算法门槛支配该界，则 `hSize` 成立。 -/
theorem hSize_of_nondegenerate_narrow
    {C : CircuitClass} (A : ACCSATAlgorithm C) (hA : Nondegenerate A)
    (c F D : Nat) (Sr : Nat → Nat)
    (hNarrow : ∀ n : Nat, Sr n ≤ (F + 1) ^ D)
    (hdom : ∀ n : Nat, (F + 1) ^ D ≤ A.sizeLimit (n ^ c)) :
    ∀ n : Nat, Sr n ≤ A.sizeLimit (n ^ c) := by
  intro n
  exact Nat.le_trans (hNarrow n) (hdom n)

/-- **深度 0 切片**：此时窄性界是 `(F+1)^0 = 1`，非退化的下界
    `1 ≤ sizeLimit` 直接够用，**不需要**任何额外的数值支配假设。
    这是「`Narrow` + `Nondegenerate` 真的能合上」的那一小块。 -/
theorem hSize_of_nondegenerate_narrow_depth_zero
    {C : CircuitClass} (A : ACCSATAlgorithm C) (hA : Nondegenerate A)
    (c F : Nat) (Sr : Nat → Nat)
    (hNarrow : ∀ n : Nat, Sr n ≤ (F + 1) ^ 0) :
    ∀ n : Nat, Sr n ≤ A.sizeLimit (n ^ c) := by
  intro n
  have h1 : Sr n ≤ 1 := by simpa using hNarrow n
  exact Nat.le_trans h1 (hA.lower (n ^ c))

/-- 常数界 `1` 的版本（`hSize` 在 `Sr n ≤ 1` 时的确切形态）。 -/
theorem hSize_of_sr_le_one
    {C : CircuitClass} (A : ACCSATAlgorithm C) (hA : Nondegenerate A)
    (c : Nat) (Sr : Nat → Nat) (hSr : ∀ n : Nat, Sr n ≤ 1) :
    ∀ n : Nat, Sr n ≤ A.sizeLimit (n ^ c) := by
  intro n
  exact Nat.le_trans (hSr n) (hA.lower (n ^ c))

/-- 上界的用处：`hSize` + 非退化 ⇒ `Sr n ≤ 2^(n^c)`。
    换句话说，非退化让 `hSize` **可被反驳**（`Sr` 超过 `2^(n^c)` 时必假），
    这正是去空洞化想要的性质：`hSize` 不再是对任意 `Sr` 都自动成立的废话。 -/
theorem hSize_forces_sr_le_two_pow
    {C : CircuitClass} (A : ACCSATAlgorithm C) (hA : Nondegenerate A)
    (c : Nat) (Sr : Nat → Nat)
    (hSize : ∀ n : Nat, Sr n ≤ A.sizeLimit (n ^ c)) :
    ∀ n : Nat, Sr n ≤ 2 ^ (n ^ c) := by
  intro n
  exact Nat.le_trans (hSize n) (hA.upper (n ^ c))

/-! ## §4 `Nondegenerate` 不够：机器检验的「推不出」反例

  `hSize` 需要的是「`Sr` 被门槛支配」。非退化只保证门槛**非零**，
  不保证门槛**足够大**。下面把这一点钉死：同一个非退化玩具算法，
  取 `Sr ≡ 2`，`hSize` 直接假。 -/

/-- **`Nondegenerate` 不蕴含 `hSize`**：存在非退化算法与 `Sr`，
    使 `Sr` 不被门槛支配。 -/
theorem nondegenerate_not_imply_hSize :
    ∃ (C : CircuitClass) (A : ACCSATAlgorithm C) (Sr : Nat → Nat),
      Nondegenerate A ∧ ¬ ∀ n : Nat, Sr n ≤ A.sizeLimit n := by
  refine ⟨toyClass, toyAlg, fun _ => 2, toyAlg_nondegenerate, ?_⟩
  intro h
  have h0 : 2 ≤ toyAlg.sizeLimit 0 := h 0
  simp [toyAlg] at h0

/-! ## §5 诚实账（哪些仍推不出、为什么）

  1. **`Nondegenerate → hSize` 不成立**，机器检验见
     `nondegenerate_not_imply_hSize`。原因是结构性的：`hSize` 比较
     `Sr`（归约产出的电路规模）与门槛，而门槛只被 `1 ≤ · ≤ 2^n`
     夹住；`Sr` 完全可以大于 `2^n`（例如把 `Sr` 取成常数 2 而门槛取 1）。
     因此 §3 的传递链仍需要一个**数值支配假设** `hdom`。

  2. **`hdom` 不能由 ACC⁰ 语法单独推出**。E8/E11 能给的是
     `size ≤ (n^c+3)^c₀` 或 `(F+1)^D`，但「门槛 ≥ 该界」是算法侧的
     参数选择，不是语法的推论。E11 已如实把它列为条件；本文件没有
     假装它从 `Nondegenerate` 来。

  3. **上界 `sizeLimit n ≤ 2^n` 只是「相容」，不是「由时间界推出」**。
     `time_spec` 给的是 `time n ≤ 2^n/(n+2)^k`；它约束的是运行时间，
     不是被保证正确的电路规模。`sizeLimit ≤ 2^n` 是我们**选定**的
     非退化条件（超过 `2^n` 的保证没有信息量），不是 `time_spec` 的定理。
     真正的联系（「`2^n/(n+2)^k` 步只能覆盖多少候选」）需要成本模型，
     Lean 侧没有。

  4. **单调性没有接进主定理**。`hSize` 只在一个点 `n^c` 上比较，
     用不到 `mono`。保留 `mono` 是因为它是 Williams 参数的自然性质，
     且让 `Nondegenerate` 不至于只是「下界 + 上界」两句话；
     但它在 §3 的证明里确实没有被使用 —— 这是诚实的冗余。

  5. **没有证明「所有有意义的 ACC⁰ SAT 算法都满足 `Nondegenerate`」**。
     本文件只证明：旧接口允许退化实例（§2），新谓词可居住（§2），
     且在新谓词下 `hSize` 至少有一个不需要额外假设的切片（§3 的深度 0）。
     要把 `Nondegenerate` 变成「真实算法自动满足」，需要对
     Williams 的代数化算法做成本/规模分析的形式化 —— 本仓库没有。

  6. **没有改任何既有文件**，也没有把 `Nondegenerate` 接进
     `williams_acc0` 的签名（那需要改 `RouteWilliams3.lean`，被任务禁止）。
     所以本文件是一个**旁挂层**：它证明了洞的存在与最小补法，
     但主定理目前仍用旧的、无约束的 `sizeLimit`。
-/

/-! ## §6 公理自检（编译时打印） -/

#print axioms Nondegenerate.ne_zero
#print axioms Nondegenerate.pos
#print axioms toyAlg_nondegenerate
#print axioms toyAlgZero_not_nondegenerate
#print axioms exists_degenerate_instance
#print axioms interface_underdetermines
#print axioms hSize_of_nondegenerate_narrow
#print axioms hSize_of_nondegenerate_narrow_depth_zero
#print axioms hSize_of_sr_le_one
#print axioms hSize_forces_sr_le_two_pow
#print axioms nondegenerate_not_imply_hSize

end ACC0Nondegenerate
end PvsNP
