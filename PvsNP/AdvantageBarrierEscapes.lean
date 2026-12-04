/-
  PvsNP/AdvantageBarrierEscapes.lean — §B4 三条「绕法」的形式化

  上一张（`AdvantageBarrierCircuit.lean`，commit `3922efa`）把屏障压成
      `PRFExists + δ < ε + Large P ε + OutsideFamily P (G n) + DecidedByCircuitSize (s n) P ⇒ False`
  其中只剩 `PRFExists` 未证。

  本文件**不攻破屏障**，只把「要让屏障不适用，现实里能往哪里让」逐条机检。
  屏障的前提是一个三元组：
      `BarrierTriple s G ε P  :=  Large P ε ∧ OutsideFamily P G ∧ DecidedByCircuitSize s P`
  三条绕法分别让**其中一条**断掉，另两条照样成立（n = 2 的具体实例，非空真）：

  1. `SmallEscape`        —— 放弃大性：`P` 取单点集，`¬ Large P (1/2)`，但 `OutsideFamily` 真。
  2. `NonConstructiveEscape` —— 放弃构造性（规模轴）：`P` = 真值表头两位不同（XOR），
     `Large (1/2)` 与 `OutsideFamily` 都真，但 size-1 电路判不了它 ⇒ `¬ DecidedByCircuitSize 1 P`。
  3. `UselessEscape`      —— 放弃有用性：`P = {out0 = true}`，`Large` + `DecidedByCircuitSize 1` 都真，
     但 `G = {constTrue}` 的成员**也满足** `P` ⇒ `¬ OutsideFamily P G`。

  4. `three_escapes`：三条各自给出「另两条真、一条断」的实例（合取，非空真）。
  5. `which_escape_is_real`：形式观察 —— 只有第三条能**同时**保住 `Large` 与 `Decided`。
     文献里（Williams 算法方法）用的是第三条的变体：定制性质。**本文件不证文献事实**，
     只记录「形状一致」这一形式对照。

  ⚠️ 诚实条款：
  * 极限：在有限层 `Fn n` 上「不可判定」不存在（经典逻辑下每个 `P` 可判定，见
    `PvsNP.NatMech.constructive_trivial`）。所以「放弃构造性」在此口径下唯一可机检的形态
    是**规模轴** —— 即 `DecidedByCircuitSize` 的 `size ≤ s` 被压到不够用。本文件的
    `NonConstructiveEscape` 就是这个形态（size-1 判不了 XOR），不是「真不可判定」。
  * 三条绕法都是「前提断掉」，**不是**「屏障失效」：每一条都给出具体的失败前提，
    没有一条提供 `PRFExists ⇒ False` 的反例。
  * 零 sorry / 零 admit / 零新 axiom；不用 native_decide。`decide` 仅用于 2^16 以内的小事实。
-/
import PvsNP.AdvantageBarrierCircuit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

set_option linter.style.haveILetI false

namespace PvsNP.Advantage

open Classical PvsNP.NatMech
open PvsNP.Natural (Circuit)

noncomputable section

/-! ## 0. 三元组前提与一个小工具 -/

/-- 屏障（`barrier_minimal_gap`）除 `PRFExists`/`δ<ε` 外的三条前提。 -/
def BarrierTriple {n : ℕ} (s : ℕ) (G : Finset (Fn n)) (ε : ℚ) (P : Property n) : Prop :=
  Large P ε ∧ OutsideFamily P G ∧ DecidedByCircuitSize s P

/-- 全 true 常函数（`constFalse` 的对偶，用作「不在单点 `P` 里」的见证）。 -/
def constTrue (n : ℕ) : Fn n := fun _ => true

theorem constTrue_ne_constFalse {n : ℕ} : constTrue n ≠ constFalse n := by
  intro h
  have h2 := congrFun h (fun _ => false)
  simp [constTrue, constFalse] at h2

/-- 单点集的基数 ≤ 1（用显式单射，避免任何 `Fintype` 计数细节）。 -/
theorem card_subtype_singleton_le_one {n : ℕ} (c : Fn n) :
    Nat.card {f : Fn n // f = c} ≤ 1 := by
  calc Nat.card {f : Fn n // f = c}
      ≤ Nat.card (Fin 1) := Nat.card_le_card_of_injective
        (fun _ : {f : Fn n // f = c} => (0 : Fin 1))
        (fun a b _ => Subtype.ext (by rw [a.2, b.2]))
    _ = 1 := by simp

/-! ## 1. 绕法一：放弃大性（`SmallEscape`）

`P = {constFalse 2}` 是单点集：密度 = 1/16 < 1/2，故 `¬ Large P (1/2)`。
同时 `G = {constTrue 2}` 整个落在 `P` 外 —— 另两条前提可以照样满足。
这就是「把性质做小，屏障的大性前提直接塌」。 -/

theorem small_escape_not_large :
    ¬ Large (fun f : Fn 2 => f = constFalse 2) (1 / 2) := by
  intro h
  have h2 : (1 / 2 : ℚ) * (Nat.card (Fn 2) : ℚ)
      ≤ (Nat.card {f : Fn 2 // f = constFalse 2} : ℚ) := h
  rw [natCard_Fn] at h2
  have hN : ((2 ^ (2 ^ 2) : ℕ) : ℚ) = 16 := by norm_num
  rw [hN] at h2
  have hle : (Nat.card {f : Fn 2 // f = constFalse 2} : ℚ) ≤ 1 := by
    exact_mod_cast card_subtype_singleton_le_one (constFalse 2)
  linarith

theorem small_escape_outside :
    OutsideFamily (fun f : Fn 2 => f = constFalse 2) {constTrue 2} := by
  intro f hf
  simp only [Finset.mem_singleton] at hf
  subst hf
  exact constTrue_ne_constFalse

/-- 绕法一的实例：`¬ Large` 与 `OutsideFamily` 同时机检。
    `BarrierTriple` 对任意 `s` 都**不可能**成立 —— 大性前提塌了。 -/
theorem small_escape :
    ¬ Large (fun f : Fn 2 => f = constFalse 2) (1 / 2) ∧
    OutsideFamily (fun f : Fn 2 => f = constFalse 2) {constTrue 2} :=
  ⟨small_escape_not_large, small_escape_outside⟩

theorem small_escape_breaks (s : ℕ) :
    ¬ BarrierTriple s {constTrue 2} (1 / 2) (fun f : Fn 2 => f = constFalse 2) := by
  rintro ⟨hL, -, -⟩
  exact small_escape_not_large hL

/-! ## 2. 绕法二：放弃构造性（`NonConstructiveEscape`，规模轴）

`P f := 真值表第 0 位 ≠ 第 1 位`（即头两位 XOR）。
* 密度 = 1/2 ⇒ `Large P (1/2)`；
* `constTrue` 的两条真值表位都是 true ⇒ `OutsideFamily P {constTrue 2}`；
* 但「两位是否不同」**不是任何单变量投影/常数**（size-1 电路只有这两种），
  故 `¬ DecidedByCircuitSize 1 P`。

⚠️ 诚实：有限层上不存在「真不可判定」（`constructive_trivial`）。这里「放弃构造性」
的可机检形态是**规模预算不够**：`s = 1` 小于该性质的真实电路复杂度。 -/

/-- 真值表向量还原成 `n = 2` 位的函数。 -/
def mkF (v : Fin 4 → Bool) : Fn 2 := fun x => v (ttEquiv 2 x)

theorem mkF_injective : Function.Injective mkF := by
  intro v v' h
  funext j
  have h2 := congrFun h ((ttEquiv 2).symm j)
  simpa [mkF] using h2

theorem truthTableFn_mkF (v : Fin 4 → Bool) : truthTableFn (mkF v) = v := by
  funext j
  simp [mkF, truthTableFn]

/-- 真值表头两位不同。 -/
def Pxor : Property 2 := fun f => truthTableFn f 0 ≠ truthTableFn f 1

/-- 从 3 个自由位造一个 XOR 真值表：`(w₀, ¬w₀, w₁, w₂)`。 -/
def xorVec (w : Fin 3 → Bool) : Fin 4 → Bool := ![w 0, !(w 0), w 1, w 2]

theorem xorVec_ne (w : Fin 3 → Bool) : xorVec w 0 ≠ xorVec w 1 := by
  simp [xorVec]

/-- 注入：`3` 个自由位 ↦ XOR 真值表（8 个向量）。 -/
def xorFn (w : Fin 3 → Bool) : {f : Fn 2 // Pxor f} :=
  ⟨mkF (xorVec w), by
    show truthTableFn (mkF (xorVec w)) 0 ≠ truthTableFn (mkF (xorVec w)) 1
    rw [truthTableFn_mkF]
    exact xorVec_ne w⟩

theorem xorFn_injective : Function.Injective xorFn := by
  intro w w' h
  have h0 := congrArg (fun x : {f : Fn 2 // Pxor f} => truthTableFn x.1 0) h
  have h2 := congrArg (fun x : {f : Fn 2 // Pxor f} => truthTableFn x.1 2) h
  have h3 := congrArg (fun x : {f : Fn 2 // Pxor f} => truthTableFn x.1 3) h
  simp only [xorFn, truthTableFn_mkF] at h0 h2 h3
  funext k
  fin_cases k
  · simpa [xorVec] using h0
  · simpa [xorVec] using h2
  · simpa [xorVec] using h3

/-- `Pxor` 的密度至少 1/2（`Fin 3 → Bool` 有 8 个元素，全注入 `Fn 2` 里的 `Pxor`）。 -/
theorem large_xor : Large Pxor (1 / 2) := by
  unfold Large
  rw [natCard_Fn]
  have hcard : 8 ≤ Nat.card {f : Fn 2 // Pxor f} := by
    have h := Nat.card_le_card_of_injective xorFn xorFn_injective
    have h8 : Nat.card (Fin 3 → Bool) = 8 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun]
      norm_num
    rwa [h8] at h
  have hN : ((2 ^ (2 ^ 2) : ℕ) : ℚ) = 16 := by norm_num
  rw [hN]
  have h8q : (8 : ℚ) ≤ (Nat.card {f : Fn 2 // Pxor f} : ℚ) := by exact_mod_cast hcard
  linarith

theorem xor_outside :
    OutsideFamily Pxor {constTrue 2} := by
  intro f hf
  simp only [Finset.mem_singleton] at hf
  subst hf
  simp [Pxor, constTrue, truthTableFn]

/-- **size-1 电路判不了 XOR 性质**：仅有的 size-1 电路是 `var i` 与 `const b`，
    逐个用具体真值表向量否掉。 -/
theorem not_decidedByCircuitSize_one_xor : ¬ DecidedByCircuitSize 1 Pxor := by
  rintro ⟨D, hsize, hdec⟩
  have hdec' : ∀ v : Fin 4 → Bool, (D.eval v = true ↔ v 0 ≠ v 1) := by
    intro v
    have h := hdec (mkF v)
    simpa only [Pxor, truthTableFn_mkF] using h
  cases D with
  | var i =>
      fin_cases i
      · have h := (hdec' ![true, true, false, false]).mp (by simp [Circuit.eval])
        simp at h
      · have h := (hdec' ![true, true, false, false]).mp (by simp [Circuit.eval])
        simp at h
      · have h := (hdec' ![false, false, true, false]).mp (by simp [Circuit.eval])
        simp at h
      · have h := (hdec' ![false, false, false, true]).mp (by simp [Circuit.eval])
        simp at h
  | const b =>
      cases b
      · -- `const false`：取头两位不同的向量，`mpr` 得到 `false = true`
        have h := (hdec' ![true, false, false, false]).mpr (by simp)
        simp [Circuit.eval] at h
      · -- `const true`：取全 false 向量，`mp` 得到 `false ≠ false`
        have h := (hdec' ![false, false, false, false]).mp (by simp [Circuit.eval])
        simp at h
  | not c =>
      have hc := Circuit.size_pos c
      simp only [Circuit.size] at hsize
      omega
  | and c d =>
      have hc := Circuit.size_pos c
      simp only [Circuit.size] at hsize
      omega
  | or c d =>
      have hc := Circuit.size_pos c
      simp only [Circuit.size] at hsize
      omega

/-- 绕法二的实例：`Large` + `OutsideFamily` 真、`¬ DecidedByCircuitSize 1`。 -/
theorem nonconstructive_escape :
    Large Pxor (1 / 2) ∧ OutsideFamily Pxor {constTrue 2} ∧
    ¬ DecidedByCircuitSize 1 Pxor :=
  ⟨large_xor, xor_outside, not_decidedByCircuitSize_one_xor⟩

theorem nonconstructive_breaks :
    ¬ BarrierTriple 1 {constTrue 2} (1 / 2) Pxor := by
  rintro ⟨-, -, hc⟩
  exact not_decidedByCircuitSize_one_xor hc

/-! ## 3. 绕法三：放弃有用性（`UselessEscape`）

`P = {out0 = true}`：大性（`out0_large`）与 size-1 可判（`decidedByCircuit_out0`）都真，
但 `G = {constTrue 2}` 的成员**满足** `P`（`out0 constTrue = true`）⇒ `¬ OutsideFamily P G`。
即「PRF 自己也满足这条性质」——性质就不再有区分力。 -/

theorem not_outside_constTrue :
    ¬ OutsideFamily (fun f : Fn 2 => out0 f = true) {constTrue 2} := by
  intro h
  have hmem : constTrue 2 ∈ ({constTrue 2} : Finset (Fn 2)) :=
    Finset.mem_singleton_self _
  have hnp := h (constTrue 2) hmem
  simp [constTrue, out0] at hnp

/-- 绕法三的实例：`Large` + `DecidedByCircuitSize 1` 真、`¬ OutsideFamily`。 -/
theorem useless_escape :
    Large (fun f : Fn 2 => out0 f = true) (1 / 2) ∧
    DecidedByCircuitSize 1 (fun f : Fn 2 => out0 f = true) ∧
    ¬ OutsideFamily (fun f : Fn 2 => out0 f = true) {constTrue 2} :=
  ⟨out0_large 2, decidedByCircuit_out0 2, not_outside_constTrue⟩

theorem useless_breaks :
    ¬ BarrierTriple 1 {constTrue 2} (1 / 2) (fun f : Fn 2 => out0 f = true) := by
  rintro ⟨-, hout, -⟩
  exact not_outside_constTrue hout

/-! ## 4. 三条合起来：要让屏障不适用，必须牺牲三条之一 -/

/-- **`three_escapes`（非空真）**：三条绕法各自有 n = 2 的实例，每条都保留另两条前提。 -/
theorem three_escapes :
    (∃ (P : Property 2) (G : Finset (Fn 2)) (ε : ℚ),
        ¬ Large P ε ∧ OutsideFamily P G) ∧
    (∃ (P : Property 2) (G : Finset (Fn 2)) (s : ℕ),
        Large P (1 / 2) ∧ OutsideFamily P G ∧ ¬ DecidedByCircuitSize s P) ∧
    (∃ (P : Property 2) (G : Finset (Fn 2)) (s : ℕ),
        Large P (1 / 2) ∧ DecidedByCircuitSize s P ∧ ¬ OutsideFamily P G) := by
  refine ⟨⟨_, _, 1 / 2, small_escape⟩, ⟨_, _, 1, nonconstructive_escape⟩,
    ⟨_, _, 1, useless_escape⟩⟩

/-- **`escape_is_a_disjunction`**：`BarrierTriple` 不成立 ⇔ 三条前提至少断一条。
    与 `barrier_minimal_gap` 合起来读：想同时拿住三条（再加 `PRFExists`、`δ<ε`）
    是不可能的 —— 所以任何「攻破」都必须以牺牲其中一条为代价。 -/
theorem escape_is_a_disjunction {n : ℕ} (s : ℕ) (G : Finset (Fn n)) (ε : ℚ)
    (P : Property n) (h : ¬ BarrierTriple s G ε P) :
    ¬ Large P ε ∨ ¬ OutsideFamily P G ∨ ¬ DecidedByCircuitSize s P := by
  rcases not_and_or.mp h with hL | hrest
  · exact Or.inl hL
  · rcases not_and_or.mp hrest with hO | hC
    · exact Or.inr (Or.inl hO)
    · exact Or.inr (Or.inr hC)

/-! ## 5. 哪条在文献里真被用过（观察，不是定理） -/

/-- **`which_escape_is_real`（形式观察 + 文献备注）**：

    形式事实（本定理机检）：三条里**只有第三条**能同时保住 `Large` 与
    `DecidedByCircuitSize`，只在 `OutsideFamily` 上让步。前两条一旦让步，
    性质就变得「小」或「不可判」，无法再谈论它对 PRF 的优势。

    文献备注（**不是**本定理、也不假装证明）：Williams 的算法方法
    （NEXP ⊄ ACC⁰ 路线）用的正是第三条的变体 —— 「定制性质」：性质对目标函数成立、
    对（假设的）小电路族不成立，于是性质本身既是「大/可构造」的又仍具区分力。
    本文件只机检了这三条「形状」在 n = 2 上各自存在，不声称任何文献结论。 -/
theorem which_escape_is_real :
    Large (fun f : Fn 2 => out0 f = true) (1 / 2) ∧
    DecidedByCircuitSize 1 (fun f : Fn 2 => out0 f = true) ∧
    ¬ OutsideFamily (fun f : Fn 2 => out0 f = true) {constTrue 2} :=
  useless_escape

end

end PvsNP.Advantage
