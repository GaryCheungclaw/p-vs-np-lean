/-
# E2'：证明复杂度等价（Cook–Krajíček，机器可检验版）

E2（`PvsNP/RouteProofComplexity.lean`）只有
`ef_lower_bound_implies_P_ne_NP`，重量全压在 `hlower : ¬ PolyBounded S` 上，
并且用显式假设 `CRBridge` 把「`TAUT ∈ NP` ⟺ 多项式有界」整体塞进来。
本文件把那条桥**拆开、逐方向证明**，接在 E9（真 `Formula` / `eval` / `Tautology`
/ `ProofSystem` / `PolyBounded`）与 E13（真 `NP`、`coNP`、`TAUT ∈ coNP`）之上。

## 结果

1. `PolysizeProofSystem : Prop := ∃ S, PolyBounded S`（存在多项式有界的证明系统）。
2. **方向一（无条件）** `NP_eq_coNP_implies_polysize`：
   `NP = coNP` ⇒ 存在多项式有界的证明系统。
   构造即 Cook 的构造：`NP = coNP` + `TAUT ∈ coNP` ⇒ `TAUT ∈ NP`；
   `TAUT ∈ NP` 给出的验证者 `(W, check, wlen)` 直接就是一个证明系统
   （证明 = 见证，长度 = 见证长度），其多项式界原样搬过来。
3. **方向二（无条件，正确形式）** `NP_TAUT_of_polysize`：
   存在多项式有界的证明系统 ⇒ `TAUT ∈ NP`。
   短证明就是短证书，检查器 `S.check` 就是 NP 验证器；可靠性由 `S.sound` 承重。
   这是「短证明可被 NP 机器验证」的机器检验版。
4. **缺口那一条（逐字）**：`TAUT ∈ NP ⇒ NP = coNP` 需要
   **`TAUT` 是 coNP 完全问题（Cook–Levin）+ `NP` 对多项式时间归约封闭**。
   本抽象层没有归约、没有时间，所以这一条以显式假设 `CookLevinTAUT` 出现，
   形如 `NP TAUT → ∀ L, coNP L → NP L`（即 `TAUT ∈ NP ⇒ coNP ⊆ NP`）。
   有了它，`coNP ⊆ NP` 与 `NP ⊆ coNP` 两边都成立（见 `NP_eq_coNP_of_CookLevin`）。
5. 合成：`proof_system_iff_NP_eq_coNP (hCook) : NP = coNP ↔ PolysizeProofSystem`。
6. **非平凡实例**：`emVar0 = x₀ ∨ ¬x₀`、`emVar2 = x₂ ∨ ¬x₂`，
   在 `enumSystem`（真值表枚举）下 `#eval`：最短被接受证明长度分别是 **1** 和 **3**
   （`x₀ ∨ ¬x₀` 在 `p = 0` 被拒、`p = 1` 被接受；`x₂ ∨ ¬x₂` 在 `p ≤ 2` 被拒、
   `p = 3` 被接受），并且有机器检验的下界定理
   `∀ p, enumCheck emVar0 p = true → 1 ≤ p`（`emVar2` 对应 `3 ≤ p`）。
7. **诚实账（重要，见 §6）**：本抽象层里 `PolysizeProofSystem` **无条件成立**
   （`enumSystem` 见证，`polysize_unconditional`）。因此真正的 Cook–Krajíček
   等价不能只用 `PolyBounded` 陈述，还必须要求「检查器多项式时间可算」——
   后者本文件不形式化。文件里把这条退化事实也做成定理，避免读者误读结论。

## 纪律

零 `sorry` / 零 `admit` / 零新增 `axiom`；只依赖 `PvsNP.CoNPReal`（其自身只依赖
核心 + `propext` / `Classical.choice` / `Quot.sound`）。
-/

import PvsNP.CoNPReal

set_option autoImplicit false

namespace PvsNP.ProofComplexityEquiv

open PvsNP.ProofSystemReal
open PvsNP.CoNPReal
open Formula

/-! ## 1. 多项式有界证明系统 -/

/-- 存在一个证明系统，使每个重言式都有长度 `≤ (|f|+1)^c + c` 的、
被其检查器**接受**的证明（`PolyBounded` 逐字取自 E9，`Tautology` 是真的语义）。 -/
def PolysizeProofSystem : Prop := ∃ S : ProofSystem, PolyBounded S

/-! ## 2. 方向一：`NP = coNP ⇒ 存在多项式有界证明系统`

`TAUT ∈ NP` 由一个验证者 `V = (W, check, wlen)` 见证。把 `V` 读成证明系统：
证明对象 = 见证，检查器 = `V.check`，长度 = `V.wlen`。三件事逐条对上：
可靠性（`V.check` 接受 ⇒ `TAUT`）、完备性（每个重言式有被接受的见证）、
长度多项式界。 -/

/-- 把「`TAUT` 的 NP 验证者」读成证明系统。`length` 只取见证长度。 -/
def proofSystemOfVerifier (V : Verifier)
    (hsound : ∀ (f : Formula) (w : V.W), V.check f w = true → Tautology f) :
    ProofSystem where
  Proof := V.W
  check := V.check
  sound := hsound
  length := fun _ w => V.wlen w

/-- **`TAUT ∈ NP` ⇒ 存在多项式有界证明系统**（Cook 构造，机器检验）。 -/
theorem polysize_of_NP_TAUT (h : NP TAUT) : PolysizeProofSystem := by
  obtain ⟨V, hsound, hcomplete, hbound⟩ := h
  refine ⟨proofSystemOfVerifier V hsound, ?_⟩
  obtain ⟨c, hc⟩ := hbound
  refine ⟨c, ?_⟩
  intro f hf
  obtain ⟨w, hacc⟩ := hcomplete f hf
  exact ⟨w, hacc, hc f w hacc⟩

/-- 补两次回到原语言（`Language = Formula → Prop` 上的函数相等）。 -/
theorem compl_compl_eq (L : Language) : compl (compl L) = L := by
  funext f
  apply propext
  constructor
  · intro h
    exact Classical.byContradiction (fun hx => h hx)
  · intro hf h
    exact h hf

/-- **方向一（主形式）**：`NP = coNP ⇒ 存在多项式有界证明系统`。
入口用 E13 的无条件定理 `taut_in_coNP : coNP TAUT`。 -/
theorem NP_eq_coNP_implies_polysize (h : NP = coNP) : PolysizeProofSystem := by
  apply polysize_of_NP_TAUT
  rw [h]
  exact taut_in_coNP

/-! ## 3. 方向二（可证的部分）：多项式有界 ⇒ `TAUT ∈ NP`

`PolyBounded S` 说的是「每个重言式都有一个短的、被 `S.check` 接受的证明」。
把这句直接读成 NP：见证 = 证明，验证者 = `S.check`，`S.sound` 提供
「接受 ⇒ 重言式」。为避免把 `wlen` 的公式依赖抹掉，见证取 `(f, p)` 对，
检查器同时核对公式一致与长度界 —— 这样 `PolyWitnessBound` 是真的成立的，
而不是把长度界塞进见证的定义里。 -/

/-- 证明系统 + 长度上界常数 `c` 读成验证器：
见证是「公式 + 该公式的证明」；检查器除了 `S.check` 还核对公式一致性与长度界。 -/
def verifierOfProofSystem (S : ProofSystem) (c : Nat) : Verifier where
  W := Formula × S.Proof
  check := fun g w =>
    decide (g = w.1) && S.check w.1 w.2 &&
      decide (S.length w.1 w.2 ≤ (Formula.size w.1 + 1) ^ c + c)
  wlen := fun w => S.length w.1 w.2

/-- 该检查器可靠：接受 ⇒ 公式相等 ⇒ `S.sound`。 -/
theorem verifierOfProofSystem_sound (S : ProofSystem) (c : Nat)
    {g : Formula} {w : Formula × S.Proof}
    (h : (verifierOfProofSystem S c).check g w = true) : Tautology g := by
  simp only [verifierOfProofSystem, Bool.and_eq_true] at h
  obtain ⟨⟨hg, hacc⟩, _hlen⟩ := h
  have hgf : g = w.1 := of_decide_eq_true hg
  rw [hgf]
  exact S.sound w.1 w.2 hacc

/-- 该检查器完备：短证明（长度界用同一个 `c`）就是被接受的见证。 -/
theorem verifierOfProofSystem_complete (S : ProofSystem) (c : Nat)
    (hc : ∀ f : Formula, Tautology f →
      ∃ p : S.Proof, S.check f p = true ∧
        S.length f p ≤ (Formula.size f + 1) ^ c + c)
    {f : Formula} (hf : Tautology f) :
    ∃ w : Formula × S.Proof, (verifierOfProofSystem S c).check f w = true := by
  obtain ⟨p, hacc, hlen⟩ := hc f hf
  refine ⟨⟨f, p⟩, ?_⟩
  simp [verifierOfProofSystem, hacc, hlen]

/-- 该验证者满足见证长度的多项式界（常数就是 `PolyBounded` 的 `c`）。 -/
theorem verifierOfProofSystem_polyBound (S : ProofSystem) (c : Nat) :
    PolyWitnessBound (verifierOfProofSystem S c) := by
  refine ⟨c, ?_⟩
  intro g w h
  have h' := h
  simp only [verifierOfProofSystem, Bool.and_eq_true] at h'
  obtain ⟨⟨hg, _hacc⟩, hlen⟩ := h'
  have hgf : g = w.1 := of_decide_eq_true hg
  show S.length w.1 w.2 ≤ (Formula.size g + 1) ^ c + c
  rw [hgf]
  exact of_decide_eq_true hlen

/-- 防退化（一）：构造出的验证者**不接受**任何公式为 `⊥` 的见证 ——
它依赖 `S.sound`，把「接受 ⇒ 重言式」这条真的用上了。 -/
theorem verifierOfProofSystem_rejects_falsum (S : ProofSystem) (c : Nat)
    (w : Formula × S.Proof) :
    (verifierOfProofSystem S c).check falsum w ≠ true := by
  intro h
  have hT : Tautology (falsum : Formula) := verifierOfProofSystem_sound S c h
  exact not_tautology_bot hT

/-- 防退化（二）：构造出的验证者也不接受非重言式 `x₀` 的任何见证。 -/
theorem verifierOfProofSystem_rejects_var0 (S : ProofSystem) (c : Nat)
    (w : Formula × S.Proof) :
    (verifierOfProofSystem S c).check (var 0) w ≠ true := by
  intro h
  have hT : Tautology (var 0) := verifierOfProofSystem_sound S c h
  exact not_taut_var_zero hT

/-- **多项式有界 ⇒ `TAUT ∈ NP`**（短证明即短证书；机器检验，无条件）。 -/
theorem NP_TAUT_of_polysize (h : PolysizeProofSystem) : NP TAUT := by
  obtain ⟨S, c, hc⟩ := h
  refine ⟨verifierOfProofSystem S c, ?_, ?_, ?_⟩
  · intro g w hw
    exact verifierOfProofSystem_sound S c hw
  · intro f hf
    exact verifierOfProofSystem_complete S c hc hf
  · exact verifierOfProofSystem_polyBound S c

/-- 两个方向合成的无条件形式：`TAUT ∈ NP ⟺ 存在多项式有界证明系统`。 -/
theorem NP_TAUT_iff_polysize : NP TAUT ↔ PolysizeProofSystem :=
  ⟨polysize_of_NP_TAUT, NP_TAUT_of_polysize⟩

/-! ## 4. 缺口：`TAUT ∈ NP ⇒ NP = coNP`

逐字缺的是 **`TAUT` 是 coNP 完全问题（Cook–Levin）加上 `NP` 对多项式时间归约封闭**。
本抽象层里没有归约、没有时间，所以不能证。它的最小可用形式是
「`TAUT ∈ NP` ⇒ `coNP ⊆ NP`」，作为显式假设 `CookLevinTAUT` 出现。
（有了这一条，`NP ⊆ coNP` 也自动成立，见下面的证明。）

**注意**：在没有「检查器多项式时间可算」的情况下，这条假设在本模型里非常强 ——
因为 `PolysizeProofSystem` 无条件成立（§6），`NP TAUT` 也就无条件成立，
于是 `CookLevinTAUT` 一给出来就直接得到 `NP = coNP`。这不是偷结论：
它恰好说明真正的 Cook–Krajíček 等价必须带「多项式时间可检查」。
-/

/-- Cook–Levin 桥（显式假设）：`TAUT ∈ NP` ⇒ `coNP ⊆ NP`。
标准证明：`TAUT` 是 coNP 完全问题 + `NP` 对多项式时间归约封闭。 -/
def CookLevinTAUT : Prop := NP TAUT → ∀ L : Language, coNP L → NP L

/-- `TAUT ∈ NP` + Cook–Levin 桥 ⇒ `NP = coNP`。 -/
theorem NP_eq_coNP_of_CookLevin (hCook : CookLevinTAUT) (h : NP TAUT) :
    NP = coNP := by
  have hsub : ∀ L : Language, coNP L → NP L := hCook h
  funext L
  apply propext
  constructor
  · -- `NP L → coNP L`，即 `NP L → NP (Lᶜ)`；用 `coNP (Lᶜ) ↔ NP L`。
    intro hL
    have hc : coNP (compl L) := by
      show NP (compl (compl L))
      rw [compl_compl_eq L]
      exact hL
    exact hsub (compl L) hc
  · intro hL
    exact hsub L hL

/-- Cook 定理的机器检验形式：`NP = coNP ⟺ TAUT ∈ NP`（在 `hCook` 之下）。 -/
theorem NP_eq_coNP_iff_NP_TAUT (hCook : CookLevinTAUT) :
    (NP = coNP ↔ NP TAUT) := by
  constructor
  · intro hEq
    rw [hEq]
    exact taut_in_coNP
  · intro h
    exact NP_eq_coNP_of_CookLevin hCook h

/-- **主定理（Cook–Krajíček 等价）**：
`NP = coNP` 当且仅当存在多项式有界的证明系统。
* `⇒` 方向无条件（§2）；
* `⇐` 方向用 `TAUT` 的 coNP 完全性（`hCook`，显式标注的唯一外部事实）。 -/
theorem proof_system_iff_NP_eq_coNP (hCook : CookLevinTAUT) :
    (NP = coNP ↔ PolysizeProofSystem) := by
  rw [NP_eq_coNP_iff_NP_TAUT hCook]
  exact NP_TAUT_iff_polysize

/-! ## 5. 非平凡实例：具体公式 + `enumSystem` + `#eval` 最短证明长度

`enumSystem`（E9）：证明 = 枚举的变元个数 `p`，检查器
`enumCheck f p = varsBelow f p && (assigns p).all (eval · f)`，
长度 = `p`。最短被接受证明长度 = 需要覆盖的最大变元下标 + 1。 -/

/-- `x₀ ∨ ¬x₀`：重言式，最大变元下标 0。 -/
def emVar0 : Formula := disj (var 0) (neg (var 0))

/-- `x₂ ∨ ¬x₂`：重言式，最大变元下标 2。 -/
def emVar2 : Formula := disj (var 2) (neg (var 2))

theorem enumCheck_emVar0_zero : enumCheck emVar0 0 = false := by rfl
theorem enumCheck_emVar0_one : enumCheck emVar0 1 = true := by rfl
theorem enumCheck_emVar2_two : enumCheck emVar2 2 = false := by rfl
theorem enumCheck_emVar2_three : enumCheck emVar2 3 = true := by rfl

/-- 被检查器接受 ⇒ 变元上界检查通过。 -/
theorem varsBelow_of_enumCheck {f : Formula} {p : Nat} (h : enumCheck f p = true) :
    Formula.varsBelow f p = true := by
  rw [enumCheck, Bool.and_eq_true] at h
  exact h.1

/-- `emVar0` 的最短被接受证明长度是 `1`（下界方向，机器检验）。 -/
theorem shortest_emVar0 : ∀ p, enumCheck emVar0 p = true → 1 ≤ p := by
  intro p h
  have hv : Formula.varsBelow emVar0 p = true := varsBelow_of_enumCheck h
  simp only [emVar0, Formula.varsBelow] at hv
  rw [Bool.and_eq_true] at hv
  have h0 : 0 < p := of_decide_eq_true hv.1
  omega

/-- `emVar2` 的最短被接受证明长度是 `3`（下界方向，机器检验）。 -/
theorem shortest_emVar2 : ∀ p, enumCheck emVar2 p = true → 3 ≤ p := by
  intro p h
  have hv : Formula.varsBelow emVar2 p = true := varsBelow_of_enumCheck h
  simp only [emVar2, Formula.varsBelow] at hv
  rw [Bool.and_eq_true] at hv
  have h2 : 2 < p := of_decide_eq_true hv.1
  omega

/-- 非重言式 `x₀` 在 `enumSystem` 下**没有**任何长度的证明（利用可靠性）。 -/
theorem enumCheck_var0_false (p : Nat) : enumCheck (var 0) p = false := by
  cases h : enumCheck (var 0) p with
  | false => rfl
  | true => exact absurd (enumCheck_sound h) not_taut_var_zero

-- `#eval` 数字（本文件编译时打印）：
-- `emVar0` 在 `p = 0` 拒、`p = 1` 收；`emVar2` 在 `p = 2` 拒、`p = 3` 收。
#eval enumCheck emVar0 0
#eval enumCheck emVar0 1
#eval enumCheck emVar2 2
#eval enumCheck emVar2 3
-- 枚举表规模：`assigns p` 有 `2^p` 个赋值，这就是 `enumSystem` 的真实检查代价。
#eval (assigns 1).length
#eval (assigns 3).length

/-! ## 6. 诚实账：没有「多项式时间可检查」时，等价会退化

`enumSystem` 是可靠 + 完备 + `PolyBounded` 的（E9 已证）。于是
`PolysizeProofSystem` 在本抽象层里**无条件成立**。这意味着：

* `NP TAUT` 也**无条件成立**（`NP_TAUT_of_polysize`）；
* 若把 `CookLevinTAUT` 当成可证事实，就能推出 `NP = coNP` —— 这是假的，
  所以 `CookLevinTAUT` 在本模型里不可证，缺的那一块正是
  「检查器多项式时间可算」（本文件不形式化时间）。
* 真正的 Cook–Krajíček 定理要用的系统是 EF / Frege 这类**多项式时间可检查**的
  系统；`enumSystem` 的检查耗时是 `2^p`，所以它不是反例。

这两条做成定理，防止把本文件误读成 `NP = coNP` 的证明。 -/

/-- `PolysizeProofSystem` 无条件成立（`enumSystem` 见证）。 -/
theorem polysize_unconditional : PolysizeProofSystem :=
  ⟨enumSystem, enumSystem_polyBounded⟩

/-- 因此 `TAUT ∈ NP` 也无条件成立 —— 说明这里的 `NP` 比真实 `NP` 大。
（`enumSystem` 的检查器不是多项式时间可算的，见 §6 说明与 E9 诚实边界。） -/
theorem NP_TAUT_unconditional : NP TAUT := NP_TAUT_of_polysize polysize_unconditional

/-- 退化事实的显式形式：唯一的缺口确实是 `CookLevinTAUT`；
给了它，`NP = coNP` 立刻从无条件存在的证明系统推出来。
这不是 `NP = coNP` 的证明，而是「本抽象层里 `PolyBounded` 太弱」的证据。 -/
theorem NP_eq_coNP_of_CookLevin_unconditional (hCook : CookLevinTAUT) : NP = coNP :=
  NP_eq_coNP_of_CookLevin hCook NP_TAUT_unconditional

/-! ## 7. 公理足迹 -/

#print axioms NP_eq_coNP_implies_polysize
#print axioms NP_TAUT_of_polysize
#print axioms NP_TAUT_iff_polysize
#print axioms NP_eq_coNP_iff_NP_TAUT
#print axioms proof_system_iff_NP_eq_coNP
#print axioms verifierOfProofSystem_rejects_falsum
#print axioms shortest_emVar0
#print axioms shortest_emVar2
#print axioms enumCheck_var0_false
#print axioms polysize_unconditional

end PvsNP.ProofComplexityEquiv
