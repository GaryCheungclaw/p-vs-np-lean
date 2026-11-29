import PvsNP.AskRoundKStart
import PvsNP.AskSubSpec

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

/-!
# F20 · 两条接口的装配：`nout` 标签路线 ↔ 子机真停机路线

现存两条接口：
* **标签路线**（`AskRoundKStart.askRoundBK_from_init`）：前提是 `hnA`/`hnR`
  （`nout = none ⇒ 不是 `accept`/`reject`）+ `hnone`/`hsome`（子机跑到第 `b` 步时
  `nout` 恰好给出标签 `i`）。
* **停机路线**（`AskSubSpec.hangHalt_run_at`）：前提是 `hb`（前 `b` 步不停）+
  `hbacc`（第 `b` 步真停在 `S.accept`）。

本文件把它们缝起来：

1. **契约**（§1）：`HaltLabel S nout` := `nout qs = none ↔ qs ∉ {accept, reject}`。
   由它直接给出 `hnA`/`hnR`（`hnA_of_haltLabel`/`hnR_of_haltLabel`），
   反向给出 `some i ⇒ 真停机`（`haltState_of_haltLabel`）。
2. **具体实例**（§2）：`noutHalt S`（`Fin 2` 标签：`accept ↦ 0`、`reject ↦ 1`、
   其余 `none`）满足 `HaltLabel`，从而满足 `hangHaltK` 的 `hnA`/`hnR` 契约。
3. **两条桥**（§3）：停机路线 ⇒ 标签路线前提（`halt_route_to_label_route`），
   反之亦然（`label_route_to_halt_route`，要 `accept ≠ reject`）。
4. **装配**（§4）：`askRoundBK_from_init_of_halt` —— 只吃停机路线的 `hb`/`hbacc`，
   直接得到 `askRoundBK`（`k = 2`，`noutHalt`，`i = 0`）跑 `t + 2 + b + 7` 步的结论。
5. **`decide` 小例**（§5）。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice。
-/

namespace PvsNP

namespace RouteBridge

open TM
open PvsNP.AskRoundKStart
open PvsNP.AskRoundK
open PvsNP.SeqBranchK
open PvsNP.SeqBranchK.OutWire

/-! ## 1. 停机标签契约 -/

section Contract

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]

/-- 「真停机」：状态是 `accept` 或 `reject`。 -/
def HaltState (S : TM Qs Γ) (qs : Qs) : Prop := qs = S.accept ∨ qs = S.reject

/-- **停机标签契约**：`nout` 在非停机态上取 `none`，停机态上取 `some`。 -/
def HaltLabel (S : TM Qs Γ) {ι : Type} (nout : Qs → Option ι) : Prop :=
  ∀ qs, nout qs = none ↔ (qs ≠ S.accept ∧ qs ≠ S.reject)

/-- 契约 ⇒ `hnA`（`askRoundBK_from_init` 的第一条标签前提）。 -/
theorem hnA_of_haltLabel {S : TM Qs Γ} {ι : Type} {nout : Qs → Option ι}
    (h : HaltLabel S nout) : ∀ qs, nout qs = none → qs ≠ S.accept :=
  fun qs hq => ((h qs).mp hq).1

/-- 契约 ⇒ `hnR`。 -/
theorem hnR_of_haltLabel {S : TM Qs Γ} {ι : Type} {nout : Qs → Option ι}
    (h : HaltLabel S nout) : ∀ qs, nout qs = none → qs ≠ S.reject :=
  fun qs hq => ((h qs).mp hq).2

/-- 契约 ⇒ 反向：`nout` 给出标签即真停机（用于标签路线 → 停机路线）。 -/
theorem haltState_of_haltLabel {S : TM Qs Γ} {ι : Type} {nout : Qs → Option ι}
    (h : HaltLabel S nout) {qs : Qs} {i : ι} (hq : nout qs = some i) :
    HaltState S qs := by
  have hne : nout qs ≠ none := by rw [hq]; simp
  rcases not_and_or.mp ((h qs).not.mp hne) with h1 | h2
  · exact Or.inl (not_not.mp h1)
  · exact Or.inr (not_not.mp h2)

end Contract

/-! ## 2. 具体 `Fin 2` 标签实例 -/

section Concrete

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]

/-- 具体标签（`k = 2`）：`accept ↦ some 0`、`reject ↦ some 1`、其余 `none`。 -/
def noutHalt (S : TM Qs Γ) : Qs → Option (Fin 2) :=
  fun qs => if qs = S.accept then some 0 else if qs = S.reject then some 1 else none

theorem noutHalt_acc (S : TM Qs Γ) : noutHalt S S.accept = some 0 := by
  simp [noutHalt]

theorem noutHalt_rej {S : TM Qs Γ} (hAR : S.accept ≠ S.reject) :
    noutHalt S S.reject = some 1 := by
  simp [noutHalt, Ne.symm hAR]

theorem noutHalt_eq_none (S : TM Qs Γ) (qs : Qs) :
    noutHalt S qs = none ↔ (qs ≠ S.accept ∧ qs ≠ S.reject) := by
  simp only [noutHalt]
  by_cases h1 : qs = S.accept
  · subst h1; simp
  · by_cases h2 : qs = S.reject
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- `noutHalt` 满足停机标签契约。 -/
theorem haltLabel_noutHalt (S : TM Qs Γ) : HaltLabel S (noutHalt S) :=
  fun qs => noutHalt_eq_none S qs

/-- **具体实例满足 `hangHaltK` 的 `hnA` 契约。** -/
theorem noutHalt_hnA (S : TM Qs Γ) : ∀ qs, noutHalt S qs = none → qs ≠ S.accept :=
  hnA_of_haltLabel (haltLabel_noutHalt S)

/-- **具体实例满足 `hangHaltK` 的 `hnR` 契约。** -/
theorem noutHalt_hnR (S : TM Qs Γ) : ∀ qs, noutHalt S qs = none → qs ≠ S.reject :=
  hnR_of_haltLabel (haltLabel_noutHalt S)

end Concrete

/-! ## 3. 两条桥 -/

section Bridge

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]

/-- **停机路线 ⇒ 标签路线**：子机前 `b` 步不停、第 `b` 步真停 `accept`，
就得到 `askRoundBK_from_init` 要的 `hnone`/`hsome`（`i = 0`，`k = 2`）。 -/
theorem halt_route_to_label_route (S : TM Qs Γ) (c : Cfg Qs Γ) (b : ℕ)
    (hb : ∀ j < b, (S.run j c).state ≠ S.accept ∧ (S.run j c).state ≠ S.reject)
    (hbacc : (S.run b c).state = S.accept) :
    (∀ j, j < b → noutHalt S ((S.run j c).state) = none) ∧
      noutHalt S ((S.run b c).state) = some 0 := by
  refine ⟨fun j hj => (haltLabel_noutHalt S _).mpr (hb j hj), ?_⟩
  rw [hbacc]
  exact noutHalt_acc S

/-- **标签路线 ⇒ 停机路线**（反向）：`noutHalt` 全 `none` 到第 `b` 步、
第 `b` 步给出 `some 0`，就得到 `hangHalt_run_at` 要的 `hb`/`hbacc`。
需要 `accept ≠ reject`。 -/
theorem label_route_to_halt_route (S : TM Qs Γ) (hAR : S.accept ≠ S.reject)
    (c : Cfg Qs Γ) (b : ℕ)
    (hnone : ∀ j, j < b → noutHalt S ((S.run j c).state) = none)
    (hsome : noutHalt S ((S.run b c).state) = some 0) :
    (∀ j < b, (S.run j c).state ≠ S.accept ∧ (S.run j c).state ≠ S.reject) ∧
      (S.run b c).state = S.accept := by
  refine ⟨fun j hj => (haltLabel_noutHalt S _).mp (hnone j hj), ?_⟩
  rcases haltState_of_haltLabel (haltLabel_noutHalt S) hsome with h | h
  · exact h
  · exfalso
    have hs : noutHalt S ((S.run b c).state) = some 1 := by
      rw [h]; exact noutHalt_rej hAR
    rw [hs] at hsome
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    exact absurd hsome (fun hc => h10 (Option.some.inj hc))

end Bridge

/-! ## 4. 装配：`askRoundBK_from_init` 只用停机路线前提 -/

section Assembly

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (v : Fin 2 → Γ) (i0 : Fin 2)

/-- **装配引理**：`askRoundBK_from_init`（`k = 2`、`nout = noutHalt S`、`i = 0`）
的「子机段」前提全部换成停机路线的事实：前 `b` 步不停 + 第 `b` 步真停 `accept`。 -/
theorem askRoundBK_from_init_of_halt (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = 2)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (b : ℕ)
    (hb : ∀ j < b, (S.run j (c0 M S (zOf M x t))).state ≠ S.accept ∧
      (S.run j (c0 M S (zOf M x t))).state ≠ S.reject)
    (hbacc : (S.run b (c0 M S (zOf M x t))).state = S.accept) :
    (askRoundBK 2 M ask S (noutHalt S) v i0).run (t + 2 + b + 7)
        ((askRoundBK 2 M ask S (noutHalt S) v i0).init x) =
      ⟨Sum.inr ((0 : Fin 2), Sum.inr (Ctl.pending : Ctl 2 Qs)),
        (S.run b (c0 M S (zOf M x t))).left, v 0,
        (S.run b (c0 M S (zOf M x t))).right⟩ := by
  obtain ⟨hnone, hsome⟩ :=
    halt_route_to_label_route S (c0 M S (zOf M x t)) b hb hbacc
  exact askRoundBK_from_init 2 M ask S (noutHalt S) v i0 hbl x t h hask hacc hrej hbuf
    hlen hhead (noutHalt_hnA S) (noutHalt_hnR S) b 0 hnone hsome

end Assembly

/-! ## 5. `decide` 小例 -/

/-- 玩具机：3 状态，`0 --inp--> 1 (accept)` 一步；`reject = 2`。 -/
def toy : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 0
  δ q a := if q = 0 then (1, a, Dir.stay) else (q, a, Dir.stay)

example : noutHalt toy (1 : Fin 3) = some 0 := by decide

example : noutHalt toy (2 : Fin 3) = some 1 := by decide

example : noutHalt toy (0 : Fin 3) = none := by decide

example : toy.halted ⟨1, [], 0, []⟩ := by decide

/-- 玩具机上 `halt_route_to_label_route` 的实际输出（`b = 1`）。 -/
example : noutHalt toy ((toy.run 1 (toy.init [])).state) = some 0 := by
  refine (halt_route_to_label_route toy (toy.init []) 1 ?_ ?_).2
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    decide
  · decide

end RouteBridge

end PvsNP
