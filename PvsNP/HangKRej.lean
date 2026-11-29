import PvsNP.HangK

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

/-!
# T4 · `k ≥ 3` 整机：拒绝支 + 出口停机（`i = i0`）小件

`HangK`（T3）把 `hangHaltK` 的检测段闭式、`run_at_zOf`、整机带子换算都做在
**接受支**（`hbacc : state = S.accept`、标签 `⟨0, _⟩`）上。本文件补两件：

1. **拒绝支**（与接受支同构）：`noutHaltK_rej` 给标签 `⟨1, hk⟩`，
   - `hangHaltK_run_at_zOf_rej`：`hbaccR : state = S.reject` ⇒ 停在 `Ctl.out ⟨1, hk⟩`；
   - `hangHaltK_askRoundBK_tape_agree_rej`：同一组前提下与 `askRoundBK` 逐格相等
     （`hv` 改在 `⟨1, hk⟩` 上）。需 `hAR : S.accept ≠ S.reject`。
2. **出口停机（`i = i0`）**：`askRoundBK_from_init` 的结论状态已是
   `inr (i0, inr pending)`，故 `askRoundBK_from_init_halts` 只是 `Or.inl rfl` 一行；
   拒绝支实例 `askRoundBK_from_init_halts_rej`（`i0 := ⟨1, hk⟩`）同理。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice。
-/

namespace PvsNP

namespace HangK

open TM
open PvsNP.AskBranch
open PvsNP.AskRoundK
open PvsNP.AskRoundKStart
open PvsNP.RouteClose
open PvsNP.RouteBridge
open PvsNP.SeqBranchK
open PvsNP.SeqBranchK.OutWire

/-! ## 1. 拒绝支：`hbaccR : state = S.reject` ⇒ 出口 `Ctl.out ⟨1, hk⟩` -/

/-- **`hangHaltK` 整机闭式（拒绝支）**：与 `hangHaltK_run_at_zOf` 同构，
只是 `hsome` 由 `noutHaltK_rej` 在 `hbaccR` 上给出，出口标签为 `⟨1, hk⟩`。 -/
theorem hangHaltK_run_at_zOf_rej {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (k : ℕ) (hk : 1 < k) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (hAR : S.accept ≠ S.reject)
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (b : ℕ)
    (hnone : ∀ j, j < b →
      noutHaltK (k := k) hk S ((S.run j (c0 M S (zOf M x t))).state) = none)
    (hbaccR : (S.run b (c0 M S (zOf M x t))).state = S.reject) :
    (hangHaltK k M ask S (noutHaltK (k := k) hk S)).run (t + 1 + (k + 2) + (1 + b + 1))
        ((hangHaltK k M ask S (noutHaltK (k := k) hk S)).init x) =
      ⟨Sum.inr (Ctl.out ⟨1, hk⟩), (S.run b (c0 M S (zOf M x t))).left,
        (S.run b (c0 M S (zOf M x t))).head,
        (S.run b (c0 M S (zOf M x t))).right⟩ := by
  have hsome : noutHaltK (k := k) hk S ((S.run b (c0 M S (zOf M x t))).state) =
      some ⟨1, hk⟩ := by
    rw [hbaccR]
    exact noutHaltK_rej hk hAR
  exact hangHaltK_run_at_zOf k M ask S (noutHaltK (k := k) hk S) hbl x t h hask hacc
    hrej hbuf hlen hhead (haltLabel_noutHaltK hk S) b ⟨1, hk⟩ hnone hsome

/-- **整机带子换算（`k` 版，拒绝支）**：与 `hangHaltK_askRoundBK_tape_agree`
同构，`hbacc` 换成 `hbaccR`，`hv` 改在 `⟨1, hk⟩` 上。 -/
theorem hangHaltK_askRoundBK_tape_agree_rej {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (k : ℕ) (hk : 1 < k) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (v : Fin k → Γ) (i0 : Fin k)
    (hAR : S.accept ≠ S.reject)
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (b : ℕ)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbaccR : (S.run b (c0 M S (zOf M x t))).state = S.reject)
    (hv : v ⟨1, hk⟩ = (S.run b (c0 M S (zOf M x t))).head) :
    let cH := (hangHaltK k M ask S (noutHaltK (k := k) hk S)).run
      (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHaltK k M ask S (noutHaltK (k := k) hk S)).init x)
    let cB := (askRoundBK k M ask S (noutHaltK (k := k) hk S) v i0).run (t + k + b + 7)
      ((askRoundBK k M ask S (noutHaltK (k := k) hk S) v i0).init x)
    cH.left = cB.left ∧ cH.head = cB.head ∧ cH.right = cB.right := by
  have hz : ∀ j, j < b →
      noutHaltK (k := k) hk S ((S.run j (c0 M S (zOf M x t))).state) = none :=
    fun j hj => (noutHaltK_eq_none hk S _).mpr (hb_at_z M S b (zOf M x t) hb j hj)
  have hsome : noutHaltK (k := k) hk S ((S.run b (c0 M S (zOf M x t))).state) =
      some ⟨1, hk⟩ := by
    rw [hbaccR]
    exact noutHaltK_rej hk hAR
  have hH := hangHaltK_run_at_zOf_rej k hk M ask S hAR hbl x t h hask hacc hrej hbuf
    hlen hhead b hz hbaccR
  have hB := AskRoundKStart.askRoundBK_from_init k M ask S (noutHaltK (k := k) hk S) v i0
    hbl x t h hask hacc hrej hbuf hlen hhead (noutHaltK_hnA hk S) (noutHaltK_hnR hk S) b
    ⟨1, hk⟩ hz hsome
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hH, hB]
  · rw [hH, hB]
    exact hv.symm
  · rw [hH, hB]

/-! ## 2. 出口停机（`i = i0`）：`askRoundBK_from_init` 结论状态即接受态 -/

/-- **出口即停机（`k` 版）**：`askRoundBK_from_init` 的结论状态是
`inr (i0, inr pending)`，正是 `askRoundBK` 的 `accept`，故 `Or.inl rfl`。 -/
theorem askRoundBK_from_init_halts {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (v : Fin k → Γ) (i0 : Fin k)
    (nout : Qs → Option (Fin k))
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    (b : ℕ)
    (hnone : ∀ j, j < b →
      nout ((S.run j (c0 M S (zOf M x t))).state) = none)
    (hsome : nout ((S.run b (c0 M S (zOf M x t))).state) = some i0) :
    (askRoundBK k M ask S nout v i0).halted
      ((askRoundBK k M ask S nout v i0).run (t + k + b + 7)
        ((askRoundBK k M ask S nout v i0).init x)) := by
  rw [AskRoundKStart.askRoundBK_from_init k M ask S nout v i0 hbl x t h hask hacc hrej
    hbuf hlen hhead hnA hnR b i0 hnone hsome]
  exact Or.inl rfl

/-- **出口即停机（拒绝支实例）**：标签取 `⟨1, hk⟩`、`i0 := ⟨1, hk⟩`。 -/
theorem askRoundBK_from_init_halts_rej {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (k : ℕ) (hk : 1 < k) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (v : Fin k → Γ)
    (hAR : S.accept ≠ S.reject)
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (b : ℕ)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbaccR : (S.run b (c0 M S (zOf M x t))).state = S.reject) :
    (askRoundBK k M ask S (noutHaltK (k := k) hk S) v ⟨1, hk⟩).halted
      ((askRoundBK k M ask S (noutHaltK (k := k) hk S) v ⟨1, hk⟩).run (t + k + b + 7)
        ((askRoundBK k M ask S (noutHaltK (k := k) hk S) v ⟨1, hk⟩).init x)) := by
  have hz : ∀ j, j < b →
      noutHaltK (k := k) hk S ((S.run j (c0 M S (zOf M x t))).state) = none :=
    fun j hj => (noutHaltK_eq_none hk S _).mpr (hb_at_z M S b (zOf M x t) hb j hj)
  have hsome : noutHaltK (k := k) hk S ((S.run b (c0 M S (zOf M x t))).state) =
      some ⟨1, hk⟩ := by
    rw [hbaccR]
    exact noutHaltK_rej hk hAR
  exact askRoundBK_from_init_halts k M ask S v ⟨1, hk⟩ (noutHaltK (k := k) hk S)
    hbl x t h hask hacc hrej hbuf hlen hhead (noutHaltK_hnA hk S) (noutHaltK_hnR hk S) b
    hz hsome

/-! ## 3. `decide` 小例（`k = 3`，`toy` 的拒绝路径） -/

/-- 答案表：`v 0 = 0`、`v 1 = 1`（拒绝支取 `v ⟨1, _⟩ = 1`）。 -/
def vT3 : Fin 3 → Fin 2 := fun i => if i = 1 then 1 else 0

/-- 子机拒绝态 `2 ↦ out ⟨1, _⟩`，一步（带子不动）。 -/
example :
    (hangHaltK 3 toy (0 : Fin 3) toy (noutHaltK (k := 3) (by decide) toy)).run 1
        (⟨Sum.inr (Ctl.sub (2 : Fin 3)), [], 0, [1]⟩ :
          Cfg (Fin 3 ⊕ Ctl 3 (Fin 3)) (Fin 2)) =
      ⟨Sum.inr (Ctl.out ⟨1, by decide⟩), [], (0 : Fin 2), [1]⟩ := by
  decide

/-- 拒绝路径整机三步（子 → 派发 → 写回）：状态 `inr (⟨1,_⟩, inr pending)`、头格 `v ⟨1,_⟩ = 1`。 -/
example :
    (askRoundBK 3 toy (0 : Fin 3) toy (noutHaltK (k := 3) (by decide) toy) vT3
        ⟨1, by decide⟩).run 3
        (⟨Sum.inl (Sum.inr (Ctl.sub (2 : Fin 3))), [], 0, [1]⟩ :
          Cfg ((Fin 3 ⊕ Ctl 3 (Fin 3)) ⊕ (Fin 3 × (Fin 3 ⊕ Ctl 3 (Fin 3)))) (Fin 2)) =
      ⟨Sum.inr (⟨1, by decide⟩, Sum.inr (Ctl.pending (k := 3) (Qs := Fin 3))),
        [], (1 : Fin 2), [1]⟩ := by
  decide

/-- 同一条路径 ⇒ 停机（`i = i0 = ⟨1,_⟩`，结论状态即 `accept`）。 -/
example :
    (askRoundBK 3 toy (0 : Fin 3) toy (noutHaltK (k := 3) (by decide) toy) vT3
        ⟨1, by decide⟩).halted
      ((askRoundBK 3 toy (0 : Fin 3) toy (noutHaltK (k := 3) (by decide) toy) vT3
        ⟨1, by decide⟩).run 3
        (⟨Sum.inl (Sum.inr (Ctl.sub (2 : Fin 3))), [], 0, [1]⟩ :
          Cfg ((Fin 3 ⊕ Ctl 3 (Fin 3)) ⊕ (Fin 3 × (Fin 3 ⊕ Ctl 3 (Fin 3)))) (Fin 2))) := by
  decide

end HangK

end PvsNP
