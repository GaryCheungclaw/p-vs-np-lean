import PvsNP.RouteBridge

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

/-!
# T2 · 装配收尾四小件

`PvsNP/RouteBridge.lean`（F20）把标签路线与停机路线在「同一个子机 `S` 的状态」层缝好了。
本文件补 `NOTES_T1_ROUTE.md` §6 列的四件：

1. `hb_at_z`：停机路线的 `hb`（`∀ r'` 泛化版）特化到具体交接块 `z`（一律 `c0 M S z`）。
2. `askRoundBK_from_init_of_halt_halts`：`i0 = 0` 时出口 `inr (0, inr pending)` **就是**
   `askRoundBK` 自己的接受态（真停机），把「出口是停机态」这一步补上。
3. `noutHaltK`：`k ≥ 2`（从而 `k = 3+`）的标签实例 —— `accept ↦ 0`、`reject ↦ 1`、其余 `none`；
   连带 `HaltLabel` / `hnA` / `hnR`。
4. `hangHalt_run_at_zOf` + `hangHalt_askRoundBK_tape_agree`：`hangHalt`（`AskSingle`）与
   `askRoundBK` 的**整机**带子换算 —— `z` 取 `zOf`（检测段闭式）后，`(1+b+1)` 段与
   `(b+4)` 段的带子逐格一致，只要写回符号 `v 0` 取子机出口头格。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice。
-/

namespace PvsNP

namespace RouteClose

open TM
open PvsNP.RouteBridge
open PvsNP.AskRoundKStart
open PvsNP.AskRoundK
open PvsNP.SeqBranchK
open PvsNP.SeqBranchK.OutWire

/-! ## 1. `hb` 特化到具体交接块 -/

section HB

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]

/-- 停机路线的 `hb`（`∀ r'` 泛化版）在具体交接块 `z` 上特化：直接喂 `c0 M S z`。 -/
theorem hb_at_z (M : TM Q Γ) (S : TM Qs Γ) (b : ℕ) (z : List Γ)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject) :
    ∀ j < b, (S.run j (c0 M S z)).state ≠ S.accept ∧
      (S.run j (c0 M S z)).state ≠ S.reject :=
  fun j hj => hb z j hj

end HB

/-! ## 2. 出口真是停机态（`i0 = 0`） -/

section HaltExit

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (v : Fin 2 → Γ) (i0 : Fin 2)

/-- **出口即停机态**：`i0 = 0` 时，`askRoundBK_from_init_of_halt` 的出口状态
`inr (0, inr pending)` 就是整机自己的接受态（`Ctl.pending` 是 `ansLane` 的 accept）。 -/
theorem askRoundBK_from_init_of_halt_halts (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = 2)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (b : ℕ)
    (hb : ∀ j < b, (S.run j (c0 M S (zOf M x t))).state ≠ S.accept ∧
      (S.run j (c0 M S (zOf M x t))).state ≠ S.reject)
    (hbacc : (S.run b (c0 M S (zOf M x t))).state = S.accept)
    (hi0 : i0 = 0) :
    (askRoundBK 2 M ask S (noutHalt S) v i0).halted
      ((askRoundBK 2 M ask S (noutHalt S) v i0).run (t + 2 + b + 7)
        ((askRoundBK 2 M ask S (noutHalt S) v i0).init x)) := by
  subst hi0
  rw [askRoundBK_from_init_of_halt M ask S v 0 hbl x t h hask hacc hrej hbuf hlen hhead
    b hb hbacc]
  exact Or.inl rfl

end HaltExit

/-! ## 3. `k ≥ 2` 的标签实例 `noutHaltK` -/

section KLabels

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]

/-- `k ≥ 2`（从而 `k = 3+`）的停机标签：`accept ↦ some 0`、`reject ↦ some 1`、其余 `none`。 -/
def noutHaltK {k : ℕ} (hk : 1 < k) (S : TM Qs Γ) : Qs → Option (Fin k) :=
  fun qs => if qs = S.accept then some ⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩
    else if qs = S.reject then some ⟨1, hk⟩ else none

theorem noutHaltK_acc {k : ℕ} (hk : 1 < k) (S : TM Qs Γ) :
    noutHaltK hk S S.accept = some ⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩ := by
  simp [noutHaltK]

theorem noutHaltK_rej {k : ℕ} (hk : 1 < k) {S : TM Qs Γ} (hAR : S.accept ≠ S.reject) :
    noutHaltK hk S S.reject = some ⟨1, hk⟩ := by
  simp [noutHaltK, Ne.symm hAR]

theorem noutHaltK_eq_none {k : ℕ} (hk : 1 < k) (S : TM Qs Γ) (qs : Qs) :
    noutHaltK hk S qs = none ↔ (qs ≠ S.accept ∧ qs ≠ S.reject) := by
  simp only [noutHaltK]
  by_cases h1 : qs = S.accept
  · subst h1; simp
  · by_cases h2 : qs = S.reject
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- `noutHaltK` 满足停机标签契约。 -/
theorem haltLabel_noutHaltK {k : ℕ} (hk : 1 < k) (S : TM Qs Γ) :
    HaltLabel S (noutHaltK (k := k) hk S) :=
  fun qs => noutHaltK_eq_none hk S qs

/-- `noutHaltK` 满足 `hangHaltK` 的 `hnA` 契约。 -/
theorem noutHaltK_hnA {k : ℕ} (hk : 1 < k) (S : TM Qs Γ) :
    ∀ qs, noutHaltK (k := k) hk S qs = none → qs ≠ S.accept :=
  hnA_of_haltLabel (haltLabel_noutHaltK hk S)

/-- `noutHaltK` 满足 `hangHaltK` 的 `hnR` 契约。 -/
theorem noutHaltK_hnR {k : ℕ} (hk : 1 < k) (S : TM Qs Γ) :
    ∀ qs, noutHaltK (k := k) hk S qs = none → qs ≠ S.reject :=
  hnR_of_haltLabel (haltLabel_noutHaltK hk S)

/-- 两个停机标签确实不同（`k ≥ 2`）。 -/
theorem noutHaltK_acc_ne_rej {k : ℕ} (hk : 1 < k) :
    (⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩ : Fin k) ≠ ⟨1, hk⟩ := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-! ### `k = 3` 实例检查（玩具机 `toy`） -/

example : (noutHaltK (k := 3) (by decide) toy (1 : Fin 3)).isSome = true := by decide

example : (noutHaltK (k := 3) (by decide) toy (2 : Fin 3)).isSome = true := by decide

example : (noutHaltK (k := 3) (by decide) toy (0 : Fin 3)).isSome = false := by decide

end KLabels

/-! ## 4. `hangHalt` ↔ `askRoundBK` 的整机带子换算 -/

section MachineTape

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]

/-- **`hangHalt` 整机闭式（`k = 2`，`z` 取检测段实际出口 `zOf`）**：
`t+1+(2+2)+(1+b+1)` 步后停在真停机的 `Ctl.acc`，带子逐字是子机 `b` 步后的带子。 -/
theorem hangHalt_run_at_zOf (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = 2)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (b : ℕ)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbacc : (S.run b (c0 M S (zOf M x t))).state = S.accept) :
    (AskSingle.hangHalt M ask S).run (t + 1 + (2 + 2) + (1 + b + 1))
        ((AskSingle.hangHalt M ask S).init x) =
      ⟨Sum.inr AskSingle.Ctl.acc, (S.run b (c0 M S (zOf M x t))).left,
        (S.run b (c0 M S (zOf M x t))).head,
        (S.run b (c0 M S (zOf M x t))).right⟩ := by
  have hpre := AskSubSpec.hangHalt_pre_run_exact M ask S hbl x t 2 h hask hacc hrej hbuf hlen hhead
  exact AskSubSpec.hangHalt_run_at M ask S hbl x t 2 b h hask hacc hrej hbuf hlen hhead
    hb (zOf M x t) hpre hbacc

/-- **出口即停机**（`hangHalt` 侧）：上一条的配置就在 `Ctl.acc`（本机接受态）。 -/
theorem hangHalt_run_at_zOf_halts (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = 2)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (b : ℕ)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbacc : (S.run b (c0 M S (zOf M x t))).state = S.accept) :
    (AskSingle.hangHalt M ask S).halted
      ((AskSingle.hangHalt M ask S).run (t + 1 + (2 + 2) + (1 + b + 1))
        ((AskSingle.hangHalt M ask S).init x)) := by
  rw [hangHalt_run_at_zOf M ask S hbl x t h hask hacc hrej hbuf hlen hhead b hb hbacc]
  exact Or.inl rfl

/-- **整机带子换算**：同一组前提（停机路线的 `hb`/`hbacc`）下，
`hangHalt` 跑 `t+1+(2+2)+(1+b+1)` 与 `askRoundBK`（`k=2`、`noutHalt`、`i0=0`）
跑 `t+2+b+7` 的终局带子**逐格一致** —— 只要写回符号取子机出口头格（`v 0 = head`）。

差别只有两处：`askRoundBK` 多走派发 + 写回两步（都 `Dir.stay`），
以及状态层（`Ctl.acc` ↔ `inr (0, inr pending)`）。 -/
theorem hangHalt_askRoundBK_tape_agree (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (v : Fin 2 → Γ)
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = 2)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (b : ℕ)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbacc : (S.run b (c0 M S (zOf M x t))).state = S.accept)
    (hv : v 0 = (S.run b (c0 M S (zOf M x t))).head) :
    let cH := (AskSingle.hangHalt M ask S).run (t + 1 + (2 + 2) + (1 + b + 1))
      ((AskSingle.hangHalt M ask S).init x)
    let cB := (askRoundBK 2 M ask S (noutHalt S) v 0).run (t + 2 + b + 7)
      ((askRoundBK 2 M ask S (noutHalt S) v 0).init x)
    cH.left = cB.left ∧ cH.head = cB.head ∧ cH.right = cB.right := by
  have hH := hangHalt_run_at_zOf M ask S hbl x t h hask hacc hrej hbuf hlen hhead b hb hbacc
  have hB := askRoundBK_from_init_of_halt M ask S v 0 hbl x t h hask hacc hrej hbuf hlen
    hhead b (hb_at_z M S b (zOf M x t) hb) hbacc
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hH, hB]
  · rw [hH, hB]
    exact hv.symm
  · rw [hH, hB]

end MachineTape

end RouteClose

end PvsNP
