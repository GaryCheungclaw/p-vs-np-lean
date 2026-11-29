import PvsNP.AskSubSpec

/-!
# F14 · `Fin 3` 子机 `qSub3F`：一般形依赖闭环（接受 / 拒绝两侧都在）

F13（`NOTES_F13_SPEC.md` §4）留了一条真问题：`Fin 2` 上块首恒非空白 ⇒ 块首只能是 `1`
⇒ `hangHalt + qSubR` **恒接受**，没有拒绝侧，「答案随查询变」在一般形里立不起来。

本文件照 §4 配方做三件：

1. **`qSub3F : TM (Fin 4) (Fin 3)`**：字母表 `blank = 0 / 答案 1 / 答案 2`，
   `0` 上右移一格扫进查询块，`1` 上判块首：`1 ⇒ accept`、否则（`2`）`⇒ reject`。2 步闭式。
2. **`hangHalt_run_at_rej`**（`AskSubSpec.hangHalt_run_at` 的拒绝侧对偶，同一台 `hangHalt`）
   + `hangHalt_run_at_qSub3_yes` / `hangHalt_run_at_qSub3_no`：同款 `run_at`，两侧各一条。
3. **`askRoundB_depends_real_general`**：同一台外机 `M`、同一台挂接机，两条查询
   （块首 `1` vs `2`）⇒ 出口符号不同（`Ctl.acc` vs `Ctl.rej`，且显式 `≠`）；
   外加 `decide` 内核直算的具体小例（7 步）。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice。
未改任何已存在的 `.lean`。
-/

namespace PvsNP

namespace AskSubFin3

open TM
open AskSingle

/-! ## 1. `Fin 3` 子机 `qSub3F` -/

/-- `Fin 3` 版子机：`0` 起、`1` 中转、`2` 接受、`3` 拒绝；`blank = 0`。
第一步右移扫进查询块（头格变成块首），第二步判块首：`1 ⇒ accept`，否则 `⇒ reject`。 -/
def qSub3F : TM (Fin 4) (Fin 3) where
  start := 0
  accept := 2
  reject := 3
  blank := 0
  inp := fun b => if b then 1 else 0
  δ q a :=
    if q = 0 then (1, a, Dir.right)
    else if q = 1 then (if a = 1 then 2 else 3, a, Dir.stay)
    else (q, a, Dir.stay)

theorem qSub3F_step0 (a : Fin 3) (b : Fin 3) (r : List (Fin 3)) :
    qSub3F.step ⟨0, [], a, b :: r⟩ = ⟨1, [a], b, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSub3F, TM.move]

theorem qSub3F_step1 (a : Fin 3) (l : List (Fin 3)) (r : List (Fin 3)) :
    qSub3F.step ⟨1, l, a, r⟩ = ⟨(if a = 1 then 2 else 3), l, a, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSub3F, TM.move]

/-- **2 步闭式（接受侧）**：块首 `1` ⇒ `acc`，带子 `[0]` / `1` / `rest`。 -/
theorem qSub3F_run2_yes (rest : List (Fin 3)) :
    qSub3F.run 2 ⟨(0 : Fin 4), [], (0 : Fin 3), (1 : Fin 3) :: rest⟩
      = ⟨(2 : Fin 4), [0], 1, rest⟩ := by
  show qSub3F.step (qSub3F.step ⟨(0 : Fin 4), [], (0 : Fin 3), (1 : Fin 3) :: rest⟩) = _
  rw [qSub3F_step0, qSub3F_step1]
  rfl

/-- **2 步闭式（拒绝侧）**：块首 `2` ⇒ `rej`，带子 `[0]` / `2` / `rest`。 -/
theorem qSub3F_run2_no (rest : List (Fin 3)) :
    qSub3F.run 2 ⟨(0 : Fin 4), [], (0 : Fin 3), (2 : Fin 3) :: rest⟩
      = ⟨(3 : Fin 4), [0], 2, rest⟩ := by
  show qSub3F.step (qSub3F.step ⟨(0 : Fin 4), [], (0 : Fin 3), (2 : Fin 3) :: rest⟩) = _
  rw [qSub3F_step0, qSub3F_step1]
  rfl

/-- 2 步内不进停机态。 -/
theorem qSub3F_early (r' : List (Fin 3)) :
    ∀ i, i < 2 → (qSub3F.run i ⟨qSub3F.start, [], qSub3F.blank, r'⟩).state ≠ qSub3F.accept ∧
      (qSub3F.run i ⟨qSub3F.start, [], qSub3F.blank, r'⟩).state ≠ qSub3F.reject := by
  intro i hi
  interval_cases i
  · show (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3
    exact ⟨by decide, by decide⟩
  · show (qSub3F.step ⟨(0 : Fin 4), [], (0 : Fin 3), r'⟩).state ≠ 2 ∧
      (qSub3F.step ⟨(0 : Fin 4), [], (0 : Fin 3), r'⟩).state ≠ 3
    cases r' with
    | nil =>
      rw [show qSub3F.step ⟨(0 : Fin 4), [], (0 : Fin 3), []⟩ = ⟨1, [0], 0, []⟩ from by
        unfold TM.step; simp [TM.halted, qSub3F, TM.move]]
      refine ⟨?_, ?_⟩ <;> simp
    | cons b r =>
      rw [qSub3F_step0]
      refine ⟨?_, ?_⟩ <;> simp

/-! ## 2. 拒绝侧 `run_at`（`hangHalt_run_at` 的对偶） -/

/-- **逐 `r'` 版主定理（拒绝侧）**：与 `AskSubSpec.hangHalt_run_at` 逐字同形，
只是把子机结论换成「`b` 步后落在 `S.reject`」，出口换成真停机的 `Ctl.rej`。 -/
theorem hangHalt_run_at_rej {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (hbl : M.blank = S.blank) (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hne : S.accept ≠ S.reject)
    (z : List Γ)
    (hblk : (hangHalt M ask S).run (t + 1 + (k + 2)) ((hangHalt M ask S).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, z⟩)
    (hbrej : (S.run b ⟨S.start, [], M.blank, z⟩).state = S.reject) :
    (hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1)) ((hangHalt M ask S).init x)
      = ⟨Sum.inr Ctl.rej, (S.run b ⟨S.start, [], M.blank, z⟩).left,
          (S.run b ⟨S.start, [], M.blank, z⟩).head,
          (S.run b ⟨S.start, [], M.blank, z⟩).right⟩ := by
  rw [show t + 1 + (k + 2) + (1 + b + 1) = (t + 1 + (k + 2)) + (1 + b + 1) by omega,
    TM.run_add, hblk]
  rw [show 1 + b + 1 = (1 + b) + 1 by omega,
    AskHang.run_succ (M := hangHalt M ask S) (1 + b),
    AskSingle.run_dispatch_sub M ask S hbl z b (hb z), hbrej, AskSingle.step_reject M ask S hne]

/-! ## 3. 两条 `run_at`（接受 / 拒绝各一） -/

/-- **接受侧**：检测段出口块 = `1 :: rest` ⇒ 整机真停机在 `Ctl.acc`，带子 `[0] / 1 / rest`。 -/
theorem hangHalt_run_at_qSub3_yes {Q : Type} [DecidableEq Q] (M : TM Q (Fin 3)) (ask : Q)
    (x : List Bool) (t k : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = (0 : Fin 3))
    (rest : List (Fin 3))
    (hblk : (M.run t (M.init x)).left.reverse ++ (M.run t (M.init x)).head ::
        (M.run t (M.init x)).right = (1 : Fin 3) :: rest) :
    (hangHalt M ask qSub3F).run (t + 1 + (k + 2) + (1 + 2 + 1)) ((hangHalt M ask qSub3F).init x)
      = ⟨Sum.inr Ctl.acc, [0], 1, rest⟩ := by
  have hex0 := AskSubSpec.hangHalt_pre_run_exact M ask qSub3F hbl x t k h hask hacc hrej hbuf hlen hhead
  have hex : (hangHalt M ask qSub3F).run (t + 1 + (k + 2)) ((hangHalt M ask qSub3F).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, (1 : Fin 3) :: rest⟩ := by
    rw [hex0, hblk]
  have hbacc : (qSub3F.run 2 ⟨qSub3F.start, [], qSub3F.blank, (1 : Fin 3) :: rest⟩).state
      = qSub3F.accept := by
    rw [show qSub3F.start = (0 : Fin 4) from rfl, show qSub3F.blank = (0 : Fin 3) from rfl,
      qSub3F_run2_yes rest]
    rfl
  have hb : ∀ (r' : List (Fin 3)) (i : ℕ), i < 2 →
      (qSub3F.run i ⟨qSub3F.start, [], M.blank, r'⟩).state ≠ qSub3F.accept ∧
      (qSub3F.run i ⟨qSub3F.start, [], M.blank, r'⟩).state ≠ qSub3F.reject := by
    intro r' i hi
    rw [hbl]
    exact qSub3F_early r' i hi
  have hrun := AskSubSpec.hangHalt_run_at M ask qSub3F hbl x t k 2 h hask hacc hrej hbuf hlen
    hhead hb ((1 : Fin 3) :: rest) hex hbacc
  rw [hrun, hbl]
  have h2 : qSub3F.run 2 ⟨qSub3F.start, [], (0 : Fin 3), (1 : Fin 3) :: rest⟩
      = ⟨(2 : Fin 4), [0], 1, rest⟩ := qSub3F_run2_yes rest
  rw [h2]

/-- **拒绝侧**：检测段出口块 = `2 :: rest` ⇒ 整机真停机在 `Ctl.rej`，带子 `[0] / 2 / rest`。 -/
theorem hangHalt_run_at_qSub3_no {Q : Type} [DecidableEq Q] (M : TM Q (Fin 3)) (ask : Q)
    (x : List Bool) (t k : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = (0 : Fin 3))
    (rest : List (Fin 3))
    (hblk : (M.run t (M.init x)).left.reverse ++ (M.run t (M.init x)).head ::
        (M.run t (M.init x)).right = (2 : Fin 3) :: rest) :
    (hangHalt M ask qSub3F).run (t + 1 + (k + 2) + (1 + 2 + 1)) ((hangHalt M ask qSub3F).init x)
      = ⟨Sum.inr Ctl.rej, [0], 2, rest⟩ := by
  have hne : qSub3F.accept ≠ qSub3F.reject := by
    show (2 : Fin 4) ≠ 3
    decide
  have hex0 := AskSubSpec.hangHalt_pre_run_exact M ask qSub3F hbl x t k h hask hacc hrej hbuf hlen hhead
  have hex : (hangHalt M ask qSub3F).run (t + 1 + (k + 2)) ((hangHalt M ask qSub3F).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, (2 : Fin 3) :: rest⟩ := by
    rw [hex0, hblk]
  have hbrej : (qSub3F.run 2 ⟨qSub3F.start, [], qSub3F.blank, (2 : Fin 3) :: rest⟩).state
      = qSub3F.reject := by
    rw [show qSub3F.start = (0 : Fin 4) from rfl, show qSub3F.blank = (0 : Fin 3) from rfl,
      qSub3F_run2_no rest]
    rfl
  have hb : ∀ (r' : List (Fin 3)) (i : ℕ), i < 2 →
      (qSub3F.run i ⟨qSub3F.start, [], M.blank, r'⟩).state ≠ qSub3F.accept ∧
      (qSub3F.run i ⟨qSub3F.start, [], M.blank, r'⟩).state ≠ qSub3F.reject := by
    intro r' i hi
    rw [hbl]
    exact qSub3F_early r' i hi
  have hrun := hangHalt_run_at_rej M ask qSub3F hbl x t k 2 h hask hacc hrej hbuf hlen
    hhead hb hne ((2 : Fin 3) :: rest) hex hbrej
  rw [hrun, hbl]
  have h2 : qSub3F.run 2 ⟨qSub3F.start, [], (0 : Fin 3), (2 : Fin 3) :: rest⟩
      = ⟨(3 : Fin 4), [0], 2, rest⟩ := qSub3F_run2_no rest
  rw [h2]

/-! ## 4. 一般形依赖闭环 -/

/-- **一般形依赖（闭环）**：同一台外机 `M`、同一台挂接机 `hangHalt M ask qSub3F`，
两条查询（块首 `1` / 块首 `2`）⇒ 出口状态**不同**（`Ctl.acc` vs `Ctl.rej`），
而且这个不同是 `run` 的结果本身，不是前提。 -/
theorem askRoundB_depends_real_general {Q : Type} [DecidableEq Q] (M : TM Q (Fin 3)) (ask : Q)
    (hbl : M.blank = (0 : Fin 3))
    (x₁ : List Bool) (t₁ k₁ : ℕ) (rest₁ : List (Fin 3))
    (h₁ : ∀ i < t₁, (M.run i (M.init x₁)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x₁)))
    (hask₁ : (M.run t₁ (M.init x₁)).state = ask)
    (hacc₁ : ask ≠ M.accept) (hrej₁ : ask ≠ M.reject)
    (hbuf₁ : ∀ a ∈ (M.run t₁ (M.init x₁)).left, a ≠ M.blank)
    (hlen₁ : (M.run t₁ (M.init x₁)).left.length = k₁)
    (hhead₁ : (M.run t₁ (M.init x₁)).head ≠ M.blank)
    (hblk₁ : (M.run t₁ (M.init x₁)).left.reverse ++ (M.run t₁ (M.init x₁)).head ::
        (M.run t₁ (M.init x₁)).right = (1 : Fin 3) :: rest₁)
    (x₂ : List Bool) (t₂ k₂ : ℕ) (rest₂ : List (Fin 3))
    (h₂ : ∀ i < t₂, (M.run i (M.init x₂)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x₂)))
    (hask₂ : (M.run t₂ (M.init x₂)).state = ask)
    (hacc₂ : ask ≠ M.accept) (hrej₂ : ask ≠ M.reject)
    (hbuf₂ : ∀ a ∈ (M.run t₂ (M.init x₂)).left, a ≠ M.blank)
    (hlen₂ : (M.run t₂ (M.init x₂)).left.length = k₂)
    (hhead₂ : (M.run t₂ (M.init x₂)).head ≠ M.blank)
    (hblk₂ : (M.run t₂ (M.init x₂)).left.reverse ++ (M.run t₂ (M.init x₂)).head ::
        (M.run t₂ (M.init x₂)).right = (2 : Fin 3) :: rest₂) :
    (hangHalt M ask qSub3F).run (t₁ + 1 + (k₁ + 2) + (1 + 2 + 1)) ((hangHalt M ask qSub3F).init x₁)
        = ⟨Sum.inr Ctl.acc, [0], 1, rest₁⟩ ∧
      (hangHalt M ask qSub3F).run (t₂ + 1 + (k₂ + 2) + (1 + 2 + 1)) ((hangHalt M ask qSub3F).init x₂)
        = ⟨Sum.inr Ctl.rej, [0], 2, rest₂⟩ ∧
      (hangHalt M ask qSub3F).run (t₁ + 1 + (k₁ + 2) + (1 + 2 + 1)) ((hangHalt M ask qSub3F).init x₁)
        ≠ (hangHalt M ask qSub3F).run (t₂ + 1 + (k₂ + 2) + (1 + 2 + 1)) ((hangHalt M ask qSub3F).init x₂) := by
  refine ⟨hangHalt_run_at_qSub3_yes M ask x₁ t₁ k₁ h₁ hask₁ hacc₁ hrej₁ hbuf₁ hlen₁ hhead₁ hbl rest₁ hblk₁,
    hangHalt_run_at_qSub3_no M ask x₂ t₂ k₂ h₂ hask₂ hacc₂ hrej₂ hbuf₂ hlen₂ hhead₂ hbl rest₂ hblk₂, ?_⟩
  intro hcontra
  have h1 := hangHalt_run_at_qSub3_yes M ask x₁ t₁ k₁ h₁ hask₁ hacc₁ hrej₁ hbuf₁ hlen₁ hhead₁ hbl rest₁ hblk₁
  have h2 := hangHalt_run_at_qSub3_no M ask x₂ t₂ k₂ h₂ hask₂ hacc₂ hrej₂ hbuf₂ hlen₂ hhead₂ hbl rest₂ hblk₂
  rw [h1, h2] at hcontra
  exact absurd hcontra (by simp)

/-! ## 5. `decide` 具体小例（同一个 7 步链，输入 `[true]` / `[false]`） -/

/-- 具体外机：`start = 0 = ask`、1 步就接受；`inp true = 1`、`inp false = 2`
（块首格就是答案符号，`Fin 3` 里 `1` 与 `2` 都非空白）。 -/
def litOuter : TM (Fin 3) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 2
  δ _ a := (1, a, Dir.stay)

/-- **字面小例**：`t = 0`、`k = 0`，7 = `0+1+(0+2)+(1+2+1)` 步后
`[true]` ⇒ `Ctl.acc`、`[false]` ⇒ `Ctl.rej`（内核直算）。 -/
theorem qSub3F_literal_depends :
    ((hangHalt litOuter 0 qSub3F).run 7 ((hangHalt litOuter 0 qSub3F).init [true])).state
        = Sum.inr Ctl.acc ∧
      ((hangHalt litOuter 0 qSub3F).run 7 ((hangHalt litOuter 0 qSub3F).init [false])).state
        = Sum.inr Ctl.rej := by
  refine ⟨?_, ?_⟩ <;> decide

end AskSubFin3

end PvsNP
