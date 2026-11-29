import PvsNP.AskSubFin3

/-!
# F15 · `Fin 3` 子机接进 `askRoundB`：空间界 + 规格 + 真运行定理

F14（`NOTES_F14_FIN3.md` §5）列了三件剩活，本文件做前两件、第三件做一半：

1. **空间界 + 规格**：`qSub3F` 的 `space ≤ |z|+2`（任意步）⇒
   `qSub3F_acceptsInSpace : acceptsInSpace qSub3F z (|z|^2+2) = qAns3 z`
   ⇒ **`qSub3_spec : SubAnswerSpec qAns3 2`**。
   ⚠️ `qSub3F` 是**右移版**（第一步 `Dir.right`），所以它在 `init` 语义下判的是
   **第二个符号**：`qAns3 z = z[1]`（`|z| ≤ 1` ⇒ `false`）。这正是 `hangHalt` 交接形态
   （头在空白、查询块在右带）对得上的读法，见 `NOTES_F15_WIRE.md` §1。
2. **接进 `AskBranch.askRoundB`**：`hangHalt_run_at`（接受侧）/ `hangHalt_run_at_rej`（拒绝侧）
   各推一条 `askRoundB_run_at_accept` / `_reject` —— 前提是**具体查询块** `z`，
   不再是 `∀ r'`（`qSub3F` 不满足 `∀ r'`）。再合成
   `askRoundB_qSub3_depends`：同一台 `askRoundB M ask qSub3F 1 2`、两条查询 ⇒
   出口头格 `1` vs `2` 且两出口格局**不同**。
3. `Γ` 泛化、`k` 个答案符号 —— 见 `NOTES_F15_WIRE.md` §3（`Fin k`, `k ≥ 4` **没做**）。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice。
未改任何已存在的 `.lean`。
-/

namespace PvsNP

namespace AskSubFin3Wire

open TM
open AskSingle
open AskBranch
open AskSubFin3

/-! ## 1. 答案函数与 `qSub3F` 的空间界 -/

/-- `qSub3F`（右移版）在 `init` 语义下的答案函数：判的是**第二个**符号
（`init` 把头放在首符号，第一步右移跨过去，第二步判新的头格）。
`|z| ≤ 1` ⇒ 跨过块尾落空白 ⇒ 恒拒绝。 -/
def qAns3 (z : List Bool) : Bool :=
  match z.drop 1 with
  | [] => false
  | b :: _ => b

/-- 空输入的 `init` 形。 -/
theorem qSub3F_init_nil : qSub3F.init [] = ⟨(0 : Fin 4), [], (0 : Fin 3), []⟩ := rfl

/-- 非空输入的 `init` 形（头格 = `inp` 首符号，右带 = 其余符号）。 -/
theorem qSub3F_init_cons (b : Bool) (bs : List Bool) :
    qSub3F.init (b :: bs) = ⟨(0 : Fin 4), [], qSub3F.inp b, bs.map qSub3F.inp⟩ := rfl

/-- `0` 上走一步、右带**空**：右移补齐一格空白，左带记下原头格。 -/
theorem qSub3F_step0_nil (a : Fin 3) :
    qSub3F.step ⟨(0 : Fin 4), [], a, []⟩ = ⟨(1 : Fin 4), [a], (0 : Fin 3), []⟩ := by
  unfold TM.step
  simp [TM.halted, qSub3F, TM.move]

/-- **2 步闭式（空块）**：落拒绝态。 -/
theorem qSub3F_run2_nil :
    qSub3F.run 2 (qSub3F.init []) = ⟨(3 : Fin 4), [(0 : Fin 3)], (0 : Fin 3), []⟩ := by
  show qSub3F.step (qSub3F.step ⟨(0 : Fin 4), [], (0 : Fin 3), []⟩) = _
  rw [qSub3F_step0_nil,
    show qSub3F.step ⟨(1 : Fin 4), [(0 : Fin 3)], (0 : Fin 3), []⟩
      = ⟨(3 : Fin 4), [(0 : Fin 3)], (0 : Fin 3), []⟩ from by
      unfold TM.step; simp [TM.halted, qSub3F, TM.move]]

/-- **2 步闭式（单符号块 `[b]`）**：跨过块尾落空白 ⇒ 恒拒绝。 -/
theorem qSub3F_run2_one (b : Bool) :
    qSub3F.run 2 (qSub3F.init [b]) = ⟨(3 : Fin 4), [qSub3F.inp b], (0 : Fin 3), []⟩ := by
  show qSub3F.step (qSub3F.step ⟨(0 : Fin 4), [], qSub3F.inp b, []⟩) = _
  rw [qSub3F_step0_nil,
    show qSub3F.step ⟨(1 : Fin 4), [qSub3F.inp b], (0 : Fin 3), []⟩
      = ⟨(3 : Fin 4), [qSub3F.inp b], (0 : Fin 3), []⟩ from by
      unfold TM.step; simp [TM.halted, qSub3F, TM.move]]

/-- **2 步闭式（两符号起）**：块首 `b` 被跨过，判第二格 `inp c`：`1 ⇒ 2`、否则 `3`。 -/
theorem qSub3F_run2_two (b c : Bool) (rest : List Bool) :
    qSub3F.run 2 (qSub3F.init (b :: c :: rest))
      = ⟨(if qSub3F.inp c = 1 then (2 : Fin 4) else 3), [qSub3F.inp b], qSub3F.inp c,
          rest.map qSub3F.inp⟩ := by
  show qSub3F.step (qSub3F.step ⟨(0 : Fin 4), [], qSub3F.inp b, qSub3F.inp c ::
      rest.map qSub3F.inp⟩) = _
  rw [qSub3F_step0 _ _ _,
    show qSub3F.step ⟨(1 : Fin 4), [qSub3F.inp b], qSub3F.inp c, rest.map qSub3F.inp⟩
      = ⟨(if qSub3F.inp c = 1 then (2 : Fin 4) else 3), [qSub3F.inp b], qSub3F.inp c,
          rest.map qSub3F.inp⟩ from by
      unfold TM.step; simp [TM.halted, qSub3F, TM.move]]

/-- 2 步内停机（三档）。 -/
theorem qSub3F_halts (z : List Bool) : qSub3F.haltsWithin z 2 := by
  unfold TM.haltsWithin TM.halted
  rcases z with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · rw [qSub3F_run2_nil]; exact Or.inr rfl
  · rw [qSub3F_run2_one]; exact Or.inr rfl
  · rw [qSub3F_run2_two]
    by_cases hc : qSub3F.inp c = 1
    · rw [if_pos hc]; exact Or.inl rfl
    · rw [if_neg hc]; exact Or.inr rfl

/-- `0` 上一步后的空间 `≤ |右带| + 2`。 -/
theorem qSub3F_step0_space (a : Fin 3) (r : List (Fin 3)) :
    (qSub3F.step ⟨(0 : Fin 4), [], a, r⟩).space ≤ r.length + 2 := by
  rcases r with _ | ⟨b, r'⟩
  · rw [qSub3F_step0_nil]; simp [Cfg.space]
  · rw [qSub3F_step0 a b r']; simp [Cfg.space]; omega

/-- `init` 的空间 `≤ |z| + 2`。 -/
theorem qSub3F_init_space (z : List Bool) :
    (qSub3F.init z).space ≤ z.length + 2 := by
  cases z with
  | nil => rw [qSub3F_init_nil]; simp [Cfg.space]
  | cons b bs =>
    rw [qSub3F_init_cons]
    simp [Cfg.space]; omega

/-- 2 步后的空间 `≤ |z| + 2`。 -/
theorem qSub3F_run2_space (z : List Bool) :
    (qSub3F.run 2 (qSub3F.init z)).space ≤ z.length + 2 := by
  rcases z with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · rw [qSub3F_run2_nil]; simp [Cfg.space]
  · rw [qSub3F_run2_one]; simp [Cfg.space]
  · rw [qSub3F_run2_two]; simp [Cfg.space]; omega

/-- **任意步的空间界**：`≤ |z| + 2`（2 步后冻结）。 -/
theorem qSub3F_space_run (z : List Bool) (i : ℕ) :
    (qSub3F.run i (qSub3F.init z)).space ≤ z.length + 2 := by
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i
    · exact qSub3F_init_space z
    · cases z with
      | nil => rw [qSub3F_init_nil]; exact qSub3F_step0_space (0 : Fin 3) []
      | cons b bs =>
        rw [qSub3F_init_cons]
        show (qSub3F.step ⟨(0 : Fin 4), [], qSub3F.inp b, bs.map qSub3F.inp⟩).space
          ≤ (b :: bs).length + 2
        have h := qSub3F_step0_space (qSub3F.inp b) (bs.map qSub3F.inp)
        simp only [List.length_map, List.length_cons] at h ⊢
        omega
  · rw [TM.run_stable (M := qSub3F) (qSub3F_halts z) hi]
    exact qSub3F_run2_space z

/-! ## 2. 空间版判定 = `qAns3`，`SubAnswerSpec` -/

/-- `configCount k m S ≥ 2`（只要 `2 ≤ k*(S+1)`）。F13 的 `two_le_configCount` 只覆盖 `m = 2`，
`qSub3F` 的字母表是 `Fin 3`（`configCount 4 3 _`），需要这条 `m` 自由的版本。 -/
theorem two_le_configCount_gen (k m S : ℕ) (hk : 2 ≤ k * (S + 1)) :
    2 ≤ configCount k m S := by
  unfold configCount
  have h1 : (1 : ℕ) ≤ (m + 1) ^ S :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  calc 2 ≤ k * (S + 1) := hk
    _ = k * (S + 1) * 1 := by rw [mul_one]
    _ ≤ k * (S + 1) * (m + 1) ^ S := Nat.mul_le_mul_left _ h1
    _ ≤ k * (S + 1) * (m + 1) ^ S + 1 := Nat.le_succ _

/-- **空间版判定 = `qAns3`**：`qSub3F` 在 `|z|^2+2` 空间内判定 `qAns3 z`。 -/
theorem qSub3F_acceptsInSpace (z : List Bool) :
    acceptsInSpace qSub3F z (z.length ^ 2 + 2) = qAns3 z := by
  have hsp : ∀ i ≤ configCount 4 3 (z.length ^ 2 + 2),
      (qSub3F.run i (qSub3F.init z)).space ≤ z.length ^ 2 + 2 := by
    intro i _
    refine le_trans (qSub3F_space_run z i) ?_
    have h1 : z.length ≤ z.length ^ 2 := by
      rw [pow_two]; exact Nat.le_mul_self _
    omega
  have hstab : qSub3F.run (configCount 4 3 (z.length ^ 2 + 2)) (qSub3F.init z)
      = qSub3F.run 2 (qSub3F.init z) :=
    TM.run_stable (M := qSub3F) (qSub3F_halts z)
      (two_le_configCount_gen 4 3 _ (by omega))
  rw [show acceptsInSpace qSub3F z (z.length ^ 2 + 2)
      = decide ((qSub3F.run 2 (qSub3F.init z)).state = qSub3F.accept) from
    AskSubSpec.acceptsInSpaceBound_eq_of_run qSub3F z _ _ 2 hsp hstab]
  rcases z with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · rw [qSub3F_run2_nil]; rfl
  · rw [qSub3F_run2_one]; rfl
  · rw [qSub3F_run2_two]; cases c <;> rfl

/-- **主结论**：`qSub3F` 是 `qAns3` 的 `D = 2` 空间判定器。 -/
theorem qSub3_spec : AskDevice.SubAnswerSpec qAns3 2 :=
  ⟨{ k := 4, m := 3, M := qSub3F, d := 0 }, fun z => qSub3F_acceptsInSpace z⟩

/-! ## 3. 接进 `AskBranch.askRoundB`：具体查询块版（真运行格局） -/

/-- **接受侧接进 `askRoundB`**：与 `askRoundB_run_accept` 同形，但前提给的是**具体块** `z`
上的子机结论（`hangHalt_run_at` 的形状），结论直接写出出口格局（不再 `∃ r'`）。 -/
theorem askRoundB_run_at_accept {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (tru fal : Γ)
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
    (z : List Γ)
    (hblk : (hangHalt M ask S).run (t + 1 + (k + 2)) ((hangHalt M ask S).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, z⟩)
    (hbacc : (S.run b ⟨S.start, [], M.blank, z⟩).state = S.accept) :
    (askRoundB M ask S tru fal).run (t + 1 + (k + 2) + (1 + b + 1) + 1 + 1)
        ((askRoundB M ask S tru fal).init x)
      = ⟨Sum.inr WB.done, (S.run b ⟨S.start, [], M.blank, z⟩).left, tru,
          (S.run b ⟨S.start, [], M.blank, z⟩).right⟩ := by
  have hrun := AskSubSpec.hangHalt_run_at M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead
    hb z hblk hbacc
  have hnohalt := hangHalt_noHalt M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hb
  have haccrun : ((hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x)).state = (hangHalt M ask S).accept := by
    show ((hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x)).state = Sum.inr Ctl.acc
    simpa using congrArg Cfg.state hrun
  have h1 : ∀ j, j < t + 1 + (k + 2) + (1 + b + 1) →
      ((hangHalt M ask S).run j ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).accept ∧
      ((hangHalt M ask S).run j ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).reject := by
    intro j hj
    have hnh := hnohalt j (by omega)
    exact ⟨fun hh => hnh (Or.inl hh), fun hh => hnh (Or.inr hh)⟩
  have heA1 : WB.entryT ≠ (writeAnsB tru fal M.blank).accept := by
    show WB.entryT ≠ WB.done
    intro hh; cases hh
  have heA2 : WB.entryT ≠ (writeAnsB tru fal M.blank).reject := by
    show WB.entryT ≠ WB.bad
    intro hh; cases hh
  have hstep := seqBranch_run_bridgeA (hangHalt M ask S) (writeAnsB tru fal M.blank)
    WB.entryT WB.entryF rfl ((hangHalt M ask S).init x) (t + 1 + (k + 2) + (1 + b + 1)) h1 haccrun
    heA1 heA2
  rw [askRoundB_init]
  show (seqBranch (hangHalt M ask S) (writeAnsB tru fal M.blank) WB.entryT WB.entryF).run
    (t + 1 + (k + 2) + (1 + b + 1) + 1 + 1) (mapSt Sum.inl ((hangHalt M ask S).init x)) = _
  rw [hstep, hrun, writeAnsB_run_one_true]
  rfl

/-- **拒绝侧接进 `askRoundB`**：`askRoundB_run_at_accept` 的对偶。 -/
theorem askRoundB_run_at_reject {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (tru fal : Γ)
    (hbl : M.blank = S.blank) (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hne : S.accept ≠ S.reject)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (z : List Γ)
    (hblk : (hangHalt M ask S).run (t + 1 + (k + 2)) ((hangHalt M ask S).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, z⟩)
    (hbrej : (S.run b ⟨S.start, [], M.blank, z⟩).state = S.reject) :
    (askRoundB M ask S tru fal).run (t + 1 + (k + 2) + (1 + b + 1) + 1 + 1)
        ((askRoundB M ask S tru fal).init x)
      = ⟨Sum.inr WB.done, (S.run b ⟨S.start, [], M.blank, z⟩).left, fal,
          (S.run b ⟨S.start, [], M.blank, z⟩).right⟩ := by
  have hrun := AskSubFin3.hangHalt_run_at_rej M ask S hbl x t k b h hask hacc hrej hbuf hlen
    hhead hb hne z hblk hbrej
  have hnohalt := hangHalt_noHalt M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hb
  have hrejrun : ((hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x)).state = (hangHalt M ask S).reject := by
    show ((hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x)).state = Sum.inr Ctl.rej
    simpa using congrArg Cfg.state hrun
  have h1 : ∀ j, j < t + 1 + (k + 2) + (1 + b + 1) →
      ((hangHalt M ask S).run j ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).accept ∧
      ((hangHalt M ask S).run j ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).reject := by
    intro j hj
    have hnh := hnohalt j (by omega)
    exact ⟨fun hh => hnh (Or.inl hh), fun hh => hnh (Or.inr hh)⟩
  have hneEnds : (hangHalt M ask S).accept ≠ (hangHalt M ask S).reject := by
    show Sum.inr Ctl.acc ≠ Sum.inr Ctl.rej
    intro hh; cases hh
  have heF1 : WB.entryF ≠ (writeAnsB tru fal M.blank).accept := by
    show WB.entryF ≠ WB.done
    intro hh; cases hh
  have heF2 : WB.entryF ≠ (writeAnsB tru fal M.blank).reject := by
    show WB.entryF ≠ WB.bad
    intro hh; cases hh
  have hstep := seqBranch_run_bridgeR (hangHalt M ask S) (writeAnsB tru fal M.blank)
    WB.entryT WB.entryF hneEnds rfl ((hangHalt M ask S).init x)
    (t + 1 + (k + 2) + (1 + b + 1)) h1 hrejrun heF1 heF2
  rw [askRoundB_init]
  show (seqBranch (hangHalt M ask S) (writeAnsB tru fal M.blank) WB.entryT WB.entryF).run
    (t + 1 + (k + 2) + (1 + b + 1) + 1 + 1) (mapSt Sum.inl ((hangHalt M ask S).init x)) = _
  rw [hstep, hrun, writeAnsB_run_one_false]
  rfl

/-! ### 3.1 `qSub3F` 两个块上的子机结论 + 早停 -/

/-- `qSub3F` 在块 `1 :: rest` 上 2 步后接受。 -/
theorem qSub3F_block_yes (rest : List (Fin 3)) :
    (qSub3F.run 2 ⟨qSub3F.start, [], (0 : Fin 3), (1 : Fin 3) :: rest⟩).state
      = qSub3F.accept := by
  rw [show qSub3F.start = (0 : Fin 4) from rfl, qSub3F_run2_yes rest]
  rfl

/-- `qSub3F` 在块 `2 :: rest` 上 2 步后拒绝。 -/
theorem qSub3F_block_no (rest : List (Fin 3)) :
    (qSub3F.run 2 ⟨qSub3F.start, [], (0 : Fin 3), (2 : Fin 3) :: rest⟩).state
      = qSub3F.reject := by
  rw [show qSub3F.start = (0 : Fin 4) from rfl, qSub3F_run2_no rest]
  rfl

/-- **一般形依赖，接进 `askRoundB`**：同一台 `askRoundB M ask qSub3F 1 2`，
两条查询（检测段出口块首 `1` / `2`）⇒ 出口头格 `1` vs `2`，且两出口格局**不同**。 -/
theorem askRoundB_qSub3_depends {Q : Type} [DecidableEq Q] (M : TM Q (Fin 3)) (ask : Q)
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
    ((askRoundB M ask qSub3F (1 : Fin 3) 2).run (t₁ + 1 + (k₁ + 2) + (1 + 2 + 1) + 1 + 1)
        ((askRoundB M ask qSub3F (1 : Fin 3) 2).init x₁)).head = 1 ∧
      ((askRoundB M ask qSub3F (1 : Fin 3) 2).run (t₂ + 1 + (k₂ + 2) + (1 + 2 + 1) + 1 + 1)
        ((askRoundB M ask qSub3F (1 : Fin 3) 2).init x₂)).head = 2 ∧
      ((askRoundB M ask qSub3F (1 : Fin 3) 2).run (t₁ + 1 + (k₁ + 2) + (1 + 2 + 1) + 1 + 1)
        ((askRoundB M ask qSub3F (1 : Fin 3) 2).init x₁)) ≠
      ((askRoundB M ask qSub3F (1 : Fin 3) 2).run (t₂ + 1 + (k₂ + 2) + (1 + 2 + 1) + 1 + 1)
        ((askRoundB M ask qSub3F (1 : Fin 3) 2).init x₂)) := by
  have hex₁ : (hangHalt M ask qSub3F).run (t₁ + 1 + (k₁ + 2)) ((hangHalt M ask qSub3F).init x₁)
      = ⟨Sum.inr Ctl.pending, [], M.blank, (1 : Fin 3) :: rest₁⟩ := by
    rw [AskSubSpec.hangHalt_pre_run_exact M ask qSub3F hbl x₁ t₁ k₁ h₁ hask₁ hacc₁ hrej₁
      hbuf₁ hlen₁ hhead₁, hblk₁]
  have hex₂ : (hangHalt M ask qSub3F).run (t₂ + 1 + (k₂ + 2)) ((hangHalt M ask qSub3F).init x₂)
      = ⟨Sum.inr Ctl.pending, [], M.blank, (2 : Fin 3) :: rest₂⟩ := by
    rw [AskSubSpec.hangHalt_pre_run_exact M ask qSub3F hbl x₂ t₂ k₂ h₂ hask₂ hacc₂ hrej₂
      hbuf₂ hlen₂ hhead₂, hblk₂]
  have hb : ∀ (r' : List (Fin 3)) (i : ℕ), i < 2 →
      (qSub3F.run i ⟨qSub3F.start, [], M.blank, r'⟩).state ≠ qSub3F.accept ∧
      (qSub3F.run i ⟨qSub3F.start, [], M.blank, r'⟩).state ≠ qSub3F.reject := by
    intro r' i hi
    rw [hbl]
    exact qSub3F_early r' i hi
  have hA := askRoundB_run_at_accept M ask qSub3F (1 : Fin 3) 2 hbl x₁ t₁ k₁ 2 h₁ hask₁ hacc₁
    hrej₁ hbuf₁ hlen₁ hhead₁ hb ((1 : Fin 3) :: rest₁) hex₁ (by
      simpa [hbl] using qSub3F_block_yes rest₁)
  have hB := askRoundB_run_at_reject M ask qSub3F (1 : Fin 3) 2 hbl x₂ t₂ k₂ 2 h₂ hask₂ hacc₂
    hrej₂ hbuf₂ hlen₂ hhead₂ (by decide) hb ((2 : Fin 3) :: rest₂) hex₂ (by
      simpa [hbl] using qSub3F_block_no rest₂)
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]
  · rw [hB]
  · rw [hA, hB]
    intro hh
    cases hh

/-! ### 3.2 具体小例（`decide` 内核直算，9 步） -/

/-- **字面小例**：用 F14 的 `litOuter`（`start = 0 = ask`、`t = 0`、`k = 0`），
`askRoundB litOuter 0 qSub3F 1 2` 跑 `0+1+(0+2)+(1+2+1)+1+1 = 9` 步：
`[true]`（块首 `1`）⇒ 出口头格 `1`；`[false]`（块首 `2`）⇒ 出口头格 `2`。 -/
theorem askRoundB_qSub3_literal_depends :
    ((askRoundB AskSubFin3.litOuter 0 qSub3F (1 : Fin 3) 2).run 9
        ((askRoundB AskSubFin3.litOuter 0 qSub3F (1 : Fin 3) 2).init [true])).head = 1 ∧
      ((askRoundB AskSubFin3.litOuter 0 qSub3F (1 : Fin 3) 2).run 9
        ((askRoundB AskSubFin3.litOuter 0 qSub3F (1 : Fin 3) 2).init [false])).head = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

end AskSubFin3Wire

end PvsNP
