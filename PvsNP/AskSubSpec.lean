import PvsNP.AskQueryDep

/-!
# F13 · `SubAnswerSpec` 实例：`qSub` 真落到 `TM (Fin 4) (Fin 2)` 的空间版

F12（`NOTES_F12_QDEP.md` §5.2）列了两件剩活，本文件按配方做前一件的一半：

1. **`qSubF`**：`qSub` 的 `Fin` 版（`Bool ≡ Fin 2`，`blank = 0`、`hw = 1`），
   `start = 0 / accept = 2 / reject = 3`，两步判定查询块首符号（`init` 把头放在首符号上，
   所以第一步只挪状态、第二步判，语义与 F12 的 `qSub` 逐字一致）。
2. 空间界：`qSubF_space_run`（任意步 `space ≤ |z|+2`）+ `qSubF_run2_nil/cons`（2 步闭式）。
3. `acceptsInSpaceBound_eq_of_run`（机器层小引理）+ `TM.runInSpace_eq_run` ⇒
   `qSubF_acceptsInSpace : acceptsInSpace qSubF z (|z|^2+2) = qAns z`。
4. **`qSub_spec : SubAnswerSpec qAns 2`**。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice。
-/

namespace PvsNP

namespace AskSubSpec

open TM
open AskQueryDep

/-! ## 1. `Fin` 版子机 `qSubF` -/

/-- 子机 `Fin` 版：`0` 起、`1` 中转、`2` 接受、`3` 拒绝；`blank = 0`、`hw = 1`、其余 `0`。
两步判定 `init` 头格（= 查询块首符号）：`1 ⇒ accept`，否则 `reject`。 -/
def qSubF : TM (Fin 4) (Fin 2) where
  start := 0
  accept := 2
  reject := 3
  blank := 0
  inp := fun b => if b then 1 else 0
  δ q a :=
    if q = 0 then (1, a, Dir.stay)
    else if q = 1 then (if a = 1 then 2 else 3, a, Dir.stay)
    else (q, a, Dir.stay)

/-- `0` 上走一步：只挪状态到 `1`（带子逐字）。 -/
theorem qSubF_step0 (a : Fin 2) (r : List (Fin 2)) :
    qSubF.step ⟨0, [], a, r⟩ = ⟨1, [], a, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSubF, TM.move]

/-- `1` 上走一步：头格 `1` ⇒ `2`（接受），否则 `3`（拒绝）。 -/
theorem qSubF_step1 (a : Fin 2) (r : List (Fin 2)) :
    qSubF.step ⟨1, [], a, r⟩ = ⟨(if a = 1 then 2 else 3), [], a, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSubF, TM.move]

/-- 空输入的 `init` 形。 -/
theorem qSubF_init_nil : qSubF.init [] = ⟨(0 : Fin 4), [], 0, []⟩ := rfl

/-- 非空输入的 `init` 形。 -/
theorem qSubF_init_cons (b : Bool) (bs : List Bool) :
    qSubF.init (b :: bs)
      = ⟨(0 : Fin 4), [], (if b then 1 else 0), bs.map (fun x => if x then 1 else 0)⟩ := rfl

/-- **2 步闭式（空块）**：落拒绝态。 -/
theorem qSubF_run2_nil : qSubF.run 2 (qSubF.init []) = ⟨(3 : Fin 4), [], 0, []⟩ := by
  show qSubF.step (qSubF.step (qSubF.init [])) = _
  rw [qSubF_init_nil, qSubF_step0, qSubF_step1]
  rfl

/-- **2 步闭式（非空块）**：块首 `true` ⇒ `2`，否则 `3`。 -/
theorem qSubF_run2_cons (b : Bool) (bs : List Bool) :
    qSubF.run 2 (qSubF.init (b :: bs))
      = ⟨(if b then 2 else 3), [], (if b then 1 else 0),
          bs.map (fun x => if x then 1 else 0)⟩ := by
  show qSubF.step (qSubF.step (qSubF.init (b :: bs))) = _
  rw [qSubF_init_cons, qSubF_step0, qSubF_step1]
  cases b <;> rfl

/-- 2 步内停机。 -/
theorem qSubF_halts (z : List Bool) : qSubF.haltsWithin z 2 := by
  unfold TM.haltsWithin TM.halted
  cases z with
  | nil => rw [qSubF_run2_nil]; exact Or.inr rfl
  | cons b bs =>
    rw [qSubF_run2_cons]
    cases b with
    | false => exact Or.inr rfl
    | true => exact Or.inl rfl

/-- 2 步后的空间 `≤ |z| + 2`。 -/
theorem qSubF_run2_space (z : List Bool) :
    (qSubF.run 2 (qSubF.init z)).space ≤ z.length + 2 := by
  cases z with
  | nil => rw [qSubF_run2_nil]; simp [Cfg.space]
  | cons b bs => rw [qSubF_run2_cons]; simp [Cfg.space]; omega

/-- **任意步的空间界**：`≤ |z| + 2`（2 步后冻结）。 -/
theorem qSubF_space_run (z : List Bool) (i : ℕ) :
    (qSubF.run i (qSubF.init z)).space ≤ z.length + 2 := by
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i
    · show (qSubF.init z).space ≤ z.length + 2
      cases z with
      | nil => rw [qSubF_init_nil]; simp [Cfg.space]
      | cons b bs => rw [qSubF_init_cons]; simp [Cfg.space]; omega
    · cases z with
      | nil =>
        rw [show qSubF.run 1 (qSubF.init []) = qSubF.step (qSubF.init []) from rfl,
          qSubF_init_nil, qSubF_step0]
        simp [Cfg.space]
      | cons b bs =>
        rw [show qSubF.run 1 (qSubF.init (b :: bs)) = qSubF.step (qSubF.init (b :: bs)) from rfl,
          qSubF_init_cons, qSubF_step0]
        simp [Cfg.space]; omega
  · rw [TM.run_stable (M := qSubF) (qSubF_halts z) hi]
    exact qSubF_run2_space z

/-! ## 2. 空间版判定 = `qAns` -/

/-- **机器层小引理**：「停在 `t` 步的格局上、全程装得进 `S`」⇒ `acceptsInSpaceBound` 就是
`decide (第 t 步状态 = accept)`。拆开就是 `runInSpace_eq_run` + 一次格局改写。 -/
theorem acceptsInSpaceBound_eq_of_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (x : List Bool) (S tmax t : ℕ)
    (hsp : ∀ i ≤ tmax, (M.run i (M.init x)).space ≤ S)
    (hstab : M.run tmax (M.init x) = M.run t (M.init x)) :
    M.acceptsInSpaceBound x S tmax = decide ((M.run t (M.init x)).state = M.accept) := by
  unfold TM.acceptsInSpaceBound
  rw [TM.runInSpace_eq_run M S tmax (M.init x) hsp, hstab]

/-- `2 ≤ configCount 4 2 S`（`configCount = 4*(S+1)*3^S+1`）。 -/
theorem two_le_configCount (S : ℕ) : 2 ≤ configCount 4 2 S := by
  have h1 : (1 : ℕ) ≤ 3 ^ S := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have h2 : 4 * (S + 1) * 1 ≤ 4 * (S + 1) * 3 ^ S := Nat.mul_le_mul_left _ h1
  simp only [mul_one] at h2
  unfold configCount
  calc 2 ≤ 4 * (S + 1) := by omega
    _ ≤ 4 * (S + 1) * 3 ^ S := h2
    _ ≤ 4 * (S + 1) * 3 ^ S + 1 := by omega

/-- **空间版判定 = `qAns`**：`qSubF` 在 `|z|^2+2` 空间内判定 `qAns z`。 -/
theorem qSubF_acceptsInSpace (z : List Bool) :
    acceptsInSpace qSubF z (z.length ^ 2 + 2) = qAns z := by
  have hsp : ∀ i ≤ configCount 4 2 (z.length ^ 2 + 2),
      (qSubF.run i (qSubF.init z)).space ≤ z.length ^ 2 + 2 := by
    intro i _
    refine le_trans (qSubF_space_run z i) ?_
    have h1 : z.length ≤ z.length ^ 2 := by
      rw [pow_two]; exact Nat.le_mul_self _
    omega
  have hstab : qSubF.run (configCount 4 2 (z.length ^ 2 + 2)) (qSubF.init z)
      = qSubF.run 2 (qSubF.init z) :=
    TM.run_stable (M := qSubF) (qSubF_halts z) (two_le_configCount _)
  rw [show acceptsInSpace qSubF z (z.length ^ 2 + 2)
      = decide ((qSubF.run 2 (qSubF.init z)).state = qSubF.accept) from
    acceptsInSpaceBound_eq_of_run qSubF z _ _ 2 hsp hstab]
  cases z with
  | nil => rw [qSubF_run2_nil]; rfl
  | cons b bs => rw [qSubF_run2_cons]; cases b <;> rfl

/-- **主结论**：`qSub`（`Fin` 版）是 `qAns` 的 `D = 2` 空间判定器。 -/
theorem qSub_spec : AskDevice.SubAnswerSpec qAns 2 :=
  ⟨{ k := 4, m := 2, M := qSubF, d := 0 }, fun z => qSubF_acceptsInSpace z⟩

/-! ## 3. 逐 `r'` 版：把 `∃ r'` 与带上**实际块**对上

`AskSingle.hangHalt_run` 的 `hbacc : ∀ r', …` 是瓶颈。这里两步：

1. `hang_scan_run_exact` / `hangHalt_pre_run_exact`：检测段的出口右带**闭式**给出
   （`left.reverse ++ head :: right`），不再是 `∃`；
2. `hangHalt_run_at`：同一台 `hangHalt`，前提只吃**一个**具体块 `z` 上的子机结论
   `hbacc z`，出口带子就直接是 `S.run b …z` 的带子。
-/

open AskSingle

/-- **扫描段闭式**（`hang` 机器）：左带全非空白 ⇒ `k+2` 步后停在 `pending`，
右带恰为 `l.reverse ++ g :: r`。 -/
theorem hang_scan_run_exact {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (l : List Γ) (g : Γ)
    (r : List Γ) (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    (AskHang.hang M ask S).run (l.length + 2) ⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩
      = ⟨Sum.inr AskHang.Ctl.pending, [], M.blank, l.reverse ++ g :: r⟩ := by
  induction l generalizing g r with
  | nil =>
    have h1 : (AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, [], g, r⟩
        = ⟨Sum.inr AskHang.Ctl.scan, [], M.blank, g :: r⟩ := by
      have hnh := AskHang.not_halted_scan M ask S ⟨Sum.inr AskHang.Ctl.scan, [], g, r⟩ rfl
      have hδ : (AskHang.hang M ask S).δ (Sum.inr AskHang.Ctl.scan) g
          = (Sum.inr AskHang.Ctl.scan, g, Dir.left) := by
        simp only [AskHang.hang, hg, ↓reduceIte]
      rw [TM.step, if_neg hnh, hδ]
      rfl
    have h2 : (AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, [], M.blank, g :: r⟩
        = ⟨Sum.inr AskHang.Ctl.pending, [], M.blank, g :: r⟩ := by
      have hnh := AskHang.not_halted_scan M ask S
        ⟨Sum.inr AskHang.Ctl.scan, [], M.blank, g :: r⟩ rfl
      have hδ : (AskHang.hang M ask S).δ (Sum.inr AskHang.Ctl.scan) M.blank
          = (Sum.inr AskHang.Ctl.pending, M.blank, Dir.stay) := by
        simp only [AskHang.hang, ↓reduceIte]
      rw [TM.step, if_neg hnh, hδ]
      rfl
    show (AskHang.hang M ask S).run 2 ⟨Sum.inr AskHang.Ctl.scan, [], g, r⟩ = _
    show (AskHang.hang M ask S).run 1
      ((AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, [], g, r⟩) = _
    rw [h1]
    show (AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, [], M.blank, g :: r⟩ = _
    rw [h2]
    simp
  | cons b l ih =>
    have hb : b ≠ M.blank := hl b (by simp)
    have hl' : ∀ a ∈ l, a ≠ M.blank := fun a ha => hl a (by simp [ha])
    have h1 : (AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, b :: l, g, r⟩
        = ⟨Sum.inr AskHang.Ctl.scan, l, b, g :: r⟩ := by
      have hnh := AskHang.not_halted_scan M ask S
        ⟨Sum.inr AskHang.Ctl.scan, b :: l, g, r⟩ rfl
      have hδ : (AskHang.hang M ask S).δ (Sum.inr AskHang.Ctl.scan) g
          = (Sum.inr AskHang.Ctl.scan, g, Dir.left) := by
        simp only [AskHang.hang, hg, ↓reduceIte]
      rw [TM.step, if_neg hnh]
      simp only [hδ]
      simp [TM.move]
    rw [show (b :: l).length + 2 = (l.length + 2) + 1 from by simp]
    rw [show (AskHang.hang M ask S).run ((l.length + 2) + 1)
          ⟨Sum.inr AskHang.Ctl.scan, b :: l, g, r⟩
        = (AskHang.hang M ask S).run (l.length + 2)
            ((AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, b :: l, g, r⟩) from rfl]
    rw [h1, ih b (g :: r) hl' hb]
    simp [List.reverse_cons]

/-- **检测段闭式**（`hangHalt` 版）：`t+1+(k+2)` 步后停在 `pending`，
右带恰为 **检测前**内层格局的 `left.reverse ++ head :: right`。 -/
theorem hangHalt_pre_run_exact {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (hbl : M.blank = S.blank) (x : List Bool) (t k : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank) :
    (hangHalt M ask S).run (t + 1 + (k + 2)) ((hangHalt M ask S).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank,
          (M.run t (M.init x)).left.reverse ++ (M.run t (M.init x)).head ::
            (M.run t (M.init x)).right⟩ := by
  have hinit : (hangHalt M ask S).init x = mapEmb ((AskHang.hang M ask S).init x) := by
    cases x <;> rfl
  have hpre : (AskHang.hang M ask S).run (t + 1 + (k + 2)) ((AskHang.hang M ask S).init x)
      = ⟨Sum.inr AskHang.Ctl.pending, [], M.blank,
          (M.run t (M.init x)).left.reverse ++ (M.run t (M.init x)).head ::
            (M.run t (M.init x)).right⟩ := by
    have hi : (AskHang.hang M ask S).init x
        = ⟨Sum.inl (M.init x).state, (M.init x).left, (M.init x).head, (M.init x).right⟩ := by
      cases x <;> rfl
    rw [hi, TM.run_add (M := AskHang.hang M ask S) (t + 1) (k + 2),
      AskHang.run_to_scan M ask S t (M.init x) h hask hacc hrej, ← hlen]
    exact hang_scan_run_exact M ask S _ _ _ hbuf hhead
  rw [hinit, AskSingle.run_emb M ask S hbl ((AskHang.hang M ask S).init x) (t + 1 + (k + 2))
    (hang_detect_prov M ask S x t k h hask hacc hrej hbuf hlen hhead), hpre]
  rfl

/-- **逐 `r'` 版主定理**：与 `hangHalt_run` 同形，但
(a) 前提给的是**具体查询块** `z` 上的子机结论 `hbacc z`（不是 `∀ r'`）；
(b) 前提 `hblk` 把检测段出口与该块对上；
(c) 结论里带子直接是 `S.run b …z` 的带子（真停机 `Ctl.acc`）。 -/
theorem hangHalt_run_at {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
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
    (z : List Γ)
    (hblk : (hangHalt M ask S).run (t + 1 + (k + 2)) ((hangHalt M ask S).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, z⟩)
    (hbacc : (S.run b ⟨S.start, [], M.blank, z⟩).state = S.accept) :
    (hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1)) ((hangHalt M ask S).init x)
      = ⟨Sum.inr Ctl.acc, (S.run b ⟨S.start, [], M.blank, z⟩).left,
          (S.run b ⟨S.start, [], M.blank, z⟩).head,
          (S.run b ⟨S.start, [], M.blank, z⟩).right⟩ := by
  rw [show t + 1 + (k + 2) + (1 + b + 1) = (t + 1 + (k + 2)) + (1 + b + 1) by omega,
    TM.run_add, hblk]
  rw [show 1 + b + 1 = (1 + b) + 1 by omega,
    AskHang.run_succ (M := hangHalt M ask S) (1 + b),
    run_dispatch_sub M ask S hbl z b (hb z), hbacc, step_accept M ask S]

/-! ## 4. 一般形字面闭环：`hangHalt` + 右移版子机 `qSubR`（`Fin 2` 带）

`hangHalt` 交接时头在**空白**、查询块在右带，所以子机要「先右移一格再判」（F12 `qSub` 的形态）。
`qSubR` 就是它在 `Fin 4 × Fin 2` 上的版本；配合 §3 的 `hangHalt_pre_run_exact`，
「检测段出口带上实际块」这件事不再需要 `decide`，一般形直接闭环。
-/

/-- 右移版子机（`Fin` 版 `qSub`）：`0` 上右移一格扫进查询块，`1` 上按块首符号判。 -/
def qSubR : TM (Fin 4) (Fin 2) where
  start := 0
  accept := 2
  reject := 3
  blank := 0
  inp := fun b => if b then 1 else 0
  δ q a :=
    if q = 0 then (1, a, Dir.right)
    else if q = 1 then (if a = 1 then 2 else 3, a, Dir.stay)
    else (q, a, Dir.stay)

theorem qSubR_step0 (a : Fin 2) (b : Fin 2) (r : List (Fin 2)) :
    qSubR.step ⟨0, [], a, b :: r⟩ = ⟨1, [a], b, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSubR, TM.move]

theorem qSubR_step1 (a : Fin 2) (l : List (Fin 2)) (r : List (Fin 2)) :
    qSubR.step ⟨1, l, a, r⟩ = ⟨(if a = 1 then 2 else 3), l, a, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSubR, TM.move]

/-- **2 步闭式**：块首 `1` ⇒ 接受，带子 `[0]` / `1` / `rest`。 -/
theorem qSubR_run2_yes (rest : List (Fin 2)) :
    qSubR.run 2 ⟨(0 : Fin 4), [], (0 : Fin 2), (1 : Fin 2) :: rest⟩
      = ⟨(2 : Fin 4), [0], 1, rest⟩ := by
  show qSubR.step (qSubR.step ⟨(0 : Fin 4), [], (0 : Fin 2), (1 : Fin 2) :: rest⟩) = _
  rw [qSubR_step0, qSubR_step1]
  rfl

/-- 2 步内不进停机态。 -/
theorem qSubR_early (r' : List (Fin 2)) :
    ∀ i, i < 2 → (qSubR.run i ⟨qSubR.start, [], qSubR.blank, r'⟩).state ≠ qSubR.accept ∧
      (qSubR.run i ⟨qSubR.start, [], qSubR.blank, r'⟩).state ≠ qSubR.reject := by
  intro i hi
  interval_cases i
  · show (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3
    exact ⟨by decide, by decide⟩
  · show (qSubR.step ⟨(0 : Fin 4), [], (0 : Fin 2), r'⟩).state ≠ 2 ∧
      (qSubR.step ⟨(0 : Fin 4), [], (0 : Fin 2), r'⟩).state ≠ 3
    cases r' with
    | nil =>
      rw [show qSubR.step ⟨(0 : Fin 4), [], (0 : Fin 2), []⟩ = ⟨1, [0], 0, []⟩ from by
        unfold TM.step; simp [TM.halted, qSubR, TM.move]]
      refine ⟨?_, ?_⟩ <;> simp
    | cons b r =>
      rw [qSubR_step0]
      refine ⟨?_, ?_⟩ <;> simp

/-- **一般形（接受侧）**：外机 `M : TM Q (Fin 2)`、子机 `qSubR`，
检测段出口的查询块正是 `1 :: rest` ⇒ 整机真停机在 `Ctl.acc`，带子 `[0] / 1 / rest`。 -/
theorem hangHalt_run_qSubR_yes {Q : Type} [DecidableEq Q] (M : TM Q (Fin 2)) (ask : Q)
    (x : List Bool) (t k : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = (0 : Fin 2))
    (rest : List (Fin 2))
    (hblk : (M.run t (M.init x)).left.reverse ++ (M.run t (M.init x)).head ::
        (M.run t (M.init x)).right = (1 : Fin 2) :: rest) :
    (hangHalt M ask qSubR).run (t + 1 + (k + 2) + (1 + 2 + 1)) ((hangHalt M ask qSubR).init x)
      = ⟨Sum.inr Ctl.acc, [0], 1, rest⟩ := by
  have hex0 := hangHalt_pre_run_exact M ask qSubR hbl x t k h hask hacc hrej hbuf hlen hhead
  have hex : (hangHalt M ask qSubR).run (t + 1 + (k + 2)) ((hangHalt M ask qSubR).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, (1 : Fin 2) :: rest⟩ := by
    rw [hex0, hblk]
  have hbacc : (qSubR.run 2 ⟨qSubR.start, [], qSubR.blank, (1 : Fin 2) :: rest⟩).state
      = qSubR.accept := by
    rw [show qSubR.start = (0 : Fin 4) from rfl, show qSubR.blank = (0 : Fin 2) from rfl,
      qSubR_run2_yes rest]
    rfl
  have hb : ∀ (r' : List (Fin 2)) (i : ℕ), i < 2 →
      (qSubR.run i ⟨qSubR.start, [], M.blank, r'⟩).state ≠ qSubR.accept ∧
      (qSubR.run i ⟨qSubR.start, [], M.blank, r'⟩).state ≠ qSubR.reject := by
    intro r' i hi
    rw [hbl]
    exact qSubR_early r' i hi
  have hrun := hangHalt_run_at M ask qSubR hbl x t k 2 h hask hacc hrej hbuf hlen hhead
    hb ((1 : Fin 2) :: rest) hex hbacc
  rw [hrun, hbl]
  have h2 : qSubR.run 2 ⟨qSubR.start, [], (0 : Fin 2), (1 : Fin 2) :: rest⟩
      = ⟨(2 : Fin 4), [0], 1, rest⟩ := qSubR_run2_yes rest
  rw [h2]

end AskSubSpec

end PvsNP
