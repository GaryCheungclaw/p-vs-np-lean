import PvsNP.AskLoopN

/-!
# F9 · 「每圈 +1」的几何：扫描段出口右带 = `反向查询块 ++ 头像 :: 原余带`

F8 的 `space_linear` 把「每圈右带 +1」当**调用方假设**（`|r_N| ≤ |x| + N`）。
本文件把它从 `AskHang` 的扫描/收尾几何里挖出来：

1. `scan_run_exact`：扫描 `k+2` 步后右带**精确**是 `l.reverse ++ (g :: r)`
   （`AskHang.scan_run` 只给 `∃ r'`）；先对 `hang` 证，再用 `run_emb` 搬给 `hangHalt`；
2. `pre_exact` / `exit_exact`：整段挂机出口右带 = `(M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)`；
3. `askRound_run_exact`：接上 `seq` + 写回，一问出口右带就是上面那条（左带空、头 = `ans`）；
4. `round_right_succ` / `round_cells_succ`：**答案格 + 原查询块** ⇒ 右带 `r' = ans :: r`、格数 `+1`。

注意：写回只改头格，所以出口「加了 `ans`」而**不是**「原地不动」；这正是 F7 §5 差的那一。
零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/

namespace PvsNP

namespace AskGeom

open TM
open AskSingle (Ctl)

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)

/-! ## 1. 扫描段：精确右带 -/

/-- 扫描段（`hang`）：`k+2` 步后右带 = `l.reverse ++ (g :: r)`（把查询块逐格搬到右带）。 -/
theorem scan_run_exact_hang (l : List Γ) (g : Γ) (r : List Γ)
    (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    (AskHang.hang M ask S).run (l.length + 2) ⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩
      = ⟨Sum.inr AskHang.Ctl.pending, [], M.blank, l.reverse ++ (g :: r)⟩ := by
  induction l generalizing g r with
  | nil =>
    have h1 : (AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, [], g, r⟩
        = ⟨Sum.inr AskHang.Ctl.scan, [], M.blank, g :: r⟩ := by
      rw [TM.step, if_neg (AskHang.not_halted_scan M ask S _ rfl)]
      have hδ : (AskHang.hang M ask S).δ (Sum.inr AskHang.Ctl.scan) g
          = (Sum.inr AskHang.Ctl.scan, g, Dir.left) := by
        simp only [AskHang.hang, hg, ↓reduceIte]
      rw [hδ]
      rfl
    have h2 : (AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, [], M.blank, g :: r⟩
        = ⟨Sum.inr AskHang.Ctl.pending, [], M.blank, g :: r⟩ := by
      rw [TM.step, if_neg (AskHang.not_halted_scan M ask S _ rfl)]
      have hδ : (AskHang.hang M ask S).δ (Sum.inr AskHang.Ctl.scan) M.blank
          = (Sum.inr AskHang.Ctl.pending, M.blank, Dir.stay) := by
        simp only [AskHang.hang, ↓reduceIte]
      rw [hδ]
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
      rw [TM.step, if_neg (AskHang.not_halted_scan M ask S _ rfl)]
      have hδ : (AskHang.hang M ask S).δ (Sum.inr AskHang.Ctl.scan) g
          = (Sum.inr AskHang.Ctl.scan, g, Dir.left) := by
        simp only [AskHang.hang, hg, ↓reduceIte]
      rw [hδ]
      simp [TM.move]
    have hrec := ih b (g :: r) hl' hb
    have hlen : (b :: l).length + 2 = (l.length + 2) + 1 := by simp
    rw [hlen]
    show (AskHang.hang M ask S).run (l.length + 2)
      ((AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, b :: l, g, r⟩) = _
    rw [h1, hrec]
    simp [List.reverse_cons]

/-- 扫描段（`hangHalt`）：靠 `run_emb` 从 `hang` 搬过来（扫描段状态一直是 `scan`）。 -/
theorem scan_run_exact (hbl : M.blank = S.blank) (l : List Γ) (g : Γ) (r : List Γ)
    (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    (AskSingle.hangHalt M ask S).run (l.length + 2) ⟨Sum.inr Ctl.scan, l, g, r⟩
      = ⟨Sum.inr Ctl.pending, [], M.blank, l.reverse ++ (g :: r)⟩ := by
  have hst : ∀ i < l.length + 2,
      ((AskHang.hang M ask S).run i ⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩).state
        = Sum.inr AskHang.Ctl.scan := fun i hi =>
    AskSingle.scan_state_le M ask S l g r hl hg i (by omega)
  have hav : ∀ i < l.length + 2,
      ((AskHang.hang M ask S).run i ⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩).state
          ≠ Sum.inl M.accept ∧
      ((AskHang.hang M ask S).run i ⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩).state
          ≠ Sum.inl M.reject ∧
      ((AskHang.hang M ask S).run i ⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩).state
          ≠ Sum.inr (AskHang.Ctl.sub S.accept) ∧
      ((AskHang.hang M ask S).run i ⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩).state
          ≠ Sum.inr (AskHang.Ctl.sub S.reject) := by
    intro i hi
    rw [hst i hi]
    exact ⟨fun h => Sum.inr_ne_inl h, fun h => Sum.inr_ne_inl h,
      fun h => AskSingle.scan_ne_sub S.accept h, fun h => AskSingle.scan_ne_sub S.reject h⟩
  have hemb := AskSingle.run_emb M ask S hbl
    (⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩ : Cfg (Q ⊕ AskHang.Ctl Qs) Γ) (l.length + 2) hav
  rw [show (⟨Sum.inr Ctl.scan, l, g, r⟩ : Cfg (Q ⊕ Ctl Qs) Γ)
      = AskSingle.mapEmb (⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩ : Cfg (Q ⊕ AskHang.Ctl Qs) Γ)
      from rfl]
  rw [hemb, scan_run_exact_hang M ask S l g r hl hg]
  rfl

/-! ## 2. 检测段 / 挂机段出口右带（任意起始格局） -/

section FromConfig

/-- 检测段（`hang`）精确右带：`t+1+(k+2)` 步后 = `(M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)`。 -/
theorem hang_pre_exact (c : Cfg Q Γ) (t k : ℕ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t c).left, a ≠ M.blank)
    (hlen : (M.run t c).left.length = k)
    (hhead : (M.run t c).head ≠ M.blank) :
    (AskHang.hang M ask S).run (t + 1 + (k + 2))
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr AskHang.Ctl.pending, [], M.blank,
          (M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)⟩ := by
  have hs := AskHang.run_to_scan M ask S t c h hask hacc hrej
  rw [show t + 1 + (k + 2) = (t + 1) + (k + 2) by omega,
    TM.run_add (M := AskHang.hang M ask S) (t + 1) (k + 2), hs, ← hlen]
  exact scan_run_exact_hang M ask S _ _ _ hbuf hhead

/-- 检测段（`hangHalt`）精确右带：同一条，经 `run_emb`。 -/
theorem pre_exact (hbl : M.blank = S.blank) (c : Cfg Q Γ) (t k : ℕ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t c).left, a ≠ M.blank)
    (hlen : (M.run t c).left.length = k)
    (hhead : (M.run t c).head ≠ M.blank) :
    (AskSingle.hangHalt M ask S).run (t + 1 + (k + 2))
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr Ctl.pending, [], M.blank,
          (M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)⟩ := by
  have hav := AskLoop.hang_detect_prov_from M ask S c t k h hask hacc hrej hbuf hlen hhead
  have hemb := AskSingle.run_emb M ask S hbl
    (⟨Sum.inl c.state, c.left, c.head, c.right⟩ : Cfg (Q ⊕ AskHang.Ctl Qs) Γ)
    (t + 1 + (k + 2)) hav
  rw [AskLoop.mapEmb_inl_cfg] at hemb
  rw [hemb, hang_pre_exact M ask S c t k h hask hacc hrej hbuf hlen hhead]
  rfl

/-- **挂机段出口**（精确）：`t+1+(k+2)+(1+b+1)` 步落接受态，右带 = 反向查询块 + 头像 :: 余带。 -/
theorem exit_exact (hbl : M.blank = S.blank) (c : Cfg Q Γ) (t k b : ℕ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t c).left, a ≠ M.blank)
    (hlen : (M.run t c).left.length = k)
    (hhead : (M.run t c).head ≠ M.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩) :
    (AskSingle.hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr Ctl.acc, [], M.blank,
          (M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)⟩ := by
  rw [show t + 1 + (k + 2) + (1 + b + 1) = (t + 1 + (k + 2)) + (1 + b + 1) by omega,
    TM.run_add, pre_exact M ask S hbl c t k h hask hacc hrej hbuf hlen hhead]
  rw [show 1 + b + 1 = (1 + b) + 1 by omega,
    AskHang.run_succ (M := AskSingle.hangHalt M ask S) (1 + b),
    AskSingle.run_dispatch_sub M ask S hbl _ b (hb _), hrest _,
    AskSingle.step_accept M ask S]

/-- **一问整趟**（精确右带）：接上 `seq` 交接 1 步 + 写回 1 步，
出口 `⟨Sum.inr 1, [], ans, r'⟩`，`r' = (M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)`。 -/
theorem askRound_run_exact (c : Cfg Q Γ) (t k b : ℕ) (ans : Γ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t c).left, a ≠ M.blank)
    (hlen : (M.run t c).left.length = k)
    (hhead : (M.run t c).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩) :
    (AskLoop.askRound M ask S ans).run (AskLoopN.Tr t k b)
        ⟨Sum.inl (Sum.inl c.state), c.left, c.head, c.right⟩
      = ⟨Sum.inr (1 : Fin 4), [], ans,
          (M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)⟩ := by
  -- 记 `R` 为出口右带
  have hexit := exit_exact M ask S hbl c t k b h hask hacc hrej hbuf hlen hhead hb hrest
  have hnoHalt :=
    AskLoop.hangHalt_noHalt_from M ask S hbl c t k b h hask hacc hrej hbuf hlen hhead hb
  have hM : ∀ i < t + 1 + (k + 2) + (1 + b + 1),
      ((AskSingle.hangHalt M ask S).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
        ≠ (AskSingle.hangHalt M ask S).accept ∧
      ((AskSingle.hangHalt M ask S).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
        ≠ (AskSingle.hangHalt M ask S).reject := by
    intro i hi
    have hi' : i ≤ t + 1 + (k + 2) + (1 + b) := by omega
    exact ⟨fun hh => hnoHalt i hi' (Or.inl hh), fun hh => hnoHalt i hi' (Or.inr hh)⟩
  have hN : ∀ i < 1,
      ((AskLoop.writeAnsAcc ans M.blank).run i
        ⟨(AskLoop.writeAnsAcc ans M.blank).start, [], M.blank,
          (M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)⟩).state
          ≠ (AskLoop.writeAnsAcc ans M.blank).accept ∧
      ((AskLoop.writeAnsAcc ans M.blank).run i
        ⟨(AskLoop.writeAnsAcc ans M.blank).start, [], M.blank,
          (M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)⟩).state
          ≠ (AskLoop.writeAnsAcc ans M.blank).reject := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨fun hh => AskLoop.writeAnsAcc_noHalt_zero ans M.blank [] M.blank _ (Or.inl hh),
      fun hh => AskLoop.writeAnsAcc_noHalt_zero ans M.blank [] M.blank _ (Or.inr hh)⟩
  have hseq := TM.seq_run_accept_from' (M := AskSingle.hangHalt M ask S)
    (N := AskLoop.writeAnsAcc ans M.blank) (hbl := rfl)
    (⟨Sum.inl c.state, c.left, c.head, c.right⟩ : Cfg (Q ⊕ AskSingle.Ctl Qs) Γ)
    ⟨Sum.inr AskSingle.Ctl.acc, [], M.blank,
      (M.run t c).left.reverse ++ ((M.run t c).head :: (M.run t c).right)⟩
    hexit hM rfl 1 hN
  have hw : ∀ (l : List Γ) (a : Γ) (r : List Γ),
      (AskLoop.writeAnsAcc ans M.blank).run 1
        ⟨(AskLoop.writeAnsAcc ans M.blank).start, l, a, r⟩ = ⟨1, l, ans, r⟩ := by
    intro l a r
    exact AskLoop.writeAnsAcc_run_one ans M.blank l a r
  simp only [AskLoop.askRound]
  rw [hseq, hw]

/-! ## 3. 「每圈 +1」：答案格 + 原查询块 -/

/-- **每圈 +1（几何版）**：若问点格局是 `left = []`、`head = ans`、`right = r`，
则一问出口右带**精确**是 `ans :: r` —— 答案格 + 原查询块。 -/
theorem round_right_succ (c : Cfg Q Γ) (t k b : ℕ) (ans : Γ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t c).left, a ≠ M.blank)
    (hlen : (M.run t c).left.length = k)
    (hhead : (M.run t c).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (hL : (M.run t c).left = []) (hHd : (M.run t c).head = ans)
    (hRt : (M.run t c).right = c.right) :
    (AskLoop.askRound M ask S ans).run (AskLoopN.Tr t k b)
        ⟨Sum.inl (Sum.inl c.state), c.left, c.head, c.right⟩
      = ⟨Sum.inr (1 : Fin 4), [], ans, ans :: c.right⟩ := by
  rw [askRound_run_exact M ask S c t k b ans h hask hacc hrej hbuf hlen hhead hbl hb hrest,
    hL, hHd, hRt]
  rfl

/-- **每圈 +1（格数版）**：`cells` 恰多 1（左带空 ⇒ 只看右带）。 -/
theorem round_cells_succ (c : Cfg Q Γ) (t k b : ℕ) (ans : Γ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t c).left, a ≠ M.blank)
    (hlen : (M.run t c).left.length = k)
    (hhead : (M.run t c).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (hL : (M.run t c).left = []) (hHd : (M.run t c).head = ans)
    (hRt : (M.run t c).right = c.right) (hlc : c.left = []) :
    AskSpace.cells ((AskLoop.askRound M ask S ans).run (AskLoopN.Tr t k b)
        ⟨Sum.inl (Sum.inl c.state), c.left, c.head, c.right⟩)
      = AskSpace.cells c + 1 := by
  rw [round_right_succ M ask S c t k b ans h hask hacc hrej hbuf hlen hhead hbl hb hrest
    hL hHd hRt]
  simp only [AskSpace.cells, List.length_cons, List.length_nil, hlc]
  omega

end FromConfig

/-! ## 4. 抬到 N 圈：中间圈右带 = `ans^n ++ r` -/

section Loop

variable (N : ℕ) (ans : Γ)

/-- 常数序列的拼接交换：`a^n ++ a :: r = a :: (a^n ++ r)`。 -/
private lemma replicate_append_cons (n : ℕ) (r : List Γ) :
    List.replicate n ans ++ ans :: r = ans :: (List.replicate n ans ++ r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

set_option maxHeartbeats 1000000 in
/-- 一圈的几何版提升到循环机（计数 `k` 任意）。 -/
theorem round_run_exact_lift (t kb bb : ℕ) (hbl : M.blank = S.blank)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject) (hans : ans ≠ M.blank)
    (hkb : kb = 0)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < bb →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run bb ⟨S.start, [], M.blank, r'⟩
      = ⟨S.accept, [], M.blank, r'⟩)
    (h₂ : ∀ r' : List Γ,
      (∀ i < t, (M.run i ⟨M.start, [], ans, r'⟩).state ≠ ask ∧
        ¬ M.halted (M.run i ⟨M.start, [], ans, r'⟩)) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).state = ask ∧
      (M.run t ⟨M.start, [], ans, r'⟩).left = [] ∧
      (M.run t ⟨M.start, [], ans, r'⟩).head = ans ∧
      (M.run t ⟨M.start, [], ans, r'⟩).right = r')
    (k : Fin (N+1)) (r : List Γ) :
    (AskLoopN.askLoopN N M ask S ans).run (AskLoopN.Tr t kb bb)
        ⟨Sum.inl (k, Sum.inl (Sum.inl M.start)), [], ans, r⟩
      = ⟨Sum.inl (k, Sum.inr (1 : Fin 4)), [], ans, ans :: r⟩ := by
  have hexact := round_right_succ M ask S ⟨M.start, [], ans, r⟩ t kb bb ans
    (h₂ r).1 (h₂ r).2.1 hacc hrej (by simp [(h₂ r).2.2.1])
    (by simp [(h₂ r).2.2.1, hkb]) (by rw [(h₂ r).2.2.2.1]; exact hans)
    hbl hb hrest (h₂ r).2.2.1 (h₂ r).2.2.2.1 (h₂ r).2.2.2.2
  have hno := AskLoop.askRound_noHalt_from M ask S ⟨M.start, [], ans, r⟩ t kb bb ans
    (h₂ r).1 (h₂ r).2.1 hacc hrej (by simp [(h₂ r).2.2.1])
    (by simp [(h₂ r).2.2.1, hkb]) (by rw [(h₂ r).2.2.2.1]; exact hans) hbl hb hrest
  rw [AskLoopN.run_lift N M ask S ans (AskLoopN.Tr t kb bb) k
    ⟨Sum.inl (Sum.inl M.start), [], ans, r⟩
    (fun j hj => fun hh => hh.elim (hno j hj).1 (hno j hj).2)]
  rw [hexact]

set_option maxHeartbeats 1000000 in
/-- **多圈几何**：从计数 `N-1-n` 起再跑 `n` 圈，右带从 `r` 长成 `ans^n ++ r`
（每圈恰多一格且新格就是答案格）。假设族 `h₂` 比 F8 的「均匀」版强一点：
每圈的问点格局必须是 `left = []`、`head = ans`、`right = r'`（原样不动）。 -/
theorem iter_geom (t kb bb : ℕ) (hbl : M.blank = S.blank)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject) (hans : ans ≠ M.blank)
    (hkb : kb = 0)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < bb →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run bb ⟨S.start, [], M.blank, r'⟩
      = ⟨S.accept, [], M.blank, r'⟩)
    (h₂ : ∀ r' : List Γ,
      (∀ i < t, (M.run i ⟨M.start, [], ans, r'⟩).state ≠ ask ∧
        ¬ M.halted (M.run i ⟨M.start, [], ans, r'⟩)) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).state = ask ∧
      (M.run t ⟨M.start, [], ans, r'⟩).left = [] ∧
      (M.run t ⟨M.start, [], ans, r'⟩).head = ans ∧
      (M.run t ⟨M.start, [], ans, r'⟩).right = r') :
    ∀ (n : ℕ) (hn : n ≤ N - 1) (r : List Γ),
      (AskLoopN.askLoopN N M ask S ans).run (n * (AskLoopN.Tr t kb bb + 1))
        ⟨Sum.inl (⟨N-1-n, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r⟩
      = ⟨Sum.inl (⟨N-1, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans,
          List.replicate n ans ++ r⟩ := by
  intro n
  induction n with
  | zero =>
    intro hn r
    rw [Nat.zero_mul, List.replicate_zero, List.nil_append]
    exact congrArg (fun s => (⟨s, [], ans, r⟩ : Cfg (AskLoopN.LSt N Q Qs) Γ))
      (congrArg Sum.inl (Prod.ext
        (Fin.ext (by simp only [Fin.val_mk, Prod.fst]; omega)) rfl))
  | succ n ih =>
    intro hn r
    have hn' : n ≤ N - 1 := by omega
    have hr := round_run_exact_lift (N := N) (M := M) (ask := ask) (S := S) (ans := ans)
      t kb bb hbl hacc hrej hans hkb hb hrest h₂ ⟨N-1-(n+1), by omega⟩ r
    have hk : (⟨N-1-(n+1), by omega⟩ : Fin (N+1)).val + 1 < N := by
      simp only [Fin.val_mk]; omega
    have hkk : (⟨N-1-n, by omega⟩ : Fin (N+1)).val
        = (⟨N-1-(n+1), by omega⟩ : Fin (N+1)).val + 1 := by
      simp only [Fin.val_mk]; omega
    have hhand := AskLoopN.handoff_more N M ask S ans ⟨N-1-(n+1), by omega⟩
      ⟨N-1-n, by omega⟩ hk hkk [] ans (ans :: r)
    have h1 : (AskLoopN.askLoopN N M ask S ans).run (AskLoopN.Tr t kb bb + 1)
        ⟨Sum.inl (⟨N-1-(n+1), by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r⟩
        = ⟨Sum.inl (⟨N-1-n, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, ans :: r⟩ := by
      rw [TM.run_add (M := AskLoopN.askLoopN N M ask S ans) (AskLoopN.Tr t kb bb) 1, hr]
      exact hhand
    have hrun := ih hn' (ans :: r)
    rw [show (n + 1) * (AskLoopN.Tr t kb bb + 1)
        = (AskLoopN.Tr t kb bb + 1) + n * (AskLoopN.Tr t kb bb + 1) by
      rw [Nat.succ_mul, add_comm]]
    rw [TM.run_add (M := AskLoopN.askLoopN N M ask S ans), h1, hrun, List.replicate_succ,
      List.cons_append, replicate_append_cons]

end Loop

end AskGeom

end PvsNP

#print axioms PvsNP.AskGeom.scan_run_exact
#print axioms PvsNP.AskGeom.askRound_run_exact
#print axioms PvsNP.AskGeom.round_right_succ
#print axioms PvsNP.AskGeom.round_cells_succ
