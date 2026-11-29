import PvsNP.AskDecider
import PvsNP.Seq

/-!
# F6 · `hangHalt`：把「检测 ▸ 挂子机 ▸ 写回」压成**一台**机器

F5 的 `askDecider` 用的是 `AskHang.hang`，它收尾故意停在**非停机**的 `Ctl.after`，
所以 `hang.seq writeAns` 的第二段永远启动不了（`NOTES_F5_DECIDER.md` §4）。

本文件交出真停机版：

1. `hangHalt`：与 `hang` **同形**（检测段 / 扫描段 / 挂机段一字不变），只把
   「子机到 accept」换相到自己**真正的**接受态 `Ctl.acc`、「子机到 reject」换相到
   `Ctl.rej`；两个都是 `hangHalt` 的停机态。
2. `hangHalt_run`：步数 `t+1+(k+2)+(1+b+1)`（与 `hang_run` 同式），落在 `Ctl.acc`。
3. 合机 `askSingle = hangHalt.seq writeAns`：`askSingle_run` 是一台机器的整趟 run
   （不是两段语句），`askSingle_space` 给格数 `1+|z|`。

证明路线（省事的关键）：`hangHalt` 与 `hang` 的状态类型不同，但有一个状态嵌入
`emb : Q ⊕ AskHang.Ctl Qs → Q ⊕ Ctl Qs`（`after ↦ dead`，`dead` 不是停机态），
在「状态不是 `inl accept/reject`、也不是 `sub accept/reject`」时两台机的单步图交换
（`step_emb`），于是检测段整段从 `hang` 白拿（`run_emb` + `AskHang.hang_pre_run`）；
挂机段用自己的 `step_pending` / `step_sub` 重跑一遍（带子逐字）。
-/

namespace PvsNP

namespace AskSingle

open TM

/-! ## 0. 机器 -/

/-- `hangHalt` 的控制态：`scan` / `pending` / `sub qs` 与 `AskHang.Ctl` 同义；
`acc` / `rej` 是本机**自己的**接受/拒绝态（真停机）；
`dead` 只用来安放对照机（`hang`）的 `Ctl.after` 不动点，它不是停机态、也无入边。 -/
inductive Ctl (Qs : Type) where
  | scan
  | pending
  | sub : Qs → Ctl Qs
  | dead
  | acc
  | rej
  deriving DecidableEq

/-- 挂接机（真停机版）。与 `AskHang.hang` 同形，只改三处：
接受态 `Sum.inr Ctl.acc`、拒绝态 `Sum.inr Ctl.rej`、`sub S.accept/reject` 的换相目标。 -/
def hangHalt {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
    (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) : TM (Q ⊕ Ctl Qs) Γ where
  start := Sum.inl M.start
  accept := Sum.inr Ctl.acc
  reject := Sum.inr Ctl.rej
  blank := M.blank
  inp := M.inp
  δ q c :=
    match q with
    | Sum.inl q0 =>
      if q0 = ask then (Sum.inr Ctl.scan, c, Dir.stay)
      else
        let r := M.δ q0 c
        (Sum.inl r.1, r.2.1, r.2.2)
    | Sum.inr ctl =>
      match ctl with
      | Ctl.scan =>
        if c = M.blank then (Sum.inr Ctl.pending, c, Dir.stay)
        else (Sum.inr Ctl.scan, c, Dir.left)
      | Ctl.pending => (Sum.inr (Ctl.sub S.start), c, Dir.stay)
      | Ctl.sub qs =>
        if qs = S.accept then (Sum.inr Ctl.acc, c, Dir.stay)
        else if qs = S.reject then (Sum.inr Ctl.rej, c, Dir.stay)
        else
          let r := S.δ qs c
          (Sum.inr (Ctl.sub r.1), r.2.1, r.2.2)
      | Ctl.dead => (Sum.inr Ctl.dead, c, Dir.stay)
      | Ctl.acc => (Sum.inr Ctl.acc, c, Dir.stay)
      | Ctl.rej => (Sum.inr Ctl.rej, c, Dir.stay)

/-- 状态嵌入：`hang` 的状态 → `hangHalt` 的状态（带子不动）。 -/
def emb {Q Qs : Type} : Q ⊕ AskHang.Ctl Qs → Q ⊕ Ctl Qs
  | Sum.inl q => Sum.inl q
  | Sum.inr ctl =>
    Sum.inr (match ctl with
      | AskHang.Ctl.scan => Ctl.scan
      | AskHang.Ctl.pending => Ctl.pending
      | AskHang.Ctl.sub qs => Ctl.sub qs
      | AskHang.Ctl.after => Ctl.dead)

/-- 配置换状态（带子原样）。 -/
def mapEmb {Q Qs Γ : Type} (c : Cfg (Q ⊕ AskHang.Ctl Qs) Γ) : Cfg (Q ⊕ Ctl Qs) Γ :=
  ⟨emb c.state, c.left, c.head, c.right⟩

@[simp] theorem emb_inl {Q Qs : Type} (q : Q) :
    emb (Sum.inl q : Q ⊕ AskHang.Ctl Qs) = Sum.inl q := rfl

@[simp] theorem emb_scan {Q Qs : Type} :
    emb (Sum.inr AskHang.Ctl.scan : Q ⊕ AskHang.Ctl Qs) = Sum.inr Ctl.scan := rfl

@[simp] theorem emb_pending {Q Qs : Type} :
    emb (Sum.inr AskHang.Ctl.pending : Q ⊕ AskHang.Ctl Qs) = Sum.inr Ctl.pending := rfl

@[simp] theorem emb_sub {Q Qs : Type} (qs : Qs) :
    emb (Sum.inr (AskHang.Ctl.sub qs) : Q ⊕ AskHang.Ctl Qs) = Sum.inr (Ctl.sub qs) := rfl

@[simp] theorem emb_after {Q Qs : Type} :
    emb (Sum.inr AskHang.Ctl.after : Q ⊕ AskHang.Ctl Qs) = Sum.inr Ctl.dead := rfl

@[simp] theorem mapEmb_state {Q Qs Γ : Type} (c : Cfg (Q ⊕ AskHang.Ctl Qs) Γ) :
    (mapEmb c).state = emb c.state := rfl

@[simp] theorem mapEmb_left {Q Qs Γ : Type} (c : Cfg (Q ⊕ AskHang.Ctl Qs) Γ) :
    (mapEmb c).left = c.left := rfl

@[simp] theorem mapEmb_head {Q Qs Γ : Type} (c : Cfg (Q ⊕ AskHang.Ctl Qs) Γ) :
    (mapEmb c).head = c.head := rfl

@[simp] theorem mapEmb_right {Q Qs Γ : Type} (c : Cfg (Q ⊕ AskHang.Ctl Qs) Γ) :
    (mapEmb c).right = c.right := rfl

section Machine

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)

/-! ## 1. 停机判据：本机的停机态是 `Sum.inr Ctl.acc` / `Sum.inr Ctl.rej` -/

theorem halted_inl_iff (q : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (hangHalt M ask S).halted ⟨Sum.inl q, l, a, r⟩ := by
  show ¬ (Sum.inl q = Sum.inr Ctl.acc ∨ Sum.inl q = Sum.inr Ctl.rej)
  rintro (h | h) <;> exact Sum.inl_ne_inr h

theorem halted_inr_iff (st : Ctl Qs) (l : List Γ) (a : Γ) (r : List Γ) :
    (hangHalt M ask S).halted ⟨Sum.inr st, l, a, r⟩
      ↔ (st = Ctl.acc ∨ st = Ctl.rej) := by
  show (Sum.inr st = Sum.inr Ctl.acc ∨ Sum.inr st = Sum.inr Ctl.rej)
      ↔ (st = Ctl.acc ∨ st = Ctl.rej)
  constructor
  · rintro (h | h)
    · exact Or.inl (Sum.inr.inj h)
    · exact Or.inr (Sum.inr.inj h)
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

theorem not_halted_scan (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (hangHalt M ask S).halted ⟨Sum.inr Ctl.scan, l, a, r⟩ := by
  rw [halted_inr_iff M ask S]
  rintro (h | h) <;> cases h

theorem not_halted_pending (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (hangHalt M ask S).halted ⟨Sum.inr Ctl.pending, l, a, r⟩ := by
  rw [halted_inr_iff M ask S]
  rintro (h | h) <;> cases h

theorem not_halted_sub (qs : Qs) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (hangHalt M ask S).halted ⟨Sum.inr (Ctl.sub qs), l, a, r⟩ := by
  rw [halted_inr_iff M ask S]
  rintro (h | h) <;> cases h

theorem not_halted_dead (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (hangHalt M ask S).halted ⟨Sum.inr Ctl.dead, l, a, r⟩ := by
  rw [halted_inr_iff M ask S]
  rintro (h | h) <;> cases h

/-- `Sum.inr scan` 与 `Sum.inr (sub qs)` 不同（检测段出处用）。 -/
theorem scan_ne_sub {Q Qs : Type} (qs : Qs) :
    (Sum.inr AskHang.Ctl.scan : Q ⊕ AskHang.Ctl Qs) ≠ Sum.inr (AskHang.Ctl.sub qs) := by
  intro h
  cases Sum.inr.inj h

set_option linter.unusedSectionVars false in
/-- `emb` 的像里没有停机态：任何 `hang` 态映射过去都不是 `acc` / `rej`。 -/
theorem emb_ne_acc (s : Q ⊕ AskHang.Ctl Qs) : emb s ≠ Sum.inr (Ctl.acc) := by
  cases s with
  | inl q => exact Sum.inl_ne_inr
  | inr ctl =>
    cases ctl with
    | scan => intro h; cases Sum.inr.inj h
    | pending => intro h; cases Sum.inr.inj h
    | sub qs => intro h; cases Sum.inr.inj h
    | after => intro h; cases Sum.inr.inj h

set_option linter.unusedSectionVars false in
/-- 同上（拒绝侧）。 -/
theorem emb_ne_rej (s : Q ⊕ AskHang.Ctl Qs) : emb s ≠ Sum.inr (Ctl.rej) := by
  cases s with
  | inl q => exact Sum.inl_ne_inr
  | inr ctl =>
    cases ctl with
    | scan => intro h; cases Sum.inr.inj h
    | pending => intro h; cases Sum.inr.inj h
    | sub qs => intro h; cases Sum.inr.inj h
    | after => intro h; cases Sum.inr.inj h

/-! ## 2. 单步交换图 `hangHalt ∘ emb = emb ∘ hang`（避开四个换相点） -/

theorem step_emb (hbl : M.blank = S.blank) (s : Q ⊕ AskHang.Ctl Qs) (l : List Γ) (a : Γ)
    (r : List Γ) (h1 : s ≠ Sum.inl M.accept) (h2 : s ≠ Sum.inl M.reject)
    (h3 : s ≠ Sum.inr (AskHang.Ctl.sub S.accept))
    (h4 : s ≠ Sum.inr (AskHang.Ctl.sub S.reject)) :
    (hangHalt M ask S).step ⟨emb s, l, a, r⟩
      = mapEmb ((AskHang.hang M ask S).step ⟨s, l, a, r⟩) := by
  cases s with
  | inl q =>
    simp only [emb]
    have hnhH := halted_inl_iff M ask S q l a r
    have hnh : ¬ (AskHang.hang M ask S).halted ⟨Sum.inl q, l, a, r⟩ := by
      show ¬ (Sum.inl q = Sum.inl M.accept ∨ Sum.inl q = Sum.inl M.reject)
      rintro (h | h)
      · exact h1 h
      · exact h2 h
    rw [TM.step, if_neg hnhH, TM.step, if_neg hnh]
    by_cases hq : q = ask
    · simp [hangHalt, AskHang.hang, hq, TM.move, mapEmb, emb]
    · rcases hδ : M.δ q a with ⟨q', g', d⟩
      cases d <;> cases l <;> cases r <;>
        simp [TM.move, hangHalt, AskHang.hang, hq, hδ, mapEmb, emb]
  | inr ctl =>
    cases ctl with
    | scan =>
      simp only [emb]
      rw [TM.step, if_neg (not_halted_scan M ask S l a r), TM.step,
        if_neg (AskHang.not_halted_scan M ask S _ rfl)]
      by_cases hb : a = M.blank
      · simp [hangHalt, AskHang.hang, hb, TM.move, mapEmb, emb]
      · cases l <;> cases r <;> simp [TM.move, hangHalt, AskHang.hang, hb, mapEmb, emb]
    | pending =>
      simp only [emb]
      rw [TM.step, if_neg (not_halted_pending M ask S l a r), TM.step,
        if_neg (AskHang.not_halted_pending M ask S _ rfl)]
      simp [hangHalt, AskHang.hang, TM.move, mapEmb, emb]
    | sub qs =>
      simp only [emb]
      have hqa : qs ≠ S.accept := fun h => h3 (by rw [h])
      have hqr : qs ≠ S.reject := fun h => h4 (by rw [h])
      rw [TM.step, if_neg (not_halted_sub M ask S qs l a r), TM.step,
        if_neg (AskHang.not_halted_sub M ask S qs l a r)]
      rcases hδ : S.δ qs a with ⟨q', g', d⟩
      cases d <;> cases l <;> cases r <;>
        simp [TM.move, hangHalt, AskHang.hang, hqa, hqr, hδ, hbl, mapEmb, emb]
    | after =>
      simp only [emb]
      rw [TM.step, if_neg (not_halted_dead M ask S l a r), TM.step,
        if_neg (AskHang.not_halted_after M ask S _ rfl)]
      simp [hangHalt, AskHang.hang, TM.move, mapEmb, emb]

/-- **整段交换**：只要 `hang` 沿途不进四个换相点，`hangHalt` 就是它的嵌入镜像。 -/
theorem run_emb (hbl : M.blank = S.blank) (c : Cfg (Q ⊕ AskHang.Ctl Qs) Γ) :
    ∀ (N : ℕ),
      (∀ i < N, ((AskHang.hang M ask S).run i c).state ≠ Sum.inl M.accept ∧
        ((AskHang.hang M ask S).run i c).state ≠ Sum.inl M.reject ∧
        ((AskHang.hang M ask S).run i c).state ≠ Sum.inr (AskHang.Ctl.sub S.accept) ∧
        ((AskHang.hang M ask S).run i c).state ≠ Sum.inr (AskHang.Ctl.sub S.reject)) →
      (hangHalt M ask S).run N (mapEmb c) = mapEmb ((AskHang.hang M ask S).run N c)
  | 0, _ => rfl
  | N + 1, h => by
    have hprev := run_emb hbl c N (fun i hi => h i (by omega))
    have hN := h N (by omega)
    rw [TM.run_succ (M := hangHalt M ask S) N (mapEmb c), hprev]
    show (hangHalt M ask S).step ⟨emb ((AskHang.hang M ask S).run N c).state, _, _, _⟩ = _
    rw [step_emb M ask S hbl ((AskHang.hang M ask S).run N c).state
      ((AskHang.hang M ask S).run N c).left ((AskHang.hang M ask S).run N c).head
      ((AskHang.hang M ask S).run N c).right hN.1 hN.2.1 hN.2.2.1 hN.2.2.2]
    rw [TM.run_succ (M := AskHang.hang M ask S) N c]

/-! ## 3. 检测段：`hang` 沿途只在 `inl`（非停机）和 `scan` 上 -/

/-- 扫描段「原地」：从 `scan` 起、`k+1` 步内状态仍是 `scan`（头一路左移到空白为止）。 -/
theorem scan_state_le (l : List Γ) (g : Γ) (r : List Γ)
    (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    ∀ j ≤ l.length + 1,
      ((AskHang.hang M ask S).run j ⟨Sum.inr AskHang.Ctl.scan, l, g, r⟩).state
        = Sum.inr AskHang.Ctl.scan := by
  induction l generalizing g r with
  | nil =>
    intro j hj
    have hj' : j ≤ 1 := by simpa using hj
    rcases Nat.eq_or_lt_of_le hj' with heq | hlt
    · subst heq
      show ((AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, [], g, r⟩).state
        = Sum.inr AskHang.Ctl.scan
      rw [TM.step, if_neg (AskHang.not_halted_scan M ask S _ rfl)]
      simp [AskHang.hang, hg, TM.move]
    · have hj0 : j = 0 := by omega
      subst hj0
      rfl
  | cons b l ih =>
    intro j hj
    have hb : b ≠ M.blank := hl b (by simp)
    have hl' : ∀ a ∈ l, a ≠ M.blank := fun a ha => hl a (by simp [ha])
    cases j with
    | zero => rfl
    | succ j' =>
      have hstep : (AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, b :: l, g, r⟩
          = ⟨Sum.inr AskHang.Ctl.scan, l, b, g :: r⟩ := by
        rw [TM.step, if_neg (AskHang.not_halted_scan M ask S _ rfl)]
        simp [AskHang.hang, hg, TM.move]
      show ((AskHang.hang M ask S).run j'
          ((AskHang.hang M ask S).step ⟨Sum.inr AskHang.Ctl.scan, b :: l, g, r⟩)).state
        = Sum.inr AskHang.Ctl.scan
      rw [hstep]
      exact ih b (g :: r) hl' hb j' (by simp only [List.length_cons] at hj ⊢; omega)

/-- **检测段出处**：`i < t+1+(k+2)` 时 `hang` 的状态避开 `step_emb` 的四个换相点。 -/
theorem hang_detect_prov (x : List Bool) (t k : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank) :
    ∀ i < t + 1 + (k + 2),
      ((AskHang.hang M ask S).run i ((AskHang.hang M ask S).init x)).state ≠ Sum.inl M.accept ∧
      ((AskHang.hang M ask S).run i ((AskHang.hang M ask S).init x)).state
        ≠ Sum.inl M.reject ∧
      ((AskHang.hang M ask S).run i ((AskHang.hang M ask S).init x)).state
        ≠ Sum.inr (AskHang.Ctl.sub S.accept) ∧
      ((AskHang.hang M ask S).run i ((AskHang.hang M ask S).init x)).state
        ≠ Sum.inr (AskHang.Ctl.sub S.reject) := by
  intro i hi
  have hinit : (AskHang.hang M ask S).init x
      = ⟨Sum.inl (M.init x).state, (M.init x).left, (M.init x).head, (M.init x).right⟩ := by
    cases x <;> rfl
  have hmir := AskHang.run_to_scan M ask S t (M.init x) h hask hacc hrej
  rw [← hinit] at hmir
  by_cases hit : i ≤ t
  · have hrun := AskHang.run_mirror M ask S i (M.init x) (fun j hj => h j (by omega))
    rw [← hinit] at hrun
    have hacc_i : (M.run i (M.init x)).state ≠ M.accept := by
      rcases Nat.lt_or_eq_of_le hit with hlt | heq
      · exact fun hh => (h i hlt).2 (Or.inl hh)
      · subst heq; rw [hask]; exact hacc
    have hrej_i : (M.run i (M.init x)).state ≠ M.reject := by
      rcases Nat.lt_or_eq_of_le hit with hlt | heq
      · exact fun hh => (h i hlt).2 (Or.inr hh)
      · subst heq; rw [hask]; exact hrej
    rw [hrun]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun hh => hacc_i (Sum.inl.inj hh)
    · exact fun hh => hrej_i (Sum.inl.inj hh)
    · exact fun hh => Sum.inl_ne_inr hh
    · exact fun hh => Sum.inl_ne_inr hh
  · have ht1 : t + 1 ≤ i := by omega
    have hscan : ((AskHang.hang M ask S).run i ((AskHang.hang M ask S).init x)).state
        = Sum.inr AskHang.Ctl.scan := by
      rcases Nat.eq_or_lt_of_le ht1 with heq | hlt
      · subst heq; rw [hmir]
      · obtain ⟨j, hj⟩ : ∃ j, i = (t + 1) + j := ⟨i - (t + 1), by omega⟩
        subst hj
        rw [TM.run_add (M := AskHang.hang M ask S) (t + 1) j, hmir]
        have hjl : j ≤ (M.run t (M.init x)).left.length + 1 := by
          rw [hlen]; omega
        exact scan_state_le M ask S (M.run t (M.init x)).left (M.run t (M.init x)).head
          (M.run t (M.init x)).right hbuf hhead j hjl
    rw [hscan]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun hh => Sum.inr_ne_inl hh
    · exact fun hh => Sum.inr_ne_inl hh
    · exact fun hh => scan_ne_sub S.accept hh
    · exact fun hh => scan_ne_sub S.reject hh

/-- **检测段（`hangHalt` 版）**：`t+1+(k+2)` 步后停在 `Ctl.pending`，查询块在头右。 -/
theorem hangHalt_pre_run (hbl : M.blank = S.blank) (x : List Bool) (t k : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank) :
    ∃ r', (hangHalt M ask S).run (t + 1 + (k + 2)) ((hangHalt M ask S).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩ := by
  obtain ⟨r', hpre⟩ := AskHang.hang_pre_run M ask S x t k h hask hacc hrej hbuf hlen hhead
  refine ⟨r', ?_⟩
  have hinit : (hangHalt M ask S).init x = mapEmb ((AskHang.hang M ask S).init x) := by
    cases x <;> rfl
  rw [hinit, run_emb M ask S hbl ((AskHang.hang M ask S).init x) (t + 1 + (k + 2))
    (fun j hj => hang_detect_prov M ask S x t k h hask hacc hrej hbuf hlen hhead j hj), hpre]
  rfl

/-! ## 4. 挂机段（自己的单步引理，带子逐字） -/

theorem step_pending (l : List Γ) (a : Γ) (r : List Γ) :
    (hangHalt M ask S).step ⟨Sum.inr Ctl.pending, l, a, r⟩
      = ⟨Sum.inr (Ctl.sub S.start), l, a, r⟩ := by
  rw [TM.step, if_neg (not_halted_pending M ask S l a r)]
  simp [hangHalt, TM.move]

theorem step_sub (qs : Qs) (hacc : qs ≠ S.accept) (hrej : qs ≠ S.reject)
    (hbl : M.blank = S.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    (hangHalt M ask S).step ⟨Sum.inr (Ctl.sub qs), l, a, r⟩
      = ⟨Sum.inr (Ctl.sub (S.step ⟨qs, l, a, r⟩).state), (S.step ⟨qs, l, a, r⟩).left,
          (S.step ⟨qs, l, a, r⟩).head, (S.step ⟨qs, l, a, r⟩).right⟩ := by
  have hnh : ¬ S.halted ⟨qs, l, a, r⟩ := by
    unfold TM.halted
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [TM.step, if_neg (not_halted_sub M ask S qs l a r), TM.step, if_neg hnh]
  rcases hδ : S.δ qs a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, hangHalt, hacc, hrej, hδ, hbl]

/-- 子机停在**接受态** ⇒ 换相到本机自己的接受态（真停机，带子不动）。 -/
theorem step_accept (l : List Γ) (a : Γ) (r : List Γ) :
    (hangHalt M ask S).step ⟨Sum.inr (Ctl.sub S.accept), l, a, r⟩
      = ⟨Sum.inr Ctl.acc, l, a, r⟩ := by
  rw [TM.step, if_neg (not_halted_sub M ask S S.accept l a r)]
  simp [hangHalt, TM.move]

/-- 子机停在**拒绝态** ⇒ 换相到本机自己的拒绝态（也是真停机，带子不动）。 -/
theorem step_reject (hne : S.accept ≠ S.reject) (l : List Γ) (a : Γ) (r : List Γ) :
    (hangHalt M ask S).step ⟨Sum.inr (Ctl.sub S.reject), l, a, r⟩
      = ⟨Sum.inr Ctl.rej, l, a, r⟩ := by
  rw [TM.step, if_neg (not_halted_sub M ask S S.reject l a r)]
  simp [hangHalt, hne, Ne.symm hne, TM.move]

theorem acc_fixed (l : List Γ) (a : Γ) (r : List Γ) :
    (hangHalt M ask S).step ⟨Sum.inr Ctl.acc, l, a, r⟩ = ⟨Sum.inr Ctl.acc, l, a, r⟩ := by
  have hnh : (hangHalt M ask S).halted ⟨Sum.inr Ctl.acc, l, a, r⟩ := by
    rw [halted_inr_iff M ask S]; exact Or.inl rfl
  rw [TM.step, if_pos hnh]

/-- 交接后跑 `j` 步：`1 + j` 步从 `pending` 到「子机 `j` 步后的状态」（包一层 `sub`）。 -/
theorem run_dispatch_sub (hbl : M.blank = S.blank) (r' : List Γ) :
    ∀ (j : ℕ),
      (∀ i < j, (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
        (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject) →
      (hangHalt M ask S).run (1 + j) ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩
        = ⟨Sum.inr (Ctl.sub (S.run j ⟨S.start, [], M.blank, r'⟩).state),
            (S.run j ⟨S.start, [], M.blank, r'⟩).left,
            (S.run j ⟨S.start, [], M.blank, r'⟩).head,
            (S.run j ⟨S.start, [], M.blank, r'⟩).right⟩
  | 0, _ => by
    show (hangHalt M ask S).step ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩ = _
    rw [step_pending M ask S]
    rfl
  | j + 1, h => by
    have hprev := run_dispatch_sub hbl r' j (fun i hi => h i (by omega))
    have hj := h j (by omega)
    rw [show 1 + (j + 1) = (1 + j) + 1 by omega,
      AskHang.run_succ (M := hangHalt M ask S) (1 + j), hprev,
      step_sub M ask S (S.run j ⟨S.start, [], M.blank, r'⟩).state hj.1 hj.2 hbl]
    simp only [AskHang.run_succ S j]

/-! ## 5. `hangHalt_run`（主定理）+ 不停机 -/

/-- **主定理**：检测 `t+1+(k+2)` → 交接 1 → 子机 `b` → 换相 1，共 `t+1+(k+2)+(1+b+1)` 步，
落在**真停机**的 `Ctl.acc`，带子逐字是子机 `b` 步后的带子。 -/
theorem hangHalt_run (hbl : M.blank = S.blank) (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbacc : ∀ r' : List Γ, (S.run b ⟨S.start, [], M.blank, r'⟩).state = S.accept) :
    ∃ r' : List Γ,
      (hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1)) ((hangHalt M ask S).init x)
        = ⟨Sum.inr Ctl.acc, (S.run b ⟨S.start, [], M.blank, r'⟩).left,
            (S.run b ⟨S.start, [], M.blank, r'⟩).head,
            (S.run b ⟨S.start, [], M.blank, r'⟩).right⟩ := by
  obtain ⟨r', hpre⟩ := hangHalt_pre_run M ask S hbl x t k h hask hacc hrej hbuf hlen hhead
  refine ⟨r', ?_⟩
  rw [show t + 1 + (k + 2) + (1 + b + 1) = (t + 1 + (k + 2)) + (1 + b + 1) by omega,
    TM.run_add, hpre]
  rw [show 1 + b + 1 = (1 + b) + 1 by omega,
    AskHang.run_succ (M := hangHalt M ask S) (1 + b),
    run_dispatch_sub M ask S hbl r' b (hb r'), hbacc r', step_accept M ask S]

/-- **不停机（不含最后换相）**：到 `t+1+(k+2)+(1+b)` 步为止，`hangHalt` 都没落进自己的
接受/拒绝态。 -/
theorem hangHalt_noHalt (hbl : M.blank = S.blank) (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject) :
    ∀ i ≤ t + 1 + (k + 2) + (1 + b),
      ¬ (hangHalt M ask S).halted ((hangHalt M ask S).run i ((hangHalt M ask S).init x)) := by
  intro i hi
  have hinit : (hangHalt M ask S).init x = mapEmb ((AskHang.hang M ask S).init x) := by
    cases x <;> rfl
  rw [hinit]
  by_cases hi1 : i ≤ t + 1 + (k + 2)
  · rw [run_emb M ask S hbl ((AskHang.hang M ask S).init x) i
      (fun j hj => hang_detect_prov M ask S x t k h hask hacc hrej hbuf hlen hhead j (by omega))]
    rintro (hh | hh)
    · exact emb_ne_acc _ hh
    · exact emb_ne_rej _ hh
  · obtain ⟨r', hpre⟩ := hangHalt_pre_run M ask S hbl x t k h hask hacc hrej hbuf hlen hhead
    have hpreM : (hangHalt M ask S).run (t + 1 + (k + 2)) (mapEmb ((AskHang.hang M ask S).init x))
        = ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩ := by
      rw [← hinit]; exact hpre
    obtain ⟨j, hj⟩ : ∃ j, i = (t + 1 + (k + 2)) + (1 + j) := ⟨i - (t + 1 + (k + 2)) - 1, by omega⟩
    subst hj
    rw [TM.run_add, hpreM]
    have hjle : j ≤ b := by omega
    rw [run_dispatch_sub M ask S hbl r' j (fun m hm => hb r' m (by omega))]
    exact not_halted_sub M ask S (S.run j ⟨S.start, [], M.blank, r'⟩).state _ _ _

end Machine

/-! ## 6. 合机：`askSingle = hangHalt ▸ writeAns`（一台机器） -/

/-- 三段压成一台：`hangHalt` 一进自己的接受态，`seq` 立刻把同一条带子交给写回机。 -/
def askSingle {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
    (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ) : TM ((Q ⊕ Ctl Qs) ⊕ Fin 4) Γ :=
  (hangHalt M ask S).seq (AskWriteBack.writeAns ans M.blank)

section Single

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)

set_option maxHeartbeats 1000000 in
/-- **整趟（一台机器的 run）**：`hangHalt` 段 `t+1+(k+2)+(1+b+1)` 步接受，`seq` 交接 1 步，
写回 1 步 ⇒ 共 `t+1+(k+2)+(1+b+1)+1+1` 步，落 `⟨写回可续态 1, [], ans, r'⟩`。 -/
theorem askSingle_run (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (ans : Γ) :
    ∃ r' : List Γ,
      (askSingle M ask S ans).run ((t + 1 + (k + 2) + (1 + b + 1)) + 1 + 1)
          ((askSingle M ask S ans).init x)
        = ⟨Sum.inr (1 : Fin 4), [], ans, r'⟩ := by
  obtain ⟨r', hrun⟩ :=
    hangHalt_run M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hb
      (fun r' => by rw [hrest r'])
  -- 出口（挂机段跑完后被 `hrest` 归位成 `⟨acc, [], blank, r'⟩`）
  have hexit : (hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x) = ⟨Sum.inr Ctl.acc, [], M.blank, r'⟩ := by
    rw [hrun, hrest r']
  have hnoHalt := hangHalt_noHalt M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hb
  have hM : ∀ i < t + 1 + (k + 2) + (1 + b + 1),
      ((hangHalt M ask S).run i ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).accept ∧
      ((hangHalt M ask S).run i ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).reject := by
    intro i hi
    have hi' : i ≤ t + 1 + (k + 2) + (1 + b) := by omega
    exact ⟨fun hh => hnoHalt i hi' (Or.inl hh), fun hh => hnoHalt i hi' (Or.inr hh)⟩
  have hN : ∀ i < 1,
      ((AskWriteBack.writeAns ans M.blank).run i
        ⟨(AskWriteBack.writeAns ans M.blank).start, [], M.blank, r'⟩).state
          ≠ (AskWriteBack.writeAns ans M.blank).accept ∧
      ((AskWriteBack.writeAns ans M.blank).run i
        ⟨(AskWriteBack.writeAns ans M.blank).start, [], M.blank, r'⟩).state
          ≠ (AskWriteBack.writeAns ans M.blank).reject := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨fun hh => AskWriteBack.writeAns_noHalt ans M.blank 0 [] M.blank r' (Or.inl hh),
      fun hh => AskWriteBack.writeAns_noHalt ans M.blank 0 [] M.blank r' (Or.inr hh)⟩
  have hseq := TM.seq_run_accept_from' (M := hangHalt M ask S)
    (N := AskWriteBack.writeAns ans M.blank) (hbl := rfl)
    ((hangHalt M ask S).init x) ⟨Sum.inr Ctl.acc, [], M.blank, r'⟩ hexit hM rfl 1 hN
  refine ⟨r', ?_⟩
  simp only [askSingle]
  have hstart : ((hangHalt M ask S).seq (AskWriteBack.writeAns ans M.blank)).init x
      = ⟨Sum.inl ((hangHalt M ask S).init x).state, ((hangHalt M ask S).init x).left,
          ((hangHalt M ask S).init x).head, ((hangHalt M ask S).init x).right⟩ := by
    cases x <;> rfl
  rw [hstart, hseq]
  have hw : (AskWriteBack.writeAns ans M.blank).run 1
      ⟨(AskWriteBack.writeAns ans M.blank).start, [], M.blank, r'⟩ = ⟨1, [], ans, r'⟩ :=
    AskWriteBack.writeAns_run ans M.blank 0 [] M.blank r'
  simp only [hw]

set_option maxHeartbeats 1000000 in
/-- **空间账**：整趟跑完格数 `= 1 + |z|`（一条带、`z` 是查询块，原样交还）。
吃 F4 `AskSpace.restores_cells` 的口径：挂机段出口格数恰是 `1 + |z|`，写回只改一格。 -/
theorem askSingle_space (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (ans : Γ) :
    ∃ r' : List Γ,
      (askSingle M ask S ans).run ((t + 1 + (k + 2) + (1 + b + 1)) + 1 + 1)
          ((askSingle M ask S ans).init x)
        = ⟨Sum.inr (1 : Fin 4), [], ans, r'⟩ ∧
      AskSpace.cells ((askSingle M ask S ans).run ((t + 1 + (k + 2) + (1 + b + 1)) + 1 + 1)
          ((askSingle M ask S ans).init x)) = 1 + r'.length := by
  obtain ⟨r', hrun⟩ :=
    askSingle_run M ask S x t k b h hask hacc hrej hbuf hlen hhead hbl hb hrest ans
  refine ⟨r', hrun, ?_⟩
  rw [hrun]
  simp [AskSpace.cells]

end Single

/-! ## 7. 小例（`decide`） -/

namespace Smoke

open AskWriteBack (writeAns)

/-- `hangHalt`（`oneAsk`、`idleAcc`、`t=1`、`k=0`、`b=0`）：检测 4 + 交接 1 + 换相 1 = 6 步
落到**自己的接受态** `Ctl.acc`。 -/
example : (hangHalt AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc).run 6
    ((hangHalt AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc).init [true])
      = (⟨Sum.inr Ctl.acc, [], false, [true]⟩ :
          Cfg (Fin 4 ⊕ Ctl (Fin 3)) Bool) := by
  decide

/-- 拒绝侧：`idleRej` ⇒ 落到自己的拒绝态 `Ctl.rej`（同样是真停机）。 -/
example : (hangHalt AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleRej).run 6
    ((hangHalt AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleRej).init [true])
      = (⟨Sum.inr Ctl.rej, [], false, [true]⟩ :
          Cfg (Fin 4 ⊕ Ctl (Fin 3)) Bool) := by
  decide

/-- 合机整趟：6 步接受 + 交接 1 + 写回 1 = 8 步，落 `⟨写回态 1, [], true, [true]⟩`
（一台机器的 `run`，不是两段语句）。 -/
example : (askSingle AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).run 8
    ((askSingle AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).init [true])
      = (⟨Sum.inr (1 : Fin 4), [], true, [true]⟩ :
          Cfg ((Fin 4 ⊕ Ctl (Fin 3)) ⊕ Fin 4) Bool) := by
  decide

/-- 不停机：挂机段里（`<= 5` 步）还没落进自己的停机态。 -/
example : ¬ (hangHalt AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc).halted
    ((hangHalt AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc).run 5
      ((hangHalt AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc).init [true])) := by
  decide

end Smoke

end AskSingle

end PvsNP

#print axioms PvsNP.AskSingle.run_emb
#print axioms PvsNP.AskSingle.hangHalt_pre_run
#print axioms PvsNP.AskSingle.hangHalt_run
#print axioms PvsNP.AskSingle.hangHalt_noHalt
#print axioms PvsNP.AskSingle.askSingle_run
#print axioms PvsNP.AskSingle.askSingle_space
