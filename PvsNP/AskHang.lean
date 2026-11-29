import PvsNP.AskDevice

/-!
# F2 · 挂子机（第二段）：在 `Ctl.pending` 处把控制交出去，跑完回到 `Ctl.after`

`NOTES_F1_ASK.md` §1 第二段：`detect` 停在 `Ctl.pending`（不动点）——那正是挂接点。
本文件把 `pending` 的 `δ` 从「不动点」换成「启动子机 `S`」：

1. 第一步：`pending` → `Ctl.sub S.start`（`stay`，带子不动，交接零开销）。
2. 中间 `b` 步：`Ctl.sub qs` 逐字按 `S` 的规则走（`δ (sub qs) = S.δ qs` 包一层）。
3. 收尾一步：`Ctl.sub S.accept`（或 `S.reject`）→ `Ctl.after`（`stay`）。

`Ctl.after` 还是不动点（留给第三段写回）。前三段里的第一段（检测）**原样复用**：
本文件的 `hang` 在 `inl` 态和 `scan` 态上与 `detect` 逐字相同，所以把 F1 的
`step_inl` / `run_mirror` / `run_to_scan` / `scan_run` 搬过来（只换机器名）。

主定理：

```
hang_run : 前提 = askDetect_run 的前提 + 子机在自己的 b 步里不撞 accept/reject、第 b 步接受
           结论 = ∃ r', run (t + 1 + (k+2) + (1 + b + 1)) (init x)
                    = ⟨after, (S.run b ⟨S.start,[],blank,r'⟩) 的三段带子⟩
```

步数账：`t+1+(k+2)`（F1 检测）+ `1`（交接）+ `b`（子机）+ `1`（收尾）。

坐标：`pending` 时刻的带子是 `⟨[], blank, r'⟩`——`r'` 里装着查询块（`scan_run` 的产物）。
子机就从这个带子起跑；「子机吃查询块」这件事由带子形状（`r'` 内容）负责，本棒不搬格。
-/

namespace PvsNP

namespace AskHang

open TM

/-- 挂接机的控制态。`scan` / `pending` 与 `AskDevice.Ctl` 同义；
`sub qs` = 子机在跑（`qs` 是子机状态）；`after` = 子机跑完（不动点，留给第三段）。 -/
inductive Ctl (Qs : Type)
  | scan
  | pending
  | sub : Qs → Ctl Qs
  | after
  deriving DecidableEq

/-- 挂接机：检测（同 `AskDevice.detect`）→ 在 `pending` 处启动子机 `S` → 跑完回 `after`。
带字母表 = 内层机 `Γ`（不占额外格，也没有第二个空白符）。 -/
def hang {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs] (M : TM Q Γ) (ask : Q)
    (S : TM Qs Γ) : TM (Q ⊕ Ctl Qs) Γ where
  start := Sum.inl M.start
  accept := Sum.inl M.accept
  reject := Sum.inl M.reject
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
        if qs = S.accept then (Sum.inr Ctl.after, c, Dir.stay)
        else if qs = S.reject then (Sum.inr Ctl.after, c, Dir.stay)
        else
          let r := S.δ qs c
          (Sum.inr (Ctl.sub r.1), r.2.1, r.2.2)
      | Ctl.after => (Sum.inr Ctl.after, c, Dir.stay)

/-- `run (n+1) = step ∘ run n`（`Seq.lean` 未在本文件导入，故本地重证）。 -/
theorem run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show M.run (n + 1) (M.step c) = M.step (M.run (n + 1) c)
    rw [ih (M.step c)]
    simp [TM.run]

/-! ## 第一段：与 `detect` 逐字相同（F1 引理搬过来，只换机器名） -/

section Detect

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)

/-- `scan` 不是停机态。 -/
theorem not_halted_scan (c : Cfg (Q ⊕ Ctl Qs) Γ) (h : c.state = Sum.inr Ctl.scan) :
    ¬ (hang M ask S).halted c := by
  unfold TM.halted
  rw [h]
  intro hx
  rcases hx with hx | hx <;> exact Sum.inr_ne_inl hx

/-- `pending` 不是停机态。 -/
theorem not_halted_pending (c : Cfg (Q ⊕ Ctl Qs) Γ) (h : c.state = Sum.inr Ctl.pending) :
    ¬ (hang M ask S).halted c := by
  unfold TM.halted
  rw [h]
  intro hx
  rcases hx with hx | hx <;> exact Sum.inr_ne_inl hx

/-- `sub` 不是停机态（子机在跑的时候外层绝不撞自己的 accept/reject）。 -/
theorem not_halted_sub (qs : Qs) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (hang M ask S).halted ⟨Sum.inr (Ctl.sub qs), l, a, r⟩ := by
  unfold TM.halted
  intro hx
  rcases hx with hx | hx <;> exact Sum.inr_ne_inl hx

/-- `after` 不是停机态。 -/
theorem not_halted_after (c : Cfg (Q ⊕ Ctl Qs) Γ) (h : c.state = Sum.inr Ctl.after) :
    ¬ (hang M ask S).halted c := by
  unfold TM.halted
  rw [h]
  intro hx
  rcases hx with hx | hx <;> exact Sum.inr_ne_inl hx

/-- 内层机在 `inl q0` 且未停机、`q0 ≠ ask` ⇒ 挂接机与内层机同一格同一方向走一步。 -/
theorem step_inl (q0 : Q) (hq : q0 ≠ ask) (l : List Γ) (a : Γ) (r : List Γ)
    (hc : ¬ M.halted ⟨q0, l, a, r⟩) :
    (hang M ask S).step ⟨Sum.inl q0, l, a, r⟩
      = ⟨Sum.inl (M.step ⟨q0, l, a, r⟩).state,
          (M.step ⟨q0, l, a, r⟩).left, (M.step ⟨q0, l, a, r⟩).head,
          (M.step ⟨q0, l, a, r⟩).right⟩ := by
  have hnh : ¬ (hang M ask S).halted ⟨Sum.inl q0, l, a, r⟩ := by
    rintro (h | h)
    · exact hc (Or.inl (Sum.inl.inj h))
    · exact hc (Or.inr (Sum.inl.inj h))
  rw [TM.step, if_neg hnh, TM.step, if_neg hc]
  rcases hδ : M.δ q0 a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, hang, hq, hδ]

/-- 逐字镜像：内层前 `t` 步既不进 `ask` 也不停机 ⇒ 带子逐字相同。 -/
theorem run_mirror (t : ℕ) (c : Cfg Q Γ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c)) :
    (hang M ask S).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head,
          (M.run t c).right⟩ := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have h0 : c.state ≠ ask ∧ ¬ M.halted c := h 0 (by omega)
    have hshift : ∀ i < t,
        (M.run i (M.step c)).state ≠ ask ∧ ¬ M.halted (M.run i (M.step c)) := by
      intro i hi
      have := h (i + 1) (by omega)
      simpa only [TM.run] using this
    show (hang M ask S).run t ((hang M ask S).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩) = _
    rw [step_inl M ask S c.state h0.1 c.left c.head c.right h0.2]
    exact ih (M.step c) hshift

/-- 镜像 + 进入扫描：内层恰在第 `t` 步进 `ask` ⇒ 挂接机第 `t+1` 步在 `scan`。 -/
theorem run_to_scan (t : ℕ) (c : Cfg Q Γ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject) :
    (hang M ask S).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr Ctl.scan, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩ := by
  have hmir := run_mirror M ask S t c h
  rw [TM.run_add (M := hang M ask S) t 1, hmir]
  have hnh : ¬ (hang M ask S).halted
      ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩ := by
    rw [hask]
    unfold TM.halted
    simp only [hang, Sum.inl.injEq, not_or]
    exact ⟨hacc, hrej⟩
  have hδ : (hang M ask S).δ (Sum.inl (M.run t c).state) (M.run t c).head
      = (Sum.inr Ctl.scan, (M.run t c).head, Dir.stay) := by
    simp only [hang, hask, ↓reduceIte]
  show (hang M ask S).step
      ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩
      = ⟨Sum.inr Ctl.scan, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩
  rw [TM.step, if_neg hnh, hδ]
  rfl

/-- 扫描段：左带全非空白 ⇒ `k + 2` 步后停在 `pending`（`k` = 查询块长度）。 -/
theorem scan_run (l : List Γ) (g : Γ) (r : List Γ)
    (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    ∃ r', (hang M ask S).run (l.length + 2) ⟨Sum.inr Ctl.scan, l, g, r⟩
      = ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩ := by
  induction l generalizing g r with
  | nil =>
    refine ⟨g :: r, ?_⟩
    have h1 : (hang M ask S).step ⟨Sum.inr Ctl.scan, [], g, r⟩
        = ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩ := by
      have hnh := not_halted_scan M ask S ⟨Sum.inr Ctl.scan, [], g, r⟩ rfl
      have hδ : (hang M ask S).δ (Sum.inr Ctl.scan) g = (Sum.inr Ctl.scan, g, Dir.left) := by
        simp only [hang, hg, ↓reduceIte]
      rw [TM.step, if_neg hnh, hδ]
      rfl
    have h2 : (hang M ask S).step ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩
        = ⟨Sum.inr Ctl.pending, [], M.blank, g :: r⟩ := by
      have hnh := not_halted_scan M ask S ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩ rfl
      have hδ : (hang M ask S).δ (Sum.inr Ctl.scan) M.blank
          = (Sum.inr Ctl.pending, M.blank, Dir.stay) := by
        simp only [hang, ↓reduceIte]
      rw [TM.step, if_neg hnh, hδ]
      rfl
    show (hang M ask S).run 2 ⟨Sum.inr Ctl.scan, [], g, r⟩ = _
    show (hang M ask S).run 1 ((hang M ask S).step ⟨Sum.inr Ctl.scan, [], g, r⟩) = _
    rw [h1]
    show (hang M ask S).step ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩ = _
    rw [h2]
  | cons b l ih =>
    have hb : b ≠ M.blank := hl b (by simp)
    have hl' : ∀ a ∈ l, a ≠ M.blank := fun a ha => hl a (by simp [ha])
    have h1 : (hang M ask S).step ⟨Sum.inr Ctl.scan, b :: l, g, r⟩
        = ⟨Sum.inr Ctl.scan, l, b, g :: r⟩ := by
      have hnh := not_halted_scan M ask S ⟨Sum.inr Ctl.scan, b :: l, g, r⟩ rfl
      have hδ : (hang M ask S).δ (Sum.inr Ctl.scan) g = (Sum.inr Ctl.scan, g, Dir.left) := by
        simp only [hang, hg, ↓reduceIte]
      rw [TM.step, if_neg hnh]
      simp only [hδ]
      simp [TM.move]
    obtain ⟨r', hr'⟩ := ih b (g :: r) hl' hb
    refine ⟨r', ?_⟩
    have hlen : (b :: l).length + 2 = (l.length + 2) + 1 := by simp only [List.length_cons]
    show (hang M ask S).run ((b :: l).length + 2) ⟨Sum.inr Ctl.scan, b :: l, g, r⟩ = _
    rw [hlen]
    show (hang M ask S).run (l.length + 2)
      ((hang M ask S).step ⟨Sum.inr Ctl.scan, b :: l, g, r⟩) = _
    rw [h1]
    exact hr'

/-- **第一段（同 `askDetect_run`）**：`t + 1 + (k + 2)` 步后停在 `pending`，
左带清空、头是空白（查询块原位不动，只在头右）。 -/
theorem hang_pre_run (x : List Bool) (t k : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank) :
    ∃ r', (hang M ask S).run (t + 1 + (k + 2)) ((hang M ask S).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩ := by
  have hi : (hang M ask S).init x
      = ⟨Sum.inl (M.init x).state, (M.init x).left, (M.init x).head, (M.init x).right⟩ := by
    cases x <;> rfl
  rw [hi]
  have hs := run_to_scan M ask S t (M.init x) h hask hacc hrej
  rw [TM.run_add (M := hang M ask S) (t + 1) (k + 2), hs, ← hlen]
  exact scan_run M ask S _ _ _ hbuf hhead

end Detect

/-! ## 第二段：交接 + 跑子机 + 收尾 -/

section Sub

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)

/-- 交接：`pending` 一步切到 `sub S.start`（带子不动）。 -/
theorem step_pending (l : List Γ) (a : Γ) (r : List Γ) :
    (hang M ask S).step ⟨Sum.inr Ctl.pending, l, a, r⟩
      = ⟨Sum.inr (Ctl.sub S.start), l, a, r⟩ := by
  have hnh := not_halted_pending M ask S ⟨Sum.inr Ctl.pending, l, a, r⟩ rfl
  rw [TM.step, if_neg hnh]
  rfl

/-- 子机没停时的单步：带子演化与 `S` 完全一致，只是状态包一层 `Ctl.sub`。 -/
theorem step_sub (qs : Qs) (hacc : qs ≠ S.accept) (hrej : qs ≠ S.reject)
    (hbl : M.blank = S.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    (hang M ask S).step ⟨Sum.inr (Ctl.sub qs), l, a, r⟩
      = ⟨Sum.inr (Ctl.sub (S.step ⟨qs, l, a, r⟩).state), (S.step ⟨qs, l, a, r⟩).left,
          (S.step ⟨qs, l, a, r⟩).head, (S.step ⟨qs, l, a, r⟩).right⟩ := by
  have hnh : ¬ S.halted ⟨qs, l, a, r⟩ := by
    unfold TM.halted
    intro hx
    rcases hx with hx | hx
    · exact hacc hx
    · exact hrej hx
  have hnh' := not_halted_sub M ask S qs l a r
  rw [TM.step, if_neg hnh', TM.step, if_neg hnh]
  rcases hδ : S.δ qs a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, hang, hacc, hrej, hδ, hbl]

/-- 收尾：子机停在接受态 ⇒ 一步回 `after`（带子不动）。 -/
theorem step_finish (l : List Γ) (a : Γ) (r : List Γ) :
    (hang M ask S).step ⟨Sum.inr (Ctl.sub S.accept), l, a, r⟩
      = ⟨Sum.inr Ctl.after, l, a, r⟩ := by
  have hnh := not_halted_sub M ask S S.accept l a r
  rw [TM.step, if_neg hnh]
  simp [hang, TM.move]

/-- 收尾（拒绝侧）：子机停在拒绝态 ⇒ 一步也回 `after`（接受/拒绝之别留给后续线用状态承载）。 -/
theorem step_reject (l : List Γ) (a : Γ) (r : List Γ) :
    (hang M ask S).step ⟨Sum.inr (Ctl.sub S.reject), l, a, r⟩
      = ⟨Sum.inr Ctl.after, l, a, r⟩ := by
  have hnh := not_halted_sub M ask S S.reject l a r
  rw [TM.step, if_neg hnh]
  by_cases heq : S.accept = S.reject
  · simp [hang, heq, TM.move]
  · simp [hang, heq, TM.move]

/-- `after` 是不动点（留给第三段）。 -/
theorem step_after (l : List Γ) (a : Γ) (r : List Γ) :
    (hang M ask S).step ⟨Sum.inr Ctl.after, l, a, r⟩
      = ⟨Sum.inr Ctl.after, l, a, r⟩ := by
  have hnh := not_halted_after M ask S ⟨Sum.inr Ctl.after, l, a, r⟩ rfl
  rw [TM.step, if_neg hnh]
  rfl

/-- 任何 `Sum.inr ctl` 格局走一步后仍是 `Sum.inr`（外层 accept/reject 都在 `inl` 半边）。 -/
theorem step_inr_inr (hbl : M.blank = S.blank) (ctl : Ctl Qs) (l : List Γ) (a : Γ) (r : List Γ) :
    ∃ ctl', ((hang M ask S).step ⟨Sum.inr ctl, l, a, r⟩).state = Sum.inr ctl' := by
  cases ctl with
  | scan =>
    have hnh := not_halted_scan M ask S ⟨Sum.inr Ctl.scan, l, a, r⟩ rfl
    by_cases hb : a = M.blank
    · refine ⟨Ctl.pending, ?_⟩
      have hδ : (hang M ask S).δ (Sum.inr Ctl.scan) a = (Sum.inr Ctl.pending, a, Dir.stay) := by
        simp only [hang, hb, ↓reduceIte]
      rw [TM.step, if_neg hnh, hδ]
      simp [TM.move]
    · refine ⟨Ctl.scan, ?_⟩
      have hδ : (hang M ask S).δ (Sum.inr Ctl.scan) a = (Sum.inr Ctl.scan, a, Dir.left) := by
        simp only [hang, hb, ↓reduceIte]
      rw [TM.step, if_neg hnh, hδ]
      cases l <;> rfl
  | pending =>
    exact ⟨Ctl.sub S.start, congrArg Cfg.state (step_pending M ask S l a r)⟩
  | sub qs =>
    by_cases hqs : qs = S.accept
    · subst hqs
      exact ⟨Ctl.after, congrArg Cfg.state (step_finish M ask S l a r)⟩
    · by_cases hqr : qs = S.reject
      · subst hqr
        exact ⟨Ctl.after, congrArg Cfg.state (step_reject M ask S l a r)⟩
      · exact ⟨Ctl.sub (S.step ⟨qs, l, a, r⟩).state,
          congrArg Cfg.state (step_sub M ask S qs hqs hqr hbl l a r)⟩
  | after =>
    exact ⟨Ctl.after, congrArg Cfg.state (step_after M ask S l a r)⟩

/-- 子机跑 `b` 步（自己界内不撞 accept/reject）⇒ 挂接机带子逐字 = 子机 `b` 步后的带子。 -/
theorem run_sub (hbl : M.blank = S.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    ∀ (b : ℕ),
      (∀ i < b, (S.run i ⟨S.start, l, a, r⟩).state ≠ S.accept ∧
        (S.run i ⟨S.start, l, a, r⟩).state ≠ S.reject) →
      (hang M ask S).run b ⟨Sum.inr (Ctl.sub S.start), l, a, r⟩
        = ⟨Sum.inr (Ctl.sub (S.run b ⟨S.start, l, a, r⟩).state),
            (S.run b ⟨S.start, l, a, r⟩).left, (S.run b ⟨S.start, l, a, r⟩).head,
            (S.run b ⟨S.start, l, a, r⟩).right⟩
  | 0, _ => rfl
  | b + 1, h => by
    have hprev := run_sub hbl l a r b (fun i hi => h i (by omega))
    have hb := h b (by omega)
    rw [run_succ (M := hang M ask S) b, hprev,
      step_sub M ask S (S.run b ⟨S.start, l, a, r⟩).state hb.1 hb.2 hbl]
    simp only [run_succ S b]

/-- 交接后跑 `j` 步：`1 + j` 步从 `pending` 到「子机 `j` 步后的状态」（包一层 `sub`）。 -/
theorem run_dispatch_sub (hbl : M.blank = S.blank) (r' : List Γ) :
    ∀ (j : ℕ),
      (∀ i < j, (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
        (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject) →
      (hang M ask S).run (1 + j) ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩
        = ⟨Sum.inr (Ctl.sub (S.run j ⟨S.start, [], M.blank, r'⟩).state),
            (S.run j ⟨S.start, [], M.blank, r'⟩).left,
            (S.run j ⟨S.start, [], M.blank, r'⟩).head,
            (S.run j ⟨S.start, [], M.blank, r'⟩).right⟩
  | 0, _ => by
    show (hang M ask S).step ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩ = _
    rw [step_pending M ask S]
    rfl
  | j + 1, h => by
    have hprev := run_dispatch_sub hbl r' j (fun i hi => h i (by omega))
    have hj := h j (by omega)
    rw [show 1 + (j + 1) = (1 + j) + 1 by omega, run_succ (M := hang M ask S) (1 + j),
      hprev, step_sub M ask S (S.run j ⟨S.start, [], M.blank, r'⟩).state hj.1 hj.2 hbl]
    simp only [run_succ S j]

/-- **主定理**：检测（`t+1+(k+2)`）→ 交接（`1`）→ 子机（`b`）→ 收尾（`1`），
落在 `Ctl.after`，带子逐字是子机 `b` 步后的带子。 -/
theorem hang_run (x : List Bool) (t k b : ℕ)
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
    (hbacc : ∀ r' : List Γ, (S.run b ⟨S.start, [], M.blank, r'⟩).state = S.accept) :
    ∃ r' : List Γ,
      (hang M ask S).run (t + 1 + (k + 2) + (1 + b + 1)) ((hang M ask S).init x)
        = ⟨Sum.inr Ctl.after, (S.run b ⟨S.start, [], M.blank, r'⟩).left,
            (S.run b ⟨S.start, [], M.blank, r'⟩).head,
            (S.run b ⟨S.start, [], M.blank, r'⟩).right⟩ := by
  obtain ⟨r', hpre⟩ := hang_pre_run M ask S x t k h hask hacc hrej hbuf hlen hhead
  refine ⟨r', ?_⟩
  rw [show t + 1 + (k + 2) + (1 + b + 1) = (t + 1 + (k + 2)) + (1 + b + 1) by omega,
    TM.run_add, hpre]
  rw [show 1 + b + 1 = (1 + b) + 1 by omega, run_succ (M := hang M ask S) (1 + b),
    run_dispatch_sub M ask S hbl r' b (hb r'), hbacc r', step_finish M ask S]

/-- 从 `pending` 起，挂接机的状态永远在 `Sum.inr` 半边（`sub` / `pending` / `after`）。 -/
theorem run_inr (hbl : M.blank = S.blank) (r' : List Γ) :
    ∀ (i : ℕ), ∃ ctl : Ctl Qs,
      ((hang M ask S).run i ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩).state = Sum.inr ctl
  | 0 => ⟨Ctl.pending, rfl⟩
  | i + 1 => by
    rcases hcc : (hang M ask S).run i ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩ with ⟨s, l, a, r⟩
    have hprev := run_inr hbl r' i
    rw [hcc] at hprev
    obtain ⟨ctl, hctl⟩ := hprev
    subst hctl
    rw [run_succ (M := hang M ask S), hcc]
    exact step_inr_inr M ask S hbl ctl l a r

/-- **不撞外层 halt**：从 `pending` 起、在「交接 + 子机 `b` 步 + 收尾」这一段（`1+b+1` 步）里，
挂接机的状态全在 `Sum.inr` 半边 ⇒ 永远不落在 `hang` 自己的 accept/reject
（外层 accept/reject 是 `Sum.inl M.accept` / `Sum.inl M.reject`）。 -/
theorem hang_noHalt (hbl : M.blank = S.blank) (r' : List Γ) (b : ℕ) :
    ∀ i ≤ 1 + b + 1,
      ¬ (hang M ask S).halted ((hang M ask S).run i ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩) := by
  intro i _
  obtain ⟨ctl, hctl⟩ := run_inr M ask S hbl r' i
  unfold TM.halted
  rw [hctl]
  rintro (h | h) <;> exact Sum.inr_ne_inl h

end Sub

/-! ## 小例（`decide`）：子机取最简单的 1 步机 -/

namespace Smoke

/-- 最简单子机：一步接受（`0 → 1`，`1` = accept；`2` = reject）。 -/
def oneStep : TM (Fin 3) Bool where
  start := 0
  accept := 1
  reject := 2
  blank := false
  inp := id
  δ := fun _ _ => (1, true, Dir.stay)

/-- 从 `pending` 起：交接 1 + 子机 1 + 收尾 1 = 3 步到 `after`（头格被写成 `true`）。 -/
example : (hang AskDevice.Smoke.oneAsk 2 oneStep).run 3
    ⟨Sum.inr Ctl.pending, [], false, [true]⟩
      = ⟨Sum.inr Ctl.after, [], true, [true]⟩ := by
  decide

/-- 整段（`oneAsk` 一个 ask、`k = 0`）：检测 4 步 + 交接/子机/收尾 3 步 = 7 步到 `after`。 -/
example : (hang AskDevice.Smoke.oneAsk 2 oneStep).run 7
    ((hang AskDevice.Smoke.oneAsk 2 oneStep).init [true])
      = ⟨Sum.inr Ctl.after, [], true, [true]⟩ := by
  decide

/-- 收尾后 `after` 是不动点：再跑 5 步原样。 -/
example : (hang AskDevice.Smoke.oneAsk 2 oneStep).run 5
    ⟨Sum.inr Ctl.after, [], true, [true]⟩
      = ⟨Sum.inr Ctl.after, [], true, [true]⟩ := by
  decide

/-- 子机在跑的时候不撞外层 halt（`decide` 版本）。 -/
example : ¬ (hang AskDevice.Smoke.oneAsk 2 oneStep).halted
    ((hang AskDevice.Smoke.oneAsk 2 oneStep).run 1 ⟨Sum.inr Ctl.pending, [], false, [true]⟩) := by
  decide

end Smoke

end AskHang

end PvsNP

#print axioms PvsNP.AskHang.hang_pre_run
#print axioms PvsNP.AskHang.run_sub
#print axioms PvsNP.AskHang.hang_run
#print axioms PvsNP.AskHang.hang_noHalt
