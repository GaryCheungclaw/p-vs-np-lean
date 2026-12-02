import PvsNP.ScanTableV3
import PvsNP.MatchScanFull
import PvsNP.SeqTM

/-!
# L7ao · 比对接进表遍历 · 一轮（`scanMatchV3`）

交接卡：`CARD_L7ao_比对接入遍历.md`。

## 这一轮交付了什么

1. `skipTM`：把 `scanTableV3` 的游标前半段抽成**可组合**的跳项机（走到项尾 = `N` 格后
   **accept**，不再计项数），它的 `accept` 就是 `seqTM` 的交接点。
2. `skip_run` / `skip_run_full`：`t` 步 / `N` 步的**精确**配置与步数（带面还原）。
3. `roundTM := seqTM (skipTM k) (matchScanTM k key)`：一轮 = 跳项 + 比对。
4. `round_handoff` / `round_run`：交接步（`+1`，`stay`）与两相位的**精确 run**；
   组合机在 `N + 1 + t₂` 步后 = `matchScan` 在交接带上跑 `t₂` 步。
5. `round_hit` / `round_miss_q` / `round_miss_a`：**当交接带面正好是 `matchScan` 的
   `entry` 世界**时，一轮收在 accept / reject（步数 `N+1+(2k+3)`、`N+1+(k+2)`）。
6. `scanTable_round_succ` / `scanTable_round_last`：游标本体的「一轮」——
   状态回到**下一项起点** `(c+1, 0)`（或最后一项进 reject），计数 `+1`，带面推进 `N`。

## 接不上的地方（诚实写清）

`MatchScanTM` 的定理把世界钉死成 **`zc k st (entry k q a) []`**：读头左边恰好
`2k+2` 格（`entry` 的尾部），右边**空**。而真实 5 格项走完 `N = 5(k+1)` 格后：

* 左侧长度是 `5k+4`（比 `2k+2` 多出前三格的 `3k+3` 枚符号）；
* 右侧是**余下的表**（不是 `[]`，除了最后一项）。

机器本身**只看左边 `2k+2` 格、从不读右侧**，所以桥不需要改机器，只需要把
`matchScan_accept/reject_q/reject_a` 推广成

```
run t ⟨keyS, rest ++ (entry k q a).tail, some sep, acc⟩ = …
```

（`rest` = 项内剩余左邻，`acc` = 右侧余表，两者被原封不动带着）。
这就是**归纳需要的形状**：三条「窗口化」版本 + 本文件的 `round_run` 即可拼
`m` 轮归纳。本文件先把 `rest = []`、`acc = []` 的「闭世界」情形接上（几何上对应
「项就是两个键格、且是最后一项」）。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ScanMatchV3

open PvsNP.TapeV3

/-- 带字母表（与 `scanTableV3` / `matchScanTM` 逐字一致）。 -/
abbrev Gam : Type := Option V3Sym

/-- 一项宽度 `N = 5*(k+1)`（与 `ScanTableV3.N` 同值，独立定义以免与 omega 打架）。 -/
def wN (k : ℕ) : ℕ := SkipEntryTM.skipN k

theorem wN_pos (k : ℕ) : 0 < wN k := by
  simp [wN, SkipEntryTM.skipN]

/-! ## 1. 跳项机（游标前半段，`s = N` 时 accept） -/

/-- 状态：`s = 已走格数`；`N` = accept、`N+1` = reject（`min` 截断）。 -/
def wSt (k s : ℕ) : Fin (wN k + 2) :=
  ⟨min s (wN k + 1), Nat.lt_succ_of_le (Nat.min_le_right _ (wN k + 1))⟩

theorem wSt_val {k s : ℕ} (h : s ≤ wN k + 1) : (wSt k s).val = s := by
  simp only [wSt, Fin.val_mk]
  exact Nat.min_eq_left h

/-- 转移：走到 `N` 进 accept；空白 / `N+1` 停机自环；否则右移 +1。 -/
def skipδ (k : ℕ) (s : ℕ) (g : Gam) : Fin (wN k + 2) × Gam × Dir :=
  if s = wN k then (wSt k (wN k), g, Dir.stay)
  else if s = wN k + 1 then (wSt k (wN k + 1), g, Dir.stay)
  else if g = none then (wSt k (wN k + 1), g, Dir.stay)
  else (wSt k (s + 1), g, Dir.right)

/-- **跳项机**：从项首右移 `N` 格，好格一路走，撞空白 reject。 -/
def skipTM (k : ℕ) : TM (Fin (wN k + 2)) Gam where
  start := wSt k 0
  accept := wSt k (wN k)
  reject := wSt k (wN k + 1)
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := fun q g => skipδ k q.val g

theorem skip_accept_ne_reject {k : ℕ} : (skipTM k).accept ≠ (skipTM k).reject := by
  intro h
  have hv := congrArg Fin.val h
  simp only [skipTM] at hv
  rw [wSt_val (by omega), wSt_val (by omega)] at hv
  omega

theorem skip_not_halted {k : ℕ} {s : ℕ} (hs : s < wN k)
    (l : List Gam) (g : Gam) (r : List Gam) :
    ¬ (skipTM k).halted ⟨wSt k s, l, g, r⟩ := by
  intro hh
  have hv : (wSt k s).val = s := wSt_val (by omega)
  rcases hh with hh | hh
  · have h2 := congrArg Fin.val hh
    simp only [skipTM] at h2
    rw [hv] at h2
    rw [wSt_val (by omega)] at h2
    omega
  · have h2 := congrArg Fin.val hh
    simp only [skipTM] at h2
    rw [hv] at h2
    rw [wSt_val (by omega)] at h2
    omega

/-- **单步（走一格）**。 -/
theorem skip_step {k : ℕ} {s : ℕ} (hs : s < wN k) (g : Gam) (hg : g ≠ none)
    (l r : List Gam) :
    (skipTM k).step ⟨wSt k s, l, g, r⟩
      = ⟨wSt k (s + 1), g :: l, r.headD none, r.tail⟩ := by
  rw [SeqTM.step_def, ite_eq_right (skip_not_halted hs l g r)]
  have hv : (wSt k s).val = s := wSt_val (by omega)
  have h1 : ¬ (s = wN k) := by omega
  have h2 : ¬ (s = wN k + 1) := by omega
  show (skipTM k).move (skipδ k (wSt k s).val g).1 l
      (skipδ k (wSt k s).val g).2.1 r (skipδ k (wSt k s).val g).2.2 = _
  rw [hv]
  rw [show skipδ k s g = (wSt k (s + 1), g, Dir.right) from by
    simp [skipδ, h1, h2, hg]]
  cases r <;> rfl

/-- **单步（撞空白）**。 -/
theorem skip_step_blank {k : ℕ} {s : ℕ} (hs : s < wN k) (l r : List Gam) :
    (skipTM k).step ⟨wSt k s, l, none, r⟩
      = ⟨wSt k (wN k + 1), l, none, r⟩ := by
  rw [SeqTM.step_def, ite_eq_right (skip_not_halted hs l none r)]
  have hv : (wSt k s).val = s := wSt_val (by omega)
  have h1 : ¬ (s = wN k) := by omega
  have h2 : ¬ (s = wN k + 1) := by omega
  show (skipTM k).move (skipδ k (wSt k s).val none).1 l
      (skipδ k (wSt k s).val none).2.1 r (skipδ k (wSt k s).val none).2.2 = _
  rw [hv]
  rw [show skipδ k s none = (wSt k (wN k + 1), none, Dir.stay) from by
    simp [skipδ, h1, h2]]
  rfl

/-- **格内连走**：`t` 格全好 ⇒ 右移 `t` 格，状态 `s ↦ s+t`，带面精确还原。 -/
theorem skip_run (k : ℕ) :
    ∀ (t s : ℕ) (l : List Gam) (a : Gam) (r : List Gam),
      s + t ≤ wN k →
      t ≤ (a :: r).length →
      (∀ x ∈ (a :: r).take t, x ≠ none) →
      (skipTM k).run t ⟨wSt k s, l, a, r⟩
        = ⟨wSt k (s + t), ((a :: r).take t).reverse ++ l,
            ((a :: r).drop t).headD none, ((a :: r).drop t).tail⟩ := by
  intro t
  induction t with
  | zero =>
      intro s l a r hs ht hg
      rfl
  | succ t ih =>
      intro s l a r hs ht hgood
      have hsN : s < wN k := by omega
      have ha : a ≠ none := by
        have hmem : a ∈ (a :: r).take (t + 1) := by
          rw [List.take_succ_cons]; exact List.mem_cons_self
        exact hgood a hmem
      rw [show (skipTM k).run (Nat.succ t) ⟨wSt k s, l, a, r⟩
            = (skipTM k).run t ((skipTM k).step ⟨wSt k s, l, a, r⟩) from rfl]
      rw [skip_step hsN a ha l r]
      cases r with
      | nil =>
          have ht0 : t = 0 := by simp at ht; omega
          subst ht0
          rfl
      | cons b r' =>
          simp only [List.headD_cons, List.tail_cons]
          have hlen' : (s + 1) + t ≤ wN k := by omega
          have ht' : t ≤ (b :: r').length := by
            simp only [List.length_cons] at ht ⊢; omega
          have hgood' : ∀ x ∈ (b :: r').take t, x ≠ none := by
            intro x hx
            exact hgood x (by
              rw [List.take_succ_cons]
              exact List.mem_cons_of_mem a hx)
          rw [ih (s + 1) (a :: l) b r' hlen' ht' hgood']
          rw [show s + 1 + t = s + (t + 1) by omega]
          simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
            List.append_assoc]

/-- **走满 `N` 格**（交接前一刻的精确配置）。 -/
theorem skip_run_full (k : ℕ) (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : wN k ≤ (a :: r).length) (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (skipTM k).run (wN k) ⟨wSt k 0, l, a, r⟩
      = ⟨wSt k (wN k), ((a :: r).take (wN k)).reverse ++ l,
          ((a :: r).drop (wN k)).headD none, ((a :: r).drop (wN k)).tail⟩ := by
  simpa using skip_run k (wN k) 0 l a r (by omega) hlen
    (fun x hx => hgood x (ScanTableV3.mem_take hx))

/-- **首次 accept**：`N` 步内状态值都 `< N`，故都不是 accept。 -/
theorem skip_first_accept (k : ℕ) (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : wN k ≤ (a :: r).length) (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    ∀ i < wN k, ((skipTM k).run i ⟨wSt k 0, l, a, r⟩).state ≠ (skipTM k).accept := by
  intro i hi
  have hr := skip_run k i 0 l a r (by omega) (by omega)
    (fun x hx => hgood x (ScanTableV3.mem_take hx))
  rw [hr]
  intro h
  have hv := congrArg Fin.val h
  simp only [skipTM] at hv
  rw [wSt_val (by omega), wSt_val (by omega)] at hv
  omega

/-! ## 2. `matchScanTM` 的 `WF`（第二台要求） -/

theorem matchScan_WF (k : ℕ) (n0 : MatchScanTM.Q k) :
    SeqTM.WF (MatchScanTM.matchScanTM k n0) := by
  intro q a hq
  rcases hq with hq | hq
  · subst hq
    have h1 : ¬ ((MatchScanTM.acceptS k).val < MatchScanTM.A k) := by
      simp [MatchScanTM.acceptS]
    have h2 : (MatchScanTM.acceptS k).val < MatchScanTM.A k + 2 := by
      have h2e : (MatchScanTM.acceptS k).val = MatchScanTM.A k := rfl
      omega
    show MatchScanTM.matchScanδ k (MatchScanTM.acceptS k) a
      = (MatchScanTM.acceptS k, a, Dir.stay)
    unfold MatchScanTM.matchScanδ
    rw [ite_eq_right h1, ite_eq_left h2]
  · subst hq
    have h1 : ¬ ((MatchScanTM.rejectS k).val < MatchScanTM.A k) := by
      simp [MatchScanTM.rejectS]
    have h2 : (MatchScanTM.rejectS k).val < MatchScanTM.A k + 2 := by
      have h2e : (MatchScanTM.rejectS k).val = MatchScanTM.A k + 1 := rfl
      omega
    show MatchScanTM.matchScanδ k (MatchScanTM.rejectS k) a
      = (MatchScanTM.rejectS k, a, Dir.stay)
    unfold MatchScanTM.matchScanδ
    rw [ite_eq_right h1, ite_eq_left h2]

/-! ## 3. 一轮组合机：跳项 + 比对 -/

/-- **一轮**：跳一项（`skipTM`），交接给 `matchScanTM`（键 `(q,a)` 烘在状态里）。 -/
def roundTM (k : ℕ) (q a : ℕ) (hkey : q * 2 ^ k + a < MatchScanTM.A k) :
    TM (Fin (wN k + 2) ⊕ MatchScanTM.Q k) Gam :=
  SeqTM.seqTM (skipTM k) (MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey))

/-- **交接**：`N` 步走完 + 1 步 `stay` 交接 ⇒ 状态 `inr keyS`，带面原样交给比对。 -/
theorem round_handoff (k : ℕ) (q a : ℕ)
    (hkey : q * 2 ^ k + a < MatchScanTM.A k)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none) :
    (roundTM k q a hkey).run (wN k + 1)
        (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))
      = SeqTM.mapState Sum.inr
          (⟨MatchScanTM.keyS k q a hkey,
            ((a0 :: r).take (wN k)).reverse ++ l,
            ((a0 :: r).drop (wN k)).headD none,
            ((a0 :: r).drop (wN k)).tail⟩ : Cfg (MatchScanTM.Q k) Gam) := by
    have h1 : (skipTM k).run (wN k) ⟨wSt k 0, l, a0, r⟩
        = ⟨wSt k (wN k), ((a0 :: r).take (wN k)).reverse ++ l,
            ((a0 :: r).drop (wN k)).headD none,
            ((a0 :: r).drop (wN k)).tail⟩ := skip_run_full k l a0 r hlen hgood
    refine SeqTM.run_handoff
      (M₁ := skipTM k)
      (M₂ := MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey))
      (by rfl) skip_accept_ne_reject
      (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam) (wN k)
      (⟨wSt k (wN k), ((a0 :: r).take (wN k)).reverse ++ l,
        ((a0 :: r).drop (wN k)).headD none,
        ((a0 :: r).drop (wN k)).tail⟩ : Cfg (Fin (wN k + 2)) Gam)
      h1 rfl (skip_first_accept k l a0 r hlen hgood)

/-- **两相位精确 run**：交接后与 `matchScan` 跑 `t₂` 步逐字一致。 -/
theorem round_run (k : ℕ) (q a : ℕ)
    (hkey : q * 2 ^ k + a < MatchScanTM.A k)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (t₂ : ℕ) :
    (roundTM k q a hkey).run (wN k + 1 + t₂)
        (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))
      = SeqTM.mapState Sum.inr
          ((MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run t₂
            (⟨MatchScanTM.keyS k q a hkey,
              ((a0 :: r).take (wN k)).reverse ++ l,
              ((a0 :: r).drop (wN k)).headD none,
              ((a0 :: r).drop (wN k)).tail⟩ : Cfg (MatchScanTM.Q k) Gam)) := by
  have h1 : (skipTM k).run (wN k) ⟨wSt k 0, l, a0, r⟩
      = ⟨wSt k (wN k), ((a0 :: r).take (wN k)).reverse ++ l,
          ((a0 :: r).drop (wN k)).headD none,
          ((a0 :: r).drop (wN k)).tail⟩ := skip_run_full k l a0 r hlen hgood
  exact SeqTM.seqTM_run
    (M₂ := MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey))
    (by rfl) (matchScan_WF k _) skip_accept_ne_reject
    (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam) (wN k) t₂
    (⟨wSt k (wN k), ((a0 :: r).take (wN k)).reverse ++ l,
      ((a0 :: r).drop (wN k)).headD none,
      ((a0 :: r).drop (wN k)).tail⟩ : Cfg (Fin (wN k + 2)) Gam)
    h1 rfl (skip_first_accept k l a0 r hlen hgood)

/-! ## 4. 闭世界的一轮收口（交接带面 = `entry` 世界） -/

/-- 交接带面化成 `zc` 的形态：左侧 `entry` 尾部、读头 `sep`、右侧空。 -/
theorem handoff_cfg_eq (k : ℕ) (qm am : ℕ)
    (hkey : qm * 2 ^ k + am < MatchScanTM.A k) (qt at0 : ℕ)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k qt at0).tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) :
    (⟨MatchScanTM.keyS k qm am hkey,
      ((a0 :: r).take (wN k)).reverse ++ l,
      ((a0 :: r).drop (wN k)).headD none,
      ((a0 :: r).drop (wN k)).tail⟩ : Cfg (MatchScanTM.Q k) Gam)
      = MatchScanTM.zc k (MatchScanTM.keyS k qm am hkey) (MatchScanTM.entry k qt at0) [] := by
  have hhead' : (a0 :: r)[wN k]?.getD none = some V3Sym.sep := by
    simpa using hhead
  simp [MatchScanTM.zc, MatchScanTM.headOpt, MatchScanTM.entry, MatchScanTM.bitsHi,
    hleft, hright, hhead']

/-- **命中那轮**：交接带面是 `entry` 世界 ⇒ `N+1+(2k+3)` 步收在 `acceptS`。 -/
theorem round_hit (k : ℕ) (q a : ℕ) (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (hkey : q * 2 ^ k + a < MatchScanTM.A k)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k q a).tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) :
    ((roundTM k q a hkey).run (wN k + 1 + (2 * k + 3))
        (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))).state
      = Sum.inr (MatchScanTM.acceptS k) := by
  rw [round_run k q a hkey l a0 r hlen hgood]
  show Sum.inr ((MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run (2 * k + 3)
      ⟨MatchScanTM.keyS k q a hkey,
        ((a0 :: r).take (wN k)).reverse ++ l,
        ((a0 :: r).drop (wN k)).headD none,
        ((a0 :: r).drop (wN k)).tail⟩).state = Sum.inr (MatchScanTM.acceptS k)
  rw [handoff_cfg_eq k q a hkey q a l a0 r hleft hhead hright]
  exact congrArg Sum.inr (MatchScanFull.matchScan_accept hq ha hkey)

/-- **第一块不符**：`N+1+(k+2)` 步收在 `rejectS`。 -/
theorem round_miss_q (k : ℕ) (q q' a : ℕ) (hq : q < 2 ^ k) (hq' : q' < 2 ^ k)
    (ha : a < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : q' ≠ q)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k q' a).tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) :
    ((roundTM k q a hkey).run (wN k + 1 + (k + 2))
        (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))).state
      = Sum.inr (MatchScanTM.rejectS k) := by
  rw [round_run k q a hkey l a0 r hlen hgood]
  show Sum.inr ((MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run (k + 2)
      ⟨MatchScanTM.keyS k q a hkey,
        ((a0 :: r).take (wN k)).reverse ++ l,
        ((a0 :: r).drop (wN k)).headD none,
        ((a0 :: r).drop (wN k)).tail⟩).state = Sum.inr (MatchScanTM.rejectS k)
  rw [handoff_cfg_eq k q a hkey q' a l a0 r hleft hhead hright]
  exact congrArg Sum.inr (MatchScanFull.matchScan_reject_q hq hq' ha hkey hne)

/-- **第二块不符**：`N+1+(2k+3)` 步收在 `rejectS`。 -/
theorem round_miss_a (k : ℕ) (q a a' : ℕ) (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : a' ≠ a)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k q a').tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) :
    ((roundTM k q a hkey).run (wN k + 1 + (2 * k + 3))
        (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))).state
      = Sum.inr (MatchScanTM.rejectS k) := by
  rw [round_run k q a hkey l a0 r hlen hgood]
  show Sum.inr ((MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run (2 * k + 3)
      ⟨MatchScanTM.keyS k q a hkey,
        ((a0 :: r).take (wN k)).reverse ++ l,
        ((a0 :: r).drop (wN k)).headD none,
        ((a0 :: r).drop (wN k)).tail⟩).state = Sum.inr (MatchScanTM.rejectS k)
  rw [handoff_cfg_eq k q a hkey q a' l a0 r hleft hhead hright]
  exact congrArg Sum.inr (MatchScanFull.matchScan_reject_a hq ha ha' hkey hne)

/-! ## 5. 游标本体的一轮：下一项起点 + 计数 +1（带面还原） -/

/-- **一轮（非末项）**：`N+1` 步后状态 `(c,0) ↦ (c+1,0)`，带面推进 `N` 格。 -/
theorem scanTable_round_succ (k m : ℕ) (_hm : 0 < m) (c : ℕ) (hc : c + 1 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * ScanTableV3.N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (ScanTableV3.scanTableV3 k m).run (ScanTableV3.N k + 1)
        (⟨ScanTableV3.scanQ k m c,
          ((a :: r).take (c * ScanTableV3.N k)).reverse ++ l,
          ((a :: r).drop (c * ScanTableV3.N k)).headD none,
          ((a :: r).drop (c * ScanTableV3.N k)).tail⟩ : Cfg (ScanTableV3.Q k m) Gam)
      = ⟨ScanTableV3.scanQ k m (c + 1),
          ((a :: r).take ((c + 1) * ScanTableV3.N k)).reverse ++ l,
          ((a :: r).drop ((c + 1) * ScanTableV3.N k)).headD none,
          ((a :: r).drop ((c + 1) * ScanTableV3.N k)).tail⟩ := by
  have hmul : (c + 1) * ScanTableV3.N k ≤ m * ScanTableV3.N k :=
    Nat.mul_le_mul_right _ (by omega)
  have hcN : (c + 1) * ScanTableV3.N k = c * ScanTableV3.N k + ScanTableV3.N k := by ring
  have hlt : c * ScanTableV3.N k < (a :: r).length := by
    have h1 : c * ScanTableV3.N k < (c + 1) * ScanTableV3.N k :=
      Nat.mul_lt_mul_of_pos_right (by omega) (ScanTableV3.N_pos k)
    omega
  have hne : (a :: r).drop (c * ScanTableV3.N k) ≠ [] := by
    intro h0
    have hlen0 : ((a :: r).drop (c * ScanTableV3.N k)).length = 0 := by rw [h0]; rfl
    rw [List.length_drop] at hlen0
    omega
  have hsplit : ((a :: r).drop (c * ScanTableV3.N k)).headD none
      :: ((a :: r).drop (c * ScanTableV3.N k)).tail = (a :: r).drop (c * ScanTableV3.N k) :=
    ScanTableV3.headD_tail_cons hne
  have ht : ScanTableV3.N k ≤ (((a :: r).drop (c * ScanTableV3.N k)).headD none
      :: ((a :: r).drop (c * ScanTableV3.N k)).tail).length := by
    rw [hsplit, List.length_drop]
    omega
  have hgood' : ∀ x ∈ (((a :: r).drop (c * ScanTableV3.N k)).headD none
      :: ((a :: r).drop (c * ScanTableV3.N k)).tail), x ≠ none := by
    intro x hx
    rw [hsplit] at hx
    exact hgood x (ScanTableV3.mem_drop hx)
  rw [(ScanTableV3.scanTableV3 k m).run_add (ScanTableV3.N k) 1]
  rw [show ScanTableV3.scanQ k m c
      = Sum.inl (ScanTableV3.cAt m c, ScanTableV3.sZero k) from rfl]
  rw [ScanTableV3.walk_entry k m (ScanTableV3.cAt m c)
    (((a :: r).take (c * ScanTableV3.N k)).reverse ++ l)
    (((a :: r).drop (c * ScanTableV3.N k)).headD none)
    (((a :: r).drop (c * ScanTableV3.N k)).tail) ht hgood']
  rw [ScanTableV3.run_one]
  rw [ScanTableV3.scanTable_ctr_succ (ScanTableV3.sadd_sZero_N k) (by
    show (ScanTableV3.cAt m c).val + 1 < m
    rw [ScanTableV3.cAt_val (by omega)]; omega)]
  rw [ScanTableV3.cinc_cAt c (by omega)]
  rw [show ScanTableV3.scanQ k m (c + 1)
      = Sum.inl (ScanTableV3.cAt m (c + 1), ScanTableV3.sZero k) from rfl]
  rw [hsplit]
  have hIdx : c * ScanTableV3.N k + ScanTableV3.N k = (c + 1) * ScanTableV3.N k := by ring
  have hDropIdx : ((a :: r).drop (c * ScanTableV3.N k)).drop (ScanTableV3.N k)
      = (a :: r).drop ((c + 1) * ScanTableV3.N k) := by
    rw [List.drop_drop, hIdx]
  have hTakeIdx : (a :: r).take ((c + 1) * ScanTableV3.N k)
      = (a :: r).take (c * ScanTableV3.N k)
        ++ ((a :: r).drop (c * ScanTableV3.N k)).take (ScanTableV3.N k) := by
    rw [← hIdx, ScanTableV3.take_add_eq]
  rw [hDropIdx, hTakeIdx, List.reverse_append]
  simp [List.append_assoc]

/-- **一轮（末项）**：计数步直接进 reject（`N+1` 步）。 -/
theorem scanTable_round_last (k m : ℕ) (_hm : 0 < m) (c : ℕ) (hc : c + 1 = m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * ScanTableV3.N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (ScanTableV3.scanTableV3 k m).run (ScanTableV3.N k + 1)
        (⟨ScanTableV3.scanQ k m c,
          ((a :: r).take (c * ScanTableV3.N k)).reverse ++ l,
          ((a :: r).drop (c * ScanTableV3.N k)).headD none,
          ((a :: r).drop (c * ScanTableV3.N k)).tail⟩ : Cfg (ScanTableV3.Q k m) Gam)
      = ⟨Sum.inr 0,
          ((a :: r).take (m * ScanTableV3.N k)).reverse ++ l,
          ((a :: r).drop (m * ScanTableV3.N k)).headD none,
          ((a :: r).drop (m * ScanTableV3.N k)).tail⟩ := by
  have hmul : (c + 1) * ScanTableV3.N k ≤ m * ScanTableV3.N k :=
    Nat.mul_le_mul_right _ (by omega)
  have hcN : (c + 1) * ScanTableV3.N k = c * ScanTableV3.N k + ScanTableV3.N k := by ring
  have hlt : c * ScanTableV3.N k < (a :: r).length := by
    have h1 : c * ScanTableV3.N k < (c + 1) * ScanTableV3.N k :=
      Nat.mul_lt_mul_of_pos_right (by omega) (ScanTableV3.N_pos k)
    omega
  have hne : (a :: r).drop (c * ScanTableV3.N k) ≠ [] := by
    intro h0
    have hlen0 : ((a :: r).drop (c * ScanTableV3.N k)).length = 0 := by rw [h0]; rfl
    rw [List.length_drop] at hlen0
    omega
  have hsplit : ((a :: r).drop (c * ScanTableV3.N k)).headD none
      :: ((a :: r).drop (c * ScanTableV3.N k)).tail = (a :: r).drop (c * ScanTableV3.N k) :=
    ScanTableV3.headD_tail_cons hne
  have ht : ScanTableV3.N k ≤ (((a :: r).drop (c * ScanTableV3.N k)).headD none
      :: ((a :: r).drop (c * ScanTableV3.N k)).tail).length := by
    rw [hsplit, List.length_drop]
    omega
  have hgood' : ∀ x ∈ (((a :: r).drop (c * ScanTableV3.N k)).headD none
      :: ((a :: r).drop (c * ScanTableV3.N k)).tail), x ≠ none := by
    intro x hx
    rw [hsplit] at hx
    exact hgood x (ScanTableV3.mem_drop hx)
  rw [(ScanTableV3.scanTableV3 k m).run_add (ScanTableV3.N k) 1]
  rw [show ScanTableV3.scanQ k m c
      = Sum.inl (ScanTableV3.cAt m c, ScanTableV3.sZero k) from rfl]
  rw [ScanTableV3.walk_entry k m (ScanTableV3.cAt m c)
    (((a :: r).take (c * ScanTableV3.N k)).reverse ++ l)
    (((a :: r).drop (c * ScanTableV3.N k)).headD none)
    (((a :: r).drop (c * ScanTableV3.N k)).tail) ht hgood']
  rw [ScanTableV3.run_one]
  rw [ScanTableV3.step_ctr_last (ScanTableV3.sadd_sZero_N k) (by
    show (ScanTableV3.cAt m c).val + 1 = m
    rw [ScanTableV3.cAt_val (by omega)]; omega)]
  rw [hsplit]
  have hIdx : c * ScanTableV3.N k + ScanTableV3.N k = (c + 1) * ScanTableV3.N k := by ring
  have hDropIdx : ((a :: r).drop (c * ScanTableV3.N k)).drop (ScanTableV3.N k)
      = (a :: r).drop ((c + 1) * ScanTableV3.N k) := by
    rw [List.drop_drop, hIdx]
  have hTakeIdx : (a :: r).take ((c + 1) * ScanTableV3.N k)
      = (a :: r).take (c * ScanTableV3.N k)
        ++ ((a :: r).drop (c * ScanTableV3.N k)).take (ScanTableV3.N k) := by
    rw [← hIdx, ScanTableV3.take_add_eq]
  rw [hDropIdx, hc]
  rw [show m * ScanTableV3.N k = c * ScanTableV3.N k + ScanTableV3.N k by
    rw [← hc]; exact hcN]
  rw [show (a :: r).take (c * ScanTableV3.N k + ScanTableV3.N k)
      = (a :: r).take (c * ScanTableV3.N k)
        ++ ((a :: r).drop (c * ScanTableV3.N k)).take (ScanTableV3.N k) from by
    rw [ScanTableV3.take_add_eq]]
  rw [List.reverse_append]
  simp [List.append_assoc]

#print axioms PvsNP.ScanMatchV3.skip_run
#print axioms PvsNP.ScanMatchV3.round_run
#print axioms PvsNP.ScanMatchV3.round_hit
#print axioms PvsNP.ScanMatchV3.round_miss_q
#print axioms PvsNP.ScanMatchV3.scanTable_round_succ

end ScanMatchV3
end PvsNP
