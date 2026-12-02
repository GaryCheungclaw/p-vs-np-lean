import PvsNP.TapeV3
import PvsNP.TableV3
import PvsNP.SkipEntryTM
import PvsNP.SeqTM

/-!
# L7ab2 · 表遍历机 `scanTableV3`（游标机 · 三条定理）

交接卡：`CARD_L7ab2_表遍历重做.md`。

**职责边界（孔）**：比对由 `MatchScanTM` 在外部完成，本机只做「游标」：
逐项右移 `5*(k+1)` 格、计满 `m` 项即 reject。`accept` 状态留给外部组合机置位，
本机自身的 `δ` 永不进入 `accept`（两个停机态都是 `stay` 自环）。

状态不带 `List`：`Sum.inl (c, s)` = 「已扫完 `c` 项、当前项内已过 `s` 格」，
`c : Fin (m+1)`、`s : Fin (5*(k+1)+1)`；`Sum.inr 0` = reject、`Sum.inr 1` = accept。

| 定理 | 内容 |
|---|---|
| `scanTable_step` | 单步语义（`δ` 化简为可判定 if：读格右移 / 撞空白 reject） |
| `scanTable_ctr_succ` | 每扫完一项（`s = N`）计数 +1：状态 `c ↦ c+1`，带子不动 |
| `scanTable_reject_full` | 扫满 `m` 项 ⇒ reject，恰 `m*(N+1)` 步 |

零 `sorry` / 零新 axiom / 公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ScanTableV3

open PvsNP.TapeV3 PvsNP.SkipEntryTM

/-- 带字母表：`none` = 带外空白。 -/
abbrev Γ : Type := Option V3Sym

/-- 一项的宽度 `N = 5*(k+1)` 格。 -/
def N (k : ℕ) : ℕ := SkipEntryTM.skipN k

theorem N_pos (k : ℕ) : 0 < N k := by
  simp [N, SkipEntryTM.skipN]

/-- 状态：扫描态 + 两个停机标记。 -/
abbrev Q (k m : ℕ) : Type := (Fin (m + 1) × Fin (N k + 1)) ⊕ Fin 2

/-- 「已扫 `c` 项」索引（`min` 截断到 `m`）。 -/
def cAt (m : ℕ) (c : ℕ) : Fin (m + 1) :=
  ⟨min c m, Nat.lt_succ_of_le (Nat.min_le_right c m)⟩

/-- 「项内已过 `s` 格」索引（`min` 截断到 `N`）。 -/
def sAt (k : ℕ) (s : ℕ) : Fin (N k + 1) :=
  ⟨min s (N k), Nat.lt_succ_of_le (Nat.min_le_right s (N k))⟩

/-- 「项内已过 `s+1` 格」：无假设的推进（越界由 `min` 截断）。 -/
def sinc {k : ℕ} (s : Fin (N k + 1)) : Fin (N k + 1) :=
  ⟨min (s.val + 1) (N k), Nat.lt_succ_of_le (Nat.min_le_right _ (N k))⟩

/-- 「已扫完 `c+1` 项」：无假设的推进。 -/
def cinc {m : ℕ} (c : Fin (m + 1)) : Fin (m + 1) :=
  ⟨min (c.val + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ m)⟩

/-- 项内连走 `t` 格后的格内位置（无假设）。 -/
def sadd {k : ℕ} (s : Fin (N k + 1)) (t : ℕ) : Fin (N k + 1) :=
  ⟨min (s.val + t) (N k), Nat.lt_succ_of_le (Nat.min_le_right _ (N k))⟩

/-- 起点扫描态：`c` 项已扫、项内第 `0` 格。 -/
def sZero (k : ℕ) : Fin (N k + 1) := ⟨0, Nat.succ_pos (N k)⟩

/-- 扫描态构造。 -/
def scanQ (k m c : ℕ) : Q k m := Sum.inl (cAt m c, sZero k)

/-- 转移：扫描态读格右移 / 项尾计数 +1 / 撞空白 reject；停机态自环。 -/
def sδ (k m : ℕ) : Q k m → Γ → Q k m × Γ × Dir
  | Sum.inr h, g => (Sum.inr h, g, Dir.stay)
  | Sum.inl cs, g =>
      if (cs.2 : ℕ) = N k then
        if (cs.1 : ℕ) + 1 = m then (Sum.inr 0, g, Dir.stay)
        else (Sum.inl (cinc cs.1, sZero k), g, Dir.stay)
      else if g = none then (Sum.inr 0, g, Dir.stay)
      else (Sum.inl (cs.1, sinc cs.2), g, Dir.right)

/-- 起点状态：`m = 0` 时直接 reject（退化表），否则 `(0, 0)`。 -/
def startSt (k m : ℕ) : Q k m :=
  if m = 0 then Sum.inr 0 else Sum.inl (cAt m 0, sZero k)

/-- **表遍历机**（游标机）。 -/
def scanTableV3 (k m : ℕ) : TM (Q k m) Γ where
  start := startSt k m
  accept := Sum.inr 1
  reject := Sum.inr 0
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := fun q g => sδ k m q g

/-- 通用配置构造。 -/
def cfgAt (k m : ℕ) (q : Q k m) (l : List Γ) (a : Γ) (r : List Γ) : Cfg (Q k m) Γ :=
  ⟨q, l, a, r⟩

/-- 停机态上恒等一步（`δ` 自环）。 -/
theorem step_inr {k m : ℕ} (h : Fin 2) (g : Γ) (l r : List Γ) :
    (scanTableV3 k m).step ⟨Sum.inr h, l, g, r⟩ = ⟨Sum.inr h, l, g, r⟩ := by
  rw [SeqTM.step_def]
  have hh : (scanTableV3 k m).halted ⟨Sum.inr h, l, g, r⟩ := by
    rcases Fin.exists_fin_two.mp ⟨h, rfl⟩ with h0 | h1
    · subst h0; exact Or.inr rfl
    · subst h1; exact Or.inl rfl
  rw [ite_eq_left hh]

/-! ## 1. 单步语义 -/

theorem not_halted {k m : ℕ} {c : Fin (m + 1)} {s : Fin (N k + 1)}
    (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (scanTableV3 k m).halted ⟨Sum.inl (c, s), l, g, r⟩ := by
  intro hh
  rcases hh with hh | hh
  · cases hh
  · cases hh

/-- **单步语义（读格右移）**：格非空白 ⇒ 右移一格，格内计数 +1。 -/
theorem scanTable_step {k m : ℕ} {c : Fin (m + 1)} {s : Fin (N k + 1)}
    (hs : (s : ℕ) < N k) (g : Γ) (hg : g ≠ none) (l r : List Γ) :
    (scanTableV3 k m).step ⟨Sum.inl (c, s), l, g, r⟩
      = ⟨Sum.inl (c, sinc s), g :: l, r.headD none, r.tail⟩ := by
  rw [SeqTM.step_def, ite_eq_right (not_halted l g r)]
  show (scanTableV3 k m).move (sδ k m (Sum.inl (c, s)) g).1 l
      (sδ k m (Sum.inl (c, s)) g).2.1 r (sδ k m (Sum.inl (c, s)) g).2.2 = _
  have h1 : ¬ ((s : ℕ) = N k) := by omega
  rw [show sδ k m (Sum.inl (c, s)) g
      = (Sum.inl (c, sinc s), g, Dir.right) from by simp [sδ, h1, hg]]
  cases r <;> rfl

/-- **单步语义（撞空白）**：格空白 ⇒ reject，读头不动。 -/
theorem step_blank {k m : ℕ} {c : Fin (m + 1)} {s : Fin (N k + 1)}
    (hs : (s : ℕ) < N k) (l r : List Γ) :
    (scanTableV3 k m).step ⟨Sum.inl (c, s), l, none, r⟩
      = ⟨Sum.inr 0, l, none, r⟩ := by
  rw [SeqTM.step_def, ite_eq_right (not_halted l none r)]
  show (scanTableV3 k m).move (sδ k m (Sum.inl (c, s)) none).1 l
      (sδ k m (Sum.inl (c, s)) none).2.1 r (sδ k m (Sum.inl (c, s)) none).2.2 = _
  have h1 : ¬ ((s : ℕ) = N k) := by omega
  rw [show sδ k m (Sum.inl (c, s)) none = (Sum.inr 0, none, Dir.stay) from by
    simp [sδ, h1]]
  rfl

/-- **单步语义（项尾计数 +1）**：项内走满 `N` 格 ⇒ 项数 `c ↦ c+1`，带子不动。 -/
theorem scanTable_ctr_succ {k m : ℕ} {c : Fin (m + 1)} {s : Fin (N k + 1)}
    (hs : (s : ℕ) = N k) (hc : (c : ℕ) + 1 < m) (g : Γ) (l r : List Γ) :
    (scanTableV3 k m).step ⟨Sum.inl (c, s), l, g, r⟩
      = ⟨Sum.inl (cinc c, sZero k), l, g, r⟩ := by
  rw [SeqTM.step_def, ite_eq_right (not_halted l g r)]
  show (scanTableV3 k m).move (sδ k m (Sum.inl (c, s)) g).1 l
      (sδ k m (Sum.inl (c, s)) g).2.1 r (sδ k m (Sum.inl (c, s)) g).2.2 = _
  have h1 : ¬ ((c : ℕ) + 1 = m) := by omega
  rw [show sδ k m (Sum.inl (c, s)) g = (Sum.inl (cinc c, sZero k), g, Dir.stay) from by
    simp [sδ, hs, h1]]
  rfl

/-- **最后一项的计数步**：`c+1 = m` ⇒ 进 reject。 -/
theorem step_ctr_last {k m : ℕ} {c : Fin (m + 1)} {s : Fin (N k + 1)}
    (hs : (s : ℕ) = N k) (hc : (c : ℕ) + 1 = m) (g : Γ) (l r : List Γ) :
    (scanTableV3 k m).step ⟨Sum.inl (c, s), l, g, r⟩
      = ⟨Sum.inr 0, l, g, r⟩ := by
  rw [SeqTM.step_def, ite_eq_right (not_halted l g r)]
  show (scanTableV3 k m).move (sδ k m (Sum.inl (c, s)) g).1 l
      (sδ k m (Sum.inl (c, s)) g).2.1 r (sδ k m (Sum.inl (c, s)) g).2.2 = _
  rw [show sδ k m (Sum.inl (c, s)) g = (Sum.inr 0, g, Dir.stay) from by
    simp [sδ, hs, hc]]
  rfl

/-! ## 2. 格内连走（take/drop 推进） -/

/-- `take` 的元素仍在原表里。 -/
theorem mem_take {α : Type} {n : ℕ} {l : List α} {x : α}
    (h : x ∈ l.take n) : x ∈ l := by
  induction n generalizing l with
  | zero => simp at h
  | succ n ih =>
      cases l with
      | nil => simp at h
      | cons a t =>
          rw [List.take_succ_cons] at h
          rcases List.mem_cons.mp h with h' | h'
          · rw [h']; exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (ih h')

/-- `take a ++ take (b-a)∘drop a` 的加法形式。 -/
theorem take_add_eq {α : Type} (l : List α) :
    ∀ a b : ℕ, (l.take a) ++ (l.drop a).take b = l.take (a + b) := by
  induction l with
  | nil => intro a b; simp
  | cons x t ih =>
      intro a b
      cases a with
      | zero => simp
      | succ a =>
          simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
          rw [ih a b]
          rw [show a + 1 + b = (a + b) + 1 by omega]
          rw [List.take_succ_cons]

/-- 连走一格后的位置：`sadd (sinc s) t = sadd s (t+1)`（要求 `s < N`）。 -/
theorem sadd_sinc_short {k : ℕ} (s : Fin (N k + 1)) (t : ℕ) (hs : (s : ℕ) < N k) :
    sadd (sinc s) t = sadd s (t + 1) := by
  apply Fin.ext
  show min (min ((s : ℕ) + 1) (N k) + t) (N k) = min ((s : ℕ) + (t + 1)) (N k)
  rw [Nat.min_eq_left (show (s : ℕ) + 1 ≤ N k by omega)]
  rw [show (s : ℕ) + 1 + t = (s : ℕ) + (t + 1) by omega]

/-- `sadd` 的零步。 -/
@[simp] theorem sadd_zero {k : ℕ} (s : Fin (N k + 1)) : sadd s 0 = s := by
  apply Fin.ext
  show min ((s : ℕ) + 0) (N k) = (s : ℕ)
  rw [Nat.add_zero, Nat.min_eq_left (by omega)]

/-- 非空表的 `headD :: tail` 还原。 -/
theorem headD_tail_cons {α : Type} {d : α} {l : List α} (h : l ≠ []) :
    l.headD d :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- **格内连走**：`t` 格全是好格 ⇒ 右移 `t` 格，状态 `s ↦ sadd s t`。 -/
theorem walk_take (k m : ℕ) (c : Fin (m + 1)) :
    ∀ (t : ℕ) (s : Fin (N k + 1)) (l : List Γ) (a : Γ) (r : List Γ),
      (s : ℕ) + t ≤ N k →
      t ≤ (a :: r).length →
      (∀ x ∈ (a :: r).take t, x ≠ none) →
      (scanTableV3 k m).run t ⟨Sum.inl (c, s), l, a, r⟩
        = ⟨Sum.inl (c, sadd s t), ((a :: r).take t).reverse ++ l,
            ((a :: r).drop t).headD none, ((a :: r).drop t).tail⟩ := by
  intro t
  induction t with
  | zero =>
      intro s l a r hs ht hg
      rw [sadd_zero]
      rfl
  | succ t ih =>
      intro s l a r hs ht hgood
      have hsN : (s : ℕ) < N k := by omega
      have ha : a ≠ none := by
        have hmem : a ∈ (a :: r).take (t + 1) := by
          rw [List.take_succ_cons]; exact List.mem_cons_self
        exact hgood a hmem
      rw [show (scanTableV3 k m).run (Nat.succ t) ⟨Sum.inl (c, s), l, a, r⟩
            = (scanTableV3 k m).run t ((scanTableV3 k m).step ⟨Sum.inl (c, s), l, a, r⟩)
            from rfl]
      rw [scanTable_step hsN a ha l r]
      cases r with
      | nil =>
          have ht0 : t = 0 := by simp at ht; omega
          subst ht0
          rfl
      | cons b r' =>
          simp only [List.headD_cons, List.tail_cons]
          have hlen' : ((sinc s : Fin (N k + 1)) : ℕ) + t ≤ N k := by
            show min ((s : ℕ) + 1) (N k) + t ≤ N k
            rw [Nat.min_eq_left (by omega)]
            omega
          have ht' : t ≤ (b :: r').length := by
            simp only [List.length_cons] at ht ⊢; omega
          have hgood' : ∀ x ∈ (b :: r').take t, x ≠ none := by
            intro x hx
            exact hgood x (by
              rw [List.take_succ_cons]
              exact List.mem_cons_of_mem a hx)
          rw [ih (sinc s) (a :: l) b r' hlen' ht' hgood']
          rw [sadd_sinc_short s t hsN]
          simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
            List.append_assoc]



/-! ## 3. 项级：走完一项 ⇒ 计数 +1 -/

/-- `cAt` 的值（界内）。 -/
theorem cAt_val {m c : ℕ} (h : c ≤ m) : (cAt m c).val = c := by
  simp [cAt, Nat.min_eq_left h]

/-- 计数推进与 `cAt` 相容（界内）。 -/
theorem cinc_cAt {m : ℕ} (c : ℕ) (h : c + 1 ≤ m) : cinc (cAt m c) = cAt m (c + 1) := by
  apply Fin.ext
  show min (min c m + 1) m = min (c + 1) m
  rw [Nat.min_eq_left (show c ≤ m by omega)]

/-- `drop` 的元素仍在原表里。 -/
theorem mem_drop {α : Type} {n : ℕ} {l : List α} {x : α}
    (h : x ∈ l.drop n) : x ∈ l := by
  induction n generalizing l with
  | zero => simpa using h
  | succ n ih =>
      cases l with
      | nil => simp at h
      | cons a t =>
          rw [List.drop_succ_cons] at h
          exact List.mem_cons_of_mem a (ih h)

/-- `sadd (sZero k) N` 的值就是 `N`。 -/
theorem sadd_sZero_N (k : ℕ) : ((sadd (sZero k) (N k) : Fin (N k + 1)) : ℕ) = N k := by
  show min (0 + N k) (N k) = N k
  rw [Nat.zero_add, Nat.min_self]

/-- 走完一整项：状态 `sZero ↦ sadd sZero N`（值 = `N`），带子推进 `N` 格。 -/
theorem walk_entry (k m : ℕ) (c : Fin (m + 1)) (l : List Γ) (a : Γ) (r : List Γ)
    (ht : N k ≤ (a :: r).length) (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (scanTableV3 k m).run (N k) ⟨Sum.inl (c, sZero k), l, a, r⟩
      = ⟨Sum.inl (c, sadd (sZero k) (N k)), ((a :: r).take (N k)).reverse ++ l,
          ((a :: r).drop (N k)).headD none, ((a :: r).drop (N k)).tail⟩ :=
  walk_take k m c (N k) (sZero k) l a r (by show 0 + N k ≤ N k; omega) ht
    (fun x hx => hgood x (mem_take hx))

theorem run_one (k m : ℕ) (cf : Cfg (Q k m) Γ) :
    (scanTableV3 k m).run 1 cf = (scanTableV3 k m).step cf := rfl

/-- **扫过 `c` 项后的前缀状态**（`c < m`）：`c*(N+1)` 步后停在 `(c, 0)`，
带子恰好推进 `c*N` 格。 -/
theorem run_prefix (k m : ℕ) (_hm : 0 < m) :
    ∀ (c : ℕ) (_hc : c < m) (l : List Γ) (a : Γ) (r : List Γ),
      m * N k ≤ (a :: r).length →
      (∀ x ∈ (a :: r), x ≠ none) →
      (scanTableV3 k m).run (c * (N k + 1)) ⟨scanQ k m 0, l, a, r⟩
        = ⟨scanQ k m c, ((a :: r).take (c * N k)).reverse ++ l,
            ((a :: r).drop (c * N k)).headD none, ((a :: r).drop (c * N k)).tail⟩ := by
  intro c
  induction c with
  | zero =>
      intro hc l a r hlen hgood
      simp
      rfl
  | succ c ih =>
      intro hc l a r hlen hgood
      have hc' : c < m := by omega
      have hcle : c + 1 ≤ m := by omega
      rw [show (c + 1) * (N k + 1) = c * (N k + 1) + (N k + 1) by ring]
      rw [(scanTableV3 k m).run_add (c * (N k + 1)) (N k + 1)]
      rw [ih hc' l a r hlen hgood]
      rw [show scanQ k m c = Sum.inl (cAt m c, sZero k) from rfl]
      rw [(scanTableV3 k m).run_add (N k) 1]
      have hmul : (c + 1) * N k ≤ m * N k := Nat.mul_le_mul_right _ hcle
      have hcN : (c + 1) * N k = c * N k + N k := by ring
      have hlt : c * N k < (a :: r).length := by
        have h1 : c * N k < (c + 1) * N k :=
          Nat.mul_lt_mul_of_pos_right (by omega) (N_pos k)
        omega
      have hne : (a :: r).drop (c * N k) ≠ [] := by
        intro h0
        have hlen0 : ((a :: r).drop (c * N k)).length = 0 := by rw [h0]; rfl
        rw [List.length_drop] at hlen0
        omega
      have hsplit : ((a :: r).drop (c * N k)).headD none
            :: ((a :: r).drop (c * N k)).tail = (a :: r).drop (c * N k) :=
        headD_tail_cons hne
      have ht : N k ≤ (((a :: r).drop (c * N k)).headD none
          :: ((a :: r).drop (c * N k)).tail).length := by
        rw [hsplit, List.length_drop]
        omega
      have hgood' : ∀ x ∈ (((a :: r).drop (c * N k)).headD none
          :: ((a :: r).drop (c * N k)).tail), x ≠ none := by
        intro x hx
        rw [hsplit] at hx
        exact hgood x (mem_drop hx)
      rw [walk_entry k m (cAt m c)
        (((a :: r).take (c * N k)).reverse ++ l)
        (((a :: r).drop (c * N k)).headD none)
        (((a :: r).drop (c * N k)).tail) ht hgood']
      rw [run_one]
      rw [scanTable_ctr_succ (sadd_sZero_N k) (by
        show (cAt m c).val + 1 < m
        rw [cAt_val (by omega)]; omega)]
      rw [cinc_cAt c hcle]
      rw [show scanQ k m (c + 1) = Sum.inl (cAt m (c + 1), sZero k) from rfl]
      rw [hsplit]
      have hIdx : c * N k + N k = (c + 1) * N k := by ring
      have hDropIdx : ((a :: r).drop (c * N k)).drop (N k)
          = (a :: r).drop ((c + 1) * N k) := by
        rw [List.drop_drop, hIdx]
      have hTakeIdx : (a :: r).take ((c + 1) * N k)
          = (a :: r).take (c * N k) ++ ((a :: r).drop (c * N k)).take (N k) := by
        rw [← hIdx, take_add_eq]
      rw [hDropIdx, hTakeIdx, List.reverse_append]
      simp [List.append_assoc]

/-! ## 4. 扫满 `m` 项 ⇒ reject -/

/-- **扫满 `m` 项即 reject**：恰 `m*(N+1)` 步，带子推进 `m*N` 格。 -/
theorem scanTable_reject_full (k m : ℕ) (hm : 1 ≤ m)
    (l : List Γ) (a : Γ) (r : List Γ)
    (hlen : m * N k ≤ (a :: r).length) (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (scanTableV3 k m).run (m * (N k + 1)) ⟨startSt k m, l, a, r⟩
      = ⟨Sum.inr 0, ((a :: r).take (m * N k)).reverse ++ l,
          ((a :: r).drop (m * N k)).headD none, ((a :: r).drop (m * N k)).tail⟩ := by
  have h0 : 0 < m := by omega
  rw [show startSt k m = scanQ k m 0 from by
    rw [startSt, ite_eq_right (by omega : ¬ (m = 0))]
    rfl]
  have hm1 : m - 1 + 1 = m := by omega
  have hstep : m * (N k + 1) = (m - 1) * (N k + 1) + (N k + 1) := by
    calc m * (N k + 1) = (m - 1 + 1) * (N k + 1) := by rw [hm1]
      _ = (m - 1) * (N k + 1) + 1 * (N k + 1) := Nat.add_mul _ _ _
      _ = (m - 1) * (N k + 1) + (N k + 1) := by rw [Nat.one_mul]
  rw [hstep, (scanTableV3 k m).run_add ((m - 1) * (N k + 1)) (N k + 1)]
  rw [run_prefix k m h0 (m - 1) (by omega) l a r hlen hgood]
  rw [show scanQ k m (m - 1) = Sum.inl (cAt m (m - 1), sZero k) from rfl]
  rw [(scanTableV3 k m).run_add (N k) 1]
  have hlt : (m - 1) * N k < (a :: r).length := by
    have h1 : (m - 1) * N k < m * N k := by
      calc (m - 1) * N k = (m - 1) * N k := rfl
        _ < (m - 1 + 1) * N k := Nat.mul_lt_mul_of_pos_right (by omega) (N_pos k)
        _ = m * N k := by rw [hm1]
    omega
  have hmN : m * N k = (m - 1) * N k + N k := by
    calc m * N k = (m - 1 + 1) * N k := by rw [hm1]
      _ = (m - 1) * N k + 1 * N k := Nat.add_mul _ _ _
      _ = (m - 1) * N k + N k := by rw [Nat.one_mul]
  have hne : (a :: r).drop ((m - 1) * N k) ≠ [] := by
    intro h0'
    have hlen0 : ((a :: r).drop ((m - 1) * N k)).length = 0 := by rw [h0']; rfl
    rw [List.length_drop] at hlen0
    omega
  have hsplit : ((a :: r).drop ((m - 1) * N k)).headD none
        :: ((a :: r).drop ((m - 1) * N k)).tail = (a :: r).drop ((m - 1) * N k) :=
      headD_tail_cons hne
  have ht : N k ≤ (((a :: r).drop ((m - 1) * N k)).headD none
      :: ((a :: r).drop ((m - 1) * N k)).tail).length := by
    rw [hsplit, List.length_drop]
    omega
  have hgood' : ∀ x ∈ (((a :: r).drop ((m - 1) * N k)).headD none
      :: ((a :: r).drop ((m - 1) * N k)).tail), x ≠ none := by
    intro x hx
    rw [hsplit] at hx
    exact hgood x (mem_drop hx)
  rw [walk_entry k m (cAt m (m - 1))
    (((a :: r).take ((m - 1) * N k)).reverse ++ l)
    (((a :: r).drop ((m - 1) * N k)).headD none)
    (((a :: r).drop ((m - 1) * N k)).tail) ht hgood']
  rw [run_one]
  rw [step_ctr_last (sadd_sZero_N k) (by
    show (cAt m (m - 1)).val + 1 = m
    rw [cAt_val (by omega)]; omega)]
  rw [hsplit]
  have hIdx : (m - 1) * N k + N k = m * N k := by
    calc (m - 1) * N k + N k = (m - 1 + 1) * N k := by
          rw [Nat.add_mul, Nat.one_mul]
      _ = m * N k := by rw [hm1]
  have hDropIdx : ((a :: r).drop ((m - 1) * N k)).drop (N k)
      = (a :: r).drop (m * N k) := by
    rw [List.drop_drop, hIdx]
  have hTakeIdx : (a :: r).take (m * N k)
      = (a :: r).take ((m - 1) * N k) ++ ((a :: r).drop ((m - 1) * N k)).take (N k) := by
    rw [← hIdx, take_add_eq]
  rw [hDropIdx, hTakeIdx, List.reverse_append]
  simp [List.append_assoc]

#print axioms PvsNP.ScanTableV3.scanTable_step
#print axioms PvsNP.ScanTableV3.scanTable_ctr_succ
#print axioms PvsNP.ScanTableV3.scanTable_reject_full

end ScanTableV3
end PvsNP
