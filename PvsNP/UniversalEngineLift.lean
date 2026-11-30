import PvsNP.UniversalStep6
import PvsNP.UniversalStep6Full

/-!
# L83 · `step6` 缺口 (a)：`deltaEngine6` 的锚世界 lift

`deltaEngine6_run`（L68）只在**整条带子都是 `f6` 的像**（`cfgSym f6 c`）时成立。
但整机要跑在布局 `layOf6` 上，那儿有锚（`mkA`/`mkB` 不在 `f6` 的像里）。
`mapTM f6 dec6 _` 沿 `f6` 抬升的机器，其 `run` 引理（`mapTM_run`）也只能从全像带子起步。

本文件给出**反方向**：投影 `proj6 = cfgSym dec6` 与 `run` 交换，**对任意带子**成立——
锚只是被 `dec6` 读成 `none`，对**控制流**完全不可见。做法照抄 L74 的
`copySpan6n_step_proj` / `copySpan6n_run_proj`（那是 `copySpan6n` 版），这里是
`mapTM f6 dec6 _` 通用版，于是 `deltaEngine6` 直接拿到。

## 交付

* **§1** `mapTM_step_proj` / `mapTM_run_proj`（通用 `mapTM` 版，任意字母表、任意带子）。
* **§2** `deltaEngine6_run_proj`：`proj6 ((deltaEngine6 U w).run n c)
  = (deltaEngineTM U w).run n (proj6 c)`，**无任何前提**（不需要 `AllImg6`）；
  以及 `7w+3` 步的特例。
* **§3** 窗口判据（符号级，只看 `.head`，不算下标）：
  引擎 `7w+3` 步内头从不踩在锚上 ⇒ 锚计数 `CntAnch` 守恒。
  这里「状态不写锚」是**定理**而非假设：`mapTM` 的写入恒为 `f6` 的像，
  而 `f6` 的像不含 `mkA`/`mkB`（`f6_ne_mkA`/`f6_ne_mkB`）。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivEngineLift

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS8
open PvsNP.UnivFinS10
open PvsNP.UnivStep6
open PvsNP.UnivStep6Full
open PvsNP.UnivRebase
open PvsNP.UnivDelta

/-! ## §1 通用 `mapTM` 的投影同态

`M₆ = mapTM f g M`：`M₆.δ q a = let r := M.δ q (g a); (r.1, f r.2.1, r.2.2)`。
于是投影 `cfgSym g` 之后，写回值被 `g ∘ f = id` 抹平，状态/方向逐字一致。 -/

/-- `move` 与 `cfgSym` 交换（通用版；`blank` 也沿 `f`）。 -/
theorem cfgSym_move_gen {Q Γ Γ' : Type} (f : Γ → Γ') (M' : TM Q Γ') (M : TM Q Γ)
    (hb : f M.blank = M'.blank) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (dd : Dir) :
    cfgSym f (TM.move (M := M) s l a r dd)
      = TM.move (M := M') s (l.map f) (f a) (r.map f) dd := by
  cases dd with
  | stay => rfl
  | left =>
    cases l with
    | nil => simp only [TM.move, cfgSym, hb, List.map_nil, List.map_cons]
    | cons e l' => simp only [TM.move, cfgSym, List.map_cons]
  | right =>
    cases r with
    | nil => simp only [TM.move, cfgSym, List.map_nil, List.map_cons, hb]
    | cons e r' => simp only [TM.move, cfgSym, List.map_cons]

/-- **★ 投影下逐步同值（对任意带子，无需全像）**：
`cfgSym g ((PvsNP.UnivFinS6.mapTM f g M).step c) = M.step (cfgSym g c)`，只要 `g ∘ f = id`。 -/
theorem mapTM_step_proj {Q Γ Γ' : Type} [DecidableEq Q]
    (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) (hg : ∀ x, g (f x) = x)
    (c : Cfg Q Γ') :
    cfgSym g ((PvsNP.UnivFinS6.mapTM f g M).step c) = M.step (cfgSym g c) := by
  obtain ⟨st, l, a, r⟩ := c
  show cfgSym g ((PvsNP.UnivFinS6.mapTM f g M).step ⟨st, l, a, r⟩)
      = M.step ⟨st, l.map g, g a, r.map g⟩
  by_cases h : (PvsNP.UnivFinS6.mapTM f g M).halted ⟨st, l, a, r⟩
  · rw [TM.step_of_halted _ h]
    have h2 : M.halted ⟨st, l.map g, g a, r.map g⟩ := by
      unfold TM.halted at h ⊢
      exact h
    rw [TM.step_of_halted _ h2]
    rfl
  · have h2 : ¬ M.halted ⟨st, l.map g, g a, r.map g⟩ := by
      intro hh
      apply h
      unfold TM.halted at hh ⊢
      exact hh
    cases hδ : (PvsNP.UnivFinS6.mapTM f g M).δ st a with
    | mk s' p =>
      obtain ⟨a', dd⟩ := p
      cases hε : M.δ st (g a) with
      | mk s'' p2 =>
        obtain ⟨a'', dd2⟩ := p2
        have hδ' : (PvsNP.UnivFinS6.mapTM f g M).δ st a = (s'', f a'', dd2) := by
          show (let rr := M.δ st (g a); (rr.1, f rr.2.1, rr.2.2)) = (s'', f a'', dd2)
          rw [hε]
        have hh : (s', a', dd) = (s'', f a'', dd2) := by
          rw [← hδ, hδ']
        have key : s' = s'' ∧ a' = f a'' ∧ dd = dd2 := by
          simpa only [Prod.mk.injEq] using hh
        obtain ⟨e1, e2, e3⟩ := key
        have ha' : g a' = a'' := by rw [e2, hg]
        have h1 : (PvsNP.UnivFinS6.mapTM f g M).step ⟨st, l, a, r⟩
            = TM.move (M := PvsNP.UnivFinS6.mapTM f g M) s' l a' r dd := by
          rw [TM.step, if_neg h, hδ]
        have h1' : M.step ⟨st, l.map g, g a, r.map g⟩
            = TM.move (M := M) s'' (l.map g) a'' (r.map g) dd2 := by
          rw [TM.step, if_neg h2, hε]
        rw [h1, h1']
        have hb : g (PvsNP.UnivFinS6.mapTM f g M).blank = M.blank := hg M.blank
        rw [cfgSym_move_gen (f := g) (M' := M) (M := PvsNP.UnivFinS6.mapTM f g M) hb s' l a' r dd,
          e1, ha', e3]

/-- **★ 投影下 `run` 同值（对任意带子、任意步数）**。 -/
theorem mapTM_run_proj {Q Γ Γ' : Type} [DecidableEq Q]
    (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) (hg : ∀ x, g (f x) = x)
    (n : ℕ) (c : Cfg Q Γ') :
    cfgSym g ((PvsNP.UnivFinS6.mapTM f g M).run n c) = M.run n (cfgSym g c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show cfgSym g ((PvsNP.UnivFinS6.mapTM f g M).run n ((PvsNP.UnivFinS6.mapTM f g M).step c))
      = M.run n (M.step (cfgSym g c))
    rw [ih ((PvsNP.UnivFinS6.mapTM f g M).step c), mapTM_step_proj f g M hg c]

/-! ## §2 `deltaEngine6` 的 lift

`deltaEngine6 = mapTM f6 dec6 deltaEngineTM`，`proj6 = cfgSym dec6`。
把 §1 直接落到 `f6`/`dec6`（`dec6_f6 : dec6 ∘ f6 = id`）。
**注意：这一步不需要 `AllImg6`，也不需要任何窗口判据** —— 锚只是被投影掉。 -/

/-- ★ **δ 引擎（六符号）在投影下 `run` 同值**：对任意带子、任意步数。
锚（`mkA`/`mkB`）对引擎的控制流不可见：它们经 `dec6` 都读成 `none`。 -/
theorem deltaEngine6_run_proj {k w : ℕ} (U : TM (Fin k) (Fin 3)) (n : ℕ)
    (c : Cfg (UnivDelta.DSt k) Sym6) :
    proj6 ((deltaEngine6 U w).run n c)
      = (UnivDelta.deltaEngineTM U w).run n (proj6 c) :=
  mapTM_run_proj f6 dec6 (UnivDelta.deltaEngineTM U w) dec6_f6 n c

/-- 特例：`n = 7w+3`（引擎的闭式步数）。 -/
theorem deltaEngine6_run_proj_seven {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (c : Cfg (UnivDelta.DSt k) Sym6) :
    proj6 ((deltaEngine6 U w).run (7 * w + 3) c)
      = (UnivDelta.deltaEngineTM U w).run (7 * w + 3) (proj6 c) :=
  deltaEngine6_run_proj U (7 * w + 3) c

/-! ## §3 窗口判据：头不进锚 ⇒ 锚计数守恒（符号级，不算下标）

引擎 `deltaEngine6` 的写入**恒为 `f6` 的像**（`mapTM` 的定义，`rfl`），而 `f6` 的像不含
`mkA`/`mkB`。所以「状态不写锚」**不是假设、是定理**；唯一需要的外部前提是
「执行期间头从不踩在锚上」——一个只读 `.head` 的符号级条件（`CntA_run_eq` 那套）。 -/

/-- 带子上「是锚（`mkA` 或 `mkB`）」的个数。 -/
def cntAnch : List Sym6 → ℕ
  | [] => 0
  | x :: xs => (if x = mkA ∨ x = mkB then 1 else 0) + cntAnch xs

theorem cntAnch_nil : cntAnch [] = 0 := rfl

theorem cntAnch_cons (x : Sym6) (xs : List Sym6) :
    cntAnch (x :: xs) = (if x = mkA ∨ x = mkB then 1 else 0) + cntAnch xs := rfl

theorem cntAnch_append (A B : List Sym6) : cntAnch (A ++ B) = cntAnch A + cntAnch B := by
  induction A with
  | nil => simp [cntAnch]
  | cons x xs ih =>
    rw [List.cons_append, cntAnch_cons, cntAnch_cons, ih]
    omega

theorem cntAnch_single (x : Sym6) :
    cntAnch [x] = (if x = mkA ∨ x = mkB then 1 else 0) := by
  rw [cntAnch_cons, cntAnch_nil, Nat.add_zero]

/-- 同位置换：两个符号「同为锚或同不为锚」⇒ 计数不变。 -/
theorem cntAnch_eq_of_iff (X : List Sym6) (a a' : Sym6) (r : List Sym6)
    (h : (a' = mkA ∨ a' = mkB) ↔ (a = mkA ∨ a = mkB)) :
    cntAnch (X ++ a' :: r) = cntAnch (X ++ a :: r) := by
  rw [cntAnch_append, cntAnch_append, cntAnch_cons, cntAnch_cons]
  congr 1
  by_cases ha : a = mkA ∨ a = mkB
  · rw [if_pos ha, if_pos (h.mpr ha)]
  · rw [if_neg ha, if_neg (fun hh => ha (h.mp hh))]

/-- `move` 后摊平带子的锚数（`M.blank` 非锚）。 -/
theorem cntAnch_tapeOf_move {Q : Type} (M : TM Q Sym6) (hbA : M.blank ≠ mkA)
    (hbB : M.blank ≠ mkB) (s : Q) (l : List Sym6) (a : Sym6) (r : List Sym6) (dd : Dir) :
    cntAnch (PvsNP.UnivFinS4.tapeOf (TM.move (M := M) s l a r dd))
      = cntAnch (l.reverse ++ a :: r) := by
  cases dd with
  | stay => rfl
  | left =>
    cases l with
    | nil =>
      show cntAnch (M.blank :: (a :: r)) = cntAnch (a :: r)
      rw [cntAnch_cons, if_neg (by
        intro h
        rcases h with h | h
        · exact hbA h
        · exact hbB h), Nat.zero_add]
    | cons e l' =>
      simp only [TM.move, PvsNP.UnivFinS4.tapeOf, List.reverse_cons, List.singleton_append,
        List.append_assoc]
  | right =>
    cases r with
    | nil =>
      simp [TM.move, PvsNP.UnivFinS4.tapeOf, List.reverse_cons, cntAnch_append, cntAnch_single,
        cntAnch_cons, hbA, hbB, List.append_assoc]
    | cons e r' =>
      simp only [TM.move, PvsNP.UnivFinS4.tapeOf, List.reverse_cons, List.singleton_append,
        List.append_assoc]

/-- 配置摊平后锚的个数。 -/
def CntAnch {Q : Type} (c : Cfg Q Sym6) : ℕ := cntAnch (PvsNP.UnivFinS4.tapeOf c)

/-- **★ 一步的锚计数守恒**：空白非锚、写入非锚、且头当下不在锚上 ⇒ 锚数不变。 -/
theorem CntAnch_step_eq {Q : Type} [DecidableEq Q] (M : TM Q Sym6)
    (hbA : M.blank ≠ mkA) (hbB : M.blank ≠ mkB)
    (hwA : ∀ q a, (M.δ q a).2.1 ≠ mkA) (hwB : ∀ q a, (M.δ q a).2.1 ≠ mkB)
    (c : Cfg Q Sym6) (hA : c.head ≠ mkA) (hB : c.head ≠ mkB) :
    CntAnch (M.step c) = CntAnch c := by
  obtain ⟨st, l, a, r⟩ := c
  by_cases h : M.halted ⟨st, l, a, r⟩
  · rw [TM.step_of_halted _ h]
  · cases hδ : M.δ st a with
    | mk s' p =>
      obtain ⟨a', dd⟩ := p
      have hstep : M.step ⟨st, l, a, r⟩ = TM.move (M := M) s' l a' r dd := by
        rw [TM.step, if_neg h, hδ]
      have ha' : a' = (M.δ st a).2.1 := by rw [hδ]
      rw [hstep]
      simp only [CntAnch]
      rw [cntAnch_tapeOf_move M hbA hbB s' l a' r dd]
      show cntAnch (l.reverse ++ a' :: r) = cntAnch (l.reverse ++ a :: r)
      exact cntAnch_eq_of_iff l.reverse a a' r (by
        constructor
        · intro h1
          rcases h1 with h1 | h1
          · rw [ha'] at h1; exact absurd h1 (hwA st a)
          · rw [ha'] at h1; exact absurd h1 (hwB st a)
        · intro h1
          rcases h1 with h1 | h1
          · exact absurd h1 hA
          · exact absurd h1 hB)

/-- **★ `run` 层锚计数守恒**：`n` 步内头从不踩在锚上 ⇒ 锚数不变。
判据只看 `(run i c).head`，没有任何列表下标簿记。 -/
theorem CntAnch_run_eq {Q : Type} [DecidableEq Q] (M : TM Q Sym6)
    (hbA : M.blank ≠ mkA) (hbB : M.blank ≠ mkB)
    (hwA : ∀ q a, (M.δ q a).2.1 ≠ mkA) (hwB : ∀ q a, (M.δ q a).2.1 ≠ mkB)
    (n : ℕ) (c : Cfg Q Sym6)
    (h : ∀ i < n, (M.run i c).head ≠ mkA ∧ (M.run i c).head ≠ mkB) :
    CntAnch (M.run n c) = CntAnch c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show CntAnch (M.run n (M.step c)) = CntAnch c
    have h0 := h 0 (Nat.succ_pos n)
    have htail : ∀ i < n,
        (M.run i (M.step c)).head ≠ mkA ∧ (M.run i (M.step c)).head ≠ mkB := by
      intro i hi
      have hr : M.run i (M.step c) = M.run (i + 1) c := rfl
      rw [hr]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    rw [ih (M.step c) htail,
      CntAnch_step_eq M hbA hbB hwA hwB c h0.1 h0.2]

/-! ### 落到 `deltaEngine6` -/

/-- `deltaEngine6` 的空白 = `f6 none`。 -/
theorem deltaEngine6_blank_eq {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    (deltaEngine6 U w).blank = f6 none := rfl

theorem deltaEngine6_blank_ne_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    (deltaEngine6 U w).blank ≠ mkA := by
  rw [deltaEngine6_blank_eq]
  exact f6_ne_mkA none

theorem deltaEngine6_blank_ne_mkB {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    (deltaEngine6 U w).blank ≠ mkB := by
  rw [deltaEngine6_blank_eq]
  exact f6_ne_mkB none

/-- `deltaEngine6` 的写回值恒为 `f6` 的像（故永不是锚）。 -/
theorem deltaEngine6_delta_snd {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : UnivDelta.DSt k) (a : Sym6) :
    ((deltaEngine6 U w).δ q a).2.1
      = f6 ((UnivDelta.deltaEngineTM U w).δ q (dec6 a)).2.1 := rfl

theorem deltaEngine6_delta_ne_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : UnivDelta.DSt k) (a : Sym6) :
    ((deltaEngine6 U w).δ q a).2.1 ≠ mkA := by
  rw [deltaEngine6_delta_snd]
  exact f6_ne_mkA _

theorem deltaEngine6_delta_ne_mkB {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : UnivDelta.DSt k) (a : Sym6) :
    ((deltaEngine6 U w).δ q a).2.1 ≠ mkB := by
  rw [deltaEngine6_delta_snd]
  exact f6_ne_mkB _

/-- ★ **`deltaEngine6` 的窗口判据（`7w+3` 步）**：
若整段执行期间头从不踩在锚上，则锚计数守恒。这是 §2 的投影同态能安全搬运到锚世界的条件。 -/
theorem deltaEngine6_CntAnch_run_eq {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (c : Cfg (UnivDelta.DSt k) Sym6)
    (h : ∀ i < 7 * w + 3,
        ((deltaEngine6 U w).run i c).head ≠ mkA ∧ ((deltaEngine6 U w).run i c).head ≠ mkB) :
    CntAnch ((deltaEngine6 U w).run (7 * w + 3) c) = CntAnch c :=
  CntAnch_run_eq (deltaEngine6 U w) (deltaEngine6_blank_ne_mkA U)
    (deltaEngine6_blank_ne_mkB U) (fun q a => deltaEngine6_delta_ne_mkA U q a)
    (fun q a => deltaEngine6_delta_ne_mkB U q a) (7 * w + 3) c h

end UnivEngineLift
end PvsNP
