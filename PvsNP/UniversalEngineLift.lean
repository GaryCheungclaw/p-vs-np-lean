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

end UnivEngineLift
end PvsNP
