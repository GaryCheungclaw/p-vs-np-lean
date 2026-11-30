/-
# L127 · S2 补锚段**接线**：引擎相 → 一步 `wAnchor` 的复合机

新文件，**不改任何已存在 `.lean`**。零 sorry / 零假定理 / **不假设 S1 帧引理**。

## 本轮做了什么

L115 §7 给了 `wAnchor`（一步在头格写 `mkA`、`stay`），但它是 `TM (Fin 2) Sym6`，
和引擎 `deltaEngine6 : TM (DSt k) Sym6` **状态类型不同**，直接拼不起来。
本文件造**复合机** `ea6`（状态 = `DSt k ⊕ Fin 2`）：

* `inl se` —— 引擎相：与 `deltaEngine6` 逐字同步；
* 引擎到 `haltAccept` 的那一步**不 halt**，而是 `stay` 切到 `inr 0`（带子一字不动）；
* `inr 0` —— 补锚相：写 `mkA`、`stay`，进 `inr 1`（= 接受态）；
* `inr 1` —— 停机（再跑不动）。

## 主定理（S2 的接线结论）

`ea6_run_restore`：若引擎在 `n` 步后落在 `⟨haltAccept, L, f6 none, rest⟩`
（**这是 S1 的交付物，这里写成显式假设，不假设它已证**），则

```
(ea6 U w).run (2 + n) ⟨inl c₀.state, c₀.left, c₀.head, c₀.right⟩ = ⟨inr 1, L, mkA, rest⟩
```

⇒ 步数 = `n + 2`（引擎 `n` 步 + 切相 1 步 + 补锚 1 步），落点：**接受态、头站在补回的锚格上**，
带子 `L.reverse ++ mkA :: rest`（`ea6_run_restore_tape`）。这正是 S3/S8 能接的形状：
头在锚格（下一入口块起点）、状态是接受、左帧 `L` 原样。

## 不需要 S1 的那一半（已完全机检、无条件）

`ea6_image_restore`：把 `n` 取 `7w+3`、`c₀` 取 `f6` 像带（`deltaEngine6_run` 的输入形），
**引擎落点是逐字已知的**，于是整条 S2 在像带上**无条件成立**。⇒ S2 的缺口真的只剩 S1 的帧引理。

## 账

* 复合机只加 2 步（切相 `stay` + 补锚 `stay`），状态数 `k + 2`，字母表不变 ⇒ `K6` 只需 +2。
* 唯一与 S1 的接口：`hpos`（引擎 `n` 步后带子 = `L.reverse ++ f6 none :: rest`、状态 = `haltAccept`）。
  形如 `EngineFrameGen`（L122 §3）在 `g = f6 none` 上的实例——**本文件不证它**。
-/
import PvsNP.UniversalStep6Final
import PvsNP.UniversalStep6

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivAnchorWire

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivStep6Final

/-! ## §1 复合机 `ea6`：引擎相（`inl`）+ 补锚相（`inr`） -/

/-- **引擎 + 补锚**复合机。状态 `DSt k ⊕ Fin 2`：
`inl se` = 引擎相；引擎跑到 `haltAccept` 时切到 `inr 0`；`inr 0` 写 `mkA` 进 `inr 1`（接受）。 -/
def ea6 {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) : TM (DSt k ⊕ Fin 2) Sym6 where
  start := Sum.inl (deltaEngine6 U w).start
  accept := Sum.inr 1
  reject := Sum.inl (deltaEngine6 U w).reject
  blank := (deltaEngine6 U w).blank
  inp := (deltaEngine6 U w).inp
  δ := fun s a =>
    match s with
    | Sum.inl se =>
      if se = (deltaEngine6 U w).accept then (Sum.inr 0, a, Dir.stay)
      else
        let r := (deltaEngine6 U w).δ se a
        (Sum.inl r.1, r.2.1, r.2.2)
    | Sum.inr j => if j = (0 : Fin 2) then (Sum.inr 1, mkA, Dir.stay) else (Sum.inr 1, a, Dir.stay)

/-- 复合机的空白 = 引擎的空白（`move` 在两端补白时逐字一致）。 -/
theorem ea6_blank {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    (ea6 U w).blank = (deltaEngine6 U w).blank := rfl

/-! ## §2 一步引理 -/

/-- 引擎相一步：状态 `inl se`（非接受、非拒绝）时复合机与引擎**逐字同步**。 -/
theorem ea6_step_inl {k w : ℕ} (U : TM (Fin k) (Fin 3))
    {se : DSt k} (hA : se ≠ (deltaEngine6 U w).accept)
    (hR : se ≠ (deltaEngine6 U w).reject)
    (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (ea6 U w).step ⟨Sum.inl se, l, a, r⟩
      = ⟨Sum.inl ((deltaEngine6 U w).step ⟨se, l, a, r⟩).state,
         ((deltaEngine6 U w).step ⟨se, l, a, r⟩).left,
         ((deltaEngine6 U w).step ⟨se, l, a, r⟩).head,
         ((deltaEngine6 U w).step ⟨se, l, a, r⟩).right⟩ := by
  have hnh : ¬ (ea6 U w).halted ⟨Sum.inl se, l, a, r⟩ := by
    show ¬ (Sum.inl se = Sum.inr (1 : Fin 2)
      ∨ Sum.inl se = Sum.inl (deltaEngine6 U w).reject)
    rintro (h | h)
    · cases h
    · exact hR (Sum.inl.inj h)
  have hnhE : ¬ (deltaEngine6 U w).halted ⟨se, l, a, r⟩ := by
    show ¬ (se = (deltaEngine6 U w).accept ∨ se = (deltaEngine6 U w).reject)
    rintro (h | h)
    · exact hA h
    · exact hR h
  obtain ⟨s', a', d, hδ⟩ :
      ∃ s' a' d, (deltaEngine6 U w).δ se a = (s', a', d) := ⟨_, _, _, rfl⟩
  have hdelta : (ea6 U w).δ (Sum.inl se) a = (Sum.inl s', a', d) := by
    simp only [ea6, if_neg hA, hδ]
  rw [TM.step, if_neg hnh, hdelta, TM.step, if_neg hnhE, hδ]
  cases d with
  | stay => simp only [TM.move]
  | left =>
    cases l with
    | nil => simp only [TM.move, ea6_blank U]
    | cons b l' => simp only [TM.move]
  | right =>
    cases r with
    | nil => simp only [TM.move, ea6_blank U]
    | cons b r' => simp only [TM.move]

/-- 切相一步：引擎 `haltAccept` 那格上 `stay`，进补锚相（带子一字不动）。 -/
theorem ea6_step_accept {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (ea6 U w).step ⟨Sum.inl (deltaEngine6 U w).accept, l, a, r⟩
      = ⟨Sum.inr (0 : Fin 2), l, a, r⟩ := by
  have hnh : ¬ (ea6 U w).halted ⟨Sum.inl (deltaEngine6 U w).accept, l, a, r⟩ := by
    show ¬ (Sum.inl (deltaEngine6 U w).accept
        = Sum.inr (1 : Fin 2)
      ∨ Sum.inl (deltaEngine6 U w).accept = Sum.inl (deltaEngine6 U w).reject)
    rintro (h | h)
    · cases h
    · exact absurd (Sum.inl.inj h) (by intro hh; cases hh)
  rw [TM.step, if_neg hnh]
  simp only [ea6, if_pos rfl, TM.move]

/-- 补锚一步：在头格写 `mkA`（`wAnchor` 的复合机版）。 -/
theorem ea6_step_inr0 {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (ea6 U w).step ⟨Sum.inr (0 : Fin 2), l, a, r⟩ = ⟨Sum.inr 1, l, mkA, r⟩ := by
  have hnh : ¬ (ea6 U w).halted ⟨Sum.inr (0 : Fin 2), l, a, r⟩ := by
    show ¬ (Sum.inr (0 : Fin 2) = Sum.inr (1 : Fin 2)
      ∨ Sum.inr (0 : Fin 2) = Sum.inl (deltaEngine6 U w).reject)
    rintro (h | h)
    · exact absurd (Sum.inr.inj h) (by decide)
    · cases h
  rw [TM.step, if_neg hnh]
  simp only [ea6, if_pos rfl, TM.move]

/-- 停机态 `inr 1`（= 接受）是固定点。 -/
theorem ea6_step_inr1 {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (ea6 U w).step ⟨Sum.inr 1, l, a, r⟩ = ⟨Sum.inr 1, l, a, r⟩ := by
  apply TM.step_of_halted
  exact Or.inl rfl

/-- `inr 1` 已达到，停机。 -/
theorem ea6_halted_inr1 {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (ea6 U w).halted ⟨Sum.inr 1, l, a, r⟩ := Or.inl rfl

/-! ## §3 S2 主定理（引擎落点作为**显式假设**，不假设 S1） -/

/-- **★ S2 接线主定理**：若引擎 `n` 步后落在 `⟨haltAccept, L, f6 none, rest⟩`
（显式假设 = S1 帧引理要交的东西），则复合机 `2 + n` 步后落在 `⟨inr 1, L, mkA, rest⟩`
——**接受态、锚补回、其余带子原样**。 -/
theorem ea6_run_restore {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    ∀ (n : ℕ) (c₀ : Cfg (DSt k) Sym6) (L rest : List Sym6),
      (deltaEngine6 U w).run n c₀
          = ⟨(deltaEngine6 U w).accept, L, f6 none, rest⟩ →
      (ea6 U w).run (2 + n) ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩
        = ⟨Sum.inr 1, L, mkA, rest⟩ := by
  intro n
  induction n with
  | zero =>
    rintro c₀ L rest h
    simp only [TM.run] at h
    subst h
    show (ea6 U w).step ((ea6 U w).step
        ⟨Sum.inl (deltaEngine6 U w).accept, L, f6 none, rest⟩) = ⟨Sum.inr 1, L, mkA, rest⟩
    rw [ea6_step_accept, ea6_step_inr0]
  | succ n ih =>
    rintro c₀ L rest h
    simp only [TM.run] at h
    show (ea6 U w).run (2 + n + 1)
        ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩ = ⟨Sum.inr 1, L, mkA, rest⟩
    rw [TM.run]
    by_cases hc : (deltaEngine6 U w).halted c₀
    · -- 引擎已停机：`step c₀ = c₀`，落点就是 `c₀` 本身
      rw [TM.step_of_halted (deltaEngine6 U w) hc] at h
      have hc0 : c₀ = ⟨(deltaEngine6 U w).accept, L, f6 none, rest⟩ := by
        rw [← TM.run_of_halted (deltaEngine6 U w) hc n]; exact h
      subst hc0
      rw [ea6_step_accept, TM.run_add]
      rw [show (ea6 U w).run 2 ⟨Sum.inr (0 : Fin 2), L, f6 none, rest⟩
            = ⟨Sum.inr 1, L, mkA, rest⟩ from by
        show (ea6 U w).step ((ea6 U w).step ⟨Sum.inr (0 : Fin 2), L, f6 none, rest⟩) = _
        rw [ea6_step_inr0, ea6_step_inr1]]
      exact TM.run_of_halted (ea6 U w) (ea6_halted_inr1 U L mkA rest) n
    · -- 引擎未停机：一步逐字同步，IH 直接接
      have hstep : (ea6 U w).step ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩
          = ⟨Sum.inl ((deltaEngine6 U w).step c₀).state,
             ((deltaEngine6 U w).step c₀).left,
             ((deltaEngine6 U w).step c₀).head,
             ((deltaEngine6 U w).step c₀).right⟩ :=
        ea6_step_inl U (fun hh => hc (Or.inl hh)) (fun hh => hc (Or.inr hh))
          c₀.left c₀.head c₀.right
      rw [hstep]
      exact ih ((deltaEngine6 U w).step c₀) L rest h

/-- **带子形**：引擎落点 `L.reverse ++ f6 none :: rest` ⇒ 复合机落点带子 `L.reverse ++ mkA :: rest`。 -/
theorem ea6_run_restore_tape {k w : ℕ} (U : TM (Fin k) (Fin 3)) (n : ℕ)
    (c₀ : Cfg (DSt k) Sym6) (L rest : List Sym6)
    (h : (deltaEngine6 U w).run n c₀ = ⟨(deltaEngine6 U w).accept, L, f6 none, rest⟩) :
    PvsNP.UnivFinS4.tapeOf
        ((ea6 U w).run (2 + n) ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩)
      = L.reverse ++ mkA :: rest := by
  rw [ea6_run_restore U n c₀ L rest h]
  rfl

/-- **落点状态是接受**：`(ea6 U w).run (2+n) …).state = (ea6 U w).accept`。 -/
theorem ea6_run_restore_accept {k w : ℕ} (U : TM (Fin k) (Fin 3)) (n : ℕ)
    (c₀ : Cfg (DSt k) Sym6) (L rest : List Sym6)
    (h : (deltaEngine6 U w).run n c₀ = ⟨(deltaEngine6 U w).accept, L, f6 none, rest⟩) :
    ((ea6 U w).run (2 + n) ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩).state
      = (ea6 U w).accept := by
  rw [ea6_run_restore U n c₀ L rest h]; rfl

/-! ## §4 不需要 S1 的实例：`f6` 像带上 S2 无条件成立

`deltaEngine6_run`（L101，已证）在**像带**上给逐字落点 ⇒ 主定理的假设可**无条件**填上。 -/

/-- **★ 像带实例**：`n = 7w+3`、起点是 `f6` 像带（`deltaEngine6_run` 的输入形），
则复合机 `2 + (7w+3)` 步后落在「接受态 + 锚补回」。**无条件**（不含 S1 假设）。 -/
theorem ea6_image_restore {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    (ea6 U w).run (2 + (7 * w + 3))
        ⟨Sum.inl (DSt.go1 0), pre.map f6, f6 (some true),
          ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post).map f6⟩
      = ⟨Sum.inr 1, ((bitsList w (entryOf U q a)).reverse ++ pre).map f6, mkA, post.map f6⟩ := by
  have hland : (deltaEngine6 U w).run (7 * w + 3)
      (PvsNP.UnivFinS5b.cfgSym f6
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post⟩)
      = ⟨(deltaEngine6 U w).accept, ((bitsList w (entryOf U q a)).reverse ++ pre).map f6,
          f6 none, post.map f6⟩ := by
    rw [deltaEngine6_run U q a d0 he he' hq ha pre post]
    rfl
  have hmain := ea6_run_restore U (7 * w + 3)
      (PvsNP.UnivFinS5b.cfgSym f6
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post⟩)
      (((bitsList w (entryOf U q a)).reverse ++ pre).map f6) (post.map f6) hland
  simpa only [PvsNP.UnivFinS5b.cfgSym] using hmain

/-- 像带实例的带子形：`(bits e').reverse ++ pre` 正序落在左侧，锚回到下一格。 -/
theorem ea6_image_restore_tape {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    PvsNP.UnivFinS4.tapeOf
        ((ea6 U w).run (2 + (7 * w + 3))
          ⟨Sum.inl (DSt.go1 0), pre.map f6, f6 (some true),
            ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post).map f6⟩)
      = (((bitsList w (entryOf U q a)).reverse ++ pre).map f6).reverse ++ mkA :: post.map f6 := by
  rw [ea6_image_restore U q a d0 he he' hq ha pre post]
  rfl

end UnivAnchorWire
end PvsNP

#print axioms PvsNP.UnivAnchorWire.ea6_step_inl
#print axioms PvsNP.UnivAnchorWire.ea6_step_accept
#print axioms PvsNP.UnivAnchorWire.ea6_step_inr0
#print axioms PvsNP.UnivAnchorWire.ea6_run_restore
#print axioms PvsNP.UnivAnchorWire.ea6_run_restore_tape
#print axioms PvsNP.UnivAnchorWire.ea6_image_restore
