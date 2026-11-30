/-
# L148 · `step6` 三支的「沿途不停机」实体（回锚 / 引擎相 / 三段复合胶水）

**纯计数 + 计数式归纳，零 sorry / 零假定理，不改任何已存在 `.lean`。**

## 本文件交付

* **§1 回锚（`wAnchor`，1 步）**：`wAnchor_no_halt` —— 起点态 `0` 非终止态 ⇒ 跑前不停。
  这是 `wire_no_halt` 需要的第 3 段义务（`m = 1`）。
* **§2 三段复合的胶水**：`wire_no_halt` —— 给三段各自的「本段不停」（`hnh1`/`hnh2`）
  + 各段落点，复合机 `wire M w` 在 `k+1+m+1+1` 步内**全程不停**。
  证明走 `TM.not_halted_run_le`：取倒数一步（`k+1+m+1`，态 = `inr wAnchor.start`，非终止）。
  由此 `RightNoHalt` / `LeftNoHalt` **化归**为「移位不停 + 重编码不停」两条（§2.3–§2.4）。
* **§3 引擎相（`deltaEngine6`，`7w+3` 步）**：`deltaEngineTM` 第 `7w+2` 步态 = `wr q a (3w)`
  （由 `deltaEngine_run_any_pen` 再走 1 步），故 `j ≤ 7w+2` 全程不停；补上第 `7w+3` 步的
  `haltAccept`（≠ `haltReject`），得 `ea6` 前半段 `j < 7w+3` 不停；再走 1 步进 `inr 0`。
  ⇒ **`StayNoHalt` 的像带实例**（`stay_no_halt_image`，无假设）。

## 诚实缺口（L148 判定）

* **移位（`2|bs|+4`）** 与 **重编码（`12w+4`）** 两条：本文件**未证**（见 §4 收尾说明）。
  它们同样只需「倒数一步状态」——移位末步落 `⟨8⟩`（本机接受态，故须取 `2|bs|+3` 的态），
  重编码末步 `(0,11) → (0,9)`（取 `12w+3` 的态）。两条都要**照抄各段 `_run` 的相位链**
  截去最后一拍；本轮未完成。
* L144 的三条 `Prop` 作为**全称**命题是**假**的：`StayNoHalt` 对任意 `c₀` 取
  `c₀.state = (deltaEngine6 U w).reject` 时 `j = 0` 就停机；`RightNoHalt/LeftNoHalt`
  对 `m > 12w+4` 也不成立（重编码早停 ⇒ 复合机提前进 `wAnchor` 接受态）。
  本文件交的是**带正确前提/具体起点**的版本。
-/

import PvsNP.UniversalStep6Budget
import PvsNP.UniversalEngineFrameGen

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP
namespace UnivStep6Halt

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivDelta
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivStep6Final
open PvsNP.UnivAnchorWire
open PvsNP.UnivStep6RightWire
open PvsNP.UnivStep6LeftWire
open PvsNP.UnivSymRecode
open PvsNP.UnivShiftAsym
open PvsNP.UnivShiftSameFrame
open PvsNP.TM

/-! ## §0 小工具：停机性只看状态 -/

/-- `halted` 只依赖状态 ⇒ 状态相等则停机性相同。 -/
theorem halted_of_state_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c c' : Cfg Q Γ}
    (h : c.state = c'.state) : (M.halted c ↔ M.halted c') := by
  simp [TM.halted, h]

/-- **`seq` 半边同步**：内层 `X` 前 `n` 步不停 ⇒ 复合机前 `n` 步态 = `inl (X 的态)`。 -/
theorem seq_run_inl_sync {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (X : TM Q₁ Γ) (P : TM Q₂ Γ) (c : Cfg Q₁ Γ) (n : ℕ)
    (h : ∀ i, i < n → ¬ X.halted (X.run i c)) :
    ∀ j, j ≤ n →
      (X.seq P).run j ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (X.run j c).state, (X.run j c).left, (X.run j c).head, (X.run j c).right⟩ := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [TM.run_succ (M := X.seq P) i, ih (by omega)]
    have hi' := h i (by omega)
    rw [TM.halted] at hi'
    rw [seq_step_inl X P (fun hh => hi' (Or.inl hh)) (fun hh => hi' (Or.inr hh))]
    rw [TM.run_succ (M := X) i]

/-! ## §1 回锚：`wAnchor` 起点非终止 ⇒ 一拍之内不停 -/

/-- `wAnchor` 的起点态 `0` 不是终止态（`accept = reject = 1`）。 -/
theorem wAnchor_not_halted (l : List Sym6) (a : Sym6) (r : List Sym6) :
    ¬ wAnchor.halted ⟨(0 : Fin 2), l, a, r⟩ := by
  rw [TM.halted]
  simp [wAnchor]

/-- **★ 回锚段（1 步）沿途不停**：`∀ j < 1` 都不停机。 -/
theorem wAnchor_no_halt (l : List Sym6) (a : Sym6) (r : List Sym6) :
    ∀ j, j < 1 → ¬ wAnchor.halted (wAnchor.run j ⟨(0 : Fin 2), l, a, r⟩) := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  change ¬ wAnchor.halted ⟨(0 : Fin 2), l, a, r⟩
  exact wAnchor_not_halted l a r

/-- `wAnchor.start = 0`（定义即 `rfl`）。 -/
theorem wAnchor_start_eq : wAnchor.start = (0 : Fin 2) := rfl

/-! ## §2 三段复合（`wire M w`）的沿途不停机 -/

/-- **★ 三段复合沿途不停机**。给：移位段 `k` 步落 `c1`（`M.accept`）且前 `k` 步不停、
重编码段 `m` 步落 `c2`（`symRecode` 接受态）且前 `m` 步不停 ⇒ 复合机
`wire M w = (M.seq (symRecode w)).seq wAnchor` 在 `k+1+m+1+1` 步内**全程不停**。

证明：唯一可能停机的时刻是最后的 `Sum.inr wAnchor.accept`；取倒数一步
（第 `k+1+m+1` 步，态 `Sum.inr wAnchor.start ≠ accept`）用 `TM.not_halted_run_le` 倒推。 -/
theorem wire_no_halt (M : TM (Fin 10) Sym6) (w : ℕ) {k m : ℕ}
    {c0 c1 : Cfg (Fin 10) Sym6} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hblM : M.blank = z0)
    (hshift : M.run k c0 = c1)
    (hnh1 : ∀ j, j < k → ¬ M.halted (M.run j c0))
    (hacc1 : c1.state = M.accept)
    (hrec : (symRecode w).run m
        ⟨(symRecode w).start, c1.left, c1.head, c1.right⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted
        ((symRecode w).run i ⟨(symRecode w).start, c1.left, c1.head, c1.right⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    ∀ j, j < k + 1 + m + 1 + 1 →
      ¬ (wire M w).halted
        ((wire M w).run j ⟨Sum.inl (Sum.inl c0.state), c0.left, c0.head, c0.right⟩) := by
  have hbl1 : M.blank = (symRecode w).blank := by rw [hblM, symRecode_blank_z0]
  have hacc1' : (M.run k c0).state = M.accept := by rw [hshift]; exact hacc1
  -- 前两段落点
  have h1st : (M.seq (symRecode w)).run (k + 1 + m)
      ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩
      = ⟨Sum.inr c2.state, c2.left, c2.head, c2.right⟩ := by
    have h := seq_run_append_cfg_free M (symRecode w) hbl1 c0 k m hnh1 hacc1'
    rw [hshift] at h
    rw [hrec] at h
    exact h
  -- 倒数一步：第 `k+1+m+1` 步落在 `inr wAnchor.start`
  -- 内层复合（移位 + 重编码）前 `k+1+m` 步不停
  have h2' : ∀ i, i < m → ¬ (symRecode w).halted
      ((symRecode w).run i ⟨(symRecode w).start,
        (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩) := by
    intro i hi
    rw [hshift]
    exact hnh2 i hi
  have hX : ∀ i, i < k + 1 + m → ¬ (M.seq (symRecode w)).halted
      ((M.seq (symRecode w)).run i ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩) :=
    seq_no_halt_phases M (symRecode w) hbl1 c0 k m hnh1 hacc1' h2'
  have hpen : (wire M w).run (k + 1 + m + 1)
      ⟨Sum.inl (Sum.inl c0.state), c0.left, c0.head, c0.right⟩
      = ⟨Sum.inr wAnchor.start, c2.left, c2.head, c2.right⟩ := by
    show ((M.seq (symRecode w)).seq wAnchor).run (k + 1 + m + 1)
        ⟨Sum.inl (Sum.inl c0.state), c0.left, c0.head, c0.right⟩ = _
    rw [TM.run_succ (M := (M.seq (symRecode w)).seq wAnchor) (k + 1 + m),
      seq_run_inl_sync (M.seq (symRecode w)) wAnchor _ (k + 1 + m) hX (k + 1 + m) (le_refl _),
      h1st, hacc2]
    exact seq_step_accept (M := M.seq (symRecode w)) (N := wAnchor) c2.left c2.head c2.right
  -- 倒数一步不停机
  have hnh : ¬ (wire M w).halted ((wire M w).run (k + 1 + m + 1)
      ⟨Sum.inl (Sum.inl c0.state), c0.left, c0.head, c0.right⟩) := by
    rw [hpen]
    show ¬ (Sum.inr wAnchor.start = (Sum.inr (1 : Fin 2) : (Fin 10 ⊕ (ℕ × ℕ)) ⊕ Fin 2)
      ∨ Sum.inr wAnchor.start = Sum.inr wAnchor.reject)
    rintro (h | h)
    · exact absurd (Sum.inr.inj h) (by simp [wAnchor])
    · exact absurd (Sum.inr.inj h) (by simp [wAnchor])
  intro j hj
  exact fun hh => TM.not_halted_run_le (wire M w) (k := k + 1 + m + 1) (by omega) hnh hh

/-! ### §2.1 右支化归 -/

/-- **右支`RightNoHalt` 化归**：只需移位段不停 + 重编码段不停。 -/
theorem right_no_halt_of (w : ℕ) (m : ℕ) (b : Sym6) (bs rest p0 : List Sym6)
    {c2 : Cfg (ℕ × ℕ) Sym6}
    (hshift : (shiftRightSameFrame).run (2 * bs.length + 4)
        ⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩
      = ⟨⟨8, by omega⟩, (bs ++ [z0]).tailD [] ++ (mkA :: rest),
          (bs ++ [z0]).headD z0, mkB :: p0⟩)
    (hnh1 : ∀ j, j < 2 * bs.length + 4 → ¬ (shiftRightSameFrame).halted
      ((shiftRightSameFrame).run j ⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩))
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    UnivStep6Budget.RightNoHalt w m b bs rest p0 := by
  intro j hj
  exact wire_no_halt shiftRightSameFrame w shiftRF_blank hshift hnh1
    (by rw [shiftRF_accept]) hrec hnh2 hacc2 j hj

/-! ### §2.2 左支化归 -/

/-- **左支`LeftNoHalt` 化归**：只需左移段不停 + 重编码段不停。 -/
theorem left_no_halt_of (w : ℕ) (m : ℕ) (b : Sym6) (bs rest p0 : List Sym6)
    {c2 : Cfg (ℕ × ℕ) Sym6}
    (hshift : (asymShift).run (2 * bs.length + 4)
        ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩
      = ⟨⟨8, by omega⟩, mkA :: p0,
          (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩)
    (hnh1 : ∀ j, j < 2 * bs.length + 4 → ¬ (asymShift).halted
      ((asymShift).run j ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩))
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    UnivStep6Budget.LeftNoHalt w m b bs rest p0 := by
  intro j hj
  exact wire_no_halt asymShift w asymShift_blank hshift hnh1
    (by rw [asymShift_accept]) hrec hnh2 hacc2 j hj

/-! ## §3 引擎相（`deltaEngineTM` / `deltaEngine6` / `ea6`） -/

/-- 引擎在 `wr` 相永不停机（`wr` 既非 `haltAccept` 也非 `haltReject`）。 -/
theorem deltaEngineTM_wr_not_halted {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (t : ℕ) (l : List (Option Bool)) (g : Option Bool) (r : List (Option Bool)) :
    ¬ (deltaEngineTM U w).halted ⟨DSt.wr q a t, l, g, r⟩ := by
  rw [TM.halted]
  simp [UnivDelta.deltaEngineTM]

/-- 引擎相入口格局（`deltaEngine_run` / `deltaEngine_run_any_pen` 的输入形）。 -/
def engStart {k : ℕ} (w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (pre post : List (Option Bool)) (b : Option Bool) : Cfg (DSt k) (Option Bool) :=
  ⟨DSt.go1 0, pre, some true,
    (UnivDelta.bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ b :: post⟩

/-- `engStart` 写成显式格局（`rfl`，喂 `deltaEngine_run_*` 用）。 -/
theorem engStart_eq {k : ℕ} (w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (pre post : List (Option Bool)) (b : Option Bool) :
    engStart w U q a d0 pre post b
      = (⟨DSt.go1 0, pre, some true,
          (UnivDelta.bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ b :: post⟩
          : Cfg (DSt k) (Option Bool)) := rfl

/-- **引擎第 `7w+2` 步的态 = `wr q a (3w)`**（`7w+1` 的 `pen` 再走一拍 `step_wr_go`）。 -/
theorem deltaEngineTM_state_seven_two {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (a : Fin 3) (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) (b : Option Bool) :
    ((deltaEngineTM U w).run (7 * w + 2) (engStart w U q a d0 pre post b)).state
      = DSt.wr q a (3 * w) := by
  rw [show 7 * w + 2 = (7 * w + 1) + 1 from rfl,
    TM.run_succ (M := deltaEngineTM U w) (7 * w + 1), engStart_eq,
    PvsNP.UnivEngineFrameGen.deltaEngine_run_any_pen U q a d0 he he' hq ha pre post b,
    PvsNP.UnivDelta.step_wr_go U q a (t := 3 * w - 1) (by omega)]
  show DSt.wr q a (3 * w - 1 + 1) = DSt.wr q a (3 * w)
  rw [show 3 * w - 1 + 1 = 3 * w from by omega]

/-- **★ 引擎相沿途不停（`deltaEngineTM`）**：`j ≤ 7w+2` 全程不停。 -/
theorem deltaEngineTM_no_halt_image {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (a : Fin 3) (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) (b : Option Bool) :
    ∀ j, j ≤ 7 * w + 2 →
      ¬ (deltaEngineTM U w).halted ((deltaEngineTM U w).run j (engStart w U q a d0 pre post b)) := by
  have hst := deltaEngineTM_state_seven_two U q a d0 he he' hq ha pre post b
  have hnh : ¬ (deltaEngineTM U w).halted
      ((deltaEngineTM U w).run (7 * w + 2) (engStart w U q a d0 pre post b)) := by
    rw [TM.halted, hst]
    simp [UnivDelta.deltaEngineTM]
  intro j hj
  exact fun hh => TM.not_halted_run_le (deltaEngineTM U w) (k := 7 * w + 2) hj hnh hh

/-- `deltaEngine6` 在 `f6` 像上的轨迹 = 引擎轨迹的 `f6` 像（`mapTM_run`）。 -/
theorem deltaEngine6_run_image {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (c : Cfg (DSt k) (Option Bool)) (j : ℕ) :
    (deltaEngine6 U w).run j (cfgSym f6 c)
      = cfgSym f6 ((UnivDelta.deltaEngineTM U w).run j c) := by
  unfold deltaEngine6
  exact (PvsNP.UnivFinS6.mapTM_run f6 dec6 (UnivDelta.deltaEngineTM U w) dec6_f6 j c).symm

/-- `deltaEngine6` 与 `f6` 像上停机性一致（状态类型未变，`accept`/`reject` 同一项）。 -/
theorem deltaEngine6_halted_cfgSym {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (c : Cfg (DSt k) (Option Bool)) :
    (deltaEngine6 U w).halted (cfgSym f6 c) ↔ (UnivDelta.deltaEngineTM U w).halted c :=
  Iff.rfl

/-- **★ 引擎相沿途不停（`deltaEngine6`，像带起点）**：`j ≤ 7w+2` 全程不停。 -/
theorem deltaEngine6_no_halt_image {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (a : Fin 3) (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) (b : Option Bool) :
    ∀ j, j ≤ 7 * w + 2 →
      ¬ (deltaEngine6 U w).halted
        ((deltaEngine6 U w).run j (cfgSym f6 (engStart w U q a d0 pre post b))) := by
  intro j hj
  rw [deltaEngine6_run_image U (engStart w U q a d0 pre post b) j]
  intro hh
  exact deltaEngineTM_no_halt_image U q a d0 he he' hq ha pre post b j hj
    ((deltaEngine6_halted_cfgSym U _).mp hh)

/-- 引擎 `7w+3` 步的落点（`deltaEngine_run`，六符号像；输入右尾 `none :: post`）。 -/
theorem deltaEngine6_run_seven_three {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (a : Fin 3) (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    (deltaEngine6 U w).run (7 * w + 3)
        (cfgSym f6 (engStart w U q a d0 pre post (none : Option Bool)))
      = cfgSym f6 ⟨DSt.haltAccept,
          ((UnivDelta.bitsList w (entryOf U q a)).reverse ++ pre),
          (none : Option Bool), post⟩ :=
  deltaEngine6_run U q a d0 he he' hq ha pre post

/-- 引擎 `7w+3` 步后的态 = `haltAccept`。 -/
theorem deltaEngine6_state_seven_three {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (a : Fin 3) (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    ((deltaEngine6 U w).run (7 * w + 3)
        (cfgSym f6 (engStart w U q a d0 pre post (none : Option Bool)))).state
      = DSt.haltAccept := by
  rw [deltaEngine6_run_seven_three U q a d0 he he' hq ha pre post]
  rfl

/-- **`ea6` 引擎相与 `deltaEngine6` 逐字同步**（前 `n` 步引擎不停 ⇒ 前 `n` 步同步）。 -/
theorem ea6_sync {k w : ℕ} (U : TM (Fin k) (Fin 3)) (c₀ : Cfg (DSt k) Sym6) (n : ℕ)
    (hnh : ∀ i, i < n → ¬ (deltaEngine6 U w).halted ((deltaEngine6 U w).run i c₀)) :
    ∀ j, j ≤ n →
      (ea6 U w).run j ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩
        = ⟨Sum.inl ((deltaEngine6 U w).run j c₀).state,
            ((deltaEngine6 U w).run j c₀).left,
            ((deltaEngine6 U w).run j c₀).head,
            ((deltaEngine6 U w).run j c₀).right⟩ := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [TM.run_succ (M := ea6 U w) i, ih (by omega)]
    have hnh_i : ¬ (deltaEngine6 U w).halted ((deltaEngine6 U w).run i c₀) := hnh i (by omega)
    rw [TM.halted] at hnh_i
    rw [ea6_step_inl U (fun h => hnh_i (Or.inl h)) (fun h => hnh_i (Or.inr h))]
    rw [TM.run_succ (M := deltaEngine6 U w) i]

/-- **★ 引擎相：`ea6` 在像带起点上 `7w+3+2` 步全程不停（`StayNoHalt` 的实例，无条件）**。 -/
theorem stay_no_halt_image {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    UnivStep6Budget.StayNoHalt U w
      (cfgSym f6 (engStart w U q a d0 pre post (none : Option Bool))) := by
  set c₀ : Cfg (DSt k) Sym6 := cfgSym f6 (engStart w U q a d0 pre post (none : Option Bool))
    with hc₀
  have hnh6 : ∀ i, i < 7 * w + 3 →
      ¬ (deltaEngine6 U w).halted ((deltaEngine6 U w).run i c₀) := by
    intro i hi
    exact deltaEngine6_no_halt_image U q a d0 he he' hq ha pre post _ i (by omega)
  have hsync := ea6_sync U c₀ (7 * w + 3) hnh6
  have hstate73 : ((deltaEngine6 U w).run (7 * w + 3) c₀).state = DSt.haltAccept :=
    deltaEngine6_state_seven_three U q a d0 he he' hq ha pre post
  -- 引擎前 `7w+3` 步态 ≠ `haltReject`
  have hrej : ∀ j, j ≤ 7 * w + 3 →
      ((deltaEngine6 U w).run j c₀).state ≠ (deltaEngine6 U w).reject := by
    intro j hj
    by_cases hj2 : j ≤ 7 * w + 2
    · intro h
      exact hnh6 j (by omega) (by rw [TM.halted]; exact Or.inr h)
    · have hj3 : j = 7 * w + 3 := by omega
      rw [hj3, hstate73]
      exact fun h => nomatch (show DSt.haltAccept = DSt.haltReject from h)
  intro j hj
  by_cases hj3 : j ≤ 7 * w + 3
  · -- 引擎相内：态 = `inl (引擎态)`
    rw [hsync j hj3]
    rw [TM.halted]
    rintro (h | h)
    · exact Sum.inl_ne_inr h
    · exact hrej j hj3 (Sum.inl.inj h)
  · -- 第 `7w+4` 步：切相进 `inr 0`
    have hj4 : j = 7 * w + 4 := by omega
    rw [hj4]
    rw [show 7 * w + 4 = (7 * w + 3) + 1 from rfl, TM.run_succ (M := ea6 U w) (7 * w + 3),
      hsync (7 * w + 3) (by omega), hstate73,
      ← show (deltaEngine6 U w).accept = DSt.haltAccept from rfl, ea6_step_accept]
    rw [TM.halted]
    rintro (h | h)
    · exact absurd (Sum.inr.inj h) (by simp)
    · exact Sum.inr_ne_inl h

/-! ## §4 重编码段（`symRecode`，`12w+4` 步）：倒数一步状态 = `(0, 11)` -/

/-- 重编码的入口格局（`symRecode_run` 的输入形）。 -/
def symStart (w : ℕ) (e : Ent) (a : Sym6) (l rest : List Sym6) : Cfg (ℕ × ℕ) Sym6 :=
  ⟨(5 * w, 0), l, phi true,
    ((padU w e.dst).tail.map phi
      ++ (phi true :: (padU w e.sym).tail.map phi)
      ++ (phi true :: (padU w e.dir).tail.map phi)
      ++ (enc6 (padU w 0) ++ enc6 (padU w 0))) ++ a :: rest⟩

/-- **★ 重编码第 `12w+3` 步的态 = `(0,11)`**（`symRecode_run` 相位链截去最后一拍）。
最后一拍 `(0,11) ↦ (0,9)` 正是 `stepRetDone`；故 `12w+4` 步之前全程非终止态。 -/
theorem symRecode_state_prev (w : ℕ) (e : Ent) (a : Sym6) (l rest : List Sym6)
    (hfit : EntFits w e) (hw : 4 ≤ w) (hav : symIdx a + 1 < w) :
    ((symRecode w).run (12 * w + 3)
      ⟨(5 * w, 0), l, phi true,
        ((padU w e.dst).tail.map phi
          ++ (phi true :: (padU w e.sym).tail.map phi)
          ++ (phi true :: (padU w e.dir).tail.map phi)
          ++ (enc6 (padU w 0) ++ enc6 (padU w 0))) ++ a :: rest⟩).state = (0, 11) := by
  obtain ⟨hd, hs, hdir⟩ := hfit
  set v : ℕ := symIdx a with hv
  set D : List Sym6 := (padU w e.dst).tail.map phi with hD
  set S₁ : List Sym6 := (padU w e.sym).tail.map phi with hS
  set Pd : List Sym6 := (padU w e.dir).tail.map phi with hPd
  set Z : List Sym6 := enc6 (padU w 0) ++ enc6 (padU w 0) with hZ
  have hDlen : D.length = w - 1 := by
    rw [hD, List.length_map, List.length_tail, padU_length w e.dst (by omega)]
  have hSlen : S₁.length = w - 1 := by
    rw [hS, List.length_map, List.length_tail, padU_length w e.sym (by omega)]
  have hPdlen : Pd.length = w - 1 := by
    rw [hPd, List.length_map, List.length_tail, padU_length w e.dir (by omega)]
  have hp0 : (padU w 0).length = w := padU_length w 0 (by omega)
  have hZlen : Z.length = 2 * w := by
    rw [hZ]
    simp only [enc6, List.length_map, List.length_append, hp0]
    omega
  have hv2 : v ≤ 2 := by rw [hv]; exact symIdx_le a
  have htk : (S₁.take v).length = v := by rw [List.length_take, hSlen]; omega
  -- 步数拆成六段（末段 = `1 + 2w`，不含最后那 1 拍）
  rw [show 12 * w + 3 = 5 * w + (1 + (4 * w + (1
      + ((S₁.take v).length + 1 + (w - v - 1)) + (1 + 2 * w)))) from by
    rw [htk]; omega]
  -- 第一段：右走 5w 到邻格 a
  rw [TM.run_add]
  rw [show 5 * w = (D ++ (phi true :: S₁) ++ (phi true :: Pd) ++ Z).length + 1 from by
    simp only [List.length_append, List.length_cons, hDlen, hSlen, hPdlen, hZlen]; omega]
  rw [walkR_run (k := D ++ (phi true :: S₁) ++ (phi true :: Pd) ++ Z) (x := a) (h := phi true)]
  -- 第二段：读邻格（1 拍）
  rw [UnivSymRecode.run_succ (M := symRecode w), stepRead]
  -- 第三段：左走 4w 到 sym 字段首格
  have hleft3 : ((D ++ (phi true :: S₁) ++ (phi true :: Pd) ++ Z).reverse ++ phi true :: l)
      = (Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse)
        ++ (phi true :: (D.reverse ++ phi true :: l)) := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.singleton_append, List.nil_append, List.reverse_reverse]
  rw [hleft3]
  rw [show 4 * w = (Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse).length + 1 from by
    simp only [List.length_append, List.length_reverse, List.length_cons, hZlen, hSlen, hPdlen,
      List.length_nil]; omega]
  rw [TM.run_add]
  rw [show 2 + symIdx a = 2 + v from by omega]
  have h3 := walkL_run (w := w) (k := Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse)
    (x := phi true) (h := a) (pre' := D.reverse ++ phi true :: l) (r := rest) (t := 2 + v)
    (by omega) (by omega)
  rw [h3]
  -- 第四段：切到写相（1 拍）
  rw [show 1 + ((S₁.take v).length + 1 + (w - v - 1)) + (1 + 2 * w)
      = 1 + (((S₁.take v).length + 1 + (w - v - 1)) + (1 + 2 * w)) from by omega]
  rw [UnivSymRecode.run_succ (M := symRecode w), stepFieldStart (2 + v) (by omega) (by omega)]
  rw [show 20 + (2 + v - 1) = 20 + (v + 1) from by omega]
  -- 第五段：写 sym 字段
  have hright5 : ((Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse).reverse ++ a :: rest)
      = S₁ ++ (phi true :: (Pd ++ Z ++ a :: rest)) := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.singleton_append, List.nil_append, List.reverse_reverse]
  rw [hright5]
  rw [TM.run_add]
  have h5 := writeField_run (v := v) (F := S₁) (q := phi true) (Q' := Pd ++ Z ++ a :: rest)
    (h := phi true) (hv := by omega) (hF := hSlen)
  rw [h5]
  -- 第六段：回走 2w 到块首（1 拍切相 + 2w 步）
  rw [UnivSymRecode.run_succ (M := symRecode w), stepWriteDone]
  rw [show 2 * w = ((enc6 (padU w v)).reverse ++ D.reverse).length + 1 from by
    simp only [List.length_append, List.length_reverse, List.length_map, enc6]
    rw [padU_length w v (by omega), hDlen]; omega]
  rw [show ((enc6 (padU w v)).reverse ++ (D.reverse ++ phi true :: l))
      = (((enc6 (padU w v)).reverse ++ D.reverse) ++ (phi true :: l)) from by
    simp only [List.append_assoc]]
  have h6 := walkL11_run (w := w) (k := (enc6 (padU w v)).reverse ++ D.reverse) (x := phi true)
    (h := phi true) (pre' := l) (r := Pd ++ Z ++ a :: rest)
  rw [h6]

/-- **★ 重编码段沿途不停**：`i < 12w+4` 全程非终止态（`accept = reject = (0,9)`）。 -/
theorem symRecode_no_halt_image (w : ℕ) (e : Ent) (a : Sym6) (l rest : List Sym6)
    (hfit : EntFits w e) (hw : 4 ≤ w) (hav : symIdx a + 1 < w) :
    ∀ i, i < 12 * w + 4 →
      ¬ (symRecode w).halted
        ((symRecode w).run i
          ⟨(5 * w, 0), l, phi true,
            ((padU w e.dst).tail.map phi
              ++ (phi true :: (padU w e.sym).tail.map phi)
              ++ (phi true :: (padU w e.dir).tail.map phi)
              ++ (enc6 (padU w 0) ++ enc6 (padU w 0))) ++ a :: rest⟩) := by
  have hst := symRecode_state_prev w e a l rest hfit hw hav
  have hnh : ¬ (symRecode w).halted
      ((symRecode w).run (12 * w + 3)
        ⟨(5 * w, 0), l, phi true,
          ((padU w e.dst).tail.map phi
            ++ (phi true :: (padU w e.sym).tail.map phi)
            ++ (phi true :: (padU w e.dir).tail.map phi)
            ++ (enc6 (padU w 0) ++ enc6 (padU w 0))) ++ a :: rest⟩) := by
    rw [TM.halted, hst]
    simp [UnivSymRecode.symRecode]
  intro i hi
  exact fun hh => TM.not_halted_run_le (symRecode w) (k := 12 * w + 3) (by omega) hnh hh

/-! ## §5 移位段（第一部分）：携带相的倒数一步态 = `carryA _`（非终止） -/

/-- `carryA v = ⟨2 + v⟩ ≤ ⟨7⟩`，永非接受态 `⟨8⟩`。 -/
theorem carryA_ne_eight (v : Sym6) : carryA v ≠ (⟨8, by omega⟩ : Fin 10) := by
  intro h
  have h1 : ((carryA v : Fin 10) : ℕ) = 2 + (v : ℕ) := carryA_val v
  have h2 : ((⟨8, by omega⟩ : Fin 10) : ℕ) = 8 := rfl
  have h3 := congrArg Fin.val h
  rw [h1, h2] at h3
  have h4 := v.isLt
  omega

/-- **★ 携带相跑到倒数一步时态 = `carryA _`**（`asymCarry_run` 的相位链截去末拍 `step2`）。
故 `cells.length + 1` 步之内**非终止态**。 -/
theorem asymCarry_state_prev_ne (v a : Sym6) (cells l₀ X : List Sym6) (ha : a ≠ mkA)
    (hc : ∀ x ∈ cells, x ≠ mkA) :
    ((asymShift).run (cells.length + 1)
      ⟨carryA v, cells ++ (mkA :: l₀), a, X⟩).state ≠ (⟨8, by omega⟩ : Fin 10) := by
  induction cells generalizing a v X with
  | nil =>
    show (asymShift.step ⟨carryA v, mkA :: l₀, a, X⟩).state ≠ (⟨8, by omega⟩ : Fin 10)
    rw [asymShift_step_carry_sym (v := v) (a := a) (l := mkA :: l₀) (r := X) ha]
    simp only [List.tailD_cons, List.headD_cons]
    exact carryA_ne_eight a
  | cons c cells ih =>
    have hc_sym : c ≠ mkA := hc c (by simp)
    have hc' : ∀ y ∈ cells, y ≠ mkA := fun y hy => hc y (List.mem_cons_of_mem c hy)
    have hstep : asymShift.step ⟨carryA v, c :: (cells ++ (mkA :: l₀)), a, X⟩
        = ⟨carryA a, cells ++ (mkA :: l₀), c, v :: X⟩ := by
      rw [asymShift_step_carry_sym (v := v) (a := a) (l := c :: (cells ++ (mkA :: l₀)))
        (r := X) ha]
      simp only [List.tailD_cons, List.headD_cons]
    show (asymShift.run (cells.length + 1) (asymShift.step
      ⟨carryA v, c :: (cells ++ (mkA :: l₀)), a, X⟩)).state ≠ (⟨8, by omega⟩ : Fin 10)
    rw [hstep]
    exact ih (v := a) (a := c) (X := v :: X) hc_sym hc'

end UnivStep6Halt
end PvsNP

#print axioms PvsNP.UnivStep6Halt.wAnchor_no_halt
#print axioms PvsNP.UnivStep6Halt.wire_no_halt
#print axioms PvsNP.UnivStep6Halt.right_no_halt_of
#print axioms PvsNP.UnivStep6Halt.left_no_halt_of
#print axioms PvsNP.UnivStep6Halt.deltaEngineTM_no_halt_image
#print axioms PvsNP.UnivStep6Halt.stay_no_halt_image
#print axioms PvsNP.UnivStep6Halt.symRecode_state_prev
#print axioms PvsNP.UnivStep6Halt.symRecode_no_halt_image
#print axioms PvsNP.UnivStep6Halt.asymCarry_state_prev_ne
