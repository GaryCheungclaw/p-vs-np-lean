/-
# L169 · `step6TM_run` 总装：一台 `step6TM`、三个分支、一条出口形状

**新文件**（`PvsNP/UniversalStep6Assemble.lean` 已被 L101 占用，按红线不覆盖它）。

## 交付

* **`step6TM`**（§2）：一台真机器。状态空间
  `Step6Q k = WireQ ⊕ (WireQ ⊕ (DSt k ⊕ Fin 2))`，三个 summand 就是三支：
  `inl ·` = 右（`rw6`），`inr (inl ·)` = 左（`lw6`），`inr (inr ·)` = stay（`ea6`）。
  接受/拒绝态都落在 stay 的 summand 上 ⇒ 另外两支**永不等于接受/拒绝态**，
  它们的「不停机」是定义性的（§3 三条 `_halted_false`）。
* **`move_lift` / `lift_step` / `lift_run`**（§3）：通用「嵌入模拟」引理——
  `L.δ (ι q) a = ι (M.δ q a)` + 空白一致 + `L` 停机 ⇒ `M` 停机，则
  `L` 在 `ι` 像上跑 `n` 步 = `ι` 包住 `M` 跑 `n` 步。
* **三支总装**（§4）：`step6TM_run_stay` / `_right` / `_left`，入口给具体像带，
  出口一律 `⟨_, Lout, mkA, Rout⟩`，步数一律写成 `K6steps dir w L m`。
* **带子形 + 步数界**（§5）：`..._tape_*`（`Lout.reverse ++ mkA :: Rout`）、
  `step6TM_steps_le`（`≤ 14d+11`）。

## 还差什么（诚实）

`step6TM` 靠**入口状态落在哪个 summand** 选支。把 δ 的输出（`stay/right/left` + 新入口）
写成正确的 summand 是**选择段**（摆头 + 入口块重写），本文件**没造**它：
`UniversalStep6RightWire` §9 已机检证明「移位落点右尾以 `mkB` 开头、重编码入口以 `phi` 像开头，
两者永不相等」，所以「移位 → 重编码」之间必须有一条走位段；`step6TM_run` 的真缺口就这一条。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/
import PvsNP.UniversalStayClosed
import PvsNP.UniversalStep6Budget
import PvsNP.UniversalStep6Halt
import PvsNP.UniversalShiftHalt

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-- `f6 none = z0`（无自由变量的顶格版，供 `ea6_blank_z0` 用）。 -/
theorem f6_none_eq_z0 : (PvsNP.UnivFinS10.f6 (none : Option Bool)) = PvsNP.UnivShiftAsym.z0 :=
  by decide

namespace PvsNP
namespace UnivStep6Asm169

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivStep6Budget
open PvsNP.UnivStep6Stay
open PvsNP.UnivStep6RightWire
open PvsNP.UnivStep6LeftWire
open PvsNP.UnivStayClosed
open PvsNP.UnivShiftHalt
open PvsNP.UnivStep6Halt
open PvsNP.UnivAnchorWire
open PvsNP.UnivShiftAsym
open PvsNP.UnivShiftSameFrame
open PvsNP.UnivSymRecode
open PvsNP.TM

/-! ## §1 状态空间与空白对齐 -/

/-- 右/左支共用的线体状态空间（= `wire` 的状态）。 -/
abbrev WireQ : Type := (Fin 10 ⊕ (ℕ × ℕ)) ⊕ Fin 2

/-- `step6TM` 的状态空间：三个 summand = 三支（**右嵌套**：左嵌套 `⊕` 在本版 Lean 的
实例检索里会无解，见 NOTES §4）。 -/
abbrev Step6Q (k : ℕ) : Type := WireQ ⊕ (WireQ ⊕ (DSt k ⊕ Fin 2))

/-- stay 支（`ea6`）的空白 = `z0`。 -/
theorem ea6_blank_z0 {k w : ℕ} (U : TM (Fin k) (Fin 3)) : (ea6 U w).blank = z0 := by
  show (deltaEngine6 U w).blank = z0
  rw [PvsNP.UnivEngineLift.deltaEngine6_blank_eq]
  exact f6_none_eq_z0

/-- 右支（`rw6`）的空白 = `z0`。 -/
theorem rw6_blank_z0 (w : ℕ) : (rw6 w).blank = z0 := by
  show (shiftRightSameFrame).blank = z0
  exact shiftRF_blank

/-- 左支（`lw6`）的空白 = `z0`。 -/
theorem lw6_blank_z0 (w : ℕ) : (lw6 w).blank = z0 := by
  show (asymShift).blank = z0
  exact asymShift_blank

/-! ## §2 一台机器：`step6TM` -/

/-- **★ `step6TM`**：三支合一。选支靠状态落在哪个 summand（选择段未造，见文件头）。 -/
def step6TM {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) : TM (Step6Q k) Sym6 where
  start := Sum.inr (Sum.inr (Sum.inl (DSt.go1 0)))
  accept := Sum.inr (Sum.inr (Sum.inr 1))
  reject := Sum.inr (Sum.inr (Sum.inl DSt.haltReject))
  blank := (ea6 U w).blank
  inp := (ea6 U w).inp
  δ := fun s a =>
    match s with
    | Sum.inl s2 =>
      (fun r => ((Sum.inl r.1 : Step6Q k), r.2.1, r.2.2)) ((rw6 w).δ s2 a)
    | Sum.inr (Sum.inl s3) =>
      (fun r => ((Sum.inr (Sum.inl r.1) : Step6Q k), r.2.1, r.2.2)) ((lw6 w).δ s3 a)
    | Sum.inr (Sum.inr s1) =>
      (fun r => ((Sum.inr (Sum.inr r.1) : Step6Q k), r.2.1, r.2.2)) ((ea6 U w).δ s1 a)

/-- `step6TM` 的空白 = `z0`。 -/
theorem step6TM_blank_z0 {k w : ℕ} (U : TM (Fin k) (Fin 3)) : (step6TM U w).blank = z0 :=
  ea6_blank_z0 U

/-! ## §3 嵌入模拟 + 两支的「永不 halt」（定义性） -/

/-- 右支 summand 上的配置**永不 halt**。 -/
theorem step6TM_halted_right_false {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : WireQ) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    ¬ (step6TM U w).halted (⟨Sum.inl q, l, a, r⟩ : Cfg (Step6Q k) Sym6) := by
  rw [TM.halted]
  rintro (h | h) <;> simp [step6TM] at h

/-- 左支 summand 上的配置**永不 halt**。 -/
theorem step6TM_halted_left_false {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : WireQ) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    ¬ (step6TM U w).halted (⟨Sum.inr (Sum.inl q), l, a, r⟩ : Cfg (Step6Q k) Sym6) := by
  rw [TM.halted]
  rintro (h | h) <;> simp [step6TM] at h

/-- stay summand 上的 halt **向上传递**（接受 = `inr 1`、拒绝 = `inl haltReject`，与 `ea6` 逐字对齐）。 -/
theorem step6TM_halted_stay_forward {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : DSt k ⊕ Fin 2) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (step6TM U w).halted (⟨Sum.inr (Sum.inr q), l, a, r⟩ : Cfg (Step6Q k) Sym6)
      → (ea6 U w).halted (⟨q, l, a, r⟩ : Cfg (DSt k ⊕ Fin 2) Sym6) := by
  intro h
  rw [TM.halted] at h ⊢
  rcases h with h | h
  · left; exact Sum.inr.inj (Sum.inr.inj h)
  · right; exact Sum.inr.inj (Sum.inr.inj h)

/-- 移头在嵌入下逐字一致（空白对齐是唯一条件）。 -/
theorem move_lift {Q₀ Q Γ : Type} [DecidableEq Q₀] [DecidableEq Q]
    (M : TM Q₀ Γ) (L : TM Q Γ) (hbl : L.blank = M.blank)
    (ι : Q₀ → Q) (q : Q₀) (l : List Γ) (a : Γ) (r : List Γ) (d : PvsNP.Dir) :
    L.move (ι q) l a r d
      = ⟨ι q, (M.move q l a r d).left, (M.move q l a r d).head, (M.move q l a r d).right⟩ := by
  cases d with
  | stay => rfl
  | left =>
    cases l with
    | nil => simp only [TM.move, hbl]
    | cons b l' => rfl
  | right =>
    cases r with
    | nil => simp only [TM.move, hbl]
    | cons b r' => rfl

/-- 一步嵌入模拟。 -/
theorem lift_step {Q₀ Q Γ : Type} [DecidableEq Q₀] [DecidableEq Q]
    (M : TM Q₀ Γ) (L : TM Q Γ) (ι : Q₀ → Q) (hbl : L.blank = M.blank)
    (hδ : ∀ q a, L.δ (ι q) a = (ι (M.δ q a).1, (M.δ q a).2.1, (M.δ q a).2.2))
    (hhalt : ∀ q l a r, L.halted (⟨ι q, l, a, r⟩ : Cfg Q Γ) → M.halted (⟨q, l, a, r⟩ : Cfg Q₀ Γ))
    (q : Q₀) (l : List Γ) (a : Γ) (r : List Γ) (hnh : ¬ M.halted ⟨q, l, a, r⟩) :
    L.step ⟨ι q, l, a, r⟩
      = ⟨ι (M.step ⟨q, l, a, r⟩).state, (M.step ⟨q, l, a, r⟩).left,
          (M.step ⟨q, l, a, r⟩).head, (M.step ⟨q, l, a, r⟩).right⟩ := by
  have hLH : ¬ L.halted ⟨ι q, l, a, r⟩ := fun h => hnh (hhalt q l a r h)
  obtain ⟨s', a', d, hδ'⟩ : ∃ s' a' d, M.δ q a = (s', a', d) := ⟨_, _, _, rfl⟩
  have hdelta : L.δ (ι q) a = (ι s', a', d) := by
    rw [hδ q a, hδ']
  rw [TM.step, if_neg hLH, hdelta, TM.step, if_neg hnh, hδ']
  cases d with
  | stay => simp only [TM.move]
  | left =>
    cases l with
    | nil => simp only [TM.move, hbl]
    | cons b l' => simp only [TM.move]
  | right =>
    cases r with
    | nil => simp only [TM.move, hbl]
    | cons b r' => simp only [TM.move]

/-- **★ 嵌入模拟主引理**：`L` 在 `ι` 像上跑 `n` 步 = `M` 跑 `n` 步再嵌入。 -/
theorem lift_run {Q₀ Q Γ : Type} [DecidableEq Q₀] [DecidableEq Q]
    (M : TM Q₀ Γ) (L : TM Q Γ) (ι : Q₀ → Q) (hbl : L.blank = M.blank)
    (hδ : ∀ q a, L.δ (ι q) a = (ι (M.δ q a).1, (M.δ q a).2.1, (M.δ q a).2.2))
    (hhalt : ∀ q l a r, L.halted (⟨ι q, l, a, r⟩ : Cfg Q Γ) → M.halted (⟨q, l, a, r⟩ : Cfg Q₀ Γ))
    (c : Cfg Q₀ Γ) (n : ℕ) (hnh : ∀ i, i < n → ¬ M.halted (M.run i c)) :
    L.run n ⟨ι c.state, c.left, c.head, c.right⟩
      = ⟨ι (M.run n c).state, (M.run n c).left, (M.run n c).head, (M.run n c).right⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TM.run_succ, ih (fun i hi => hnh i (by omega)),
      lift_step M L ι hbl hδ hhalt (M.run n c).state (M.run n c).left
        (M.run n c).head (M.run n c).right (hnh n (by omega)),
      TM.run_succ (M := M) n]

/-! ## §4 三支总装 -/

/-- `stay` 支：`engStart` 的 `cfgSym` 像 = 总装入口的逐字形状（`step6TM` 状态空间）。 -/
theorem stayEntry_shape {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (pre post : List (Option Bool)) :
    (⟨Sum.inr (Sum.inr (Sum.inl (DSt.go1 0))), pre.map f6, f6 (some true),
        (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: post.map f6⟩
      : Cfg (Step6Q k) Sym6)
      = ⟨Sum.inr (Sum.inr (Sum.inl (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
            (none : Option Bool))).state)),
          (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
            (none : Option Bool))).left,
          (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
            (none : Option Bool))).head,
          (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
            (none : Option Bool))).right⟩ := by
  simp only [cfgSym, PvsNP.UnivStep6Halt.engStart, List.map_append, List.map_cons]

/-- 同上，但在 `ea6` 的状态空间里（`stay_branch_closed` 的入口形状）。 -/
theorem stayEntry_ea6 {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (pre post : List (Option Bool)) :
    (⟨Sum.inl (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
          (none : Option Bool))).state,
        (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
          (none : Option Bool))).left,
        (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
          (none : Option Bool))).head,
        (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
          (none : Option Bool))).right⟩ : Cfg (DSt k ⊕ Fin 2) Sym6)
      = ⟨Sum.inl (DSt.go1 0), pre.map f6, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: post.map f6⟩ := by
  simp only [cfgSym, PvsNP.UnivStep6Halt.engStart, List.map_append, List.map_cons]

/-- **★ stay 支总装**：`7w+5` 步落 `⟨inr 1, bits(e')ᵀ ++ pre, mkA, post⟩`。 -/
theorem step6TM_run_stay {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    (step6TM U w).run (K6steps .stay w 0 0)
        ⟨Sum.inr (Sum.inr (Sum.inl (DSt.go1 0))), pre.map f6, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: post.map f6⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr 1)),
          ((bitsList w (entryOf U q a)).map f6).reverse ++ pre.map f6, mkA, post.map f6⟩ := by
  rw [show K6steps .stay w 0 0 = 7 * w + 3 + 2 from K6steps_stay_eq w 0 0]
  rw [stayEntry_shape U q a d0 pre post]
  rw [lift_run (ea6 U w) (step6TM U w) (fun s => Sum.inr (Sum.inr s))
      (ea6_blank_z0 U) (fun q a => rfl)
      (fun q l a r h => step6TM_halted_stay_forward U q l a r h)
      _ (7 * w + 3 + 2) (stay_no_halt_image U q a d0 he he' hq ha pre post)]
  have hrun : (ea6 U w).run (7 * w + 3 + 2)
      ⟨Sum.inl (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
          (none : Option Bool))).state,
        (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
          (none : Option Bool))).left,
        (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
          (none : Option Bool))).head,
        (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
          (none : Option Bool))).right⟩
      = ⟨Sum.inr 1, ((bitsList w (entryOf U q a)).map f6).reverse ++ pre.map f6,
          mkA, post.map f6⟩ := by
    rw [stayEntry_ea6 U q a d0 pre post]
    exact stay_branch_closed U q a d0 he he' hq ha (pre.map f6) (post.map f6)
  rw [hrun]

/-- **★ 右支总装**：`2|bs|+m+7` 步落 `⟨inr 1, c₂.left, mkA, c₂.right⟩`。 -/
theorem step6TM_run_right {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
    (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    (step6TM U w).run (K6steps .right w bs.length m)
        ⟨Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10))),
          bs ++ (mkA :: rest), b, mkB :: p0⟩
      = ⟨Sum.inl (Sum.inr 1), c2.left, mkA, c2.right⟩ := by
  rw [show K6steps .right w bs.length m = (2 * bs.length + 4) + 1 + m + 1 + 1
    from K6steps_right_eq w bs.length m]
  rw [lift_run (rw6 w) (step6TM U w) (fun s => Sum.inl s)
      (by rw [rw6_blank_z0, step6TM_blank_z0]) (fun q a => rfl)
      (fun q l a r h => absurd h (step6TM_halted_right_false U q l a r))
      _ ((2 * bs.length + 4) + 1 + m + 1 + 1)
      (right_no_halt_uncond w m b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2)]
  rw [rw6_run w b bs rest p0 hbB hbA hbsB hbsA
      (shiftRF_no_halt b bs rest p0 hbB hbA hbsB hbsA) hrec hnh2 hacc2]

/-- **★ 左支总装**：`2|bs|+m+7` 步落 `⟨inr 1, c₂.left, mkA, c₂.right⟩`。 -/
theorem step6TM_run_left {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
    (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    (step6TM U w).run (K6steps .left w bs.length m)
        ⟨Sum.inr (Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)))),
          mkA :: p0, b, bs ++ (mkB :: rest)⟩
      = ⟨Sum.inr (Sum.inl (Sum.inr 1)), c2.left, mkA, c2.right⟩ := by
  rw [show K6steps .left w bs.length m = (2 * bs.length + 4) + 1 + m + 1 + 1
    from K6steps_left_eq w bs.length m]
  rw [lift_run (lw6 w) (step6TM U w) (fun s => Sum.inr (Sum.inl s))
      (by rw [lw6_blank_z0, step6TM_blank_z0]) (fun q a => rfl)
      (fun q l a r h => absurd h (step6TM_halted_left_false U q l a r))
      _ ((2 * bs.length + 4) + 1 + m + 1 + 1)
      (left_no_halt_uncond w m b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2)]
  rw [lw6_run w b bs rest p0 hbB hbA hbsB hbsA
      (asymShift_no_halt b bs rest p0 hbB hbA hbsB hbsA) hrec hnh2 hacc2]

/-! ## §4b 沿途不停机（总装机自己的版本） -/

/-- **★ stay 支沿途不停机**（`7w+5` 步全程）。 -/
theorem step6TM_no_halt_stay {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    ∀ j, j < K6steps .stay w 0 0 →
      ¬ (step6TM U w).halted
        ((step6TM U w).run j
          ⟨Sum.inr (Sum.inr (Sum.inl (DSt.go1 0))), pre.map f6, f6 (some true),
            (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: post.map f6⟩) := by
  intro j hj
  rw [show K6steps .stay w 0 0 = 7 * w + 3 + 2 from K6steps_stay_eq w 0 0] at hj
  rw [stayEntry_shape U q a d0 pre post]
  have hrunj := lift_run (ea6 U w) (step6TM U w) (fun s => Sum.inr (Sum.inr s))
      (ea6_blank_z0 U) (fun q a => rfl)
      (fun q l a r h => step6TM_halted_stay_forward U q l a r h)
      (⟨Sum.inl (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
            (none : Option Bool))).state,
          (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
            (none : Option Bool))).left,
          (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
            (none : Option Bool))).head,
          (cfgSym f6 (PvsNP.UnivStep6Halt.engStart w U q a d0 pre post
            (none : Option Bool))).right⟩ : Cfg (DSt k ⊕ Fin 2) Sym6)
      j (fun i hi => stay_no_halt_image U q a d0 he he' hq ha pre post i (by omega))
  rw [hrunj]
  exact fun h => stay_no_halt_image U q a d0 he he' hq ha pre post j hj
    (step6TM_halted_stay_forward U _ _ _ _ h)

/-- **★ 右支沿途不停机**。 -/
theorem step6TM_no_halt_right {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
    (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    ∀ j, j < K6steps .right w bs.length m →
      ¬ (step6TM U w).halted
        ((step6TM U w).run j
          ⟨Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10))),
            bs ++ (mkA :: rest), b, mkB :: p0⟩) := by
  intro j hj
  rw [show K6steps .right w bs.length m = (2 * bs.length + 4) + 1 + m + 1 + 1
    from K6steps_right_eq w bs.length m] at hj
  have hrunj := lift_run (rw6 w) (step6TM U w) (fun s => Sum.inl s)
      (by rw [rw6_blank_z0, step6TM_blank_z0]) (fun q a => rfl)
      (fun q l a r h => absurd h (step6TM_halted_right_false U q l a r))
      (⟨Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)), bs ++ (mkA :: rest), b, mkB :: p0⟩
        : Cfg WireQ Sym6)
      j (fun i hi => right_no_halt_uncond w m b bs rest p0 hbB hbA hbsB hbsA
        hrec hnh2 hacc2 i (by omega))
  rw [hrunj]
  exact fun h => step6TM_halted_right_false U _ _ _ _ h

/-- **★ 左支沿途不停机**。 -/
theorem step6TM_no_halt_left {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
    (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    ∀ j, j < K6steps .left w bs.length m →
      ¬ (step6TM U w).halted
        ((step6TM U w).run j
          ⟨Sum.inr (Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)))),
            mkA :: p0, b, bs ++ (mkB :: rest)⟩) := by
  intro j hj
  rw [show K6steps .left w bs.length m = (2 * bs.length + 4) + 1 + m + 1 + 1
    from K6steps_left_eq w bs.length m] at hj
  have hrunj := lift_run (lw6 w) (step6TM U w) (fun s => Sum.inr (Sum.inl s))
      (by rw [lw6_blank_z0, step6TM_blank_z0]) (fun q a => rfl)
      (fun q l a r h => absurd h (step6TM_halted_left_false U q l a r))
      (⟨Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)), mkA :: p0, b, bs ++ (mkB :: rest)⟩
        : Cfg WireQ Sym6)
      j (fun i hi => left_no_halt_uncond w m b bs rest p0 hbB hbA hbsB hbsA
        hrec hnh2 hacc2 i (by omega))
  rw [hrunj]
  exact fun h => step6TM_halted_left_false U _ _ _ _ h

/-! ## §5 带子形 + 步数界 -/

/-- stay 支带子形：`preᵀ ++ bits(e')ᵀ ++ mkA :: post`。 -/
theorem step6TM_run_tape_stay {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    PvsNP.UnivFinS4.tapeOf
        ((step6TM U w).run (K6steps .stay w 0 0)
          ⟨Sum.inr (Sum.inr (Sum.inl (DSt.go1 0))), pre.map f6, f6 (some true),
            (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: post.map f6⟩)
      = (pre.map f6).reverse ++ (bitsList w (entryOf U q a)).map f6 ++ mkA :: post.map f6 := by
  rw [step6TM_run_stay U q a d0 he he' hq ha pre post]
  simp only [PvsNP.UnivFinS4.tapeOf, List.reverse_append, List.reverse_reverse]

/-- 右支带子形。 -/
theorem step6TM_run_tape_right {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
    (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    PvsNP.UnivFinS4.tapeOf
        ((step6TM U w).run (K6steps .right w bs.length m)
          ⟨Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10))),
            bs ++ (mkA :: rest), b, mkB :: p0⟩)
      = c2.left.reverse ++ mkA :: c2.right := by
  rw [step6TM_run_right U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2]
  rfl

/-- 左支带子形。 -/
theorem step6TM_run_tape_left {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
    (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    PvsNP.UnivFinS4.tapeOf
        ((step6TM U w).run (K6steps .left w bs.length m)
          ⟨Sum.inr (Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)))),
            mkA :: p0, b, bs ++ (mkB :: rest)⟩)
      = c2.left.reverse ++ mkA :: c2.right := by
  rw [step6TM_run_left U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2]
  rfl

/-- **★ 总步数界（三支统一）**：`w ≤ d`、`|bs| ≤ d`、`m ≤ 12w+4` ⇒ `K6steps ≤ 14d+11`。 -/
theorem step6TM_steps_le (dir : Step6Dir) (w L m d : ℕ)
    (hw : w ≤ d) (hL : L ≤ d) (hm : m ≤ 12 * w + 4) :
    K6steps dir w L m ≤ 14 * d + 11 :=
  K6steps_le dir w L m d hw hL hm

/-- stay 支步数单独也落在 `14d+11` 内（`w ≤ d`）。 -/
theorem step6TM_stay_steps_le (w d : ℕ) (hw : w ≤ d) :
    K6steps .stay w 0 0 ≤ 14 * d + 11 :=
  K6steps_le .stay w 0 0 d hw (by omega) (by omega)

end UnivStep6Asm169
end PvsNP

#print axioms PvsNP.UnivStep6Asm169.ea6_blank_z0
#print axioms PvsNP.UnivStep6Asm169.move_lift
#print axioms PvsNP.UnivStep6Asm169.lift_step
#print axioms PvsNP.UnivStep6Asm169.lift_run
#print axioms PvsNP.UnivStep6Asm169.step6TM_run_stay
#print axioms PvsNP.UnivStep6Asm169.step6TM_run_right
#print axioms PvsNP.UnivStep6Asm169.step6TM_run_left
#print axioms PvsNP.UnivStep6Asm169.step6TM_no_halt_stay
#print axioms PvsNP.UnivStep6Asm169.step6TM_no_halt_right
#print axioms PvsNP.UnivStep6Asm169.step6TM_no_halt_left
#print axioms PvsNP.UnivStep6Asm169.step6TM_steps_le
