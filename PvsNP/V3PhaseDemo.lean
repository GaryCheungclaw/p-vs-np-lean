import PvsNP.TapeV3
import PvsNP.SeqTM
import PvsNP.RewindV3TM
import PvsNP.SeekTableV3TM

/-!
# L7l · V3 首次串机烟测：`rewindV3TM` → `seekTableTM`

交接卡：`CARD_L7l_V3串机烟测.md`。

## `seqTM` 四条前提逐条核对

1. **`blank` 一致**：`rewindV3TM.blank = none`、`seekTableTM.blank = none`（两文件
   §1 的 `rfl` 定义）⇒ `rfl` 成立。
2. **`inp` 一致**：两边都是 `fun _ => none` ⇒ `rfl` 成立。
3. **`accept ≠ reject`**：`rewindV3TM.accept = .done ≠ .bad = rewindV3TM.reject`
   （构造子互异）⇒ 成立。
4. **第二台 `WF`**：`seekTable_wf : SeqTM.WF seekTableTM` 已由 L7j 证出 ⇒ 成立。

四条全满足，可以直接 `seqTM` 串联。

## 相位交接的几何

回首页机停成 `⟨.done, [], some .start, xs.reverse ++ a :: R⟩`（读头压在 `start` 上，
左带空、右带是刚走过的整段）。交接 `stay` 一步后，表区定位机从 `start` 上起，
把「`xs.reverse ++ a :: ys`」当作它的右扫区 `ys'`，越过 `endSt` 停在右邻。

## 判据

零 `sorry` / `admit` / 新 `axiom` / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace V3PhaseDemo

open PvsNP.TapeV3

set_option autoImplicit false

/-- 共享字母表：`none` = 空白。 -/
abbrev Γ : Type := Option V3Sym

/-- 组合机的状态层。 -/
abbrev St : Type := PvsNP.RewindV3TM.St ⊕ PvsNP.SeekTableV3TM.St

/-- **本卡主角**：回首页 → 表区定位。 -/
def rewindThenSeek : TM St Γ :=
  PvsNP.SeqTM.seqTM PvsNP.RewindV3TM.rewindV3TM PvsNP.SeekTableV3TM.seekTableTM

/-- 带面（左带反序 + 读头 + 右带）。 -/
def tapeΓ {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

@[simp] theorem tapeΓ_mapState {Q Q' : Type} (f : Q → Q') (c : Cfg Q Γ) :
    tapeΓ (PvsNP.SeqTM.mapState f c) = tapeΓ c := rfl

/-! ## 1. 第一相位「还没 accept」的辅助引理 -/

/-- `xs` 里全是「既非 `start` 也非空白」的符号时，前 `xs.length` 步状态一直是 `go`。 -/
theorem rewind_go_le : ∀ (n : ℕ) (xs : List Γ) (a : Γ) (M R : List Γ),
    n ≤ xs.length →
    (∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none) →
    a ≠ some V3Sym.start → a ≠ none →
    (PvsNP.RewindV3TM.rewindV3TM.run n
      ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩).state
      = PvsNP.RewindV3TM.St.go
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k + 1, xs, a, M, R, hn, hxs, ha, han => by
    cases xs with
    | nil => simp at hn
    | cons x xs' =>
      have hx := hxs x (List.mem_cons_self ..)
      have hxs' : ∀ y ∈ xs', y ≠ some V3Sym.start ∧ y ≠ none :=
        fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hstep : PvsNP.RewindV3TM.rewindV3TM.step
          ⟨PvsNP.RewindV3TM.St.go, (x :: xs') ++ some V3Sym.start :: M, a, R⟩
          = ⟨PvsNP.RewindV3TM.St.go, xs' ++ some V3Sym.start :: M, x, a :: R⟩ := by
        cases a with
        | none => exact absurd rfl han
        | some s =>
          have hs : s ≠ V3Sym.start := fun h => ha (by rw [h])
          simpa using PvsNP.RewindV3TM.step_go_left_cons
            (b := x) (L' := xs' ++ some V3Sym.start :: M) (s := s) hs R
      have hn' : k ≤ xs'.length := by
        simp only [List.length_cons] at hn
        omega
      change (PvsNP.RewindV3TM.rewindV3TM.run k
        (PvsNP.RewindV3TM.rewindV3TM.step
          ⟨PvsNP.RewindV3TM.St.go, (x :: xs') ++ some V3Sym.start :: M, a, R⟩)).state
        = PvsNP.RewindV3TM.St.go
      rw [hstep]
      exact rewind_go_le k xs' x M (a :: R) hn' hxs' hx.1 hx.2

/-! ## 2. 核心：交接语义（对任意第二相位步数 `t₂`） -/

/-- `seqTM_run` 在本对机器上的落地版：回首页那段固定 `xs.length + 2` 步 + 1 步交接，
之后与表区定位机的 `t₂` 步完全同步。 -/
theorem core (xs : List Γ) (ys : List Γ) (a c : Γ) (M : List Γ) (t₂ : ℕ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    rewindThenSeek.run ((xs.length + 2) + 1 + t₂)
        (PvsNP.SeqTM.mapState Sum.inl
          ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
            ys ++ some V3Sym.endSt :: c :: M⟩)
      = PvsNP.SeqTM.mapState Sum.inr
          (PvsNP.SeekTableV3TM.seekTableTM.run t₂
            ⟨PvsNP.SeekTableV3TM.St.scan, [], some V3Sym.start,
              xs.reverse ++ a :: (ys ++ some V3Sym.endSt :: c :: M)⟩) := by
  have h1 : PvsNP.RewindV3TM.rewindV3TM.run (xs.length + 2)
      ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
        ys ++ some V3Sym.endSt :: c :: M⟩
      = ⟨PvsNP.RewindV3TM.St.done, [], some V3Sym.start,
          xs.reverse ++ a :: (ys ++ some V3Sym.endSt :: c :: M)⟩ :=
    PvsNP.RewindV3TM.rewindV3_run xs a [] (ys ++ some V3Sym.endSt :: c :: M) hxs ha han
  have hacc : (⟨PvsNP.RewindV3TM.St.done, [], some V3Sym.start,
      xs.reverse ++ a :: ys ++ some V3Sym.endSt :: c :: M⟩
        : Cfg PvsNP.RewindV3TM.St Γ).state = PvsNP.RewindV3TM.rewindV3TM.accept := rfl
  have hfirst : ∀ k < xs.length + 2,
      (PvsNP.RewindV3TM.rewindV3TM.run k
        ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
          ys ++ some V3Sym.endSt :: c :: M⟩).state ≠ PvsNP.RewindV3TM.St.done := by
    intro k hk
    by_cases hle : k ≤ xs.length
    · rw [rewind_go_le k xs a [] (ys ++ some V3Sym.endSt :: c :: M) hle hxs ha han]
      intro h
      cases h
    · have hk' : k = xs.length + 1 := by omega
      subst hk'
      rw [PvsNP.RewindV3TM.rewindV3_reach xs a [] (ys ++ some V3Sym.endSt :: c :: M) hxs ha han]
      intro h
      cases h
  have hb : PvsNP.RewindV3TM.rewindV3TM.blank = PvsNP.SeekTableV3TM.seekTableTM.blank := rfl
  have hwf : PvsNP.SeqTM.WF PvsNP.SeekTableV3TM.seekTableTM := PvsNP.SeekTableV3TM.seekTable_wf
  have hne : PvsNP.RewindV3TM.rewindV3TM.accept ≠ PvsNP.RewindV3TM.rewindV3TM.reject := by
    intro h
    cases h
  exact PvsNP.SeqTM.seqTM_run (M₁ := PvsNP.RewindV3TM.rewindV3TM)
    (M₂ := PvsNP.SeekTableV3TM.seekTableTM) hb hwf hne
    ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
      ys ++ some V3Sym.endSt :: c :: M⟩ (xs.length + 2) t₂
    ⟨PvsNP.RewindV3TM.St.done, [], some V3Sym.start,
      xs.reverse ++ a :: (ys ++ some V3Sym.endSt :: c :: M)⟩ h1 hacc hfirst

/-- 第一相位的精确落点（对 `core` 与带面引理共用）。 -/
theorem rewind_phase (xs ys : List Γ) (a c : Γ) (M : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    PvsNP.RewindV3TM.rewindV3TM.run (xs.length + 2)
        ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
          ys ++ some V3Sym.endSt :: c :: M⟩
      = ⟨PvsNP.RewindV3TM.St.done, [], some V3Sym.start,
          xs.reverse ++ a :: (ys ++ some V3Sym.endSt :: c :: M)⟩ :=
  PvsNP.RewindV3TM.rewindV3_run xs a [] (ys ++ some V3Sym.endSt :: c :: M) hxs ha han

/-- 右扫区拼接形状：桥接 `seqTM` 交接口与 `seekTable_*` 里的 `ys ++ …` 形式。 -/
theorem seek_right_form (xs ys : List Γ) (a c : Γ) (M : List Γ) :
    (xs.reverse ++ a :: ys) ++ some V3Sym.endSt :: c :: M
      = xs.reverse ++ a :: (ys ++ some V3Sym.endSt :: c :: M) := by
  simp [List.append_assoc, List.cons_append]

/-! ## 3. 逐字结论 -/

/-- 第二相位右扫区 `xs.reverse ++ a :: ys` 全部非 `endSt` 非空白。 -/
theorem seek_zone (xs ys : List Γ) (a : Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (hxsE : ∀ x ∈ xs, x ≠ some V3Sym.endSt)
    (haE : a ≠ some V3Sym.endSt) (han : a ≠ none)
    (hys : ∀ y ∈ ys, y ≠ some V3Sym.endSt ∧ y ≠ none) :
    ∀ y ∈ xs.reverse ++ a :: ys, y ≠ some V3Sym.endSt ∧ y ≠ none := by
  intro y hy
  rcases List.mem_append.mp hy with hyx | hyr
  · have hy' := List.mem_reverse.mp hyx
    exact ⟨hxsE y hy', (hxs y hy').2⟩
  · rcases List.mem_cons.mp hyr with rfl | hya
    · exact ⟨haE, han⟩
    · exact hys y hya

/-- **主定理 1**：从任意位置出发，恰 `(d₁+2) + 1 + (d₂+2)` 步后 accept
（`d₁ = xs.length`，`d₂ = (xs.reverse ++ a :: ys).length + 1`），
读头停在 `endSt` 右邻的 `c` 上。 -/
theorem rewindThenSeek_run (xs ys : List Γ) (a c : Γ) (M : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (hxsE : ∀ x ∈ xs, x ≠ some V3Sym.endSt)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) (haE : a ≠ some V3Sym.endSt)
    (hys : ∀ y ∈ ys, y ≠ some V3Sym.endSt ∧ y ≠ none) :
    rewindThenSeek.run ((xs.length + 2) + 1 + ((xs.reverse ++ a :: ys).length + 3))
        (PvsNP.SeqTM.mapState Sum.inl
          ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
            ys ++ some V3Sym.endSt :: c :: M⟩)
      = PvsNP.SeqTM.mapState Sum.inr
          ⟨PvsNP.SeekTableV3TM.St.done,
            some V3Sym.endSt :: (xs.reverse ++ a :: ys).reverse ++ some V3Sym.start :: [],
            c, M⟩ := by
  rw [core xs ys a c M ((xs.reverse ++ a :: ys).length + 3) hxs ha han]
  rw [← seek_right_form xs ys a c M]
  exact congrArg (PvsNP.SeqTM.mapState Sum.inr)
    (PvsNP.SeekTableV3TM.seekTable_run (xs.reverse ++ a :: ys) (some V3Sym.start) [] c M
      (seek_zone xs ys a hxs hxsE haE han hys) (by intro h; cases h) (by intro h; cases h))

/-- **主定理 2**：步数三段拆分（不化简）：`d₁ + 2`（回扫）+ `1`（交接）+ `d₂ + 2`（右扫），
其中 `d₁ = xs.length`，`d₂ = (xs.reverse ++ a :: ys).length + 1`。 -/
theorem rewindThenSeek_steps (xs ys : List Γ) (a : Γ) :
    (xs.length + 2) + 1 + (((xs.reverse ++ a :: ys).length + 1) + 2)
      = (xs.length + 2) + 1 + ((xs.reverse ++ a :: ys).length + 3) := by
  omega

/-- 恰：accept 前一步状态是 `past`（尚未 `done`）。 -/
theorem rewindThenSeek_not_accept (xs ys : List Γ) (a c : Γ) (M : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (hxsE : ∀ x ∈ xs, x ≠ some V3Sym.endSt)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) (haE : a ≠ some V3Sym.endSt)
    (hys : ∀ y ∈ ys, y ≠ some V3Sym.endSt ∧ y ≠ none) :
    (rewindThenSeek.run ((xs.length + 2) + 1 + ((xs.reverse ++ a :: ys).length + 2))
        (PvsNP.SeqTM.mapState Sum.inl
          ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
            ys ++ some V3Sym.endSt :: c :: M⟩)).state
      ≠ Sum.inr PvsNP.SeekTableV3TM.St.done := by
  rw [core xs ys a c M ((xs.reverse ++ a :: ys).length + 2) hxs ha han]
  rw [← seek_right_form xs ys a c M]
  have hpast : PvsNP.SeekTableV3TM.seekTableTM.run ((xs.reverse ++ a :: ys).length + 2)
      ⟨PvsNP.SeekTableV3TM.St.scan, [], some V3Sym.start,
        (xs.reverse ++ a :: ys) ++ some V3Sym.endSt :: c :: M⟩
      = ⟨PvsNP.SeekTableV3TM.St.past,
          some V3Sym.endSt :: (xs.reverse ++ a :: ys).reverse ++ some V3Sym.start :: [],
          c, M⟩ := by
    rw [show (xs.reverse ++ a :: ys).length + 2
          = ((xs.reverse ++ a :: ys).length + 1) + 1 from by omega,
      TM.run_add,
      PvsNP.SeekTableV3TM.seekTable_reach (xs.reverse ++ a :: ys) (some V3Sym.start) []
        (c :: M) (seek_zone xs ys a hxs hxsE haE han hys) (by intro h; cases h)
        (by intro h; cases h),
      PvsNP.SeekTableV3TM.run_one,
      PvsNP.SeekTableV3TM.step_scan_endSt_cons
        ((xs.reverse ++ a :: ys).reverse ++ [some V3Sym.start]) c M]
    simp [List.cons_append]
  rw [hpast]
  intro h
  cases h

/-- **主定理 3**：整条带子一字不改。 -/
theorem rewindThenSeek_tape_eq (xs ys : List Γ) (a c : Γ) (M : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (hxsE : ∀ x ∈ xs, x ≠ some V3Sym.endSt)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) (haE : a ≠ some V3Sym.endSt)
    (hys : ∀ y ∈ ys, y ≠ some V3Sym.endSt ∧ y ≠ none) :
    tapeΓ (Q := St) (rewindThenSeek.run ((xs.length + 2) + 1 + ((xs.reverse ++ a :: ys).length + 3))
        (PvsNP.SeqTM.mapState Sum.inl
          ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
            ys ++ some V3Sym.endSt :: c :: M⟩))
      = tapeΓ (Q := St) (PvsNP.SeqTM.mapState Sum.inl
          ⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
            ys ++ some V3Sym.endSt :: c :: M⟩) := by
  rw [core xs ys a c M ((xs.reverse ++ a :: ys).length + 3) hxs ha han]
  rw [← seek_right_form xs ys a c M]
  simp only [tapeΓ_mapState]
  have hA : tapeΓ (PvsNP.SeekTableV3TM.seekTableTM.run
        ((xs.reverse ++ a :: ys).length + 3)
        ⟨PvsNP.SeekTableV3TM.St.scan, [], some V3Sym.start,
          (xs.reverse ++ a :: ys) ++ some V3Sym.endSt :: c :: M⟩)
      = tapeΓ (⟨PvsNP.SeekTableV3TM.St.scan, [], some V3Sym.start,
          (xs.reverse ++ a :: ys) ++ some V3Sym.endSt :: c :: M⟩
            : Cfg PvsNP.SeekTableV3TM.St Γ) :=
    PvsNP.SeekTableV3TM.seekTable_tape_eq (xs.reverse ++ a :: ys) (some V3Sym.start) [] c M
      (seek_zone xs ys a hxs hxsE haE han hys) (by intro h; cases h) (by intro h; cases h)
  have hB : tapeΓ (⟨PvsNP.SeekTableV3TM.St.scan, [], some V3Sym.start,
        (xs.reverse ++ a :: ys) ++ some V3Sym.endSt :: c :: M⟩
          : Cfg PvsNP.SeekTableV3TM.St Γ)
      = tapeΓ (⟨PvsNP.RewindV3TM.St.done, [], some V3Sym.start,
          (xs.reverse ++ a :: ys) ++ some V3Sym.endSt :: c :: M⟩
            : Cfg PvsNP.RewindV3TM.St Γ) := rfl
  have hC : tapeΓ (⟨PvsNP.RewindV3TM.St.done, [], some V3Sym.start,
        (xs.reverse ++ a :: ys) ++ some V3Sym.endSt :: c :: M⟩
          : Cfg PvsNP.RewindV3TM.St Γ)
      = tapeΓ (⟨PvsNP.RewindV3TM.St.go, xs ++ some V3Sym.start :: [], a,
          ys ++ some V3Sym.endSt :: c :: M⟩ : Cfg PvsNP.RewindV3TM.St Γ) := by
    rw [seek_right_form xs ys a c M]
    rw [← rewind_phase xs ys a c M hxs ha han]
    exact PvsNP.RewindV3TM.rewindV3_tape_eq xs a [] (ys ++ some V3Sym.endSt :: c :: M) hxs ha han
  rw [hA, hB, hC]

/-! ## 4. 小测（`decide`，非 `native_decide`） -/

/-- `xs = []`、`a = b 0`、`ys = []`：2 + 1 + 4 = 7 步，落点 `hd`。 -/
example :
    (rewindThenSeek.run 7
        ((PvsNP.SeqTM.mapState Sum.inl
          (⟨PvsNP.RewindV3TM.St.go, [some V3Sym.start], some (V3Sym.b 0),
            [some V3Sym.endSt, some V3Sym.hd]⟩ : Cfg PvsNP.RewindV3TM.St Γ) : Cfg St Γ))).state
      = Sum.inr PvsNP.SeekTableV3TM.St.done := by decide

example :
    rewindThenSeek.run 7
        ((PvsNP.SeqTM.mapState Sum.inl
          (⟨PvsNP.RewindV3TM.St.go, [some V3Sym.start], some (V3Sym.b 0),
            [some V3Sym.endSt, some V3Sym.hd]⟩ : Cfg PvsNP.RewindV3TM.St Γ) : Cfg St Γ))
      = (PvsNP.SeqTM.mapState Sum.inr
          (⟨PvsNP.SeekTableV3TM.St.done,
            [some V3Sym.endSt, some (V3Sym.b 0), some V3Sym.start], some V3Sym.hd, []⟩
              : Cfg PvsNP.SeekTableV3TM.St Γ) : Cfg St Γ) := by decide

#print axioms rewindThenSeek_run
#print axioms rewindThenSeek_steps
#print axioms rewindThenSeek_tape_eq

end V3PhaseDemo
end PvsNP
