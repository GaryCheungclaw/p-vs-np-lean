/-
# L174 · `step6` 的选择段：判据 + 帧引理 + 右支接线

**新文件**（不改任何已存在 `.lean`）。依赖 `PvsNP/UniversalStep6AssembleL169.lean`（`step6TM` 总装）。

## 本文件机检的三件事

1. **§1 判据的精确形式**：局部（左右各 1 格）标记判据 `nearTag`
   - 在**右支入口**上必然判对（`nearTag_right_entry`）；
   - 在 **stay 入口**上必然判对（`nearTag_stay_entry`，靠 `f6` 像 ≠ `mkA/mkB`）；
   - 在**左支入口且 `bs = []`** 上**判错**（`nearTag_left_misfire`），且两支入口带形族
     **确实相交**（`select_tape_ambiguous`）⇒ **纯带子局部判据不可能成立**（证否，不是含糊话）。
   ⇒ 结论：选择必须由 **δ 引擎算出的方向标签（状态）** 决定，带子只负责帧保持。
2. **§2 帧引理**：`walkTM`（`Fin 3` 状态计数器）右一步再左一步，**带形逐字复原**
   （`walkTM_frame`）；`walk2TM`（`Fin 5`，`col` 计数 0→1→2→3→4）右两步再左两步同样复原
   （`walk2TM_frame`）——这就是 L129 记的账：「块边界在带上不可见，靠状态里计数走」。
3. **§3 右支接线（一支，机检过）**：`selRightTM` 一步把入口状态换成右支入口态
   （`selRight_run_one`），再接 `step6TM_run_right` ⇒ **选择 + 右支全程**
   （`selRight_then_run_right`，步数 `1 + K6steps .right w |bs| m`）。

零 sorry / 零 admit / 零新 axiom。判据全条只依赖 `propext, Classical.choice, Quot.sound`。
-/
import PvsNP.UniversalStep6AssembleL169

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace UnivStep6Sel174

open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym
open PvsNP.UnivStep6Budget
open PvsNP.UnivSymRecode
open PvsNP.UnivStep6Asm169

/-! ## §1 判据：局部标记测试 `nearTag` -/

/-- 局部判据的三种结论。 -/
inductive SelTag where
  | stayT
  | rightT
  | leftT
  deriving DecidableEq, Repr

/-- **判据（局部版）**：只看头格左右各一格。
优先看右邻 = `mkB` ⇒ 右支；否则看左邻 = `mkA` ⇒ 左支；否则 stay。
（优先级是必需的：右支入口恒有右邻 `mkB`。） -/
def nearTag (l r : List Sym6) : SelTag :=
  match r with
  | c :: _ =>
    if c = mkB then SelTag.rightT
    else match l with
         | d :: _ => if d = mkA then SelTag.leftT else SelTag.stayT
         | [] => SelTag.stayT
  | [] =>
    match l with
    | d :: _ => if d = mkA then SelTag.leftT else SelTag.stayT
    | [] => SelTag.stayT

/-- 右支入口带形 ⇒ 判据返回 `rightT`（无条件：右邻就是 `mkB`）。 -/
theorem nearTag_right_entry (bs rest p0 : List Sym6) (b : Sym6) :
    nearTag (bs ++ (mkA :: rest)) (mkB :: p0) = SelTag.rightT := by
  simp [nearTag]

/-- 一般「无标记」判据：左右邻都不是 `mkA`/`mkB` ⇒ `stayT`。 -/
theorem nearTag_eq_stay (l r : List Sym6)
    (hr : ∀ c, r.head? = some c → c ≠ mkB)
    (hl : ∀ d, l.head? = some d → d ≠ mkA) :
    nearTag l r = SelTag.stayT := by
  cases r with
  | nil =>
    cases l with
    | nil => rfl
    | cons d t =>
      exact if_neg (hl d rfl)
  | cons c t =>
    have hc : ¬ (c = mkB) := fun h => hr c rfl h
    cases l with
    | nil =>
      simpa [nearTag] using
        (if_neg hc : (if c = mkB then SelTag.rightT else SelTag.stayT) = SelTag.stayT)
    | cons d t' =>
      have hd : ¬ (d = mkA) := fun h => hl d rfl h
      rw [nearTag]
      rw [if_neg hc, if_neg hd]

/-- `f6` 像的头格不是 `mkA`。 -/
theorem map_f6_head_ne_mkA (X : List (Option Bool)) :
    ∀ d, (X.map f6).head? = some d → d ≠ mkA := by
  intro d hd
  cases X with
  | nil => simp at hd
  | cons o t =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hd
    exact hd ▸ f6_ne_mkA o

/-- `f6` 像的头格不是 `mkB`。 -/
theorem map_f6_head_ne_mkB (X : List (Option Bool)) :
    ∀ d, (X.map f6).head? = some d → d ≠ mkB := by
  intro d hd
  cases X with
  | nil => simp at hd
  | cons o t =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hd
    exact hd ▸ f6_ne_mkB o

/-- stay 入口带形 ⇒ 判据返回 `stayT`（带子全是 `f6` 像，无 `mkA/mkB`）。 -/
theorem nearTag_stay_entry (pre post bsbits : List (Option Bool)) :
    nearTag (pre.map f6) (bsbits.map f6 ++ f6 (none : Option Bool) :: post.map f6)
      = SelTag.stayT := by
  apply nearTag_eq_stay
  · intro c hc
    cases bsbits with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.head?_cons, Option.some.injEq] at hc
      exact hc ▸ f6_ne_mkB none
    | cons o t =>
      simp only [List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq] at hc
      exact hc ▸ f6_ne_mkB o
  · exact map_f6_head_ne_mkA pre

/-- **★ 判据被证否**：左支入口且 `bs = []` 时，带形是 `⟨mkA :: p0, b, mkB :: rest⟩`，
右邻是 `mkB` ⇒ 局部判据返回 `rightT`（**判错**）。 -/
theorem nearTag_left_misfire (p0 rest : List Sym6) (b : Sym6) :
    nearTag (mkA :: p0) (mkB :: rest) = SelTag.rightT := by
  simp [nearTag]

/-- **★ 两支入口带形族相交**（`bs = []`）：同一个三元组既是右支入口带形，
又是左支入口带形 ⇒ **带子本身不含分支信息**。 -/
theorem select_tape_ambiguous :
    ∃ (L : List Sym6) (a : Sym6) (R : List Sym6),
      (∃ (bs rest p0 : List Sym6), L = bs ++ (mkA :: rest) ∧ R = mkB :: p0) ∧
      (∃ (bs rest p0 : List Sym6), L = mkA :: p0 ∧ R = bs ++ (mkB :: rest)) :=
  ⟨mkA :: [], f6 (some true), mkB :: [],
    ⟨[], [], [], by simp, rfl⟩,
    ⟨[], [], [], rfl, by simp⟩⟩

/-! ## §2 帧引理：走位段前后带形逐字复原

块边界在带上不可见 ⇒ 走位段靠**状态里的计数器**数着走（L129 老账）。
这里给两个机器：1 步去 1 步回（`Fin 3`），2 步去 2 步回（`Fin 5`，`col` 计数）。
`move` 在右端空白处会**写空白**（`TM.move` 的 `[]` 分支），所以「右边至少还有几格」
**必须**作为前提给出——这就是「边界不可见」的形式化后果。 -/

/-- 1 步右 + 1 步左，状态 0→1→2。 -/
def walkTM : TM (Fin 3) Sym6 where
  start := ⟨0, by omega⟩
  accept := ⟨2, by omega⟩
  reject := ⟨2, by omega⟩
  blank := z0
  inp := fun b => f6 (some b)
  δ := fun s a =>
    match (s : ℕ) with
    | 0 => (⟨1, by omega⟩, a, Dir.right)
    | 1 => (⟨2, by omega⟩, a, Dir.left)
    | _ => (⟨2, by omega⟩, a, Dir.stay)

theorem walkTM_c0_ne : (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := by decide
theorem walkTM_c1_ne : (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := by decide

theorem walkTM_step0 (l : List Sym6) (a b : Sym6) (r' : List Sym6) :
    walkTM.step ⟨⟨0, by omega⟩, l, a, b :: r'⟩
      = ⟨⟨1, by omega⟩, a :: l, b, r'⟩ := by
  rw [TM.step,
    if_neg (by rw [TM.halted]; push_neg; exact ⟨walkTM_c0_ne, walkTM_c0_ne⟩)]
  rfl

theorem walkTM_step1 (l : List Sym6) (a b : Sym6) (r' : List Sym6) :
    walkTM.step ⟨⟨1, by omega⟩, a :: l, b, r'⟩
      = ⟨⟨2, by omega⟩, l, a, b :: r'⟩ := by
  rw [TM.step,
    if_neg (by rw [TM.halted]; push_neg; exact ⟨walkTM_c1_ne, walkTM_c1_ne⟩)]
  rfl

/-- **★ 帧引理（2 步版）**：右一步再左一步，`(left, head, right)` **逐字复原**
（只有状态计数器 0 → 2）。前提：右邻非空（`b :: r'`）——边界不可见的形式化代价。 -/
theorem walkTM_frame_parts (l : List Sym6) (a b : Sym6) (r' : List Sym6) :
    (walkTM.run 2 ⟨⟨0, by omega⟩, l, a, b :: r'⟩).left = l
      ∧ (walkTM.run 2 ⟨⟨0, by omega⟩, l, a, b :: r'⟩).head = a
      ∧ (walkTM.run 2 ⟨⟨0, by omega⟩, l, a, b :: r'⟩).right = b :: r'
      ∧ (walkTM.run 2 ⟨⟨0, by omega⟩, l, a, b :: r'⟩).state = ⟨2, by omega⟩ := by
  have h : walkTM.run 2 ⟨⟨0, by omega⟩, l, a, b :: r'⟩
      = ⟨⟨2, by omega⟩, l, a, b :: r'⟩ := by
    show walkTM.step (walkTM.step ⟨⟨0, by omega⟩, l, a, b :: r'⟩) = _
    rw [walkTM_step0, walkTM_step1]
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 带子级帧引理：`tapeOf` 复原。 -/
theorem walkTM_frame (l : List Sym6) (a b : Sym6) (r' : List Sym6) :
    PvsNP.UnivFinS4.tapeOf (walkTM.run 2 ⟨⟨0, by omega⟩, l, a, b :: r'⟩)
      = PvsNP.UnivFinS4.tapeOf
          (⟨⟨0, by omega⟩, l, a, b :: r'⟩ : Cfg (Fin 3) Sym6) := by
  obtain ⟨h1, h2, h3, -⟩ := walkTM_frame_parts l a b r'
  simp only [PvsNP.UnivFinS4.tapeOf, h1, h2, h3]

/-- 2 步右 + 2 步左，`col : Fin 5` 计数 0→1→2→3→4（`col` 就是 L129 的「数着走」）。 -/
def walk2TM : TM (Fin 5) Sym6 where
  start := ⟨0, by omega⟩
  accept := ⟨4, by omega⟩
  reject := ⟨4, by omega⟩
  blank := z0
  inp := fun b => f6 (some b)
  δ := fun s a =>
    match (s : ℕ) with
    | 0 => (⟨1, by omega⟩, a, Dir.right)
    | 1 => (⟨2, by omega⟩, a, Dir.right)
    | 2 => (⟨3, by omega⟩, a, Dir.left)
    | 3 => (⟨4, by omega⟩, a, Dir.left)
    | _ => (⟨4, by omega⟩, a, Dir.stay)

theorem walk2TM_c0 : (⟨0, by omega⟩ : Fin 5) ≠ ⟨4, by omega⟩ := by decide
theorem walk2TM_c1 : (⟨1, by omega⟩ : Fin 5) ≠ ⟨4, by omega⟩ := by decide
theorem walk2TM_c2 : (⟨2, by omega⟩ : Fin 5) ≠ ⟨4, by omega⟩ := by decide
theorem walk2TM_c3 : (⟨3, by omega⟩ : Fin 5) ≠ ⟨4, by omega⟩ := by decide

theorem walk2TM_s0 (l : List Sym6) (a b c : Sym6) (r' : List Sym6) :
    walk2TM.step ⟨⟨0, by omega⟩, l, a, b :: c :: r'⟩
      = ⟨⟨1, by omega⟩, a :: l, b, c :: r'⟩ := by
  rw [TM.step, if_neg (by rw [TM.halted]; push_neg; exact ⟨walk2TM_c0, walk2TM_c0⟩)]
  rfl

theorem walk2TM_s1 (l : List Sym6) (a b c : Sym6) (r' : List Sym6) :
    walk2TM.step ⟨⟨1, by omega⟩, a :: l, b, c :: r'⟩
      = ⟨⟨2, by omega⟩, b :: a :: l, c, r'⟩ := by
  rw [TM.step, if_neg (by rw [TM.halted]; push_neg; exact ⟨walk2TM_c1, walk2TM_c1⟩)]
  rfl

theorem walk2TM_s2 (l : List Sym6) (a b c : Sym6) (r' : List Sym6) :
    walk2TM.step ⟨⟨2, by omega⟩, b :: a :: l, c, r'⟩
      = ⟨⟨3, by omega⟩, a :: l, b, c :: r'⟩ := by
  rw [TM.step, if_neg (by rw [TM.halted]; push_neg; exact ⟨walk2TM_c2, walk2TM_c2⟩)]
  rfl

theorem walk2TM_s3 (l : List Sym6) (a b c : Sym6) (r' : List Sym6) :
    walk2TM.step ⟨⟨3, by omega⟩, a :: l, b, c :: r'⟩
      = ⟨⟨4, by omega⟩, l, a, b :: c :: r'⟩ := by
  rw [TM.step, if_neg (by rw [TM.halted]; push_neg; exact ⟨walk2TM_c3, walk2TM_c3⟩)]
  rfl

/-- **★ 帧引理（4 步版，`col` 计数）**：右两步再左两步，带形逐字复原。
前提：右边**至少两格**（`b :: c :: r'`）——块边界不可见，只能靠计数走。 -/
theorem walk2TM_frame_parts (l : List Sym6) (a b c : Sym6) (r' : List Sym6) :
    (walk2TM.run 4 ⟨⟨0, by omega⟩, l, a, b :: c :: r'⟩).left = l
      ∧ (walk2TM.run 4 ⟨⟨0, by omega⟩, l, a, b :: c :: r'⟩).head = a
      ∧ (walk2TM.run 4 ⟨⟨0, by omega⟩, l, a, b :: c :: r'⟩).right = b :: c :: r'
      ∧ (walk2TM.run 4 ⟨⟨0, by omega⟩, l, a, b :: c :: r'⟩).state = ⟨4, by omega⟩ := by
  have h : walk2TM.run 4 ⟨⟨0, by omega⟩, l, a, b :: c :: r'⟩
      = ⟨⟨4, by omega⟩, l, a, b :: c :: r'⟩ := by
    show walk2TM.step (walk2TM.step (walk2TM.step (walk2TM.step
      ⟨⟨0, by omega⟩, l, a, b :: c :: r'⟩))) = _
    rw [walk2TM_s0, walk2TM_s1, walk2TM_s2, walk2TM_s3]
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem walk2TM_frame (l : List Sym6) (a b c : Sym6) (r' : List Sym6) :
    PvsNP.UnivFinS4.tapeOf (walk2TM.run 4 ⟨⟨0, by omega⟩, l, a, b :: c :: r'⟩)
      = PvsNP.UnivFinS4.tapeOf
          (⟨⟨0, by omega⟩, l, a, b :: c :: r'⟩ : Cfg (Fin 5) Sym6) := by
  obtain ⟨h1, h2, h3, -⟩ := walk2TM_frame_parts l a b c r'
  simp only [PvsNP.UnivFinS4.tapeOf, h1, h2, h3]

/-! ## §3 右支接线：选择 = 一步把入口状态换成右支入口态（带子不动） -/

/-- 选择态（方向标签：这里用 `WireQ` 的 `Fin 2` summand 记「刚判定为右」）。 -/
def selStart (k : ℕ) : Step6Q k := Sum.inl (Sum.inr (0 : Fin 2))

/-- 右支规范入口态 = `step6TM_run_right` 的入口状态（`Fin 10` 的 `0`）。 -/
def selAcc (k : ℕ) : Step6Q k := Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)))

/-- 不可达的拒绝态（与 `selStart` 区分开，保证入口不停机）。 -/
def selRej (k : ℕ) : Step6Q k := Sum.inl (Sum.inr (1 : Fin 2))

/-- **选择段（右支）**：任意状态、任意符号都一步跳到右支入口态，带子原地不动。 -/
def selRightTM (k : ℕ) : TM (Step6Q k) Sym6 where
  start := selStart k
  accept := selAcc k
  reject := selRej k
  blank := z0
  inp := fun b => f6 (some b)
  δ := fun _ a => (selAcc k, a, Dir.stay)

/-- `selStart ≠ selAcc`。 -/
theorem selStart_ne_acc (k : ℕ) : selStart k ≠ selAcc k := by
  intro h
  simp only [selStart, selAcc] at h
  have h1 : ((Sum.inr (0 : Fin 2)) : WireQ)
      = (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)) : WireQ) :=
    Sum.inl.inj h
  exact Sum.inr_ne_inl h1

/-- `selStart ≠ selRej`。 -/
theorem selStart_ne_rej (k : ℕ) : selStart k ≠ selRej k := by
  intro h
  simp only [selStart, selRej] at h
  have h1 : (0 : Fin 2) = 1 := Sum.inr.inj (Sum.inl.inj h)
  exact absurd h1 (by decide)

/-- 入口态不停机。 -/
theorem selRight_not_halted (k : ℕ) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    ¬ (selRightTM k).halted (⟨selStart k, l, a, r⟩ : Cfg (Step6Q k) Sym6) := by
  rw [TM.halted]
  rintro (h | h)
  · exact selStart_ne_acc k h
  · exact selStart_ne_rej k h

/-- **★ 一步选择**：入口态 + 任意带子 → 右支入口态 + **同一条带子**（帧平凡保持）。 -/
theorem selRight_run_one (k : ℕ) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (selRightTM k).run 1 ⟨selStart k, l, a, r⟩ = ⟨selAcc k, l, a, r⟩ := by
  show (selRightTM k).step ⟨selStart k, l, a, r⟩ = ⟨selAcc k, l, a, r⟩
  rw [TM.step, if_neg (selRight_not_halted k l a r)]
  rfl

theorem selAcc_eq (k : ℕ) :
    selAcc k = (Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10))) : Step6Q k) := rfl

/-- **★ 右支入口 → 右支出口**：`selAcc` 就是 `step6TM_run_right` 的入口态（逐字）。 -/
theorem selRight_into_right_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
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
        ⟨selAcc k, bs ++ (mkA :: rest), b, mkB :: p0⟩
      = ⟨Sum.inl (Sum.inr 1), c2.left, mkA, c2.right⟩ := by
  show (step6TM U w).run (K6steps .right w bs.length m)
      ⟨(Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10))) : Step6Q k),
        bs ++ (mkA :: rest), b, mkB :: p0⟩ = _
  exact step6TM_run_right U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2

/-- **★★ 端到端（一支）：选择 1 步 + 右支全程。**
选择段先跑 1 步（`selRightTM`：状态 → 右支入口态，带子不动），再交给 `step6TM` 跑
`K6steps .right w |bs| m` 步到右支出口。两台机串联，总步数 `1 + K6steps`；
选择段占 1 个状态（`selStart`），而 `K6b` 的状态账里已预留 `+2`，够用。 -/
theorem selRight_then_run_right {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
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
        ((selRightTM k).run 1 ⟨selStart k, bs ++ (mkA :: rest), b, mkB :: p0⟩)
      = ⟨Sum.inl (Sum.inr 1), c2.left, mkA, c2.right⟩ := by
  rw [selRight_run_one]
  exact selRight_into_right_run U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2

end UnivStep6Sel174
end PvsNP

#print axioms PvsNP.UnivStep6Sel174.nearTag_right_entry
#print axioms PvsNP.UnivStep6Sel174.nearTag_stay_entry
#print axioms PvsNP.UnivStep6Sel174.nearTag_left_misfire
#print axioms PvsNP.UnivStep6Sel174.select_tape_ambiguous
#print axioms PvsNP.UnivStep6Sel174.walkTM_frame
#print axioms PvsNP.UnivStep6Sel174.walk2TM_frame
#print axioms PvsNP.UnivStep6Sel174.selRight_run_one
#print axioms PvsNP.UnivStep6Sel174.selRight_into_right_run
#print axioms PvsNP.UnivStep6Sel174.selRight_then_run_right
