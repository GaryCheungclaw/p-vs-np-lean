/-
# L175 · `step6` 选择段收口：左支 + stay 支 + 派发器

**新文件**（不改任何已存在 `.lean`）。依赖 `PvsNP/UniversalStep6Select.lean`（L174：判据证否 + 帧引理 + 右支）。

## 本文件机检

1. **统一入口**：一台 `selTM k d`（`d : Step6Dir` 参数化）——入口态恒为 `selEntry k`，
   一步跳到 `selTarget k d`（三支各自的规范入口态），**带子逐字不动**。
   这就是「按方向标签把入口塞进正确 summand」的机器：`d` = δ 引擎算出的方向（状态标签），
   **带子不参与判据**（L174 已证否纯带子判据 `select_tape_ambiguous`）。
2. **三支各自接线**（全部机检）：
   - `selTM_into_right_run` / `step6_sel_right`（右；复用 L174 `selRight_into_right_run`）
   - `selTM_into_left_run` / `step6_sel_left`（左；镜像，接 `step6TM_run_left`）
   - `selTM_into_stay_run` / `step6_sel_stay`（stay；接 `step6TM_run_stay`，多一层带形即入口本身）
3. **派发器 `step6_sel_run`**：`d` 参数化的一条，`1 + K6steps d w n m` 步。
   另有 `step6_sel_run_right/left/stay` 三条 `d` 已定死的实例，直接把「选择 1 步 + 支内全程」
   合成一条 `run (K6steps …) ((selTM k d).run 1 ⟨入口⟩) = 出口`。

零 sorry / 零 admit / 零新 axiom。**选择段步数增量 = +1**（全部三支相同）。
-/
import PvsNP.UniversalStep6Select

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace UnivStep6Sel175

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym
open PvsNP.UnivDelta
open PvsNP.UnivSymRecode
open PvsNP.UnivStep6Budget
open PvsNP.UnivStep6Asm169
open PvsNP.UnivStep6Sel174

/-! ## §1 统一入口：一个 start、三个 target（按 `dir` 选） -/

/-- 选择段的入口态（三支共用同一个入口）。 -/
def selEntry (k : ℕ) : Step6Q k := Sum.inl (Sum.inr (0 : Fin 2))

/-- 不可达的拒绝态（与 `selEntry`、`selTarget` 都不同 ⇒ 入口不停机）。 -/
def selDrain (k : ℕ) : Step6Q k := Sum.inl (Sum.inr (1 : Fin 2))

/-- **派发目标**：方向标签 → 该支的规范入口态。
`right` / `left` 的 `Fin 10` 的 `0` 即 `rw6`/`lw6` 的入口状态；`stay` 的 `DSt.go1 0` 即 `ea6` 的入口状态
（也就是 `step6TM` 的 `start`）。 -/
def selTarget (k : ℕ) : Step6Dir → Step6Q k
  | .right => Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)))
  | .left  => Sum.inr (Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10))))
  | .stay  => Sum.inr (Sum.inr (Sum.inl (DSt.go1 0)))

theorem selTarget_right_eq (k : ℕ) : selTarget k .right = selAcc k := rfl

theorem selTarget_left_eq (k : ℕ) :
    selTarget k .left
      = (Sum.inr (Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)))) : Step6Q k) := rfl

theorem selTarget_stay_eq (k : ℕ) :
    selTarget k .stay = (Sum.inr (Sum.inr (Sum.inl (DSt.go1 0))) : Step6Q k) := rfl

/-- `selEntry ≠ selTarget .right`（内层 `Sum.inr 0` vs `Sum.inl _`）。 -/
theorem selEntry_ne_right (k : ℕ) : selEntry k ≠ selTarget k .right := by
  intro h
  simp only [selEntry, selTarget] at h
  exact Sum.inr_ne_inl (Sum.inl.inj h)

/-- `selEntry ≠ selTarget d`：外层 `Sum.inl` 对上 `left`/`stay` 的 `Sum.inr`；
`right` 走内层。 -/
theorem selEntry_ne_selTarget (k : ℕ) (d : Step6Dir) : selEntry k ≠ selTarget k d := by
  cases d with
  | stay =>
    intro h
    simp only [selEntry, selTarget] at h
    exact Sum.inl_ne_inr h
  | right => exact selEntry_ne_right k
  | left =>
    intro h
    simp only [selEntry, selTarget] at h
    exact Sum.inl_ne_inr h

/-- `selEntry ≠ selDrain`。 -/
theorem selEntry_ne_drain (k : ℕ) : selEntry k ≠ selDrain k := by
  intro h
  simp only [selEntry, selDrain] at h
  exact absurd (Sum.inr.inj (Sum.inl.inj h)) (by decide)

/-! ## §2 派发机器 `selTM` -/

/-- **★ 选择段**：任意状态、任意符号一步跳到 `selTarget k d`，带子原地不动。 -/
def selTM (k : ℕ) (d : Step6Dir) : TM (Step6Q k) Sym6 where
  start := selEntry k
  accept := selTarget k d
  reject := selDrain k
  blank := z0
  inp := fun b => f6 (some b)
  δ := fun _ a => (selTarget k d, a, Dir.stay)

/-- 入口态不停机。 -/
theorem selTM_not_halted (k : ℕ) (d : Step6Dir) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    ¬ (selTM k d).halted (⟨selEntry k, l, a, r⟩ : Cfg (Step6Q k) Sym6) := by
  rw [TM.halted]
  rintro (h | h)
  · exact selEntry_ne_selTarget k d h
  · exact selEntry_ne_drain k h

/-- **★ 一步选择**：入口态 + 任意带子 → `selTarget k d` + **同一条带子**。 -/
theorem selTM_run_one (k : ℕ) (d : Step6Dir) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (selTM k d).run 1 ⟨selEntry k, l, a, r⟩ = ⟨selTarget k d, l, a, r⟩ := by
  show (selTM k d).step ⟨selEntry k, l, a, r⟩ = ⟨selTarget k d, l, a, r⟩
  rw [TM.step, if_neg (selTM_not_halted k d l a r)]
  rfl

/-! ## §3 三支接线：`selTarget` 就是各支 `step6TM_run_*` 的入口态 -/

/-- **右支入口 → 右支出**（复用 L174）。 -/
theorem selTM_into_right_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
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
        ⟨selTarget k .right, bs ++ (mkA :: rest), b, mkB :: p0⟩
      = ⟨Sum.inl (Sum.inr 1), c2.left, mkA, c2.right⟩ := by
  rw [selTarget_right_eq]
  exact selRight_into_right_run U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2

/-- **左支入口 → 左支出**（镜像右支，接 `step6TM_run_left`）。 -/
theorem selTM_into_left_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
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
        ⟨selTarget k .left, mkA :: p0, b, bs ++ (mkB :: rest)⟩
      = ⟨Sum.inr (Sum.inl (Sum.inr 1)), c2.left, mkA, c2.right⟩ := by
  rw [selTarget_left_eq]
  exact step6TM_run_left U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2

/-- **stay 支入口 → stay 支出**（`selTarget .stay` 就是 `step6TM` 的 `start`，逐字）。 -/
theorem selTM_into_stay_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    (step6TM U w).run (K6steps .stay w 0 0)
        ⟨selTarget k .stay, pre.map f6, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: post.map f6⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr 1)),
          ((bitsList w (entryOf U q a)).map f6).reverse ++ pre.map f6, mkA, post.map f6⟩ := by
  rw [selTarget_stay_eq]
  exact step6TM_run_stay U q a d0 he he' hq ha pre post

/-! ## §4 派发器：`step6_sel_run`（`d` 参数化，1 + K6steps 步） -/

/-- **★★ 派发器（通用）**：先 `selTM` 跑 1 步把入口送进 `d` 对应的 summand，再交给 `step6TM`
跑 `K6steps d w n m` 步。三支的出口只由 `cout` 参数带，支内义务由 `h` 提供。
**选择段步数增量 = +1**（与支无关）。 -/
theorem step6_sel_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    (l : List Sym6) (a : Sym6) (r : List Sym6) (n m : ℕ)
    {cout : Cfg (Step6Q k) Sym6}
    (h : (step6TM U w).run (K6steps d w n m) ⟨selTarget k d, l, a, r⟩ = cout) :
    (step6TM U w).run (K6steps d w n m) ((selTM k d).run 1 ⟨selEntry k, l, a, r⟩) = cout := by
  rw [selTM_run_one]
  exact h

/-- **★★ 右支实例**：选择 1 步 + 右支 `2|bs|+m+7` 步。 -/
theorem step6_sel_run_right {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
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
        ((selTM k .right).run 1 ⟨selEntry k, bs ++ (mkA :: rest), b, mkB :: p0⟩)
      = ⟨Sum.inl (Sum.inr 1), c2.left, mkA, c2.right⟩ := by
  exact step6_sel_run U .right _ b _ bs.length m
    (selTM_into_right_run U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2)

/-- **★★ 左支实例**：选择 1 步 + 左支 `2|bs|+m+7` 步。 -/
theorem step6_sel_run_left {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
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
        ((selTM k .left).run 1 ⟨selEntry k, mkA :: p0, b, bs ++ (mkB :: rest)⟩)
      = ⟨Sum.inr (Sum.inl (Sum.inr 1)), c2.left, mkA, c2.right⟩ := by
  exact step6_sel_run U .left (mkA :: p0) b (bs ++ (mkB :: rest)) bs.length m
    (selTM_into_left_run U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2)

/-- **★★ stay 支实例**：选择 1 步 + stay `7w+5` 步。 -/
theorem step6_sel_run_stay {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    (step6TM U w).run (K6steps .stay w 0 0)
        ((selTM k .stay).run 1 ⟨selEntry k, pre.map f6, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: post.map f6⟩)
      = ⟨Sum.inr (Sum.inr (Sum.inr 1)),
          ((bitsList w (entryOf U q a)).map f6).reverse ++ pre.map f6, mkA, post.map f6⟩ := by
  exact step6_sel_run U .stay _ (f6 (some true)) _ 0 0
    (selTM_into_stay_run U q a d0 he he' hq ha pre post)

end UnivStep6Sel175
end PvsNP

#print axioms PvsNP.UnivStep6Sel175.selTM_run_one
#print axioms PvsNP.UnivStep6Sel175.selTM_into_right_run
#print axioms PvsNP.UnivStep6Sel175.selTM_into_left_run
#print axioms PvsNP.UnivStep6Sel175.selTM_into_stay_run
#print axioms PvsNP.UnivStep6Sel175.step6_sel_run
#print axioms PvsNP.UnivStep6Sel175.step6_sel_run_right
#print axioms PvsNP.UnivStep6Sel175.step6_sel_run_left
#print axioms PvsNP.UnivStep6Sel175.step6_sel_run_stay
