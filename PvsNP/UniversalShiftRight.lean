import PvsNP.UniversalShiftCfg
import PvsNP.UniversalShiftAsym
import PvsNP.UniversalSymRecode
import PvsNP.Seq

/-!
# L112 · 镜像移位机 `asymShiftR`（块**右移**）+ `symRecode → asymShiftR` 两件套并联样板

L97（`PvsNP/UniversalShiftAsym.lean`）造了 `asymShift`：`mkA … mkB` 夹住的块 `b :: bs`
**左移一格**（扫右停 `mkB`、搬左停 `mkA`），`2|bs|+4` 步。它「诚实条目 2」自认
**镜像机 `asymShiftR`（块右移）未建**。本文件补这一块：

## §1 带子镜像的通用构造

* `flipDir`：方向翻转 `left ↔ right`，`stay` 不动。
* `mirrorCfg`：配置镜像 `⟨q, left, a, right⟩ ↦ ⟨q, right, a, left⟩`
  （物理带 `left.reverse ++ [a] ++ right` 取逆 = `right.reverse ++ [a] ++ left`，
  而 `left` 本就是「离头最近在前」，故两侧列表**不反转**、只互换）。
* `TM.mirror`：逐字镜像机——每个转移方向翻转，其余（含接受/拒绝态、空白、输入编码）不动。

**核心引理** `TM.mirror_run`：`mirror M` 跑 `n` 步在镜像带上的结果 = 原机跑 `n` 步结果的镜像。
这是「逐字镜像」的严格机检版本——`asymShiftR` 的全部性质由它**一次推导**，不重抄结论。

## §2 `asymShiftR` = `asymShift.mirror`

* `asymShiftR_run`：**主定理**，`2|bs|+4` 步（与 `asymShift` **同步数**）。
  落点 = `asymShift_run` 落点的镜像：

  ```
  asymShiftR.run (2|bs|+4) ⟨0, bs ++ (mkB :: rest), b, mkA :: p0⟩
    = ⟨8, (bs ++ [z0]).tailD [] ++ (mkB :: rest), (bs ++ [z0]).headD z0, mkA :: p0⟩
  ```
* `asymShiftR_mirror`：对称性检验（机检），`asymShiftR.run n (mirrorCfg c) = mirrorCfg (asymShift.run n c)`。

**语义（诚实）**：镜像把**物理锚序也翻过来**——输入带是 `rest … mkB | 块 | mkA … p0`
（`mkB` 在左、`mkA` 在右），块**向 `mkA`（右）移一格、左端垫 `z0`**。
这与 L97「扫左停 `mkA`、搬右停 `mkB`」的口头推断**不同**：真正的逐字镜像不会保持
「`mkA` 左 / `mkB` 右」的物理框，而是把它整体反成「`mkB` 左 / `mkA` 右」。
若 S10 的引擎需要的是「同一物理框内块右移」，那不是本文的镜像机，需另造（见 `NOTES_L112_SHIFTR.md` §3）。

## §3 两件套并联样板：`symRecode → asymShiftR`

* `symRecode_to_shiftR_handoff`：`TM.seq (symRecode w) asymShiftR` 跑 `12w+4` 步到
  `symRecode` 接受态，再 `+1` 拍交接——落点 = `⟨Sum.inr asymShiftR.start, 带子一字不动⟩`。
  即「第一段落点 = 第二段起点」，S10 段间接线的样板。
  唯一外挂前提 `hM`：`symRecode` 在其 `12w+4` 步内不提前进 `(0,9)`（见 NOTES §4）。

判据：零 sorry / 零 admit / 零新 axiom；**不改任何已存在 `.lean`**。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PvsNP

/-! ## §1 带子镜像的通用构造 -/

/-- 方向翻转：`left ↔ right`，`stay` 不动。 -/
def flipDir : Dir → Dir
  | Dir.left => Dir.right
  | Dir.right => Dir.left
  | Dir.stay => Dir.stay

@[simp] theorem flipDir_left : flipDir Dir.left = Dir.right := rfl
@[simp] theorem flipDir_right : flipDir Dir.right = Dir.left := rfl
@[simp] theorem flipDir_stay : flipDir Dir.stay = Dir.stay := rfl

/-- 配置镜像：`left`/`right` 互换（两侧列表本身不反转——`left` 是「离头最近在前」，
物理镜像后仍保持这个约定）。 -/
def mirrorCfg {Q Γ : Type} (c : Cfg Q Γ) : Cfg Q Γ :=
  ⟨c.state, c.right, c.head, c.left⟩

@[simp] theorem mirrorCfg_state {Q Γ : Type} (c : Cfg Q Γ) :
    (mirrorCfg c).state = c.state := rfl
@[simp] theorem mirrorCfg_left {Q Γ : Type} (c : Cfg Q Γ) :
    (mirrorCfg c).left = c.right := rfl
@[simp] theorem mirrorCfg_head {Q Γ : Type} (c : Cfg Q Γ) :
    (mirrorCfg c).head = c.head := rfl
@[simp] theorem mirrorCfg_right {Q Γ : Type} (c : Cfg Q Γ) :
    (mirrorCfg c).right = c.left := rfl

theorem mirrorCfg_invol {Q Γ : Type} (c : Cfg Q Γ) : mirrorCfg (mirrorCfg c) = c := rfl

namespace TM
variable {Q : Type} [DecidableEq Q] {Γ : Type}

/-- **镜像机**：每个转移把方向翻转（`left ↔ right`），其余一概不动。 -/
def mirror (M : TM Q Γ) : TM Q Γ where
  start := M.start
  accept := M.accept
  reject := M.reject
  blank := M.blank
  inp := M.inp
  δ := fun q a =>
    match M.δ q a with
    | (q', a', d) => (q', a', flipDir d)

@[simp] theorem mirror_start (M : TM Q Γ) : M.mirror.start = M.start := rfl
@[simp] theorem mirror_accept (M : TM Q Γ) : M.mirror.accept = M.accept := rfl
@[simp] theorem mirror_reject (M : TM Q Γ) : M.mirror.reject = M.reject := rfl
@[simp] theorem mirror_blank (M : TM Q Γ) : M.mirror.blank = M.blank := rfl

theorem mirror_halted (M : TM Q Γ) (c : Cfg Q Γ) :
    M.mirror.halted (mirrorCfg c) ↔ M.halted c := by
  simp [TM.halted, mirrorCfg, TM.mirror]

/-- 移动与镜像交换：镜像机在镜像带上的一步 = 原机一步的镜像。 -/
theorem mirror_move (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    mirrorCfg (M.move s l a r d) = M.mirror.move s r a l (flipDir d) := by
  cases d <;> cases l <;> cases r <;> simp [TM.move, flipDir, mirrorCfg]

/-- 单步交换：`mirror M` 在镜像配置上的单步 = 原机单步的镜像。 -/
theorem mirror_step (M : TM Q Γ) (c : Cfg Q Γ) :
    M.mirror.step (mirrorCfg c) = mirrorCfg (M.step c) := by
  unfold TM.step
  by_cases h : M.halted c
  · have h2 : M.mirror.halted (mirrorCfg c) := (mirror_halted M c).mpr h
    rw [if_pos h2, if_pos h]
  · have h2 : ¬ M.mirror.halted (mirrorCfg c) := fun hh => h ((mirror_halted M c).mp hh)
    rw [if_neg h2, if_neg h]
    rcases hδ : M.δ c.state c.head with ⟨q', a', d⟩
    simp only [mirrorCfg_state, mirrorCfg_head, mirrorCfg_left, mirrorCfg_right]
    simp only [TM.mirror, hδ]
    exact (mirror_move M q' c.left a' c.right d).symm

/-- **逐字镜像（跑级）**：镜像机跑 `n` 步 = 原机跑 `n` 步的镜像。 -/
theorem mirror_run (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.mirror.run n (mirrorCfg c) = mirrorCfg (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show M.mirror.run n (M.mirror.step (mirrorCfg c)) = mirrorCfg (M.run n (M.step c))
    rw [mirror_step M c, ih]

end TM

/-! ## §2 镜像移位机 `asymShiftR` -/

namespace UnivShiftRight

open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivShiftCfg
open PvsNP.UnivShiftAsym
open PvsNP.UnivSymRecode

/-- `asymShift` 的空白符号就是 `z0`。 -/
theorem asymShift_blank : asymShift.blank = z0 := rfl

/-- `dir = left` 引擎需要的**镜像移位机**：`asymShift` 的逐字镜像（方向 `left ↔ right` 对调）。 -/
def asymShiftR : TM (Fin 10) Sym6 := asymShift.mirror

/-- **主定理**：镜像移位，`2|bs|+4` 步（与 `asymShift` **同步数**）。
输入带是 `rest … mkB | b bs | mkA … p0`（`mkB` 左、`mkA` 右），
块 `b :: bs` 向 `mkA`（右）移一格、左端垫 `z0`；头落在移位后块的末格。 -/
theorem asymShiftR_run (b : Sym6) (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    (asymShiftR).run (2 * bs.length + 4)
        ⟨⟨0, by omega⟩, bs ++ (mkB :: rest), b, mkA :: p0⟩
      = ⟨⟨8, by omega⟩, (bs ++ [z0]).tailD [] ++ (mkB :: rest),
          (bs ++ [z0]).headD z0, mkA :: p0⟩ := by
  have h := TM.mirror_run asymShift (2 * bs.length + 4)
    ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩
  rw [asymShift_run b bs rest p0 hbB hbA hbsB hbsA] at h
  simp only [asymShiftR, mirrorCfg] at h ⊢
  exact h

/-- 步数账（与 `asymShift_steps` 逐字相同）。 -/
theorem asymShiftR_steps (n : ℕ) : (n + 1) + (n + 3) = 2 * n + 4 := by omega

/-- **对称性检验（机检）**：镜像机跑 `n` 步 = 原机跑 `n` 步的带子镜像。 -/
theorem asymShiftR_mirror (n : ℕ) (c : Cfg (Fin 10) Sym6) :
    asymShiftR.run n (mirrorCfg c) = mirrorCfg (asymShift.run n c) :=
  TM.mirror_run asymShift n c

/-! ## §3 两件套并联样板：`symRecode → asymShiftR` -/

/-- `symRecode` 与 `asymShiftR` 的空白一致（都是 `0`）：`seq` 接线的必需前提。 -/
theorem blankS_eq_z0 : blankS = z0 := by
  unfold blankS z0
  rfl

/-- **两件套交接样板**：`TM.seq (symRecode w) asymShiftR` 先把 `symRecode` 跑满 `12w+4` 步
落到它的接受态 `(0,9)`，再 `+1` 拍把**一字不动的带子**交给 `asymShiftR.start`。
即「第一段落点 = 第二段起点」（S10 段间接线的接口样板）。

外挂前提 `hM`：`symRecode` 在 `12w+4` 步内不进 `(0,9)`（= 其 accept = reject）——
这是「不提前停」的计数引理，见 `NOTES_L112_SHIFTR.md` §4。 -/
theorem symRecode_to_shiftR_handoff (w : ℕ) (e : PvsNP.UnivFinS1.Ent) (a : Sym6) (l rest : List Sym6)
    (hfit : PvsNP.UnivFinS2.EntFits w e) (hw : 4 ≤ w) (hav : symIdx a + 1 < w)
    (hM : ∀ i < 12 * w + 4,
      ((symRecode w).run i
        ⟨(5 * w, 0), l, (ent6b w e).headD blankS,
          (ent6b w e).tailD [] ++ a :: rest⟩).state ≠ (0, 9)) :
    ((symRecode w).seq asymShiftR).run (12 * w + 4 + 1)
        ⟨Sum.inl (5 * w, 0), l, (ent6b w e).headD blankS,
          (ent6b w e).tailD [] ++ a :: rest⟩
      = ⟨Sum.inr asymShiftR.start, l,
          (ent6b w ⟨e.dst, symIdx a, e.dir⟩).headD blankS,
          (ent6b w ⟨e.dst, symIdx a, e.dir⟩).tailD [] ++ a :: rest⟩ := by
  have hbl : (symRecode w).blank = asymShiftR.blank := by
    simp only [asymShiftR, TM.mirror_blank, asymShift_blank]
    exact blankS_eq_z0
  have h := TM.seq_run_accept_from' (M := symRecode w) (N := asymShiftR) hbl
    ⟨(5 * w, 0), l, (ent6b w e).headD blankS, (ent6b w e).tailD [] ++ a :: rest⟩
    ⟨(0, 9), l, (ent6b w ⟨e.dst, symIdx a, e.dir⟩).headD blankS,
        (ent6b w ⟨e.dst, symIdx a, e.dir⟩).tailD [] ++ a :: rest⟩
    (symRecode_ent6b w e a l rest hfit hw hav)
    (fun i hi => ⟨hM i hi, hM i hi⟩)
    rfl 0
    (by intro i hi; exact absurd hi (by omega))
  simpa only [TM.run] using h

end UnivShiftRight
end PvsNP
