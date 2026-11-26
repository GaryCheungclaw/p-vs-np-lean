import PvsNP.StepOneStep

/-!
# T9 · 总装第二批：镜像格刷新机 + 轮间回游标 + `hlink` 的精确缺口

上一批（`PvsNP/T9Loop.lean`）把「相邻两趟首尾接得上」当成前提 `hlink`。本文件补三件：

1. **镜像格刷新机**（`markMirror` + `slotWriteS`）：`oneStep` 只把状态槽换成镜像格里的 `m`，
   镜像格自己**没被更新**（`T9Loop.oneStep_mirror_stable`）。这里造一台「走到镜像格、
   把它的 `z` 涂成 `x`、再用 `slotWriteS`（`eraseSlot ▸ pushSlot ▸ copyRun`，边界 `s`）
   把新状态 `m'` 写进去」的机器：`mm_run`（`markMirror` 段）+ `mirrorWrite_run`（两段合起来）。
2. **轮间回游标**（`seekSlot`）：刷新完毕时头停在源段的 `z` 上（深在右边），下一趟要从
   状态格第一个 `o` 起步。`sk_run` 证出口**逐字**是「状态格第一个 `o` + 左文 `s :: L`」，
   并且顺手把新镜像格的 `x` 收成 `z`（于是那一格逐字变回 `encCellW W m'`）。
3. **`hlink` 的精确缺口**：`oneStepOut` 的格子串末格是 `(k, true)`（头格画在**最后一格**），
   而 `oneStepIn` 要求格子串是 `(m',false) :: A' ++ (a',true) :: (v',false) :: []`
   （头格**后面**还要一格写目标）。这两件事在纯列表层面**不可能相等**：
   `hlink_gap` 用 `decCellsAuxW` 的往返 + 末元比对把它证成一条否定定理。
   于是 `hlink` 不是「再证一步就成」，而是**需要查表阶段补一格**——缺口写清楚。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9B2

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps oneStep_run
  oneStep_run_state slotWriteS swsSteps slotWriteS_run slotWriteS_run_state eraseSlot)
open PvsNP.Carry (slotOut)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

/-! ## 1. 镜像格标记机 `markMirror`

入口：`s │ 状态格(o^(m+1) z w^fill) │ s │ 镜像格(o^(m+1) z w^fill) │ s │ encU m' │ R`
（左边 `s :: L` 之外任意）。

机器只做两件事：数过状态格（`o` 走、`z` 换相、`w` 走、`s` 走），到镜像格的 `z` 上
把它涂成 `x`。出口正好是 `slotWriteS` 的入口（头站在那格的 `x` 上，源段是紧跟其后的
`w^fill │ s │ encU m'`）。

步数：`mmSteps W m = W + m + 3`（实测见 §5）。
-/

/-- 标记机：`0` 走（只走 `o`，`z` 换相）；`1` 走 `o/w/s` 并在 `z` 上涂 `x`；
`2` 接受、`3` 拒绝。 -/
def markMirror : TM (Fin 4) ΓL where
  start := 0
  accept := 2
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 4) then
      (if g = o then ((0 : Fin 4), o, Dir.right)
       else if g = z then ((1 : Fin 4), z, Dir.right)
       else ((3 : Fin 4), g, Dir.stay))
    else if q = (1 : Fin 4) then
      (if g = o then ((1 : Fin 4), o, Dir.right)
       else if g = w then ((1 : Fin 4), w, Dir.right)
       else if g = s then ((1 : Fin 4), s, Dir.right)
       else if g = z then ((2 : Fin 4), x, Dir.stay)
       else ((3 : Fin 4), g, Dir.stay))
    else (q, g, Dir.stay)

theorem markMirror_accept : markMirror.accept = (2 : Fin 4) := rfl
theorem markMirror_reject : markMirror.reject = (3 : Fin 4) := rfl

/-! ### 1.1 单步 -/

theorem mm_step_o (L : List ΓL) (b : ΓL) (R : List ΓL) :
    markMirror.step ⟨(0 : Fin 4), L, o, b :: R⟩ = ⟨(0 : Fin 4), o :: L, b, R⟩ := by
  simp [TM.step, TM.halted, markMirror, TM.move]

theorem mm_step_z0 (L : List ΓL) (b : ΓL) (R : List ΓL) :
    markMirror.step ⟨(0 : Fin 4), L, z, b :: R⟩ = ⟨(1 : Fin 4), z :: L, b, R⟩ := by
  simp [TM.step, TM.halted, markMirror, TM.move]

theorem mm_step_1o (L : List ΓL) (b : ΓL) (R : List ΓL) :
    markMirror.step ⟨(1 : Fin 4), L, o, b :: R⟩ = ⟨(1 : Fin 4), o :: L, b, R⟩ := by
  simp [TM.step, TM.halted, markMirror, TM.move]

theorem mm_step_1s (L : List ΓL) (b : ΓL) (R : List ΓL) :
    markMirror.step ⟨(1 : Fin 4), L, s, b :: R⟩ = ⟨(1 : Fin 4), s :: L, b, R⟩ := by
  have h1 : s ≠ o := by decide
  have h2 : s ≠ w := by decide
  simp [TM.step, TM.halted, markMirror, TM.move, h1, h2]

theorem mm_step_1w (L : List ΓL) (b : ΓL) (R : List ΓL) :
    markMirror.step ⟨(1 : Fin 4), L, w, b :: R⟩ = ⟨(1 : Fin 4), w :: L, b, R⟩ := by
  have h1 : w ≠ o := by decide
  simp [TM.step, TM.halted, markMirror, TM.move, h1]

theorem mm_step_fin (L : List ΓL) (X : List ΓL) :
    markMirror.step ⟨(1 : Fin 4), L, z, X⟩ = ⟨(2 : Fin 4), L, x, X⟩ := by
  have h1 : z ≠ o := by decide
  have h2 : z ≠ w := by decide
  have h3 : z ≠ s := by decide
  simp [TM.step, TM.halted, markMirror, TM.move, h1, h2, h3]

/-- `replicate` 里全是那个符号。 -/
theorem eq_of_mem_replicate {α : Type} {n : ℕ} {a c : α} (h : c ∈ List.replicate n a) : c = a := by
  simp only [List.mem_replicate] at h
  exact h.2

/-- 簿记：`replicate (n+1) c ++ l = replicate n c ++ c :: l`。 -/
theorem rep_succ_cons (n : ℕ) (c : ΓL) (l : List ΓL) :
    List.replicate (n + 1) c ++ l = List.replicate n c ++ c :: l := by
  rw [List.replicate_succ, List.cons_append, PvsNP.replicate_append_cons]

/-- 簿记：`replicate n c ++ c :: l = replicate (n+1) c ++ l`。 -/
theorem rep_cons_succ (n : ℕ) (c : ΓL) (l : List ΓL) :
    List.replicate n c ++ c :: l = List.replicate (n + 1) c ++ l :=
  (rep_succ_cons n c l).symm

/-- 单步（右文任意）：`z` 换相进 `1`。 -/
theorem mm_step_z0_g (L : List ΓL) (X : List ΓL) :
    markMirror.step ⟨(0 : Fin 4), L, z, X⟩
      = ⟨(1 : Fin 4), z :: L, X.headD z, X.tailD []⟩ := by
  cases X with
  | nil => exact mm_step_z0 L z []
  | cons b R => exact mm_step_z0 L b R

/-! ### 1.2 走一段（泛型：`0` 相只走 `o`，`1` 相走 `{o,w,s}`） -/

/-- **`0` 相走 `o`**：头在 `o` 上、右边 `t ++ X`（`t` 全是 `o`），跑 `|t| + 1` 步
（把头上那个 `o` 也数掉），头落到 `X` 的第一个符号上。 -/
theorem mm_walk0 : ∀ (t : List ΓL), (∀ c ∈ t, c = o) →
    ∀ (L : List ΓL) (g : ΓL), g = o → ∀ (X : List ΓL),
      markMirror.run (t.length + 1) ⟨(0 : Fin 4), L, g, t ++ X⟩
        = ⟨(0 : Fin 4), t.reverse ++ g :: L, X.headD z, X.tailD []⟩
  | [], _, L, g, hg, X => by
    subst hg
    cases X with
    | nil => rfl
    | cons b R => exact mm_step_o L b R
  | c :: t', hall, L, g, hg, X => by
    have hc : c = o := hall c (by simp)
    subst hc
    have ht : ∀ d ∈ t', d = o := fun d hd => hall d (by simp [hd])
    show markMirror.run (t'.length + 2) ⟨(0 : Fin 4), L, g, o :: (t' ++ X)⟩ = _
    rw [show t'.length + 2 = 1 + (t'.length + 1) by omega, TM.run_add]
    have hstep : markMirror.run 1 ⟨(0 : Fin 4), L, g, o :: (t' ++ X)⟩
        = ⟨(0 : Fin 4), g :: L, o, t' ++ X⟩ := by
      rcases hg with rfl
      exact mm_step_o L o (t' ++ X)
    rw [hstep, mm_walk0 t' ht (g :: L) o rfl X]
    simp [List.reverse_cons, List.append_assoc, List.cons_append]

/-- **`1` 相走 `{o,w,s}`**：头在 `g ∈ {o,w,s}` 上、右边 `t ++ X`（`t` 的符号都在 `{o,w,s}`），
跑 `|t| + 1` 步，头落到 `X` 的第一个符号上。 -/
theorem mm_walk1 : ∀ (t : List ΓL), (∀ c ∈ t, c = o ∨ c = w ∨ c = s) →
    ∀ (L : List ΓL) (g : ΓL), (g = o ∨ g = w ∨ g = s) → ∀ (X : List ΓL),
      markMirror.run (t.length + 1) ⟨(1 : Fin 4), L, g, t ++ X⟩
        = ⟨(1 : Fin 4), t.reverse ++ g :: L, X.headD z, X.tailD []⟩
  | [], _, L, g, hg, X => by
    rcases hg with rfl | rfl | rfl
    · cases X with
      | nil => exact mm_step_1o L z []
      | cons b R => exact mm_step_1o L b R
    · cases X with
      | nil => exact mm_step_1w L z []
      | cons b R => exact mm_step_1w L b R
    · cases X with
      | nil => exact mm_step_1s L z []
      | cons b R => exact mm_step_1s L b R
  | c :: t', hall, L, g, hg, X => by
    have hc : c = o ∨ c = w ∨ c = s := hall c (by simp)
    have ht : ∀ d ∈ t', d = o ∨ d = w ∨ d = s := fun d hd => hall d (by simp [hd])
    show markMirror.run (t'.length + 2) ⟨(1 : Fin 4), L, g, c :: (t' ++ X)⟩ = _
    rw [show t'.length + 2 = 1 + (t'.length + 1) by omega, TM.run_add]
    have hstep : markMirror.run 1 ⟨(1 : Fin 4), L, g, c :: (t' ++ X)⟩
        = ⟨(1 : Fin 4), g :: L, c, t' ++ X⟩ := by
      rcases hg with rfl | rfl | rfl
      · exact mm_step_1o L c (t' ++ X)
      · exact mm_step_1w L c (t' ++ X)
      · exact mm_step_1s L c (t' ++ X)
    rw [hstep, mm_walk1 t' ht (g :: L) c hc X]
    simp [List.reverse_cons, List.append_assoc, List.cons_append]

/-! ### 1.3 主定理 -/

/-- `markMirror` 的步数。 -/
def mmSteps (W m : ℕ) : ℕ := W + m + 3

/-- 入口格局：`s :: L │ 状态格(m) │ s │ 镜像格(m) │ s │ encU m' ++ R`，
头在状态格第一个 `o` 上。 -/
def mmIn (W m m' : ℕ) (L R : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(0 : Fin 4), s :: L, o,
    List.replicate m o ++ z :: (List.replicate (W - (m + 2)) w
      ++ s :: (List.replicate (m + 1) o ++ z :: (List.replicate (W - (m + 2)) w
        ++ s :: (List.replicate (m' + 1) o ++ z :: R))))⟩

/-- 出口格局：镜像格的 `z` 已涂成 `x`，头站在 `x` 上，右边是那格的填充与源段。 -/
def mmOut (W m : ℕ) (L R : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(2 : Fin 4), List.replicate (m + 1) o ++ s :: (List.replicate (W - (m + 2)) w
      ++ z :: (List.replicate (m + 1) o ++ s :: L)), x,
    List.replicate (W - (m + 2)) w ++ s :: R⟩

/-- **`markMirror` 主定理**：`s │ 状态格(m) │ s │ 镜像格(m) │ s │ encU m'`
→ 头站在镜像格的 `x` 上、右边 `w^fill │ s │ encU m'`，共 `W + m + 3` 步。 -/
theorem mm_run (W m m' : ℕ) (hmW : m + 2 ≤ W) (L R : List ΓL) :
    markMirror.run (mmSteps W m) (mmIn W m m' L R)
      = mmOut W m L (List.replicate (m' + 1) o ++ z :: R) := by
  -- 相 1：数掉状态格的 `o^(m+1)`，头落到状态格的 `z`
  have h1 : markMirror.run (m + 1) (mmIn W m m' L R)
      = ⟨(0 : Fin 4), List.replicate (m + 1) o ++ s :: L, z,
          List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o
            ++ z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o
              ++ z :: R)))⟩ := by
    rw [mmIn]
    have h := mm_walk0 (List.replicate m o) (fun c hc => eq_of_mem_replicate hc) (s :: L) o rfl
      (z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o
        ++ z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o
          ++ z :: R)))))
    simp only [List.length_replicate, List.reverse_replicate, List.headD, List.tailD] at h
    rw [h, rep_succ_cons m o (s :: L)]
  -- 相 2：`z` 那一步（进 `1` 相）
  have h2 : markMirror.run 1 ⟨(0 : Fin 4), List.replicate (m + 1) o ++ s :: L, z,
      List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o
        ++ z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o
          ++ z :: R)))⟩
      = ⟨(1 : Fin 4), z :: (List.replicate (m + 1) o ++ s :: L),
          (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o
            ++ z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o
              ++ z :: R)))).headD z,
          (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o
            ++ z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o
              ++ z :: R)))).tailD []⟩ :=
    mm_step_z0_g _ _
  -- 相 3 + 收尾：分 `fill = 0` / `fill > 0`
  rcases Nat.eq_zero_or_pos (W - (m + 2)) with hf | hf
  · -- `fill = 0`：`z` 之后直接是 `s`
    have hR : List.replicate (W - (m + 2)) w = [] := by rw [hf, List.replicate_zero]
    have h3 : markMirror.run ((List.replicate (m + 1) o).length + 1 + 1)
        ⟨(1 : Fin 4), z :: (List.replicate (m + 1) o ++ s :: L),
          (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o
            ++ z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o
              ++ z :: R)))).headD z,
          (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o
            ++ z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o
              ++ z :: R)))).tailD []⟩
        = ⟨(2 : Fin 4), List.replicate (m + 1) o ++ s :: (List.replicate (W - (m + 2)) w
            ++ z :: (List.replicate (m + 1) o ++ s :: L)), x,
          List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o ++ z :: R)⟩ := by
      simp only [hR, List.nil_append, List.headD, List.tailD]
      rw [show (List.replicate (m + 1) o).length + 1 + 1
        = ((List.replicate (m + 1) o).length + 1) + 1 from rfl, TM.run_add]
      rw [mm_walk1 (List.replicate (m + 1) o) (fun c hc => Or.inl (eq_of_mem_replicate hc))
        (z :: (List.replicate (m + 1) o ++ s :: L)) s (Or.inr (Or.inr rfl))
        (z :: (s :: (List.replicate (m' + 1) o ++ z :: R)))]
      simp only [List.length_replicate, List.reverse_replicate, List.headD, List.tailD]
      exact mm_step_fin _ _
    rw [show mmSteps W m = (m + 1) + (1 + ((List.replicate (m + 1) o).length + 1 + 1)) by
      rw [mmSteps, List.length_replicate]; omega]
    rw [TM.run_add, TM.run_add, h1, h2, h3, mmOut]
  · -- `fill > 0`：`z` 之后是 `w`
    obtain ⟨f', hf'⟩ : ∃ f', W - (m + 2) = f' + 1 := ⟨W - (m + 2) - 1, by omega⟩
    have hR : List.replicate (W - (m + 2)) w = w :: List.replicate f' w := by
      rw [hf', List.replicate_succ]
    have h3 : markMirror.run
        ((List.replicate f' w ++ s :: (List.replicate (m + 1) o)).length + 1 + 1)
        ⟨(1 : Fin 4), z :: (List.replicate (m + 1) o ++ s :: L),
          (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o
            ++ z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o
              ++ z :: R)))).headD z,
          (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o
            ++ z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o
              ++ z :: R)))).tailD []⟩
        = ⟨(2 : Fin 4), List.replicate (m + 1) o ++ s :: (List.replicate (W - (m + 2)) w
            ++ z :: (List.replicate (m + 1) o ++ s :: L)), x,
          List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o ++ z :: R)⟩ := by
      rw [show List.replicate (W - (m + 2)) w = List.replicate (f' + 1) w from by rw [hf']]
      rw [show List.replicate (f' + 1) w = w :: List.replicate f' w from by
        rw [List.replicate_succ]]
      simp only [List.cons_append, List.headD, List.tailD]
      rw [show (List.replicate f' w ++ s :: (List.replicate (m + 1) o)).length + 1 + 1
        = ((List.replicate f' w ++ s :: (List.replicate (m + 1) o)).length + 1) + 1
        from rfl, TM.run_add]
      have hw := mm_walk1 (List.replicate f' w ++ s :: (List.replicate (m + 1) o))
        (by
          intro c hc
          have hc' : c ∈ List.replicate f' w ∨ c ∈ s :: List.replicate (m + 1) o := by
            simpa using hc
          rcases hc' with h | h
          · exact Or.inr (Or.inl (eq_of_mem_replicate h))
          · rcases List.mem_cons.mp h with rfl | h2
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (eq_of_mem_replicate h2))
        (z :: (List.replicate (m + 1) o ++ s :: L)) w (Or.inr (Or.inl rfl))
        (z :: (w :: (List.replicate f' w ++ s :: (List.replicate (m' + 1) o ++ z :: R))))
      simp only [List.length_replicate, List.reverse_replicate, List.headD, List.tailD,
        List.reverse_append, List.reverse_cons, List.singleton_append, List.nil_append,
        List.append_assoc, List.cons_append] at hw ⊢
      rw [hw]
      simp only [replicate_append_cons]
      exact mm_step_fin _ _
    rw [show mmSteps W m = (m + 1)
      + (1 + ((List.replicate f' w ++ s :: (List.replicate (m + 1) o)).length + 1 + 1)) by
      rw [mmSteps, List.length_append, List.length_cons, List.length_replicate,
        List.length_replicate]; omega]
    rw [TM.run_add, TM.run_add, h1, h2, h3, mmOut]

/-! ## 2. 合成机 `mirrorWrite = markMirror ▸ slotWriteS`

两段在 `mmOut` 处逐字对齐（`mmOut` 的左文 = `o^(m+1) ++ s :: L₂`、头 = `x`、右文 =
`w^(W-(m+2)) ++ s :: encU m'`，正好是 `slotWriteS_run` 的入口）。所以合并后的 run 等式
就是两条定理的串接；`mirrorWrite_seam` 把它们写成一条 ∧。

⚠ 口径（别哄）：`slotWriteS` 的入口要求镜像格**右边紧跟着**源段 `s :: encU m'`。
`oneStepOut` 的真实出口里，镜像格右边是 `A` 的格子，源段在更右边（`s :: encU k`）。
把源段搬到镜像格右边 = 一段右移（TM 不能插入格），这台「搬段机」**不在本文件里**：
这里证的是「源段已在位」之后刷新机干得对。缺口的其余部分见 §4。
-/

/-- 刷新机：走到镜像格、涂 `x`、再用 `slotWriteS` 把新状态写进去。 -/
def mirrorWrite : TM (Fin 4 ⊕ (Fin 5 ⊕ (Fin 6 ⊕ Fin 10))) ΓL :=
  markMirror.seq slotWriteS

/-- 刷新机的步数：`markMirror` 段 + 交接 1 步 + `slotWriteS` 段。 -/
def mwSteps (W m m' : ℕ) : ℕ := mmSteps W m + 1 + swsSteps m m' W

/-- **刷新机出口（两段串接，逐字）**：
`s │ 状态格(m) │ s │ 新镜像格(头画在 `x` 上) │ s │ 残留源段 o^(m'+1) ⟨z⟩ │ R`。 -/
theorem mirrorWrite_seam (W m m' : ℕ) (hmW : m + 2 ≤ W) (hm'W : m' + 2 ≤ W - 1)
    (L R : List ΓL) :
    markMirror.run (mmSteps W m) (mmIn W m m' L R)
        = mmOut W m L (List.replicate (m' + 1) o ++ z :: R)
      ∧ slotWriteS.run (swsSteps m m' W)
          ⟨Sum.inl eraseSlot.start,
            List.replicate (m + 1) o ++ s :: (List.replicate (W - (m + 2)) w
              ++ z :: (List.replicate (m + 1) o ++ s :: L)), x,
            List.replicate (W - (m + 2)) w ++ s :: (Lookup.encU m' ++ R)⟩
        = ⟨Sum.inr (Sum.inr (8 : Fin 10)), slotOut m' (W - 1)
            (s :: (List.replicate (W - (m + 2)) w ++ z :: (List.replicate (m + 1) o
              ++ s :: L))), z, R⟩ := by
  refine ⟨mm_run W m m' hmW L R, ?_⟩
  exact slotWriteS_run W m m'
    (List.replicate (W - (m + 2)) w ++ z :: (List.replicate (m + 1) o ++ s :: L)) R hmW hm'W

/-- 出口的 tape 序形状（`slotOut` 左文翻过来）——**只为 `#eval` 摆一眼**，不当定理用：
近端在前的左文 `o^(m'+1) s w^p x o^(m'+1) s L₂` 翻成 tape 序就是
`L │ s │ 状态格(m) │ s │ encHeadW W m' │ s │ o^(m'+1)`（`p = W-(m'+2)`）。 -/
def SlotOutTape (W m m' : ℕ) (L : List ΓL) : List ΓL :=
  L.reverse ++ (s :: (List.replicate (m + 1) o ++ (z :: (List.replicate (W - (m + 2)) w
    ++ (s :: (encHeadW W m' ++ (s :: List.replicate (m' + 1) o)))))))

/-! ## 4. 实测（`#eval` 真跑，不是推） -/

-- **`markMirror`**：`W=5, m=1`（填充 `w^2`）、源段 `m'=2`，入口
-- `s │ o o z w w │ s │ o o z w w │ s │ o o o z`，跑 `mmSteps 5 1 = 9` 步。
#eval (let c := markMirror.run (mmSteps 5 1) (mmIn 5 1 2 [] [])
  (c.left, c.head, c.right, repr c.state))
-- 出口实测：左文 `o o s w w z o o s`、头 `x`、右文 `w w s o o o z`、状态 `2`
-- （= `mmOut 5 1 [] [o,o,o,z]`：镜像格的 `z` 已涂成 `x`，头站在 `x` 上）

-- **`markMirror`（填充为 0 的那一支）**：`W=3, m=1`（`o o z`），`mmSteps 3 1 = 7` 步。
#eval (let c := markMirror.run (mmSteps 3 1) (mmIn 3 1 2 [w, z] [y])
  (c.left, c.head, c.right, repr c.state))

-- **合成机 `mirrorWrite = markMirror ▸ slotWriteS`**（`W=5, m=1, m'=2`）：
-- `mmSteps 5 1 + 1 + swsSteps 1 2 5 = 9 + 1 + 83 = 93` 步。
#eval (let c0 := mmIn 5 1 2 [] []
  let c := mirrorWrite.run (mwSteps 5 1 2)
    ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩
  (c.left, c.head, c.right, repr c.state))
#eval ("mwSteps", mwSteps 5 1 2, "mmSteps", mmSteps 5 1, "swsSteps", swsSteps 1 2 5)

-- **tape 序分解**（`SlotOutTape`：左文翻成 tape 序）：`L │ s │ 状态格 │ s │ encHeadW 5 2 │ s │ o^3`
#eval ("tape", (SlotOutTape 5 1 2 []))

end T9B2
end PvsNP
