import PvsNP.T9Loop
import PvsNP.T9Loop2

/-!
# T9 · 总装第三批：轮间回游标 `seekSlot` + `hlink` 的真缺口

第二批（`PvsNP/T9Loop2.lean`）交付了镜像格刷新机（`markMirror ▸ slotWriteS`，
`mirrorWrite_seam`，实测 93 步）。它出口头停在源段终止符 `z` 上、深在右边；下一趟要
从状态格第一个 `o` 起步。本文件补两件：

1. **轮间回游标 `seekSlot`**：一路左走、按 `s` 数相位（第 3/2/1 个 `s`），在第 1 个
   `s` 上右走一步接受；走的过程把镜像格的 `x` 收成 `z`（于是那一格逐字复原成
   `encCellW W m'`）。主定理 `sk_run` 证出口**逐字**是
   `s :: L │ ⟨o⟩ │ o^m ++ z :: w^fill ++ s :: encCellW W m' ++ (s :: encU m' ++ R)`。
   步数 `skSteps W m' = m' + 2W + 5`。
2. **`hlink` 的真缺口**（不是「再证一步」）：
   * `hlink_false`：`oneStepOut = oneStepIn` 在**任何参数下都不成立**——两边的状态是
     不同构造子（`inr⁵ 1` vs `inl(inl 0)`）。
   * `outCells_ne_inCells`：只比格子串也不行——出口末格是 `(a,false)` 后跟 `(k,true)`
     （`x` 在**最后一格**），入口要求 `(a',true)` 后跟 `(v',false)`（`x` 在头格）。
     `x` 标记位置差一格，纯列表层面**不可能相等**（末格 Bool 位直接矛盾）。
   * `skOut_right_ne_entry_right`：`seekSlot` 出口的右文与任何 `oneStepIn` 的右文
     **也不可能相等**——出口在镜像格后直接是 `s :: encU`，入口那里必须是格子串
     （每格以 `o` 开头，与 `s` 冲突）。这就是查表阶段必须补的那「一格」。
   * `hlink_cursor`：能给的正面结论——`seekSlot` 出口的**左文与头逐字等于**下一趟入口的
     左文与头（游标真回来了），缺口只剩右文那一段格子串。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9B2

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000
set_option linter.deprecated false

/-! ## 1. 轮间回游标 `seekSlot` -/

/-- 轮间游标。相位 `0/1/2` 左走并在撞 `s` 时进相；第 1 个 `s` 上右走一步接受；
走的过程把 `x` 收成 `z`；`3` 接受、`4` 拒绝。 -/
def seekSlot : TM (Fin 5) ΓL where
  start := 0
  accept := 3
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 5) then
      (if g = s then ((1 : Fin 5), s, Dir.left)
       else if g = x then ((0 : Fin 5), z, Dir.left)
       else ((0 : Fin 5), g, Dir.left))
    else if q = (1 : Fin 5) then
      (if g = s then ((2 : Fin 5), s, Dir.left)
       else if g = x then ((1 : Fin 5), z, Dir.left)
       else ((1 : Fin 5), g, Dir.left))
    else if q = (2 : Fin 5) then
      (if g = s then ((3 : Fin 5), s, Dir.right)
       else if g = x then ((2 : Fin 5), z, Dir.left)
       else ((2 : Fin 5), g, Dir.left))
    else (q, g, Dir.stay)

theorem seekSlot_accept : seekSlot.accept = (3 : Fin 5) := rfl
theorem seekSlot_reject : seekSlot.reject = (4 : Fin 5) := rfl

/-- 步数：源段 `o^(m'+1)` + `s` + 镜像格 `W` + `s` + 状态格 `W` + `s` + 右走 1。 -/
def skSteps (W m' : ℕ) : ℕ := m' + 2 * W + 5

/-- 状态格尾部「近端在前」写法（左文里那一段）。 -/
def scRest (W m : ℕ) (L : List ΓL) : List ΓL :=
  List.replicate (W - (m + 2)) w ++ z :: (List.replicate (m + 1) o ++ s :: L)

/-- 镜像格「近端在前」写法 `w^p ++ x :: o^(m'+1)`（左文里那一段）。 -/
def mCell (W m' : ℕ) : List ΓL :=
  List.replicate (W - (m' + 2)) w ++ x :: List.replicate (m' + 1) o

/-- 入口（逐字 = `mirrorWrite_seam` 出口的 tape、状态换成 `seekSlot.start`）。 -/
def skIn (W m m' : ℕ) (L R : List ΓL) : Cfg (Fin 5) ΓL :=
  ⟨(0 : Fin 5),
    List.replicate (m' + 1) o ++ s :: (mCell W m' ++ s :: scRest W m L),
    z, R⟩

/-- 出口：左文 `s :: L`、头在状态格第一个 `o` 上、镜像格的 `x` 已收成 `z`。 -/
def skOut (W m m' : ℕ) (L R : List ΓL) : Cfg (Fin 5) ΓL :=
  ⟨(3 : Fin 5), s :: L, o,
    List.replicate m o ++ z :: (List.replicate (W - (m + 2)) w
      ++ s :: encCellW W m' ++ (s :: (Lookup.encU m' ++ R)))⟩

/-! ## 2. 单步与走段 -/

/-- 收 `x` 成 `z`（游标顺手把镜像格的 `x` 复原成 `z`）。 -/
def skF : ΓL → ΓL := fun c => if c = x then z else c

theorem skF_x : skF x = z := by decide
theorem skF_z : skF z = z := by decide
theorem skF_o : skF o = o := by decide
theorem skF_w : skF w = w := by decide
theorem skF_s : skF s = s := by decide

theorem skF_idem (c : ΓL) : skF (skF c) = skF c := by
  rcases eq_or_ne c x with rfl | h
  · rw [skF_x, skF_z]
  · simp [skF, h]

theorem skF_ne_s {c : ΓL} (h : c ≠ s) : skF c ≠ s := by
  rcases eq_or_ne c x with rfl | hx
  · rw [skF_x]; decide
  · rw [show skF c = c from by simp [skF, hx]]; exact h

/-- 左走一步的规范形（`blank = z`）。 -/
theorem sk_move_left (q : Fin 5) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    seekSlot.move q L a R Dir.left = ⟨q, L.tail, L.headD z, a :: R⟩ := by
  cases L <;> rfl

/-- 右走一步的规范形。 -/
theorem sk_move_right (q : Fin 5) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    seekSlot.move q L a R Dir.right = ⟨q, a :: L, R.headD z, R.tail⟩ := by
  cases R <;> rfl

/-- 非 `s` 符号上的单步：原地收 `x`→`z`、左走、相位不变（相位对 `0/1/2` 成立）。 -/
theorem sk_step_ns (q : Fin 5) (hq : q = 0 ∨ q = 1 ∨ q = 2) (L : List ΓL) (g : ΓL)
    (hg : g ≠ s) (R : List ΓL) :
    seekSlot.step ⟨q, L, g, R⟩ = ⟨q, L.tail, L.headD z, skF g :: R⟩ := by
  have hnot : ¬ seekSlot.halted ⟨q, L, g, R⟩ := by
    rcases hq with rfl | rfl | rfl <;> simp [TM.halted, seekSlot]
  have hd : seekSlot.δ q g = (q, skF g, Dir.left) := by
    rcases hq with rfl | rfl | rfl
    · rcases eq_or_ne g x with rfl | hx
      · simp [seekSlot, skF, hg]
      · simp [seekSlot, skF, hg, hx]
    · rcases eq_or_ne g x with rfl | hx
      · simp [seekSlot, skF, hg]
      · simp [seekSlot, skF, hg, hx]
    · rcases eq_or_ne g x with rfl | hx
      · simp [seekSlot, skF, hg]
      · simp [seekSlot, skF, hg, hx]
  rw [TM.step, if_neg hnot, hd]
  exact sk_move_left q L (skF g) R

/-- 相位 `0` 撞 `s`：进相位 `1`、左走。 -/
theorem sk_step_s0 (L : List ΓL) (R : List ΓL) :
    seekSlot.step ⟨(0 : Fin 5), L, s, R⟩ = ⟨(1 : Fin 5), L.tail, L.headD z, s :: R⟩ := by
  have hnot : ¬ seekSlot.halted ⟨(0 : Fin 5), L, s, R⟩ := by simp [TM.halted, seekSlot]
  have hd : seekSlot.δ 0 s = ((1 : Fin 5), s, Dir.left) := by simp [seekSlot]
  rw [TM.step, if_neg hnot, hd]
  exact sk_move_left 1 L s R

/-- 相位 `1` 撞 `s`：进相位 `2`、左走。 -/
theorem sk_step_s1 (L : List ΓL) (R : List ΓL) :
    seekSlot.step ⟨(1 : Fin 5), L, s, R⟩ = ⟨(2 : Fin 5), L.tail, L.headD z, s :: R⟩ := by
  have hnot : ¬ seekSlot.halted ⟨(1 : Fin 5), L, s, R⟩ := by simp [TM.halted, seekSlot]
  have hd : seekSlot.δ 1 s = ((2 : Fin 5), s, Dir.left) := by simp [seekSlot]
  rw [TM.step, if_neg hnot, hd]
  exact sk_move_left 2 L s R

/-- 相位 `2` 撞 `s`：右走一步、接受（`3`）。 -/
theorem sk_step_s2 (L : List ΓL) (R : List ΓL) :
    seekSlot.step ⟨(2 : Fin 5), L, s, R⟩ = ⟨(3 : Fin 5), s :: L, R.headD z, R.tail⟩ := by
  have hnot : ¬ seekSlot.halted ⟨(2 : Fin 5), L, s, R⟩ := by simp [TM.halted, seekSlot]
  have hd : seekSlot.δ 2 s = ((3 : Fin 5), s, Dir.right) := by simp [seekSlot]
  rw [TM.step, if_neg hnot, hd]
  exact sk_move_right 3 L s R

/-- 一步（显式左文）的 `run 1` 形式。 -/
theorem sk_run1_ns_cons (q : Fin 5) (hq : q = 0 ∨ q = 1 ∨ q = 2) (c : ΓL)
    (L' : List ΓL) (g : ΓL) (hg : g ≠ s) (R : List ΓL) :
    seekSlot.run 1 ⟨q, c :: L', g, R⟩ = ⟨q, L', c, skF g :: R⟩ := by
  rw [show seekSlot.run 1 ⟨q, c :: L', g, R⟩ = seekSlot.step ⟨q, c :: L', g, R⟩ from rfl,
    sk_step_ns q hq (c :: L') g hg R]
  simp

theorem sk_run1_s0 (c : ΓL) (L' : List ΓL) (R : List ΓL) :
    seekSlot.run 1 ⟨(0 : Fin 5), c :: L', s, R⟩ = ⟨(1 : Fin 5), L', c, s :: R⟩ := by
  rw [show seekSlot.run 1 ⟨(0 : Fin 5), c :: L', s, R⟩
      = seekSlot.step ⟨(0 : Fin 5), c :: L', s, R⟩ from rfl, sk_step_s0 (c :: L') R]
  simp

theorem sk_run1_s1 (c : ΓL) (L' : List ΓL) (R : List ΓL) :
    seekSlot.run 1 ⟨(1 : Fin 5), c :: L', s, R⟩ = ⟨(2 : Fin 5), L', c, s :: R⟩ := by
  rw [show seekSlot.run 1 ⟨(1 : Fin 5), c :: L', s, R⟩
      = seekSlot.step ⟨(1 : Fin 5), c :: L', s, R⟩ from rfl, sk_step_s1 (c :: L') R]
  simp

/-- **左走一段**（不含 `s`）：走 `|K|+1` 步落在紧跟的 `s` 上，走过的东西按序堆到右边。 -/
theorem sk_walk (q : Fin 5) (hq : q = 0 ∨ q = 1 ∨ q = 2) (K : List ΓL)
    (hK : ∀ c ∈ K, c ≠ s) (N : List ΓL) (g : ΓL) (hg : g ≠ s) (R : List ΓL) :
    seekSlot.run (K.length + 1) ⟨q, K ++ s :: N, g, R⟩
      = ⟨q, N, s, (K.map skF).reverse ++ skF g :: R⟩ := by
  induction K generalizing g R with
  | nil =>
    show seekSlot.run 1 ⟨q, s :: N, g, R⟩ = ⟨q, N, s, skF g :: R⟩
    rw [show seekSlot.run 1 ⟨q, s :: N, g, R⟩ = seekSlot.step ⟨q, s :: N, g, R⟩ from rfl,
      sk_step_ns q hq (s :: N) g hg R]
    simp
  | cons c K' ih =>
    have hc : c ≠ s := hK c (by simp)
    have hK' : ∀ d ∈ K', d ≠ s := fun d hd => hK d (by simp [hd])
    show seekSlot.run (K'.length + 2) ⟨q, c :: (K' ++ s :: N), g, R⟩
      = ⟨q, N, s, ((c :: K').map skF).reverse ++ skF g :: R⟩
    rw [show K'.length + 2 = 1 + (K'.length + 1) by omega, TM.run_add,
      sk_run1_ns_cons q hq c (K' ++ s :: N) g hg R,
      ih hK' c hc (skF g :: R)]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

/-- **跨一个 `s` 再走一段**（相位 `0 → 1`）：走 `|K1|+|K2|+2` 步停在第二个 `s` 上。 -/
theorem sk_two01 (K1 K2 : List ΓL) (h1 : ∀ c ∈ K1, c ≠ s) (h2 : ∀ c ∈ K2, c ≠ s)
    (N : List ΓL) (g : ΓL) (hg : g ≠ s) (R : List ΓL) :
    seekSlot.run (K1.length + K2.length + 2)
        ⟨(0 : Fin 5), K1 ++ s :: (K2 ++ s :: N), g, R⟩
      = ⟨(1 : Fin 5), N, s, (K2.map skF).reverse ++ s :: ((K1.map skF).reverse ++ skF g :: R)⟩ := by
  have hA := sk_walk 0 (Or.inl rfl) K1 h1 (K2 ++ s :: N) g hg R
  rw [show K1.length + K2.length + 2 = (K1.length + 1) + (K2.length + 1) by omega,
    TM.run_add, hA]
  cases K2 with
  | nil =>
    simp only [List.length_nil, List.map_nil, List.reverse_nil, List.nil_append]
    rw [sk_run1_s0 s N ((K1.map skF).reverse ++ skF g :: R)]
  | cons c K2' =>
    have hc : c ≠ s := h2 c (by simp)
    have h2' : ∀ d ∈ K2', d ≠ s := fun d hd => h2 d (by simp [hd])
    show seekSlot.run (K2'.length + 2)
        ⟨(0 : Fin 5), c :: (K2' ++ s :: N), s, (K1.map skF).reverse ++ skF g :: R⟩
      = ⟨(1 : Fin 5), N, s,
          ((c :: K2').map skF).reverse ++ s :: ((K1.map skF).reverse ++ skF g :: R)⟩
    rw [show K2'.length + 2 = 1 + (K2'.length + 1) by omega, TM.run_add,
      sk_run1_s0 c (K2' ++ s :: N) ((K1.map skF).reverse ++ skF g :: R)]
    rw [sk_walk 1 (Or.inr (Or.inl rfl)) K2' h2' N c hc
      (s :: ((K1.map skF).reverse ++ skF g :: R))]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

/-- **站在 `s` 上跨过去再走一段**（相位 `1 → 2`）：走 `|K2|+1` 步停在下一个 `s`。 -/
theorem sk_from_s12 (K2 : List ΓL) (h2 : ∀ c ∈ K2, c ≠ s) (N : List ΓL) (R : List ΓL) :
    seekSlot.run (K2.length + 1) ⟨(1 : Fin 5), K2 ++ s :: N, s, R⟩
      = ⟨(2 : Fin 5), N, s, (K2.map skF).reverse ++ s :: R⟩ := by
  cases K2 with
  | nil =>
    show seekSlot.run 1 ⟨(1 : Fin 5), s :: N, s, R⟩ = ⟨(2 : Fin 5), N, s, s :: R⟩
    rw [sk_run1_s1 s N R]
  | cons c K2' =>
    have hc : c ≠ s := h2 c (by simp)
    have h2' : ∀ d ∈ K2', d ≠ s := fun d hd => h2 d (by simp [hd])
    show seekSlot.run (K2'.length + 2) ⟨(1 : Fin 5), c :: (K2' ++ s :: N), s, R⟩
      = ⟨(2 : Fin 5), N, s, ((c :: K2').map skF).reverse ++ s :: R⟩
    rw [show K2'.length + 2 = 1 + (K2'.length + 1) by omega, TM.run_add,
      sk_run1_s1 c (K2' ++ s :: N) R]
    rw [sk_walk 2 (Or.inr (Or.inr rfl)) K2' h2' N c hc (s :: R)]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

/-- 最后一步：相位 `2` 撞 `s` 右走接受。 -/
theorem sk_fin (L R : List ΓL) :
    seekSlot.run 1 ⟨(2 : Fin 5), L, s, R⟩ = ⟨(3 : Fin 5), s :: L, R.headD z, R.tail⟩ :=
  sk_step_s2 L R

/-! ### 2.1 列表簿记 -/

theorem mCell_map (W m' : ℕ) :
    (mCell W m').map skF
      = List.replicate (W - (m' + 2)) w ++ z :: List.replicate (m' + 1) o := by
  simp [mCell, List.map_append, List.map_cons, skF_w, skF_x, skF_o, List.map_replicate]

theorem mCell_len (W m' : ℕ) (h : m' + 2 ≤ W) : (mCell W m').length = W := by
  simp [mCell, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem skIn_unfold (W m m' : ℕ) (L R : List ΓL) :
    skIn W m m' L R
      = ⟨(0 : Fin 5), List.replicate (m' + 1) o ++ s :: (mCell W m' ++ s :: scRest W m L),
          z, R⟩ := rfl

/-- 状态格以 `o` 打头（同 `T9.encCellW_cons`）。 -/
theorem encCellW_cons (W q : ℕ) : encCellW W q = o :: (encCellW W q).tail := by
  simp [encCellW, List.replicate_succ, List.cons_append]

/-- 头格以 `o` 打头。 -/
theorem encHeadW_cons (W v : ℕ) : encHeadW W v = o :: (encHeadW W v).tail := by
  simp [encHeadW, List.replicate_succ, List.cons_append]

/-- 一格的编码后接任意串：第一个符号是 `o`。 -/
theorem encCellW_cons_append (W v : ℕ) (X : List ΓL) :
    encCellW W v ++ X = o :: ((encCellW W v).tail ++ X) := by
  conv_lhs => rw [encCellW_cons]
  rw [List.cons_append]

theorem encHeadW_cons_append (W v : ℕ) (X : List ΓL) :
    encHeadW W v ++ X = o :: ((encHeadW W v).tail ++ X) := by
  conv_lhs => rw [encHeadW_cons]
  rw [List.cons_append]

/-- 拼起来的头一个元素：`encCellW W m ++ X` 的头是 `o`。 -/
theorem encCellW_headD (W m : ℕ) (X : List ΓL) : (encCellW W m ++ X).headD z = o := by
  rw [encCellW_cons]
  rfl

/-- 去掉一格的头：`(encCellW W m ++ X).tail = o^m ++ z :: w^fill ++ X`。 -/
theorem encCellW_tail (W m : ℕ) (X : List ΓL) :
    (encCellW W m ++ X).tail = List.replicate m o ++ z :: (List.replicate (W - (m + 2)) w ++ X) := by
  rw [encCellW_cons, List.cons_append, List.tail_cons]
  simp [encCellW, List.replicate_succ, List.cons_append, List.append_assoc]

/-- 格子串（非空）以 `o` 打头。 -/
theorem encCellsW_head_o (W : ℕ) (vs : List (ℕ × Bool)) (hne : vs ≠ []) :
    ∃ rest, encCellsW W vs = o :: rest := by
  match vs, hne with
  | [], h => exact absurd rfl h
  | (v, h) :: t, _ =>
    cases h with
    | false =>
      exact ⟨(encCellW W v).tail ++ encCellsW W t, by
        rw [encCellsW.eq_2]
        simp only [Bool.false_eq_true, ite_false]
        exact encCellW_cons_append W v (encCellsW W t)⟩
    | true =>
      exact ⟨(encHeadW W v).tail ++ encCellsW W t, by
        rw [encCellsW.eq_2]
        simp only [ite_true]
        exact encHeadW_cons_append W v (encCellsW W t)⟩

/-! ## 3. 主定理 `sk_run` -/

/-- **`seekSlot` 主定理**：刷新机出口 → 下一趟入口的**tape 逐字**（左文 `s :: L`、
头 `o`），耗时 `m' + 2W + 5`。 -/
theorem sk_run (W m m' : ℕ) (hmW : m + 2 ≤ W) (hm'W : m' + 2 ≤ W) (L R : List ΓL) :
    seekSlot.run (skSteps W m') (skIn W m m' L R) = skOut W m m' L R := by
  -- 段 1：源段 o^(m'+1)、跨 s、走镜像格，停在第二个 s
  have h1 : seekSlot.run (m' + W + 3) (skIn W m m' L R)
      = ⟨(1 : Fin 5), scRest W m L, s, encCellW W m' ++ s :: (encU m' ++ R)⟩ := by
    have hK1 : ∀ c ∈ List.replicate (m' + 1) o, c ≠ s := by
      intro c hc
      have hco : c = o := eq_of_mem_replicate hc
      rw [hco]; decide
    have hK2 : ∀ c ∈ mCell W m', c ≠ s := by
      intro c hc
      simp only [mCell, List.mem_append, List.mem_cons] at hc
      rcases hc with h | h | h
      · have hw' : c = w := eq_of_mem_replicate h
        rw [hw']; decide
      · rw [h]; decide
      · have ho' : c = o := eq_of_mem_replicate h
        rw [ho']; decide
    have h := sk_two01 (List.replicate (m' + 1) o) (mCell W m') hK1 hK2 (scRest W m L) z
      (by decide) R
    have hidx : (List.replicate (m' + 1) o).length + (mCell W m').length + 2 = m' + W + 3 := by
      rw [List.length_replicate, mCell_len W m' hm'W]
      omega
    rw [hidx] at h
    rw [skIn_unfold, h, mCell_map]
    congr 1
    simp [encCellW, Lookup.encU, List.map_replicate, List.reverse_append, skF_o, skF_z,
      List.append_assoc]
  -- 段 2：站在第二个 s 上，跨过去走状态格，停在第一个 s
  have h2 : seekSlot.run (W + 1)
      ⟨(1 : Fin 5), scRest W m L, s, encCellW W m' ++ s :: (encU m' ++ R)⟩
      = ⟨(2 : Fin 5), L, s,
          encCellW W m ++ s :: (encCellW W m' ++ s :: (encU m' ++ R))⟩ := by
    have hK : ∀ c ∈ List.replicate (W - (m + 2)) w ++ z :: List.replicate (m + 1) o, c ≠ s := by
      intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with h | h | h
      · have hw' : c = w := eq_of_mem_replicate h
        rw [hw']; decide
      · rw [h]; decide
      · have ho' : c = o := eq_of_mem_replicate h
        rw [ho']; decide
    have h := sk_from_s12 (List.replicate (W - (m + 2)) w ++ z :: List.replicate (m + 1) o)
      hK L (encCellW W m' ++ s :: (encU m' ++ R))
    have hidx : (List.replicate (W - (m + 2)) w ++ z :: List.replicate (m + 1) o).length + 1
        = W + 1 := by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    rw [hidx] at h
    rw [show scRest W m L = (List.replicate (W - (m + 2)) w ++ z :: List.replicate (m + 1) o)
        ++ s :: L from by simp [scRest, List.append_assoc]]
    rw [h]
    congr 1
    simp [encCellW, List.map_append, List.map_cons, List.map_replicate, skF_w, skF_z, skF_o,
      List.reverse_append, List.append_assoc]
  -- 段 3：最后一个 s，右走接受
  have h3 : seekSlot.run 1
      ⟨(2 : Fin 5), L, s, encCellW W m ++ s :: (encCellW W m' ++ s :: (encU m' ++ R))⟩
      = ⟨(3 : Fin 5), s :: L, encCellW W m ++ s :: (encCellW W m' ++ s :: (encU m' ++ R)) |>.headD z,
          (encCellW W m ++ s :: (encCellW W m' ++ s :: (encU m' ++ R))).tail⟩ :=
    sk_fin L _
  rw [show skSteps W m' = (m' + W + 3) + ((W + 1) + 1) by simp [skSteps]; omega,
    TM.run_add, TM.run_add, h1, h2, h3]
  rw [encCellW_headD, encCellW_tail]
  simp [skOut, encCellW, List.append_assoc]

/-! ## 4. 实测（`#eval` 真跑） -/

-- `W=6, m=1, m'=3`（`k=3`）：`skSteps 6 3 = 3 + 12 + 5 = 20` 步。
-- 出口：左文 `s`、头 `o`、状态 `3`（接受）、右文 `o z w w w s o^4 z w s o^4 z`
#eval (let c := seekSlot.run (skSteps 6 3) (skIn 6 1 3 [] [])
  (c.left, c.head, c.right, repr c.state))
#eval ("steps", skSteps 6 3)

-- 出口形状与 `skOut` 逐字一致（同参数）
#eval (decide (seekSlot.run (skSteps 6 3) (skIn 6 1 3 [] []) = skOut 6 1 3 [] []))

-- 入口与 `mirrorWrite_seam` 出口的 tape 逐字一致（同参数，`L := []`）
#eval (let c0 := mmIn 6 1 3 [] []
  let c := mirrorWrite.run (mwSteps 6 1 3) ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩
  let i := skIn 6 1 3 [] []
  (decide (c.left = i.left), decide (c.head = i.head), decide (c.right = i.right)))

/-! ## 5. `hlink`：真缺口（两条否定 + 一条正面） -/

/-- **`oneStepOut` 与 `oneStepIn` 的状态永远不同构造子**。 -/
theorem oneStepOut_state_ne_oneStepIn (W q m k a v : ℕ) (A : List (ℕ × Bool))
    (L R6 : List ΓL) (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    (oneStepOut W q m k a v A L R6).state ≠ (oneStepIn W' q' m' k' a' v' A' L' R6').state := by
  simp [oneStepOut, oneStepIn]

/-- **`hlink` 逐字不成立**：`T9Loop.oneStep_rounds` 里那条前提，在任何参数下都证不出来
（两边状态是 `inr⁵ 1` 与 `inl(inl 0)`）。 -/
theorem hlink_false (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    oneStepOut W q m k a v A L R6 ≠ oneStepIn W' q' m' k' a' v' A' L' R6' := by
  intro h
  exact oneStepOut_state_ne_oneStepIn W q m k a v A L R6 W' q' m' k' a' v' A' L' R6'
    (congrArg Cfg.state h)

/-- `X ++ [p, q]` 的末元是 `q`。 -/
theorem getLast?_append_two (X : List (ℕ × Bool)) (p q : ℕ × Bool) :
    (X ++ [p, q]).getLast? = some q := by
  simp [List.getLast?_append]

/-- 入口格子串末格是 `(v,false)`。 -/
theorem inCells_last (a v m : ℕ) (A : List (ℕ × Bool)) :
    (PvsNP.T9.inCells a v m A).getLast? = some (v, false) := by
  show (((m, false) :: A) ++ [(a, true), (v, false)]).getLast? = some (v, false)
  exact getLast?_append_two _ _ _

/-- 出口格子串末格是 `(k,true)`。 -/
theorem outCells_last (a k m : ℕ) (A : List (ℕ × Bool)) :
    (PvsNP.T9.outCells a k m A).getLast? = some (k, true) := by
  show (((m, false) :: A) ++ [(a, false), (k, true)]).getLast? = some (k, true)
  exact getLast?_append_two _ _ _

/-- **格子串层面也接不上**：出口末格带 `true`（`x` 在新格），入口要求 `false`（`x` 在头格）。
所以即使忽略状态，纯列表也**不可能**相等——`x` 标记位置差一格。 -/
theorem outCells_ne_inCells (a k m : ℕ) (A : List (ℕ × Bool))
    (a' v' m' : ℕ) (A' : List (ℕ × Bool)) :
    PvsNP.T9.outCells a k m A ≠ PvsNP.T9.inCells a' v' m' A' := by
  intro h
  have h1 := congrArg (fun l : List (ℕ × Bool) => l.getLast?) h
  rw [outCells_last, inCells_last] at h1
  have h2 : (k, true) = (v', false) := Option.some.inj h1
  exact nomatch congrArg Prod.snd h2

/-- `skOut` 右文的 `P ++ ·` 分解（`P = (状态格尾) ++ s :: 镜像格`）。 -/
theorem skOut_right_split (W m m' : ℕ) (L R : List ΓL) :
    (skOut W m m' L R).right
      = ((encCellW W m).tail ++ s :: encCellW W m')
        ++ (s :: (Lookup.encU m' ++ R)) := by
  simp [skOut, encCellW, List.append_assoc]

/-- `oneStepIn` 右文的同一个 `P ++ ·` 分解。 -/
theorem entry_right_split (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (oneStepIn W q m k a v A L R6).right
      = ((encCellW W q).tail ++ s :: encCellW W m)
        ++ (encCellsW W (A ++ (a, true) :: (v, false) :: [])
            ++ (s :: (Lookup.encU k ++ R6))) := by
  rw [PvsNP.T9.oneStepIn_right, PvsNP.T9.inCells, PvsNP.T9.cfgW_right_shape]
  simp [List.append_assoc]

/-- **游标回来了一半（正面）**：`skOut` 的左文与头逐字等于下一趟入口的（取 `L' = L`）。 -/
theorem hlink_cursor (W m m' k a v : ℕ) (A : List (ℕ × Bool)) (L R R6 : List ΓL) :
    (skOut W m m' L R).left = (oneStepIn W m m' k a v A L R6).left
      ∧ (skOut W m m' L R).head = (oneStepIn W m m' k a v A L R6).head := by
  constructor <;> rfl

/-- 取消公共前缀之后：`s :: X` 与「格子串 ++ Y」不可能相等（格子以 `o` 开头）。 -/
theorem cons_s_ne_cells (W : ℕ) (vs : List (ℕ × Bool)) (X Y : List ΓL) (hne : vs ≠ []) :
    s :: X ≠ encCellsW W vs ++ Y := by
  intro h
  obtain ⟨rest, hr⟩ := encCellsW_head_o W vs hne
  rw [hr] at h
  have hh : (s :: X).head? = (o :: (rest ++ Y)).head? := congrArg List.head? h
  simp only [List.head?_cons, Option.some.injEq] at hh
  exact absurd hh (by decide)

/-- **右文也接不上（缺口定位）**：`seekSlot` 出口在镜像格后直接是 `s :: encU`，
而任何 `oneStepIn` 入口那里必须是格子串（≥1 格，每格以 `o` 打头）。 -/
theorem skOut_right_ne_entry_right (W m m' k' a' v' : ℕ) (A' : List (ℕ × Bool))
    (L R R6' : List ΓL) :
    (skOut W m m' L R).right ≠ (oneStepIn W m m' k' a' v' A' L R6').right := by
  rw [skOut_right_split, entry_right_split]
  intro h
  have h' : s :: (Lookup.encU m' ++ R)
      = encCellsW W (A' ++ (a', true) :: (v', false) :: []) ++ (s :: (Lookup.encU k' ++ R6')) :=
    List.append_cancel_left h
  have hne : A' ++ (a', true) :: (v', false) :: [] ≠ [] := by
    intro hc
    exact List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp hc).2
  exact cons_s_ne_cells W (A' ++ (a', true) :: (v', false) :: [])
    (Lookup.encU m' ++ R) (s :: (Lookup.encU k' ++ R6')) hne h' 

end T9B2
end PvsNP
