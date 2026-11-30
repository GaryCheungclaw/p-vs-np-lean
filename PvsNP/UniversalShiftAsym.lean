import PvsNP.UniversalShiftCfg

/-!
# L97 · 非均匀锚移位机（左 `mkA`、右 `mkB`）+ 段间 `seq` 串联样板

L92（`PvsNP/UniversalShiftCfg.lean`）留了两块：

1. **非均匀锚移位机**：`dir = left` 时 `R` 段两侧是 `mkA`…`mkB`（**两个不同符号**），
   而 `shiftTM6`（= `mapTM emb5 dec65 shiftTM5`）只在「两处终止判据同符号」时成立
   （`scan_run` 靠 `mk4` 停扫、`carry_run` 靠 `mk4` 停搬）。
2. **段间 `seq` 串联**：把移位 / 填充 / 导航拼成一条跨状态类型的 `run` 链。

本文件（**不改任何已存在 `.lean`**）补齐这两块：

## §1 新机 `asymShift`（10 状态：0 右扫 / 1 写垫 / 2..7 携带 6 符号 / 8 接受 / 9 拒绝）

与 `shiftTM` 的唯一区别：**右扫停在 `mkB`，携带停在 `mkA`** —— 两处终止判据不同符号。
这就要求块内格子同时 `≠ mkA`、`≠ mkB`（`R` 段是 `R.map f6`，`f6` 像天然避开两者）。

* `asymScan_run`：右扫到 `mkB`（`|xs|+1` 步）。
* `asymCarry_run`：携带回搬、停在 `mkA`（`|cells|+2` 步），与 `carry_run_cfg` 同式（`mk4 → mkA`）。
* `asymBack_run`：`|bs|+3` 步（`back_run_gen_cfg` 的同构，`mk4 → mkB / mkA` 两处）。
* `asymShift_run`：**主定理**，`2|bs|+4` 步（与同符号版 `shiftLeft_gen_cfg` 同步数）。

## §2 段间串联（4 段样板，跨 `Fin 10 → ℕ → ℕ → ℕ`）

* `asymFillTail`：`fillR` 在**两端异锚**下的填充（把 L92 `fillR_after_shift` 的
  「填充位之后的锚」与「左锚」解耦成两个参数 `A` / `B`）。
* `asymShiftFill_run`：移位 + 填充一条链（`3|bs|+5` 步，与 `shiftFill6_run` 同账）。
* `asymShiftFillNav_run`：再接导航（`walkR_walk`）一条链。
* `asymCycle4_run`：再接回锚（`restore_right_mkA` = `fillR mkA` 实例）——**四段全链**。

判据：零 sorry / 零 admit / 零新 axiom。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivShiftAsym

open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivShiftCfg
open PvsNP.UnivStep6BC

/-! ## §1 新机：左锚 `mkA`、右锚 `mkB` -/

/-- 填充 / 空符号（`Sym6` 的 0 号；= `f6 none`，但本文件只需它是个符号）。 -/
def z0 : Sym6 := ⟨0, by omega⟩

/-- 携带状态：`2 + v`（`v : Sym6` ⇒ 状态号 `2..7`）。 -/
def carryA (v : Sym6) : Fin 10 := ⟨2 + (v : ℕ), by have := v.isLt; omega⟩

theorem carryA_val (v : Sym6) : ((carryA v : Fin 10) : ℕ) = 2 + (v : ℕ) := rfl

/-- **非均匀锚左移机**：右扫停 `mkB`、携带停 `mkA`。10 状态。 -/
def asymShift : TM (Fin 10) Sym6 where
  start := ⟨0, by omega⟩
  accept := ⟨8, by omega⟩
  reject := ⟨9, by omega⟩
  blank := z0
  inp := fun _ => z0
  δ := fun q a =>
    match (q : ℕ) with
    | 0 => if a = mkB then (⟨1, by omega⟩, mkB, Dir.left)
           else (⟨0, by omega⟩, a, Dir.right)
    | 1 => (carryA a, z0, Dir.left)
    | 2 => if a = mkA then (⟨8, by omega⟩, mkA, Dir.right)
           else (carryA a, ⟨0, by omega⟩, Dir.left)
    | 3 => if a = mkA then (⟨8, by omega⟩, mkA, Dir.right)
           else (carryA a, ⟨1, by omega⟩, Dir.left)
    | 4 => if a = mkA then (⟨8, by omega⟩, mkA, Dir.right)
           else (carryA a, ⟨2, by omega⟩, Dir.left)
    | 5 => if a = mkA then (⟨8, by omega⟩, mkA, Dir.right)
           else (carryA a, ⟨3, by omega⟩, Dir.left)
    | 6 => if a = mkA then (⟨8, by omega⟩, mkA, Dir.right)
           else (carryA a, ⟨4, by omega⟩, Dir.left)
    | 7 => if a = mkA then (⟨8, by omega⟩, mkA, Dir.right)
           else (carryA a, ⟨5, by omega⟩, Dir.left)
    | _ => (⟨9, by omega⟩, a, Dir.stay)

theorem carryA_ne_accept (v : Sym6) : carryA v ≠ asymShift.accept := by
  intro h
  have h2 : ((carryA v : Fin 10) : ℕ) = 8 := by
    have h3 := congrArg Fin.val h
    simpa [asymShift] using h3
  rw [carryA_val] at h2
  omega

theorem carryA_ne_reject (v : Sym6) : carryA v ≠ asymShift.reject := by
  intro h
  have h2 : ((carryA v : Fin 10) : ℕ) = 9 := by
    have h3 := congrArg Fin.val h
    simpa [asymShift] using h3
  rw [carryA_val] at h2
  omega

/-- 非停机态（状态号不是 `8`/`9`）。 -/
theorem asymShift_not_halted {q : Fin 10} (ha : q ≠ asymShift.accept)
    (hr : q ≠ asymShift.reject) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    ¬ asymShift.halted ⟨q, l, a, r⟩ := by
  intro h
  unfold TM.halted at h
  rcases h with h | h
  · exact ha h
  · exact hr h

/-- `asymShift.δ (carryA v) a` 的闭式（`v` 分 6 值）。 -/
theorem asymShift_delta_carry (v : Sym6) (a : Sym6) :
    asymShift.δ (carryA v) a
      = if a = mkA then (⟨8, by omega⟩, mkA, Dir.right)
        else (carryA a, v, Dir.left) := by
  fin_cases v <;> simp only [carryA, asymShift]

theorem asymShift_delta_zero (a : Sym6) :
    asymShift.δ ⟨0, by omega⟩ a
      = if a = mkB then (⟨1, by omega⟩, mkB, Dir.left)
        else (⟨0, by omega⟩, a, Dir.right) := rfl

theorem asymShift_delta_one (a : Sym6) :
    asymShift.δ ⟨1, by omega⟩ a = (carryA a, z0, Dir.left) := rfl

/-- 一步的通用展开。 -/
theorem asymShift_step_of {q q' : Fin 10} {l : List Sym6} {a a' : Sym6} {r : List Sym6}
    {d : Dir} (hh : ¬ asymShift.halted ⟨q, l, a, r⟩)
    (hd : asymShift.δ q a = (q', a', d)) :
    asymShift.step ⟨q, l, a, r⟩ = TM.move (M := asymShift) q' l a' r d := by
  unfold TM.step
  rw [if_neg hh, hd]

/-- 状态 `0` 遇非右锚：写下原符号、右移一格。 -/
theorem asymShift_step0_sym {l r : List Sym6} {a : Sym6} (ha : a ≠ mkB) :
    asymShift.step ⟨⟨0, by omega⟩, l, a, r⟩
      = ⟨⟨0, by omega⟩, a :: l, r.headD z0, r.tailD []⟩ := by
  rw [asymShift_step_of (asymShift_not_halted (by decide) (by decide) l a r)
    (by rw [asymShift_delta_zero, if_neg ha])]
  cases r with
  | nil => simp [TM.move, asymShift, List.headD, List.tailD]
  | cons b r' => simp [TM.move, asymShift, List.headD, List.tailD]

/-- 状态 `0` 遇右锚 `mkB`：进状态 `1`、左移一格。 -/
theorem asymShift_step0_mark {l r : List Sym6} :
    asymShift.step ⟨⟨0, by omega⟩, l, mkB, r⟩
      = ⟨⟨1, by omega⟩, l.tailD [], l.headD z0, mkB :: r⟩ := by
  rw [asymShift_step_of (asymShift_not_halted (by decide) (by decide) l mkB r)
    (by rw [asymShift_delta_zero, if_pos rfl])]
  cases l with
  | nil => simp [TM.move, asymShift, List.headD, List.tailD]
  | cons b l' => simp [TM.move, asymShift, List.headD, List.tailD]

/-- 状态 `1`：把垫符号写到块尾格、携带原符号左移。 -/
theorem asymShift_step1 {l : List Sym6} {a : Sym6} {r : List Sym6} :
    asymShift.step ⟨⟨1, by omega⟩, l, a, r⟩
      = ⟨carryA a, l.tailD [], l.headD z0, z0 :: r⟩ := by
  rw [asymShift_step_of (asymShift_not_halted (by decide) (by decide) l a r)
    (asymShift_delta_one a)]
  cases l with
  | nil => simp [TM.move, asymShift, List.headD, List.tailD]
  | cons b l' => simp [TM.move, asymShift, List.headD, List.tailD]

/-- 携带态遇非左锚：写下携带值、改携带为新读到者、左移一格。 -/
theorem asymShift_step_carry_sym {v a : Sym6} {l r : List Sym6} (ha : a ≠ mkA) :
    asymShift.step ⟨carryA v, l, a, r⟩
      = ⟨carryA a, l.tailD [], l.headD z0, v :: r⟩ := by
  rw [asymShift_step_of
    (asymShift_not_halted (carryA_ne_accept v) (carryA_ne_reject v) l a r)
    (by rw [asymShift_delta_carry, if_neg ha])]
  cases l with
  | nil => simp [TM.move, asymShift, List.headD, List.tailD]
  | cons b l' => simp [TM.move, asymShift, List.headD, List.tailD]

/-- 携带态遇左锚 `mkA`：**停**（进接受态），写回 `mkA`、右移一格。 -/
theorem asymShift_step_carry_mark {v : Sym6} {l : List Sym6} {r : List Sym6} :
    asymShift.step ⟨carryA v, l, mkA, r⟩
      = ⟨⟨8, by omega⟩, mkA :: l, r.headD z0, r.tailD []⟩ := by
  rw [asymShift_step_of
    (asymShift_not_halted (carryA_ne_accept v) (carryA_ne_reject v) l mkA r)
    (by rw [asymShift_delta_carry, if_pos rfl])]
  cases r with
  | nil => simp [TM.move, asymShift, List.headD, List.tailD]
  | cons b r' => simp [TM.move, asymShift, List.headD, List.tailD]

/-! ## §2 右扫（停在 `mkB`） -/

/-- **右扫到右锚 `mkB`**：`|xs|+1` 步，头落在 `mkB` 上。 -/
theorem asymScan_run (xs : List Sym6) (l : List Sym6) (a : Sym6) (rest : List Sym6)
    (ha : a ≠ mkB) (hxs : ∀ x ∈ xs, x ≠ mkB) :
    (asymShift).run (xs.length + 1) ⟨⟨0, by omega⟩, l, a, xs ++ (mkB :: rest)⟩
      = ⟨⟨0, by omega⟩, xs.reverse ++ (a :: l), mkB, rest⟩ := by
  induction xs generalizing l a with
  | nil =>
    show asymShift.step ⟨⟨0, by omega⟩, l, a, mkB :: rest⟩ = _
    rw [asymShift_step0_sym ha]
    simp only [List.headD_cons, List.tailD_cons, List.reverse_nil, List.nil_append]
  | cons x xs ih =>
    have hx : x ≠ mkB := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, y ≠ mkB := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have hstep : asymShift.step ⟨⟨0, by omega⟩, l, a, x :: (xs ++ (mkB :: rest))⟩
        = ⟨⟨0, by omega⟩, a :: l, x, xs ++ (mkB :: rest)⟩ := by
      rw [asymShift_step0_sym ha]
      simp only [List.headD_cons, List.tailD_cons]
    show (asymShift).run (xs.length + 1)
        (asymShift.step ⟨⟨0, by omega⟩, l, a, x :: (xs ++ (mkB :: rest))⟩) = _
    rw [hstep, ih (a :: l) x hx hxs']
    rw [List.reverse_cons]
    simp only [List.append_assoc, List.singleton_append]

/-! ## §3 携带回搬（停在 `mkA`） -/

/-- 块尾两格的拼接账（`Sym6` 版）。 -/
theorem headD_tail_cons6 (L : List Sym6) (a v : Sym6) (hL : L ≠ []) :
    (L.tail ++ [a]).headD z0 = ((L ++ [a]).tail ++ [v]).headD z0 := by
  rw [List.tail_append_singleton_of_ne_nil hL,
    headD_append_one (u := L.tail ++ [a]) (a := v) (d := z0) (by simp)]

theorem tailD_tail_cons6 (L : List Sym6) (a v : Sym6) (X : List Sym6) (hL : L ≠ []) :
    (L.tail ++ [a]).tailD [] ++ (v :: X) = ((L ++ [a]).tail ++ [v]).tailD [] ++ X := by
  rw [List.tail_append_singleton_of_ne_nil hL,
    tailD_append_one (u := L.tail ++ [a]) (a := v) (by simp)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **携带回搬（停在 `mkA`）**：与 `carry_run_cfg` 同式，`mk4 → mkA`。 -/
theorem asymCarry_run (v a : Sym6) (cells l₀ X : List Sym6) (ha : a ≠ mkA)
    (hc : ∀ x ∈ cells, x ≠ mkA) :
    (asymShift).run (cells.length + 2) ⟨carryA v, cells ++ (mkA :: l₀), a, X⟩
      = ⟨⟨8, by omega⟩, mkA :: l₀,
          ((cells.reverse ++ [a]).tail ++ [v]).headD z0,
          ((cells.reverse ++ [a]).tail ++ [v]).tailD [] ++ X⟩ := by
  induction cells generalizing a v X with
  | nil =>
    have hstep1 : asymShift.step ⟨carryA v, mkA :: l₀, a, X⟩ = ⟨carryA a, l₀, mkA, v :: X⟩ := by
      rw [asymShift_step_carry_sym ha]
      simp only [List.tailD_cons, List.headD_cons]
    have hstep2 : asymShift.step ⟨carryA a, l₀, mkA, v :: X⟩
        = ⟨⟨8, by omega⟩, mkA :: l₀, v, X⟩ := by
      rw [asymShift_step_carry_mark]
      simp only [List.headD_cons, List.tailD_cons]
    show asymShift.step (asymShift.step ⟨carryA v, mkA :: l₀, a, X⟩) = _
    rw [hstep1, hstep2]
    simp
  | cons c cells ih =>
    have hc_sym : c ≠ mkA := hc c (by simp)
    have hc' : ∀ y ∈ cells, y ≠ mkA := fun y hy => hc y (List.mem_cons_of_mem c hy)
    have hstep : asymShift.step ⟨carryA v, c :: (cells ++ (mkA :: l₀)), a, X⟩
        = ⟨carryA a, cells ++ (mkA :: l₀), c, v :: X⟩ := by
      rw [asymShift_step_carry_sym ha]
      simp only [List.tailD_cons, List.headD_cons]
    have hih := ih (v := a) (a := c) (X := v :: X) hc_sym hc'
    rw [show (c :: cells).length + 2 = (cells.length + 2) + 1 from by
      rw [List.length_cons]]
    show asymShift.run (cells.length + 2)
        (asymShift.step ⟨carryA v, c :: (cells ++ (mkA :: l₀)), a, X⟩) = _
    rw [hstep, hih, List.reverse_cons]
    rw [headD_tail_cons6 (cells.reverse ++ [c]) a v (by simp),
      tailD_tail_cons6 (cells.reverse ++ [c]) a v X (by simp)]

/-- 左搬的内容账（`Sym6` 版 `shiftContent`）。 -/
theorem shiftContent6 (b : Sym6) (bs' : List Sym6) :
    (((bs'.reverse ++ [b]).tailD []).reverse ++ [(bs'.reverse ++ [b]).headD z0]).tail = bs' := by
  have hu : bs'.reverse ++ [b] ≠ [] := by simp
  have h1 : ((bs'.reverse ++ [b]).tailD ([] : List Sym6)).reverse ++ [(bs'.reverse ++ [b]).headD z0]
      = (bs'.reverse ++ [b]).reverse := by
    cases h : bs'.reverse ++ [b] with
    | nil => exact absurd h hu
    | cons x xs =>
      simp only [List.tailD_cons, List.headD_cons, List.reverse_cons]
  rw [h1, List.reverse_append, List.reverse_singleton, List.reverse_reverse]
  rfl

/-! ## §4 块尾定位 + 回身 + 左搬（`|bs|+3` 步，两处判据不同符号） -/

/-- **`back` 段**：头在右锚 `mkB`，左上下文是 `bs.reverse ++ b :: mkA :: p0`。
`|bs|+3` 步后块 `b :: bs` 左移一格（垫 `z0`），头落回 `mkA` 右边一格。 -/
theorem asymBack_run (b : Sym6) (bs rest p0 : List Sym6) (hb : b ≠ mkA)
    (hbs : ∀ x ∈ bs, x ≠ mkA) :
    (asymShift).run (bs.length + 3)
        ⟨⟨0, by omega⟩, bs.reverse ++ (b :: (mkA :: p0)), mkB, rest⟩
      = ⟨⟨8, by omega⟩, mkA :: p0,
          (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ := by
  obtain rfl | ⟨bs', z, rfl⟩ := List.eq_nil_or_concat bs
  · have s1 : asymShift.step ⟨⟨0, by omega⟩, b :: (mkA :: p0), mkB, rest⟩
        = ⟨⟨1, by omega⟩, mkA :: p0, b, mkB :: rest⟩ := by
      rw [asymShift_step0_mark]
      simp only [List.tailD_cons, List.headD_cons]
    have s2 : asymShift.step ⟨⟨1, by omega⟩, mkA :: p0, b, mkB :: rest⟩
        = ⟨carryA b, p0, mkA, z0 :: mkB :: rest⟩ := by
      rw [asymShift_step1]
      simp only [List.tailD_cons, List.headD_cons]
    have s3 : asymShift.step ⟨carryA b, p0, mkA, z0 :: mkB :: rest⟩
        = ⟨⟨8, by omega⟩, mkA :: p0, z0, mkB :: rest⟩ := by
      rw [asymShift_step_carry_mark]
      simp only [List.tailD_cons, List.headD_cons]
    show asymShift.step (asymShift.step (asymShift.step
      ⟨⟨0, by omega⟩, b :: (mkA :: p0), mkB, rest⟩)) = _
    rw [s1, s2, s3]
    simp
  · rw [List.concat_eq_append]
    set u : List Sym6 := bs'.reverse ++ [b] with hu_def
    have hu_ne : u ≠ [] := by simp [hu_def]
    have hbs' : ∀ x ∈ bs', x ≠ mkA := by
      intro x hx
      exact hbs x (by rw [List.concat_eq_append]; exact List.mem_append_left _ hx)
    have hmem : ∀ x ∈ u, x ≠ mkA := by
      intro x hx
      rw [hu_def] at hx
      rcases List.mem_append.mp hx with h | h
      · exact hbs' x (List.mem_reverse.mp h)
      · simp only [List.mem_singleton] at h
        subst h; exact hb
    have hc_u : ∀ x ∈ u.tailD [], x ≠ mkA := by
      intro x hx
      refine hmem x (List.mem_of_mem_tail ?_)
      cases h : u with
      | nil => exact absurd h hu_ne
      | cons y ys => rw [h] at hx; simpa [h] using hx
    have ha_u : u.headD z0 ≠ mkA := by
      cases hu' : u with
      | nil => exact absurd hu' hu_ne
      | cons x xs =>
        simp only [List.headD_cons]
        exact hmem x (by rw [hu']; simp)
    have hcfg : (bs' ++ [z]).reverse ++ (b :: (mkA :: p0)) = z :: (u ++ (mkA :: p0)) := by
      rw [List.reverse_append, List.reverse_singleton, hu_def]
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
    have htail : (u ++ (mkA :: p0)).tailD [] = u.tailD [] ++ (mkA :: p0) := by
      cases hu : u with
      | nil => exact absurd hu hu_ne
      | cons y ys => rfl
    have hhead : (u ++ (mkA :: p0)).headD z0 = u.headD z0 := by
      cases hu : u with
      | nil => exact absurd hu hu_ne
      | cons y ys => rfl
    have s1 : asymShift.step ⟨⟨0, by omega⟩, z :: (u ++ (mkA :: p0)), mkB, rest⟩
        = ⟨⟨1, by omega⟩, u ++ (mkA :: p0), z, mkB :: rest⟩ := by
      rw [asymShift_step0_mark]
      simp only [List.tailD_cons, List.headD_cons]
    have s2 : asymShift.step ⟨⟨1, by omega⟩, u ++ (mkA :: p0), z, mkB :: rest⟩
        = ⟨carryA z, u.tailD [] ++ (mkA :: p0), u.headD z0, z0 :: mkB :: rest⟩ := by
      rw [asymShift_step1, htail, hhead]
    have hcarry := asymCarry_run z (u.headD z0) (u.tailD []) p0 (z0 :: mkB :: rest)
      ha_u hc_u
    have h2s : asymShift.step (asymShift.step ⟨⟨0, by omega⟩, z :: (u ++ (mkA :: p0)), mkB, rest⟩)
        = ⟨carryA z, u.tailD [] ++ (mkA :: p0), u.headD z0, z0 :: mkB :: rest⟩ := by
      rw [s1, s2]
    rw [hcfg]
    have hlenu : (u.tailD ([] : List Sym6)).length = bs'.length := by
      have htu : (u.tailD ([] : List Sym6)).length = u.length - 1 := by
        obtain ⟨x, xs, hux⟩ : ∃ x xs, u = x :: xs := by
          cases hh : u with
          | nil => exact absurd hh hu_ne
          | cons x xs => exact ⟨x, xs, rfl⟩
        rw [hux]; rfl
      have hu1 : u.length = bs'.length + 1 := by rw [hu_def]; simp
      omega
    rw [show (bs' ++ [z]).length + 3 = (u.tailD ([] : List Sym6)).length + 4 from by
      rw [hlenu]; simp only [List.length_append, List.length_singleton]]
    show asymShift.run ((u.tailD ([] : List Sym6)).length + 2)
      (asymShift.step (asymShift.step ⟨⟨0, by omega⟩, z :: (u ++ (mkA :: p0)), mkB, rest⟩)) = _
    rw [h2s, hcarry]
    rw [shiftContent6 b bs']
    rw [headD_append_one (by simp : bs' ++ [z] ≠ [])]
    rw [tailD_append_one (by simp : bs' ++ [z] ≠ [])]
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.singleton_append]

/-! ## §5 主定理：非均匀锚左移 `2|bs|+4` 步 -/

/-- **非均匀锚左移（Cfg 级）**：右扫到 `mkB` + 携带回到 `mkA`，`2|bs|+4` 步。
块 `b :: bs` 左移一格（最右垫 `z0`），头落在移位后块首格（`bs = []` 时落在垫格 `z0`）。
要求块内格子同时 `≠ mkA` 与 `≠ mkB`（`R.map f6` 天然满足）。 -/
theorem asymShift_run (b : Sym6) (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    (asymShift).run (2 * bs.length + 4)
        ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩
      = ⟨⟨8, by omega⟩, mkA :: p0,
          (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ := by
  rw [show 2 * bs.length + 4 = (bs.length + 1) + (bs.length + 3) from by omega, TM.run_add,
    asymScan_run bs (mkA :: p0) b rest hbB hbsB]
  exact asymBack_run b bs rest p0 hbA hbsA

/-- 步数账：`|bs|+1`（右扫）+ `|bs|+3`（回搬）= `2|bs|+4`（与同符号版同步数）。 -/
theorem asymShift_steps (n : ℕ) : (n + 1) + (n + 3) = 2 * n + 4 := by omega

/-! ## §6 段间串联 ①：填充（两端异锚，`fillR` 的 `A`/`B` 解耦） -/

/-- **异锚填充**：从「头 = 移位后块首格」沿右走 `|bs|` 格到垫格（旧值 `P`）、写任意 `s`；
垫格右侧是 `B`，左锚是 `A`（`fillR_after_shift` 的 `A`/`P`/`B` 三元解耦版）。 -/
theorem asymFillTail (s A P B : Sym6) (bs rest p0 : List Sym6) :
    (fillR s).run (bs.length + 1)
        ⟨bs.length + 1, A :: p0, (bs ++ [P]).headD P, (bs ++ [P]).tailD [] ++ (B :: rest)⟩
      = ⟨0, bs.reverse ++ A :: p0, s, B :: rest⟩ := by
  induction bs with
  | nil =>
    show (fillR s).step ⟨1, A :: p0, P, B :: rest⟩ = _
    rw [fillR_step_write]
    simp
  | cons z zs _ =>
    rw [show (z :: zs).length + 1 = (zs.length + 1) + 1 from by rw [List.length_cons], TM.run_add]
    simp only [List.headD_cons, List.tailD_cons, List.cons_append, List.append_assoc]
    show (fillR s).run 1 ((fillR s).run (zs.length + 1)
      ⟨zs.length + 2, A :: p0, z, zs ++ (P :: B :: rest)⟩) = _
    rw [fillR_walk s zs P z (A :: p0) (B :: rest)]
    show (fillR s).step ⟨1, zs.reverse ++ z :: (A :: p0), P, B :: rest⟩ = _
    rw [fillR_step_write, List.reverse_cons]
    simp

/-- **移位 + 填充一条链**（`Fin 10 → ℕ`，`recast` 跨状态类型）：`3|bs|+5` 步。 -/
theorem asymShiftFill_run (s : Sym6) (b : Sym6) (bs rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    (fillR s).run (bs.length + 1)
        (recast (Q := Fin 10) (bs.length + 1)
          ((asymShift).run (2 * bs.length + 4)
            (⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩ : Cfg (Fin 10) Sym6)))
      = ⟨0, bs.reverse ++ mkA :: p0, s, mkB :: rest⟩ := by
  rw [asymShift_run b bs rest p0 hbB hbA hbsB hbsA]
  exact asymFillTail s mkA z0 mkB bs rest p0

/-- 步数账：`2|bs|+4`（shift）+ `|bs|+1`（fill）= `3|bs|+5`（与 `shiftFill6_run` 同账）。 -/
theorem asymShiftFill_steps (n : ℕ) : 2 * n + 4 + (n + 1) = 3 * n + 5 := by omega

/-! ## §7 段间串联 ②：再接导航（`ℕ → ℕ`，`recast` 换起始计数）与回锚 -/

/-- **移位 + 填充 + 导航一条链**：填充后从 `mkB` 起沿右走 `|k|+1` 格到下一格 `x`。
（组装时取 `k = replicate (3d+3) z0` 即得 L92 的 `3d+5` 导航账。） -/
theorem asymShiftFillNav_run (s : Sym6) (b : Sym6) (bs p0 : List Sym6)
    (k : List Sym6) (x : Sym6) (rest2 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    (walkR).run (k.length + 2)
        (recast (k.length + 2)
          ((fillR s).run (bs.length + 1)
            (recast (Q := Fin 10) (bs.length + 1)
              ((asymShift).run (2 * bs.length + 4)
                ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: (k ++ (x :: rest2)))⟩))))
      = ⟨0, (mkB :: k).reverse ++ s :: (bs.reverse ++ mkA :: p0), x, rest2⟩ := by
  rw [asymShiftFill_run s b bs (k ++ (x :: rest2)) p0 hbB hbA hbsB hbsA]
  simp only [recast]
  rw [show k.length + 2 = (mkB :: k).length + 1 from by rw [List.length_cons]]
  exact walkR_walk (mkB :: k) x s (bs.reverse ++ mkA :: p0) rest2

/-- 三段步数账：`3|bs|+5`（移位+填充）+ `|k|+2`（导航）= `3|bs|+|k|+7`。 -/
theorem asymShiftFillNav_steps (n m : ℕ) :
    3 * n + 5 + (m + 2) = 3 * n + m + 7 := by omega

/-- **四段全链**：移位 → 填充 → 导航 → 回锚（`restore_right_mkA` = `fillR mkA` 实例）。
末段从落点 `x` 起沿右走 `|k'|` 格、写回 `mkA`。**这是「段间 `seq`」的完整样板**：
四段状态类型 `Fin 10 → ℕ → ℕ → ℕ`，三次 `recast` 全部显式。 -/
theorem asymCycle4_run (s : Sym6) (b : Sym6) (bs p0 : List Sym6)
    (k k' : List Sym6) (x y : Sym6) (rest3 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    (fillR mkA).run (k'.length + 2)
        (recast (k'.length + 2)
          ((walkR).run (k.length + 2)
            (recast (k.length + 2)
              ((fillR s).run (bs.length + 1)
                (recast (Q := Fin 10) (bs.length + 1)
                  ((asymShift).run (2 * bs.length + 4)
                    ⟨⟨0, by omega⟩, mkA :: p0, b,
                      bs ++ (mkB :: (k ++ (x :: (k' ++ (y :: rest3)))))⟩))))))
      = ⟨0, k'.reverse ++ x :: ((mkB :: k).reverse ++ s :: (bs.reverse ++ mkA :: p0)),
          mkA, rest3⟩ := by
  rw [asymShiftFillNav_run s b bs p0 k x (k' ++ (y :: rest3)) hbB hbA hbsB hbsA]
  simp only [recast]
  exact restore_right_mkA k' y x ((mkB :: k).reverse ++ s :: (bs.reverse ++ mkA :: p0)) rest3

end UnivShiftAsym
end PvsNP
