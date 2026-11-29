import PvsNP.CodeEmit
import PvsNP.CodeOracleRoute

/-!
# L17（β 路线）：精确 `n^d` 块的**一般 d** 机器

方案见 `../NOTES_L17_BLOCKDN.md`。字母表 `Γ₅`：`c0` 空白、`c1` 记号、`cX` 已消费、
`cH` wall（A/B 隔墙）、`cC` cursor（T 循环游标）。带形（左到右）：

```
[空白] cnt(=1^d)  ␣  T(=1^n)  ␣  A  wall  B
```

`d` 只进状态空间 `Fin (3d + powC)`：`[0,d)` 左走链、`[d,2d)` 写 `cnt` 链、
`[2d,2d+powC)` 固定相位、`[2d+powC,3d+powC)` 发 `d` 位链。
-/

namespace PvsNP

/-! ## §1 带形词法 -/

/-- `cnt = 1^{d-j} X^j`（从右往左已消费 `j` 轮）。 -/
def cntBlk (d j : ℕ) : List Γ₅ :=
  List.replicate (d - j) c1 ++ List.replicate j cX

/-- `T = X^i 1^{n-i}`（左前缀已用 `i` 格）。 -/
def tBlk (n i : ℕ) : List Γ₅ := List.replicate i cX ++ List.replicate (n - i) c1

/-- `A = X^k 1^{a-k}`（左前缀已消费 `k` 格）。 -/
def aBlk (a k : ℕ) : List Γ₅ := List.replicate k cX ++ List.replicate (a - k) c1

/-- `B = 1^m`。 -/
def bBlk (m : ℕ) : List Γ₅ := List.replicate m c1

/-- 整条带：`cnt ␣ T ␣ A wall B`。 -/
def tapeBlk (d j n i a k m : ℕ) : List Γ₅ :=
  cntBlk d j ++ [c0] ++ tBlk n i ++ [c0] ++ aBlk a k ++ [cH] ++ bBlk m

/-! ## §2 状态空间与上界 -/

/-- 固定相位个数。 -/
def powC : ℕ := 45

/-- 总状态数。 -/
def powQs (d : ℕ) : ℕ := 3 * d + 46

theorem powQs_bound (d j : ℕ) (hj : j < 45) : 2 * d + j < 3 * d + 46 := by omega

/-- 固定相位 `j` 的状态（`j < 45`）。 -/
def pj (d j : ℕ) (hj : j < 45) : Fin (3 * d + 46) := ⟨2 * d + j, powQs_bound d j hj⟩

/-- 发位链起点。 -/
def pEmitD (d : ℕ) : Fin (3 * d + 46) := ⟨2 * d + 45, by omega⟩

theorem chainL_bound (d k : ℕ) (h : k < d) : k + 1 < 3 * d + 46 := by omega

theorem chainW_bound (d k : ℕ) (h : k < 2 * d) : k + 1 < 3 * d + 46 := by omega

theorem chainE_bound (d k : ℕ) (h : k < 3 * d + 44) : k + 1 < 3 * d + 46 := by omega

/-! ## §3 固定相位转移表 -/

/-- 固定相位 `j` 的转移。 -/
def powStep (d j : ℕ) (g : Γ₅) : Fin (3 * d + 46) × Γ₅ × Dir :=
  match j with
  | 0  => if g = c0 then (pEmitD d, g, Dir.stay) else (pj d 1 (by decide), g, Dir.stay)
  | 1  => if g = c0 then (pj d 1 (by decide), g, Dir.left) else (pj d 2 (by decide), c1, Dir.left)
  | 2  => if g = c0 then (⟨0, by omega⟩, g, Dir.left)
          else (pj d 2 (by decide), c1, Dir.left)
  | 3  => if g = c0 then (pj d 4 (by decide), g, Dir.stay) else (pj d 3 (by decide), g, Dir.right)
  | 4  => (pj d 5 (by decide), g, Dir.right)
  | 5  => (pj d 6 (by decide), c1, Dir.stay)
  | 6  => (pj d 7 (by decide), g, Dir.right)
  | 7  => (pj d 8 (by decide), cH, Dir.stay)
  | 8  => if g = c0 then (pj d 9 (by decide), g, Dir.stay) else (pj d 8 (by decide), g, Dir.left)
  | 9  => (pj d 10 (by decide), g, Dir.left)
  | 10 => if g = c0 then (pj d 11 (by decide), g, Dir.right) else (pj d 8 (by decide), g, Dir.left)
  | 11 => (pj d 12 (by decide), g, Dir.right)
  | 12 => if g = c1 then (pj d 13 (by decide), g, Dir.stay) else (pj d 36 (by decide), g, Dir.stay)
  | 13 => if g = c1 then (pj d 13 (by decide), g, Dir.right) else (pj d 14 (by decide), g, Dir.stay)
  | 14 => (pj d 15 (by decide), g, Dir.left)
  | 15 => (pj d 16 (by decide), cX, Dir.stay)
  | 16 => if g = c0 then (pj d 17 (by decide), g, Dir.stay) else (pj d 16 (by decide), g, Dir.right)
  | 17 => (pj d 18 (by decide), g, Dir.right)
  | 18 => if g = cX then (pj d 18 (by decide), g, Dir.right) else (pj d 19 (by decide), g, Dir.stay)
  | 19 => if g = c1 then (pj d 20 (by decide), cC, Dir.stay)
          else if g = c0 then (pj d 28 (by decide), g, Dir.stay) else (pj d 18 (by decide), g, Dir.right)
  | 20 => if g = cH then (pj d 21 (by decide), g, Dir.stay) else (pj d 20 (by decide), g, Dir.right)
  | 21 => (pj d 22 (by decide), g, Dir.right)
  | 22 => if g = c1 then (pj d 22 (by decide), g, Dir.right) else (pj d 23 (by decide), g, Dir.stay)
  | 23 => (pj d 24 (by decide), c1, Dir.stay)
  | 24 => if g = cC then (pj d 25 (by decide), g, Dir.stay) else (pj d 24 (by decide), g, Dir.left)
  | 25 => (pj d 26 (by decide), cX, Dir.stay)
  | 26 => (pj d 27 (by decide), g, Dir.right)
  | 27 => if g = c1 then (pj d 19 (by decide), g, Dir.stay) else (pj d 28 (by decide), g, Dir.left)
  | 28 => if g = cX then (pj d 28 (by decide), c1, Dir.left) else (pj d 29 (by decide), g, Dir.stay)
  | 29 => if g = c0 then (pj d 30 (by decide), g, Dir.stay) else (pj d 29 (by decide), g, Dir.right)
  | 30 => if g = c1 then (pj d 31 (by decide), g, Dir.stay)
          else if g = cH then (pj d 8 (by decide), g, Dir.stay) else (pj d 30 (by decide), g, Dir.right)
  | 31 => (pj d 32 (by decide), cX, Dir.stay)
  | 32 => if g = c0 then (pj d 33 (by decide), g, Dir.stay) else (pj d 32 (by decide), g, Dir.left)
  | 33 => (pj d 34 (by decide), g, Dir.left)
  | 34 => if g = c0 then (pj d 35 (by decide), g, Dir.stay) else (pj d 34 (by decide), g, Dir.left)
  | 35 => (pj d 18 (by decide), g, Dir.right)
  | 36 => if g = cH then (pj d 37 (by decide), g, Dir.stay) else (pj d 36 (by decide), g, Dir.right)
  | 37 => (pj d 38 (by decide), g, Dir.right)
  | 38 => if g = c1 then (pj d 38 (by decide), g, Dir.right) else (pj d 39 (by decide), g, Dir.stay)
  | 39 => (pj d 40 (by decide), g, Dir.stay)
  | _  => (pj d 40 (by decide), g, Dir.stay)

/-- **一般 `d` 的 `n^d` 打印机**：缓冲多出 `1^{|x|^d} ++ 1^d ++ [false]`，停在 `ask`。 -/
def emitPowTM (d : ℕ) : OTM (Fin (3 * d + 46)) Γ₅ where
  start := pj d 1 (by decide)
  accept := pj d 41 (by decide)
  reject := pj d 42 (by decide)
  ask := pj d 40 (by decide)
  yes := pj d 41 (by decide)
  no := pj d 42 (by decide)
  blank := c0
  inp := fun b => if b then c1 else cX
  δ := fun q g =>
    if h1 : q.val < d then (⟨q.val + 1, chainL_bound d q.val h1⟩, g, Dir.left)
    else if h2 : q.val < 2 * d then
      (if q.val + 1 = 2 * d then (pj d 3 (by decide), c1, Dir.right)
       else (⟨q.val + 1, chainW_bound d q.val h2⟩, c1, Dir.right))
    else if h3 : q.val < 2 * d + 45 then powStep d (q.val - 2 * d) g
    else if h4 : q.val < 3 * d + 44 then
      (⟨q.val + 1, chainE_bound d q.val h4⟩, g, Dir.stay)
    else (pj d 39 (by decide), g, Dir.stay)
  wr := fun q g =>
    if q.val < 2 * d + 45 then
      (if q.val = 2 * d + 38 then some true
       else if q.val = 2 * d + 39 then some false else none)
    else some true

/-! ## §4 接口事实 -/

theorem emitPow_ask_ne_accept (d : ℕ) : (emitPowTM d).ask ≠ (emitPowTM d).accept := by
  have h : ((emitPowTM d).ask).val = 2 * d + 40 := rfl
  have h2 : ((emitPowTM d).accept).val = 2 * d + 41 := rfl
  intro he
  rw [he] at h
  omega

theorem emitPow_ask_ne_reject (d : ℕ) : (emitPowTM d).ask ≠ (emitPowTM d).reject := by
  have h : ((emitPowTM d).ask).val = 2 * d + 40 := rfl
  have h2 : ((emitPowTM d).reject).val = 2 * d + 42 := rfl
  intro he
  rw [he] at h
  omega

theorem emitPow_accept_ne_reject (d : ℕ) :
    (emitPowTM d).accept ≠ (emitPowTM d).reject := by
  have h : ((emitPowTM d).accept).val = 2 * d + 41 := rfl
  have h2 : ((emitPowTM d).reject).val = 2 * d + 42 := rfl
  intro he
  rw [he] at h
  omega

theorem emitPow_yes (d : ℕ) : (emitPowTM d).yes = (emitPowTM d).accept := rfl

theorem emitPow_no (d : ℕ) : (emitPowTM d).no = (emitPowTM d).reject := rfl

/-! ## §5 两条链（左走 / 写 cnt） -/

/-- 左走链一步（任意状态 `q`，`q.val < d`）：写回原符号并左移一格。 -/
theorem chainL_step (d : ℕ) (q : Fin (3 * d + 46)) (hq : q.val < d)
    (O : List Bool → Bool) (R : List Γ₅) :
    (emitPowTM d).ostep O ⟨⟨q, [], c0, R⟩, []⟩
      = ⟨⟨⟨q.val + 1, by omega⟩, [], c0, c0 :: R⟩, []⟩ := by
  have hacc : ((emitPowTM d).accept).val = 2 * d + 41 := rfl
  have hrj : ((emitPowTM d).reject).val = 2 * d + 42 := rfl
  have hask : ((emitPowTM d).ask).val = 2 * d + 40 := rfl
  have hne1 : q ≠ (emitPowTM d).accept := by
    intro he; have h := congrArg Fin.val he; simp only [hacc] at h; omega
  have hne2 : q ≠ (emitPowTM d).reject := by
    intro he; have h := congrArg Fin.val he; simp only [hrj] at h; omega
  have hne3 : q ≠ (emitPowTM d).ask := by
    intro he; have h := congrArg Fin.val he; simp only [hask] at h; omega
  have hh : ¬ (emitPowTM d).halted ⟨q, [], c0, R⟩ := by
    simp only [TM.halted]
    rintro (h | h)
    · exact hne1 h
    · exact hne2 h
  have hδ : (emitPowTM d).δ q c0 = (⟨q.val + 1, by omega⟩, c0, Dir.left) := by
    simp only [emitPowTM]
    rw [dif_pos hq]
  have hwr : (emitPowTM d).wr q c0 = none := by
    simp only [emitPowTM]
    rw [if_pos (by omega : q.val < 2 * d + 45), if_neg (by omega : q.val ≠ 2 * d + 38),
      if_neg (by omega : q.val ≠ 2 * d + 39)]
  simp only [OTM.ostep, hh, hne3, if_false, OTM.plain, TM.step, hδ, hwr,
    Option.toList_none, List.append_nil]
  rfl

/-- 左走链：从状态 `q`（值 `i`）走 `j` 步（`i + j ≤ d`），右边堆 `j` 个空白。 -/
theorem chainL_aux (d : ℕ) (O : List Bool → Bool) :
    ∀ (j i : ℕ), (hij : i + j ≤ d) → ∀ (q : Fin (3 * d + 46)), (hq : q.val = i) → ∀ (R : List Γ₅),
      (emitPowTM d).orun O j ⟨⟨q, [], c0, R⟩, []⟩
        = ⟨⟨⟨i + j, by omega⟩, [], c0, List.replicate j c0 ++ R⟩, []⟩ := by
  intro j
  induction j with
  | zero =>
    intro i _ q hq R
    subst hq
    rfl
  | succ n ih =>
    intro i hi q hq R
    have hq' : q.val < d := by omega
    show (emitPowTM d).orun O n ((emitPowTM d).ostep O ⟨⟨q, [], c0, R⟩, []⟩) = _
    rw [chainL_step d q hq' O R]
    rw [ih (i + 1) (by omega) ⟨q.val + 1, by omega⟩ (by simp only [Fin.val_mk]; omega : (⟨q.val + 1, by omega⟩ : Fin (3 * d + 46)).val = i + 1) (c0 :: R)]
    have h1 : i + 1 + n = i + (n + 1) := by omega
    have h2 : List.replicate n c0 ++ c0 :: R = List.replicate (n + 1) c0 ++ R := by
      rw [List.replicate_succ']
      simp [List.append_assoc]
    have hst : (⟨i + 1 + n, by omega⟩ : Fin (3 * d + 46)) = ⟨i + (n + 1), by omega⟩ := by
      simp only [Fin.mk.injEq]; exact h1
    rw [h2, hst]

/-- 写 cnt 链一步（`d ≤ q.val < 2d` 且 `q.val + 1 < 2d`）：写 `c1` 右移。 -/
theorem chainW_step (d : ℕ) (q : Fin (3 * d + 46)) (h1 : d ≤ q.val) (h2 : q.val < 2 * d)
    (h3 : q.val + 1 < 2 * d) (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) :
    (emitPowTM d).ostep O ⟨⟨q, l, c0, b :: R⟩, []⟩
      = ⟨⟨⟨q.val + 1, by omega⟩, c1 :: l, b, R⟩, []⟩ := by
  have hacc : ((emitPowTM d).accept).val = 2 * d + 41 := rfl
  have hrj : ((emitPowTM d).reject).val = 2 * d + 42 := rfl
  have hask : ((emitPowTM d).ask).val = 2 * d + 40 := rfl
  have hne1 : q ≠ (emitPowTM d).accept := by
    intro he; have h := congrArg Fin.val he; simp only [hacc] at h; omega
  have hne2 : q ≠ (emitPowTM d).reject := by
    intro he; have h := congrArg Fin.val he; simp only [hrj] at h; omega
  have hne3 : q ≠ (emitPowTM d).ask := by
    intro he; have h := congrArg Fin.val he; simp only [hask] at h; omega
  have hh : ¬ (emitPowTM d).halted ⟨q, l, c0, b :: R⟩ := by
    simp only [TM.halted]
    rintro (h | h)
    · exact hne1 h
    · exact hne2 h
  have hδ : (emitPowTM d).δ q c0 = (⟨q.val + 1, by omega⟩, c1, Dir.right) := by
    simp only [emitPowTM]
    rw [dif_neg (by omega : ¬ q.val < d), dif_pos h2, if_neg (by omega : q.val + 1 ≠ 2 * d)]
  have hwr : (emitPowTM d).wr q c0 = none := by
    simp only [emitPowTM]
    rw [if_pos (by omega : q.val < 2 * d + 45), if_neg (by omega : q.val ≠ 2 * d + 38),
      if_neg (by omega : q.val ≠ 2 * d + 39)]
  simp only [OTM.ostep, hh, hne3, if_false, OTM.plain, TM.step, hδ, hwr,
    Option.toList_none, List.append_nil]
  rfl

/-- 写 cnt 链：从 `⟨d+i⟩` 走 `j` 步（`i+j+1 ≤ d`），把 `c1` 写到左边。 -/
theorem chainW_aux (d : ℕ) (O : List Bool → Bool) :
    ∀ (j i : ℕ) (hij : i + j + 1 ≤ d) (hz : d + i + j < 3 * d + 46)
      (q : Fin (3 * d + 46)) (hq : q.val = d + i) (l R : List Γ₅),
      (emitPowTM d).orun O j ⟨⟨q, l, c0, List.replicate (j + 1) c0 ++ R⟩, []⟩
        = ⟨⟨⟨d + i + j, hz⟩, List.replicate j c1 ++ l, c0, c0 :: R⟩, []⟩ := by
  intro j
  induction j with
  | zero =>
    intro i _ hz q hq l R
    exact congrArg (fun z => (⟨⟨z, l, c0, c0 :: R⟩, []⟩ : OCfg (Fin (3 * d + 46)) Γ₅))
      (Fin.ext (by simp only [Fin.val_mk]; omega))
  | succ n ih =>
    intro i hi hz q hq l R
    have hq1 : q.val + 1 < 2 * d := by omega
    have hq2 : d ≤ q.val := by omega
    have hq3 : q.val < 2 * d := by omega
    have hr : List.replicate (n + 1 + 1) c0 ++ R = c0 :: (List.replicate (n + 1) c0 ++ R) := by
      simp [List.replicate_succ]
    rw [hr]
    show (emitPowTM d).orun O n
      ((emitPowTM d).ostep O ⟨⟨q, l, c0, c0 :: (List.replicate (n + 1) c0 ++ R)⟩, []⟩) = _
    rw [chainW_step d q hq2 hq3 hq1 O l c0 (List.replicate (n + 1) c0 ++ R)]
    have hz' : d + (i + 1) + n < 3 * d + 46 := by omega
    rw [ih (i + 1) (by omega) hz' ⟨q.val + 1, by omega⟩ (by simp only [Fin.val_mk]; omega) (c1 :: l) R]
    have hst : (⟨d + (i + 1) + n, hz'⟩ : Fin (3 * d + 46)) = ⟨d + i + (n + 1), hz⟩ :=
      Fin.ext (by simp only [Fin.val_mk]; omega)
    have h2 : List.replicate n c1 ++ c1 :: l = List.replicate (n + 1) c1 ++ l := by
      rw [List.replicate_succ']
      simp [List.append_assoc]
    rw [hst, h2]

end PvsNP

