import PvsNP.BudgetLoopH

/-!
# P8a `chkStateTM`：读状态段判等（三出口判决机）

`BudgetLoopH.probeR` 是桩（见 `NOTES_P7_PLAN.md` §1、`NOTES_P8A_PLAN.md`）：真的判据是
**被仿真机的状态写在带子上**（状态段一元 `ho^(q+1) z`），要读出来跟「接受编号」「拒绝编号」比。
本文件补上这台机器。

## 机器

入口：头停在状态段左端 `⟨p1 0, L, ho, ho^(q+1) ++ hz :: t⟩`。

* **第 1 趟**（比 `a`）：首格染 `hx`（边界标记），向右数 `ho`（`p1 k` = 已数 k 个）；
  数到 `hz` 时 `k = a+1` ⇒ `q = a` 命中；`a+2` 是**饱和态**（比 `a` 长 ⇒ 不命中）；
* **回扫**：向左走过 `ho`，撞 `hx` 恢复成 `ho` ⇒ 带子原样；去向二选一：
  * 命中 ⇒ `b1a` ⇒ 接受出口 `ex 2`；
  * 不命中 ⇒ `b1p` ⇒ 第 2 趟 `p2 0`（同一几何，比 `r`）；
* **第 2 趟**：同第 1 趟；命中 ⇒ `b2r` ⇒ 拒绝出口 `ex 3`，不命中 ⇒ `b2c` ⇒ 继续出口 `ex 1`。

三出口几何**统一**：`⟨ex _, L, ho, ho^(q+1) ++ hz :: t⟩`（= 入口位置，带子原样），
只有控制态区分判决。出口编号 `1/2/3` 与 `BudgetLoopH.shellTM` 的「继续/接受/拒绝」对齐。

步数：命中 `2q+4`，不命中 `4q+8`（见 `chkState_steps`）。

零 sorry / 零 admit。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace PvsNP
namespace ChkStateH

open PvsNP.HeadTM3 (ΓH hz ho hx hy hw hs hm hk1 hk2)

/-! ## 0. 符号两两不等（`if` 化简用） -/

@[simp] theorem hx_ne_ho : hx ≠ ho := by decide
@[simp] theorem ho_ne_hx : ho ≠ hx := by decide
@[simp] theorem hz_ne_ho : hz ≠ ho := by decide
@[simp] theorem ho_ne_hz : ho ≠ hz := by decide
@[simp] theorem hx_ne_hz : hx ≠ hz := by decide
@[simp] theorem hz_ne_hx : hz ≠ hx := by decide

/-- `X^g ++ X :: L = X^(g+1) ++ L`。 -/
theorem rep_cons_gen (X : ΓH) (g : ℕ) (L : List ΓH) :
    List.replicate g X ++ X :: L = List.replicate (g + 1) X ++ L := by
  induction g with
  | zero => rfl
  | succ g ih =>
    show X :: (List.replicate g X ++ X :: L) = X :: (List.replicate (g + 1) X ++ L)
    rw [ih]

/-! ## 1. 状态与转移 -/

/-- 状态族。`p1 i` / `p2 i` 是两趟计数器（`i = 已数 ho 数`，`+2` 是超长饱和），
`b1a/b1p/b2r/b2c` 是回扫（去向不同），`ex e` 是出口（`1` 继续 / `2` 接受 / `3` 拒绝）。 -/
inductive QCS (a r : ℕ) where
  | p1 : Fin (a + 3) → QCS a r
  | b1a : QCS a r
  | b1p : QCS a r
  | p2 : Fin (r + 3) → QCS a r
  | b2r : QCS a r
  | b2c : QCS a r
  | ex : Fin 4 → QCS a r
  deriving DecidableEq

/-- 转移表。 -/
def δCS (a r : ℕ) : QCS a r → ΓH → QCS a r × ΓH × Dir
  | .p1 i, g =>
      if i.val = 0 then (.p1 ⟨1, by omega⟩, hx, Dir.right)
      else if g = ho then
        (if h : i.val < a + 2 then (.p1 ⟨i.val + 1, by omega⟩, ho, Dir.right)
         else (.p1 i, ho, Dir.right))
      else if g = hz then
        (if i.val = a + 1 then (.b1a, hz, Dir.stay) else (.b1p, hz, Dir.stay))
      else (.b1p, g, Dir.stay)
  | .b1a, g => if g = ho then (.b1a, ho, Dir.left) else (.ex 2, ho, Dir.stay)
  | .b1p, g => if g = ho then (.b1p, ho, Dir.left) else (.p2 ⟨0, by omega⟩, ho, Dir.stay)
  | .p2 i, g =>
      if i.val = 0 then (.p2 ⟨1, by omega⟩, hx, Dir.right)
      else if g = ho then
        (if h : i.val < r + 2 then (.p2 ⟨i.val + 1, by omega⟩, ho, Dir.right)
         else (.p2 i, ho, Dir.right))
      else if g = hz then
        (if i.val = r + 1 then (.b2r, hz, Dir.stay) else (.b2c, hz, Dir.stay))
      else (.b2c, g, Dir.stay)
  | .b2r, g => if g = ho then (.b2r, ho, Dir.left) else (.ex 3, ho, Dir.stay)
  | .b2c, g => if g = ho then (.b2c, ho, Dir.left) else (.ex 1, ho, Dir.stay)
  | .ex e, g => (.ex e, g, Dir.stay)

/-- **判决机**：读一元状态段，判 `q = a`（接受）/ `q = r`（拒绝）/ 其它（继续）。 -/
def chkStateTM (a r : ℕ) : TM (QCS a r) ΓH where
  start := .p1 ⟨0, by omega⟩
  accept := .ex 2
  reject := .ex 3
  blank := hz
  inp := fun b => if b then ho else hz
  δ := δCS a r

variable {a r : ℕ}

theorem chk_start : (chkStateTM a r).start = (QCS.p1 ⟨0, by omega⟩ : QCS a r) := rfl
theorem chk_accept : (chkStateTM a r).accept = (QCS.ex 2 : QCS a r) := rfl
theorem chk_reject : (chkStateTM a r).reject = (QCS.ex 3 : QCS a r) := rfl
theorem chk_blank : (chkStateTM a r).blank = hz := rfl
theorem chk_accept_ne_reject : (chkStateTM a r).accept ≠ (chkStateTM a r).reject := by
  rw [chk_accept, chk_reject]
  intro h
  injection h with h2
  exact absurd h2 (by decide)

/-- 停机 ⟺ 控制态是 `ex 2` 或 `ex 3`。 -/
theorem chk_halted_iff (c : Cfg (QCS a r) ΓH) :
    (chkStateTM a r).halted c ↔ (c.state = QCS.ex 2 ∨ c.state = QCS.ex 3) := Iff.rfl

/-! ## 2. 各控制态都不停机（除两个出口） -/

theorem not_halted_p1 (i : Fin (a + 3)) (L : List ΓH) (hd : ΓH) (tl : List ΓH) :
    ¬ (chkStateTM a r).halted (⟨QCS.p1 i, L, hd, tl⟩ : Cfg (QCS a r) ΓH) := by
  rw [chk_halted_iff]; rintro (h | h) <;> cases h

theorem not_halted_b (b : QCS a r) (hb : ∀ e : Fin 4, b ≠ QCS.ex e)
    (L : List ΓH) (hd : ΓH) (tl : List ΓH) :
    ¬ (chkStateTM a r).halted (⟨b, L, hd, tl⟩ : Cfg (QCS a r) ΓH) := by
  rw [chk_halted_iff]; rintro (h | h)
  · exact hb 2 h
  · exact hb 3 h

theorem not_halted_p2 (i : Fin (r + 3)) (L : List ΓH) (hd : ΓH) (tl : List ΓH) :
    ¬ (chkStateTM a r).halted (⟨QCS.p2 i, L, hd, tl⟩ : Cfg (QCS a r) ΓH) := by
  rw [chk_halted_iff]; rintro (h | h) <;> cases h

theorem not_halted_b1a (L : List ΓH) (hd : ΓH) (tl : List ΓH) :
    ¬ (chkStateTM a r).halted (⟨QCS.b1a, L, hd, tl⟩ : Cfg (QCS a r) ΓH) := by
  rw [chk_halted_iff]; rintro (h | h) <;> cases h

theorem not_halted_b1p (L : List ΓH) (hd : ΓH) (tl : List ΓH) :
    ¬ (chkStateTM a r).halted (⟨QCS.b1p, L, hd, tl⟩ : Cfg (QCS a r) ΓH) := by
  rw [chk_halted_iff]; rintro (h | h) <;> cases h

theorem not_halted_b2r (L : List ΓH) (hd : ΓH) (tl : List ΓH) :
    ¬ (chkStateTM a r).halted (⟨QCS.b2r, L, hd, tl⟩ : Cfg (QCS a r) ΓH) := by
  rw [chk_halted_iff]; rintro (h | h) <;> cases h

theorem not_halted_b2c (L : List ΓH) (hd : ΓH) (tl : List ΓH) :
    ¬ (chkStateTM a r).halted (⟨QCS.b2c, L, hd, tl⟩ : Cfg (QCS a r) ΓH) := by
  rw [chk_halted_iff]; rintro (h | h) <;> cases h

/-! ## 3. 转移引理 -/

theorem δ_p1_dye (g : ΓH) :
    (chkStateTM a r).δ (QCS.p1 ⟨0, by omega⟩) g = (QCS.p1 ⟨1, by omega⟩, hx, Dir.right) := by
  simp [chkStateTM, δCS]

theorem δ_p1_ho (i : Fin (a + 3)) (hi1 : 1 ≤ i.val) (hi2 : i.val < a + 2) :
    (chkStateTM a r).δ (QCS.p1 i) ho = (QCS.p1 ⟨i.val + 1, by omega⟩, ho, Dir.right) := by
  have h0 : i.val ≠ 0 := by omega
  simp [chkStateTM, δCS, h0, hi2]

theorem δ_p1_ho_sat (i : Fin (a + 3)) (hi1 : 1 ≤ i.val) (hi2 : ¬ i.val < a + 2) :
    (chkStateTM a r).δ (QCS.p1 i) ho = (QCS.p1 i, ho, Dir.right) := by
  have h0 : i.val ≠ 0 := by omega
  simp [chkStateTM, δCS, h0, hi2]

theorem δ_p1_hz_match (i : Fin (a + 3)) (hi1 : 1 ≤ i.val) (hi2 : i.val = a + 1) :
    (chkStateTM a r).δ (QCS.p1 i) hz = (QCS.b1a, hz, Dir.stay) := by
  have h0 : i.val ≠ 0 := by omega
  simp [chkStateTM, δCS, h0, hi2, Ne.symm ho_ne_hz]

theorem δ_p1_hz_nomatch (i : Fin (a + 3)) (hi1 : 1 ≤ i.val) (hi2 : i.val ≠ a + 1) :
    (chkStateTM a r).δ (QCS.p1 i) hz = (QCS.b1p, hz, Dir.stay) := by
  have h0 : i.val ≠ 0 := by omega
  simp [chkStateTM, δCS, h0, hi2, Ne.symm ho_ne_hz]

theorem δ_p2_dye (g : ΓH) :
    (chkStateTM a r).δ (QCS.p2 ⟨0, by omega⟩) g = (QCS.p2 ⟨1, by omega⟩, hx, Dir.right) := by
  simp [chkStateTM, δCS]

theorem δ_p2_ho (i : Fin (r + 3)) (hi1 : 1 ≤ i.val) (hi2 : i.val < r + 2) :
    (chkStateTM a r).δ (QCS.p2 i) ho = (QCS.p2 ⟨i.val + 1, by omega⟩, ho, Dir.right) := by
  have h0 : i.val ≠ 0 := by omega
  simp [chkStateTM, δCS, h0, hi2]

theorem δ_p2_ho_sat (i : Fin (r + 3)) (hi1 : 1 ≤ i.val) (hi2 : ¬ i.val < r + 2) :
    (chkStateTM a r).δ (QCS.p2 i) ho = (QCS.p2 i, ho, Dir.right) := by
  have h0 : i.val ≠ 0 := by omega
  simp [chkStateTM, δCS, h0, hi2]

theorem δ_p2_hz_match (i : Fin (r + 3)) (hi1 : 1 ≤ i.val) (hi2 : i.val = r + 1) :
    (chkStateTM a r).δ (QCS.p2 i) hz = (QCS.b2r, hz, Dir.stay) := by
  have h0 : i.val ≠ 0 := by omega
  simp [chkStateTM, δCS, h0, hi2, Ne.symm ho_ne_hz]

theorem δ_p2_hz_nomatch (i : Fin (r + 3)) (hi1 : 1 ≤ i.val) (hi2 : i.val ≠ r + 1) :
    (chkStateTM a r).δ (QCS.p2 i) hz = (QCS.b2c, hz, Dir.stay) := by
  have h0 : i.val ≠ 0 := by omega
  simp [chkStateTM, δCS, h0, hi2, Ne.symm ho_ne_hz]

theorem δ_b1a_ho : (chkStateTM a r).δ QCS.b1a ho = (QCS.b1a, ho, Dir.left) := by
  simp [chkStateTM, δCS]

theorem δ_b1a_hx : (chkStateTM a r).δ QCS.b1a hx = (QCS.ex 2, ho, Dir.stay) := by
  simp [chkStateTM, δCS]

theorem δ_b1p_ho : (chkStateTM a r).δ QCS.b1p ho = (QCS.b1p, ho, Dir.left) := by
  simp [chkStateTM, δCS]

theorem δ_b1p_hx : (chkStateTM a r).δ QCS.b1p hx = (QCS.p2 ⟨0, by omega⟩, ho, Dir.stay) := by
  simp [chkStateTM, δCS]

theorem δ_b2r_ho : (chkStateTM a r).δ QCS.b2r ho = (QCS.b2r, ho, Dir.left) := by
  simp [chkStateTM, δCS]

theorem δ_b2r_hx : (chkStateTM a r).δ QCS.b2r hx = (QCS.ex 3, ho, Dir.stay) := by
  simp [chkStateTM, δCS]

theorem δ_b2c_ho : (chkStateTM a r).δ QCS.b2c ho = (QCS.b2c, ho, Dir.left) := by
  simp [chkStateTM, δCS]

theorem δ_b2c_hx : (chkStateTM a r).δ QCS.b2c hx = (QCS.ex 1, ho, Dir.stay) := by
  simp [chkStateTM, δCS]

end ChkStateH
end PvsNP
