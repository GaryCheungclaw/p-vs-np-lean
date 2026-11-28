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
  | .b1a, g => if g = hx then (.ex 2, ho, Dir.stay) else (.b1a, g, Dir.left)
  | .b1p, g => if g = hx then (.p2 ⟨0, by omega⟩, ho, Dir.stay) else (.b1p, g, Dir.left)
  | .p2 i, g =>
      if i.val = 0 then (.p2 ⟨1, by omega⟩, hx, Dir.right)
      else if g = ho then
        (if h : i.val < r + 2 then (.p2 ⟨i.val + 1, by omega⟩, ho, Dir.right)
         else (.p2 i, ho, Dir.right))
      else if g = hz then
        (if i.val = r + 1 then (.b2r, hz, Dir.stay) else (.b2c, hz, Dir.stay))
      else (.b2c, g, Dir.stay)
  | .b2r, g => if g = hx then (.ex 3, ho, Dir.stay) else (.b2r, g, Dir.left)
  | .b2c, g => if g = hx then (.ex 1, ho, Dir.stay) else (.b2c, g, Dir.left)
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
  simp [chkStateTM, δCS, Ne.symm hx_ne_ho]

theorem δ_b1a_hz : (chkStateTM a r).δ QCS.b1a hz = (QCS.b1a, hz, Dir.left) := by
  simp [chkStateTM, δCS, Ne.symm hx_ne_hz]

theorem δ_b1a_hx : (chkStateTM a r).δ QCS.b1a hx = (QCS.ex 2, ho, Dir.stay) := by
  simp [chkStateTM, δCS]

theorem δ_b1p_ho : (chkStateTM a r).δ QCS.b1p ho = (QCS.b1p, ho, Dir.left) := by
  simp [chkStateTM, δCS, Ne.symm hx_ne_ho]

theorem δ_b1p_hz : (chkStateTM a r).δ QCS.b1p hz = (QCS.b1p, hz, Dir.left) := by
  simp [chkStateTM, δCS, Ne.symm hx_ne_hz]

theorem δ_b1p_hx : (chkStateTM a r).δ QCS.b1p hx = (QCS.p2 ⟨0, by omega⟩, ho, Dir.stay) := by
  simp [chkStateTM, δCS]

theorem δ_b2r_ho : (chkStateTM a r).δ QCS.b2r ho = (QCS.b2r, ho, Dir.left) := by
  simp [chkStateTM, δCS, Ne.symm hx_ne_ho]

theorem δ_b2r_hz : (chkStateTM a r).δ QCS.b2r hz = (QCS.b2r, hz, Dir.left) := by
  simp [chkStateTM, δCS, Ne.symm hx_ne_hz]

theorem δ_b2r_hx : (chkStateTM a r).δ QCS.b2r hx = (QCS.ex 3, ho, Dir.stay) := by
  simp [chkStateTM, δCS]

theorem δ_b2c_ho : (chkStateTM a r).δ QCS.b2c ho = (QCS.b2c, ho, Dir.left) := by
  simp [chkStateTM, δCS, Ne.symm hx_ne_ho]

theorem δ_b2c_hz : (chkStateTM a r).δ QCS.b2c hz = (QCS.b2c, hz, Dir.left) := by
  simp [chkStateTM, δCS, Ne.symm hx_ne_hz]

theorem δ_b2c_hx : (chkStateTM a r).δ QCS.b2c hx = (QCS.ex 1, ho, Dir.stay) := by
  simp [chkStateTM, δCS]

/-! ## 4. 单步引理 -/

theorem step_of (c : Cfg (QCS a r) ΓH) (hnh : ¬ (chkStateTM a r).halted c)
    (q' : QCS a r) (g' : ΓH) (d : Dir)
    (hd : (chkStateTM a r).δ c.state c.head = (q', g', d)) :
    (chkStateTM a r).step c = (chkStateTM a r).move q' c.left g' c.right d := by
  unfold TM.step
  rw [if_neg hnh, hd]

/-- 染色入口：`ho ⇝ hx`、右移。 -/
theorem step_dye1 (L : List ΓH) (b : ΓH) (r₁ : List ΓH) :
    (chkStateTM a r).step ⟨QCS.p1 ⟨0, by omega⟩, L, ho, b :: r₁⟩
      = ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, b, r₁⟩ := by
  rw [step_of _ (not_halted_p1 ⟨0, by omega⟩ L ho (b :: r₁)) _ _ _ (δ_p1_dye ho)]
  simp [TM.move]

/-- 第 2 趟染色入口。 -/
theorem step_dye2 (L : List ΓH) (b : ΓH) (r₁ : List ΓH) :
    (chkStateTM a r).step ⟨QCS.p2 ⟨0, by omega⟩, L, ho, b :: r₁⟩
      = ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, b, r₁⟩ := by
  rw [step_of _ (not_halted_p2 ⟨0, by omega⟩ L ho (b :: r₁)) _ _ _ (δ_p2_dye ho)]
  simp [TM.move]

/-- 第 1 趟走一格：`ho` 写回、右移、计数器 +1（到顶则饱和）。 -/
theorem step_walk1 (k : ℕ) (hk1 : 1 ≤ k) (hk : k < a + 3) (L : List ΓH) (b : ΓH)
    (r₁ : List ΓH) :
    (chkStateTM a r).step ⟨QCS.p1 ⟨k, hk⟩, L, ho, b :: r₁⟩
      = ⟨QCS.p1 ⟨min (k + 1) (a + 2), by omega⟩, ho :: L, b, r₁⟩ := by
  by_cases h : k < a + 2
  · rw [step_of _ (not_halted_p1 ⟨k, hk⟩ L ho (b :: r₁)) _ _ _ (δ_p1_ho ⟨k, hk⟩ hk1 h)]
    have hidx : (⟨min (k + 1) (a + 2), by omega⟩ : Fin (a + 3)) = ⟨k + 1, by omega⟩ := by
      apply Fin.ext; show min (k + 1) (a + 2) = k + 1; omega
    rw [hidx]; simp [TM.move]
  · rw [step_of _ (not_halted_p1 ⟨k, hk⟩ L ho (b :: r₁)) _ _ _ (δ_p1_ho_sat ⟨k, hk⟩ hk1 h)]
    have hidx : (⟨min (k + 1) (a + 2), by omega⟩ : Fin (a + 3)) = ⟨k, hk⟩ := by
      apply Fin.ext; show min (k + 1) (a + 2) = k; omega
    rw [hidx]; simp [TM.move]

/-- 第 2 趟走一格。 -/
theorem step_walk2 (k : ℕ) (hk1 : 1 ≤ k) (hk : k < r + 3) (L : List ΓH) (b : ΓH)
    (r₁ : List ΓH) :
    (chkStateTM a r).step ⟨QCS.p2 ⟨k, hk⟩, L, ho, b :: r₁⟩
      = ⟨QCS.p2 ⟨min (k + 1) (r + 2), by omega⟩, ho :: L, b, r₁⟩ := by
  by_cases h : k < r + 2
  · rw [step_of _ (not_halted_p2 ⟨k, hk⟩ L ho (b :: r₁)) _ _ _ (δ_p2_ho ⟨k, hk⟩ hk1 h)]
    have hidx : (⟨min (k + 1) (r + 2), by omega⟩ : Fin (r + 3)) = ⟨k + 1, by omega⟩ := by
      apply Fin.ext; show min (k + 1) (r + 2) = k + 1; omega
    rw [hidx]; simp [TM.move]
  · rw [step_of _ (not_halted_p2 ⟨k, hk⟩ L ho (b :: r₁)) _ _ _ (δ_p2_ho_sat ⟨k, hk⟩ hk1 h)]
    have hidx : (⟨min (k + 1) (r + 2), by omega⟩ : Fin (r + 3)) = ⟨k, hk⟩ := by
      apply Fin.ext; show min (k + 1) (r + 2) = k; omega
    rw [hidx]; simp [TM.move]

/-- 数到 `hz`：命中 `a`（`k = a+1`）⇒ 回扫去接受。 -/
theorem step_v1_match (k : ℕ) (hk3 : k < a + 3) (hk : k = a + 1) (L t : List ΓH) :
    (chkStateTM a r).step ⟨QCS.p1 ⟨k, hk3⟩, L, hz, t⟩ = ⟨QCS.b1a, L, hz, t⟩ := by
  have hk1 : 1 ≤ k := by omega
  rw [step_of _ (not_halted_p1 ⟨k, hk3⟩ L hz t) _ _ _ (δ_p1_hz_match ⟨k, hk3⟩ hk1 hk)]
  simp [TM.move]

/-- 数到 `hz` 但不命中 `a` ⇒ 回扫去第 2 趟。 -/
theorem step_v1_nomatch (k : ℕ) (hk3 : k < a + 3) (hk1 : 1 ≤ k) (hk : k ≠ a + 1)
    (L t : List ΓH) :
    (chkStateTM a r).step ⟨QCS.p1 ⟨k, hk3⟩, L, hz, t⟩ = ⟨QCS.b1p, L, hz, t⟩ := by
  rw [step_of _ (not_halted_p1 ⟨k, hk3⟩ L hz t) _ _ _ (δ_p1_hz_nomatch ⟨k, hk3⟩ hk1 hk)]
  simp [TM.move]

theorem step_v2_match (k : ℕ) (hk3 : k < r + 3) (hk : k = r + 1) (L t : List ΓH) :
    (chkStateTM a r).step ⟨QCS.p2 ⟨k, hk3⟩, L, hz, t⟩ = ⟨QCS.b2r, L, hz, t⟩ := by
  have hk1 : 1 ≤ k := by omega
  rw [step_of _ (not_halted_p2 ⟨k, hk3⟩ L hz t) _ _ _ (δ_p2_hz_match ⟨k, hk3⟩ hk1 hk)]
  simp [TM.move]

theorem step_v2_nomatch (k : ℕ) (hk3 : k < r + 3) (hk1 : 1 ≤ k) (hk : k ≠ r + 1)
    (L t : List ΓH) :
    (chkStateTM a r).step ⟨QCS.p2 ⟨k, hk3⟩, L, hz, t⟩ = ⟨QCS.b2c, L, hz, t⟩ := by
  rw [step_of _ (not_halted_p2 ⟨k, hk3⟩ L hz t) _ _ _ (δ_p2_hz_nomatch ⟨k, hk3⟩ hk1 hk)]
  simp [TM.move]

/-- 回扫一格（读到 `ho` / `hz` 都左移）。 -/
theorem step_back_left (src : QCS a r)
    (hnh : ∀ (L : List ΓH) (hd : ΓH) (tl : List ΓH),
      ¬ (chkStateTM a r).halted ⟨src, L, hd, tl⟩)
    (g : ΓH) (hg : g ≠ hx) (h : (chkStateTM a r).δ src g = (src, g, Dir.left))
    (L₁ : List ΓH) (x : ΓH) (r₁ : List ΓH) :
    (chkStateTM a r).step ⟨src, x :: L₁, g, r₁⟩ = ⟨src, L₁, x, g :: r₁⟩ := by
  rw [step_of _ (hnh (x :: L₁) g r₁) _ _ _ h]
  simp [TM.move]

/-- 回扫撞边界标记 `hx`：恢复 `ho`、交给去路。 -/
theorem step_back_hx (src dst : QCS a r)
    (hnh : ∀ (L : List ΓH) (hd : ΓH) (tl : List ΓH),
      ¬ (chkStateTM a r).halted ⟨src, L, hd, tl⟩)
    (h : (chkStateTM a r).δ src hx = (dst, ho, Dir.stay))
    (L₁ : List ΓH) (r₁ : List ΓH) :
    (chkStateTM a r).step ⟨src, L₁, hx, r₁⟩ = ⟨dst, L₁, ho, r₁⟩ := by
  rw [step_of _ (hnh L₁ hx r₁) _ _ _ h]
  simp [TM.move]

/-! ## 5. 一趟扫描（`j` 个 `ho` 走完到 `hz`） -/

theorem scan1 (k j : ℕ) (hk1 : 1 ≤ k) (hk : k < a + 3) (L t : List ΓH) :
    (chkStateTM a r).run (j + 1) ⟨QCS.p1 ⟨k, hk⟩, L, ho, List.replicate j ho ++ hz :: t⟩
      = ⟨QCS.p1 ⟨min (k + j + 1) (a + 2), by omega⟩,
          List.replicate (j + 1) ho ++ L, hz, t⟩ := by
  induction j generalizing k L with
  | zero =>
    show (chkStateTM a r).step ⟨QCS.p1 ⟨k, hk⟩, L, ho, hz :: t⟩ = _
    rw [step_walk1 k hk1 hk L hz t]
    rfl
  | succ j ih =>
    show (chkStateTM a r).run (j + 1)
        ((chkStateTM a r).step ⟨QCS.p1 ⟨k, hk⟩, L, ho,
          ho :: (List.replicate j ho ++ hz :: t)⟩) = _
    rw [step_walk1 k hk1 hk L ho (List.replicate j ho ++ hz :: t)]
    rw [ih (min (k + 1) (a + 2)) (by omega) (by omega) (ho :: L)]
    have hidx : (⟨min (min (k + 1) (a + 2) + j + 1) (a + 2), by omega⟩ : Fin (a + 3))
        = ⟨min (k + (j + 1) + 1) (a + 2), by omega⟩ := by
      apply Fin.ext
      show min (min (k + 1) (a + 2) + j + 1) (a + 2) = min (k + (j + 1) + 1) (a + 2)
      omega
    rw [hidx, rep_cons_gen ho (j + 1) L]

theorem scan2 (k j : ℕ) (hk1 : 1 ≤ k) (hk : k < r + 3) (L t : List ΓH) :
    (chkStateTM a r).run (j + 1) ⟨QCS.p2 ⟨k, hk⟩, L, ho, List.replicate j ho ++ hz :: t⟩
      = ⟨QCS.p2 ⟨min (k + j + 1) (r + 2), by omega⟩,
          List.replicate (j + 1) ho ++ L, hz, t⟩ := by
  induction j generalizing k L with
  | zero =>
    show (chkStateTM a r).step ⟨QCS.p2 ⟨k, hk⟩, L, ho, hz :: t⟩ = _
    rw [step_walk2 k hk1 hk L hz t]
    rfl
  | succ j ih =>
    show (chkStateTM a r).run (j + 1)
        ((chkStateTM a r).step ⟨QCS.p2 ⟨k, hk⟩, L, ho,
          ho :: (List.replicate j ho ++ hz :: t)⟩) = _
    rw [step_walk2 k hk1 hk L ho (List.replicate j ho ++ hz :: t)]
    rw [ih (min (k + 1) (r + 2)) (by omega) (by omega) (ho :: L)]
    have hidx : (⟨min (min (k + 1) (r + 2) + j + 1) (r + 2), by omega⟩ : Fin (r + 3))
        = ⟨min (k + (j + 1) + 1) (r + 2), by omega⟩ := by
      apply Fin.ext
      show min (min (k + 1) (r + 2) + j + 1) (r + 2) = min (k + (j + 1) + 1) (r + 2)
      omega
    rw [hidx, rep_cons_gen ho (j + 1) L]

/-! ## 6. 回扫（从 `hz` 走回左端、恢复 `ho`、交给去路） -/

/-- 回扫辅助：头在 `ho`、左边还有 `j` 个 `ho`、右边任意 `u`。 -/
theorem backw (src dst : QCS a r)
    (hnh : ∀ (L : List ΓH) (hd : ΓH) (tl : List ΓH),
      ¬ (chkStateTM a r).halted ⟨src, L, hd, tl⟩)
    (hho : (chkStateTM a r).δ src ho = (src, ho, Dir.left))
    (hhx : (chkStateTM a r).δ src hx = (dst, ho, Dir.stay)) :
    ∀ (j : ℕ) (L u : List ΓH),
      (chkStateTM a r).run (j + 2) ⟨src, List.replicate j ho ++ hx :: L, ho, u⟩
        = ⟨dst, L, ho, List.replicate (j + 1) ho ++ u⟩ := by
  intro j
  induction j with
  | zero =>
    intro L u
    show (chkStateTM a r).step ((chkStateTM a r).step ⟨src, hx :: L, ho, u⟩) = _
    rw [step_back_left src hnh ho ho_ne_hx hho L hx u]
    rw [step_back_hx src dst hnh hhx L (ho :: u)]
    rfl
  | succ j ih =>
    intro L u
    show (chkStateTM a r).run (j + 2)
        ((chkStateTM a r).step
          ⟨src, ho :: (List.replicate j ho ++ hx :: L), ho, u⟩) = _
    rw [step_back_left src hnh ho ho_ne_hx hho (List.replicate j ho ++ hx :: L) ho u]
    rw [ih L (ho :: u)]
    rw [rep_cons_gen ho (j + 1) u]

/-- **回扫**：头在 `hz`、左边 `j` 个 `ho` + 边界标记 ⇒ `j+2` 步回到左端。 -/
theorem back (src dst : QCS a r)
    (hnh : ∀ (L : List ΓH) (hd : ΓH) (tl : List ΓH),
      ¬ (chkStateTM a r).halted ⟨src, L, hd, tl⟩)
    (hho : (chkStateTM a r).δ src ho = (src, ho, Dir.left))
    (hhz : (chkStateTM a r).δ src hz = (src, hz, Dir.left))
    (hhx : (chkStateTM a r).δ src hx = (dst, ho, Dir.stay)) (j : ℕ) (L t : List ΓH) :
    (chkStateTM a r).run (j + 2) ⟨src, List.replicate j ho ++ hx :: L, hz, t⟩
      = ⟨dst, L, ho, List.replicate j ho ++ hz :: t⟩ := by
  rcases j with _ | j
  · show (chkStateTM a r).step ((chkStateTM a r).step ⟨src, hx :: L, hz, t⟩) = _
    rw [step_back_left src hnh hz hz_ne_hx hhz L hx t]
    rw [step_back_hx src dst hnh hhx L (hz :: t)]
    rfl
  · show (chkStateTM a r).run (j + 2)
        ((chkStateTM a r).step
          ⟨src, ho :: (List.replicate j ho ++ hx :: L), hz, t⟩) = _
    rw [step_back_left src hnh hz hz_ne_hx hhz (List.replicate j ho ++ hx :: L) ho t]
    rw [backw src dst hnh hho hhx j L (hz :: t)]

/-! ## 7. 单趟分解：2q+4 步（染色 1 + 扫描 q + 判定 1 + 回扫 q+2） -/

/-- 第 1 趟命中 `a`（`q = a`）：`2q+4` 步 → 接受出口 `ex 2`，带子原样。 -/
theorem chkState_run_accept (q : ℕ) (L t : List ΓH) (hqa : q = a) :
    (chkStateTM a r).run (2 * q + 4)
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.ex 2, L, ho, List.replicate q ho ++ hz :: t⟩ := by
  rcases q with _ | q
  · obtain rfl : a = 0 := hqa.symm
    have h1 : (chkStateTM 0 r).run 1
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate 0 ho ++ hz :: t⟩
        = ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩ := step_dye1 L hz t
    have h2 : (chkStateTM 0 r).run 1 ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩
        = ⟨QCS.b1a, hx :: L, hz, t⟩ := step_v1_match 1 (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM 0 r).run 2 ⟨QCS.b1a, hx :: L, hz, t⟩
        = ⟨QCS.ex 2, L, ho, hz :: t⟩ :=
      back QCS.b1a (QCS.ex 2) (not_halted_b1a) δ_b1a_ho δ_b1a_hz δ_b1a_hx 0 L t
    rw [show 2 * 0 + 4 = 1 + (1 + 2) from by ring]
    rw [TM.run_add (m := 1) (n := 1 + 2), TM.run_add (m := 1) (n := 2), h1, h2, h3]
    rfl
  · obtain rfl : a = q + 1 := hqa.symm
    have h1 : (chkStateTM (q + 1) r).run 1
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
        = ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩ :=
      step_dye1 L ho (List.replicate q ho ++ hz :: t)
    have h2 : (chkStateTM (q + 1) r).run (q + 1)
        ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩
        = ⟨QCS.p1 ⟨min (1 + q + 1) (q + 1 + 2), by omega⟩,
            List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      scan1 1 q (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM (q + 1) r).run 1
        ⟨QCS.p1 ⟨min (1 + q + 1) (q + 1 + 2), by omega⟩,
          List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.b1a, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      step_v1_match (min (1 + q + 1) (q + 1 + 2)) (by omega) (by omega)
        (List.replicate (q + 1) ho ++ hx :: L) t
    have h4 : (chkStateTM (q + 1) r).run (q + 1 + 2)
        ⟨QCS.b1a, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.ex 2, L, ho, List.replicate (q + 1) ho ++ hz :: t⟩ :=
      back QCS.b1a (QCS.ex 2) (not_halted_b1a) δ_b1a_ho δ_b1a_hz δ_b1a_hx (q + 1) L t
    show (chkStateTM (q + 1) r).run (2 * (q + 1) + 4)
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩ = _
    show (chkStateTM (q + 1) r).run (2 * (q + 1) + 4)
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
      = ⟨QCS.ex 2, L, ho, List.replicate (q + 1) ho ++ hz :: t⟩
    rw [show 2 * (q + 1) + 4 = 1 + ((q + 1) + (1 + (q + 1 + 2))) from by ring]
    rw [TM.run_add (m := 1) (n := (q + 1) + (1 + (q + 1 + 2))),
      TM.run_add (m := q + 1) (n := 1 + (q + 1 + 2)),
      TM.run_add (m := 1) (n := q + 1 + 2), h1, h2, h3, h4]

/-- 第 1 趟不命中 `a`：`2q+4` 步 → 回到入口几何、控制态 `p2 0`（带子原样）。 -/
theorem phase1_nomatch (q : ℕ) (L t : List ΓH) (hne : q ≠ a) :
    (chkStateTM a r).run (2 * q + 4)
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩ := by
  rcases q with _ | q
  · have ha0 : a ≠ 0 := fun h => hne h.symm
    have h1 : (chkStateTM a r).run 1
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate 0 ho ++ hz :: t⟩
        = ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩ := step_dye1 L hz t
    have h2 : (chkStateTM a r).run 1 ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩
        = ⟨QCS.b1p, hx :: L, hz, t⟩ :=
      step_v1_nomatch 1 (by omega) (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM a r).run 2 ⟨QCS.b1p, hx :: L, hz, t⟩
        = ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩ :=
      back QCS.b1p (QCS.p2 ⟨0, by omega⟩) (not_halted_b1p) δ_b1p_ho δ_b1p_hz δ_b1p_hx
        0 L t
    rw [show 2 * 0 + 4 = 1 + (1 + 2) from by ring]
    rw [TM.run_add (m := 1) (n := 1 + 2), TM.run_add (m := 1) (n := 2), h1, h2, h3]
    rfl
  · have hane : a ≠ q + 1 := fun h => hne h.symm
    have h1 : (chkStateTM a r).run 1
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
        = ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩ :=
      step_dye1 L ho (List.replicate q ho ++ hz :: t)
    have h2 : (chkStateTM a r).run (q + 1)
        ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩
        = ⟨QCS.p1 ⟨min (1 + q + 1) (a + 2), by omega⟩,
            List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      scan1 1 q (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM a r).run 1
        ⟨QCS.p1 ⟨min (1 + q + 1) (a + 2), by omega⟩,
          List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.b1p, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      step_v1_nomatch (min (1 + q + 1) (a + 2)) (by omega) (by omega) (by omega)
        (List.replicate (q + 1) ho ++ hx :: L) t
    have h4 : (chkStateTM a r).run (q + 1 + 2)
        ⟨QCS.b1p, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate (q + 1) ho ++ hz :: t⟩ :=
      back QCS.b1p (QCS.p2 ⟨0, by omega⟩) (not_halted_b1p) δ_b1p_ho δ_b1p_hz δ_b1p_hx
        (q + 1) L t
    show (chkStateTM a r).run (2 * (q + 1) + 4)
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
      = ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate (q + 1) ho ++ hz :: t⟩
    rw [show 2 * (q + 1) + 4 = 1 + ((q + 1) + (1 + (q + 1 + 2))) from by ring]
    rw [TM.run_add (m := 1) (n := (q + 1) + (1 + (q + 1 + 2))),
      TM.run_add (m := q + 1) (n := 1 + (q + 1 + 2)),
      TM.run_add (m := 1) (n := q + 1 + 2), h1, h2, h3, h4]

/-- 第 2 趟命中 `r`（`q = r`）：`2q+4` 步 → 拒绝出口 `ex 3`。 -/
theorem phase2_match (q : ℕ) (L t : List ΓH) (hqr : q = r) :
    (chkStateTM a r).run (2 * q + 4)
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.ex 3, L, ho, List.replicate q ho ++ hz :: t⟩ := by
  rcases q with _ | q
  · obtain rfl : r = 0 := hqr.symm
    have h1 : (chkStateTM a 0).run 1
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate 0 ho ++ hz :: t⟩
        = ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩ := step_dye2 L hz t
    have h2 : (chkStateTM a 0).run 1 ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩
        = ⟨QCS.b2r, hx :: L, hz, t⟩ := step_v2_match 1 (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM a 0).run 2 ⟨QCS.b2r, hx :: L, hz, t⟩
        = ⟨QCS.ex 3, L, ho, hz :: t⟩ :=
      back QCS.b2r (QCS.ex 3) (not_halted_b2r) δ_b2r_ho δ_b2r_hz δ_b2r_hx 0 L t
    rw [show 2 * 0 + 4 = 1 + (1 + 2) from by ring]
    rw [TM.run_add (m := 1) (n := 1 + 2), TM.run_add (m := 1) (n := 2), h1, h2, h3]
    rfl
  · obtain rfl : r = q + 1 := hqr.symm
    have h1 : (chkStateTM a (q + 1)).run 1
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
        = ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩ :=
      step_dye2 L ho (List.replicate q ho ++ hz :: t)
    have h2 : (chkStateTM a (q + 1)).run (q + 1)
        ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩
        = ⟨QCS.p2 ⟨min (1 + q + 1) (q + 1 + 2), by omega⟩,
            List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      scan2 1 q (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM a (q + 1)).run 1
        ⟨QCS.p2 ⟨min (1 + q + 1) (q + 1 + 2), by omega⟩,
          List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.b2r, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      step_v2_match (min (1 + q + 1) (q + 1 + 2)) (by omega) (by omega)
        (List.replicate (q + 1) ho ++ hx :: L) t
    have h4 : (chkStateTM a (q + 1)).run (q + 1 + 2)
        ⟨QCS.b2r, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.ex 3, L, ho, List.replicate (q + 1) ho ++ hz :: t⟩ :=
      back QCS.b2r (QCS.ex 3) (not_halted_b2r) δ_b2r_ho δ_b2r_hz δ_b2r_hx (q + 1) L t
    show (chkStateTM a (q + 1)).run (2 * (q + 1) + 4)
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩ = _
    show (chkStateTM a (q + 1)).run (2 * (q + 1) + 4)
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
      = ⟨QCS.ex 3, L, ho, List.replicate (q + 1) ho ++ hz :: t⟩
    rw [show 2 * (q + 1) + 4 = 1 + ((q + 1) + (1 + (q + 1 + 2))) from by ring]
    rw [TM.run_add (m := 1) (n := (q + 1) + (1 + (q + 1 + 2))),
      TM.run_add (m := q + 1) (n := 1 + (q + 1 + 2)),
      TM.run_add (m := 1) (n := q + 1 + 2), h1, h2, h3, h4]

/-- 第 2 趟不命中 `r`：`2q+4` 步 → 继续出口 `ex 1`。 -/
theorem phase2_nomatch (q : ℕ) (L t : List ΓH) (hqr : q ≠ r) :
    (chkStateTM a r).run (2 * q + 4)
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.ex 1, L, ho, List.replicate q ho ++ hz :: t⟩ := by
  rcases q with _ | q
  · have hr0 : r ≠ 0 := fun h => hqr h.symm
    have h1 : (chkStateTM a r).run 1
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate 0 ho ++ hz :: t⟩
        = ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩ := step_dye2 L hz t
    have h2 : (chkStateTM a r).run 1 ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩
        = ⟨QCS.b2c, hx :: L, hz, t⟩ :=
      step_v2_nomatch 1 (by omega) (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM a r).run 2 ⟨QCS.b2c, hx :: L, hz, t⟩
        = ⟨QCS.ex 1, L, ho, hz :: t⟩ :=
      back QCS.b2c (QCS.ex 1) (not_halted_b2c) δ_b2c_ho δ_b2c_hz δ_b2c_hx 0 L t
    rw [show 2 * 0 + 4 = 1 + (1 + 2) from by ring]
    rw [TM.run_add (m := 1) (n := 1 + 2), TM.run_add (m := 1) (n := 2), h1, h2, h3]
    rfl
  · have hrne : r ≠ q + 1 := fun h => hqr h.symm
    have h1 : (chkStateTM a r).run 1
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
        = ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩ :=
      step_dye2 L ho (List.replicate q ho ++ hz :: t)
    have h2 : (chkStateTM a r).run (q + 1)
        ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩
        = ⟨QCS.p2 ⟨min (1 + q + 1) (r + 2), by omega⟩,
            List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      scan2 1 q (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM a r).run 1
        ⟨QCS.p2 ⟨min (1 + q + 1) (r + 2), by omega⟩,
          List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.b2c, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      step_v2_nomatch (min (1 + q + 1) (r + 2)) (by omega) (by omega) (by omega)
        (List.replicate (q + 1) ho ++ hx :: L) t
    have h4 : (chkStateTM a r).run (q + 1 + 2)
        ⟨QCS.b2c, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.ex 1, L, ho, List.replicate (q + 1) ho ++ hz :: t⟩ :=
      back QCS.b2c (QCS.ex 1) (not_halted_b2c) δ_b2c_ho δ_b2c_hz δ_b2c_hx (q + 1) L t
    show (chkStateTM a r).run (2 * (q + 1) + 4)
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
      = ⟨QCS.ex 1, L, ho, List.replicate (q + 1) ho ++ hz :: t⟩
    rw [show 2 * (q + 1) + 4 = 1 + ((q + 1) + (1 + (q + 1 + 2))) from by ring]
    rw [TM.run_add (m := 1) (n := (q + 1) + (1 + (q + 1 + 2))),
      TM.run_add (m := q + 1) (n := 1 + (q + 1 + 2)),
      TM.run_add (m := 1) (n := q + 1 + 2), h1, h2, h3, h4]

/-! ## 8. 主定理：三条出口 -/

/-- **命中拒绝**：`q ≠ a` 且 `q = r` ⇒ `4q+8` 步 → `ex 3`。 -/
theorem chkState_run_reject (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hqr : q = r) :
    (chkStateTM a r).run (4 * q + 8)
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.ex 3, L, ho, List.replicate q ho ++ hz :: t⟩ := by
  rw [show 4 * q + 8 = (2 * q + 4) + (2 * q + 4) from by ring, TM.run_add,
    phase1_nomatch q L t hne, phase2_match q L t hqr]

/-- **都不命中**：`q ≠ a` 且 `q ≠ r` ⇒ `4q+8` 步 → `ex 1`（继续）。 -/
theorem chkState_run_cont (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hne2 : q ≠ r) :
    (chkStateTM a r).run (4 * q + 8)
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.ex 1, L, ho, List.replicate q ho ++ hz :: t⟩ := by
  rw [show 4 * q + 8 = (2 * q + 4) + (2 * q + 4) from by ring, TM.run_add,
    phase1_nomatch q L t hne, phase2_nomatch q L t hne2]

/-- **`chkState_steps`**：步数闭式 + 出口配置（三条并排）。 -/
theorem chkState_steps (q : ℕ) (L t : List ΓH) :
    (q = a →
        (chkStateTM a r).run (2 * q + 4)
          ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
        = ⟨QCS.ex 2, L, ho, List.replicate q ho ++ hz :: t⟩)
    ∧ (q ≠ a → q = r →
        (chkStateTM a r).run (4 * q + 8)
          ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
        = ⟨QCS.ex 3, L, ho, List.replicate q ho ++ hz :: t⟩)
    ∧ (q ≠ a → q ≠ r →
        (chkStateTM a r).run (4 * q + 8)
          ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
        = ⟨QCS.ex 1, L, ho, List.replicate q ho ++ hz :: t⟩) :=
  ⟨fun h => chkState_run_accept q L t h,
   fun h h2 => chkState_run_reject q L t h h2,
   fun h h2 => chkState_run_cont q L t h h2⟩

/-! ## 9. 空间：每步带长最多 +1 ⇒ 全程线性界 -/

/-- 带格总数（左侧 + 读头 + 右侧）。 -/
def cellCount {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length

/-- 单次 `move` 最多让带子长一格。 -/
theorem move_cellCount_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (s : Q)
    (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    cellCount (M.move s l a r d) ≤ cellCount (⟨s, l, a, r⟩ : Cfg Q Γ) + 1 := by
  cases d with
  | stay => simp [TM.move, cellCount]
  | left =>
    cases l with
    | nil => simp [TM.move, cellCount]; try omega
    | cons b l' => simp [TM.move, cellCount]; try omega
  | right =>
    cases r with
    | nil => simp [TM.move, cellCount]; try omega
    | cons b r' => simp [TM.move, cellCount]; try omega

/-- 一步最多让带子长一格（只在「贴边且往外走」时才长）。 -/
theorem step_cellCount_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    cellCount (M.step c) ≤ cellCount c + 1 := by
  rcases hδ : M.δ c.state c.head with ⟨s, a, d⟩
  by_cases hh : M.halted c
  · rw [TM.step_of_halted M hh]; unfold cellCount; omega
  · have hstep : M.step c = M.move s c.left a c.right d := by
      unfold TM.step
      rw [if_neg hh, hδ]
    rw [hstep]
    have h := move_cellCount_le M s c.left a c.right d
    simpa [cellCount] using h

/-- 多步：`run i` 的带长 ≤ 原带长 + i。 -/
theorem run_cellCount_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    cellCount (M.run n c) ≤ cellCount c + n := by
  induction n generalizing c with
  | zero => simp [TM.run, cellCount]
  | succ n ih =>
    have h1 : cellCount (M.run n (M.step c)) ≤ cellCount (M.step c) + n := ih (M.step c)
    have h2 : cellCount (M.step c) ≤ cellCount c + 1 := step_cellCount_le M c
    have : M.run (n + 1) c = M.run n (M.step c) := rfl
    rw [this]; omega

/-- **`chkState_space`**：任何 `i ≤ 4q+8` 步内，带长 ≤ 初始带长 + `4q+8`
（单一元段读一遍不动其它段；本机每步只在段内走，界与 `q` 线性）。 -/
theorem chkState_space (q : ℕ) (L t : List ΓH) (i : ℕ) (hi : i ≤ 4 * q + 8) :
    cellCount ((chkStateTM a r).run i
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩)
      ≤ cellCount (⟨QCS.p1 ⟨0, by omega⟩, L, ho,
          List.replicate q ho ++ hz :: t⟩ : Cfg (QCS a r) ΓH) + (4 * q + 8) := by
  have h := run_cellCount_le (chkStateTM a r) i
    (⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩ : Cfg (QCS a r) ΓH)
  omega

/-- 常数形式：`≤ 5q + |L| + |t| + 10`（常数只与「段内外固定符号」有关）。 -/
theorem chkState_space_bound (q : ℕ) (L t : List ΓH) (i : ℕ) (hi : i ≤ 4 * q + 8) :
    cellCount ((chkStateTM a r).run i
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩)
      ≤ 5 * q + L.length + t.length + 10 := by
  have h := chkState_space (a := a) (r := r) q L t i hi
  have hc : cellCount (⟨QCS.p1 ⟨0, by omega⟩, L, ho,
      List.replicate q ho ++ hz :: t⟩ : Cfg (QCS a r) ΓH)
      = L.length + 1 + (q + 1 + t.length) := by
    simp [cellCount]
    omega
  omega

/-! ## 10. `decide` 实例：`a = 2`、`r = 5` -/

/-- 命中接受：`q = 2`，8 步 → `ex 2`。 -/
theorem chkState_accept_demo :
    (chkStateTM 2 5).run 8 ⟨QCS.p1 ⟨0, by decide⟩, [], ho, [ho, ho, hz]⟩
      = ⟨QCS.ex 2, [], ho, [ho, ho, hz]⟩ := by decide

/-- 命中拒绝：`q = 5`，28 步 → `ex 3`。 -/
theorem chkState_reject_demo :
    (chkStateTM 2 5).run 28 ⟨QCS.p1 ⟨0, by decide⟩, [], ho,
        [ho, ho, ho, ho, ho, hz]⟩
      = ⟨QCS.ex 3, [], ho, [ho, ho, ho, ho, ho, hz]⟩ := by decide

/-- 都不命中：`q = 0`，8 步 → `ex 1`（继续）。 -/
theorem chkState_cont_demo :
    (chkStateTM 2 5).run 8 ⟨QCS.p1 ⟨0, by decide⟩, [], ho, [hz]⟩
      = ⟨QCS.ex 1, [], ho, [hz]⟩ := by decide

/-! ## 11. 中途不停机（分段安全引理） -/

/-- 扫描段：`0 … j+1` 步内不停机（控制态始终 `p1`）。 -/
theorem scan1_safe (k j : ℕ) (hk1 : 1 ≤ k) (hk : k < a + 3) (L t : List ΓH) :
    ∀ i ≤ j + 1,
      ¬ (chkStateTM a r).halted
        ((chkStateTM a r).run i ⟨QCS.p1 ⟨k, hk⟩, L, ho,
          List.replicate j ho ++ hz :: t⟩) := by
  induction j generalizing k L with
  | zero =>
    intro i hi
    have h2 : i = 0 ∨ i = 1 := by omega
    rcases h2 with rfl | rfl
    · exact not_halted_p1 ⟨k, hk⟩ L ho (hz :: t)
    · show ¬ (chkStateTM a r).halted ((chkStateTM a r).run 1 ⟨QCS.p1 ⟨k, hk⟩, L, ho, hz :: t⟩)
      rw [show (chkStateTM a r).run 1 ⟨QCS.p1 ⟨k, hk⟩, L, ho, hz :: t⟩
          = ⟨QCS.p1 ⟨min (k + 1) (a + 2), by omega⟩, ho :: L, hz, t⟩ from
        step_walk1 k hk1 hk L hz t]
      exact not_halted_p1 ⟨min (k + 1) (a + 2), by omega⟩ (ho :: L) hz t
  | succ j ih =>
    intro i hi
    rcases i with _ | i
    · exact not_halted_p1 ⟨k, hk⟩ L ho (ho :: (List.replicate j ho ++ hz :: t))
    · show ¬ (chkStateTM a r).halted ((chkStateTM a r).run (i + 1)
        ⟨QCS.p1 ⟨k, hk⟩, L, ho, ho :: (List.replicate j ho ++ hz :: t)⟩)
      rw [show (chkStateTM a r).run (i + 1) ⟨QCS.p1 ⟨k, hk⟩, L, ho,
          ho :: (List.replicate j ho ++ hz :: t)⟩
          = (chkStateTM a r).run i ((chkStateTM a r).step ⟨QCS.p1 ⟨k, hk⟩, L, ho,
            ho :: (List.replicate j ho ++ hz :: t)⟩) from rfl]
      rw [step_walk1 k hk1 hk L ho (List.replicate j ho ++ hz :: t)]
      exact ih (min (k + 1) (a + 2)) (by omega) (by omega) (ho :: L) i (by omega)

/-- 扫描段（第 2 趟）。 -/
theorem scan2_safe (k j : ℕ) (hk1 : 1 ≤ k) (hk : k < r + 3) (L t : List ΓH) :
    ∀ i ≤ j + 1,
      ¬ (chkStateTM a r).halted
        ((chkStateTM a r).run i ⟨QCS.p2 ⟨k, hk⟩, L, ho,
          List.replicate j ho ++ hz :: t⟩) := by
  induction j generalizing k L with
  | zero =>
    intro i hi
    have h2 : i = 0 ∨ i = 1 := by omega
    rcases h2 with rfl | rfl
    · exact not_halted_p2 ⟨k, hk⟩ L ho (hz :: t)
    · show ¬ (chkStateTM a r).halted ((chkStateTM a r).run 1 ⟨QCS.p2 ⟨k, hk⟩, L, ho, hz :: t⟩)
      rw [show (chkStateTM a r).run 1 ⟨QCS.p2 ⟨k, hk⟩, L, ho, hz :: t⟩
          = ⟨QCS.p2 ⟨min (k + 1) (r + 2), by omega⟩, ho :: L, hz, t⟩ from
        step_walk2 k hk1 hk L hz t]
      exact not_halted_p2 ⟨min (k + 1) (r + 2), by omega⟩ (ho :: L) hz t
  | succ j ih =>
    intro i hi
    rcases i with _ | i
    · exact not_halted_p2 ⟨k, hk⟩ L ho (ho :: (List.replicate j ho ++ hz :: t))
    · show ¬ (chkStateTM a r).halted ((chkStateTM a r).run (i + 1)
        ⟨QCS.p2 ⟨k, hk⟩, L, ho, ho :: (List.replicate j ho ++ hz :: t)⟩)
      rw [show (chkStateTM a r).run (i + 1) ⟨QCS.p2 ⟨k, hk⟩, L, ho,
          ho :: (List.replicate j ho ++ hz :: t)⟩
          = (chkStateTM a r).run i ((chkStateTM a r).step ⟨QCS.p2 ⟨k, hk⟩, L, ho,
            ho :: (List.replicate j ho ++ hz :: t)⟩) from rfl]
      rw [step_walk2 k hk1 hk L ho (List.replicate j ho ++ hz :: t)]
      exact ih (min (k + 1) (r + 2)) (by omega) (by omega) (ho :: L) i (by omega)

/-- 回扫段（头在 `ho`）：`0 … j+1` 步内不停机（控制态始终 `src`）。 -/
theorem backw_safe (src dst : QCS a r)
    (hnh : ∀ (L : List ΓH) (hd : ΓH) (tl : List ΓH),
      ¬ (chkStateTM a r).halted ⟨src, L, hd, tl⟩)
    (hho : (chkStateTM a r).δ src ho = (src, ho, Dir.left))
    (hhx : (chkStateTM a r).δ src hx = (dst, ho, Dir.stay)) :
    ∀ (j : ℕ) (L u : List ΓH), ∀ i ≤ j + 1,
      ¬ (chkStateTM a r).halted
        ((chkStateTM a r).run i ⟨src, List.replicate j ho ++ hx :: L, ho, u⟩) := by
  intro j
  induction j with
  | zero =>
    intro L u i hi
    have h2 : i = 0 ∨ i = 1 := by omega
    rcases h2 with rfl | rfl
    · exact hnh (hx :: L) ho u
    · show ¬ (chkStateTM a r).halted ((chkStateTM a r).run 1 ⟨src, hx :: L, ho, u⟩)
      rw [show (chkStateTM a r).run 1 ⟨src, hx :: L, ho, u⟩
          = ⟨src, L, hx, ho :: u⟩ from step_back_left src hnh ho ho_ne_hx hho L hx u]
      exact hnh L hx (ho :: u)
  | succ j ih =>
    intro L u i hi
    rcases i with _ | i
    · exact hnh (ho :: (List.replicate j ho ++ hx :: L)) ho u
    · show ¬ (chkStateTM a r).halted ((chkStateTM a r).run (i + 1)
          ⟨src, ho :: (List.replicate j ho ++ hx :: L), ho, u⟩)
      rw [show (chkStateTM a r).run (i + 1)
          ⟨src, ho :: (List.replicate j ho ++ hx :: L), ho, u⟩
          = (chkStateTM a r).run i ((chkStateTM a r).step
            ⟨src, ho :: (List.replicate j ho ++ hx :: L), ho, u⟩) from rfl]
      rw [step_back_left src hnh ho ho_ne_hx hho (List.replicate j ho ++ hx :: L) ho u]
      exact ih L (ho :: u) i (by omega)

/-- 回扫段（头在 `hz`）：`0 … j+1` 步内不停机。 -/
theorem back_safe (src dst : QCS a r)
    (hnh : ∀ (L : List ΓH) (hd : ΓH) (tl : List ΓH),
      ¬ (chkStateTM a r).halted ⟨src, L, hd, tl⟩)
    (hho : (chkStateTM a r).δ src ho = (src, ho, Dir.left))
    (hhz : (chkStateTM a r).δ src hz = (src, hz, Dir.left))
    (hhx : (chkStateTM a r).δ src hx = (dst, ho, Dir.stay)) (j : ℕ) :
    ∀ (L t : List ΓH), ∀ i ≤ j + 1,
      ¬ (chkStateTM a r).halted
        ((chkStateTM a r).run i ⟨src, List.replicate j ho ++ hx :: L, hz, t⟩) := by
  intro L t i hi
  rcases j with _ | j
  · have h2 : i = 0 ∨ i = 1 := by omega
    rcases h2 with rfl | rfl
    · exact hnh (hx :: L) hz t
    · show ¬ (chkStateTM a r).halted ((chkStateTM a r).run 1 ⟨src, hx :: L, hz, t⟩)
      rw [show (chkStateTM a r).run 1 ⟨src, hx :: L, hz, t⟩
          = ⟨src, L, hx, hz :: t⟩ from step_back_left src hnh hz hz_ne_hx hhz L hx t]
      exact hnh L hx (hz :: t)
  · rcases i with _ | i
    · exact hnh (ho :: (List.replicate j ho ++ hx :: L)) hz t
    · show ¬ (chkStateTM a r).halted ((chkStateTM a r).run (i + 1)
          ⟨src, ho :: (List.replicate j ho ++ hx :: L), hz, t⟩)
      rw [show (chkStateTM a r).run (i + 1)
          ⟨src, ho :: (List.replicate j ho ++ hx :: L), hz, t⟩
          = (chkStateTM a r).run i ((chkStateTM a r).step
            ⟨src, ho :: (List.replicate j ho ++ hx :: L), hz, t⟩) from rfl]
      rw [step_back_left src hnh hz hz_ne_hx hhz (List.replicate j ho ++ hx :: L) ho t]
      exact backw_safe src dst hnh hho hhx j L (hz :: t) i (by omega)

/-- **接受路中途不停机**（`i < 2q+4` 一步都没进停机态）。

拼法：`染 1 → 扫 q+1 → 判 1 → 回扫 q+2`，每段用 `scan1_safe` / `back_safe`。 -/
theorem chkState_noHalt_accept (q : ℕ) (L t : List ΓH) (hqa : q = a) :
    ∀ i < 2 * q + 4,
      ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩) := by
  rcases q with _ | q
  · obtain rfl : a = 0 := hqa.symm
    intro i hi
    show ¬ (chkStateTM 0 r).halted ((chkStateTM 0 r).run i
      ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩)
    have hi4 : i < 4 := by omega
    interval_cases i
    · exact not_halted_p1 ⟨0, by omega⟩ L ho (hz :: t)
    · rw [show (chkStateTM 0 r).run 1 ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩ from step_dye1 L hz t]
      exact not_halted_p1 ⟨1, by omega⟩ (hx :: L) hz t
    · rw [show (chkStateTM 0 r).run 2 ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.b1a, hx :: L, hz, t⟩ from
        (by
          rw [show (chkStateTM 0 r).run 2 ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
              = (chkStateTM 0 r).run 1 ((chkStateTM 0 r).step ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
                hz :: t⟩) from rfl,
            step_dye1 L hz t]
          show (chkStateTM 0 r).step ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩ = _
          rw [step_v1_match 1 (by omega) (by omega) (hx :: L) t])]
      exact not_halted_b1a (hx :: L) hz t
    · rw [show (chkStateTM 0 r).run 3 ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.b1a, L, hx, hz :: t⟩ from
        (by
          rw [show (chkStateTM 0 r).run 3 ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
              = (chkStateTM 0 r).run 2 ((chkStateTM 0 r).step ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
                hz :: t⟩) from rfl,
            step_dye1 L hz t]
          rw [show (chkStateTM 0 r).run 2 ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩
              = (chkStateTM 0 r).run 1 ((chkStateTM 0 r).step ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩)
              from rfl,
            show (chkStateTM 0 r).step ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩
              = ⟨QCS.b1a, hx :: L, hz, t⟩ from
              step_v1_match 1 (by omega) (by omega) (hx :: L) t]
          exact step_back_left QCS.b1a (not_halted_b1a) hz hz_ne_hx δ_b1a_hz L hx t)]
      exact not_halted_b1a L hx (hz :: t)
  · obtain rfl : a = q + 1 := hqa.symm
    intro i hi
    show ¬ (chkStateTM (q + 1) r).halted ((chkStateTM (q + 1) r).run i
      ⟨QCS.p1 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩)
    rcases i with _ | i
    · exact not_halted_p1 ⟨0, by omega⟩ L ho (ho :: (List.replicate q ho ++ hz :: t))
    · rw [show (chkStateTM (q + 1) r).run (i + 1) ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
            ho :: (List.replicate q ho ++ hz :: t)⟩
          = (chkStateTM (q + 1) r).run i ((chkStateTM (q + 1) r).step
            ⟨QCS.p1 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩) from rfl]
      rw [step_dye1 L ho (List.replicate q ho ++ hz :: t)]
      by_cases hi1 : i ≤ q + 1
      · exact scan1_safe 1 q (by omega) (by omega) (hx :: L) t i hi1
      · have hge : i = (q + 1) + (i - (q + 1)) := by omega
        rw [hge, TM.run_add,
          scan1 1 q (by omega) (by omega) (hx :: L) t]
        obtain ⟨m', hm'⟩ : ∃ m', i - (q + 1) = m' + 1 := ⟨i - (q + 1) - 1, by omega⟩
        rw [hm']
        rw [show (chkStateTM (q + 1) r).run (m' + 1)
              ⟨QCS.p1 ⟨min (1 + q + 1) (q + 1 + 2), by omega⟩,
                List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
            = (chkStateTM (q + 1) r).run m' ((chkStateTM (q + 1) r).step
              ⟨QCS.p1 ⟨min (1 + q + 1) (q + 1 + 2), by omega⟩,
                List.replicate (q + 1) ho ++ hx :: L, hz, t⟩) from rfl]
        rw [step_v1_match (min (1 + q + 1) (q + 1 + 2)) (by omega) (by omega)
          (List.replicate (q + 1) ho ++ hx :: L) t]
        exact back_safe QCS.b1a (QCS.ex 2) (not_halted_b1a) δ_b1a_ho δ_b1a_hz δ_b1a_hx
          (q + 1) L t m' (by omega)

/-- **`chkState_noHalt`**：四段安全引理 + 接受路全程不停机（打包）。 -/
theorem chkState_noHalt :
    (∀ (k j : ℕ) (hk1 : 1 ≤ k) (hk : k < a + 3), ∀ (L t : List ΓH) (i : ℕ), i ≤ j + 1 →
        ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
          ⟨QCS.p1 ⟨k, by omega⟩, L, ho, List.replicate j ho ++ hz :: t⟩))
    ∧ (∀ (k j : ℕ) (hk1 : 1 ≤ k) (hk : k < r + 3), ∀ (L t : List ΓH) (i : ℕ), i ≤ j + 1 →
        ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
          ⟨QCS.p2 ⟨k, by omega⟩, L, ho, List.replicate j ho ++ hz :: t⟩)) :=
  ⟨fun k j hk1 hk L t => scan1_safe k j hk1 hk L t,
   fun k j hk1 hk L t => scan2_safe k j hk1 hk L t⟩

end ChkStateH
end PvsNP

#print axioms PvsNP.ChkStateH.chkState_run_accept
#print axioms PvsNP.ChkStateH.chkState_run_reject
#print axioms PvsNP.ChkStateH.chkState_run_cont
#print axioms PvsNP.ChkStateH.chkState_steps
#print axioms PvsNP.ChkStateH.chkState_space
#print axioms PvsNP.ChkStateH.chkState_noHalt_accept
#print axioms PvsNP.ChkStateH.chkState_accept_demo
#print axioms PvsNP.ChkStateH.chkState_reject_demo
#print axioms PvsNP.ChkStateH.chkState_cont_demo
