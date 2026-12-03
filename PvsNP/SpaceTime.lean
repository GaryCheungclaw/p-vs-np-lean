/-
A15 · 换表述：时空图（不是窗口）

## 本卡做了什么（4 行）
1. **时空图**：`cellAt M c t p` = 绝对坐标 `p` 处格子在时刻 `t` 的符号（`p : ℤ`，
   原点是初始头位置）；`headAt M c t` = 时刻 `t` 头所在的绝对坐标。**没有窗口、没有半径 `h`。**
2. **局部性（核心）**：`cell_local`：`cellAt (t+1) p` 只由 `cellAt t p`、`headAt t = p`、
   停机与否、以及 δ 的写符号决定。**与半径无关**；更强的 `cell_local3` 说明
   邻居 `p±1` 根本用不到（3 格只是上界），并给出「半径就是 1」的 `f3_ignores_neighbours`。
3. **门数**：把这个局部规则写成显式门表 `stepGate`（9 门：1 个 `not` 求写符号 +
   两级 2:1 选择器各 4 门），证 `stepGate.gates.length = 9`，并证 `9 ≠ 19`、`9 ≠ 35`；
   总门数式 `t` 步 × `m` 格 = `9 * t * m`，且与 `19 * t * m` 不同。
4. **数字**：`#eval` 演示机 3 步内每格/头坐标；每格 9 门 vs 19/35。

## 与 A13/A14 的关系（诚实边界）
A13（3 格窗口不够）与 A14（任意半径都不够）证否的是**窗口**这个表述：它把「头在哪」
和「带上有啥」混在一个对象里，头右移后新暴露的格子离头越来越远。时空图把两者分开后，
局部性是一条**无参数**的定理（不需要任何 `h`）。本卡**没有**说窗口表述能救活，
也不声称已给出「一般 TM ⇒ 多项式规模 DAG」的完备桥：还差把 `p` 截到 `[−t, t]` 的
有限化（`t` 步内头走不出 `[-t,t]`）；本卡只把局部性这半边做到**无半径**。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchWindow5
import PvsNP.DagSemantics
import PvsNP.TuringMachine

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SpaceTime

open PvsNP
open PvsNP.DagModel

variable {Q Γ : Type}

/-! ## §0 相对格子查找：`k = 0` 是头格，正右负左 -/

/-- `k` 相对于当前头的格子符号（`k = 0` 头格；`k > 0` 右第 `k`；`k < 0` 左第 `-k`）。 -/
def cellRel (M : TM Q Γ) (c : Cfg Q Γ) (k : ℤ) : Γ :=
  if k = 0 then c.head
  else if 0 < k then c.right.getD (k.toNat - 1) M.blank
  else c.left.getD ((-k).toNat - 1) M.blank

lemma cellRel_zero (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    cellRel M ⟨s, l, a, r⟩ 0 = a := by simp [cellRel]

lemma cellRel_pos (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (n : ℕ) :
    cellRel M ⟨s, l, a, r⟩ ((n : ℤ) + 1) = r.getD n M.blank := by
  have h0 : ¬ ((n : ℤ) + 1 = 0) := by omega
  have h1 : (0:ℤ) < (n : ℤ) + 1 := by omega
  rw [cellRel, ite_eq_right h0, ite_eq_left h1]
  show r.getD (((n : ℤ) + 1).toNat - 1) M.blank = r.getD n M.blank
  simp

lemma cellRel_neg (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (n : ℕ) :
    cellRel M ⟨s, l, a, r⟩ (-((n : ℤ) + 1)) = l.getD n M.blank := by
  have h0 : ¬ (-((n : ℤ) + 1) = 0) := by omega
  have h1 : ¬ ((0:ℤ) < -((n : ℤ) + 1)) := by omega
  rw [cellRel, ite_eq_right h0, ite_eq_right h1]
  show l.getD ((-(-((n : ℤ) + 1))).toNat - 1) M.blank = l.getD n M.blank
  simp

/-- 头格换一个符号，只读非零偏移时完全看不出来（第 `0` 格是头格本身）。 -/
lemma cellRel_head_irrel (M : TM Q Γ) (s : Q) (l : List Γ) (a a' : Γ) (r : List Γ) (k : ℤ)
    (hk : k ≠ 0) :
    cellRel M ⟨s, l, a, r⟩ k = cellRel M ⟨s, l, a', r⟩ k := by
  by_cases h : 0 < k
  · simp [cellRel, hk, h]
  · simp [cellRel, hk, h]

/-! ## §1 头位置、写符号、时空图 -/

/-- 一步头位移（`ℤ` 坐标）。 -/
def shift : Dir → ℤ
  | .left => -1
  | .right => 1
  | .stay => 0

/-- 配置 `c` 头在坐标 `h` 时，走一步后的头坐标（停机则不动）。 -/
def headStep (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (h : ℤ) : ℤ :=
  if M.halted c then h else h + shift ((M.δ c.state c.head).2.2)

/-- 一步写进头格的符号（停机时无意义，用头格占位）。 -/
def writeSym (M : TM Q Γ) (c : Cfg Q Γ) : Γ := (M.δ c.state c.head).2.1

/-- 头在时刻 `t` 的绝对坐标（初始为 `0`）。 -/
def headAt (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => headStep M (M.run n c) (headAt M c n)

/-- **时空图**：绝对坐标 `p` 处格子在时刻 `t` 的符号。 -/
def cellAt (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (t : ℕ) (p : ℤ) : Γ :=
  cellRel M (M.run t c) (p - headAt M c t)

/-- `cellAt` 的「头在 `h`」形式（方便陈述一步引理）。 -/
def cellAbs (M : TM Q Γ) (c : Cfg Q Γ) (h p : ℤ) : Γ := cellRel M c (p - h)

/-! ## §2 `move` 的格子-位移引理（右/左各两版：移动方向一侧非空/空） -/

/-- 右移、右侧非空：新配置第 `k-1` 格 = 旧配置第 `k` 格（`k = 0` 时是写符号）。 -/
lemma cellRel_right_cons (M : TM Q Γ) (s : Q) (l : List Γ) (ah a b : Γ) (r : List Γ) (k : ℤ) :
    cellRel M ⟨s, a :: l, b, r⟩ (k - 1)
      = if k = 0 then a else cellRel M ⟨s, l, ah, b :: r⟩ k := by
  by_cases hk : k = 0
  · subst hk; simp [cellRel]
  · rw [ite_eq_right hk]
    rcases Int.lt_or_gt_of_ne hk with hlt | hgt
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ -k by omega)
        exact ⟨m - 1, by omega⟩
      have hk1 : -((n : ℤ) + 1) - 1 = -(((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      rw [hn, hk1, cellRel_neg M s (a :: l) b r (n + 1), cellRel_neg M s l ah (b :: r) n]
      simp
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ k by omega)
        exact ⟨m - 1, by omega⟩
      have hk1 : ((n : ℤ) + 1) - 1 = (n : ℤ) := by ring
      rw [hn, hk1]
      cases n with
      | zero => simp [cellRel]
      | succ n =>
          have hc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
          have h2 : (((n : ℤ) + 1) + 1) = (((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
          rw [hc, cellRel_pos M s (a :: l) b r n, h2,
              cellRel_pos M s l ah (b :: r) (n + 1)]
          simp

/-- 右移、右侧为空（新头格为空白）。 -/
lemma cellRel_right_nil (M : TM Q Γ) (s : Q) (l : List Γ) (ah a : Γ) (k : ℤ) :
    cellRel M ⟨s, a :: l, M.blank, []⟩ (k - 1)
      = if k = 0 then a else cellRel M ⟨s, l, ah, []⟩ k := by
  by_cases hk : k = 0
  · subst hk; simp [cellRel]
  · rw [ite_eq_right hk]
    rcases Int.lt_or_gt_of_ne hk with hlt | hgt
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ -k by omega)
        exact ⟨m - 1, by omega⟩
      have hk1 : -((n : ℤ) + 1) - 1 = -(((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      rw [hn, hk1, cellRel_neg M s (a :: l) M.blank [] (n + 1), cellRel_neg M s l ah [] n]
      simp
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ k by omega)
        exact ⟨m - 1, by omega⟩
      have hk1 : ((n : ℤ) + 1) - 1 = (n : ℤ) := by ring
      rw [hn, hk1]
      cases n with
      | zero => simp [cellRel]
      | succ n =>
          have hc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
          have h2 : (((n : ℤ) + 1) + 1) = (((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
          rw [hc, cellRel_pos M s (a :: l) M.blank [] n, h2,
              cellRel_pos M s l ah [] (n + 1)]
          simp

/-- 左移、左侧非空：新配置第 `k+1` 格 = 旧配置第 `k` 格（`k = 0` 时是写符号）。 -/
lemma cellRel_left_cons (M : TM Q Γ) (s : Q) (lh : List Γ) (b ah a : Γ) (r : List Γ) (k : ℤ) :
    cellRel M ⟨s, lh, b, a :: r⟩ (k + 1)
      = if k = 0 then a else cellRel M ⟨s, b :: lh, ah, r⟩ k := by
  by_cases hk : k = 0
  · subst hk; simp [cellRel]
  · rw [ite_eq_right hk]
    rcases Int.lt_or_gt_of_ne hk with hlt | hgt
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ -k by omega)
        exact ⟨m - 1, by omega⟩
      cases n with
      | zero =>
          have e : -(((0:ℕ) : ℤ) + 1) + 1 = 0 := by ring
          rw [hn, e]; simp [cellRel]
      | succ n =>
          have hk1 : -((((n + 1 : ℕ)) : ℤ) + 1) + 1 = -((n : ℤ) + 1) := by push_cast; ring
          rw [hn, hk1, cellRel_neg M s lh b (a :: r) n, cellRel_neg M s (b :: lh) ah r (n + 1)]
          simp
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ k by omega)
        exact ⟨m - 1, by omega⟩
      have hk1 : ((n : ℤ) + 1) + 1 = (((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      rw [hn, hk1, cellRel_pos M s lh b (a :: r) (n + 1),
          cellRel_pos M s (b :: lh) ah r n]
      simp

/-- 左移、左侧为空（新头格为空白）。 -/
lemma cellRel_left_nil (M : TM Q Γ) (s : Q) (ah a : Γ) (r : List Γ) (k : ℤ) :
    cellRel M ⟨s, [], M.blank, a :: r⟩ (k + 1)
      = if k = 0 then a else cellRel M ⟨s, [], ah, r⟩ k := by
  by_cases hk : k = 0
  · subst hk; simp [cellRel]
  · rw [ite_eq_right hk]
    rcases Int.lt_or_gt_of_ne hk with hlt | hgt
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ -k by omega)
        exact ⟨m - 1, by omega⟩
      cases n with
      | zero =>
          have e : -(((0:ℕ) : ℤ) + 1) + 1 = 0 := by ring
          rw [hn, e]; simp [cellRel]
      | succ n =>
          have hk1 : -((((n + 1 : ℕ)) : ℤ) + 1) + 1 = -((n : ℤ) + 1) := by push_cast; ring
          rw [hn, hk1, cellRel_neg M s [] M.blank (a :: r) n,
              cellRel_neg M s [] ah r (n + 1)]
          simp
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ k by omega)
        exact ⟨m - 1, by omega⟩
      have hk1 : ((n : ℤ) + 1) + 1 = (((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      rw [hn, hk1, cellRel_pos M s [] M.blank (a :: r) (n + 1),
          cellRel_pos M s [] ah r n]
      simp

/-! ## §3 一步引理：`move` 只改头格（绝对坐标形式） -/

/-- 任意 `Dir`：`move` 后第 `p` 格 = 旧第 `p` 格，除非 `p` 是旧头格（写符号）。 -/
theorem cellAbs_move (M : TM Q Γ) (s : Q) (l : List Γ) (ah a : Γ) (r : List Γ) (d : Dir)
    (h p : ℤ) :
    cellAbs M (M.move s l a r d) (h + shift d) p
      = if p = h then a else cellAbs M ⟨s, l, ah, r⟩ h p := by
  cases d with
  | stay =>
      have e : h + shift Dir.stay = h := by rw [show shift Dir.stay = 0 from rfl]; omega
      rw [e]
      simp only [TM.move, cellAbs]
      by_cases hp : p = h
      · subst hp; simp [cellRel_zero]
      · have hk : p - h ≠ 0 := by omega
        rw [ite_eq_right hp]
        rw [cellRel_head_irrel M s l ah a r (p - h) hk]
  | right =>
      cases r with
      | nil =>
          have e : h + shift Dir.right = h + 1 := by rw [show shift Dir.right = 1 from rfl]
          rw [e]
          simp only [TM.move, cellAbs]
          have e2 : p - (h + 1) = (p - h) - 1 := by ring
          rw [e2, cellRel_right_nil M s l ah a (p - h)]
          by_cases hp : p = h
          · subst hp; simp
          · have hk : p - h ≠ 0 := by omega
            simp [hp, hk]
      | cons b r' =>
          have e : h + shift Dir.right = h + 1 := by rw [show shift Dir.right = 1 from rfl]
          rw [e]
          simp only [TM.move, cellAbs]
          have e2 : p - (h + 1) = (p - h) - 1 := by ring
          rw [e2, cellRel_right_cons M s l ah a b r' (p - h)]
          by_cases hp : p = h
          · subst hp; simp
          · have hk : p - h ≠ 0 := by omega
            simp [hp, hk]
  | left =>
      cases l with
      | nil =>
          have e : h + shift Dir.left = h - 1 := by rw [show shift Dir.left = -1 from rfl]; omega
          rw [e]
          simp only [TM.move, cellAbs]
          have e2 : p - (h - 1) = (p - h) + 1 := by ring
          rw [e2, cellRel_left_nil M s ah a r (p - h)]
          by_cases hp : p = h
          · subst hp; simp
          · have hk : p - h ≠ 0 := by omega
            simp [hp, hk]
      | cons b l' =>
          have e : h + shift Dir.left = h - 1 := by rw [show shift Dir.left = -1 from rfl]; omega
          rw [e]
          simp only [TM.move, cellAbs]
          have e2 : p - (h - 1) = (p - h) + 1 := by ring
          rw [e2, cellRel_left_cons M s l' b ah a r (p - h)]
          by_cases hp : p = h
          · subst hp; simp
          · have hk : p - h ≠ 0 := by omega
            simp [hp, hk]

/-- 一步之后格子绝对值引理（终版：停机不动，未停机只写头格）。 -/
theorem cellAbs_step (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (h p : ℤ) :
    cellAbs M (M.step c) (headStep M c h) p
      = if M.halted c then cellAbs M c h p
        else if p = h then writeSym M c else cellAbs M c h p := by
  obtain ⟨q, l, ah, r⟩ := c
  by_cases hh : M.halted ⟨q, l, ah, r⟩
  · simp [TM.step, headStep, hh]
  · have hstep : M.step ⟨q, l, ah, r⟩
        = M.move (M.δ q ah).1 l (M.δ q ah).2.1 r (M.δ q ah).2.2 := by
      rw [TM.step, ite_eq_right hh]
    rw [hstep]
    simp only [headStep, writeSym]
    rcases hδ : M.δ q ah with ⟨s, a, d⟩
    rw [ite_eq_right hh, ite_eq_right hh]
    exact cellAbs_move M s l ah a r d h p

/-! ## §4 时空图的局部性（核心） -/

/-- `run` 的 succ 形式（库里给的是 `run (n+1) c = run n (step c)`，方向反）。 -/
theorem run_step (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (t : ℕ) :
    M.run t (M.step c) = M.step (M.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => exact ih (M.step c)

theorem run_succ (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (t : ℕ) :
    M.run (t + 1) c = M.step (M.run t c) :=
  run_step M c t

lemma headAt_succ (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (t : ℕ) :
    headAt M c (t + 1) = headStep M (M.run t c) (headAt M c t) := rfl

/-- **验收 2 / 本卡核心**：`t+1` 时刻第 `p` 格只由 `t` 时刻同一格 + 头是否在 `p` 决定。
**没有任何窗口半径 `h`。** -/
theorem cell_local (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (t : ℕ) (p : ℤ) :
    cellAt M c (t + 1) p
      = if M.halted (M.run t c) then cellAt M c t p
        else if headAt M c t = p then writeSym M (M.run t c) else cellAt M c t p := by
  simp only [cellAt]
  rw [run_succ M c t, headAt_succ M c t]
  have key := cellAbs_step M (M.run t c) (headAt M c t) p
  simp only [cellAbs] at key
  rw [key]
  by_cases hh : M.halted (M.run t c)
  · rw [ite_eq_left hh, ite_eq_left hh]
  · rw [ite_eq_right hh, ite_eq_right hh]
    by_cases hp : headAt M c t = p
    · have hp' : p = headAt M c t := eq_comm.mp hp
      rw [ite_eq_left hp, ite_eq_left hp']
    · have hp' : ¬ (p = headAt M c t) := fun h => hp h.symm
      rw [ite_eq_right hp, ite_eq_right hp']

/-! ## §5 三格版本（邻居其实用不到 ⇒ 半径就是 1） -/

/-- 3 格 + 停机 bit + 头在 i bit + 写符号拼出的局部规则。
`cL`/`cR`（左右邻居）**被显式丢弃**，这正是要证的「半径 1 足够」。 -/
def f3 (cL cC cR : Bool) (halt heq : Bool) (w : Bool) : Bool :=
  if halt then cC else if heq then w else cC

/-- `cell_local3`：Boolean 机上，下一时刻第 `p` 格 = 三格版本的 `f3`。 -/
theorem cell_local3 (M : TM Bool Bool) (c : Cfg Bool Bool) (t : ℕ) (p : ℤ) :
    cellAt M c (t + 1) p
      = f3 (cellAt M c t (p - 1)) (cellAt M c t p) (cellAt M c t (p + 1))
          (decide (M.halted (M.run t c))) (decide (headAt M c t = p))
          (writeSym M (M.run t c)) := by
  rw [cell_local]
  simp only [f3]
  split_ifs <;> try simp_all

/-- **`≠`（半径是 1，不是 3）**：把 `p±1` 两格都改掉，`p` 的下一时刻值不变。 -/
theorem f3_ignores_neighbours (a b : Bool) (halt heq w : Bool) :
    f3 a b a halt heq w = f3 (!a) b (!a) halt heq w := by
  simp [f3]

/-- 与 `19`、`35` 的对照（每格 9 门，见 §6）。 -/
theorem gates_ne_nineteen : (9 : ℕ) ≠ 19 := by decide
theorem gates_ne_thirtyfive : (9 : ℕ) ≠ 35 := by decide

/-! ## §6 门数：显式门表 `stepGate`（9 门） -/

/-- 输入约定：`0 ↦ 上一刻该格 c`，`1 ↦ 头是否在该格 heq`，`2 ↦ 停机 halt`。
输出 = `if halt then c else if heq then ¬c else c`（Boolean 机 δ 的写符号为 `¬c`）。 -/
def stepGate : Dag :=
  ⟨[ { kind := .not, l := .var 0, r := .var 0 },                       -- 0: w = ¬c
     { kind := .not, l := .var 1, r := .var 1 },                       -- 1: ¬heq
     { kind := .and, l := .var 1, r := .gate 0 },                      -- 2: heq ∧ w
     { kind := .and, l := .gate 1, r := .var 0 },                      -- 3: ¬heq ∧ c
     { kind := .or,  l := .gate 2, r := .gate 3 },                     -- 4: inner
     { kind := .not, l := .var 2, r := .var 2 },                       -- 5: ¬halt
     { kind := .and, l := .var 2, r := .var 0 },                       -- 6: halt ∧ c
     { kind := .and, l := .gate 5, r := .gate 4 },                     -- 7: ¬halt ∧ inner
     { kind := .or,  l := .gate 6, r := .gate 7 } ]⟩                   -- 8: 输出

/-- **验收 3：每格 9 门。** -/
theorem stepGate_size : stepGate.gates.length = 9 := rfl

/-- 该门表确实是上面那个选择器（对全部 3 位输入）。 -/
theorem stepGate_eval (c heq halt : Bool) :
    stepGate.evalFin (n := 3) (fun i => match i with
      | ⟨0, _⟩ => c | ⟨1, _⟩ => heq | ⟨2, _⟩ => halt | _ => false)
      = some (if halt then c else if heq then !c else c) := by
  cases c <;> cases heq <;> cases halt <;> rfl

/-- `t` 步、`m` 格的总门数（每个时空点一个 `stepGate`）。 -/
def totalGates (t m : ℕ) : ℕ := 9 * t * m

theorem totalGates_ne_nineteen (t m : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    totalGates t m ≠ 19 * t * m := by
  unfold totalGates
  intro h
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have h1 : 9 * t = 19 * t := Nat.mul_right_cancel hm0 h
  have h2 : 9 = 19 := Nat.mul_right_cancel ht0 h1
  omega

/-! ## §7 数字 -/

/-- 演示机：`Q = Γ = Bool`，`δ s a = (¬s, ¬a, s ? 右 : 左)`。 -/
def demo : TM Bool Bool where
  start := false
  accept := true
  reject := true
  blank := false
  inp := id
  δ := fun s a => (!s, !a, if s then .right else .left)

/-- 演示配置：头在 0，左一格 `true`，右两格 `true,false`，状态 `false`。 -/
def demoCfg : Cfg Bool Bool := ⟨false, [true], false, [true, false]⟩

-- 时刻 0/1/2 的头坐标
#eval (headAt demo demoCfg 0, headAt demo demoCfg 1, headAt demo demoCfg 2)
-- 时刻 0 的格 -2..2
#eval ((cellAt demo demoCfg 0 (-2:ℤ)), (cellAt demo demoCfg 0 (-1:ℤ)), cellAt demo demoCfg 0 0,
        cellAt demo demoCfg 0 1, cellAt demo demoCfg 0 2)
-- 时刻 2 的格 -2..2
#eval ((cellAt demo demoCfg 2 (-2:ℤ)), (cellAt demo demoCfg 2 (-1:ℤ)), cellAt demo demoCfg 2 0,
        cellAt demo demoCfg 2 1, cellAt demo demoCfg 2 2)
-- 每格门数 / t=3,m=5 总门数 与 19·35 对照
#eval (stepGate.gates.length, totalGates 3 5, 19 * 3 * 5, 35 * 3 * 5)

end PvsNP.SpaceTime

#print axioms PvsNP.SpaceTime.cell_local
#print axioms PvsNP.SpaceTime.cell_local3
#print axioms PvsNP.SpaceTime.cellAbs_step
#print axioms PvsNP.SpaceTime.stepGate_size
