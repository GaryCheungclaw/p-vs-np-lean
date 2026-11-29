import PvsNP.IterRepack

/-!
# D15：逆转码机 `unflatTM`（平铺工作区 → `roundIn` 入口形）

D13 的 `readAll` 把系数流读成**平铺工作区**：左带（最近格在前的列表）是

```
(hread :: hw^n) ++ ((hread :: hw^a) ++ W)
```

物理上从左到右读就是 `W ++ hw^a ++ hread ++ hw^n ++ hread`（一元块 `hw^·`，`hread` 是块首标记）。
下一拍的入口是 `roundIn a n W = cfH 0 W (hw^a ++ hx :: hw^n ++ [hz])`：两者只差**两个标记的
改写**——中间的 `hread ↦ hx`、最右的 `hread ↦ hz`；一元块原地不动。四状态机：

```
cfH 0 (W ++ hw^a ++ hread ++ hw^n ++ hread) []        （平铺工作区，读头在最右空白）
  ↓ 左扫：撞最右 hread（写 hz，状态 1）→ 扫 hw^n → 撞中间 hread（写 hx，状态 2）
  ↓ 扫 hw^a → 撞 W 首格（非 hw）→ 右移一格回板首（状态 3 → 0）
cfH 0 W (hw^a ++ hx ++ hw^n ++ hz ++ hz)              （= `roundIn a n W` 再带一格尾部空白）
```

**尾部那格空白**：读头从「板右空白」出发左扫，第一格空白必然进右带，故出口右带比 `roundIn`
正规形多一格 `hz`（`blank = hz`，带子内容不可分）。本文件给出通用的**尾部空白关系** `TailEq`
（任意 `blank = hz` 的机器都保持它），用它把出口认成下一拍入口（`cycle_run`）。

## 交付

| 定理 | 内容 |
|---|---|
| `unflat_run` | 平铺工作区 → `roundIn` 入口形（多一格尾部空白），步数 `a+n+5` 线性 |
| `unflat_noHalt` | 从入口形出发任意步都 `¬ halted`（状态恒 ∈ {0,1,2,3}） |
| `TailEq` / `tailEq_step` / `tailEq_run` | 尾部空白关系（任意 `blank = hz` 的机器保持） |
| `cycle_run` | 闭环：`取数 ▸ iterStep ▸ 再转码 ▸ 逆转码` = 下一拍入口（`TailEq`） |
| `cycleK_run` | `K` 拍闭环（`runK` + 一次再转码 + 逆转码） |

零 sorry、零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/

namespace PvsNP
namespace Unflat

open PvsNP.HeadTM3
open PvsNP.CoeffStream (hread)
open PvsNP.HornerPoly (roundIn)

set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

/-- 状态：`0` 起扫（跳过右空白、最右标记 → `hz`），`1` 扫 `hw^n`（中间标记 → `hx`），
`2` 扫 `hw^a`（撞非 `hw` 左边界 → 右移），`3` 落回板首（→ `0`），`4` 停机哨（不可达）。 -/
def unflatδ : ℕ → ΓH → ℕ × ΓH × Dir
  | 0, g =>
      if g = hz then (0, hz, Dir.left)             -- 板右侧空白
      else if g = hread then (1, hz, Dir.left)     -- 最右标记 → 末尾 `hz`
      else (0, g, Dir.stay)
  | 1, g =>
      if g = hw then (1, hw, Dir.left)
      else if g = hread then (2, hx, Dir.left)     -- 中间标记 → `hx`
      else (2, g, Dir.left)
  | 2, g =>
      if g = hw then (2, hw, Dir.left)
      else (3, g, Dir.right)                       -- 左边界（`W` 首格，非 `hw`）：回板首
  | 3, g => (0, g, Dir.stay)
  | _, g => (0, g, Dir.stay)

/-- 逆转码机：平铺工作区 → `roundIn` 入口形。 -/
def unflatTM : TM ℕ ΓH where
  start := 0
  accept := 4
  reject := 4
  blank := hz
  inp := fun b => if b then ho else hz
  δ := unflatδ

/-- 逆转码步数：线性于 `a+n`，与 `W` 无关。 -/
def unflatSteps (a n : ℕ) : ℕ := a + n + 5

/-! ## 2. 步进通用件（三个方向） -/

theorem unflat_halted (c : Cfg ℕ ΓH) : unflatTM.halted c ↔ c.state = 4 := by
  simp [TM.halted, unflatTM]

theorem step_left_gen (q q' : ℕ) (g a x : ΓH) (l R : List ΓH)
    (hq : q ≠ 4) (hδ : unflatTM.δ q g = (q', a, Dir.left)) :
    unflatTM.step (⟨q, x :: l, g, R⟩ : Cfg ℕ ΓH) = ⟨q', l, x, a :: R⟩ := by
  have hh : ¬ unflatTM.halted (⟨q, x :: l, g, R⟩ : Cfg ℕ ΓH) := by
    simp only [TM.halted, unflatTM]; simp [hq]
  rw [TM.step, if_neg hh]
  dsimp only
  simp only [hδ]
  simp [TM.move]

theorem step_stay_gen (q q' : ℕ) (g a : ΓH) (l R : List ΓH)
    (hq : q ≠ 4) (hδ : unflatTM.δ q g = (q', a, Dir.stay)) :
    unflatTM.step (⟨q, l, g, R⟩ : Cfg ℕ ΓH) = ⟨q', l, a, R⟩ := by
  have hh : ¬ unflatTM.halted (⟨q, l, g, R⟩ : Cfg ℕ ΓH) := by
    simp only [TM.halted, unflatTM]; simp [hq]
  rw [TM.step, if_neg hh]
  dsimp only
  simp only [hδ]
  simp [TM.move]

theorem step_right_gen (q q' : ℕ) (g a : ΓH) (l R : List ΓH)
    (hq : q ≠ 4) (hδ : unflatTM.δ q g = (q', a, Dir.right)) :
    unflatTM.step (cfH q l (g :: R)) = cfH q' (a :: l) R := by
  have hh : ¬ unflatTM.halted (⟨q, l, g, R⟩ : Cfg ℕ ΓH) := by
    simp only [TM.halted, unflatTM]; simp [hq]
  rw [show cfH q l (g :: R) = (⟨q, l, g, R⟩ : Cfg ℕ ΓH) from rfl, TM.step, if_neg hh]
  dsimp only
  simp only [hδ]
  cases R <;> rfl

/-! ## 3. 转移特例 -/

theorem δ0_hz : unflatTM.δ 0 hz = (0, hz, Dir.left) := by decide
theorem δ0_hread : unflatTM.δ 0 hread = (1, hz, Dir.left) := by decide
theorem δ1_hw : unflatTM.δ 1 hw = (1, hw, Dir.left) := by decide
theorem δ1_hread : unflatTM.δ 1 hread = (2, hx, Dir.left) := by decide
theorem δ2_hw : unflatTM.δ 2 hw = (2, hw, Dir.left) := by decide
theorem δ2_other (g : ΓH) (h : g ≠ hw) : unflatTM.δ 2 g = (3, g, Dir.right) := by
  simp [unflatTM, unflatδ, h]
theorem δ3 (g : ΓH) : unflatTM.δ 3 g = (0, g, Dir.stay) := by
  simp [unflatTM, unflatδ]

theorem s0_hz (x : ΓH) (l R : List ΓH) :
    unflatTM.step (⟨0, x :: l, hz, R⟩ : Cfg ℕ ΓH) = ⟨0, l, x, hz :: R⟩ :=
  step_left_gen 0 0 hz hz x l R (by decide) δ0_hz

theorem s0_hread (x : ΓH) (l R : List ΓH) :
    unflatTM.step (⟨0, x :: l, hread, R⟩ : Cfg ℕ ΓH) = ⟨1, l, x, hz :: R⟩ :=
  step_left_gen 0 1 hread hz x l R (by decide) δ0_hread

theorem s1_hw (x : ΓH) (l R : List ΓH) :
    unflatTM.step (⟨1, x :: l, hw, R⟩ : Cfg ℕ ΓH) = ⟨1, l, x, hw :: R⟩ :=
  step_left_gen 1 1 hw hw x l R (by decide) δ1_hw

theorem s1_hread (x : ΓH) (l R : List ΓH) :
    unflatTM.step (⟨1, x :: l, hread, R⟩ : Cfg ℕ ΓH) = ⟨2, l, x, hx :: R⟩ :=
  step_left_gen 1 2 hread hx x l R (by decide) δ1_hread

theorem s2_hw (x : ΓH) (l R : List ΓH) :
    unflatTM.step (⟨2, x :: l, hw, R⟩ : Cfg ℕ ΓH) = ⟨2, l, x, hw :: R⟩ :=
  step_left_gen 2 2 hw hw x l R (by decide) δ2_hw

theorem s2_other (g : ΓH) (h : g ≠ hw) (l : List ΓH) (b : ΓH) (R : List ΓH) :
    unflatTM.step (⟨2, l, g, b :: R⟩ : Cfg ℕ ΓH) = ⟨3, g :: l, b, R⟩ :=
  step_right_gen 2 3 g g l (b :: R) (by decide) (δ2_other g h)

theorem s3_stay (g : ΓH) (l R : List ΓH) :
    unflatTM.step (⟨3, l, g, R⟩ : Cfg ℕ ΓH) = ⟨0, l, g, R⟩ :=
  step_stay_gen 3 0 g g l R (by decide) (δ3 g)

/-! ## 4. 拼接小件 -/

theorem run_cat (a b : ℕ) (X : Cfg ℕ ΓH) :
    unflatTM.run (a + b) X = unflatTM.run b (unflatTM.run a X) :=
  TM.run_add (M := unflatTM) a b X

theorem run_one (X : Cfg ℕ ΓH) : unflatTM.run 1 X = unflatTM.step X := rfl

theorem run_two (X : Cfg ℕ ΓH) : unflatTM.run 2 X = unflatTM.step (unflatTM.step X) := rfl

theorem run_three (X : Cfg ℕ ΓH) :
    unflatTM.run 3 X = unflatTM.step (unflatTM.step (unflatTM.step X)) := rfl

/-- 一个 `hw` 块连走 `m` 格（状态不变、只左移、原样压进右带）。 -/
theorem runL_hw (q : ℕ) (m : ℕ) (X R : List ΓH) (hq : q ≠ 4)
    (hδ : unflatTM.δ q hw = (q, hw, Dir.left)) :
    unflatTM.run m (⟨q, List.replicate m hw ++ X, hw, R⟩ : Cfg ℕ ΓH)
      = ⟨q, X, hw, List.replicate m hw ++ R⟩ := by
  induction m generalizing R with
  | zero => simp [TM.run]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, TM.run,
      step_left_gen q q hw hw hw (List.replicate m hw ++ X) R hq hδ, ih (hw :: R)]
    rw [show List.replicate m hw ++ hw :: R = List.replicate (m + 1) hw ++ R from by
      rw [List.replicate_succ']; simp, List.replicate_succ]

theorem s1_run (m : ℕ) (X R : List ΓH) :
    unflatTM.run m (⟨1, List.replicate m hw ++ X, hw, R⟩ : Cfg ℕ ΓH)
      = ⟨1, X, hw, List.replicate m hw ++ R⟩ :=
  runL_hw 1 m X R (by decide) δ1_hw

theorem s2_run (m : ℕ) (X R : List ΓH) :
    unflatTM.run m (⟨2, List.replicate m hw ++ X, hw, R⟩ : Cfg ℕ ΓH)
      = ⟨2, X, hw, List.replicate m hw ++ R⟩ :=
  runL_hw 2 m X R (by decide) δ2_hw

/-! ## 5. 相位一：从最右标记左扫 `hw^n` 停在中间标记上 -/

theorem phase_head (n : ℕ) (Y R : List ΓH) :
    unflatTM.run (n + 1) (⟨0, List.replicate n hw ++ (hread :: Y), hread, R⟩ : Cfg ℕ ΓH)
      = ⟨1, Y, hread, List.replicate n hw ++ (hz :: R)⟩ := by
  cases n with
  | zero =>
    rw [Nat.zero_add, run_one,
      show (⟨0, List.replicate 0 hw ++ (hread :: Y), hread, R⟩ : Cfg ℕ ΓH)
        = (⟨0, hread :: Y, hread, R⟩ : Cfg ℕ ΓH) from by simp, s0_hread]
    simp
  | succ k =>
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, run_cat 1 (k + 1), run_one,
      show (⟨0, List.replicate (k + 1) hw ++ (hread :: Y), hread, R⟩ : Cfg ℕ ΓH)
        = (⟨0, hw :: (List.replicate k hw ++ (hread :: Y)), hread, R⟩ : Cfg ℕ ΓH)
        from by rw [List.replicate_succ, List.cons_append],
      s0_hread]
    rw [run_cat k 1, s1_run k (hread :: Y) (hz :: R), run_one, s1_hw,
      List.replicate_succ, List.cons_append]

/-! ## 6. 主定理：平铺工作区 → `roundIn` 入口形 -/

/-- **`unflat_run`**：平铺工作区 `cfH 0 ((hread::hw^n) ++ ((hread::hw^a) ++ W)) []` 经
`a+n+5` 步变成 `roundIn a n W` 的带子内容（右带多一格尾部空白，`blank = hz` 意义上不可分）。
前提：`W` 首格是 `hz`（真实流水线里 `W` 是 `hz` 串）。 -/
theorem unflat_run (a n : ℕ) (W : List ΓH) (W' : List ΓH) (hW : W = hz :: W') :
    unflatTM.run (a + n + 5)
        (cfH 0 ((hread :: List.replicate n hw) ++ ((hread :: List.replicate a hw) ++ W)) [])
      = cfH 0 W (List.replicate a hw ++ hx :: List.replicate n hw ++ [hz, hz]) := by
  subst hW
  rw [show cfH 0 ((hread :: List.replicate n hw) ++ ((hread :: List.replicate a hw) ++ (hz :: W'))) []
      = (⟨0, (hread :: List.replicate n hw) ++ ((hread :: List.replicate a hw) ++ (hz :: W')),
          hz, []⟩ : Cfg ℕ ΓH) from rfl]
  rw [show a + n + 5 = 1 + ((n + 1) + (a + 3)) from by omega, run_cat 1 ((n + 1) + (a + 3)),
    run_cat (n + 1) (a + 3)]
  -- 第一步：跳过板右空白，落到最右标记上
  rw [show (⟨0, (hread :: List.replicate n hw) ++ ((hread :: List.replicate a hw) ++ (hz :: W')),
        hz, []⟩ : Cfg ℕ ΓH)
      = (⟨0, hread :: (List.replicate n hw ++ ((hread :: List.replicate a hw) ++ (hz :: W'))),
          hz, []⟩ : Cfg ℕ ΓH) from by rw [List.cons_append],
    run_one, s0_hz]
  -- 相位一：左扫 hw^n，停在中间标记上
  rw [show (⟨0, List.replicate n hw ++ ((hread :: List.replicate a hw) ++ (hz :: W')), hread,
        [hz]⟩ : Cfg ℕ ΓH)
      = (⟨0, List.replicate n hw ++ (hread :: (List.replicate a hw ++ (hz :: W'))), hread,
          [hz]⟩ : Cfg ℕ ΓH) from by rw [List.cons_append],
    phase_head n (List.replicate a hw ++ (hz :: W')) [hz]]
  cases a with
  | zero =>
    -- `a = 0`：中间标记就是板首；`hx` 落这里，再右移一格落到板首
    rw [show 0 + 3 = 1 + 2 from by omega, run_cat 1 2, run_one, run_two,
      show List.replicate 0 hw ++ (hz :: W') = hz :: W' from by simp, s1_hread,
      s2_other hz (by decide) W' hx (List.replicate n hw ++ [hz, hz]), s3_stay]
    rfl
  | succ k =>
    rw [show k + 1 + 3 = 1 + (k + 3) from by omega, run_cat 1 (k + 3), run_cat k 3,
      run_one, show List.replicate (k + 1) hw ++ (hz :: W')
        = hw :: (List.replicate k hw ++ (hz :: W')) from by
        rw [List.replicate_succ, List.cons_append], s1_hread, s2_run k (hz :: W') (hx :: (List.replicate n hw ++ [hz, hz])),
      run_three, s2_hw, s2_other hz (by decide) W' hw
        (List.replicate k hw ++ (hx :: (List.replicate n hw ++ [hz, hz]))), s3_stay]
    rw [List.replicate_succ, List.cons_append, List.cons_append, List.append_assoc,
      List.cons_append]
    rfl

/-! ## 7. `noHalt`：逆转码过程绝不进停机哨 `4` -/

/-- 单步转移的输出状态上界：`4` 不可达。 -/
theorem unflat_δ_le (q : ℕ) (g : ΓH) : (unflatTM.δ q g).1 ≤ 3 := by
  show (unflatδ q g).1 ≤ 3
  rcases q with _ | _ | _ | _ | q
  all_goals (simp only [unflatδ])
  all_goals (try split_ifs)
  all_goals (first | rfl | decide | norm_num)

theorem unflat_δ_state (q : ℕ) (g : ΓH) :
    (unflatTM.δ q g).1 = 0 ∨ (unflatTM.δ q g).1 = 1 ∨ (unflatTM.δ q g).1 = 2
      ∨ (unflatTM.δ q g).1 = 3 := by
  have h := unflat_δ_le q g
  omega

theorem move_state (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (unflatTM.move s l a r d).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

theorem unflat_step_state (X : Cfg ℕ ΓH)
    (h : X.state = 0 ∨ X.state = 1 ∨ X.state = 2 ∨ X.state = 3) :
    (unflatTM.step X).state = 0 ∨ (unflatTM.step X).state = 1
      ∨ (unflatTM.step X).state = 2 ∨ (unflatTM.step X).state = 3 := by
  obtain ⟨s, l, a, r⟩ := X
  by_cases hh : unflatTM.halted (⟨s, l, a, r⟩ : Cfg ℕ ΓH)
  · rw [TM.step_of_halted unflatTM hh]
    exact h
  · rw [TM.step, if_neg hh]
    generalize hδ : unflatTM.δ s a = t
    obtain ⟨s0, a0, d⟩ := t
    have hs0 : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 ∨ s0 = 3 := by
      have h' := unflat_δ_state s a
      rw [hδ] at h'
      exact h'
    rw [move_state s0 l a0 r d]
    exact hs0

/-- 从任意「状态 ∈ {0,1,2,3}」的配置出发，`k` 步后状态仍在 `{0,1,2,3}`。 -/
theorem unflat_run_state (k : ℕ) (X : Cfg ℕ ΓH)
    (h : X.state = 0 ∨ X.state = 1 ∨ X.state = 2 ∨ X.state = 3) :
    (unflatTM.run k X).state = 0 ∨ (unflatTM.run k X).state = 1
      ∨ (unflatTM.run k X).state = 2 ∨ (unflatTM.run k X).state = 3 := by
  induction k generalizing X with
  | zero => exact h
  | succ k ih =>
    rw [show unflatTM.run (k + 1) X = unflatTM.run k (unflatTM.step X) from rfl]
    exact ih (unflatTM.step X) (unflat_step_state X h)

/-- **`unflat_noHalt`**：从平铺工作区（状态 `0`）出发任意步都不停机（`4` 不可达）。 -/
theorem unflat_noHalt (k a n : ℕ) (W : List ΓH) :
    ¬ unflatTM.halted (unflatTM.run k
      (cfH 0 ((hread :: List.replicate n hw) ++ ((hread :: List.replicate a hw) ++ W)) [])) := by
  intro h4
  rw [unflat_halted] at h4
  have h0 : (cfH 0 ((hread :: List.replicate n hw) ++ ((hread :: List.replicate a hw) ++ W)) []
      : Cfg ℕ ΓH).state = 0 := rfl
  have h := unflat_run_state k
    (cfH 0 ((hread :: List.replicate n hw) ++ ((hread :: List.replicate a hw) ++ W)) [])
    (Or.inl h0)
  rw [h4] at h
  rcases h with h | h | h | h <;> omega

/-! ## 8. 尾部空白关系 `TailEq`（任意 `blank = hz` 的机器保持） -/

/-- `c₂` 的右带只是 `c₁` 右带再补一串尾部空白 `hz`（状态/左带/读头完全相同）。 -/
def TailEq (c₁ c₂ : Cfg ℕ ΓH) : Prop :=
  c₁.state = c₂.state ∧ c₁.left = c₂.left ∧ c₁.head = c₂.head ∧
    ∃ k, c₂.right = c₁.right ++ List.replicate k hz

theorem tailEq_refl (c : Cfg ℕ ΓH) : TailEq c c :=
  ⟨rfl, rfl, rfl, 0, by simp⟩

theorem tailEq_sym_head {c₁ c₂ : Cfg ℕ ΓH} (h : TailEq c₁ c₂) :
    c₂.state = c₁.state ∧ c₂.left = c₁.left ∧ c₂.head = c₁.head := by
  obtain ⟨h1, h2, h3, -⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- 尾部空白在**任意一步**后仍然只是尾部空白。 -/
theorem tailEq_step (M : TM ℕ ΓH) (hb : M.blank = hz) {c₁ c₂ : Cfg ℕ ΓH}
    (h : TailEq c₁ c₂) : TailEq (M.step c₁) (M.step c₂) := by
  obtain ⟨s₁, l₁, a₁, r₁⟩ := c₁
  obtain ⟨s₂, l₂, a₂, r₂⟩ := c₂
  obtain ⟨hs, hl, ha, k, hr⟩ := h
  subst hs; subst hl; subst ha
  -- 现在 c₁ = ⟨s₁,l₁,a₁,r₁⟩，c₂ = ⟨s₁,l₁,a₁,r₂⟩，且 r₂ = r₁ ++ replicate k hz
  subst hr
  by_cases hh : M.halted (⟨s₁, l₁, a₁, r₁⟩ : Cfg ℕ ΓH)
  · have hh₂ : M.halted (⟨s₁, l₁, a₁, r₁ ++ List.replicate k hz⟩ : Cfg ℕ ΓH) := hh
    rw [TM.step_of_halted M hh, TM.step_of_halted M hh₂]
    exact ⟨rfl, rfl, rfl, k, rfl⟩
  · have hh₂ : ¬ M.halted (⟨s₁, l₁, a₁, r₁ ++ List.replicate k hz⟩ : Cfg ℕ ΓH) :=
      fun hc => hh hc
    generalize hδ : M.δ s₁ a₁ = t
    obtain ⟨s0, a0, d⟩ := t
    have hstep1 : M.step (⟨s₁, l₁, a₁, r₁⟩ : Cfg ℕ ΓH) = M.move s0 l₁ a0 r₁ d := by
      rw [TM.step, if_neg hh]
      dsimp only
      simp only [hδ]
    have hstep2 : M.step (⟨s₁, l₁, a₁, r₁ ++ List.replicate k hz⟩ : Cfg ℕ ΓH)
        = M.move s0 l₁ a0 (r₁ ++ List.replicate k hz) d := by
      rw [TM.step, if_neg hh₂]
      dsimp only
      simp only [hδ]
    rw [hstep1, hstep2]
    cases d with
    | stay => exact ⟨rfl, rfl, rfl, k, rfl⟩
    | left =>
      cases l₁ with
      | nil =>
        show TailEq (⟨s0, [], M.blank, a0 :: r₁⟩ : Cfg ℕ ΓH)
          (⟨s0, [], M.blank, a0 :: (r₁ ++ List.replicate k hz)⟩ : Cfg ℕ ΓH)
        exact ⟨rfl, rfl, rfl, k, by simp⟩
      | cons b l' =>
        show TailEq (⟨s0, l', b, a0 :: r₁⟩ : Cfg ℕ ΓH)
          (⟨s0, l', b, a0 :: (r₁ ++ List.replicate k hz)⟩ : Cfg ℕ ΓH)
        exact ⟨rfl, rfl, rfl, k, by simp⟩
    | right =>
      cases r₁ with
      | nil =>
        cases k with
        | zero => exact ⟨rfl, rfl, rfl, 0, rfl⟩
        | succ k =>
          show TailEq (⟨s0, a0 :: l₁, M.blank, []⟩ : Cfg ℕ ΓH)
            (⟨s0, a0 :: l₁, hz, List.replicate k hz⟩ : Cfg ℕ ΓH)
          rw [hb]
          exact ⟨rfl, rfl, rfl, k, rfl⟩
      | cons b r' =>
        show TailEq (⟨s0, a0 :: l₁, b, r'⟩ : Cfg ℕ ΓH)
          (⟨s0, a0 :: l₁, b, r' ++ List.replicate k hz⟩ : Cfg ℕ ΓH)
        exact ⟨rfl, rfl, rfl, k, rfl⟩

/-- 尾部空白在**任意多步**后仍然只是尾部空白。 -/
theorem tailEq_run (M : TM ℕ ΓH) (hb : M.blank = hz) (n : ℕ) {c₁ c₂ : Cfg ℕ ΓH}
    (h : TailEq c₁ c₂) : TailEq (M.run n c₁) (M.run n c₂) := by
  induction n generalizing c₁ c₂ with
  | zero => exact h
  | succ n ih =>
    rw [show M.run (n + 1) c₁ = M.run n (M.step c₁) from rfl,
      show M.run (n + 1) c₂ = M.run n (M.step c₂) from rfl]
    exact ih (tailEq_step M hb h)

/-- `cfH` 形：右带末尾补空白只改尾部。 -/
theorem tailEq_cfH (q : ℕ) (L R : List ΓH) (k : ℕ) :
    TailEq (cfH q L R) (cfH q L (R ++ List.replicate k hz)) := by
  cases R with
  | nil =>
    cases k with
    | zero => exact ⟨rfl, rfl, rfl, 0, by simp⟩
    | succ k => exact ⟨rfl, rfl, rfl, k, rfl⟩
  | cons b r => exact ⟨rfl, rfl, rfl, k, rfl⟩


/-! ## 9. 闭环：`取数 ▸ iterStep ▸ 再转码 ▸ 逆转码` = 下一拍入口 -/

/-- 一拍闭环：`iterStep` ▸ 再转码（`repack`）▸ 取数 ▸ 逆转码。 -/
def cycleTM (a n c : ℕ) (X : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  unflatTM.run (unflatSteps (a * n + c) n)
    (InitBridge.readAllTM [a * n + c, n] (IterRepack.fullStep a n c X))

/-- 一拍闭环的名义步数（`iterStep` + 再转码 + 两次取数 + 逆转码）。 -/
def cycleSteps (a n c : ℕ) : ℕ :=
  IterRepack.fullTakeSteps a n c + unflatSteps (a * n + c) n

/-- `K` 拍的再转码段：`runK` 后接一次再转码（= `fullStepsK_run` 的左边）。 -/
def repackK (n c K a : ℕ) (X : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  IterRepack.repackTM.run (IterRepack.repackSteps (HornerIter.accK n c K a) n)
    (HornerIter.runK n c K a X)

/-- `K` 拍闭环：`runK` ▸ 一次再转码 ▸ 取数 ▸ 逆转码。 -/
def cycleKTM (n c K a : ℕ) (X : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  unflatTM.run (unflatSteps (HornerIter.accK n c K a) n)
    (InitBridge.readAllTM [HornerIter.accK n c K a, n] (repackK n c K a X))

/-- `K` 拍闭环的名义步数。 -/
def cycleKSteps (n c K a : ℕ) : ℕ :=
  IterRepack.fullStepsKSteps n c K a + unflatSteps (HornerIter.accK n c K a) n

/-- **`cycle_run`**：从入口形 `roundIn a n L` 出发跑一拍闭环，出口是**下一拍的入口**
`roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)`（尾部空白无关意义下）。
前提只有入口形（`c` 是外部流逐拍给的系数）。 -/
theorem cycle_run (a n c : ℕ) (L : List ΓH) :
    TailEq (roundIn (a * n + c) n (hz :: (List.replicate (a + n + 1) hz ++ L)))
      (cycleTM a n c (roundIn a n L)) := by
  rw [cycleTM, IterRepack.fullStep_take_run]
  rw [show InitBridge.wsOf [a * n + c, n] (hz :: (List.replicate (a + n + 1) hz ++ L))
      = (hread :: List.replicate n hw)
        ++ ((hread :: List.replicate (a * n + c) hw)
            ++ (hz :: (List.replicate (a + n + 1) hz ++ L))) from by
    simp [InitBridge.wsOf]]
  rw [show unflatSteps (a * n + c) n = a * n + c + n + 5 from rfl]
  rw [unflat_run (a * n + c) n _ _ rfl]
  rw [roundIn]
  rw [show (List.replicate (a * n + c) hw ++ (hx :: List.replicate n hw)) ++ [hz, hz]
      = (List.replicate (a * n + c) hw ++ (hx :: (List.replicate n hw ++ [hz]))) ++ [hz] from by
    simp [List.append_assoc, List.cons_append]]
  exact tailEq_cfH 0 _ _ 1

/-- **`cycleK_run`**：`K` 拍闭环（`runK` + 一次再转码 + 取数 + 逆转码），出口是第 `K` 拍之后
的入口形 `roundIn (accK n c K a) n (hzPrefixK n c K a ++ L)`（尾部空白无关意义下）。 -/
theorem cycleK_run (n c K a : ℕ) (L : List ΓH) (L' : List ΓH) (hL : L = hz :: L') :
    TailEq (roundIn (HornerIter.accK n c K a) n (HornerIter.hzPrefixK n c K a ++ L))
      (cycleKTM n c K a (roundIn a n L)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, HornerIter.hzPrefixK n c K a ++ L = hz :: Z := by
    cases K with
    | zero => exact ⟨L', by rw [HornerIter.hzPrefixK, List.nil_append, hL]⟩
    | succ k =>
      refine ⟨List.replicate (HornerIter.accK n c k a + n + 1) hz
        ++ HornerIter.hzPrefixK n c k a ++ L, ?_⟩
      rw [HornerIter.hzPrefixK, List.cons_append]
  rw [cycleKTM, repackK, IterRepack.fullStepsK_run, InitBridge.readAll_run [HornerIter.accK n c K a, n]
    _ []]
  rw [show InitBridge.wsOf [HornerIter.accK n c K a, n] (HornerIter.hzPrefixK n c K a ++ L)
      = (hread :: List.replicate n hw)
        ++ ((hread :: List.replicate (HornerIter.accK n c K a) hw)
            ++ (HornerIter.hzPrefixK n c K a ++ L)) from by
    simp [InitBridge.wsOf]]
  rw [show unflatSteps (HornerIter.accK n c K a) n = HornerIter.accK n c K a + n + 5 from rfl]
  rw [unflat_run (HornerIter.accK n c K a) n _ Z hZ, roundIn]
  rw [show (List.replicate (HornerIter.accK n c K a) hw ++ (hx :: List.replicate n hw)) ++ [hz, hz]
      = (List.replicate (HornerIter.accK n c K a) hw ++ (hx :: (List.replicate n hw ++ [hz])))
        ++ [hz] from by
    simp [List.append_assoc, List.cons_append]]
  exact tailEq_cfH 0 _ _ 1

/-! ## 10. 小例（`decide`） -/

example : unflatTM.run 5 (cfH 0 [hread, hread, hz] []) = cfH 0 [hz] [hx, hz, hz] := by
  decide

example : unflatTM.run 8 (cfH 0 ([hread, hw] ++ ([hread, hw, hw] ++ [hz])) [])
    = cfH 0 [hz] [hw, hw, hx, hw, hz, hz] := by
  decide


end Unflat
end PvsNP
