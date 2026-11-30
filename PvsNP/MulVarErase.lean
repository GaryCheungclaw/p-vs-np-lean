import PvsNP.MulVarStationWire

/-!
# L183 · `mulVar` 末轮「抹模板」机 `mvErase`

末轮 `mulVar` 出口带子是 `hw^acc ++ (hx :: hw^b ++ [hz])`，模板 `hx :: hw^b` 还留着；
目标出口是干净块 `hw^acc ++ [hz]`。单带机**不能删格**，只能改写：本机把模板
`hx :: hw^b` 覆盖成空白 `hz`，尾部空白交给 `PaddedTape` 吃掉（与 `addU_run` 出口同款语义，
见 `MulVarAddEnc.lean`）。

## 机器 `mvErase b : TM ℕ ΓH`（`b` = 模板里 `hw` 的个数）

状态全 ℕ；`start = 0`、`accept = 5+b`、`reject = 6+b`、`blank = hz`。
`δ` 的输出状态都 `≤ 4+b`，永不撞停机号（`5+b`、`6+b`）。

| 相 | 状态 | 规则 |
|---|---|---|
| 1 跳累加块 | `0` | `hw → (0,hw,R)`；`hx → (1,hz,R)` |
| 2 抹 `hw^b` | `1` | `hw → (1,hz,R)`；`hz → (2,hz,L)` |
| 3 回走 `b+1` 格 | `2 ≤ q < 3+b` | `hz → (q+1,hz,L)` |
| 4 走回块首 | `q = 3+b` | `hw → (3+b,hw,L)`；`hz → (4+b,hz,R)` |
| 末 | `q = 4+b` | `(4+b,·,stay)`（静默态：继续跑也不动） |

步数

```
mvEraseSteps m b = 2*m + 2*b + 4
```

（`m+1` 跳累加块 + `b+1` 抹模板 + `b+1` 左走 + `m+1` 回块首——`m=0` 与 `m≥1` 两条路径
都落在同一形状上，逐步 trace 过 b=0/1/2 × m=0/2/3。）

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace MulVarErase

open PvsNP.HeadTM3

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem hx_ne_hw' : hx ≠ hw := hw_ne_hx.symm
theorem hz_ne_hx' : hz ≠ hx := by decide

/-- `x^n ++ [x] = x^{n+1}`（头部形式）。 -/
theorem rep_head (n : ℕ) (x : ΓH) : List.replicate n x ++ [x] = x :: List.replicate n x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ih]

/-! ## 1. 机器 -/

/-- 转移函数。`b` = 模板 `hw` 个数。 -/
def meδ (b : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then
    (if g = hw then (0, hw, Dir.right)
     else if g = hx then (1, hz, Dir.right) else (0, g, Dir.stay))
  else if q = 1 then
    (if g = hw then (1, hz, Dir.right)
     else if g = hz then (2, hz, Dir.left) else (0, g, Dir.stay))
  else if 2 ≤ q ∧ q < 3 + b then
    (if g = hz then (q + 1, hz, Dir.left) else (0, g, Dir.stay))
  else if q = 3 + b then
    (if g = hw then (3 + b, hw, Dir.left)
     else if g = hz then (4 + b, hz, Dir.right) else (0, g, Dir.stay))
  else if q = 4 + b then (4 + b, g, Dir.stay)
  else (0, g, Dir.stay)

/-- 末轮抹模板机。 -/
def mvErase (b : ℕ) : TM ℕ ΓH where
  start := 0
  accept := 5 + b
  reject := 6 + b
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := meδ b

/-- 步数：`2m + 2b + 4`。 -/
def mvEraseSteps (m b : ℕ) : ℕ := 2 * m + 2 * b + 4

/-! ## 2. 转移表 -/

theorem d0_hw (b : ℕ) : (mvErase b).δ 0 hw = (0, hw, Dir.right) := by
  simp [mvErase, meδ]

theorem d0_hx (b : ℕ) : (mvErase b).δ 0 hx = (1, hz, Dir.right) := by
  have h : hx ≠ hw := hx_ne_hw'
  simp [mvErase, meδ, h]

theorem d1_hw (b : ℕ) : (mvErase b).δ 1 hw = (1, hz, Dir.right) := by
  have h0 : (1 : ℕ) ≠ 0 := by omega
  simp [mvErase, meδ, h0]

theorem d1_hz (b : ℕ) : (mvErase b).δ 1 hz = (2, hz, Dir.left) := by
  have h0 : (1 : ℕ) ≠ 0 := by omega
  have hne : hz ≠ hw := hz_ne_hw
  simp [mvErase, meδ, h0, hne]

theorem d_ph3_hz (b q : ℕ) (h2 : 2 ≤ q) (hb : q < 3 + b) :
    (mvErase b).δ q hz = (q + 1, hz, Dir.left) := by
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  have hc : 2 ≤ q ∧ q < 3 + b := ⟨h2, hb⟩
  simp [mvErase, meδ, h0, h1, hc]

theorem d_ph4_hw (b : ℕ) : (mvErase b).δ (3 + b) hw = (3 + b, hw, Dir.left) := by
  have h0 : 3 + b ≠ 0 := by omega
  have h1 : 3 + b ≠ 1 := by omega
  have hc : ¬ (2 ≤ 3 + b ∧ 3 + b < 3 + b) := by omega
  simp [mvErase, meδ, h0, h1, hc]

theorem d_ph4_hz (b : ℕ) : (mvErase b).δ (3 + b) hz = (4 + b, hz, Dir.right) := by
  have h0 : 3 + b ≠ 0 := by omega
  have h1 : 3 + b ≠ 1 := by omega
  have hc : ¬ (2 ≤ 3 + b ∧ 3 + b < 3 + b) := by omega
  have hne : hz ≠ hw := hz_ne_hw
  simp [mvErase, meδ, h0, h1, hc, hne]

/-- `δ` 永不输出 `accept = 5+b`：机器跑动中不会意外停机。 -/
theorem meδ_fst_ne_accept (b q : ℕ) (g : ΓH) : (meδ b q g).1 ≠ 5 + b := by
  unfold meδ
  split_ifs <;> simp <;> omega

/-- `δ` 永不输出 `reject = 6+b`。 -/
theorem meδ_fst_ne_reject (b q : ℕ) (g : ΓH) : (meδ b q g).1 ≠ 6 + b := by
  unfold meδ
  split_ifs <;> simp <;> omega

/-! ## 3. 单步骨架 -/

theorem step_cfH_me (b q : ℕ) (hq : q ≠ 5 + b) (hq' : q ≠ 6 + b)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (mvErase b).step (cfH q L (g :: R)) =
      (let r := (mvErase b).δ q g; (mvErase b).move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ (mvErase b).halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem run_one (b : ℕ) (x : Cfg ℕ ΓH) : (mvErase b).run 1 x = (mvErase b).step x := rfl

theorem step_left_me (b q q' : ℕ) (a a' : ΓH) (hq : q ≠ 5 + b) (hq' : q ≠ 6 + b)
    (hd : (mvErase b).δ q a = (q', a', Dir.left)) (b' : ΓH) (L R : List ΓH) :
    (mvErase b).step (cfH q (b' :: L) (a :: R)) = cfH q' L (b' :: a' :: R) := by
  have h : (mvErase b).step (cfH q (b' :: L) (a :: R))
      = (let r := (mvErase b).δ q a; (mvErase b).move r.1 (b' :: L) r.2.1 R r.2.2) :=
    step_cfH_me b q hq hq' (b' :: L) a R
  rw [h, hd]; simp [TM.move, cfH]

theorem step_right_me (b q q' : ℕ) (a a' : ΓH) (hq : q ≠ 5 + b) (hq' : q ≠ 6 + b)
    (hd : (mvErase b).δ q a = (q', a', Dir.right)) (L R : List ΓH) :
    (mvErase b).step (cfH q L (a :: R)) = cfH q' (a' :: L) R := by
  cases R with
  | nil =>
    have h : (mvErase b).step (cfH q L (a :: ([] : List ΓH)))
        = (let r := (mvErase b).δ q a; (mvErase b).move r.1 L r.2.1 [] r.2.2) :=
      step_cfH_me b q hq hq' L a []
    rw [h, hd]; simp [TM.move, cfH, mvErase]
  | cons c R' =>
    have h : (mvErase b).step (cfH q L (a :: (c :: R')))
        = (let r := (mvErase b).δ q a; (mvErase b).move r.1 L r.2.1 (c :: R') r.2.2) :=
      step_cfH_me b q hq hq' L a (c :: R')
    rw [h, hd]; simp [TM.move, cfH]

/-! ## 4. 走路引理 -/

/-- 右行走过 `hw^n`，停在后面那一格（状态不变）。 -/
theorem walkR_hw (b q : ℕ) (hq : q ≠ 5 + b) (hq' : q ≠ 6 + b)
    (hd : (mvErase b).δ q hw = (q, hw, Dir.right)) :
    ∀ (m : ℕ) (L R : List ΓH),
      (mvErase b).run m (cfH q L (List.replicate m hw ++ R))
        = cfH q (List.replicate m hw ++ L) R
  | 0, L, R => by simp [TM.run]
  | (m+1), L, R => by
    rw [List.replicate_succ]
    show (mvErase b).run m
        ((mvErase b).step (cfH q L (hw :: (List.replicate m hw ++ R))))
      = cfH q (List.replicate (m+1) hw ++ L) R
    rw [step_right_me b q q hw hw hq hq' hd L (List.replicate m hw ++ R)]
    rw [walkR_hw b q hq hq' hd m (hw :: L) R, MulU.rep_cons_eq]

/-- 相 2：在模板尾部把 `hw^j` 逐个改写成 `hz` 并右行（`j` 步）。 -/
theorem blankR (b : ℕ) :
    ∀ (j : ℕ) (L : List ΓH),
      (mvErase b).run j (cfH 1 L (List.replicate j hw ++ [hz]))
        = cfH 1 (List.replicate j hz ++ L) [hz]
  | 0, L => by simp [TM.run]
  | (j+1), L => by
    rw [List.replicate_succ]
    show (mvErase b).run j
        ((mvErase b).step (cfH 1 L (hw :: (List.replicate j hw ++ [hz]))))
      = cfH 1 (List.replicate (j+1) hz ++ L) [hz]
    rw [step_right_me b 1 1 hw hz (by omega) (by omega) (d1_hw b) L (List.replicate j hw ++ [hz])]
    rw [blankR b j (hz :: L), MulU.rep_cons_eq]

/-- 相 3：左行走过 `hz^k`（每次写回自己、左移），读头落在右带首格 `hz` 上。 -/
theorem walkL_hz (b : ℕ) :
    ∀ (k s : ℕ) (L R : List ΓH), 2 ≤ s → s + k ≤ 3 + b →
      (mvErase b).run k (cfH s (List.replicate k hz ++ L) (hz :: R))
        = cfH (s + k) L (List.replicate (k+1) hz ++ R)
  | 0, s, L, R, _, _ => by simp [TM.run]
  | (k+1), s, L, R, hs, hk => by
    rw [List.replicate_succ, List.cons_append]
    rw [show (mvErase b).run (k+1) (cfH s (hz :: (List.replicate k hz ++ L)) (hz :: R))
        = (mvErase b).run k
            ((mvErase b).step (cfH s (hz :: (List.replicate k hz ++ L)) (hz :: R))) from rfl]
    rw [step_left_me b s (s+1) hz hz (by omega) (by omega)
          (d_ph3_hz b s hs (by omega)) hz (List.replicate k hz ++ L) R]
    rw [walkL_hz b k (s+1) L (hz :: R) (by omega) (by omega)]
    rw [MulU.rep_cons_eq]
    rw [show s + (k+1) = s + 1 + k from by omega]

/-- 相 4 左行：走过 `hw^j`，读头落到右带首格 `hz` 上（`j+1` 步）。 -/
theorem walkL_hw_pad (b : ℕ) :
    ∀ (j : ℕ) (P' R : List ΓH),
      (mvErase b).run (j+1)
        (cfH (3+b) (List.replicate j hw ++ hz :: P') (hw :: R))
        = cfH (3+b) P' (hz :: (List.replicate (j+1) hw ++ R))
  | 0, P', R => by
    show (mvErase b).run 1 (cfH (3+b) (hz :: P') (hw :: R))
      = cfH (3+b) P' (hz :: (List.replicate 1 hw ++ R))
    rw [run_one, step_left_me b (3+b) (3+b) hw hw (by omega) (by omega)
          (d_ph4_hw b) hz P' R]
    rfl
  | (j+1), P', R => by
    rw [List.replicate_succ]
    show (mvErase b).run (j+1)
        ((mvErase b).step (cfH (3+b) (hw :: (List.replicate j hw ++ hz :: P')) (hw :: R)))
      = cfH (3+b) P' (hz :: (List.replicate (j+2) hw ++ R))
    rw [step_left_me b (3+b) (3+b) hw hw (by omega) (by omega)
          (d_ph4_hw b) hw (List.replicate j hw ++ hz :: P') R]
    rw [walkL_hw_pad b j P' (hw :: R), MulU.rep_cons_eq]

/-- 相 4 收尾：读 `hz` 右移一格转末态。 -/
theorem step_fin_me (b : ℕ) (L R : List ΓH) :
    (mvErase b).step (cfH (3+b) L (hz :: R)) = cfH (4+b) (hz :: L) R :=
  step_right_me b (3+b) (4+b) hz hz (by omega) (by omega) (d_ph4_hz b) L R

/-! ## 5. 四个相 -/

/-- 相 1：右行过累加块 `hw^m`，把模板首格 `hx` 改写成 `hz`（`m+1` 步）。 -/
theorem phase1 (m b : ℕ) (P' : List ΓH) :
    (mvErase b).run (m + 1)
        (cfH 0 (hz :: P') (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfH 1 (hz :: (List.replicate m hw ++ hz :: P')) (List.replicate b hw ++ [hz]) := by
  rw [TM.run_add (m := m)]
  rw [walkR_hw b 0 (by omega) (by omega) (d0_hw b) m (hz :: P')
        (hx :: (List.replicate b hw ++ [hz]))]
  rw [run_one]
  rw [step_right_me b 0 1 hx hz (by omega) (by omega) (d0_hx b)
        (List.replicate m hw ++ hz :: P') (List.replicate b hw ++ [hz])]

/-- 相 2：把模板 `hw^b` 逐个抹成 `hz`，再左移一格（`b+1` 步）。 -/
theorem phase2 (m b : ℕ) (P' : List ΓH) :
    (mvErase b).run (b + 1)
        (cfH 1 (hz :: (List.replicate m hw ++ hz :: P')) (List.replicate b hw ++ [hz]))
      = cfH 2 (List.replicate b hz ++ (List.replicate m hw ++ hz :: P')) (hz :: [hz]) := by
  rw [TM.run_add (m := b)]
  rw [blankR b b (hz :: (List.replicate m hw ++ hz :: P'))]
  rw [run_one, MulU.rep_cons_eq]
  rw [List.replicate_succ, List.cons_append]
  rw [step_left_me b 1 2 hz hz (by omega) (by omega) (d1_hz b) hz
        (List.replicate b hz ++ (List.replicate m hw ++ hz :: P')) []]

/-- 相 3（`m ≥ 1`，写 `m = m'+1`）：左走 `b+1` 格，落到块末 `hw`。 -/
theorem phase3_pos (m' b : ℕ) (P' : List ΓH) :
    (mvErase b).run (b + 1)
        (cfH 2 (List.replicate b hz ++ (List.replicate (m'+1) hw ++ hz :: P')) (hz :: [hz]))
      = cfH (3 + b) (List.replicate m' hw ++ hz :: P') (hw :: List.replicate (b + 2) hz) := by
  rw [TM.run_add (m := b)]
  rw [walkL_hz b b 2 (List.replicate (m'+1) hw ++ hz :: P') [hz] (by omega) (by omega)]
  rw [run_one]
  rw [show List.replicate (b+1) hz ++ [hz] = hz :: List.replicate (b+1) hz from rep_head (b+1) hz]
  rw [show List.replicate (m'+1) hw ++ hz :: P' = hw :: (List.replicate m' hw ++ hz :: P') from by
        rw [List.replicate_succ, List.cons_append]]
  have hd : (mvErase b).δ (2+b) hz = (3+b, hz, Dir.left) :=
    (d_ph3_hz b (2+b) (by omega) (by omega)).trans (by
      rw [show 2 + b + 1 = 3 + b from by omega])
  rw [step_left_me b (2+b) (3+b) hz hz (by omega) (by omega) hd hw
        (List.replicate m' hw ++ hz :: P') (List.replicate (b+1) hz)]
  rw [show hw :: hz :: List.replicate (b+1) hz = hw :: List.replicate (b+2) hz from by
        rw [show b + 2 = (b+1) + 1 from by omega, ← List.replicate_succ]]

/-- 相 3（`m = 0`）：左走 `b+1` 格，落到左垫空白 `hz`。 -/
theorem phase3_zero (b : ℕ) (P' : List ΓH) :
    (mvErase b).run (b + 1)
        (cfH 2 (List.replicate b hz ++ (hz :: P')) (hz :: [hz]))
      = cfH (3+b) P' (List.replicate (b+2) hz ++ [hz]) := by
  rw [MulU.rep_cons_eq b hz P']
  rw [walkL_hz b (b+1) 2 P' [hz] (by omega) (by omega)]
  rw [show 2 + (b+1) = 3 + b from by omega, show b + 1 + 1 = b + 2 from by omega]

/-- 相 4（`m ≥ 1`）：左走回块首、再右移一格，落到块首 `hw`。 -/
theorem phase4_pos (m' b : ℕ) (P' : List ΓH) :
    (mvErase b).run ((m'+1) + 1)
        (cfH (3+b) (List.replicate m' hw ++ hz :: P') (hw :: List.replicate (b+2) hz))
      = cfH (4+b) (hz :: P') (List.replicate (m'+1) hw ++ List.replicate (b+2) hz) := by
  rw [TM.run_add (m := m'+1)]
  rw [walkL_hw_pad b m' P' (List.replicate (b+2) hz)]
  rw [run_one, step_fin_me b P' (List.replicate (m'+1) hw ++ List.replicate (b+2) hz)]

/-- 相 4（`m = 0`）：右移一格，落到块首 `hz`。 -/
theorem phase4_zero (b : ℕ) (P' R : List ΓH) :
    (mvErase b).run 1 (cfH (3+b) P' (hz :: R))
      = cfH (4+b) (hz :: P') R := by
  rw [run_one, step_fin_me b P' R]

/-! ## 6. 主定理 -/

/-- **`mvErase_run`**：末轮抹模板，`2m + 2b + 4` 步，出口 = 干净块 `hw^m ++ hz^{b+2}`。
（尾部多余空白交给 `PaddedTape` 吃，见 `MulVarStationWire.station_of_padded_in`。） -/
theorem mvErase_run (m b : ℕ) (P' : List ΓH) :
    (mvErase b).run (mvEraseSteps m b)
        (cfH 0 (hz :: P') (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfH (4+b) (hz :: P') (List.replicate m hw ++ List.replicate (b+2) hz) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hmp
  · subst hm0
    have h1 := phase1 0 b P'
    have h2 := phase2 0 b P'
    have h3 : (mvErase b).run (b+1)
        (cfH 2 (List.replicate b hz ++ (hz :: P')) (hz :: [hz]))
        = cfH (3+b) P' (List.replicate (b+2) hz ++ [hz]) := phase3_zero b P'
    unfold mvEraseSteps
    rw [show 2 * 0 + 2 * b + 4 = 1 + (b + 1 + (b + 1 + 1)) from by omega]
    rw [TM.run_add (m := 1), h1]
    rw [TM.run_add (m := b + 1), h2]
    rw [show List.replicate 0 hw ++ hz :: P' = hz :: P' from rfl]
    rw [TM.run_add (m := b + 1), h3]
    rw [show List.replicate (b+2) hz ++ [hz] = hz :: List.replicate (b+2) hz from rep_head (b+2) hz]
    rw [phase4_zero b P' (List.replicate (b+2) hz)]
    rfl
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hmp)
    have h1 := phase1 (m'+1) b P'
    have h2 := phase2 (m'+1) b P'
    have h3 := phase3_pos m' b P'
    have h4 := phase4_pos m' b P'
    unfold mvEraseSteps
    rw [show 2 * (m'+1) + 2 * b + 4
          = (m'+1+1) + (b + 1 + (b + 1 + (m'+1+1))) from by omega]
    rw [TM.run_add (m := m'+1+1), h1]
    rw [TM.run_add (m := b + 1), h2]
    rw [TM.run_add (m := b + 1), h3]
    rw [h4]

/-! ## 7. 出口不停机（供上层续跑） -/

theorem cfH_state (q : ℕ) (L r : List ΓH) : (cfH q L r).state = q := by
  cases r with
  | nil => rfl
  | cons a r' => rfl

/-- 末态 `4+b` 不是停机态：`accept = 5+b`、`reject = 6+b`。 -/
theorem mvErase_not_halted (b : ℕ) (L r : List ΓH) :
    ¬ (mvErase b).halted (cfH (4+b) L r) := by
  have ha : (mvErase b).accept = 5 + b := rfl
  have hr : (mvErase b).reject = 6 + b := rfl
  simp only [TM.halted, cfH_state, ha, hr]
  omega

/-- **出口不停机**：跑满 `mvEraseSteps m b` 后机器还没停机，上层可直接续跑。 -/
theorem mvErase_run_not_halted (m b : ℕ) (P' : List ΓH) :
    ¬ (mvErase b).halted
        ((mvErase b).run (mvEraseSteps m b)
          (cfH 0 (hz :: P') (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))) := by
  rw [mvErase_run]
  exact mvErase_not_halted b _ _

/-- 末态是**静默**的：再跑一步也不动（上层多跑几步无副作用）。 -/
theorem mvErase_end_stay (b : ℕ) (L r : List ΓH) (g : ΓH) :
    (mvErase b).δ (4+b) g = (4+b, g, Dir.stay) := by
  have h0 : 4 + b ≠ 0 := by omega
  have h1 : 4 + b ≠ 1 := by omega
  have hc : ¬ (2 ≤ 4 + b ∧ 4 + b < 3 + b) := by omega
  have he : 4 + b ≠ 3 + b := by omega
  simp [mvErase, meδ, h0, h1, hc, he]

/-! ## 8. `decide` 真跑（b, m ∈ {0,1,2}） -/

set_option maxRecDepth 10000

theorem mvErase_run_0_0 :
    (mvErase 0).run (mvEraseSteps 0 0) (cfH 0 [hz] (List.replicate 0 hw ++ (hx :: ([hz]))))
      = cfH 4 [hz] (List.replicate 0 hw ++ List.replicate 2 hz) := by decide

theorem mvErase_run_0_1 :
    (mvErase 1).run (mvEraseSteps 0 1) (cfH 0 [hz] (List.replicate 0 hw ++ (hx :: ([hw, hz]))))
      = cfH 5 [hz] (List.replicate 0 hw ++ List.replicate 3 hz) := by decide

theorem mvErase_run_1_0 :
    (mvErase 0).run (mvEraseSteps 1 0) (cfH 0 [hz] (List.replicate 1 hw ++ (hx :: ([hz]))))
      = cfH 4 [hz] (List.replicate 1 hw ++ List.replicate 2 hz) := by decide

theorem mvErase_run_1_1 :
    (mvErase 1).run (mvEraseSteps 1 1) (cfH 0 [hz] (List.replicate 1 hw ++ (hx :: ([hw, hz]))))
      = cfH 5 [hz] (List.replicate 1 hw ++ List.replicate 3 hz) := by decide

theorem mvErase_run_2_2 :
    (mvErase 2).run (mvEraseSteps 2 2) (cfH 0 [hz] (List.replicate 2 hw ++ (hx :: ([hw, hw, hz]))))
      = cfH 6 [hz] (List.replicate 2 hw ++ List.replicate 4 hz) := by decide

theorem mvErase_run_3_1 :
    (mvErase 1).run (mvEraseSteps 3 1) (cfH 0 [hz] (List.replicate 3 hw ++ (hx :: ([hw, hz]))))
      = cfH 5 [hz] (List.replicate 3 hw ++ List.replicate 3 hz) := by decide

end MulVarErase
end PvsNP
