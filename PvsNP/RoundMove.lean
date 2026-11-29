import PvsNP.HornerPoly

/-!
# D9：轮间搬运机 `roundMove` —— `mulOut` 形 → `addIn` 形

`D8` 的 `hornerRound_run` 把「`mulU` 出口 → `addU` 入口」那段搬运写成显式前提 `htr`。
本文件把它变成定理：一台线性右行/左行扫描机。

## 形状（钉死）

* 入口（`mulOut` 形）：`cfH 9 (hz :: P') (hw^m ++ [hz])`，`m = a*n`；
* 出口（`addIn` 形）：`cfH 0 (hz :: P') (hw^m ++ (hx :: hw^c ++ [hz]))`。

即：读头在乘积块首格、状态 `9`；右行到块尾空白，把它改写成 `hx`，再吐 `c` 格 `hw`，
然后一路左行回块首，状态置 `0`（= `addU` 的起始状态，`accept = 0` 所以「回到 0」即停）。

## 机器（`c` 参数化，状态 9 → 10..10+c → 11+c）

| 状态 | 作用 |
|---|---|
| `9` | 右行过 `hw`；撞 `hz`（块尾空白）→ 改 `hx`、右移、转 `10` |
| `10 .. 10+c-1` | 每步把当前空白写成 `hw`、右移（共 `c` 步）；`c = 0` 时无此段 |
| `10+c` | 收尾：`hz` 原样 → 左移、转 `11+c` |
| `11+c` | 左行：`hw`/`hx` 原样左移；撞 `hz`（块首左邻）→ 右移、转 `0` |

`accept = 1`、`reject = 2`：本机**不靠停机**判定结束（`run K` 跑满即止，终点状态 `0`
直接交给 `addU` 接住）。`accept/reject` 取 `1/2` 是为了与所有工作状态
（`9`、`10..10+c`、`11+c`）**永不撞号**——若写成 `accept = 0` / `reject = 99`，
则 `c = 88` 时回程状态 `11+c = 99` 会误判停机。

## 步数（线性）

`roundMoveSteps m c = 2*(m + c) + 4`：

* `m` 步右行过乘积块；
* 1 步把块尾空白改写成 `hx`；
* `c` 步吐 `hw`；
* `1 + c + 1` 步（`c ≥ 1`）/ `1` 步（`c = 0`）左行回 `hx` 之前的块首；
* `m + 2` 步跨乘积块到块首并接受。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`。
-/

namespace PvsNP
namespace RoundMove

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

theorem hz_ne_hx : hz ≠ hx := by decide
theorem hx_ne_hw : hx ≠ hw := hw_ne_hx.symm
theorem hx_ne_hz : hx ≠ hz := hz_ne_hx.symm

/-! ## 1. 机器 -/

/-- 转移函数（`c` = 要补的 `c` 块长度）。 -/
def rmδ (c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 9 then
    (if g = hw then (9, hw, Dir.right)
     else if g = hz then (10, hx, Dir.right) else (0, g, Dir.stay))
  else if q < 10 then (0, g, Dir.stay)
  else if q < 10 + c then
    (if g = hz then (q + 1, hw, Dir.right) else (0, g, Dir.stay))
  else if q = 10 + c then
    (if g = hz then (11 + c, hz, Dir.left) else (0, g, Dir.stay))
  else if q = 11 + c then
    (if g = hw then (11 + c, hw, Dir.left)
     else if g = hx then (11 + c, hx, Dir.left)
     else if g = hz then (0, hz, Dir.right) else (0, g, Dir.stay))
  else (0, g, Dir.stay)

/-- 轮间搬运机：`mulOut` 形 → `addIn` 形，`O(m + c)` 步。 -/
def roundMove (c : ℕ) : TM ℕ ΓH where
  start := 9
  accept := 1
  reject := 2
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := rmδ c

/-! ## 2. 转移表 -/

theorem d9_hw (c : ℕ) : (roundMove c).δ 9 hw = (9, hw, Dir.right) := by
  simp [roundMove, rmδ]

theorem d9_hz (c : ℕ) : (roundMove c).δ 9 hz = (10, hx, Dir.right) := by
  simp [roundMove, rmδ, hz_ne_hw]

theorem d_emit (c q : ℕ) (h1 : 10 ≤ q) (h2 : q < 10 + c) :
    (roundMove c).δ q hz = (q + 1, hw, Dir.right) := by
  have h9 : q ≠ 9 := by omega
  have h10 : ¬ q < 10 := by omega
  simp [roundMove, rmδ, h9, h10, h2]

theorem d_fin (c : ℕ) : (roundMove c).δ (10 + c) hz = (11 + c, hz, Dir.left) := by
  have h9 : 10 + c ≠ 9 := by omega
  have h10 : ¬ 10 + c < 10 := by omega
  have hlt : ¬ 10 + c < 10 + c := by omega
  simp [roundMove, rmδ, h9, h10, hlt]

theorem d_walk_hw (c : ℕ) : (roundMove c).δ (11 + c) hw = (11 + c, hw, Dir.left) := by
  have h9 : 11 + c ≠ 9 := by omega
  have h10 : ¬ 11 + c < 10 := by omega
  have hlt : ¬ 11 + c < 10 + c := by omega
  have hne : 11 + c ≠ 10 + c := by omega
  simp [roundMove, rmδ, h9, h10, hlt, hne]

theorem d_walk_hx (c : ℕ) : (roundMove c).δ (11 + c) hx = (11 + c, hx, Dir.left) := by
  have h9 : 11 + c ≠ 9 := by omega
  have h10 : ¬ 11 + c < 10 := by omega
  have hlt : ¬ 11 + c < 10 + c := by omega
  have hne : 11 + c ≠ 10 + c := by omega
  simp [roundMove, rmδ, h9, h10, hlt, hne, hx_ne_hw]

theorem d_walk_hz (c : ℕ) : (roundMove c).δ (11 + c) hz = (0, hz, Dir.right) := by
  have h9 : 11 + c ≠ 9 := by omega
  have h10 : ¬ 11 + c < 10 := by omega
  have hlt : ¬ 11 + c < 10 + c := by omega
  have hne : 11 + c ≠ 10 + c := by omega
  simp [roundMove, rmδ, h9, h10, hlt, hne, hz_ne_hw, hz_ne_hx]

/-! ## 3. 单步骨架 -/

theorem step_cfH (c q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 2)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (roundMove c).step (cfH q L (g :: R)) =
      (let r := (roundMove c).δ q g; (roundMove c).move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ (roundMove c).halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem run_one (c : ℕ) (x : Cfg ℕ ΓH) : (roundMove c).run 1 x = (roundMove c).step x := rfl

theorem step_left (c q q' : ℕ) (a a' : ΓH) (hq : q ≠ 1) (hq' : q ≠ 2)
    (hd : (roundMove c).δ q a = (q', a', Dir.left)) (b : ΓH) (L R : List ΓH) :
    (roundMove c).step (cfH q (b :: L) (a :: R)) = cfH q' L (b :: a' :: R) := by
  have h : (roundMove c).step (cfH q (b :: L) (a :: R))
      = (let r := (roundMove c).δ q a; (roundMove c).move r.1 (b :: L) r.2.1 R r.2.2) :=
    step_cfH c q hq hq' (b :: L) a R
  rw [h, hd]; simp [TM.move, cfH]

theorem step_right (c q q' : ℕ) (a a' : ΓH) (hq : q ≠ 1) (hq' : q ≠ 2)
    (hd : (roundMove c).δ q a = (q', a', Dir.right)) (L R : List ΓH) :
    (roundMove c).step (cfH q L (a :: R)) = cfH q' (a' :: L) R := by
  cases R with
  | nil =>
    have h : (roundMove c).step (cfH q L (a :: ([] : List ΓH)))
        = (let r := (roundMove c).δ q a; (roundMove c).move r.1 L r.2.1 [] r.2.2) :=
      step_cfH c q hq hq' L a []
    rw [h, hd]; simp [TM.move, cfH, roundMove]
  | cons b R' =>
    have h : (roundMove c).step (cfH q L (a :: (b :: R')))
        = (let r := (roundMove c).δ q a; (roundMove c).move r.1 L r.2.1 (b :: R') r.2.2) :=
      step_cfH c q hq hq' L a (b :: R')
    rw [h, hd]; simp [TM.move, cfH]

/-- 左移一格（读头在空白 `hz`、右带为空）—— 分相首步用。 -/
theorem step_left_hz_nil (c q q' : ℕ) (hq : q ≠ 1) (hq' : q ≠ 2)
    (hd : (roundMove c).δ q hz = (q', hz, Dir.left)) (b : ΓH) (L : List ΓH) :
    (roundMove c).step (cfH q (b :: L) ([] : List ΓH))
      = cfH q' L (b :: hz :: []) := by
  show (roundMove c).step (cfH q (b :: L) ([hz] : List ΓH))
    = cfH q' L (b :: hz :: [])
  rw [step_left c q q' hz hz hq hq' hd b L []]

/-! ## 4. 走路引理 -/

/-- 右行走过 `x^n`，停在后面那一格（状态不变）。 -/
theorem walkR_rep (c q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 2) (x : ΓH)
    (hdx : (roundMove c).δ q x = (q, x, Dir.right)) :
    ∀ (n : ℕ) (L R : List ΓH),
      (roundMove c).run n (cfH q L (List.replicate n x ++ R))
        = cfH q (List.replicate n x ++ L) R
  | 0, L, R => by simp [TM.run]
  | (n+1), L, R => by
    rw [List.replicate_succ]
    show (roundMove c).run n
        ((roundMove c).step (cfH q L (x :: (List.replicate n x ++ R))))
      = cfH q (List.replicate (n+1) x ++ L) R
    rw [step_right c q q x x hq hq' hdx L (List.replicate n x ++ R)]
    rw [walkR_rep c q hq hq' x hdx n (x :: L) R, MulU.rep_cons_eq]

/-- 左行走过 `k` 个 `hw`（每次写回自己、左移），读头最后落在 `hw` 上。 -/
theorem walkL_hw (c : ℕ) (L' : List ΓH) (k : ℕ) (R : List ΓH) :
    (roundMove c).run k (cfH (11 + c) (List.replicate k hw ++ L') (hw :: R))
      = cfH (11 + c) L' (List.replicate k hw ++ hw :: R) := by
  induction k generalizing R with
  | zero => simp [TM.run]
  | succ k ih =>
    rw [List.replicate_succ]
    show (roundMove c).run k
        ((roundMove c).step (cfH (11+c) (hw :: (List.replicate k hw ++ L')) (hw :: R)))
      = cfH (11 + c) L' (List.replicate (k+1) hw ++ hw :: R)
    rw [step_left c (11+c) (11+c) hw hw (by omega) (by omega) (d_walk_hw c)
        hw (List.replicate k hw ++ L') R]
    rw [ih (hw :: R), MulU.rep_cons_eq]

/-! ## 5. 四个相 -/

/-- 相 A+B：右行过乘积块 `hw^an` + 把块尾空白改写成 `hx`，共 `an + 1` 步。 -/
theorem scan_phase (c an : ℕ) (P' : List ΓH) :
    (roundMove c).run (an + 1) (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
      = cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [] := by
  rw [TM.run_add (m := an)]
  rw [walkR_rep c 9 (by omega) (by omega) hw (d9_hw c) an (hz :: P') [hz]]
  rw [run_one, step_right c 9 10 hz hx (by omega) (by omega) (d9_hz c)
        (List.replicate an hw ++ hz :: P') []]

/-- 相 C：在片尾吐 `c` 格 `hw`，共 `c` 步（状态 `10 ↦ 10+c`）。 -/
theorem emit_gen (c : ℕ) : ∀ (k i : ℕ) (L : List ΓH), 10 ≤ i → i + k = 10 + c →
    (roundMove c).run k (cfH i L [])
      = cfH (10 + c) (List.replicate k hw ++ L) [] := by
  intro k
  induction k with
  | zero =>
    intro i L hi hik
    rw [show i = 10 + c from by omega]
    simp [TM.run]
  | succ k ih =>
    intro i L hi hik
    have hlt : i < 10 + c := by omega
    have h0 : i ≠ 1 := by omega
    have h99 : i ≠ 2 := by omega
    have hb : cfH i L ([] : List ΓH) = cfH i L ([hz] : List ΓH) := rfl
    show (roundMove c).run k ((roundMove c).step (cfH i L []))
      = cfH (10 + c) (List.replicate (k+1) hw ++ L) []
    rw [hb]
    rw [step_right c i (i+1) hz hw h0 h99 (d_emit c i hi hlt) L []]
    rw [ih (i+1) (hw :: L) (by omega) (by omega), MulU.rep_cons_eq]

theorem emit_run (c : ℕ) (L : List ΓH) :
    (roundMove c).run c (cfH 10 L [])
      = cfH (10 + c) (List.replicate c hw ++ L) [] :=
  emit_gen c c 10 L (by omega) (by omega)

/-- 相 D（`c ≥ 1`）：从片尾空白左行回到 `hx` 之前，共 `c + 1` 步。 -/
theorem approach_pos (c : ℕ) (hc : 1 ≤ c) (an : ℕ) (P' : List ΓH) :
    (roundMove c).run (c + 1)
      (cfH (10 + c)
        (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) [])
      = cfH (11 + c) (List.replicate an hw ++ hz :: P')
          (hx :: (List.replicate c hw ++ [hz])) := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  rw [show List.replicate (c'+1) hw ++ (hx :: (List.replicate an hw ++ hz :: P'))
        = hw :: (List.replicate c' hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) from by
      rw [List.replicate_succ, List.cons_append]]
  rw [show c' + 1 + 1 = 1 + (c' + 1) from by omega, TM.run_add (m := 1), run_one]
  rw [step_left_hz_nil (c'+1) (10 + (c'+1)) (11 + (c'+1)) (by omega) (by omega)
        (d_fin (c'+1)) hw (List.replicate c' hw ++ (hx :: (List.replicate an hw ++ hz :: P')))]
  rw [TM.run_add (m := c')]
  rw [walkL_hw (c'+1) (hx :: (List.replicate an hw ++ hz :: P')) c' [hz]]
  rw [MulU.rep_cons_eq c' hw [hz], List.replicate_succ, List.cons_append]
  rw [run_one]
  rw [step_left (c'+1) (11 + (c'+1)) (11 + (c'+1)) hw hw (by omega) (by omega) (d_walk_hw (c'+1))
        hx (List.replicate an hw ++ hz :: P') (List.replicate c' hw ++ [hz])]

/-- 相 D（`c = 0`）：已在片尾空白，一步左移落到 `hx`。 -/
theorem approach_zero (an : ℕ) (P' : List ΓH) :
    (roundMove 0).run 1 (cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [])
      = cfH 11 (List.replicate an hw ++ hz :: P') (hx :: [hz]) := by
  rw [run_one,
      step_left_hz_nil 0 10 11 (by omega) (by omega) (d_fin 0)
        hx (List.replicate an hw ++ hz :: P')]

/-- 相 E：从 `hx` 处左行跨过 `hw^an`、踩到块首左邻 `hz`，再右移接受。 -/
theorem back_hx_hz (c an : ℕ) (P' : List ΓH) (R : List ΓH) :
    (roundMove c).run (an + 2)
      (cfH (11 + c) (List.replicate an hw ++ hz :: P') (hx :: R))
      = cfH 0 (hz :: P') (List.replicate an hw ++ hx :: R) := by
  induction an generalizing R with
  | zero =>
    show (roundMove c).run 2 (cfH (11 + c) (hz :: P') (hx :: R))
      = cfH 0 (hz :: P') (hx :: R)
    rw [show 2 = 1 + 1 from rfl, TM.run_add (m := 1), run_one, run_one]
    rw [step_left c (11+c) (11+c) hx hx (by omega) (by omega) (d_walk_hx c) hz P' R]
    rw [step_right c (11+c) 0 hz hz (by omega) (by omega) (d_walk_hz c) P' (hx :: R)]
  | succ k ih =>
    show (roundMove c).run (k + 1 + 2)
        (cfH (11 + c) (hw :: (List.replicate k hw ++ hz :: P')) (hx :: R))
      = cfH 0 (hz :: P') (List.replicate (k+1) hw ++ hx :: R)
    rw [show k + 1 + 2 = 1 + (k + 2) from by omega, TM.run_add (m := 1), run_one]
    rw [step_left c (11+c) (11+c) hx hx (by omega) (by omega) (d_walk_hx c)
          hw (List.replicate k hw ++ hz :: P') R]
    rw [TM.run_add (m := k), walkL_hw c (hz :: P') k (hx :: R)]
    rw [MulU.rep_cons_eq k hw (hx :: R), List.replicate_succ, List.cons_append]
    rw [show 2 = 1 + 1 from rfl, TM.run_add (m := 1), run_one, run_one]
    rw [step_left c (11+c) (11+c) hw hw (by omega) (by omega) (d_walk_hw c)
          hz P' (List.replicate k hw ++ hx :: R)]
    rw [step_right c (11+c) 0 hz hz (by omega) (by omega) (d_walk_hz c)
          P' (hw :: (List.replicate k hw ++ hx :: R))]

/-! ## 6. 主定理 `roundMove_run` -/

def roundMoveSteps (m c : ℕ) : ℕ := 2 * (m + c) + 4

/-- **`roundMove_run`**：`mulOut` 形 → `addIn` 形，线性步数。 -/
theorem roundMove_run (an c : ℕ) (P' : List ΓH) :
    (roundMove c).run (roundMoveSteps an c)
        (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
      = cfH 0 (hz :: P')
          (List.replicate an hw ++ (hx :: (List.replicate c hw ++ [hz]))) := by
  rcases Nat.eq_zero_or_pos c with hc0 | hc
  · subst hc0
    have h1 : (roundMove 0).run (an + 1)
        (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
        = cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [] := scan_phase 0 an P'
    have h2 : (roundMove 0).run 1
        (cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [])
        = cfH 11 (List.replicate an hw ++ hz :: P') (hx :: [hz]) := approach_zero an P'
    have h3 : (roundMove 0).run (an + 2)
        (cfH 11 (List.replicate an hw ++ hz :: P') (hx :: [hz]))
        = cfH 0 (hz :: P') (List.replicate an hw ++ hx :: [hz]) :=
      back_hx_hz 0 an P' [hz]
    rw [show roundMoveSteps an 0 = (an + 1) + (1 + (an + 2)) from by
          unfold roundMoveSteps; omega]
    rw [TM.run_add (m := an + 1), h1]
    rw [TM.run_add (m := 1), h2]
    rw [h3]
    rfl
  · have h1 : (roundMove c).run (an + 1)
        (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
        = cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [] := scan_phase c an P'
    have h2 : (roundMove c).run c
        (cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [])
        = cfH (10 + c)
            (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) [] :=
      emit_run c (hx :: (List.replicate an hw ++ hz :: P'))
    have h3 : (roundMove c).run (c + 1)
        (cfH (10 + c)
          (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) [])
        = cfH (11 + c) (List.replicate an hw ++ hz :: P')
            (hx :: (List.replicate c hw ++ [hz])) := approach_pos c hc an P'
    have h4 : (roundMove c).run (an + 2)
        (cfH (11 + c) (List.replicate an hw ++ hz :: P')
          (hx :: (List.replicate c hw ++ [hz])))
        = cfH 0 (hz :: P') (List.replicate an hw ++ hx :: (List.replicate c hw ++ [hz])) :=
      back_hx_hz c an P' (List.replicate c hw ++ [hz])
    rw [show roundMoveSteps an c = (an + 1) + (c + (c + 1 + (an + 2))) from by
          unfold roundMoveSteps; omega]
    rw [TM.run_add (m := an + 1), h1]
    rw [TM.run_add (m := c), h2]
    rw [TM.run_add (m := c + 1), h3]
    rw [h4]

/-! ## 7. 不停机 / 不进 reject -/

theorem cfH_state (q : ℕ) (L : List ΓH) (r : List ΓH) : (cfH q L r).state = q := by
  cases r with
  | nil => rfl
  | cons a r' => rfl

/-- 状态不是 accept/reject 的配置都不 halted。 -/
theorem not_halted_cfH (c q : ℕ) (L : List ΓH) (r : List ΓH) (h1 : q ≠ 1) (h2 : q ≠ 2) :
    ¬ (roundMove c).halted (cfH q L r) := by
  have ha : (roundMove c).accept = 1 := rfl
  have hb : (roundMove c).reject = 2 := rfl
  simp only [TM.halted, cfH_state, ha, hb]
  omega

/-- 三个分相边界都不 halted（起点 `9`、吐完 `10+c`、回程中 `11+c`）——
这些状态都不是 `1`（accept）也不是 `2`（reject）。 -/
theorem roundMove_noHalt (an c : ℕ) (P' : List ΓH) :
    ¬ (roundMove c).halted (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
    ∧ ¬ (roundMove c).halted (cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [])
    ∧ ¬ (roundMove c).halted
        (cfH (11 + c) (List.replicate an hw ++ hz :: P')
          (hx :: (List.replicate c hw ++ [hz]))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_halted_cfH c 9 _ _ (by omega) (by omega)
  · exact not_halted_cfH c 10 _ _ (by omega) (by omega)
  · exact not_halted_cfH c (11 + c) _ _ (by omega) (by omega)

/-- 转移函数永不输出 `reject`（`2`）：半路不会「意外停机」。 -/
theorem rmδ_snd_ne_reject (c q : ℕ) (g : ΓH) : ((roundMove c).δ q g).1 ≠ 2 := by
  show (rmδ c q g).1 ≠ 2
  unfold rmδ
  by_cases h9 : q = 9
  · simp only [h9, if_true]; split <;> (try split) <;> simp_all
  · simp only [h9, if_false]
    by_cases h10 : q < 10
    · simp only [h10, if_true]; omega
    · simp only [h10, if_false]
      by_cases hc : q < 10 + c
      · simp only [hc, if_true]; split <;> omega
      · simp only [hc, if_false]
        by_cases hf : q = 10 + c
        · simp only [hf, if_true]; split <;> omega
        · simp only [hf, if_false]
          by_cases hw' : q = 11 + c
          · simp only [hw', if_true]; split <;> (try split) <;> (try split) <;> omega
          · simp only [hw', if_false]; omega

set_option maxRecDepth 10000

/-! ## 8. `decide` 真跑：`an, c ∈ {0,1,2}` -/

theorem roundMove_run_0_0 :
    (roundMove 0).run (roundMoveSteps 0 0) (cfH 9 [hz] [hz])
      = cfH 0 [hz] [hx, hz] := by decide

theorem roundMove_run_0_1 :
    (roundMove 1).run (roundMoveSteps 0 1) (cfH 9 [hz] [hz])
      = cfH 0 [hz] [hx, hw, hz] := by decide

theorem roundMove_run_0_2 :
    (roundMove 2).run (roundMoveSteps 0 2) (cfH 9 [hz] [hz])
      = cfH 0 [hz] [hx, hw, hw, hz] := by decide

theorem roundMove_run_1_0 :
    (roundMove 0).run (roundMoveSteps 1 0) (cfH 9 [hz] [hw, hz])
      = cfH 0 [hz] [hw, hx, hz] := by decide

theorem roundMove_run_1_1 :
    (roundMove 1).run (roundMoveSteps 1 1) (cfH 9 [hz] [hw, hz])
      = cfH 0 [hz] [hw, hx, hw, hz] := by decide

theorem roundMove_run_1_2 :
    (roundMove 2).run (roundMoveSteps 1 2) (cfH 9 [hz] [hw, hz])
      = cfH 0 [hz] [hw, hx, hw, hw, hz] := by decide

theorem roundMove_run_2_0 :
    (roundMove 0).run (roundMoveSteps 2 0) (cfH 9 [hz] [hw, hw, hz])
      = cfH 0 [hz] [hw, hw, hx, hz] := by decide

theorem roundMove_run_2_1 :
    (roundMove 1).run (roundMoveSteps 2 1) (cfH 9 [hz] [hw, hw, hz])
      = cfH 0 [hz] [hw, hw, hx, hw, hz] := by decide

theorem roundMove_run_2_2 :
    (roundMove 2).run (roundMoveSteps 2 2) (cfH 9 [hz] [hw, hw, hz])
      = cfH 0 [hz] [hw, hw, hx, hw, hw, hz] := by decide

/-! ## 9. 一轮的整规格：`hornerRound_full_run`（`htr` 变成定理） -/

/-- 搬运实例：`mulOut a n L → addIn a n c L`，`m = a*n`、`P' = hz^{a+n} ++ L`。 -/
theorem roundMove_mulOut (a n c : ℕ) (L : List ΓH) :
    (roundMove c).run (roundMoveSteps (a*n) c) (HornerPoly.mulOut a n L)
      = HornerPoly.addIn a n c L := by
  have h := roundMove_run (a*n) c (List.replicate (a+n) hz ++ L)
  have hz' : List.replicate (a+n+1) hz ++ L
      = hz :: (List.replicate (a+n) hz ++ L) := by
    rw [show a + n + 1 = (a + n) + 1 from by omega, List.replicate_succ, List.cons_append]
  simpa [HornerPoly.mulOut, HornerPoly.addIn, hz', roundMoveSteps] using h

/-- **`hornerRound_full_run`**：一轮 `acc := acc * n + c`，搬运不再假设，是 `roundMove`。
总步数 = `mulSteps a n + roundMoveSteps (a*n) c + addSteps (a*n) c`。 -/
theorem hornerRound_full_run (a n c : ℕ) (L : List ΓH) :
    AddU.addU.run (AddU.addSteps (a*n) c)
        ((roundMove c).run (roundMoveSteps (a*n) c)
          (MulU.mulU.run (MulU.mulSteps a n) (HornerPoly.roundIn a n L)))
      = HornerPoly.roundOut a n c L := by
  refine HornerPoly.hornerRound_run a n c (roundMoveSteps (a*n) c) L (roundMove c) ?_
  rw [HornerPoly.mulPhase_run a n L]
  exact roundMove_mulOut a n c L

end RoundMove
end PvsNP
