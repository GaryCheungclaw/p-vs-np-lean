import PvsNP.CoeffPerRound
import PvsNP.StreamEnd

/-!
# D23：重编码搬运机 `reencodeTM` + 任意系数表总装

## 1. 缺口的精确形状

D22 的 `coeffTM`（`CoeffStream`）出口是

`cfH 2 (hread :: hw^c ++ W) rest`  —— 读头在流上，读到的 `c` 块记在**左带最左端**。

而 `addIn m c L`（`HornerPoly`）要的是

`cfH 0 (hz :: L) (hw^m ++ hx :: hw^c ++ [hz])`  —— 读头在 `hw^m` 块首，`hw^c` 在 `hx` 之后。

两者差三样东西：**状态**（`2` vs `0`）、**记号**（`hread` 留在左带）、
**位置**（`hw^c` 要落在右带 `hx` 之后，而左带上的原件因单带机不能删格，只能当记账留着）。

本文件造的就是这台机 `reencodeTM c`：照 `roundMove` 的引擎（右行→改写→吐 `c` 格→左行），
但**入口状态取 `2`**（直接接 `coeffTM` 的 accept 相），出口状态 `0`（`addU` 的起始相），
入口左带允许带 `hread :: hw^c` 记账（`roundMove` 的 `P'` 本来就是任意的，这里取
`P' = hread :: hw^c ++ W`）。

## 形状（钉死）

* 入口：`cfH 2 (hz :: (hread :: hw^c ++ W)) (hw^m ++ [hz])`
  （左带最右那格 `hz` = `mulU`/`roundMove` 惯例的「块尾空白」，本机吃掉它）；
* 出口：`cfH 0 (hz :: (hread :: hw^c ++ W)) (hw^m ++ hx :: hw^c ++ [hz])`
  —— 右带**逐字**是 `addIn m c` 的右带；左带只多一格 `hz`（被吃掉后又推回来的那格）。

步数 `reencSteps m c = 2*(m + c) + 4`（与 `roundMoveSteps` 同款：`m` 步右行 +
1 步写 `hx` + `c` 步吐块 + 1 步收尾 + `m + c + 1` 步左行 + 1 步回位）。

随后 `reencode_addU_run` 显式接 `AddU.addU_run`：`addIn` 形进去、`hw^{m+c}` 块出来。

## 2. 任意系数表总装

* `runFK_streamEnd`：`runFK`（D22，逐拍系数表）出口接 `streamEnd` 扫尾，带子逐字；
* `polyEvalArbitrary_run_out`：出口 acc 块 = `polyEval (cs.reverse ++ [a]) n`；
* `polyEvalArbitrary_run`：**从入口跑到自动 accept**（`halted`），步数显式
  `arbSteps n cs a = iterStepsFK n cs a + (accFK n cs a + n + 3)`。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`；未改任何已有 `.lean`。
-/

namespace PvsNP
namespace ReencodeD23

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn addIn)
open PvsNP.CoeffStream (hread)

set_option maxHeartbeats 1000000

theorem r_hz_ne_hx : hz ≠ hx := by decide

theorem r_hx_ne_hw : hx ≠ hw := by decide

/-! ## 1. 转移表与机器 -/

/-- 重编码搬运机的转移函数（`c` = 要吐出的系数块长度）。
状态：`2` 入口（右行过乘积块）、`10 .. 10+c-1` 吐块、`10+c` 收尾、
`11+c` 左行回位、`0` 出口（= `addU` 起始相）。 -/
def reencδ (c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 2 then
    (if g = hw then (2, hw, Dir.right)
     else if g = hz then (10, hx, Dir.right) else (0, g, Dir.stay))
  else if q < 10 then (0, g, Dir.stay)
  else if q < 10 + c then
    (if g = hz then (q + 1, hw, Dir.right) else (0, g, Dir.stay))
  else if q = 10 + c then
    (if g = hz then (11 + c, hz, Dir.left) else (0, g, Dir.stay))
  else if q = 11 + c then
    (if g = hw then (11 + c, hw, Dir.left)
     else if g = hx then (11 + c, hx, Dir.left)
     else if g = hread then (0, hread, Dir.right)
     else if g = hz then (0, hz, Dir.right) else (0, g, Dir.stay))
  else (0, g, Dir.stay)

/-- 重编码搬运机：`coeffTM` 出口（状态 `2`）→ `addIn` 右带（状态 `0`）。
`accept = 1`、`reject = 3`：本机不靠停机判定结束（跑满 `reencSteps` 即止），
`1/3` 与所有工作状态（`2`、`10..`、`11+c`、`0`）永不撞号，所以 `noHalt` 成立。 -/
def reencodeTM (c : ℕ) : TM ℕ ΓH where
  start := 2
  accept := 1
  reject := 3
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := reencδ c

/-! ## 2. 转移表 -/

theorem d2_hw (c : ℕ) : (reencodeTM c).δ 2 hw = (2, hw, Dir.right) := by
  simp [reencodeTM, reencδ]

theorem d2_hz (c : ℕ) : (reencodeTM c).δ 2 hz = (10, hx, Dir.right) := by
  simp [reencodeTM, reencδ, hz_ne_hw]

theorem d_emit (c q : ℕ) (h1 : 10 ≤ q) (h2 : q < 10 + c) :
    (reencodeTM c).δ q hz = (q + 1, hw, Dir.right) := by
  have h2' : q ≠ 2 := by omega
  have h10 : ¬ q < 10 := by omega
  simp [reencodeTM, reencδ, h2', h10, h2]

theorem d_fin (c : ℕ) : (reencodeTM c).δ (10 + c) hz = (11 + c, hz, Dir.left) := by
  have h2 : 10 + c ≠ 2 := by omega
  have h10 : ¬ 10 + c < 10 := by omega
  have hlt : ¬ 10 + c < 10 + c := by omega
  simp [reencodeTM, reencδ, h2, h10, hlt]

theorem d_walk_hw (c : ℕ) : (reencodeTM c).δ (11 + c) hw = (11 + c, hw, Dir.left) := by
  have h2 : 11 + c ≠ 2 := by omega
  have h10 : ¬ 11 + c < 10 := by omega
  have hlt : ¬ 11 + c < 10 + c := by omega
  have hne : 11 + c ≠ 10 + c := by omega
  simp [reencodeTM, reencδ, h2, h10, hlt, hne]

theorem d_walk_hx (c : ℕ) : (reencodeTM c).δ (11 + c) hx = (11 + c, hx, Dir.left) := by
  have h2 : 11 + c ≠ 2 := by omega
  have h10 : ¬ 11 + c < 10 := by omega
  have hlt : ¬ 11 + c < 10 + c := by omega
  have hne : 11 + c ≠ 10 + c := by omega
  simp [reencodeTM, reencδ, h2, h10, hlt, hne, r_hx_ne_hw]

theorem d_walk_hread (c : ℕ) :
    (reencodeTM c).δ (11 + c) hread = (0, hread, Dir.right) := by
  have h2 : 11 + c ≠ 2 := by omega
  have h10 : ¬ 11 + c < 10 := by omega
  have hlt : ¬ 11 + c < 10 + c := by omega
  have hne : 11 + c ≠ 10 + c := by omega
  have h1 : hread ≠ hw := by decide
  have h2' : hread ≠ hx := by decide
  have h3 : hread ≠ hz := by decide
  simp [reencodeTM, reencδ, h2, h10, hlt, hne, h1, h2', h3]

theorem d_walk_hz (c : ℕ) : (reencodeTM c).δ (11 + c) hz = (0, hz, Dir.right) := by
  have h2 : 11 + c ≠ 2 := by omega
  have h10 : ¬ 11 + c < 10 := by omega
  have hlt : ¬ 11 + c < 10 + c := by omega
  have hne : 11 + c ≠ 10 + c := by omega
  have h4 : hz ≠ hread := by decide
  simp [reencodeTM, reencδ, h2, h10, hlt, hne, hz_ne_hw, r_hz_ne_hx, h4]

/-! ## 3. 单步骨架 -/

theorem step_cfH (c q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 3)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (reencodeTM c).step (cfH q L (g :: R)) =
      (let r := (reencodeTM c).δ q g; (reencodeTM c).move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ (reencodeTM c).halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem run_one (c : ℕ) (x : Cfg ℕ ΓH) : (reencodeTM c).run 1 x = (reencodeTM c).step x := rfl

theorem step_left (c q q' : ℕ) (a a' : ΓH) (hq : q ≠ 1) (hq' : q ≠ 3)
    (hd : (reencodeTM c).δ q a = (q', a', Dir.left)) (b : ΓH) (L R : List ΓH) :
    (reencodeTM c).step (cfH q (b :: L) (a :: R)) = cfH q' L (b :: a' :: R) := by
  have h : (reencodeTM c).step (cfH q (b :: L) (a :: R))
      = (let r := (reencodeTM c).δ q a; (reencodeTM c).move r.1 (b :: L) r.2.1 R r.2.2) :=
    step_cfH c q hq hq' (b :: L) a R
  rw [h, hd]; simp [TM.move, cfH]

theorem step_right (c q q' : ℕ) (a a' : ΓH) (hq : q ≠ 1) (hq' : q ≠ 3)
    (hd : (reencodeTM c).δ q a = (q', a', Dir.right)) (L R : List ΓH) :
    (reencodeTM c).step (cfH q L (a :: R)) = cfH q' (a' :: L) R := by
  cases R with
  | nil =>
    have h : (reencodeTM c).step (cfH q L (a :: ([] : List ΓH)))
        = (let r := (reencodeTM c).δ q a; (reencodeTM c).move r.1 L r.2.1 [] r.2.2) :=
      step_cfH c q hq hq' L a []
    rw [h, hd]; simp [TM.move, cfH, reencodeTM]
  | cons b R' =>
    have h : (reencodeTM c).step (cfH q L (a :: (b :: R')))
        = (let r := (reencodeTM c).δ q a; (reencodeTM c).move r.1 L r.2.1 (b :: R') r.2.2) :=
      step_cfH c q hq hq' L a (b :: R')
    rw [h, hd]; simp [TM.move, cfH]

/-- 左移一格（读头在空白 `hz`、右带为空）。 -/
theorem step_left_hz_nil (c q q' : ℕ) (hq : q ≠ 1) (hq' : q ≠ 3)
    (hd : (reencodeTM c).δ q hz = (q', hz, Dir.left)) (b : ΓH) (L : List ΓH) :
    (reencodeTM c).step (cfH q (b :: L) ([] : List ΓH))
      = cfH q' L (b :: hz :: []) := by
  show (reencodeTM c).step (cfH q (b :: L) ([hz] : List ΓH))
    = cfH q' L (b :: hz :: [])
  rw [step_left c q q' hz hz hq hq' hd b L []]

/-! ## 4. 走路引理 -/

/-- 右行走过 `x^n`，停在后面那一格（状态不变）。 -/
theorem walkR_rep (c q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 3) (x : ΓH)
    (hdx : (reencodeTM c).δ q x = (q, x, Dir.right)) :
    ∀ (n : ℕ) (L R : List ΓH),
      (reencodeTM c).run n (cfH q L (List.replicate n x ++ R))
        = cfH q (List.replicate n x ++ L) R
  | 0, L, R => by simp [TM.run]
  | (n+1), L, R => by
    rw [List.replicate_succ]
    show (reencodeTM c).run n
        ((reencodeTM c).step (cfH q L (x :: (List.replicate n x ++ R))))
      = cfH q (List.replicate (n+1) x ++ L) R
    rw [step_right c q q x x hq hq' hdx L (List.replicate n x ++ R)]
    rw [walkR_rep c q hq hq' x hdx n (x :: L) R, MulU.rep_cons_eq]

/-- 左行走过 `k` 个 `hw`（每次写回自己、左移），读头最后落在 `hw` 上。 -/
theorem walkL_hw (c : ℕ) (L' : List ΓH) (k : ℕ) (R : List ΓH) :
    (reencodeTM c).run k (cfH (11 + c) (List.replicate k hw ++ L') (hw :: R))
      = cfH (11 + c) L' (List.replicate k hw ++ hw :: R) := by
  induction k generalizing R with
  | zero => simp [TM.run]
  | succ k ih =>
    rw [List.replicate_succ]
    show (reencodeTM c).run k
        ((reencodeTM c).step (cfH (11+c) (hw :: (List.replicate k hw ++ L')) (hw :: R)))
      = cfH (11 + c) L' (List.replicate (k+1) hw ++ hw :: R)
    rw [step_left c (11+c) (11+c) hw hw (by omega) (by omega) (d_walk_hw c)
        hw (List.replicate k hw ++ L') R]
    rw [ih (hw :: R), MulU.rep_cons_eq]

/-! ## 5. 四个相 -/

/-- 相 A+B：从状态 `2` 右行过乘积块 `hw^m` + 把块尾空白改写成 `hx`，共 `m + 1` 步。 -/
theorem scan_phase (c m : ℕ) (P' : List ΓH) :
    (reencodeTM c).run (m + 1) (cfH 2 (hread :: P') (List.replicate m hw ++ [hz]))
      = cfH 10 (hx :: (List.replicate m hw ++ hread :: P')) [] := by
  rw [TM.run_add (m := m)]
  rw [walkR_rep c 2 (by omega) (by omega) hw (d2_hw c) m (hread :: P') [hz]]
  rw [run_one, step_right c 2 10 hz hx (by omega) (by omega) (d2_hz c)
        (List.replicate m hw ++ hread :: P') []]

/-- 相 C：在片尾吐 `c` 格 `hw`，共 `c` 步（状态 `10 ↦ 10+c`）。 -/
theorem emit_gen (c : ℕ) : ∀ (k i : ℕ) (L : List ΓH), 10 ≤ i → i + k = 10 + c →
    (reencodeTM c).run k (cfH i L [])
      = cfH (10 + c) (List.replicate k hw ++ L) [] := by
  intro k
  induction k with
  | zero =>
    intro i L _ hik
    rw [show i = 10 + c from by omega]
    simp [TM.run]
  | succ k ih =>
    intro i L hi hik
    have hlt : i < 10 + c := by omega
    have h0 : i ≠ 1 := by omega
    have h3 : i ≠ 3 := by omega
    have hb : cfH i L ([] : List ΓH) = cfH i L ([hz] : List ΓH) := rfl
    show (reencodeTM c).run k ((reencodeTM c).step (cfH i L []))
      = cfH (10 + c) (List.replicate (k+1) hw ++ L) []
    rw [hb]
    rw [step_right c i (i+1) hz hw h0 h3 (d_emit c i hi hlt) L []]
    rw [ih (i+1) (hw :: L) (by omega) (by omega), MulU.rep_cons_eq]

theorem emit_run (c : ℕ) (L : List ΓH) :
    (reencodeTM c).run c (cfH 10 L [])
      = cfH (10 + c) (List.replicate c hw ++ L) [] :=
  emit_gen c c 10 L (by omega) (by omega)

/-- 相 D（`c ≥ 1`）：从片尾空白左行回到 `hx` 之前，共 `c + 1` 步。 -/
theorem approach_pos (c : ℕ) (hc : 1 ≤ c) (m : ℕ) (P' : List ΓH) :
    (reencodeTM c).run (c + 1)
      (cfH (10 + c)
        (List.replicate c hw ++ (hx :: (List.replicate m hw ++ hread :: P'))) [])
      = cfH (11 + c) (List.replicate m hw ++ hread :: P')
          (hx :: (List.replicate c hw ++ [hz])) := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  rw [show List.replicate (c'+1) hw ++ (hx :: (List.replicate m hw ++ hread :: P'))
        = hw :: (List.replicate c' hw ++ (hx :: (List.replicate m hw ++ hread :: P'))) from by
      rw [List.replicate_succ, List.cons_append]]
  rw [show c' + 1 + 1 = 1 + (c' + 1) from by omega, TM.run_add (m := 1), run_one]
  rw [step_left_hz_nil (c'+1) (10 + (c'+1)) (11 + (c'+1)) (by omega) (by omega)
        (d_fin (c'+1)) hw (List.replicate c' hw ++ (hx :: (List.replicate m hw ++ hread :: P')))]
  rw [TM.run_add (m := c')]
  rw [walkL_hw (c'+1) (hx :: (List.replicate m hw ++ hread :: P')) c' [hz]]
  rw [MulU.rep_cons_eq c' hw [hz], List.replicate_succ, List.cons_append]
  rw [run_one]
  rw [step_left (c'+1) (11 + (c'+1)) (11 + (c'+1)) hw hw (by omega) (by omega) (d_walk_hw (c'+1))
        hx (List.replicate m hw ++ hread :: P') (List.replicate c' hw ++ [hz])]

/-- 相 D（`c = 0`）：已在片尾空白，一步左移落到 `hx`。 -/
theorem approach_zero (m : ℕ) (P' : List ΓH) :
    (reencodeTM 0).run 1 (cfH 10 (hx :: (List.replicate m hw ++ hread :: P')) [])
      = cfH 11 (List.replicate m hw ++ hread :: P') (hx :: [hz]) := by
  rw [run_one,
      step_left_hz_nil 0 10 11 (by omega) (by omega) (d_fin 0)
        hx (List.replicate m hw ++ hread :: P')]

/-- 相 E：从 `hx` 处左行跨过 `hw^m`、踩到块首左邻 `hz`，再右移回位（状态 `0`）。 -/
theorem back_hx_hz (c m : ℕ) (P' : List ΓH) (R : List ΓH) :
    (reencodeTM c).run (m + 2)
      (cfH (11 + c) (List.replicate m hw ++ hread :: P') (hx :: R))
      = cfH 0 (hread :: P') (List.replicate m hw ++ hx :: R) := by
  induction m generalizing R with
  | zero =>
    show (reencodeTM c).run 2 (cfH (11 + c) (hread :: P') (hx :: R))
      = cfH 0 (hread :: P') (hx :: R)
    rw [show 2 = 1 + 1 from rfl, TM.run_add (m := 1), run_one, run_one]
    rw [step_left c (11+c) (11+c) hx hx (by omega) (by omega) (d_walk_hx c) hread P' R]
    rw [step_right c (11+c) 0 hread hread (by omega) (by omega) (d_walk_hread c) P' (hx :: R)]
  | succ k ih =>
    show (reencodeTM c).run (k + 1 + 2)
        (cfH (11 + c) (hw :: (List.replicate k hw ++ hread :: P')) (hx :: R))
      = cfH 0 (hread :: P') (List.replicate (k+1) hw ++ hx :: R)
    rw [show k + 1 + 2 = 1 + (k + 2) from by omega, TM.run_add (m := 1), run_one]
    rw [step_left c (11+c) (11+c) hx hx (by omega) (by omega) (d_walk_hx c)
          hw (List.replicate k hw ++ hread :: P') R]
    rw [TM.run_add (m := k), walkL_hw c (hread :: P') k (hx :: R)]
    rw [MulU.rep_cons_eq k hw (hx :: R), List.replicate_succ, List.cons_append]
    rw [show 2 = 1 + 1 from rfl, TM.run_add (m := 1), run_one, run_one]
    rw [step_left c (11+c) (11+c) hw hw (by omega) (by omega) (d_walk_hw c)
          hread P' (List.replicate k hw ++ hx :: R)]
    rw [step_right c (11+c) 0 hread hread (by omega) (by omega) (d_walk_hread c)
          P' (hw :: (List.replicate k hw ++ hx :: R))]

/-! ## 6. 主定理 `reencode_run` -/

/-- 总步数（线性）：`2*(m + c) + 4`。 -/
def reencSteps (m c : ℕ) : ℕ := 2 * (m + c) + 4

/-- **`reencode_run`**：`coeffTM` 出口形 → `addIn` 右带形，线性步数。
前提只有入口形（`P' = hread :: hw^c ++ W` 是任意左带，与 `roundMove` 的 `P'` 同口径）。 -/
theorem reencode_run (m c : ℕ) (P' : List ΓH) :
    (reencodeTM c).run (reencSteps m c)
        (cfH 2 (hread :: P') (List.replicate m hw ++ [hz]))
      = cfH 0 (hread :: P')
          (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))) := by
  rcases Nat.eq_zero_or_pos c with hc0 | hc
  · subst hc0
    have h1 : (reencodeTM 0).run (m + 1)
        (cfH 2 (hread :: P') (List.replicate m hw ++ [hz]))
        = cfH 10 (hx :: (List.replicate m hw ++ hread :: P')) [] := scan_phase 0 m P'
    have h2 : (reencodeTM 0).run 1
        (cfH 10 (hx :: (List.replicate m hw ++ hread :: P')) [])
        = cfH 11 (List.replicate m hw ++ hread :: P') (hx :: [hz]) := approach_zero m P'
    have h3 : (reencodeTM 0).run (m + 2)
        (cfH 11 (List.replicate m hw ++ hread :: P') (hx :: [hz]))
        = cfH 0 (hread :: P') (List.replicate m hw ++ hx :: [hz]) :=
      back_hx_hz 0 m P' [hz]
    rw [show reencSteps m 0 = (m + 1) + (1 + (m + 2)) from by
          unfold reencSteps; omega]
    rw [TM.run_add (m := m + 1), h1]
    rw [TM.run_add (m := 1), h2]
    rw [h3]
    rfl
  · have h1 : (reencodeTM c).run (m + 1)
        (cfH 2 (hread :: P') (List.replicate m hw ++ [hz]))
        = cfH 10 (hx :: (List.replicate m hw ++ hread :: P')) [] := scan_phase c m P'
    have h2 : (reencodeTM c).run c
        (cfH 10 (hx :: (List.replicate m hw ++ hread :: P')) [])
        = cfH (10 + c)
            (List.replicate c hw ++ (hx :: (List.replicate m hw ++ hread :: P'))) [] :=
      emit_run c (hx :: (List.replicate m hw ++ hread :: P'))
    have h3 : (reencodeTM c).run (c + 1)
        (cfH (10 + c)
          (List.replicate c hw ++ (hx :: (List.replicate m hw ++ hread :: P'))) [])
        = cfH (11 + c) (List.replicate m hw ++ hread :: P')
            (hx :: (List.replicate c hw ++ [hz])) := approach_pos c hc m P'
    have h4 : (reencodeTM c).run (m + 2)
        (cfH (11 + c) (List.replicate m hw ++ hread :: P')
          (hx :: (List.replicate c hw ++ [hz])))
        = cfH 0 (hread :: P') (List.replicate m hw ++ hx :: (List.replicate c hw ++ [hz])) :=
      back_hx_hz c m P' (List.replicate c hw ++ [hz])
    rw [show reencSteps m c = (m + 1) + (c + (c + 1 + (m + 2))) from by
          unfold reencSteps; omega]
    rw [TM.run_add (m := m + 1), h1]
    rw [TM.run_add (m := c), h2]
    rw [TM.run_add (m := c + 1), h3]
    rw [h4]

/-- **`reencode_run_coeff`**（接口版）：`coeffTM` 的出口形（状态 `2`、
左带 `hread :: hw^c ++ W`）经本机变成 `addIn m c` 的右带形。
左侧多出的 `hz` 就是本机吃掉又推回的那格（与 `roundOut`/`addIn` 的「多一格空白」同款）。 -/
theorem reencode_run_coeff (m c : ℕ) (W : List ΓH) :
    (reencodeTM c).run (reencSteps m c)
        (cfH 2 (hread :: (List.replicate c hw ++ W)) (List.replicate m hw ++ [hz]))
      = cfH 0 (hread :: (List.replicate c hw ++ W))
          (List.replicate m hw ++ hx :: (List.replicate c hw ++ [hz])) :=
  reencode_run m c (List.replicate c hw ++ W)

/-- **`reencode_addU_run`**（接 `addU`）：`addIn` 右带形直接喂 `AddU.addU`，
`addSteps m c` 步后交出 `hw^{m+c}` 块。 -/
theorem reencode_addU_run (m c : ℕ) (W : List ΓH) :
    AddU.addU.run (AddU.addSteps m c)
        ((reencodeTM c).run (reencSteps m c)
          (cfH 2 (hread :: (List.replicate c hw ++ W)) (List.replicate m hw ++ [hz])))
      = cfH 9 (hz :: hread :: (List.replicate c hw ++ W))
          (List.replicate (m + c) hw ++ [hz]) := by
  rw [reencode_run_coeff]
  exact AddU.addU_run m c (hread :: (List.replicate c hw ++ W))

/-! ## 7. 不停机 -/

theorem cfH_state (q : ℕ) (L : List ΓH) (r : List ΓH) : (cfH q L r).state = q := by
  cases r with
  | nil => rfl
  | cons a r' => rfl

/-- 状态不是 accept（`1`）/reject（`3`）的配置都不 halted。 -/
theorem not_halted_cfH (c q : ℕ) (L : List ΓH) (r : List ΓH) (h1 : q ≠ 1) (h2 : q ≠ 3) :
    ¬ (reencodeTM c).halted (cfH q L r) := by
  have ha : (reencodeTM c).accept = 1 := rfl
  have hb : (reencodeTM c).reject = 3 := rfl
  simp only [TM.halted, cfH_state, ha, hb]
  omega

/-- 分相边界与起点都不 halted（状态 `2`、`10`、`11+c`、`0` 都 ∉ `{1,3}`）。 -/
theorem reencode_noHalt (m c : ℕ) (P' : List ΓH) :
    ¬ (reencodeTM c).halted (cfH 2 (hread :: P') (List.replicate m hw ++ [hz]))
    ∧ ¬ (reencodeTM c).halted (cfH 10 (hx :: (List.replicate m hw ++ hread :: P')) [])
    ∧ ¬ (reencodeTM c).halted
        (cfH (11 + c) (List.replicate m hw ++ hread :: P')
          (hx :: (List.replicate c hw ++ [hz]))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_halted_cfH c 2 _ _ (by omega) (by omega)
  · exact not_halted_cfH c 10 _ _ (by omega) (by omega)
  · exact not_halted_cfH c (11 + c) _ _ (by omega) (by omega)

/-! ## 8. `decide` 小例（真跑） -/

example : (reencodeTM 2).run (reencSteps 1 2)
    (cfH 2 [hread, hw, hw] [hw, hz])
  = cfH 0 [hread, hw, hw] [hw, hx, hw, hw, hz] := by decide

example : (reencodeTM 0).run (reencSteps 2 0)
    (cfH 2 [hread] [hw, hw, hz])
  = cfH 0 [hread] [hw, hw, hx, hz] := by decide

example : (reencodeTM 1).run (reencSteps 0 1)
    (cfH 2 [hread, hw] [hz])
  = cfH 0 [hread, hw] [hx, hw, hz] := by decide

/-! ## 9. 任意系数表总装 -/

open PvsNP.CoeffPerRound

/-- 总装配的总步数：`K` 拍（D22 名义步）+ `streamEnd` 扫尾 `accFK + n + 3`。 -/
def arbSteps (n : ℕ) (cs : List ℕ) (a : ℕ) : ℕ :=
  iterStepsFK n cs a + (accFK n cs a + n + 3)

theorem arbSteps_eq (n : ℕ) (cs : List ℕ) (a : ℕ) :
    arbSteps n cs a = iterStepsFK n cs a + (accFK n cs a + n + 3) := rfl

/-- **`runFK_streamEnd`**：`runFK` 的出口（`roundIn` 形，左带 `hzPrefixFK ++ L`）
直接喂 `streamEnd` 单空白扫尾：`accFK + n + 3` 步后读头停在最后一块后的空白上。
出口带子逐字（含左带上所有扫过的格）。 -/
theorem runFK_streamEnd (n : ℕ) (cs : List ℕ) (a : ℕ) (L : List ΓH) :
    PvsNP.StreamEnd.streamEnd.run (accFK n cs a + n + 3)
        (runFK n cs a (roundIn a n L))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate (accFK n cs a) hw
              ++ (hzPrefixFK n cs a ++ L))))) [] := by
  rw [runFK_run]
  exact PvsNP.TEntryD21.streamEnd_run_single (accFK n cs a) n
    (hzPrefixFK n cs a ++ L)

/-- **`polyEvalArbitrary_run_out`**（交卷式带子）：出口 acc 块
= `polyEval (cs.reverse ++ [a]) n`（D22 的 `runFK_polyEval` 接 `streamEnd`）。 -/
theorem polyEvalArbitrary_run_out (n : ℕ) (cs : List ℕ) (a : ℕ) (L : List ΓH) :
    PvsNP.StreamEnd.streamEnd.run
        (PvsNP.EvalPolyTM.polyEval (cs.reverse ++ [a]) n + n + 3)
        (runFK n cs a (roundIn a n L))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate
              (PvsNP.EvalPolyTM.polyEval (cs.reverse ++ [a]) n) hw
              ++ (hzPrefixFK n cs a ++ L))))) [] := by
  rw [runFK_polyEval]
  exact PvsNP.TEntryD21.streamEnd_run_single
    (PvsNP.EvalPolyTM.polyEval (cs.reverse ++ [a]) n) n (hzPrefixFK n cs a ++ L)

/-- **`polyEvalArbitrary_run`**（总装，自动 accept）：任意系数表 `cs` 从入口
`roundIn a n L` 一路跑到**自动判停**。步数 `arbSteps n cs a`，显式。 -/
theorem polyEvalArbitrary_run (n : ℕ) (cs : List ℕ) (a : ℕ) (L : List ΓH) :
    PvsNP.StreamEnd.streamEnd.halted
      (PvsNP.StreamEnd.streamEnd.run (accFK n cs a + n + 3)
        (runFK n cs a (roundIn a n L))) := by
  rw [runFK_run]
  exact PvsNP.TEntryD21.streamEnd_accepts_roundIn (accFK n cs a) n
    (hzPrefixFK n cs a ++ L)

#print axioms reencode_run
#print axioms reencode_addU_run
#print axioms polyEvalArbitrary_run
#print axioms polyEvalArbitrary_run_out

end ReencodeD23
end PvsNP
