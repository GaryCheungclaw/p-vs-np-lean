import PvsNP.InitBridgeWire
import PvsNP.RoundMove

/-!
# D48：系数路线搬运机 `ferryTM`（D22 老账的「最后一台机」）

## 1. 缺口的精确形状（D22 §「还剩什么」1、D41 §6③）

入口桥 + 首块取数（`InitBridgeWire.entryWire_run`）的出口是

`cfH 2 (hread :: hw^a ++ L) (o^n ++ [hz])`

——读头在流首块前，读到的系数块 `hw^a` 与 `hread` 记账都压在**左带**，
下一拍 `iterStep` / `roundIn` 要的却是

`roundIn a n L = cfH 0 L (hw^a ++ hx :: hw^n ++ [hz])`。

差三样：**状态**（`2` → `0`）、**记账**（`hread` 要变成 `hx` 分隔符）、
**记号**（流块 `o^n` 要重发成模板 `hw^n`）。这三样**都是原地改写**：
单带上从左到右恰好是 `hw^a | hread | o^n | hz`，
把 `hread` 改写 `hx`、`o ↦ hw` 就完成，**不需要移位、不需要搬符号**。

## 2. 机器与形状

`ferryTM a`（`a` 只用来决定 `a = 0` 时左行停在哪儿）：

* `2`：左移一格（`hread` 以外都左移），撞 `hread` ↦ 写 `hx`、右移、转 `3`；
* `3`：右扫流块 `o ↦ hw`，撞 `hz` 转 `4` 左移；
* `4`：左行过重发的 `hw`，撞 `hx`：`a = 0` 时停在 `hx`（转 `0`、不动），否则左移转 `0`；
* `0`：左行过系数块 `hw^a`。

出口 `roundIn a n L`。步数 `ferrySteps a n`：
`a = 0` 时 `2n+4`，`a ≥ 1` 时 `2n+a+3`（线性，与流长无关）。

## 3. 接上 `addIn`（D22 条目 4：差在哪、最省补法）

`addIn a n c L` 要的右带是 `hw^{a*n} ++ hx :: hw^c ++ [hz]`，其中 `hw^{a*n}`
是**乘积**块——一台「搬运机」不可能顺手算乘法（那是 `mulU` 的活）。
所以最省的接法是三段串（全部已证）：

```
entryWire 出口 ──ferryTM──▸ roundIn a n L ──mulU──▸ mulOut a n L ──roundMove c──▸ addIn a n c L
```

`ferry_to_addIn` 显式给出这条三元复合，逐字落到 `addIn` 入口。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`；未改任何已有 `.lean`。
-/

namespace PvsNP
namespace FerryCoef

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn addIn mulOut)
open PvsNP.CoeffStream (hread)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1000000


/-! ## 0. 列表簿记（全 `hw` 块：次序可挪） -/

/-- `hw^k ++ (hw :: X) = hw^{k+1} ++ X`。 -/
theorem rep_append_cons (k : ℕ) (g : ΓH) (X : List ΓH) :
    List.replicate k g ++ (g :: X) = List.replicate (k + 1) g ++ X := by
  induction k with
  | zero => rfl
  | succ j ih =>
      rw [List.replicate_succ (n := j), List.cons_append, ih]
      rw [List.replicate_succ (n := j + 1), List.cons_append]

/-- `hw^k ++ (hw :: Y) = hw :: (hw^k ++ Y)`。 -/
theorem rep_cons_shift (k : ℕ) (g : ΓH) (Y : List ΓH) :
    List.replicate k g ++ (g :: Y) = g :: (List.replicate k g ++ Y) := by
  induction k with
  | zero => rfl
  | succ j ih =>
      rw [List.replicate_succ (n := j), List.cons_append, ih]
      rfl

/-! ## 1. 转移表与机器 -/

/-- `ferryTM` 的转移函数。状态 `2` 入口、`3` 右扫重发、`4` 左行过重发块、
`0` 左行过系数块；`accept = 1`、`reject = 5` 永不进入。 -/
def ferryδ (a : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 2 then
    (if g = hread then (3, hx, Dir.right) else (2, g, Dir.left))
  else if q = 3 then
    (if g = ho then (3, hw, Dir.right)
     else if g = hz then (4, hz, Dir.left)
     else (0, g, Dir.stay))
  else if q = 4 then
    (if g = hw then (4, hw, Dir.left)
     else if g = hx then (if a = 0 then (0, hx, Dir.stay) else (0, hx, Dir.left))
     else (0, g, Dir.stay))
  else if q = 0 then
    (if g = hw then (0, hw, Dir.left) else (0, g, Dir.stay))
  else (4, g, Dir.stay)

/-- 系数路线搬运机：接 `coeffTM`/`entryWire` 的出口（状态 `2`），交 `roundIn`（状态 `0`）。 -/
def ferryTM (a : ℕ) : TM ℕ ΓH where
  start := 2
  accept := 1
  reject := 5
  blank := hz
  inp := inpB
  δ := ferryδ a

/-- 步数：`a = 0` 时 `2n+4`；`a ≥ 1` 时 `2n+a+3`。 -/
def ferrySteps (a n : ℕ) : ℕ :=
  match a with
  | 0 => 2 * n + 4
  | (k + 1) => 2 * n + (k + 1) + 3

theorem ferrySteps_zero (n : ℕ) : ferrySteps 0 n = 2 * n + 4 := rfl

theorem ferrySteps_succ (k n : ℕ) : ferrySteps (k + 1) n = 2 * n + (k + 1) + 3 := rfl

/-! ## 2. 不误停 -/

/-- 工作状态（`0,2,3,4`）都不是停机状态。 -/
theorem ferry_not_halted (a q : ℕ) (h1 : q ≠ 1) (h5 : q ≠ 5) (L : List ΓH) (x : ΓH)
    (R : List ΓH) :
    ¬ (ferryTM a).halted (⟨q, L, x, R⟩ : Cfg ℕ ΓH) := by
  show ¬ (q = 1 ∨ q = 5)
  omega

/-! ## 3. 转移表（逐状态） -/

theorem d2_hread (a : ℕ) : ferryδ a 2 hread = (3, hx, Dir.right) := by
  simp [ferryδ]

theorem d2_left (a : ℕ) (g : ΓH) (hg : ¬ g = hread) :
    ferryδ a 2 g = (2, g, Dir.left) := by
  simp [ferryδ, hg]

theorem d3_ho (a : ℕ) : ferryδ a 3 ho = (3, hw, Dir.right) := by
  simp [ferryδ]

theorem d3_hz (a : ℕ) : ferryδ a 3 hz = (4, hz, Dir.left) := by
  simp [ferryδ]

theorem d4_hw (a : ℕ) : ferryδ a 4 hw = (4, hw, Dir.left) := by
  simp [ferryδ]

theorem d4_hx_zero : ferryδ 0 4 hx = (0, hx, Dir.stay) := by
  have h1 : ¬ hx = hw := by decide
  simp [ferryδ, h1]

theorem d4_hx_pos (k : ℕ) : ferryδ (k + 1) 4 hx = (0, hx, Dir.left) := by
  have h : ¬ (k + 1 = 0) := by omega
  have h1 : ¬ hx = hw := by decide
  simp [ferryδ, h, h1]

theorem d0_hw (a : ℕ) : ferryδ a 0 hw = (0, hw, Dir.left) := by
  simp [ferryδ]

/-! ## 4. 单步形态 -/

theorem step_go (a q q' : ℕ) (h1 : q ≠ 1) (h5 : q ≠ 5) (x x' : ΓH) (d : Dir)
    (L R : List ΓH) (hδ : ferryδ a q x = (q', x', d)) :
    (ferryTM a).step (⟨q, L, x, R⟩ : Cfg ℕ ΓH)
      = TM.move (M := ferryTM a) q' L x' R d := by
  have h : ¬ (ferryTM a).halted (⟨q, L, x, R⟩ : Cfg ℕ ΓH) :=
    ferry_not_halted a q h1 h5 L x R
  unfold TM.step
  rw [if_neg h]
  show TM.move (M := ferryTM a) (ferryδ a q x).1 L (ferryδ a q x).2.1 R (ferryδ a q x).2.2
      = TM.move (M := ferryTM a) q' L x' R d
  rw [hδ]

/-- 右移一步（右带任意形态）。 -/
theorem step_R_any (a q q' : ℕ) (h1 : q ≠ 1) (h5 : q ≠ 5) (x x' : ΓH) (L : List ΓH)
    (R : List ΓH) (hδ : ferryδ a q x = (q', x', Dir.right)) :
    (ferryTM a).step (⟨q, L, x, R⟩ : Cfg ℕ ΓH) = cfH q' (x' :: L) R := by
  rw [step_go a q q' h1 h5 x x' Dir.right L R hδ]
  cases R with
  | nil => simp [TM.move, cfH, ferryTM]
  | cons b r => simp [TM.move, cfH]

theorem step_L (a q q' : ℕ) (h1 : q ≠ 1) (h5 : q ≠ 5) (x x' : ΓH) (b : ΓH) (L : List ΓH)
    (R : List ΓH) (hδ : ferryδ a q x = (q', x', Dir.left)) :
    (ferryTM a).step (⟨q, b :: L, x, R⟩ : Cfg ℕ ΓH) = ⟨q', L, b, x' :: R⟩ := by
  rw [step_go a q q' h1 h5 x x' Dir.left (b :: L) R hδ]
  simp [TM.move]

theorem step_S (a q q' : ℕ) (h1 : q ≠ 1) (h5 : q ≠ 5) (x x' : ΓH) (L R : List ΓH)
    (hδ : ferryδ a q x = (q', x', Dir.stay)) :
    (ferryTM a).step (⟨q, L, x, R⟩ : Cfg ℕ ΓH) = ⟨q', L, x', R⟩ := by
  rw [step_go a q q' h1 h5 x x' Dir.stay L R hδ]
  rfl

/-! ## 5. 相位引理 -/

/-- 相位一（1 步）：左移一格，把 `hread` 记账搬到读头下。 -/
theorem run_entry (a n : ℕ) (L : List ΓH) :
    (ferryTM a).run 1
        (cfH 2 (hread :: List.replicate a hw ++ L) (List.replicate n ho ++ [hz]))
      = cfH 2 (List.replicate a hw ++ L) (hread :: (List.replicate n ho ++ [hz])) := by
  cases n with
  | zero =>
      show (ferryTM a).step
          (cfH 2 (hread :: List.replicate a hw ++ L) [hz])
        = cfH 2 (List.replicate a hw ++ L) (hread :: [hz])
      exact step_L a 2 2 (by decide) (by decide) hz hz hread (List.replicate a hw ++ L) []
        (d2_left a hz (by decide))
  | succ k =>
      show (ferryTM a).step
          (cfH 2 (hread :: List.replicate a hw ++ L)
            (ho :: (List.replicate k ho ++ [hz])))
        = cfH 2 (List.replicate a hw ++ L) (hread :: (ho :: (List.replicate k ho ++ [hz])))
      exact step_L a 2 2 (by decide) (by decide) ho ho hread (List.replicate a hw ++ L)
        (List.replicate k ho ++ [hz]) (d2_left a ho (by decide))

/-- 相位二（1 步）：`hread ↦ hx`，读头右移回流块首。 -/
theorem run_hx (a : ℕ) (A R : List ΓH) :
    (ferryTM a).run 1 (cfH 2 A (hread :: R)) = cfH 3 (hx :: A) R := by
  show (ferryTM a).step (cfH 2 A (hread :: R)) = cfH 3 (hx :: A) R
  exact step_R_any a 2 3 (by decide) (by decide) hread hx A R (d2_hread a)

/-- 相位三（`n` 步）：右扫流块 `o ↦ hw`。 -/
theorem run_conv (a : ℕ) (A : List ΓH) (n : ℕ) :
    (ferryTM a).run n (cfH 3 A (List.replicate n ho ++ [hz]))
      = cfH 3 (List.replicate n hw ++ A) [] := by
  induction n generalizing A with
  | zero => rfl
  | succ k ih =>
      rw [show (ferryTM a).run (k + 1) (cfH 3 A (List.replicate (k + 1) ho ++ [hz]))
          = (ferryTM a).run k ((ferryTM a).step
            (cfH 3 A (List.replicate (k + 1) ho ++ [hz]))) from rfl]
      rw [show (ferryTM a).step (cfH 3 A (List.replicate (k + 1) ho ++ [hz]))
          = cfH 3 (hw :: A) (List.replicate k ho ++ [hz]) from
        step_R_any a 3 3 (by decide) (by decide) ho hw A (List.replicate k ho ++ [hz])
          (d3_ho a)]
      rw [ih (hw :: A), rep_append_cons k hw A]

/-- 左行过 `hw` 块（状态 `q` 自身不动）：`j` 步把 `hw^j` 从左带搬回右带。 -/
theorem walk_hw (a q : ℕ) (h1 : q ≠ 1) (h5 : q ≠ 5)
    (hδ : ferryδ a q hw = (q, hw, Dir.left)) (j : ℕ) (X T : List ΓH) :
    (ferryTM a).run j (cfH q (List.replicate j hw ++ X) (hw :: T))
      = cfH q X (List.replicate j hw ++ (hw :: T)) := by
  induction j generalizing X T with
  | zero => rfl
  | succ k ih =>
      rw [show (ferryTM a).run (k + 1) (cfH q (List.replicate (k + 1) hw ++ X) (hw :: T))
          = (ferryTM a).run k ((ferryTM a).step
            (cfH q (List.replicate (k + 1) hw ++ X) (hw :: T))) from rfl]
      rw [show (ferryTM a).step (cfH q (List.replicate (k + 1) hw ++ X) (hw :: T))
          = cfH q (List.replicate k hw ++ X) (hw :: (hw :: T)) from
        step_L a q q h1 h5 hw hw hw (List.replicate k hw ++ X) T hδ]
      rw [ih X (hw :: T), ← rep_append_cons k hw (hw :: T)]

/-- 相位四之一：`hz` 处转身（1 步）。 -/
theorem run_turn (a : ℕ) (b : ΓH) (A' : List ΓH) :
    (ferryTM a).run 1 (cfH 3 (b :: A') []) = cfH 4 A' (b :: [hz]) :=
  step_L a 3 4 (by decide) (by decide) hz hz b A' [] (d3_hz a)

/-- 相位四之二：状态 `4` 在 `hw` 上左移一格。 -/
theorem run_d4hw (a : ℕ) (b : ΓH) (A' : List ΓH) (T : List ΓH) :
    (ferryTM a).run 1 (cfH 4 (b :: A') (hw :: T)) = cfH 4 A' (b :: hw :: T) :=
  step_L a 4 4 (by decide) (by decide) hw hw b A' T (d4_hw a)

/-- 相位四之三（`a ≥ 1`）：撞 `hx` 左移，进入状态 `0`。 -/
theorem run_d4hx_pos (a' : ℕ) (B : List ΓH) (T : List ΓH) :
    (ferryTM (a' + 1)).run 1 (cfH 4 (hw :: B) (hx :: T)) = cfH 0 B (hw :: hx :: T) :=
  step_L (a' + 1) 4 0 (by decide) (by decide) hx hx hw B T (d4_hx_pos a')

/-- 相位四之三'（`a = 0`）：撞 `hx` 原地进状态 `0`。 -/
theorem run_d4hx_zero (B : List ΓH) (T : List ΓH) :
    (ferryTM 0).run 1 (cfH 4 B (hx :: T)) = cfH 0 B (hx :: T) :=
  step_S 0 4 0 (by decide) (by decide) hx hx B T (d4_hx_zero)

/-! ## 6. 收尾相位（`cfH 3 … []` → `roundIn`） -/

/-- 收尾（`a ≥ 1`）：`n + a' + 2` 步从 `cfH 3 (hw^n ++ hx :: hw^{a'+1} ++ L) []`
落到 `roundIn (a'+1) n L`。 -/
theorem run_finish_pos (a' n : ℕ) (L : List ΓH) :
    (ferryTM (a' + 1)).run (n + a' + 2)
        (cfH 3 (List.replicate n hw ++ (hx :: (List.replicate (a' + 1) hw ++ L))) [])
      = cfH 0 L (List.replicate (a' + 1) hw ++ (hx :: (List.replicate n hw ++ [hz]))) := by
  cases n with
  | zero =>
      rw [show List.replicate 0 hw ++ (hx :: (List.replicate (a' + 1) hw ++ L))
          = (hx :: (List.replicate (a' + 1) hw ++ L)) from rfl]
      rw [show 0 + a' + 2 = 1 + (1 + a') from by ring]
      rw [TM.run_add (M := ferryTM (a' + 1)) 1 (1 + a')]
      rw [show (ferryTM (a' + 1)).run 1 (cfH 3 (hx :: (List.replicate (a' + 1) hw ++ L)) [])
          = cfH 4 (List.replicate (a' + 1) hw ++ L) (hx :: [hz]) from
        run_turn (a' + 1) hx (List.replicate (a' + 1) hw ++ L)]
      rw [show List.replicate (a' + 1) hw ++ L = hw :: (List.replicate a' hw ++ L) from rfl]
      rw [TM.run_add (M := ferryTM (a' + 1)) 1 a']
      rw [show (ferryTM (a' + 1)).run 1 (cfH 4 (hw :: (List.replicate a' hw ++ L)) (hx :: [hz]))
          = cfH 0 (List.replicate a' hw ++ L) (hw :: hx :: [hz]) from
        run_d4hx_pos a' (List.replicate a' hw ++ L) [hz]]
      rw [show (ferryTM (a' + 1)).run a'
            (cfH 0 (List.replicate a' hw ++ L) (hw :: (hx :: [hz])))
          = cfH 0 L (List.replicate a' hw ++ (hw :: (hx :: [hz]))) from
        walk_hw (a' + 1) 0 (by decide) (by decide) (d0_hw (a' + 1)) a' L (hx :: [hz])]
      rw [rep_append_cons a' hw (hx :: [hz])]
      rfl
  | succ k =>
      rw [show List.replicate (k + 1) hw ++ (hx :: (List.replicate (a' + 1) hw ++ L))
          = hw :: (List.replicate k hw ++ (hx :: (List.replicate (a' + 1) hw ++ L)))
          from rfl]
      rw [show k + 1 + a' + 2 = 1 + (k + (1 + (1 + a'))) from by ring]
      rw [TM.run_add (M := ferryTM (a' + 1)) 1 (k + (1 + (1 + a')))]
      rw [show (ferryTM (a' + 1)).run 1
            (cfH 3 (hw :: (List.replicate k hw ++ (hx :: (List.replicate (a' + 1) hw ++ L))))
              ([] : List ΓH))
          = cfH 4 (List.replicate k hw ++ (hx :: (List.replicate (a' + 1) hw ++ L)))
              (hw :: [hz]) from
        run_turn (a' + 1) hw
          (List.replicate k hw ++ (hx :: (List.replicate (a' + 1) hw ++ L)))]
      rw [TM.run_add (M := ferryTM (a' + 1)) k (1 + (1 + a'))]
      rw [show (ferryTM (a' + 1)).run k
            (cfH 4 (List.replicate k hw ++ (hx :: (List.replicate (a' + 1) hw ++ L)))
              (hw :: [hz]))
          = cfH 4 (hx :: (List.replicate (a' + 1) hw ++ L))
              (List.replicate k hw ++ (hw :: [hz])) from
        walk_hw (a' + 1) 4 (by decide) (by decide) (d4_hw (a' + 1)) k
          (hx :: (List.replicate (a' + 1) hw ++ L)) [hz]]
      rw [show List.replicate k hw ++ (hw :: [hz]) = hw :: (List.replicate k hw ++ [hz]) from
        rep_cons_shift k hw [hz]]
      rw [TM.run_add (M := ferryTM (a' + 1)) 1 (1 + a')]
      rw [show (ferryTM (a' + 1)).run 1
            (cfH 4 (hx :: (List.replicate (a' + 1) hw ++ L))
              (hw :: (List.replicate k hw ++ [hz])))
          = cfH 4 (List.replicate (a' + 1) hw ++ L)
              (hx :: hw :: (List.replicate k hw ++ [hz])) from
        run_d4hw (a' + 1) hx (List.replicate (a' + 1) hw ++ L)
          (List.replicate k hw ++ [hz])]
      rw [show List.replicate (a' + 1) hw ++ L = hw :: (List.replicate a' hw ++ L) from rfl]
      rw [TM.run_add (M := ferryTM (a' + 1)) 1 a']
      rw [show (ferryTM (a' + 1)).run 1
            (cfH 4 (hw :: (List.replicate a' hw ++ L))
              (hx :: (hw :: (List.replicate k hw ++ [hz]))))
          = cfH 0 (List.replicate a' hw ++ L)
              (hw :: hx :: (hw :: (List.replicate k hw ++ [hz]))) from
        run_d4hx_pos a' (List.replicate a' hw ++ L) (hw :: (List.replicate k hw ++ [hz]))]
      rw [show (ferryTM (a' + 1)).run a'
            (cfH 0 (List.replicate a' hw ++ L)
              (hw :: (hx :: (hw :: (List.replicate k hw ++ [hz])))))
          = cfH 0 L (List.replicate a' hw ++ (hw :: (hx :: (hw :: (List.replicate k hw ++ [hz])))))
          from
        walk_hw (a' + 1) 0 (by decide) (by decide) (d0_hw (a' + 1)) a' L
          (hx :: (hw :: (List.replicate k hw ++ [hz])))]
      rw [rep_append_cons a' hw (hx :: (hw :: (List.replicate k hw ++ [hz])))]
      rfl

/-- 收尾（`a = 0`）：`n + 2` 步从 `cfH 3 (hw^n ++ hx :: L) []` 落到 `roundIn 0 n L`。 -/
theorem run_finish_zero (n : ℕ) (L : List ΓH) :
    (ferryTM 0).run (n + 2) (cfH 3 (List.replicate n hw ++ (hx :: L)) [])
      = cfH 0 L (hx :: (List.replicate n hw ++ [hz])) := by
  cases n with
  | zero =>
      rw [show List.replicate 0 hw ++ (hx :: L) = (hx :: L) from rfl]
      rw [show 0 + 2 = 1 + 1 from by ring]
      rw [TM.run_add (M := ferryTM 0) 1 1]
      rw [show (ferryTM 0).run 1 (cfH 3 (hx :: L) ([] : List ΓH)) = cfH 4 L (hx :: [hz]) from
        run_turn 0 hx L]
      rw [show (ferryTM 0).run 1 (cfH 4 L (hx :: [hz])) = cfH 0 L (hx :: [hz]) from
        run_d4hx_zero L [hz]]
      rfl
  | succ k =>
      rw [show List.replicate (k + 1) hw ++ (hx :: L) = hw :: (List.replicate k hw ++ (hx :: L))
          from rfl]
      rw [show k + 1 + 2 = 1 + (k + (1 + 1)) from by ring]
      rw [TM.run_add (M := ferryTM 0) 1 (k + (1 + 1))]
      rw [show (ferryTM 0).run 1
            (cfH 3 (hw :: (List.replicate k hw ++ (hx :: L))) ([] : List ΓH))
          = cfH 4 (List.replicate k hw ++ (hx :: L)) (hw :: [hz]) from
        run_turn 0 hw (List.replicate k hw ++ (hx :: L))]
      rw [TM.run_add (M := ferryTM 0) k (1 + 1)]
      rw [show (ferryTM 0).run k (cfH 4 (List.replicate k hw ++ (hx :: L)) (hw :: [hz]))
          = cfH 4 (hx :: L) (List.replicate k hw ++ (hw :: [hz])) from
        walk_hw 0 4 (by decide) (by decide) (d4_hw 0) k (hx :: L) [hz]]
      rw [show List.replicate k hw ++ (hw :: [hz]) = hw :: (List.replicate k hw ++ [hz]) from
        rep_cons_shift k hw [hz]]
      rw [TM.run_add (M := ferryTM 0) 1 1]
      rw [show (ferryTM 0).run 1 (cfH 4 (hx :: L) (hw :: (List.replicate k hw ++ [hz])))
          = cfH 4 L (hx :: hw :: (List.replicate k hw ++ [hz])) from
        run_d4hw 0 hx L (List.replicate k hw ++ [hz])]
      rw [show (ferryTM 0).run 1 (cfH 4 L (hx :: (hw :: (List.replicate k hw ++ [hz]))))
          = cfH 0 L (hx :: (hw :: (List.replicate k hw ++ [hz]))) from
        run_d4hx_zero L (hw :: (List.replicate k hw ++ [hz]))]
      rfl

/-! ## 7. 主定理 `ferry_run` -/

/-- **`ferry_run`**：`coeffTM`/`entryWire` 出口（状态 `2`）逐字搬运成下一拍 `roundIn`
（状态 `0`），步数 `ferrySteps a n`（线性、与流长无关）。 -/
theorem ferry_run (a n : ℕ) (L : List ΓH) :
    (ferryTM a).run (ferrySteps a n)
        (cfH 2 (hread :: List.replicate a hw ++ L) (List.replicate n ho ++ [hz]))
      = roundIn a n L := by
  cases a with
  | zero =>
      rw [ferrySteps_zero]
      rw [show 2 * n + 4 = 1 + (1 + (n + (n + 2))) from by ring]
      rw [TM.run_add (M := ferryTM 0) 1 (1 + (n + (n + 2)))]
      rw [run_entry 0 n L]
      rw [TM.run_add (M := ferryTM 0) 1 (n + (n + 2))]
      simp only [List.replicate_zero, List.nil_append]
      rw [run_hx 0 L (List.replicate n ho ++ [hz])]
      rw [TM.run_add (M := ferryTM 0) n (n + 2)]
      rw [run_conv 0 (hx :: L) n]
      rw [run_finish_zero n L]
      rfl
  | succ k =>
      rw [ferrySteps_succ]
      rw [show 2 * n + (k + 1) + 3 = 1 + (1 + (n + (n + k + 2))) from by ring]
      rw [TM.run_add (M := ferryTM (k + 1)) 1 (1 + (n + (n + k + 2)))]
      rw [run_entry (k + 1) n L]
      rw [TM.run_add (M := ferryTM (k + 1)) 1 (n + (n + k + 2))]
      rw [run_hx (k + 1) (List.replicate (k + 1) hw ++ L) (List.replicate n ho ++ [hz])]
      rw [TM.run_add (M := ferryTM (k + 1)) n (n + k + 2)]
      rw [run_conv (k + 1) (hx :: (List.replicate (k + 1) hw ++ L)) n]
      rw [run_finish_pos k n L]
      rfl

/-- 跑完不误停（出口状态 `0`，不在 `{1,5}`）。 -/
theorem ferry_run_noHalt (a n : ℕ) (L : List ΓH) :
    ¬ (ferryTM a).halted
        ((ferryTM a).run (ferrySteps a n)
          (cfH 2 (hread :: List.replicate a hw ++ L) (List.replicate n ho ++ [hz]))) := by
  rw [ferry_run]
  cases a with
  | zero =>
      exact ferry_not_halted 0 0 (by decide) (by decide) L hx
        (List.replicate n hw ++ [hz])
  | succ k =>
      exact ferry_not_halted (k + 1) 0 (by decide) (by decide) L hw
        (hx :: (List.replicate n hw ++ [hz]))

/-! ## 8. 接上 `addIn`（最省补法：ferry ▸ mulU ▸ roundMove） -/

/-- `mulOut` 的左带 `hz^{a+n+1} ++ L` 正是 `roundMove` 入口要的 `hz :: hz^{a+n} ++ L`。 -/
theorem mulOut_eq_roundMove_entry (a n : ℕ) (L : List ΓH) :
    mulOut a n L
      = cfH 9 (hz :: (List.replicate (a + n) hz ++ L)) (List.replicate (a * n) hw ++ [hz]) := rfl

/-- **`ferry_to_addIn`**：搬运机出口 →（`mulU`）→ `mulOut` →（`roundMove c`）→ `addIn a n c L`，
三段各显式步数。 -/
theorem ferry_to_addIn (a n c : ℕ) (L : List ΓH) :
    (RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n)
          ((ferryTM a).run (ferrySteps a n)
            (cfH 2 (hread :: List.replicate a hw ++ L) (List.replicate n ho ++ [hz]))))
      = addIn a n c L := by
  rw [ferry_run, PvsNP.HornerPoly.mulPhase_run]
  rw [mulOut_eq_roundMove_entry]
  rw [RoundMove.roundMove_run]
  rfl

/-! ## 9. 入口桥 + 搬运机串成一条 -/

/-- **`entryWire_ferry_run`**：D41 入口桥（`initTM` ▸ `coeffTM`）与 D48 搬运机串起来，
从第一拍入口 `roundIn a n L` 出发，「入口桥取数 + 搬回」回到同一个 `roundIn a n L`
（恒等试飞：两台的接缝逐字对齐）。 -/
theorem entryWire_ferry_run (a n : ℕ) (L : List ΓH) :
    (ferryTM a).run (ferrySteps a n)
        (PvsNP.CoeffStream.coeffTM.run (a + 1)
          (PvsNP.InitBridge.initTM.run (2 * (a + n) + 3) (roundIn a n L)))
      = roundIn a n L := by
  rw [PvsNP.InitBridgeWire.entryWire_run a n L]
  exact ferry_run a n L

/-- 同上，步数写成 `entryTotal` 口径。 -/
theorem entryWire_ferry_steps (a n : ℕ) (L : List ΓH) :
    (ferryTM a).run (ferrySteps a n)
        (PvsNP.CoeffStream.coeffTM.run (a + 1)
          (PvsNP.InitBridge.initTM.run (PvsNP.InitBridgeWire.entryTotal a n - (a + 1))
            (roundIn a n L)))
      = roundIn a n L := by
  rw [PvsNP.InitBridgeWire.entryWire_steps a n L]
  exact ferry_run a n L

/-! ## 10. `decide` 小例 -/

theorem decide_ferry_1_1 :
    (ferryTM 1).run (ferrySteps 1 1) (cfH 2 [hread, hw] [ho, hz]) = roundIn 1 1 [] := by
  decide

theorem decide_ferry_0_2 :
    (ferryTM 0).run (ferrySteps 0 2) (cfH 2 [hread] [ho, ho, hz]) = roundIn 0 2 [] := by
  decide

theorem decide_ferry_2_0 :
    (ferryTM 2).run (ferrySteps 2 0) (cfH 2 [hread, hw, hw] [hz]) = roundIn 2 0 [] := by
  decide

end FerryCoef
end PvsNP
