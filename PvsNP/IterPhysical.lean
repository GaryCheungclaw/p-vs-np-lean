import PvsNP.SingleFull4
import PvsNP.StreamPark
import PvsNP.HornerIter

/-!
# D40：把 `singleTM4` 接进 K 拍迭代（替掉名义 `iterStep`）

## 结论（§0）

* **入口对齐（逐字）**：`HornerPoly.roundIn a n L` 与 `MulUHsafe.entry a n L`
  是同一个项（`roundIn_eq_entry : rfl`）。所以 `singleTM4` 的入口就是拟合入口，
  取 `b := n` 即「一拍：acc 块 `a` × `n` 块 + 系数 `c`」。
* **出口对齐（差一次翻转 + 一次状态戳）**：`singleTM4_run`（`b := n`）的终态是
  `⟨70+c+n, hw^n ++ hx :: hw^(a*n+c) ++ hz^(a+n+2) ++ L, hz, []⟩`
  ——**块在左带上、读头站在块右侧的空白上**，与 `roundIn`（块在右带、读头在块首）
  正好镜像。现成的 `StreamPark.unparkTM`（`unpark_aux`）把左带近端逐格搬回右带：
  `a*n+c + 1 + n` 步后得
  `⟨70+c+n, hz^(a+n+2) ++ L, hw^(a*n+c) ++ hx :: hw^n ++ [hz], []⟩`
  ——**带面与 `roundIn (a*n+c) n (hz :: hz^(a+n+1) ++ L)` 逐字相同**，
  只剩状态 `70+c+n ≠ 0`。
* 因为 `singleTM4` 的 `accept = reject = 70+c+n`（停机步是恒等），这一格状态
  **不能**用同一台机再走一步改掉；补一台「状态戳」`stampTM`（`δ ≡ (0, g, stay)`、
  `accept = reject = 0`）：从任何非 `0` 态走**一步**即 `0`、带面一格不动。
* 于是 `iterStep_physical`：`iterStep`（名义复合）与「`singleTM4` → `unparkTM`
  → `stampTM`」这台物理三段的**端点**逐字相等；`iterStepsFK_physical`：
  `K` 拍物理总步数 = `K * roundSteps`。

零 sorry、零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace IterPhysical

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn)
open PvsNP.HornerIter (iterStep iterStepSteps)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-! ## 1. 入口对齐 -/

/-- `roundIn` 与 `singleTM4` 的入口 `entry` **是同一个项**（逐字相同）。 -/
theorem roundIn_eq_entry (a n : ℕ) (L : List ΓH) :
    roundIn a n L = PvsNP.MulUHsafe.entry a n L := rfl

/-! ## 2. 出口对齐：`singleTM4_run` 的终态（`b := n`）化成「左带块 + 读头空白」形 -/

/-- **`singleTM4_run` 的整趟步数**（D39 的 `k` 段 + 相五 + 停机）。 -/
def singleSteps (a n c : ℕ) : ℕ :=
  MulU.mulSteps a n + 1 + (PvsNP.RoundMove.roundMoveSteps (a*n) c + 1) + 1
    + AddU.addSteps (a*n) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*n + c) n + 2)
    + ((a*n + c) + n + 2) + 1

/-- `replicate` 拆分：`m ≥ 1`。 -/
theorem rep_succ_loc {m : ℕ} (hm : 1 ≤ m) (x : ΓH) :
    List.replicate m x = x :: List.replicate (m - 1) x := by
  cases m with
  | zero => omega
  | succ j => rfl

/-- `replicate` 尾部补一格：`m ≥ 1`。 -/
theorem rep_tail_loc {m : ℕ} (hm : 1 ≤ m) (x : ΓH) :
    List.replicate m x = List.replicate (m - 1) x ++ [x] := by
  cases m with
  | zero => omega
  | succ j =>
    rw [List.replicate_add, List.replicate_one]
    simp

/-- **`singleTM4` 的终态，规范化**：块（`hw^n ++ hx :: hw^(a*n+c)`）整段落在**左带近端**，
读头站在块右侧的空白 `hz` 上，右带空、状态 `70+c+n`（D39 停机态）。 -/
theorem singleTM4_exit (n c a : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    (PvsNP.SingleFull4.singleTM4 n c).run (singleSteps a n c) (roundIn a n L)
      = cfH (70 + c + n)
          ((List.replicate n hw ++ hx :: List.replicate (a*n + c) hw)
            ++ (hz :: hz :: (List.replicate (a+n) hz ++ L))) [hz] := by
  have hac : 1 ≤ a*n + c := by omega
  rw [singleSteps, roundIn_eq_entry,
    PvsNP.SingleFull4.singleTM4_run n c a n ha hn hc hn L,
    PvsNP.HeadTM3.cfH_cons]
  congr 1
  rw [rep_succ_loc hn, rep_tail_loc hac]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- 块的反转（全 `hw` 块内顺序不变）：`(hw^n ++ hx :: hw^m).reverse = hw^m ++ hx :: hw^n`。 -/
theorem rev_block (n m : ℕ) :
    (List.replicate n hw ++ hx :: List.replicate m hw).reverse
      = List.replicate m hw ++ hx :: List.replicate n hw := by
  simp [List.reverse_append]

/-! ## 3. 翻转：`unparkTM` 把左带块搬回右带（`a*n+c + 1 + n` 步） -/

/-- **翻转一拍**：`singleTM4_exit` 的终态 → `roundIn (a*n+c) n (hz^(a+n+2) ++ L)` 的
**带面**（右带块 + 左带 `hz` 前缀逐字相同），状态仍是 `70+c+n`。 -/
theorem singleTM4_flip (n c a : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    PvsNP.StreamPark.unparkTM.run (a*n + c + 1 + n) ((PvsNP.SingleFull4.singleTM4 n c).run
        (singleSteps a n c) (roundIn a n L))
      = cfH (70 + c + n) (hz :: hz :: (List.replicate (a+n) hz ++ L))
          (List.replicate (a*n + c) hw ++ hx :: (List.replicate n hw ++ [hz])) := by
  rw [singleTM4_exit n c a ha hc hn L]
  have hq : (70 + c + n : ℕ) ≠ 1 := by omega
  have h := PvsNP.StreamPark.unpark_aux (70 + c + n) hq
    (List.replicate n hw ++ hx :: List.replicate (a*n + c) hw)
    (hz :: hz :: (List.replicate (a+n) hz ++ L)) [] hz
  rw [List.length_append, List.length_cons, List.length_replicate,
    List.length_replicate] at h
  rw [show n + (a*n + c + 1) = a*n + c + 1 + n from by omega] at h
  rw [h, rev_block]
  simp only [List.append_assoc, List.cons_append]

/-! ## 4. 状态戳：一台「只改状态」的小机 -/

/-- 状态戳机：一步把状态改成 `0`，带面一格不动（`stay`）。 -/
def stampTM : TM ℕ ΓH where
  start := 0
  accept := 0
  reject := 0
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun _ g => (0, g, Dir.stay)

/-- 停机判定：状态 `= 0`。 -/
theorem stampTM_halted_iff (cfg : Cfg ℕ ΓH) : stampTM.halted cfg ↔ cfg.state = 0 := by
  simp [TM.halted, stampTM]

/-- **一步成戳**：非 `0` 态 → 状态 `0`，带面不动。 -/
theorem stampTM_run_one (q : ℕ) (hq : q ≠ 0) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stampTM.run 1 (cfH q L (a :: R)) = cfH 0 L (a :: R) := by
  have hh : ¬ stampTM.halted (cfH q L (a :: R)) := by
    rw [stampTM_halted_iff]
    simp [PvsNP.HeadTM3.cfH]
    exact hq
  rw [show stampTM.run 1 (cfH q L (a :: R)) = stampTM.step (cfH q L (a :: R)) from rfl,
    TM.step, if_neg hh]
  simp [stampTM, TM.move, PvsNP.HeadTM3.cfH]

/-! ## 5. 物理一拍 = `iterStep` 的端点 -/

/-- **物理一拍**：`singleTM4` 整趟 → `unparkTM` 翻转 → `stampTM` 成戳（三段，两机）。 -/
def iterStepP (a n c : ℕ) (X : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  stampTM.run 1 (PvsNP.StreamPark.unparkTM.run (a*n + c + 1 + n)
    ((PvsNP.SingleFull4.singleTM4 n c).run (singleSteps a n c) X))

/-- 物理一拍的**总步数**。 -/
def roundSteps (a n c : ℕ) : ℕ := singleSteps a n c + (a*n + c + 1 + n) + 1

/-- **翻转 + 成戳后的落点**：正是下一轮 `roundIn`（`acc = a*n+c`、左带 `hz^(a+n+2) ++ L`）。 -/
theorem flip_stamped (n c a : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    iterStepP a n c (roundIn a n L)
      = roundIn (a*n + c) n (hz :: (List.replicate (a+n+1) hz ++ L)) := by
  unfold iterStepP
  rw [singleTM4_flip n c a ha hc hn L]
  rw [rep_succ_loc (by omega : 1 ≤ a*n + c), List.cons_append]
  rw [stampTM_run_one (70 + c + n) (by omega) _ hw _]
  rw [roundIn, rep_succ_loc (by omega : 1 ≤ a+n + 1), rep_succ_loc (by omega : 1 ≤ a*n + c)]
  rw [show a + n + 1 - 1 = a + n from by omega]
  simp only [List.cons_append, List.append_assoc]

/-- **`iterStep_physical`**：物理三段（共 `roundSteps` 步）从 `roundIn a n L` 出发，
落点与**名义** `iterStep` 的规格逐字相同。 -/
theorem iterStep_physical (a n c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    iterStepP a n c (roundIn a n L) = iterStep a n c (roundIn a n L) := by
  rw [flip_stamped n c a ha hc hn L, PvsNP.HornerIter.hornerIterStep_run]

/-- **步数账**：物理一拍 `roundSteps` 步的落点（与 `iterStep` 同形，显式步数）。 -/
theorem iterStepP_run (a n c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    (iterStepP a n c (roundIn a n L))
      = roundIn (a*n + c) n (hz :: hz :: (List.replicate (a+n) hz ++ L)) := by
  rw [flip_stamped n c a ha hc hn L, rep_succ_loc (by omega : 1 ≤ a+n + 1)]
  rw [show a + n + 1 - 1 = a + n from by omega, List.cons_append]

/-! ## 6. `K` 拍：物理账 `iterStepsKP` -/

/-- `K` 拍物理串联（每拍 = 三段 `iterStepP`，acc 逐拍 `a ↦ a*n+c`）。 -/
def runKP (n c : ℕ) : ℕ → ℕ → Cfg ℕ ΓH → Cfg ℕ ΓH
  | 0, _, X => X
  | k+1, a, X => runKP n c k (a*n+c) (iterStepP a n c X)

/-- `K` 拍物理总步数（每拍 `roundSteps`，acc 逐拍更新）。 -/
def iterStepsKP (n c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => roundSteps a n c + iterStepsKP n c k (a*n+c)

/-- **`runKP_run`**：`K` 拍物理跑完落在 `roundIn (accK K a) n (hzPrefixK K a ++ L)`
——与名义 `runK_run` 的终点逐字相同。 -/
theorem runKP_run (K a n c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    runKP n c K a (roundIn a n L)
      = roundIn (PvsNP.HornerIter.accK n c K a) n
          (PvsNP.HornerIter.hzPrefixK n c K a ++ L) := by
  induction K generalizing a L with
  | zero => simp [runKP, PvsNP.HornerIter.accK, PvsNP.HornerIter.hzPrefixK]
  | succ k ih =>
    have hac : 1 ≤ a*n + c := by
      have : 1 ≤ a*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    simp only [runKP]
    rw [iterStep_physical a n c ha hc hn L, PvsNP.HornerIter.hornerIterStep_run]
    rw [ih (a*n + c) hac (hz :: (List.replicate (a+n+1) hz ++ L))]
    rw [← List.cons_append, ← List.append_assoc, PvsNP.HornerIter.hzPrefixK_layer]
    rfl

/-- **`iterStepsFK_physical`**：`K` 拍物理账 —— 每拍 `roundSteps`
（= `singleSteps`（`singleTM4` 整趟）+ 翻转 `a*n+c+1+n` + 成戳 `1`），
且 `K+1` 拍的账就是「一拍 + 余下 `K` 拍（acc 已更新）」。 -/
theorem iterStepsFK_physical (K a n c : ℕ)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n) (L : List ΓH) :
    runKP n c K a (roundIn a n L)
        = roundIn (PvsNP.HornerIter.accK n c K a) n
            (PvsNP.HornerIter.hzPrefixK n c K a ++ L)
      ∧ iterStepsKP n c (K+1) a = roundSteps a n c + iterStepsKP n c K (a*n+c) :=
  ⟨runKP_run K a n c ha hc hn L, rfl⟩

/-! ## 7. `decide` 小例（`n = c = 1`，`a = 2`：`70+c+n = 72`） -/

theorem decide_flip :
    (PvsNP.StreamPark.unparkTM.run 3
        (cfH 72 [hw, hx, hw, hz, hz, hz] [hz])) = cfH 72 [hz, hz, hz] [hw, hx, hw, hz] := by
  decide

theorem decide_stamp :
    stampTM.run 1 (cfH 72 [hz, hz] [hw, hz]) = cfH 0 [hz, hz] [hw, hz] := by
  decide

end IterPhysical
end PvsNP
