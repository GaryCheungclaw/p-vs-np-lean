import PvsNP.TabTM

/-!
# G5h：表项定位机 `skipTM`（跳到第 `n` 项，不改带子）

输入右带 `map inpB (encNats tbl) ++ rest`（每项一段 `o^v z`，见 `TabTM.segs`）。
`skipTM n` 把**前 `n` 项原样扫过去**（读 `o` 写回 `o`、读段尾 `z` 写回 `z`），
`n` 步进完成后读头停在第 `n` 项的第一个格子上（`n` 从 0 数）；前 `n` 项在带子上
**一格不动**（`skipTM_tape`：整条带子 = 输入带子，只是读头换了位置）。

`n = tbl.length` 时读头正好停在 `rest` 首格（`skipTM_spec_all`），`rest = []` 时停在空白格。

## 机器带「剩余段数」

与 `TabTM.tabTM` 同一套编码理由（`unary 0 = [false]` ⇒ `z` 既是段尾又是空白，
不把剩余段数编进状态就分不清「段尾」和「带子结束」）。状态 `2c` = 还要跳过 `c` 段，
状态 `0` 停机（`accept = reject = 0`）。`skipTM N` 的 `N` 只进 `start = 2*N`。

步数：每段 `v` 用 `v + 1` 步，共 `skipSteps tbl = tbl.sum + tbl.length`（与 `tabSteps` 同式）。

本文件零 sorry；公理只用 `propext` / `Quot.sound`（`Classical.choice` 未用）。
-/

namespace PvsNP
namespace SkipTM

open PvsNP.HeadTM3
open PvsNP.CodeBits (unary encNats)

set_option maxHeartbeats 1000000

/-! ## 1. 形态与步数 -/

/-- 输入侧形态：`tbl` 的每项一段 `o^v z`（就是 `TabTM.segs`）。 -/
def segs (tbl : List ℕ) : List ΓH := PvsNP.TabTM.segs tbl

/-- 精确步数：前 `tbl` 各项共 `Σ (v + 1)`。 -/
def skipSteps (tbl : List ℕ) : ℕ := tbl.sum + tbl.length

theorem skipSteps_cons (v : ℕ) (vs : List ℕ) :
    skipSteps (v :: vs) = (v + 1) + skipSteps vs := by
  simp only [skipSteps, List.sum_cons, List.length_cons]
  omega

theorem segs_cons (v : ℕ) (vs : List ℕ) :
    segs (v :: vs) = List.replicate v ho ++ hz :: segs vs := by
  simp [segs, PvsNP.TabTM.segs]

theorem segs_append : ∀ (a b : List ℕ), segs (a ++ b) = segs a ++ segs b
  | [], b => by simp [segs, PvsNP.TabTM.segs]
  | v :: as, b => by
    rw [List.cons_append, segs_cons, segs_cons, segs_append as b]
    simp [List.append_assoc]

theorem segs_take_drop (tbl : List ℕ) (n : ℕ) :
    segs (tbl.take n) ++ segs (tbl.drop n) = segs tbl := by
  rw [← segs_append, List.take_append_drop]

/-! ## 2. 机器：状态 `2c`（还剩 `c` 段），`0` 停机 -/

/-- 转移：停机态外，读 `o` 原样写回右移（留在同一计数态）；否则（段尾 `z`）原样写回、
右移、剩余段数减一。**不改任何格子**。 -/
def skipδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then (0, g, Dir.stay)
  else if g = ho then (q, ho, Dir.right)
  else (q - 2, g, Dir.right)

/-- `skipTM N`：从「还要跳 `N` 段」开始。`N` 只进 `start`。 -/
def skipTM (N : ℕ) : TM ℕ ΓH where
  start := 2 * N
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := skipδ

theorem skipTM_δ_o (N c : ℕ) (hc : 0 < c) :
    (skipTM N).δ (2 * c) ho = (2 * c, ho, Dir.right) := by
  have h : 2 * c ≠ 0 := by omega
  simp [skipTM, skipδ, h]

theorem skipTM_δ_z (N c : ℕ) (hc : 0 < c) :
    (skipTM N).δ (2 * c) hz = (2 * (c - 1), hz, Dir.right) := by
  have h : 2 * c ≠ 0 := by omega
  have h2 : 2 * c - 2 = 2 * (c - 1) := by omega
  simp [skipTM, skipδ, h, h2]

/-! ## 3. 主循环：对段数归纳 -/

/-- 拼装件：`(segs vs).reverse ++ (z :: o^v ++ L) = (segs (v :: vs)).reverse ++ L`。 -/
theorem segs_rev_cons (v : ℕ) (vs : List ℕ) (L : List ΓH) :
    (segs vs).reverse ++ (hz :: (List.replicate v ho ++ L))
      = (segs (v :: vs)).reverse ++ L := by
  rw [segs_cons, List.reverse_append, List.reverse_cons]
  simp [List.append_assoc]

/-- **主循环**（对 `pre` 归纳）：从状态 `2*|pre|`、左带 `L`、右带 `segs pre ++ rest`
出发，`skipSteps pre` 步后停在状态 `0`，左带 `(segs pre).reverse ++ L`（= 原左带 + 原样
保留的前缀段），读头在 `rest` 首格。 -/
theorem run_gen (n : ℕ) :
    ∀ (pre : List ℕ) (L rest : List ΓH),
      (skipTM n).run (skipSteps pre)
        (cfH (2 * pre.length) L (segs pre ++ rest))
      = cfH 0 ((segs pre).reverse ++ L) rest
  | [], L, rest => rfl
  | v :: vs, L, rest => by
    have hpos : 0 < vs.length + 1 := by omega
    have h1 : (skipTM n).run (v + 1)
        (cfH (2 * (v :: vs).length) L (segs (v :: vs) ++ rest))
        = cfH (2 * vs.length) (hz :: (List.replicate v ho ++ L)) (segs vs ++ rest) := by
      rw [segs_cons, List.append_assoc, List.cons_append]
      exact PvsNP.HeadTM4.scanGenAll (skipTM n) (2 * (vs.length + 1)) (2 * vs.length)
        ho hz (by show 2 * (vs.length + 1) ≠ 0; omega)
        (by show 2 * (vs.length + 1) ≠ 0; omega) rfl
        (skipTM_δ_o n (vs.length + 1) hpos) (skipTM_δ_z n (vs.length + 1) hpos)
        v L (segs vs ++ rest)
    have h2 : (skipTM n).run (skipSteps vs)
        (cfH (2 * vs.length) (hz :: (List.replicate v ho ++ L)) (segs vs ++ rest))
        = cfH 0 ((segs vs).reverse ++ (hz :: (List.replicate v ho ++ L))) rest :=
      run_gen n vs (hz :: (List.replicate v ho ++ L)) rest
    rw [skipSteps_cons, TM.run_add (M := skipTM n), h1, h2, segs_rev_cons]

/-! ## 4. 主规格 -/

/-- **主规格**：输入 `map inpB (encNats tbl) ++ rest`，`n ≤ |tbl|` 时 `skipSteps (tbl.take n)`
步后停在状态 `0`，右带从第 `n` 项（`tbl.drop n`）的第一段开始，左带是**原样保留**的前
`n` 段（倒序）+ 原左带。 -/
theorem skipTM_spec (tbl : List ℕ) (n : ℕ) (hn : n ≤ tbl.length) (rest : List ΓH) :
    (skipTM n).run (skipSteps (tbl.take n))
      (cfH (2 * n) [] (List.map inpB (encNats tbl) ++ rest))
      = cfH 0 ((segs (tbl.take n)).reverse) (segs (tbl.drop n) ++ rest) := by
  have hlen : (tbl.take n).length = n := by
    rw [List.length_take]
    omega
  have htwo : 2 * n = 2 * (tbl.take n).length := by rw [hlen]
  have hsplit : List.map inpB (encNats tbl) = segs (tbl.take n) ++ segs (tbl.drop n) := by
    rw [PvsNP.TabTM.map_inpB_encNats]
    exact (segs_take_drop tbl n).symm
  rw [hsplit, htwo]
  simpa using run_gen n (tbl.take n) [] (segs (tbl.drop n) ++ rest)

/-- **边界（`n = |tbl|`）**：全部跳完，读头正好停在 `rest` 首格（`rest = []` 时是空白格）。 -/
theorem skipTM_spec_all (tbl : List ℕ) (rest : List ΓH) :
    (skipTM tbl.length).run (skipSteps tbl)
      (cfH (2 * tbl.length) [] (List.map inpB (encNats tbl) ++ rest))
      = cfH 0 ((segs tbl).reverse) rest := by
  have h := skipTM_spec tbl tbl.length (le_refl _) rest
  simpa [segs, PvsNP.TabTM.segs] using h

/-- 步数的闭式（`n ≤ |tbl|`）：`= (tbl.take n).sum + n`。 -/
theorem skipSteps_take (tbl : List ℕ) (n : ℕ) (hn : n ≤ tbl.length) :
    skipSteps (tbl.take n) = (tbl.take n).sum + n := by
  simp [skipSteps, List.length_take, Nat.min_eq_left hn]

/-- 停机状态就是接受态（`(skipTM n).accept = 0`）。 -/
theorem skipTM_final_state (tbl : List ℕ) (n : ℕ) (hn : n ≤ tbl.length) (rest : List ΓH) :
    ((skipTM n).run (skipSteps (tbl.take n))
      (cfH (2 * n) [] (List.map inpB (encNats tbl) ++ rest))).state = 0 := by
  rw [skipTM_spec tbl n hn rest]
  cases h : segs (tbl.drop n) ++ rest with
  | nil => rfl
  | cons a r => rfl

/-- `cfH` 配 `append` 的带子视图：右带 `x ++ a :: r` 时整条带子 = 左带倒序 ++ 原右带。 -/
theorem tapeBits_cfH_append (q : ℕ) (L x : List ΓH) (a : ΓH) (r : List ΓH) :
    tapeBits (cfH q L (x ++ a :: r)) = L.reverse ++ x ++ a :: r := by
  induction x with
  | nil => simp [tapeBits, cfH]
  | cons b x ih =>
    show tapeBits (cfH q L (b :: (x ++ a :: r))) = L.reverse ++ b :: x ++ a :: r
    rw [tapeBits_cons]
    simp [List.append_assoc]

/-- **带子不变（非空尾）**：跳过前 `n` 项后整条带子和输入**一字不差**
（读头只是挪到了第 `n` 项首格）。 -/
theorem skipTM_tape (tbl : List ℕ) (n : ℕ) (hn : n ≤ tbl.length) (a : ΓH) (r : List ΓH) :
    tapeBits ((skipTM n).run (skipSteps (tbl.take n))
      (cfH (2 * n) [] (List.map inpB (encNats tbl) ++ a :: r)))
      = segs (tbl.take n) ++ segs (tbl.drop n) ++ a :: r := by
  rw [skipTM_spec tbl n hn (a :: r), tapeBits_cfH_append]
  simp

/-- **带子不变（空尾、全跳完）**：`n = |tbl|`、`rest = []` 时带子是 `segs tbl` 接空白格。 -/
theorem skipTM_tape_nil (tbl : List ℕ) :
    tapeBits ((skipTM tbl.length).run (skipSteps tbl)
      (cfH (2 * tbl.length) [] (List.map inpB (encNats tbl))))
      = segs tbl ++ [hz] := by
  have h := skipTM_spec_all tbl []
  simp only [List.append_nil] at h
  rw [h, tapeBits_nil]
  simp

/-- `n = 0` 一步不跑。 -/
theorem skipTM_zero (tbl : List ℕ) (rest : List ΓH) :
    (skipTM 0).run 0 (cfH 0 [] (List.map inpB (encNats tbl) ++ rest))
      = cfH 0 [] (List.map inpB (encNats tbl) ++ rest) := rfl

end SkipTM
end PvsNP

#print axioms PvsNP.SkipTM.skipSteps_cons
#print axioms PvsNP.SkipTM.segs_cons
#print axioms PvsNP.SkipTM.segs_append
#print axioms PvsNP.SkipTM.segs_take_drop
#print axioms PvsNP.SkipTM.skipTM_δ_o
#print axioms PvsNP.SkipTM.skipTM_δ_z
#print axioms PvsNP.SkipTM.segs_rev_cons
#print axioms PvsNP.SkipTM.run_gen
#print axioms PvsNP.SkipTM.skipTM_spec
#print axioms PvsNP.SkipTM.skipTM_spec_all
#print axioms PvsNP.SkipTM.skipSteps_take
#print axioms PvsNP.SkipTM.skipTM_final_state
#print axioms PvsNP.SkipTM.skipTM_tape
#print axioms PvsNP.SkipTM.skipTM_tape_nil
#print axioms PvsNP.SkipTM.skipTM_zero
