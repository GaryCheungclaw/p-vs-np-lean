/-
# ReemitOrderH —— 任意次序重发（第十二棒）：读索引机 + 两趟恒等次序

入口（读索引段）：`pickIn i src D`＝左墙 + 一元索引 `ho^i` + 终止符 `hy` + `src` + 右墙；
`pickTM` 每见一格 `ho` 就改写成 `hm` 右移一步（状态恒为 40，**索引不编进状态**），见 `hy` 转 `accept`。
出口（`pickScan_run` / `pickScan_tape`，步数见定理）：索引区 `hm^(i+1)`，游标停在 `hy`，`src` 不动。

同一台重发机（`reemitTwoTM`）的次序性结论（不新机器，只做两趟）：
`reorderId_run` / `reorderId_tape`＝任意段表两趟回到原次序；
`twoSegs_rev_tape` / `twoSegs_id_tape`＝两段 `[a,b]` 的两种次序都出得来；
`nineSegs_order`＝`nineSegs` 的次序就是全倒序 `π = reverse`。
`segsTape_append`＝段表切开（取段路线要用的分解）。
-/
import PvsNP.ReemitSegsH

namespace PvsNP
namespace ReemitOrderH

open PvsNP.HeadTM3
open PvsNP.Reemit2H
open PvsNP.ReemitSegsH

/-! ## 1. 读索引机（索引一元放在带上，状态与 i 无关） -/

/-- 转移表：40 读 `ho` → 改 `hm` 右移；遇 `hy` → 60（accept）；其余 61（reject）。 -/
def pickδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 40 then
    (if g = ho then (40, hm, Dir.right)
     else if g = hy then (60, hy, Dir.stay)
     else (61, g, Dir.stay))
  else (61, g, Dir.stay)

/-- **读索引机**：把一元索引 `ho^i` 吃成 `hm^i`，索引值只靠带上一格一格读。 -/
def pickTM : TM ℕ ΓH where
  start := 40
  accept := 60
  reject := 61
  blank := hz
  inp := inpB
  δ := pickδ

@[simp] theorem hy_ne_ho' : hy ≠ ho := by decide

@[simp] theorem ho_ne_hy' : ho ≠ hy := by decide

theorem pk_run_zero (c : Cfg ℕ ΓH) : pickTM.run 0 c = c := rfl

theorem pk_run_one (c : Cfg ℕ ΓH) : pickTM.run 1 c = pickTM.step c := by simp [TM.run]

theorem pk_ho (L : List ΓH) (b : ΓH) (R : List ΓH) :
    pickTM.step (⟨40, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨40, hm :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, pickTM, pickδ]

theorem pk_ho_nil (L : List ΓH) :
    pickTM.step (⟨40, L, ho, []⟩ : Cfg ℕ ΓH) = ⟨40, hm :: L, hz, []⟩ := by
  simp [TM.step, TM.halted, TM.move, pickTM, pickδ]

theorem pk_hy (L : List ΓH) (R : List ΓH) :
    pickTM.step (⟨40, L, hy, R⟩ : Cfg ℕ ΓH) = ⟨60, L, hy, R⟩ := by
  simp [TM.step, TM.halted, TM.move, pickTM, pickδ]

theorem pk_other (L : List ΓH) (g : ΓH) (R : List ΓH) (h1 : g ≠ ho) (h2 : g ≠ hy) :
    pickTM.step (⟨40, L, g, R⟩ : Cfg ℕ ΓH) = ⟨61, L, g, R⟩ := by
  simp [TM.step, TM.halted, TM.move, pickTM, pickδ, h1, h2]

/-- 入口：左墙 + 一元索引 `ho^i` + `hy` + `src` + 右墙。 -/
def pickIn (i : ℕ) (src D : List ΓH) : Cfg ℕ ΓH :=
  ⟨40, [], ho, List.replicate i ho ++ hy :: src ++ hx :: D⟩

/-- **读索引主定理**（步数 = `i + 2`）：吃光 `ho^i` 再跨过 `hy`，`src` 不动。 -/
theorem pickScan_run (i : ℕ) (L R : List ΓH) :
    pickTM.run (i + 2) (⟨40, L, ho, List.replicate i ho ++ hy :: R⟩ : Cfg ℕ ΓH)
      = ⟨60, List.replicate (i + 1) hm ++ L, hy, R⟩ := by
  induction i generalizing L with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, TM.run_add, pk_run_one, pk_run_one,
      pk_ho L hy R, pk_hy (hm :: L) R]
    rfl
  | succ k ih =>
    rw [show (k + 1 + 2 : ℕ) = 1 + (k + 2) from by omega, TM.run_add, pk_run_one]
    rw [show pickTM.step (⟨40, L, ho, List.replicate (k + 1) ho ++ hy :: R⟩ : Cfg ℕ ΓH)
        = ⟨40, hm :: L, ho, List.replicate k ho ++ hy :: R⟩ from by
      rw [show List.replicate (k + 1) ho ++ hy :: R = ho :: (List.replicate k ho ++ hy :: R) from by
        rw [List.replicate_succ, List.cons_append]]
      exact pk_ho L ho (List.replicate k ho ++ hy :: R)]
    rw [ih (hm :: L)]
    rw [show List.replicate (k + 1) hm ++ hm :: L = List.replicate (k + 1 + 1) hm ++ L from
      rep_cons (k + 1) hm L]

/-- 出口逐字（`pickIn` 形）：索引区 `ho^(i+1)` 变成 `hm^(i+1)`，其余原样。 -/
theorem pickScan_out (i : ℕ) (src D : List ΓH) :
    pickTM.run (i + 2) (pickIn i src D)
      = ⟨60, List.replicate (i + 1) hm, hy, src ++ hx :: D⟩ := by
  rw [show pickIn i src D
      = (⟨40, [], ho, List.replicate i ho ++ hy :: src ++ hx :: D⟩ : Cfg ℕ ΓH) from rfl]
  simpa using pickScan_run i [] (src ++ hx :: D)

theorem pickScan_tape (i : ℕ) (src D : List ΓH) :
    tapeStr (pickTM.run (i + 2) (pickIn i src D))
      = List.replicate (i + 1) hm ++ hy :: (src ++ hx :: D) := by
  rw [pickScan_out i src D]
  simp [tapeStr, PvsNP.UniformCell.tapeStr, List.reverse_replicate]

/-- 入口逐字。 -/
theorem pickIn_tape (i : ℕ) (src D : List ΓH) :
    tapeStr (pickIn i src D)
      = List.replicate (i + 1) ho ++ hy :: (src ++ hx :: D) := by
  simp [pickIn, tapeStr, PvsNP.UniformCell.tapeStr, List.replicate_succ, List.append_assoc]

/-! ## 2. 读索引机的 decide 自检 -/

/-- `i = 0`：一步吃 `ho`、一步跨 `hy`，共 2 步。 -/
example : pickTM.run 2 (pickIn 0 [] []) = ⟨60, [hm], hy, [hx]⟩ := by decide

/-- `i = 2`：共 4 步，索引区 `hm^3`。 -/
example : pickTM.run 4 (pickIn 2 [] []) = ⟨60, [hm, hm, hm], hy, [hx]⟩ := by decide

/-- **索引不编进状态**：`i = 2` 走一步后状态仍是 40（与 `i = 0` 的起点同态）。 -/
example : pickTM.run 1 (pickIn 2 [] []) = ⟨40, [hm], ho, [ho, hy, hx]⟩ := by decide

/-! ## 3. 段表切开 -/

/-- 段表切开：`L` 非空、`M` 非空时 `segsTape (L ++ M)` 多一个 `hz` 接缝。 -/
theorem segsTape_append (L M : List ℕ) (hL : L ≠ []) (hM : M ≠ []) :
    segsTape (L ++ M) = segsTape L ++ hz :: segsTape M := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    cases L with
    | nil =>
      rw [show [a] ++ M = a :: M from rfl]
      cases M with
      | nil => exact absurd rfl hM
      | cons m rest =>
        rw [show segsTape (a :: m :: rest) = List.replicate a ho ++ hz :: segsTape (m :: rest) from rfl]
        rfl
    | cons b rest =>
      rw [show (a :: b :: rest) ++ M = a :: ((b :: rest) ++ M) from rfl,
        show segsTape (a :: ((b :: rest) ++ M))
          = List.replicate a ho ++ hz :: segsTape ((b :: rest) ++ M) from rfl,
        show segsTape (a :: b :: rest) = List.replicate a ho ++ hz :: segsTape (b :: rest) from rfl,
        ih (by simp)]
      simp [List.cons_append, List.append_assoc]

/-! ## 4. 两趟恒等次序（任意段表） -/

/-- **两趟 → 原次序**（`doneCfg` 形）：第二趟跑 `ns.reverse`，出口目标区就是 `segsTape ns`。 -/
theorem reorderId_run (ns : List ℕ) (hne : segsTape ns.reverse ≠ []) (D : List ΓH) :
    reemitTwoTM.run (segsCost ns.reverse) (segsIn ns.reverse D)
      = doneCfg (segsTape ns.reverse).length 1 ((segsTape ns).map emitSym) D := by
  rw [reemitSegs_run ns.reverse hne D, segsTape_reverse, List.reverse_reverse]

/-- **两趟 → 原次序**（逐字）：目标区是 `segsTape ns`。 -/
theorem reorderId_tape (ns : List ℕ) (hne : segsTape ns.reverse ≠ []) (D : List ΓH) :
    tapeStr (reemitTwoTM.run (segsCost ns.reverse) (segsIn ns.reverse D))
      = hx :: (List.replicate ((segsTape ns.reverse).length + 1) hz
          ++ segsTape ns ++ [hz] ++ hx :: D) := by
  rw [reemitSegs_tape ns.reverse hne D, segsTape_reverse, List.reverse_reverse]

/-- 两段的段表非空（段间 `hz` 保证）。 -/
theorem segsTape_pair_ne (a b : ℕ) : segsTape [a, b] ≠ [] := by
  simp [segsTape]

/-- **两段，次序 `b a`**（一趟就够：倒序是特例）。 -/
theorem twoSegs_rev_tape (a b : ℕ) (D : List ΓH) :
    tapeStr (reemitTwoTM.run (segsCost [a, b]) (segsIn [a, b] D))
      = hx :: (List.replicate ((segsTape [a, b]).length + 1) hz
          ++ segsTape [b, a] ++ [hz] ++ hx :: D) := by
  rw [reemitSegs_tape [a, b] (segsTape_pair_ne a b) D, segsTape_reverse]
  rfl

/-- **两段，次序 `a b`**（两趟：第 1 趟倒成 `b a`，第 2 趟倒回）。 -/
theorem twoSegs_id_tape (a b : ℕ) (D : List ΓH) :
    tapeStr (reemitTwoTM.run (segsCost [b, a]) (segsIn [b, a] D))
      = hx :: (List.replicate ((segsTape [b, a]).length + 1) hz
          ++ segsTape [a, b] ++ [hz] ++ hx :: D) := by
  have h : tapeStr (reemitTwoTM.run (segsCost [a, b].reverse) (segsIn [a, b].reverse D))
      = hx :: (List.replicate ((segsTape [a, b].reverse).length + 1) hz
          ++ segsTape [a, b] ++ [hz] ++ hx :: D) :=
    reorderId_tape [a, b] (by rw [show [a, b].reverse = [b, a] from rfl]; exact segsTape_pair_ne b a) D
  rw [show [a, b].reverse = [b, a] from rfl] at h
  exact h

/-! ## 5. 与 `nineSegs` 的关系：`π = 全倒序` 是特例 -/

/-- 九段的次序就是全倒序：`(segsTape [n0…n8]).reverse = segsTape [n8…n0]`。 -/
theorem nineSegs_order (n0 n1 n2 n3 n4 n5 n6 n7 n8 : ℕ) :
    (segsTape [n0, n1, n2, n3, n4, n5, n6, n7, n8]).reverse
      = segsTape [n8, n7, n6, n5, n4, n3, n2, n1, n0] :=
  segsTape_reverse _

/-- 两段的次序是倒序（`nineSegs` 的 k=2 同型）。 -/
theorem twoSegs_order (a b : ℕ) :
    (segsTape [a, b]).reverse = segsTape [b, a] :=
  segsTape_reverse _

/-! ## 6. 审计 -/

#print axioms pickScan_run
#print axioms pickScan_tape
#print axioms reorderId_run
#print axioms reorderId_tape
#print axioms twoSegs_rev_tape
#print axioms twoSegs_id_tape
#print axioms segsTape_append

end ReemitOrderH
end PvsNP
