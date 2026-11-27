import PvsNP.ApplyTM
import PvsNP.CarryBackRead3

/-!
# S4 串接：读表 → 回程 → 应用转移（`read3TM`/`cbTM` → `applyTM`）

## 几何（定稿于 `NOTES_S4_LAYOUT.md`）

一条完整流水线的带子（物理左 → 右）：

```
… | L1? | hs | 配置段格（格₀ … 格ₙ）| hm | 表项区（3 块/项）+ 擦痕 hx^q | …
```

* `hs` = 配置段右墙（`9`），`hm` = 计数器左墙（`7`），表项区只有 `ho/hz/hx/hw`。
* 配置段每格定宽 `W`：`cell W v = hz :: cbody W v`，`headcell W v = hhd :: cbody W v`
  （头标 `hhd = 6` 全带唯一）。
* 左带（最近优先）侧的配置段内容记作 `C`，紧跟一格 `c0`，于是
  `C.reverse ++ [c0]` 恰好是「从 `hs` 往里数」的整段格内容。

## 三段

1. `read3_then_carry`（S3 已绿）：读一项 `hw^a z hw^b z hw^c z` 再左行回到计数器墙 `hm`。
2. `cfgWalk`：跨过 `hm`（1 步）+ 走完整个配置段到 `hs`（`|C| + 2` 步）。
3. `applyTM`（`PvsNP/ApplyTM.lean`）：在 `hs` 处扫到唯一 `hhd`，写 `g'`、按 `dir` 挪头标。

三段串起来就是被仿真机的一步。零 `sorry`、零 `admit`，
公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ApplyCompose

open PvsNP.HeadTM3
open PvsNP.CarryBackRead3
open PvsNP.CarryBack (cbTM walkGen)
open PvsNP.SkipTM (segs skipSteps)
open PvsNP.ApplyTM

set_option maxHeartbeats 2000000

/-! ## 1. 交接与回程收尾 -/

/-- 交接：`cbTM`（状态 `2` 停机）的带子原样交给 `applyTM`（状态 `St.scan`）。 -/
def handSt (s : St) (c : Cfg ℕ ΓH) : Cfg St ΓH := ⟨s, c.left, c.head, c.right⟩

/-- **回程收尾**：`cbTM` 状态 `0` 站在 `hm` 上、左边一格 `c0` 再往里是配置段 `C`（`hs` 右墙）。

`|C| + 3` 步（`1` 跨墙 + `|C| + 2` 走到 `hs`）后停在 `hs`（停机态 `2`），
配置段内容原样倒到右带：`C^rev ++ c0 :: hm :: rt`。 -/
theorem cfgWalk (c0 : ΓH) (C : List ΓH) (L1 rt : List ΓH)
    (hc0 : c0 ≠ hs) (hC : hs ∉ C) :
    cbTM.run (C.length + 3) ⟨0, c0 :: (C ++ (hs :: L1)), hm, rt⟩
      = ⟨2, L1, hs, C.reverse ++ (c0 :: (hm :: rt))⟩ := by
  rw [show C.length + 3 = 1 + (C.length + 2) from by omega,
    TM.run_add (M := cbTM) 1 (C.length + 2),
    PvsNP.CarryBack.st0_wall c0 (C ++ (hs :: L1)) rt,
    PvsNP.CarryBack.walkToHs C hC c0 hc0 L1 (hm :: rt)]

/-- **读表 → 回程 → 站到 `hs`**：`read3_then_carry` 收在 `hm` 上，再用 `cfgWalk` 走完全程。

步数 `(|pre3| + |trail| + 1) + (|C| + 3)`。 -/
theorem read_carry_hs (a b c : ℕ) (tbl : List ℕ) (q : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C) (L1 : List ΓH)
    (x : ΓH) (hx' : x ≠ hm) (r : List ΓH) :
    cbTM.run ((pre3 a b c ++ trail tbl q).length + 1 + (C.length + 3))
      (hand 0 (read3Run a b c (trail tbl q ++ (hm :: (c0 :: (C ++ (hs :: L1))))) (x :: r)))
      = ⟨2, L1, hs,
          C.reverse ++ (c0 :: (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)))⟩ := by
  rw [show (pre3 a b c ++ trail tbl q).length + 1 + (C.length + 3)
      = ((pre3 a b c ++ trail tbl q).length + 1) + (C.length + 3) from by omega,
    TM.run_add (M := cbTM) ((pre3 a b c ++ trail tbl q).length + 1) (C.length + 3),
    read3_then_carry a b c tbl q (c0 :: (C ++ (hs :: L1))) x hx' r]
  exact cfgWalk c0 C L1 ((pre3 a b c ++ trail tbl q).reverse ++ x :: r) hc0 hC

/-- 同上，再经 `handSt` 交接到 `applyTM` 的入口态 `St.scan`。 -/
theorem read_carry_hand (a b c : ℕ) (tbl : List ℕ) (q : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C) (L1 : List ΓH)
    (x : ΓH) (hx' : x ≠ hm) (r : List ΓH) :
    handSt St.scan
        (cbTM.run ((pre3 a b c ++ trail tbl q).length + 1 + (C.length + 3))
          (hand 0 (read3Run a b c (trail tbl q ++ (hm :: (c0 :: (C ++ (hs :: L1))))) (x :: r))))
      = ⟨St.scan, L1, hs,
          C.reverse ++ (c0 :: (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)))⟩ := by
  rw [read_carry_hs a b c tbl q c0 hc0 C hC L1 x hx' r]
  rfl

/-! ## 2. 复合：读表 → 回程 → 应用转移 -/

/-- **一个转移周期（右移）**：读一项表 → 回程 → 走到配置段右墙 → 在当前位置写 `g'`、
头标右移一格（`hhd` 落到下一格首）。

步数 `(|pre3|+|trail|+1) + (|C|+3) + (2·|cellsL| + 2W + 5)`。 -/
theorem applyStep_right (a b c : ℕ) (tbl : List ℕ) (q : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C) (L1 : List ΓH)
    (x : ΓH) (hx' : x ≠ hm) (r : List ΓH)
    (W g' v u : ℕ) (vsL vsR : List ℕ)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W)
    (hP : C.reverse ++ [c0] = cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR) :
    (applyTM W g' Dir.right).run (2 * (cellsOf W vsL).length + 2 * W + 5)
      (handSt St.scan
        (cbTM.run ((pre3 a b c ++ trail tbl q).length + 1 + (C.length + 3))
          (hand 0 (read3Run a b c (trail tbl q ++ (hm :: (c0 :: (C ++ (hs :: L1))))) (x :: r)))))
      = ⟨St.halt, L1, hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)⟩ := by
  rw [read_carry_hand a b c tbl q c0 hc0 C hC L1 x hx' r]
  have htape : C.reverse ++ (c0 :: (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)))
      = cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r) := by
    have hY : C.reverse ++ (c0 :: (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)))
        = (C.reverse ++ [c0]) ++ (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)) := by
      rw [List.append_assoc, List.singleton_append]
    rw [hY, hP, List.append_assoc]
  rw [htape]
  exact applyTM_right W g' v u vsL vsR L1
    ((pre3 a b c ++ trail tbl q).reverse ++ x :: r) hW hWg hv

/-- **一个转移周期（不动）**：同上，但头标不挪（`Dir.stay`）。

步数 `(|pre3|+|trail|+1) + (|C|+3) + (2·|cellsL| + 2W + 4)`。 -/
theorem applyStep_stay (a b c : ℕ) (tbl : List ℕ) (q : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C) (L1 : List ΓH)
    (x : ΓH) (hx' : x ≠ hm) (r : List ΓH)
    (W g' v u : ℕ) (vsL vsR : List ℕ)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W)
    (hP : C.reverse ++ [c0] = cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR) :
    (applyTM W g' Dir.stay).run (2 * (cellsOf W vsL).length + 2 * W + 4)
      (handSt St.scan
        (cbTM.run ((pre3 a b c ++ trail tbl q).length + 1 + (C.length + 3))
          (hand 0 (read3Run a b c (trail tbl q ++ (hm :: (c0 :: (C ++ (hs :: L1))))) (x :: r)))))
      = ⟨St.halt, L1, hs,
          cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR
            ++ hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)⟩ := by
  rw [read_carry_hand a b c tbl q c0 hc0 C hC L1 x hx' r]
  have htape : C.reverse ++ (c0 :: (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)))
      = cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r) := by
    have hY : C.reverse ++ (c0 :: (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)))
        = (C.reverse ++ [c0]) ++ (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)) := by
      rw [List.append_assoc, List.singleton_append]
    rw [hY, hP, List.append_assoc]
  rw [htape]
  exact applyTM_stay W g' v u vsL vsR L1
    ((pre3 a b c ++ trail tbl q).reverse ++ x :: r) hW hWg hv

/-- **一个转移周期（左移）**：头标左移一格（`hhd` 落到上一格首），
配置段最右格的值 `w` 重新封成头格。

步数 `(|pre3|+|trail|+1) + (|C|+3) + (2·|cellsL'| + 2W + 4)`。 -/
theorem applyStep_left (a b c : ℕ) (tbl : List ℕ) (q : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C) (L1 : List ΓH)
    (x : ΓH) (hx' : x ≠ hm) (r : List ΓH)
    (W g' v u w : ℕ) (vsL' vsR : List ℕ)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W)
    (hne0 : vsL' ≠ [])
    (hP : C.reverse ++ [c0]
      = cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR) :
    (applyTM W g' Dir.left).run (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4)
      (handSt St.scan
        (cbTM.run ((pre3 a b c ++ trail tbl q).length + 1 + (C.length + 3))
          (hand 0 (read3Run a b c (trail tbl q ++ (hm :: (c0 :: (C ++ (hs :: L1))))) (x :: r)))))
      = ⟨St.halt, L1, hs,
          cellsOf W vsL' ++ headcell W w ++ cell W g' ++ cell W u ++ cellsOf W vsR
            ++ hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)⟩ := by
  rw [read_carry_hand a b c tbl q c0 hc0 C hC L1 x hx' r]
  have htape : C.reverse ++ (c0 :: (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)))
      = cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r) := by
    have hY : C.reverse ++ (c0 :: (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)))
        = (C.reverse ++ [c0]) ++ (hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r)) := by
      rw [List.append_assoc, List.singleton_append]
    rw [hY, hP, List.append_assoc]
  rw [htape]
  exact applyTM_left W g' v u w vsL' vsR L1
    ((pre3 a b c ++ trail tbl q).reverse ++ x :: r) hW hWg hv hw hne0

/-! ## 3. 步数闭式（`C + 系数·S`，不是 big-O） -/

/-- **串接步数**：读表 + 回程 + 走配置段 + 应用转移，全写成线性闭式
（`S := |cellsL|` 的系数是 `2`，其余都是加性常数）。 -/
theorem applyStepSteps (a b c : ℕ) (tbl : List ℕ) (q : ℕ)
    (C : List ΓH) (W : ℕ) (vsL : List ℕ) :
    ((pre3 a b c ++ trail tbl q).length + 1 + (C.length + 3))
        + (2 * (cellsOf W vsL).length + 2 * W + 5)
      = ((a + 1) + (b + 1) + (c + 1) + skipSteps (tbl.take q) + q + 1)
        + (C.length + 3) + (2 * (cellsOf W vsL).length + 2 * W + 5) := by
  rw [carrySteps]

/-- 同上的右移版（`2W + 4`）。 -/
theorem applyStepSteps_stay (a b c : ℕ) (tbl : List ℕ) (q : ℕ)
    (C : List ΓH) (W : ℕ) (vsL : List ℕ) :
    ((pre3 a b c ++ trail tbl q).length + 1 + (C.length + 3))
        + (2 * (cellsOf W vsL).length + 2 * W + 4)
      = ((a + 1) + (b + 1) + (c + 1) + skipSteps (tbl.take q) + q + 1)
        + (C.length + 3) + (2 * (cellsOf W vsL).length + 2 * W + 4) := by
  rw [carrySteps]

end ApplyCompose
end PvsNP

#print axioms PvsNP.ApplyCompose.cfgWalk
#print axioms PvsNP.ApplyCompose.read_carry_hs
#print axioms PvsNP.ApplyCompose.applyStep_right
#print axioms PvsNP.ApplyCompose.applyStep_stay
#print axioms PvsNP.ApplyCompose.applyStep_left
#print axioms PvsNP.ApplyCompose.applyStepSteps
