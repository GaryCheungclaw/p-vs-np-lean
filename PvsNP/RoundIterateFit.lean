import PvsNP.RoundIterate
import PvsNP.RoundRegionReset

/-!
# P33 A6 —— `RoundIterateFit`：把 `rstTM` / `loop2TM` 的按圈记账塞进 `RoundIterate` 的族槽位

## 交的是什么

`RoundIterate.roundIterate_run` 的槽位是**固定右带**：

```
(reg : List ΓH)
h : ∀ r, R.run (cost r) (wallEntry s (roundIterate r p) reg) = wallEntry s (roundIterate (r+1) p) reg
```

`reg` 在命题里是**一个常量**，被所有圈共用。真回合不可能满足它：`RoundLoopFull.swapRig_run`
每圈都把 `cell a ++ headcell b` 改成 `headcell a ++ cell b`（首符号 `hz ↦ hhd`），右带每圈都不一样。
所以本文件把槽位换成 **D 型族槽位**（`reg : ℕ → List ΓH`，逐圈给），再拿真机
`RoundRegionReset.loop2TM` / `trip2_run` 实例化，给出 `K` 圈真机的整段主定理。

## 接口事实（照实说）

* `RoundIterate.lean` 里**没有**族版；`roundIterate_run` 把 `reg` 写死在命题里，
  族版**推不出来**（`reg` 是字面常量，不能随 `r` 变）。
* 最小改动是：把 `roundIterate_run` 的 `(reg : List ΓH)` 换成 `(reg : ℕ → List ΓH)`，
  `wallEntry s ... reg` 换成 `wallEntry s ... (reg r)` / `(reg (r+1))` —— 两处，`h` 与结论各一处。
  **本文件不改那个文件**，而是把族版独立证出来（§1），骨架直接吃
  `RoundRegionReset.loopK_family_run`（同一条 `costSum` 记账）。
* 于是 `roundIterate_run` 变成族版的**特例**（`reg` 取常函数），见 `roundIterate_run_of_family`。

## 交付

| 内容 | 定理 |
|---|---|
| ① 族槽位版主定理（`reg : ℕ → List ΓH` 逐圈给） | `roundIterate_family_run` |
| ①′ 闭式收口（`K ≥ 1` ⇒ 左带 `stateIn (n+q-k) k k`） | `roundIterate_family_run_closed` |
| ①″ 不动点版（三元组第三 = 第二，`roundIterate r p = p`） | `roundIterate_family_run_fixed` |
| ② 固定右带版 = 族版的特例（接口对账） | `roundIterate_run_of_family` |
| ③ `K` 圈真机整段主定理（`K · trip2Steps`，逐圈右带按族给） | `loop2TM_K_iterate` |
| ③′ 闭式（带子逐字不动；`K·(4nL+6W+19)`） | `loop2TM_K_closed`、`loop2TM_K_closed_explicit` |
| ③″ 接参数区（`pRegionC ↦ pRegion`，同 `rounds_full_shape`） | `loop2TM_K_shape` |
| ④ `decide` 小例 `W = 2, K = 2`（62 步真跑） | `loop2TM_demo_two`、`loop2TM_demo_two_raw` |
| ⑤ 步数工具 | `costSum_const` |

零 sorry、零 admit；不改任何已绿件。
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace PvsNP
namespace RoundIterateFit

open PvsNP.HeadTM3
open PvsNP.ApplyTM (cellsOf cell headcell)
open PvsNP.RoundDrv (stateIn)
open PvsNP.RoundIterate (roundIterate roundIterate_zero roundIterate_closed_explicit
  roundIterate_canonical wallEntry)
open PvsNP.RoundRegionReset (loop2TM trip2Steps trip2Steps_eq trip2_run)

/-! ## 0. 步数工具 -/

/-- 常成本 `K` 圈的总步数：`costSum (fun _ => c) K = K * c`。 -/
theorem costSum_const (c K : ℕ) : PvsNP.StepLoopH.costSum (fun _ => c) K = K * c := by
  induction K with
  | zero =>
    show PvsNP.StepLoopH.costSum (fun _ => c) 0 = 0 * c
    rw [PvsNP.StepLoopH.costSum, Nat.zero_mul]
  | succ K ih =>
    show PvsNP.StepLoopH.costSum (fun _ => c) K + (fun _ => c) K = (K + 1) * c
    rw [ih]; ring

/-! ## 1. 族槽位版：`reg : ℕ → List ΓH` 逐圈给 -/

/-- **① 族槽位主定理**。每一圈的事实由 `h` 逐圈供给：第 `r` 圈从
`wallEntry (st r) (roundIterate r p) (reg r)` 走 `cost r` 步，落到
`wallEntry (st (r+1)) (roundIterate (r+1) p) (reg (r+1))`。
则 `costSum cost K` 步后停在**第 `K` 圈入口**，右带是 `reg K`（逐圈自己那份）。

与 `RoundIterate.roundIterate_run` 的唯一差别：`reg` 是族不是常量。骨架吃
`RoundRegionReset.loopK_family_run`（同一条 `costSum` 记账，纯 `TM.run_add`）。 -/
theorem roundIterate_family_run {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (st : ℕ → Q)
    (p : ℕ × ℕ × ℕ) (reg : ℕ → List ΓH) (cost : ℕ → ℕ) (K : ℕ)
    (h : ∀ r, R.run (cost r) (wallEntry (st r) (roundIterate r p) (reg r))
      = wallEntry (st (r + 1)) (roundIterate (r + 1) p) (reg (r + 1))) :
    R.run (PvsNP.StepLoopH.costSum cost K) (wallEntry (st 0) p (reg 0))
      = wallEntry (st K) (roundIterate K p) (reg K) :=
  PvsNP.RoundRegionReset.loopK_family_run R st
    (fun r => stateIn (roundIterate r p).1 (roundIterate r p).2.1 (roundIterate r p).2.2)
    reg cost K (fun r _ => h r)

/-- **①′ 族槽位闭式**：`K ≥ 1` 圈后左带逐字 = `stateIn (n+q-k) k k`，右带 = `reg K`。 -/
theorem roundIterate_family_run_closed {Q : Type} [DecidableEq Q] (R : TM Q ΓH)
    (st : ℕ → Q) (n q k : ℕ) (reg : ℕ → List ΓH) (cost : ℕ → ℕ)
    (h : ∀ r, R.run (cost r) (wallEntry (st r) (roundIterate r (n, q, k)) (reg r))
      = wallEntry (st (r + 1)) (roundIterate (r + 1) (n, q, k)) (reg (r + 1)))
    (K : ℕ) (hK : 1 ≤ K) :
    R.run (PvsNP.StepLoopH.costSum cost K) (wallEntry (st 0) (n, q, k) (reg 0))
      = ⟨st K, stateIn (n + q - k) k k, hs, reg K⟩ := by
  rw [roundIterate_family_run R st (n, q, k) reg cost K h,
    roundIterate_closed_explicit K n q k hK]
  rfl

/-- **①″ 不动点版**：三元组已在正规形（`p.2.1 = p.2.2`）时 `roundIterate r p = p`，
每圈的入口带形**逐圈同一份**（这正是 `loop2TM` 的形状：区域复位后带子回到入口形）。
`h` 只需对 canonical 带形给一次（用 `∀ r` 说也成）。 -/
theorem roundIterate_family_run_fixed {Q : Type} [DecidableEq Q] (R : TM Q ΓH)
    (st : ℕ → Q) (p : ℕ × ℕ × ℕ) (hp : p.2.1 = p.2.2) (reg : ℕ → List ΓH)
    (cost : ℕ → ℕ) (K : ℕ)
    (h : ∀ r, R.run (cost r) (wallEntry (st r) p (reg r))
      = wallEntry (st (r + 1)) p (reg (r + 1))) :
    R.run (PvsNP.StepLoopH.costSum cost K) (wallEntry (st 0) p (reg 0))
      = wallEntry (st K) p (reg K) := by
  have hfam : ∀ r, R.run (cost r) (wallEntry (st r) (roundIterate r p) (reg r))
      = wallEntry (st (r + 1)) (roundIterate (r + 1) p) (reg (r + 1)) := by
    intro r
    rw [roundIterate_canonical p hp r, roundIterate_canonical p hp (r + 1)]
    exact h r
  simpa only [roundIterate_canonical p hp K] using
    roundIterate_family_run R st p reg cost K hfam

/-- **② 接口对账**：`RoundIterate.roundIterate_run` 的固定右带槽位 = 族版取常函数。
即旧接口是族版的**特例**，族版是严格更宽的槽位。 -/
theorem roundIterate_run_of_family {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q)
    (reg : List ΓH) (n q k : ℕ) (cost : ℕ → ℕ)
    (h : ∀ r, R.run (cost r) (wallEntry s (roundIterate r (n, q, k)) reg)
      = wallEntry s (roundIterate (r + 1) (n, q, k)) reg) (K : ℕ) :
    R.run (PvsNP.StepLoopH.costSum cost K) (wallEntry s (n, q, k) reg)
      = wallEntry s (roundIterate K (n, q, k)) reg :=
  roundIterate_family_run R (fun _ => s) (n, q, k) (fun _ => reg) cost K
    (fun r => h r)

/-! ## 2. `loop2TM` 的逐圈事实（吃 `trip2_run`） -/

/-- 真机回路的常标签 `inl (inl scan)`（每圈都一样）。 -/
def loopLabel : Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RoundRegionReset.RS :=
  Sum.inl (Sum.inl WallHeadH.WH1.scan)

/-- **③ 逐圈事实**：`loop2TM` 跑 `trip2Steps` 步，把三元组 `(n,k,k)`（正规形）原样留在原地 ——
左带 `stateIn n k k` 逐字不动、右带 `cellsOf W vsL ++ cell W a ++ headcell W b ++ rest` 逐字不动、
标签回到 `inl (inl scan)`。这就是族槽位要的 `h`（`reg` 取常函数）。 -/
theorem loop2TM_family_step (W a b n k : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest : List ΓH) (r : ℕ) :
    loop2TM.run (trip2Steps W (cellsOf W vsL).length)
      (wallEntry loopLabel (roundIterate r (n, k, k))
        (cellsOf W vsL ++ cell W a ++ headcell W b ++ rest))
    = wallEntry loopLabel (roundIterate (r + 1) (n, k, k))
        (cellsOf W vsL ++ cell W a ++ headcell W b ++ rest) := by
  rw [roundIterate_canonical (n, k, k) rfl r,
    roundIterate_canonical (n, k, k) rfl (r + 1)]
  exact trip2_run W a b ha hb vsL rest (stateIn n k k)

/-! ## 3. `K` 圈真机整段主定理 -/

/-- **③ `K` 圈真机主定理（族槽位实例）**：入口
`wallEntry scan (n,k,k) (fun _ => 入口右带)`，`costSum (fun _ => trip2Steps) K` 步后
落在 `wallEntry scan (roundIterate K (n,k,k)) (fun _ => 入口右带)` ——
**三元组按圈记账**（本机是不动点，所以 `roundIterate K (n,k,k) = (n,k,k)`），
右带作为族 `ℕ → List ΓH` 逐圈给（本机取常函数，因为是空间中性的复位机）。 -/
theorem loop2TM_K_iterate (W a b n k : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest : List ΓH) (K : ℕ) :
    loop2TM.run (PvsNP.StepLoopH.costSum
        (fun _ => trip2Steps W (cellsOf W vsL).length) K)
      (wallEntry loopLabel (n, k, k)
        (cellsOf W vsL ++ cell W a ++ headcell W b ++ rest))
    = wallEntry loopLabel (roundIterate K (n, k, k))
        (cellsOf W vsL ++ cell W a ++ headcell W b ++ rest) :=
  roundIterate_family_run loop2TM
    (fun (_ : ℕ) => loopLabel) (n, k, k)
    (fun (_ : ℕ) => cellsOf W vsL ++ cell W a ++ headcell W b ++ rest)
    (fun _ => trip2Steps W (cellsOf W vsL).length) K
    (loop2TM_family_step W a b n k ha hb vsL rest)

/-- **③′ `K` 圈闭式（入口形 → 出口形逐字）**：`K ≥ 1` 圈后带子**逐字回到入口形**
（左带 `stateIn n k k`、右带原样、标签回 `inl (inl scan)`），步数 `K · trip2Steps`。 -/
theorem loop2TM_K_closed (W a b n k : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest : List ΓH) (K : ℕ) (_hK : 1 ≤ K) :
    loop2TM.run (K * trip2Steps W (cellsOf W vsL).length)
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn n k k, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn n k k, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
  rw [← costSum_const (trip2Steps W (cellsOf W vsL).length) K]
  show loop2TM.run (PvsNP.StepLoopH.costSum (fun _ => trip2Steps W (cellsOf W vsL).length) K)
      (wallEntry loopLabel (n, k, k) (cellsOf W vsL ++ cell W a ++ headcell W b ++ rest))
    = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn n k k, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
  rw [loop2TM_K_iterate W a b n k ha hb vsL rest K,
    roundIterate_canonical (n, k, k) rfl K]
  rfl

/-- **③′ 步数显式**：`K` 圈 = `K · (4·nL + 6·W + 19)` 步。 -/
theorem loop2TM_K_closed_explicit (W a b n k : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest : List ΓH) (K : ℕ) (hK : 1 ≤ K) :
    loop2TM.run (K * (4 * (cellsOf W vsL).length + 6 * W + 19))
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn n k k, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn n k k, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
  rw [← trip2Steps_eq W (cellsOf W vsL).length]
  exact loop2TM_K_closed W a b n k ha hb vsL rest K hK

/-- **③″ 接参数区**（同 `RoundIterate.rounds_full_shape` 的右带形状）：右带
`… ++ hm :: (pRegionC W g' 0 k dir ++ hz :: rest)` 跑 `K` 圈后参数区变成
`pRegion W g' k dir`（`pRegionC_zero` 的同一句），其余逐字不动。 -/
theorem loop2TM_K_shape (W a b g' n k : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest : List ΓH) (K : ℕ) (hK : 1 ≤ K) :
    loop2TM.run (K * trip2Steps W (cellsOf W vsL).length)
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn n k k, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b
          ++ hm :: (PvsNP.RearmCountLoop.pRegionC W g' 0 k Dir.right ++ hz :: rest)⟩
    = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn n k k, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b
          ++ hm :: (PvsNP.UniformStep.pRegion W g' k Dir.right ++ hz :: rest)⟩ := by
  rw [loop2TM_K_closed W a b n k ha hb vsL
      (hm :: (PvsNP.RearmCountLoop.pRegionC W g' 0 k Dir.right ++ hz :: rest)) K hK,
    PvsNP.RearmCountLoop.pRegionC_zero]

/-! ## 4. `decide` 小例：`W = 2`、`K = 2` 真跑 -/

/-- **④ `decide` 真跑**：`W = 2`、`a = b = 0`、`n = k = 0`、右带 `[hz,ho,hhd,ho]`（= `cell 2 0 ++ headcell 2 0`）、
左带 `stateIn 0 0 0 = [hz,hz,ho]`，`K = 2` 圈 = `62` 步（`2 · trip2Steps 2 0 = 2 · 31`），
带子与标签逐字回到入口。 -/
theorem loop2TM_demo_two :
    loop2TM.run 62
      (⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn 0 0 0, hs,
        cellsOf 2 ([] : List ℕ) ++ cell 2 0 ++ headcell 2 0 ++ []⟩ :
        Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RoundRegionReset.RS) ΓH)
    = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn 0 0 0, hs,
        cellsOf 2 ([] : List ℕ) ++ cell 2 0 ++ headcell 2 0 ++ []⟩ := by
  decide

/-- **④′ 同一条从主定理出**（不靠 `decide` 的 62 步，靠 `K 圈` 定理 + 11 步的 `decide` 前提）。 -/
theorem loop2TM_demo_two_raw :
    loop2TM.run (2 * trip2Steps 2 (cellsOf 2 ([] : List ℕ)).length)
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn 0 0 0, hs,
        cellsOf 2 ([] : List ℕ) ++ cell 2 0 ++ headcell 2 0 ++ []⟩
    = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), stateIn 0 0 0, hs,
        cellsOf 2 ([] : List ℕ) ++ cell 2 0 ++ headcell 2 0 ++ []⟩ :=
  loop2TM_K_closed 2 0 0 0 0 (by decide) (by decide) [] [] 2 (by decide)

/-! ## 5. 公理核对 -/

#print axioms PvsNP.RoundIterateFit.costSum_const
#print axioms PvsNP.RoundIterateFit.roundIterate_family_run
#print axioms PvsNP.RoundIterateFit.roundIterate_family_run_closed
#print axioms PvsNP.RoundIterateFit.roundIterate_family_run_fixed
#print axioms PvsNP.RoundIterateFit.roundIterate_run_of_family
#print axioms PvsNP.RoundIterateFit.loop2TM_family_step
#print axioms PvsNP.RoundIterateFit.loop2TM_K_iterate
#print axioms PvsNP.RoundIterateFit.loop2TM_K_closed
#print axioms PvsNP.RoundIterateFit.loop2TM_K_closed_explicit
#print axioms PvsNP.RoundIterateFit.loop2TM_K_shape
#print axioms PvsNP.RoundIterateFit.loop2TM_demo_two
#print axioms PvsNP.RoundIterateFit.loop2TM_demo_two_raw

end RoundIterateFit
end PvsNP
