import PvsNP.FerryCoef
import PvsNP.ReencodeD23

/-!
# D49：系数路线总装（一条 `run` 从入口到 accept）

## 现场（D48 已绿）

三段硬件全齐：

| 段 | 定理 | 入口 → 出口 |
|---|---|---|
| ① 入口桥 | `InitBridgeWire.entryWire_run` | `roundIn a n L` → `cfH 2 (hread :: hw^a ++ L) (o^n ++ [hz])` |
| ② 搬运机 | `FerryCoef.ferry_run` | 上式 → `roundIn a n L` |
| ③ 重编码+总装 | `ReencodeD23.polyEvalArbitrary_run` | `roundIn a n L` → 自动 accept |

## 接缝（每处差几步 / 差什么重贴）

* **①→②**：`ferry_run` 的入口形 `cfH 2 (hread :: hw^a ++ L) (o^n ++ [hz])`
  与 `entryWire_run` 的出口**逐字相同**（状态 `2`、左带 `hread :: hw^a ++ L`、
  右带 `o^n ++ [hz]`）。**0 步、0 重贴**：`entryWire_ferry_run` 就是这一处直接复合。
* **②→③**：`ferry_run` 的出口就是 `roundIn a n L`，即 `polyEvalArbitrary_run`
  的入口本身。**0 步、0 重贴**。
* **①内部**：`initTM` 出口（取数流 `o/z`）与 `coeffTM` 入口由
  `InitBridge.pipeline_run_one` 直接串好，步数 `2*(a+n)+3 + (a+1)`（= `entryTotal`）。

## 本文件

1. `coefSteps`：整条名义总步数 = `entryTotal + ferrySteps + (accFK + n + 3)`。
2. `coefFront_run`：①②复合 = 恒等回 `roundIn a n L`（入口有去有回）。
3. `coefRun_run`：**整条逐字**（入口 `roundIn a n L` → 终态带子），显式各段步数。
4. `coefRun_out`：终态 acc 块 = `polyEval (cs.reverse ++ [a]) n`（交卷式）。
5. `coefRun_halted`：整条跑到自动 accept（`streamEnd.halted`）。
6. `decide` 小例：最小参数 `n = 0, cs = [], a = 0, L = []`。

判据：零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`；未改任何已有 `.lean`。
-/

namespace PvsNP
namespace CoefAssemble

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn)
open PvsNP.CoeffPerRound (runFK accFK hzPrefixFK accFK_eq_polyEval)
open PvsNP.CoeffStream (hread)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1000000

/-! ## 1. 整条名义总步数 -/

/-- 整条系数路线（①入口桥 + ②搬运 + ③重编码总装）的名义总步数。
注意 ③ 的前半 `runFK` 是「逐拍函数复合」而非单台 `run`，其步数另记在
`ReencodeD23.arbSteps`（= `iterStepsFK + (accFK + n + 3)`）；这里取
`polyEvalArbitrary_run` 实际调用的尾段步数 `accFK + n + 3`。 -/
def coefSteps (n : ℕ) (cs : List ℕ) (a : ℕ) : ℕ :=
  PvsNP.InitBridgeWire.entryTotal a n
    + PvsNP.FerryCoef.ferrySteps a n
    + (accFK n cs a + n + 3)

/-- 展开即定义（线性于各段）。 -/
theorem coefSteps_eq (n : ℕ) (cs : List ℕ) (a : ℕ) :
    coefSteps n cs a
      = PvsNP.InitBridgeWire.entryTotal a n
        + PvsNP.FerryCoef.ferrySteps a n
        + (accFK n cs a + n + 3) := rfl

/-! ## 2. ①②复合：入口有去有回（恒等试飞） -/

/-- **`coefFront_run`**：入口桥（`initTM` ▸ `coeffTM`，步数 `entryTotal a n`）
接搬运机（`ferryTM a`，步数 `ferrySteps a n`），从 `roundIn a n L` 出发仍回到
`roundIn a n L`。步账 = `entryTotal + ferrySteps`。 -/
theorem coefFront_run (a n : ℕ) (L : List ΓH) :
    (PvsNP.FerryCoef.ferryTM a).run (PvsNP.FerryCoef.ferrySteps a n)
        (PvsNP.CoeffStream.coeffTM.run (a + 1)
          (PvsNP.InitBridge.initTM.run (2 * (a + n) + 3) (roundIn a n L)))
      = roundIn a n L :=
  PvsNP.FerryCoef.entryWire_ferry_run a n L

/-- 同上，入口桥步数写成 `entryTotal - (a+1)` 口径。 -/
theorem coefFront_run_steps (a n : ℕ) (L : List ΓH) :
    (PvsNP.FerryCoef.ferryTM a).run (PvsNP.FerryCoef.ferrySteps a n)
        (PvsNP.CoeffStream.coeffTM.run (a + 1)
          (PvsNP.InitBridge.initTM.run (PvsNP.InitBridgeWire.entryTotal a n - (a + 1))
            (roundIn a n L)))
      = roundIn a n L :=
  PvsNP.FerryCoef.entryWire_ferry_steps a n L

/-! ## 3. 整条逐字：入口 → 终态带子 -/

/-- **`coefRun_run`**：整条系数路线，从第一拍入口 `roundIn a n L` 出发，
`①入口桥 ▸ ②搬运机 ▸ ③重编码总装` 一条链，落在自动 accept 前的终态带子上。
每段步数显式（`(2*(a+n)+3)`、`a+1`、`ferrySteps a n`、`accFK + n + 3`）。 -/
theorem coefRun_run (n : ℕ) (cs : List ℕ) (a : ℕ) (L : List ΓH) :
    PvsNP.StreamEnd.streamEnd.run (accFK n cs a + n + 3)
        (runFK n cs a
          ((PvsNP.FerryCoef.ferryTM a).run (PvsNP.FerryCoef.ferrySteps a n)
            (PvsNP.CoeffStream.coeffTM.run (a + 1)
              (PvsNP.InitBridge.initTM.run (2 * (a + n) + 3) (roundIn a n L)))))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate (accFK n cs a) hw
              ++ (hzPrefixFK n cs a ++ L))))) [] := by
  rw [coefFront_run]
  exact PvsNP.ReencodeD23.runFK_streamEnd n cs a L

/-- **`coefRun_out`**：同上终态，但 acc 块用多项式值写出
（`accFK n cs a = polyEval (cs.reverse ++ [a]) n`，交卷式带子）。 -/
theorem coefRun_out (n : ℕ) (cs : List ℕ) (a : ℕ) (L : List ΓH) :
    PvsNP.StreamEnd.streamEnd.run (accFK n cs a + n + 3)
        (runFK n cs a
          ((PvsNP.FerryCoef.ferryTM a).run (PvsNP.FerryCoef.ferrySteps a n)
            (PvsNP.CoeffStream.coeffTM.run (a + 1)
              (PvsNP.InitBridge.initTM.run (2 * (a + n) + 3) (roundIn a n L)))))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate
              (PvsNP.EvalPolyTM.polyEval (cs.reverse ++ [a]) n) hw
              ++ (hzPrefixFK n cs a ++ L))))) [] := by
  rw [coefFront_run, accFK_eq_polyEval n cs a]
  exact PvsNP.ReencodeD23.polyEvalArbitrary_run_out n cs a L

/-! ## 4. 整条自动判停 -/

/-- **`coefRun_halted`**：整条系数路线跑到 `streamEnd` 的自动 accept。 -/
theorem coefRun_halted (n : ℕ) (cs : List ℕ) (a : ℕ) (L : List ΓH) :
    PvsNP.StreamEnd.streamEnd.halted
      (PvsNP.StreamEnd.streamEnd.run (accFK n cs a + n + 3)
        (runFK n cs a
          ((PvsNP.FerryCoef.ferryTM a).run (PvsNP.FerryCoef.ferrySteps a n)
            (PvsNP.CoeffStream.coeffTM.run (a + 1)
              (PvsNP.InitBridge.initTM.run (2 * (a + n) + 3) (roundIn a n L)))))) := by
  rw [coefFront_run]
  exact PvsNP.ReencodeD23.polyEvalArbitrary_run n cs a L

/-! ## 5. `decide` 小例（最小参数 `n = 0, cs = [], a = 0, L = []`） -/

/-- ①②复合的最小 `decide`：`entryTotal 0 0 = 4`、`ferrySteps 0 0 = 4`。 -/
theorem decide_front_0_0 :
    (PvsNP.FerryCoef.ferryTM 0).run (PvsNP.FerryCoef.ferrySteps 0 0)
        (PvsNP.CoeffStream.coeffTM.run 1
          (PvsNP.InitBridge.initTM.run 3 (roundIn 0 0 [])))
      = roundIn 0 0 [] := by
  decide

/-- 整条最小 `decide`：`roundIn 0 0 []` 经 ①②（恒等）再经 ③ 的 `streamEnd 3` 步，
落在自动 accept 的终态 `⟨9, [hz, hx], hz, []⟩`。 -/
theorem decide_coefRun_0_0 :
    PvsNP.StreamEnd.streamEnd.run 3
        (runFK 0 [] 0
          ((PvsNP.FerryCoef.ferryTM 0).run (PvsNP.FerryCoef.ferrySteps 0 0)
            (PvsNP.CoeffStream.coeffTM.run 1
              (PvsNP.InitBridge.initTM.run 3 (roundIn 0 0 [])))))
      = cfH 9 [hz, hx] [] := by
  decide

#check @coefSteps
#print axioms coefFront_run
#print axioms coefRun_run
#print axioms coefRun_out
#print axioms coefRun_halted

end CoefAssemble
end PvsNP
