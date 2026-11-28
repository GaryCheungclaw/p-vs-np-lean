# P31 第十五棒 A —— `WallRoundH`：从墙到墙的完整一圈（交接卡）

模块：`PvsNP/WallRoundH.lean`（namespace `PvsNP.WallRoundH`）。起点 `7bbfa4b`（3483 jobs 全绿）。
零 sorry、零 admit；公理 `propext / Quot.sound`（`wallToWall_run` 另带 `Classical.choice`，来自
`roundFull3_run` 内部，白名单内）。gate 三项过：3484 jobs / 1216 条定理 / 文档 OK。

## 交付了什么

| 定理 | 动作 | 步数 |
|---|---|---|
| `retTM` + `retWalk` | 空手左行回墙（一字不写），左穿任意表撞 `hs` 停 | `\|A\| + 2` |
| `markTrip_run` | ② 墙 → 块首 → 标块 `hw^q'' ↦ hj^q''`，停在块尾 `ho` | `(\|cells\|+W+g'+5) + (q''+1)` |
| `retRun` | ③ 块尾 → 空手回墙，块仍是 `hj^q''`，整条带摊回右侧 | `\|cells\|+W+g'+q''+6` |
| `rearmTrip_run` | ④ 收数（`RearmLoopFull.rearmLoopFull_run` 原样引用） | `q''*(2*(…) + 2q'+21) + (2*(…)+9+1+(2q''+2q'+9))` |
| `wallToWall_run` | 整圈：① 回合 ▸ ② 标块 ▸ ③ 回墙 ▸ ④ 收数，四段形状逐字对账 | 四段之和 |
| `wallToWall_region` | 出口参数区 `pRegionC W g' 0 q'' d = pRegion W g' q'' d`（下一圈入口） | — |

## 如实报告：两处几何对不上（都没硬凑）

1. **标块腿的位置**。`markVerify_wp` 出口读头在**块尾**、带子卷在左带；`roundFull3_run` /
   `rearmLoop_run` / `rearmLoop_exit` 都要求「读头在墙 `hs`、整条带子在右侧」。所以标块腿
   **不能**排在回合腿之前，**也不能**排在那两腿之后（那时块已被复原成 `hw^q''`，而
   `rearmLoop_run` 的入口带形 `pRegionC W g' q'' 0` 要的是 `hj^q''`）。唯一自洽的顺序是
   **回合 →（去程+标块）→ 空手回墙 → 收数+收尾**。任务卡上写的
   「walkToBlock → markVerify → roundFull3 → rearmLoop → walkBack」在几何上不成立；
   本文件按自洽顺序交，并在 `wallToWall_run` 的文档里写明。

2. **回墙腿必须「不写回」（差一格 δ）**。`WalkPosH.walkBack_run` 左行时顺手把
   `hj^q'' ↦ hw^q''` 复原——标就没了。可 `wpTM` 的 δ 里 `unm0` 只有一条
   `(.unm, g, Dir.left)`，而 `unm` 见 `hj` 必写 `hw`、见非 `hj` 又只 `stay` 转 `back`：
   **`wpTM` 无法「不写回」地左穿计数块**。最小改法：把「转身 + 空手左行」独立成三态小机
   `retTM`（`turn` 原地交棒、`walk` 见 `hs` 停 / 其余左移原样写回、`done` 停机），
   带子与 `wpTM` 出口逐字相接（`WS.unm0 ↔ RT.turn`）。**没改任何已绿件。**

## 交接（只有状态标签不同，左带/读头/右带逐字）

| 处 | 前机出口 | 后机入口 | 靠什么对齐 |
|---|---|---|---|
| ①→② | `Sum.inr RSt.done` | `WS.scan` | 出口右带 = `S' ⊕ hm :: pRegion W g' q'' Dir.right` |
| ②→③ | `WS.unm0` | `RT.turn` | 左带 `hj^q'' ++ readyLeft`、读头 `ho` |
| ③→④ | `RT.done` | `Sum.inl CS.arm` | `stateOut n q q'' = rearmTape 0 q'' (n+q)`（`stateOut_eq_rearmTape`）|

## `roundFull3_run` 的两条前提

`h1nh`（`patchSymFrom` 逐相位不落 `PS.halt`）、`h2nh`（`setStateFrom` 逐相位不落
`SSt.done`）在仓库里还没有（C 线 `RoundSystemReal` 已如实记录）。本文件**原样收成前提**，
不额外造账。

## 判据

* `lake build`：3484 jobs 全绿。
* `lake env lean Audit.lean`：1216 条定理，公理全在白名单（4 条 `sorryAx` 是既有的封顶层）。
* `tools/gate.sh`：1/3、2/3、3/3 全过（351 files，no false claims）。

## 下一棒可能的接法

`wallToWall_run` 的出口 = `stateIn (n+q-q'') q'' q''` + `pRegion W g' q'' d`，即**入口同形**
（三元组滚动 `(n,q,q') ↦ (n+q-q'', q', q'')`）。要做「整圈迭代 k 次」，只需把这条定理
按 `(n+q-q'')` 递归喂回去（前提 `q'' ≤ n+q` 每圈都要给；`h1nh`/`h2nh` 每圈各自要给）。
`Reemit2H`（B 线）负责把状态段里的程数重发回参数区——那一环接上后，整圈就能闭环迭代。
