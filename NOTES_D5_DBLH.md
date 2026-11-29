# NOTES_D5_DBLH · D5 交接卡（Horner 的 A 槽位：`dblH`，2026-11-29）

**一句话**：D4 留的 A 槽位（`hw^n ↦ hw^m`）填上了 `m = 2n`——`ΓH` 上的单带一元加倍机
`dblH`，端到端跑出 `polyEval [0,2] n = 2n`。零 sorry，公理 ⊆ `[propext, Quot.sound]`。

## 交付物

| 文件 | 内容 |
|---|---|
| `PvsNP/DblH.lean`（559 行） | `dblH : TM ℕ ΓH`（`hw^n ↦ hw^{2n}`）+ 主定理 `dblH_run` + 三个 `decide` |
| `PvsNP/HornerDouble.lean`（~80 行） | 在 `horner_chain` 契约上实例化 `A := dblH`，跑通 `polyEval [0,2] n = 2n` |

`dblH.lean` 的结构：
1. 单步骨架 `step_cfH / step_left / step_right / step_right_blank / step_stay / step_stay_blank`；
2. 逐条转移表 `d0_hw … d6`；
3. 三条通用走路引理：`walkR_to`（右行停在 `b`）、`walkR_blank`（右行到头空白）、
   `walkL_gen`（左行停在 `b`）、`rwR_const / rwR_self`（右行改写）；
4. 起始相 `phase0`（`hw^n ++ [hz] → C 1`，`n+3` 步）；
5. 轮 `cyc`（`C k → C (k+1)`，`4k+2` 步）+ `loop_aux`；
6. 收尾相 `fin1/fin2/fin3/finalphase`（`C n → hw^{2n} ++ [hz]`，`6n+2` 步）；
7. 主定理 `dblH_run`。

## 机器设计（不用计数器，用标记）

状态 `0..6` 干活，`9` 接受、`10` 拒绝；符号用 `ΓH` 现成的：`hs` 哨兵、`hm` 标记、`ho` 拷贝、`hz` 空白。

* 起始：块首 `hw → hs`（算「已计一个」），右行到块尾空白；
* 每轮：块尾空白写一个 `ho` 拷贝（`k → k+1`），再从左找回最右**未标记** `hw`，标 `hm`；
* 左边只剩 `hs`（所有 `hw` 都成了 `hm`）时：块 `hs hw^{n-k} hm^{k-1} ho^k ↦ hs hm^{n-1} ho^n`；
* 归一：`hm → hw`、`ho → hw`（留 `hs`），反向走到 `hs`，把 `hs → hw` 收尾（读头回块首）。

出口状态：`cfH 9 L (hw^{2n} ++ [hz])`（左带 `L` 原样）。

## 步数（如实，二次）

每轮 `4k+2` 步，`n-1` 轮：`Σ_{k=1}^{n-1}(4k+2) = 2n² - 2`。加起始 `n+3`、收尾 `6n+2`，
总 `dblSteps n = (n+3) + loopSteps n 1 (n-1) + (6n+2) = 2n² + 7n + 3`（`n ≥ 1`；`n = 0` 时 1 步）。
**是 `O(n²)`，不是线性**——`loopSteps` 是显式的递归计数（`def` 按剩余轮数结构递归），
`dblH_run` 用精确的 `dblSteps`，不假装线性。

## 硬边界：为什么链只在 `rest = []` 上成立

`dblH` 让块长大 `n` 格，会吃掉块尾那一个空白；要保住 `hz :: rest` 原样，就得把整段后缀
右移 `n` 格——**单带机在无哨兵时做不到**（`ShiftTM` 的注释 `NOTES_E2_SHIFT` 已写明：
任意 `S` 无哨兵右移不可行）。所以 `dblH_run` / `horner_double` 都写成「块尾只跟一个空白」
（`rest = []`）。这正是 `encU` 出口的天然形状，端到端 `polyEval [0,2]` 够用。
`rest` 非空的情形要另配「铺段/移位」件（D3/D4 交接卡里那个 materialize 缺口的同宗问题）。

## `polyEval [0,2] n = 2n` 整链真跑

`horner_double`（`HornerDouble.lean`）直接在 `horner_chain` 契约上实例化：
`horner_chain dblH n (2n) (dblSteps n) 9 [] (dblH_run n [hx])`，得
`tapeBits (decU.run (decUSteps 2n) (rehead (dblH.run (dblSteps n) (rehead (encU.run (encUSteps n) (markTM.step (hornerIn n []))))))) = hx :: 1^{2n}`。
三段转码（`markTM`/`encU`/`decU`）+ `dblH` 全真跑。步数账见 `horner_double_steps`：
`1 + (2n+1) + dblSteps n + (2·(2n)+1)`。`horner_double_one` 是 `n = 1` 的 `decide` 真跑。

## 判据

零 sorry、零 admit；`#print axioms dblH_run / horner_double` 只出 `[propext, Quot.sound]`。
`PvsNP/DblH.lean` 全文用 `lake env lean PvsNP/DblH.lean` 验绿；`HornerDouble.lean` 用
`lake env lean PvsNP/HornerDouble.lean` 验绿（依赖 `HornerUnary.olean`/`DblH.olean` 已生成）。

## 下一棒可接

* `dblH` 已把 `A := dblH` 接进 `horner_chain`；要 `polyEval` 更高次（`[a,b,c]` 等）可继续用
  `ArithTM.mulTM`，但需要「`hw^n` materialize 成 `o^..z` 段」的铺段件（本仓仍缺）。
* 要把 `rest` 非空做掉：需要一个带哨兵的「右移任意后缀」件（`ShiftTM.shiftRTM` 是现成的，
  但它要求段内无 `hs` 且有墙；接进 `hw` 块需要设计边界标记）。
