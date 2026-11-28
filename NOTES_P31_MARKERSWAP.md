# NOTES — P31 第十七棒 A：`MarkerSwapH`（搬标记机 `mswapTM`）

起点 `9d57e5c`（全绿 3485 jobs）。本轮新增 `PvsNP/MarkerSwapH.lean` + `PvsNP.lean`/`Audit.lean` 各一行登记。
**不改任何已绿件**，零 sorry、零 admit。

## 1. 补的是哪条腿

`RoundIterate` §6 如实交代的第三处几何缺口：

```
一圈出口（WallRoundH）：cell W g' ++ headcell W u     标记 hhd 在 u 块
下一圈入口（RoundIterate）：headcell W v ++ cell W u   标记要在 v 块
两块只差首符号（cell = hz :: cbody, headcell = hhd :: cbody）
⇒ 缺一条：cell W a ++ headcell W b   ↦   headcell W a ++ cell W b
```

本轮把这条腿造成**一台真机器**，并给出闭式步数 `2W + 2`。带形是空间中性的
（符号一个不多不少，只是两块首符号对调），与 `marker_swap_length` 的对账一致。

## 2. 机器（`W` / `a` / `b` 都不在状态里）

```
入口  左带 L | 头压 hz | 右带 cbody a ++ hhd :: (cbody b ++ R)
 ① 1  读 hz → 写 hhd、右移 → 2         （a 块首格打标记）
 ② 2  读 ho/hz → 原样写回、右移；撞 hhd → 写 hz、原地 → 3
 ③ 3  读 ho/hz → 原样写回、左移；撞 hhd → 原地停（accept 0）
出口  左带 L | 头压 hhd | 右带 cbody a ++ hz :: (cbody b ++ R)
```

* **一致性**：格宽 `W` 只在带上（块首 `hz`/`hhd`、块体 `ho`/`hz`），机器靠走来数 ——
  与 `UniformCell` 同一条原则（`W` 不进 δ，也不进状态）。
* 状态：`0` accept、`4` reject（读错符号一律 `4`）。
* 步数 `mswapSteps W = 2W + 2`：`1`（打标记）+ `W-1`（跨 `cbody a`）+ `1`（抹 b 首格）
  + `W`（退回 a 块首）+ `1`（停机）。

## 3. 交付表

| 内容 | 定理/定义 |
|---|---|
| 机器 / 步数 / 不停机 | `mswapTM`、`mswapSteps`、`mswap_not_halted` |
| 转移查表 + 单步形态 | `msδ_*`、`step_S` / `step_R` / `step_L` |
| 走段（混合 `ho`/`hz`） | `ms_scan_right_aux`、`ms_scan_left_aux` |
| ① 分块版 | `mswap_run_split`（入口 `ho :: (Z ++ hhd :: C)`，`2|Z|+6` 步） |
| ① 主定理 | `mswap_run`（`cell a ++ headcell b ↦ headcell a ++ cell b`，`2W+2` 步） |
| ① 出口投影 / 整串 | `mswap_out_shape`、`mswap_tapeStr`（= `L.reverse ++ headcell a ++ cell b ++ R`） |
| `decide` 复验 | `mswap_demo`（`W=2`、`a=b=0`，真跑 6 步）、`mswap_demo_raw` |
| 空间界 | `mswap_space`（`totalLen ≤ 入口 + T`） |
| ② 接口 | `mswapTape`、`mswapTape_spec`、`roundEntryTape`/`roundExitTape`、`roundIterate_with_mswap`、`roundIterate_with_mswap_chain`、`roundsWithSwapCost` |

## 4. ② 接口为什么在「带子三元组」上说

搬标记机状态类型是 `ℕ`，整圈机是任意 `Q` ⇒ **k 次交替不是一台固定机上的 `TM.run` 幂**。
所以 ② 把状态标签抽掉，只对 `(left, head, right)` 记账（`tape3`），每段仍是真机器真跑：

* 圈段：`hR : tape3 (R.run (cost v) entry_v) = roundExitTape (next v)`（调用方给，机器级）；
* 搬标记段：`mswapTape` **由 `mswapTM` 真跑 `mswapSteps W` 步定义**，`mswapTape_spec` 是
  `mswap_run` 的推论 —— 不是空口断言。

结论：`mswapTape (roundExitTape (next^[K] v0)) = roundEntryTape (next^[K] v0)`，
即「跑完第 K 圈、搬完标记」逐字回到入口族（`roundEntryTape`，标记在 `v` 块）。
装配成一台整圈机时用 `PvsNP/Seq.lean` 的 `TM.seq`（`seq_run_accept_from'`）把两段接起来，
状态由装配层重贴 —— 这是留给最终装配的一步，本文件不假装做了。

## 5. 下一步（留给装配）

1. 把「墙 → 模拟区」与「模拟区 → 墙」两条走头腿建出来（搬标记的入口要求在模拟区首格，
   而一圈机的入口头在墙上 `hs`）——这是第四处几何缺口；
2. 用 `TM.seq` 串成一台整圈机，接口直接吃 `RoundIterate.roundIterate_run`
   （per-round `run` 等式已经在我们这条 `hR` 的位置上）。

## 6. gate（`tools/gate.sh`）

* 1/3 全量构建：绿，**3488 jobs**（起 3485，+3 = 本文件 + `PvsNP.lean`/`Audit.lean` 重编）；
* 2/3 公理审计：干净，**1258 条定理**全在白名单（`propext` / `Quot.sound` / `Classical.choice`），
  仍 4 条 `sorryAx` = 已知 `Collapse`/`Main` 两处真 sorry 的下游；
* 3/3 文档核对：**1 条假声称，但不是本轮引入** ——
  `PvsNP/PhaseNoHalt.lean:38` 写了 `` `rearmLoop_exit_nh` ``（真实声明是 `rearmLoop_exit`，
  出自 `83125b7` 另一条线）。按「不改已绿件」规矩本轮不动它，留给那条线或装配轮顺手改一字符。
  本文件自身文档核对通过。
