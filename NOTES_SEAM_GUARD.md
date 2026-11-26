# 接缝守卫审计（NOTES_SEAM_GUARD）

日期：2026-11-26 · 分支 `guard_261126` · 新模块 `PvsNP/SeamGuard.lean`

---

## 0. 一句话结论

`TM.seq` / `TM.run` **只检查「上一段进了接受态」，从不检查出口带子的形状**。
所以「看起来能接、其实接不上」的组合不会报错，只会**静默算错**。

盘点结果：**41 处接缝**（40 个机器组合 + 1 个通用 API 家族），外加 **112 处 `seq_round` 调用点**。

| 状态 | 处数 | 说明 |
|---|---|---|
| S1 逐字形状定理 | 6 | 有 `出口带子 = 入口带子` 定理 |
| S2 空白容忍（`Padded`） | 2 | 只差远端空白，演化一致已证 |
| S3 形状无关 | 1 | 下游不读那段，`∀ L0` 全称证明 |
| S4 类型强制 | ~30 | 走 `seq_round`：接错只能**编译错** |
| S5 裸奔 | 2 | `SeqTM.lean` 死代码同名 `seq`；`StepAJoin` 单参数 `example` |
| S6 已证接不上 | 8 处 / 13 条 | 全参数否定定理（或充要条件） |

**没有一处「裸奔 + 下游有真实依赖」。** 最危险的不是某条接缝，而是
**「重定义的轮机器不继承旧守卫」**（§5.1 详述）。

---

## 1. 为什么这件事比崩溃危险

崩溃/编译错会逼你看一眼。接错而机器照跑，则是**一条条真定理、一行行真 `run`，
描述一台不存在的机器**。实测（`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`）：

| 时刻 | 带子（左起，`<o>` 是读头） | 说明 |
|---|---|---|
| `t=0` 轮入口 | `s <o> o z w w \| s \| o o o z w \| …` | 状态格 `o o z w w`（q=1） |
| `t=263` 轮出口 | `s x x x z w s <o> o o z w o o o o z o o x w w s o o z` | 状态格成了 `x x x z w`，**状态被读成 3** |
| `t=264` 交接点 | 同上（状态换成 `roundTM.start`） | 状态**合法**，带子**不是**任何轮入口 |
| `t=284` 再跑 20 步 | `s x x x z w s x x x z w <o> o o o z o o x w w s o o z` | 机器继续把垃圾当真话写 |

`t=284` 就是任务里报的那条。它不是 bug 的**后果**；它是「接缝错了但没有闸门」的直接后果。

---

## 2. 判据：接缝的六种状态

| 代号 | 名字 | 含义 | 安全性 |
|---|---|---|---|
| **S1** | 逐字形状定理 | 有定理 `出口带子 = 入口带子`（四字段或 `.right`） | 安全，证明在 |
| **S2** | 空白容忍（`Padded`） | 只在远端多几格空白，且「演化一致」已证 | 安全（语义无害已证） |
| **S3** | 形状无关 | 下游机器**不读**接错那段，证明是全称（`∀ L0`） | 安全但**弱**：换下游立刻失效 |
| **S4** | 类型强制 | `seq_round` / `seq_run_append_cfg_free`：`N` 的入口带子是**实际**出口带子的投影 | 安全：接错 ⇒ 编译错 |
| **S5** | 裸奔 | 组合存在，没人证明/声明接得上；或只有单参数 witness | **危险** |
| **S6** | 已证接不上 | 有全参数否定定理（`∀ 参数, 出口 ≠ 入口`），或有充要条件 | 安全：机器可查地拒绝 |

**S4 是最常见的（112 处）**，也是审计的难点：它安全**不来自**形状定理，而来自
「`hrunN` 的唯一说法必须是实际带子」。代价是：**它不在文件里留下任何「已核查」的痕迹**，
于是下一个人看不出这里查过没有。

---

## 3. 盘点表

### 3.1 S1 —— 逐字形状定理（6 处）

| 接缝 | 定理 | 位置 |
|---|---|---|
| `oneStep ▸ phase12`（`joinTM`） | `handoff`（state/left/head/right 四字段）、`handoff_step`、`handoff_step_apply` | `ChainJoin.lean:116/126/132` |
| `mirrorWrite ▸ seekSlot`（`T9Loop2.roundTM`） | `mirrorWrite_seam` | `T9Loop2.lean:329` |
| 同上（`T9Loop4.roundTM`） | `mwOut_seam` | `T9Loop4.lean:450` |
| 同上（`T9Loop5.roundTM`，解耦参数版） | `mwGenOut_seam` | `T9Loop5.lean:315` |
| 一轮出口 ▸ 下一轮入口（`T9Loop5`） | `roundGen_feeds_next`（**全参数、无定点前提**） | `T9Loop5.lean:395` |
| 两轮 / 三轮串机（`T9Loop5`） | `cg_seam` / `cg_seam2` | `T9Loop5.lean:490/503` |
| 同上（`T9Loop4`，定点版 `m'=m`） | `round_tape_idem` → `c2_fix` / `c3_fix` | `T9Loop4.lean:~470–520` |

> **样板**：`T9Loop5` 把入口镜像格参数与出口状态解耦（`mir ≠ src`），于是
> `roundGenOut.right` 与 `roundGenIn W q src src` 右文**逐字相等**；
> 反面对照 `roundGen_needs_decoupling` 证明「不解耦就必接不上」。
> **`T9Loop5` 是 T9 这条线里唯一真闭环的一层**（`roundGen2_run` / `roundGen3_run`）。
>
> `T9Loop4` 走的是**定点路**（要求 `m' = m`），也合法，但需要调用方拿定点前提；
> `T9Loop5` 是它的减弱版（不需要定点）——**这才是正确的推广方向**。

### 3.2 S2 —— 空白容忍（2 处）

| 接缝 | 定理 | 位置 |
|---|---|---|
| `layoutTM` 出口 ▸ `oneStepIn` 入口（远端多一格空白，`p=0,q=1`） | `Padded` / `padded_step` / `padded_run` / `padded_run_state` | `LayoutTape.lean:56–149` |
| `EnumQuot` 的入口带空白版 | 复用同一套 `Padded` | `EnumQuot.lean` |

`Padded` 的价值：把「差一格空白」从**错误**降级为**已证的无害差异**
（`padded_run_state`：状态演化逐位相同）。比「假装相等」诚实得多。

### 3.3 S3 —— 形状无关（1 处，弱安全）

| 接缝 | 定理 | 位置 |
|---|---|---|
| 阶段 9▸10▸11 **不需要** `slotOut` 排布 | `tail3_run`（`∀ L0`，下游不读那段） | `StepBFree.lean` |

这条安全**只对当前下游成立**。把下游换成读那段带子的机器，立刻失效，且**不报错**。

### 3.4 S4 —— 类型强制（~30 处；112 个调用点 / 26 个文件）

`seq_round`：112 处调用；`seq_run_append_cfg_free`：5 处；`seq_run_accept_from'`：`EnumQuot` 等。代表：

| 组合 | 位置 |
|---|---|
| `stepA ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`（`oneStep`，5 层嵌套） | `StepOneStep.lean:632` |
| `eraseSlot ▸ (pushSlot ▸ copyRun)` | `StepOneStep.lean:414` |
| `sB1…sB5 ▸ backToSep`（`stepB`，5 条接缝） | `StepB.lean:70–80` |
| `stepB2 ▸ phase12`（`stepTM`） | `StepBAssemble.lean:645` |
| `readState ▸ (phaseFindHead ▸ backToSep)`（`phase12`） | `StepChain12.lean:39` |
| `copyRun ▸ markX ▸ copyRun ▸ markX ▸ copyRun`（`Carry`，6 处） | `Carry.lean:126–372` |
| `clearGap ▸ toGap ▸ skipZ k ▸ toGap`（`search5`） | `Search5Run.lean` |
| `m1 ▸ pullSeg ▸ markN ▸ …`（`bridge3`，4 条） | `GapBridge3.lean:44–53` |
| `walkX ▸ bridge3`（`link`） | `Link7.lean:202` |
| `skipF ▸ toGap`、`backSeg ▸ adv5`、`stepRight ▸ skipF` …（`Step1`，4 条） | `Step1.lean:43–52` |
| `skipF ▸ readDir`、`step1Lt ▸ dirPipe`（`Step1Dir`，2 条） | `Step1Dir.lean:41/243` |
| `skipZ ▸ readDirCore`（`readDir` / `readDirFromItem`，2 条） | `ReadDir.lean:149/233` |
| `restore ▸ backToSep`（`restoreBack`） | `RestoreBack.lean:36` |
| `stepRight ▸ skipZ`（`hitPath`） | `RoundBranch.lean:44` |
| `padBlankTM ▸ loopTM`（T7 收尾） | `EnumClose.lean:226` |
| `initWorkTM ▸ loopTM` | `EnumLoop.lean:1420` |

**为什么安全**：`seq_round` 的 `hrunN` 必须是
`N.run s ⟨N.start, c'.left, c'.head, c'.right⟩ = c''` —— 入口带子是 `c'` 的**投影**，
不是另建的参数化格局。想喂错带子，就得先证 `参数化入口 = c'.left/head/right`，
而那正是形状定理；证不出来就编译错。

### 3.5 S6 —— 已证接不上（8 处 / 13 条定理）

| # | 否定/充要定理 | 说什么 | 位置 |
|---|---|---|---|
| 1 | `T9Total.roundOut_ne_roundIn` | 轮出口 ≠ **任何**下一轮入口（全参数） | `T9Total.lean` §2 |
| 2 | `T9Total.roundOut_right_no_sep` | 入口 `preS` 恰好 1 个 `z`，出口 ≥ 2 | 同上 §2.1 |
| 3 | `T9Total.roundOut_cells_ne_inCells` | 出口格子串末格带 `x`，入口末格是普通格 | 同上 §2.2 |
| 4 | `StepBFinal.leftDest_ne_copyRunIn` | `dir=0` 左移后那些格**不能**复用 `copyRun`（全参数） | `StepBFinal.lean:349` |
| 5 | `EnumStrip.unreachable_loopEntry` | **任何机器** `M`、任何 `k`：`M.run k (M.init x)` 到不了指定形状 | `EnumStrip.lean:106` |
| 6 | `EnumStrip.unreachable_padEntry` | 同上（补空白版） | `EnumStrip.lean:127` |
| 7 | `T9Loop5.roundGen_needs_decoupling` | 不改参数就必接不上（解耦是必需的） | `T9Loop5.lean:402` |
| 8 | `T9Loop3.outCells_ne_inCells` | 只比格子串也不行（出口末格 `(a,false),(k,true)`） | `T9Loop3.lean:446` |
| 9 | `T9Loop3.skOut_right_ne_entry_right` | `skOut` 右文 ≠ 入口右文 | `T9Loop3.lean:489` |
| 10 | `T9Loop3.hlink_false` | 「每趟出口 = 下一趟入口」这个前提**不可满足** | `T9Loop3.lean:420` |
| 11 | `T9Loop4.oneStepOut_ne_roundIn_right` | `oneStep` 出口右文 ≠ 轮入口右文（全参数） | `T9Loop4.lean:223` |
| 12 | `T9Loop4.hlink_uninhabited` | `T9Loop.oneStep_rounds` 的 `hlink` 前提空集 ⇒ 那条 k 趟定理**是空的** | `T9Loop4.lean:201` |
| 13 | `T9Loop4.round_closed_iff` | 闭环的**充要条件**（`m = m'`），正反都证 | `T9Loop4.lean:181` |

> **最强的两种**：
> * `EnumStrip.unreachable_loopEntry` / `unreachable_padEntry` 否证的不是「某组参数选错」，
>   而是「**不存在一台机器**能把输入跑成那个形状」（靠带长单调）。连「以后造台新机器来补」
>   都堵死。
> * `round_closed_iff` 是**充要条件**——不是「接不上」，而是「什么时候接得上」。
>   这是接缝守卫的最高标准。

### 3.6 S5 —— 裸奔（2 处）

| 地方 | 现状 | 诚实评价 |
|---|---|---|
| `StepAJoin.lean`「接线否证」5 条 `example … := by decide`（约 124–141 行） | 只有**单参数** witness（`4 1 1 2 1 [(1,false)]` 等） | **不是守卫**。只说明「这组参数不行」，没说明「任何参数都不行」。换组参数就会让人误以为接得上。 |
| `PvsNP/SeqTM.lean` 的同名 `TM.seq` | 死代码（无模块 import），文件头已写警告 | **最阴的一处**：签名与活的 `TM.seq` 不同（不处理 `M1.reject`），名字一模一样。谁 import 它，`A.seq B` 会静默解析到死版本。**建议改名/删除**（本次**没动**，任务要求不改已有模块）。 |

---

## 4. 本次新加的守卫（`PvsNP/SeamGuard.lean`，10 条定理）

### 4.1 通用（§0）

| 定理 | 内容 |
|---|---|
| `TapeEq`（structure）+ `tapeEq_iff` / `tapeEq_refl` / `TapeEq.symm` / `TapeEq.trans` | 接缝只谈带子：左文 + 头 + 右文逐字相等（状态不管） |
| `seq_bridge_blind` | `(M.seq N).δ (Sum.inl M.accept) a = (Sum.inr N.start, a, stay)` —— **交接转移与带子无关**，机器层面没有「形状不对就拒绝」的可能 |
| `seq_bridge_tape` | 交接步只换状态，带子三样逐字不动 |
| `seq_handoff_not_entry` | 若一条带子不属于任何合法入口（`E`），交接之后也不属于 —— **接错的接缝不会被拦下** |
| `seq_handoff_tape_eq_entry` | **正面契约**：若出口带子逐字 = 入口带子，交接带子逐字 = `N` 的入口带子（与上一条互为反面） |

### 4.2 T9 接缝（§1–§2）

| 定理 | 内容 |
|---|---|
| `roundOut_right_ne_anyRoundIn_right` | 出口右文 ≠ **任何**参数下的入口右文（`z` 计数 1 vs ≥2） |
| `roundOut_tape_ne_roundIn` | 出口带子 ≠ **任何**参数下的入口带子（整条） |
| `roundIn_state_eq_start` | 轮入口的**状态**恰好是 `roundTM.start` —— 错的只有带子 |
| `twoRound_run_first` | 第一段 `roundSteps` 步里，`joinTM ▸ joinTM` 与 `joinTM` 完全同步 |
| `twoRound_run_handoff` | 第 `roundSteps + 1` 步 = 交接点：状态 `roundTM.start`，带子 = 上一轮出口 |
| **`twoRound_handoff_not_any_entry`** | **硬注入之后，两轮机不站在任何「轮入口」上**：状态合法、带子非法 ⇒ 此后每一步都在跑一台不存在的轮 |

最后那条就是任务要的「把静默算错变成机器可查的定理」：

```
∀ 参数, twoRound.run (roundSteps + 1) twoRoundIn
        ≠ ⟨Sum.inr (roundIn 参数').state, (roundIn 参数').left, head, right⟩
```

### 4.3 对照：安全的接缝长什么样

| 定理 | 内容 |
|---|---|
| `t9loop5_seam_tape` | `T9Loop5` 的轮出口带子（`dg1`）**逐字等于**下一轮入口带子（`cg1 W q src src`）；引自 `T9D.cg_seam` |

这样「`T9Loop5` 安全 / `T9Total` 不安全」就不是散文，而是同一文件里两条可查的定理。

### 4.4 实测（先量形状，再写定理）

```
入口 preS 的 z 个数 = 1
出口 preS 的 z 个数 = 2
交接点 (t=264) state = roundTM.start ? true
交接点 (t=264) tape = s x x x z w s <o> o o z w o o o o z o o x w w s o o z
再跑 20 步（垃圾还会被继续写）= s x x x z w s x x x z w <o> o o o z o o x w w s o o z
```

公理：全部在 `propext / Classical.choice / Quot.sound` 之内（`seq_*` 系不带 `Classical.choice`）。
零 sorry、零 admit。

---

## 5. 最危险的一处

### 5.1 不是某条接缝，是「重定义不继承守卫」

T9 这条线上，**同一课已经学过三遍**：

1. `T9Loop.oneStep_rounds`（k 趟串联，总步数 = 各趟之和）—— 真定理，但它的 `hlink`
   前提**空集**（`T9Loop4.hlink_uninhabited` 证死，`T9Loop3.hlink_false` 先证）。
   所以它是一条**真空定理**：看起来像「k 轮循环已证」，实际什么都没说。
2. `T9Loop3/T9Loop4` 补了 4 条否定定理 + 1 条充要条件（`round_closed_iff`），
   并用 `mirrorWrite_seam` / `mwOut_seam` 给内部缝补了形状定理。**修好了。**
3. `T9Loop5` 解耦参数，给出 `roundGen_feeds_next` / `cg_seam`，**真闭环**。
4. `T9Total` 又把轮机器**重新参数化**（`W q m k a v`），旧的 `roundIn` / `roundOut` /
   否定定理**在语法上不再适用**（不同命名空间、不同形状），于是它**重新裸奔**，
   直到有人 `#eval` 出垃圾、再在 §2 重证一遍否定。

**这就是系统性风险**：守卫绑在**定义**上，定义一改，守卫静默失效——而 `TM.seq`
不会提醒你「你换了一台下游机器」。`T9Total` 的下游现在还是 0 依赖
（`grep import PvsNP.T9Total` 只命中 `PvsNP.lean` / `Audit.lean` 的登记），
所以这次爆炸半径是 0；但凡是「重新参数化一台已闭环的机器」的活，都会踩同一个坑。

### 5.2 次危险：叙事型真理

`roundsSteps_closed`（`K · 首轮 + (2W+11) · Σ_{i<K} i`）看上去像「k 轮机器」的定理，
实际只是「k 个数字相加」。它在 `T9Total` §5 里和 `CountBits` / `CountAll` 摆在一起，
很容易被读成「计数层已挂上机器」。**本次守卫的价值就是让这句话可反驳**：
`twoRound_handoff_not_any_entry` 说「不存在任何参数让第二轮的入口成立」。

### 5.3 第三：`SeqTM.lean` 的死 `TM.seq`（同名不同签名）

建议改名 `SeqTMDead.lean` 或删除。本次未动。

### 5.4 第四：`StepAJoin` 的 5 条单参数 `example`

它们**看起来像**「接线否证」，实际只否证了一组参数。要么补成全参数定理，
要么在注释里降级为「参数试跑」。

---

## 6. 以后写接缝的三条规矩（建议进 WORKFLOW）

1. **先 `#eval` 量形状**：把出口带子与「你以为的入口带子」都打出来，逐符号对。
   （仓库里的 `tp` / `dumpCfg` 够用。）
2. **要么留一条 `*_seam` 定理，要么留一条否定定理**——不许两头都没有。
   * 形状对：`theorem X_seam : (⟨B.start, out.left, out.head, out.right⟩ : Cfg _ _) = bIn …`；
   * 形状不对：`theorem X_ne : ∀ 参数, out.right ≠ bIn 参数 .right`（`T9Total` 的写法）；
   * 最好：像 `round_closed_iff` 那样给**充要条件**。
3. **别用「单参数 `example := by decide`」冒充否证**。要用就在注释里明说「仅此一组」。
4. **重新参数化一台已闭环的机器时，把旧的 `*_seam` / 否定定理一并搬过去**（或重证）。
   这是 §5.1 的教训。

---

## 7. 没做的事（明确写出来，不假装）

* **没有**把 `T9Total` 的轮入口改成 `T9Loop5` 那种解耦口径（那才是真修法，属于另一条线）。
* **没有**给 ~30 处 S4 接缝补 `*_seam` 定理（工作量大；但它们接错会编译错，不是静默）。
* **没有**动 `SeqTM.lean`、`StepAJoin` 的 `example`（任务要求不改已有模块）。
* **没有**逐条核 `EnumQuot` / `EnumLoop` / `BranchMirror` / `RoundOne` / `RoundFinal` /
  `StepNavDir` / `StepSlotWrite` 里每一个 `seq_round` 调用点（只核了它们用的是 S4 口径）。
  若要全查，抓手是：**给每个 `seq_round` 调用点标一个 `-- seam: S4` 注释**，再脚本统计。
* **没有**证明「`t=284` 那条带子不是任何轮出口」——它在机器层已被
  `twoRound_handoff_not_any_entry` 覆盖（交接点之后不在任何轮入口上），
  但「再跑 N 步的结果不是任何轮出口」需要跑完整台机才能算，本次没做。

---

## 8. 修复记录（2026-11-26 · 分支 `guard2_261126` · 新模块 `PvsNP/SeamGuard2.lean`）

上一轮 §7 里写的「没做的事」，本轮修掉三条；**没有改动任何既有定理**。

### 8.1 `StepAJoin` 的 5 条单参数 `example` → 全参数定理（§3.6 / §5.4）

| 旧（`StepAJoin.lean` 行） | 新（`SeamGuard2`） | 类型 |
|---|---|---|
| 124 步数 = 86 | — | 纯数值 smoke test；全参数版本来就是 `stepAback_run` |
| 127 `stepAback.run 86 = out` | — | 同上（`stepAback_run` 已全参数） |
| 134 `∀ c ∈ left, c ≠ y` | `stepAOut_left_noY`（前提 `NoY L`）/ `stepAOut_left_no_y` | **全参数** |
| 137 `head = z` | `stepAOut_head_eq_z` + `stepAOut_head_ne_y` / `stepAOut_head_ne_o` | **全参数** |
| 141 `left.length = 20` | `stepAOut_left_length`（闭式）+ `..._test`（回落 20） | **全参数** |

**新增真守卫**（旧文件没有的，「接上去会怎样」）：
`stepAOut_ne_restore_entry`（不是 `restore` 任何入口型）、
`stepAOut_to_restore_noop`（接上去 `restore` 一步接受、**一格未写** —— 静默空转）、
`stepAOut_ne_cmpU_entry`、`stepAOut_to_cmpU_reject`（接上去 `cmpU` 一步拒绝）。
全部 `∀` 参数，无 `decide` 全参数枚举。

### 8.2 `T9Total` 守卫口径补齐（§5.1 那条最危险的）

病根是「守卫绑在**声明**（`roundOut`）上，`roundTM` 一改就静默失效」。修法：把守卫绑到
**机器语义**（`roundTM.run`）上，成对给：

* `roundTM_run_shape`：`roundTM.run (roundSteps …) (roundIn …) = roundOut …`（形状）
* `roundTM_run_ne_roundIn`：`roundTM.run … ≠ roundIn 任何参数`（否定，全参数）
* `roundTM_no_self_loop`：连它自己的入口都不是
* `roundTM_def_anchor` / `roundIn_def_anchor`：`rfl` 级定义锚

改一次 `roundTM` ⇒ 这四条同时编译不过。这就是「重定义不继承守卫」在编译层被抓住。

### 8.3 `roundsSteps_closed` 归位（§5.2）

* 纯算术版搬进 `T9Total.Steps`：`sum_arith_linear` / `roundsSteps_closed_arith_only`
  / `roundsSteps_closed`（与 `T9Total.roundsSteps_closed` 逐字等价，原定理不动）。
* `roundsSteps_closed_arith_only` 是「归位」的证明：**任何** `f`，只要对轮号线性，
  同一闭式就成立 —— 所以这条定理的内容**已被线性性用尽**，与机器无关。
* 同命名空间放 `roundsSteps_no_machine_reading`：机器读数（K 轮串起来）已被否证，
  所以这个闭式**不可能**升级成机器定理。

### 8.4 仍然没做（诚实清单）

* 「`y ∈ stepAOut.left → y ∈ L`」反方向未证（现有 `NoY L → NoY left` 对守卫够用）。
* `SeqTM.lean` 的同名死 `TM.seq` 仍在（改名属改既有模块，不在本轮范围）。
* 「接错后继续跑 N 步仍是垃圾」仍未做（同 §7 最后一条）。
* ~30 处 S4 接缝仍未逐条留 `seam: S4` 注释。
