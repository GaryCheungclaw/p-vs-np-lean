# P11 侦察：计数器重灌机 `cntRefillH` —— `q*m+g` 能不乘吗？

起点 `f66f88c`。先读 `PvsNP/SkipMulTM.lean` 的 `cntRev` 与它的消费者，结论写死。

## Q1 `cntRev` 到底是什么？（卡片里「长度 `3*(q*m+g)` 的段码表」不对）

源码事实：`cntRev q m g = blk g ++ (replicate q (blk m)).flatten`，`blk v = hw^v z`，是
`List ΓH`（不是 `List ℕ`）。于是

* 格子数 `nH (cntRev q m g) = q*m+g`（`SkipMul.nH_cntRev`）；
* 列表长 `(cntRev q m g).length = g+1+q*(m+1)`（`SkipMul.length_cntRev`）。

`3*(q*m+g)` 是**表项数**（每项 3 块，`skipSteps (pre.take (3*(q*m+g)))`），不是计数器长度。

## Q2 段码内容能省吗？—— 能，但只能省「z 的位置」，不能省「hw 的个数」

`skipMulTM` 计数相（`dA_hw` / `dA_sep`）只有当 `hw` 给状态 `+3`，`z` 擦成 `hx` 且**不加计数**；
撞到既非 `hw` 也非 `hz` 的格子（`hctr` 或 `hx`）即收尾。故消费者真正用到的只有：

* `nH = q*m+g`（决定跳过多少表项 `3*(q*m+g)`），
* 「计数器紧贴读头、以墙格收尾」。

`StepHTM` / `StepHSafe` / `Fetch3H` / `CarryBackH` / `S1cTailTM` 另外只用 `.length` 定
`hx` 擦痕长度与步数——那是**步数账**，不是语义。故：**`hw^(q*m+g)` 是 `cntRev q m g` 的
合格替身（同 `nH`、同墙语义），只差步数账要重算。**

## Q3 能不能退化成一次乘法？—— 不必，且本仓「乘法」也是参数化套路

`ArithTM.mulTM a` 是**消耗式**读段机：输入必须是 `a` 段 `o^b z`（`q` 段现成的 `hw^m`），
本卡入口只有 **一段** `hw^m`，喂不进去（要先把 `hw^m` 复制 `q` 份——那正是要证的东西）。

真「两累加器」乘法（从带上一元块现算 `q*m`）要嵌套循环 + 途中把中间计数写回带子，
按本仓惯例（`skipTraceTM N`、`carryPatchTM q' W g'` 都把数放 `start`/参数里）本轮不做；
**做到的是**：`q*m+g` 作为机器参数（= 状态预算），机器把它**冲压**成带上的
`hw^(q*m+g)` 块（push-left 冲压：每步写一格 `hw` 并把整条带右推一格，原带一字不动）。

## 本轮交付（时间盒 40 min）

`stampTM N`（冲压机，逐字 `run` + 步数 `N` + 带长 `+N` + 不停机）→
`mulOnTape a b = stampTM (a*b+1)`（`hw^a ho hw^b ↦ hw^(a*b) ++ hw^a ho hw^b`，填充形）→
`cntRefillH q m g = stampTM (q*m+g+1)`（三段入口 → `hw^(q*m+g)` 块，填充形）+
接口引理 `nH 块 = nH (cntRev q m g)`（替换合法性）+ 两例 decide。
真·带驱动乘法（嵌套循环）留给下一轮，规格已写在本文件 Q3。

## 实际交付（commit `3ebb93d` + `a038ff0`）

* ✅ `stampTM N`：⟨N,[],a₀,T⟩ --N 步--> ⟨0,[],hz,hw^N ++ T⟩（逐字 + 步数 + 带长 `+N` + 不停机）；
* ✅ `mulOnTape a b`（`mulOnTape_run`）：`hw^a ho hw^b ↦ hw^(a*b) ++ hw^a ho hw^b`（填充形，输入块不消耗）；
* ✅ `cntRefillH q m g`：三段入口 → `hw^(q*m+g)` 块；`cntRefill_steps` / `cntRefill_space` / `cntRefill_noHalt`；两例 decide；
* ✅ **替换合法性已证**：`stamp_countRun`（计数相吃冲压块：`N+1` 步、状态 `2*(3N)+1`、读头落墙）与
  `cntRefill_count_matches`（冲压块 vs `cntRev q m g` 喂 `skipMulTM` 后**状态/左带/读头逐字相同**）。

## 已知缺口（下一轮，写清不糊）

1. **几何**：`cntRefillH` 的出口是「读头在冲压块左边」（物理 `hz | hw^N | 原带`），
   而 `skipMulTM` 入口是「读头在计数器右边、左带 = 计数器 ++ hctr::L0」。两者是**镜像**；
   zipper 只能「覆写 + 移动」、不能插格，所以把块摆到读数位需要一台「计数器定位/镜像机」
   （同 P10 的 `skipTraceTM` / `hoForwardTM` 套路，`_run` 一页内可写）。本轮 40 min 内未做。
2. **乘法不是带驱动**：`q*m+g` 走参数（= 状态预算），与 `skipTraceTM N` / `carryPatchTM q' W g'` 同款；
   真从一元块现算 `q*m` 需要嵌套循环 + 途中把中间计数写回带子（规格见 Q3），未做。
3. 卡片要求的 `C*(q*m*g+1)` 乘法口径在 `g = 0` 时无解（`q*m*0+1 = 1` 而增长是 `q*m`），
   故只给**精确加性**形式 `Δ = q*m+g+1`（`cntRefill_space`）与 `≤ 3*(q*m+g+1)`（`cntRefill_steps_le`）。
