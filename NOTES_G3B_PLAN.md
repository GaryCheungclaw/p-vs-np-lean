# G3b 侦察（10 分钟）——多项式求值机

## 可复用件（实测）
- `ArithTM.copyTM b` / `copySteps b = b+1` / `copyTM_spec`：读一段 `o^b z` → 左带 `hz :: hw^b ++ L`，头到 `rest`。**保持带长**（只改符号）。
- `ArithTM.mulTM a` / `mulSteps a b = a*(b+1)` / `mulTM_spec`：读 `a` 段 `o^b z` → `pile (replicate a b) []`；`mulCount : nHw = a*b`。**消耗式**：`a` 段必须已在带上。
- `TabTM.tabTM N / run_gen / pile_rev / segs / blocks`：整套「读段→计数块」骨架，`scanGenAll`（HeadTM4）是单段通用件。
- `Seq.lean` 的 `TM.seq`；`StepHSafe.lean` 的 9 段串接是分段 noHalt 的惯例。

## 真正的缺口（EvalPolyTM.lean 已记录，本次确认）
`acc*n` 需要带上**先有 `acc` 段 `o^n z`**，而 `mulTM` 是消耗式。**缺「把计数块 `hw^k` materialize 成 k 段 `o^b z`」的零件**（=expand / repeat 机）。这才是卡片隐含的前提，不是改名能绕过的。

## 本次实测到的第二个硬约束（卡片陈述要修正）
`tapeBits c = c.left.reverse ++ c.head :: c.right`，`move` 只会**增长**写入区、**从不删格**。
⇒ 带长是不变量：`hw^n z`（n+1 格）**不可能**变成 `z`（1 格）。
因此「`[]` 得空段 / 出口 `hw^v z`」只能以**带空白填充的等价形**陈述：
`tapeBits = z^(n-v) ++ hw^v ++ z :: rest`（v ≤ n 时）或 `hw^v ++ z :: rest`（v ≥ n），
合并成 `replicate (n-v) hz ++ replicate v hw ++ hz :: rest`；「段长 = v」用 `nHw` 计数陈述（即卡片第 6 条）。

## 本轮交付策略（40 分钟刹车）
1. `PvsNP/EvalPolyMachine.lean`：`constTM c`（单系数 `[c]`，卡片明许的特例；`c=0` 即 `[]` 情形）
   四相位：①右扫 `hw` 记 `hz` 并数 n（状态 `3m+1`）②左行写 `c` 个 `hw`（状态 `3k+2`）③右行回 `z`（状态 `3`）。
   ⇒ `polyEvalTM_run / _steps / _noHalt(分段) / _space / _correct(nHw) / decide 三条`。
2. 全 Horner（≥2 系数）**不做**：卡在 expand 零件；本文件只用 `constTM`，不声称一般情形。
3. 状态编码 n 的做法与 `tabTM N`（`start = 2N`）同一先例；但**它是非一致的**（状态数随 n 长），
   写进报告，别当成真机复杂度结论。

预计行数：机器 + 4 条相位引理 ≈ 150 行；串接 + 5 条交付 ≈ 80 行。
