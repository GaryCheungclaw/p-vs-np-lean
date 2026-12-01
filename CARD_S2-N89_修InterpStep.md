# CARD_S2-N89 —— 按第六轮审计修 `InterpStep`（四条，都能落）

日期：2026-12-01 18:47
前置：`AUDIT6_InterpStep.md`（89 行，探针已机检）

审计的核心判断：**内容是真的、公理干净，但「状态数与编码无关」只对一台只会读的机器成立**
（`Ctrl.halt` 从未被进入、δ 不写任何一格、不查表）。这个说法引用时必须带「读相位」三个字。

---

## 1. 四件（**按顺序，做完一件编译一次**）

### ① 换掉假反例（§B，最重要）

现在 `layout_grow_counterexample` 是 `∃ cfg cfg'` 两个**无转移关系**的配置，等价于算术。
审计已造出真的一步反例（`simStep` 的 `r.s' % k` 可任意跳，`decide` 机检从 3 变 6）。

**把它换掉，或者补一条真的。** 名字可以是 `layout_grow_one_step`。

### ② 补下界（§C）

三条「恰好」现在**只有上界**。审计已写好 `scanL_state` + `interpStep_read_no_early`（约 25 行，机检通过）。

补上之后，「恰好 `|left|+3` 步」才真的是恰好，不是「至多」。
**这条补上，是今天第一处「恰好」名副其实。**

### ③ 删死状态（§A/装饰品 1）

`Ctrl.halt` 机检证明从未被进入，只填 `reject` 位。**降成 4 状态**，并把
`stateCountOf_eq_five` 改成 `= 4`；同步改受影响的定理。

⚠️ 只有在你确认**没有定理依赖 `halt` 可达性**时才删；删了导致别处崩，就退回来，在汇报里说明。

### ④ 标注（不能删的）

- `blank` / `inp` 是结构填充物、本文件零使用，但 `blank = Sym.data 0` 是**将来会咬人的坑**——**在注释里写明**
- `T` 的 `c : MachineCode` 参数白带（陈述/证明都不用）——**注释写明它是装饰**
- §3 那几条同理

## 2. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. **本卡允许改 `PvsNP/InterpStep.lean`**（这是它自己的修补卡）。
   新东西（④ 的注释除外）尽量放新建的 `PvsNP/InterpStepFix.lean`，保持主文件干净。
3. gate：改了哪个文件就 `lake env lean` 哪个
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. 预算 ≤ 200 行。别整文件回读，只看错误行
7. **时间纪律**：先做 ①，编译过了再做 ②；单次 lean 超 3 分钟没动静就换小引理；交半成品 + 卡点算成功

## 3. 汇报

行数 + commit + ① ② ③ ④ 各做没做 + 定理名/行号/陈述 + `#print axioms` +
**状态数现在是几** + **「恰好」现在是不是真的恰好** + 卡点 + token
