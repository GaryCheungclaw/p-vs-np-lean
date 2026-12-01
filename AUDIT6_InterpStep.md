# AUDIT6_InterpStep —— `InterpStep.lean`（`f2ed7d8`，460 行）的账

日期：2026-12-01　执行：S2-N87-audit6（只查账；仓库零改动；探针全在 `/tmp`，已删）
前置：`AUDIT5_新三份.md`（方法照旧：不只看类型，直接造反例/补另一半去判真伪）

## 0. 一句结论

这是今天**证据最扎实**的一份：零 `sorry`，公理只 `propext/choice/Quot.sound`（我另查了文件漏掉的 10 条，同样干净）。
但三处措辞比内容大：**「恰好」只有上界**（下界我补上了，机检通过）、**「状态数与编码无关」只对一台"只会读"的机器成立**、
**「反例」不是一步**（真的一步反例存在，我也造出来了）。三处都是"结论对、范围没写清"，不是假账。

## 1. 总表

| 对象（文件:行） | 查的那一项 | 结论 | 证据 |
|---|---|---|---|
| `interpCtrl`（:184） | 独立性真不真 | 真但定义层：`interpCtrl _ := interpBase`，**扔参数** | :187 证 `= rfl` |
| `stateCountOf`（:190,:196） | 5 是数出来的吗 | 是（`Ctrl` 5 构造子 + `states_covered`），但函数也丢参数 | 探针：`stateCountOf_eq_five` **零公理** |
| `Ctrl.halt`（:155,:170） | 有没有用到 | **从没进入**：δ 只有 `halt→halt` 自环；仅为填 `reject` 位 | 机检 `halt_unreach`（任意起点非 halt ⇒ 永不 halt）+ `halted_iff_ready` |
| `interpBase.δ`（:170-182） | 写不写带子 | **一个符号都不写**：所有分支写回读到的 `a` | 机检 `delta_writes_self` |
| `interp_write_indep`（:203） | 是不是负结果定理 | 陈述对**任何** TM 恒真（δ 输出本就含写符）；内容仅 = `interpCtrl_indep` | 证明一行 `rw [interpCtrl_indep]` |
| `layout_grow_counterexample`（:139） | 是不是"一步" | **不是**：`∃ cfg cfg'`，两者无任何转移关系；只是 `layout_length`（:132）的算术 | :141 具体元组 `⟨0,[],0,[]⟩→⟨3,[],0,[]⟩` |
| 同上 | 真的一步能不能破 `+2` | **能**：`cEx`（k=4，规则 (0,0)→(3,0,stay)）单步后 `layout` 3→6，`decide` 机检过 | /tmp 探针 |
| `interpStep_read_exact`（:366） | "恰好"是否双边 | **只有上界**（第 n 步的等式求值），全文无 `t<n` 不达 | grep 无此类陈述 |
| 同上 | 下界补得上吗 | 能：`scanL_state`+`interpStep_read_no_early` 约 25 行，机检 EXIT 0 | /tmp/a7.lean |
| `interpStep_roundtrip`（:398） | `2\|left\|+5` 从哪来 | `(\|left\|+3)+(\|left\|+2)`，两段各是物理下界 | :366 + :315 |
| `interpStep_roundtrip_space`（:412） | 真 `+0`？ | zLen 等式成立；但**没证带子内容逐字不变** | 只 `simp [zLen,...]; omega` |
| `interpStep_space`（:126） | 卡里 `+2` 实际多少 | 真 `+1`（:115）；对 `layout` 整条带子不适用 | :115，:121 |
| `[DecidableEq Q]`（:71,:83） | 承重还是白带 | **承重**：`TM.step` 的 `if halted` 要 `Decidable` | TuringMachine:54-56 |
| 全部 §3 定理的 `c` | 白带? | **白带**：陈述/证明都不用它 | 我照抄时 Lean 也报 unused，靠 :38 静音 |

## §A 5 个状态够干解释器的活吗——只够"读"

`δ` 里没有任何 `c`，也**没有任何写**（`delta_writes_self` 机检：写回的就是读到的那个），更不会改状态依赖 c。
解释器该干的三件事——查表、写 `a'`、改状态——这件机器**一件都没做**。所以
`interpStateCount_indep` 的正确读法只有一句：**读相位的状态数与编码无关**，不是"解释器的状态数"。
文件 §4（:430 起）自己把代价写明了，所以不算骗；但外面引用时若省掉"读相位"三个字，就是夸大。

**装饰品**：`halt` 从未被进入（机检），可令 `reject := ready` 降成 4 个状态（语义等价已机检，整份重编我没做）；
`ready`/`halt` 的 δ 分支是死代码（停机后 `step` 是恒等）。⇒ 5 个里真驱动扫带的只有 3 个，
`ready` 是终点标记，`halt` 纯占位。"把活推给带子"这半句成立：写符被 `(状态,读符)` 钉死，
`a'` 只能搬到读头下（多一趟）或把字母表加宽双轨（改编码）——两条路都把成本挪到带子/字母表，状态数不涨。
**代价是真金白银**：每模拟步从 O(1) 变 Θ(space)。

## §B 反例的作用范围：只到"布局长度非常数"，不到"一步"

定理是 `∃ cfg cfg'`，这两者之间**没有一步也没有多步的关系**；把 `layout_length` 一代入，
它就是"state 0→3 ⇒ 长度 3→6"。所以它能推的只有：**布局长度不是状态的常函数**（一元状态块的锅），
推不出"单步后带长 ≤ +2 为假"。但后者**确实为假**，我造了真反例：`simStep` 的状态是 `r.s' % k`，
一步可以从 0 跳到 3，`layout` 长度 3→6（`decide` 机检）。建议把定理换成
`∃ c cfg, (layout (c.simStep cfg)).length > (layout cfg).length + 2` —— 一句话对上卡里的措辞，且已机检。

## §C 三条"精确步数"：上界是等式，下界刚补上

`run (|left|+3) = 目标`、`run (2|left|+5) = 目标` 都是**等式求值**，不是"最早到达"；
文件里没有任何 `∀ t < n, … ≠ …`，所以"恰好"目前只兑现了一半。**下界是能证的**：我写了
`scanL_state`（没走满 `|bs|+1` 步状态必是 `toLeft`）+ `interpStep_read_no_early`（`|left|+2` 步内到不了 `turn`），
机检 EXIT 0、约 25 行；`2|left|+5` 那条同构（`scanR` 版）。

常数来历：`+3` = 跨 `|left|+1` 格（mark+左带）+1 步落到 `sep` +1 步把状态切成 `turn`；
`+5` = `+3` 加回程 `|left|+2`（`|left|+1` 步落 `mark` +1 步切 `ready`）。**两段都是物理下界**
（每步最多挪 1 格，且必须读到 `sep`/`mark` 才能改状态），压不下去。能压的是**策略**不是常数：
代码块在带子最左端 ⇒ 往返天生 Θ(space)；要 O(1) 得改编码（代码放读头边/双轨）。这是 layout 选择的账，不是这份文件的错。
小账：`interpStep_roundtrip_space` 只证 `zLen` 相等，没证"摊平后逐字相同"（其实相同，几行可补）。

## §D 假设逐个交代

- **`[DecidableEq Q]`（:71,:83）：承重。** `TM.step` 内部 `if M.halted c` 要 `Decidable (halted)`，
  实例 `TuringMachine:56` 就靠 `DecidableEq Q`；`Ctrl` 用 `deriving` 满足。删不掉。
- 其余 typeclass：**没有**。无 `Fact _`、无 `0 < k`、无 `hk/hm`（文件明说 `simStep_cellsUsed_le` 不需要，:114）。
- `c : MachineCode`（§3 全部定理 + `T` + `interpStep_read_correct`）：**白带**。陈述与证明都不用，只为对上卡的形状；改 `_c` 或删掉不影响任何内容。
- `blank`/`inp`（:167-168）：结构填充物，本文件没用到（头不会跑出已写区）。**潜在坑**：`blank = Sym.data 0`，
  将来真让头走进空白，会往带子插一个"数据 0"格，得留意。
- :37-39 三个 linter 关闭；其中 `unusedVariables false` 正是给上面那个白带 `c` 静音的。

## 可加强 / 可弱化清单

- **A1**：`interpStateCount_indep` 的措辞加"读相位"；想要成品，得补一台会写 `a'` 的机器（`|Γ|` 个搬运算符，状态数仍与 c 无关）。
- **A2**：删 `halt`（`reject := ready`）→ 4 状态；或保留并注明"占位、不可达"。
- **B1**：反例换成真一步版（已机检）。
- **C1**：补下界两条（已机检一条），"恰好"才名副其实。
- **C2**：`interpStep_roundtrip_space` 加"`tapeOf` 逐字相等"。
- **D1**：`c` 改 `_c`，撤掉 :38 静音（顺手暴露别处未用变量）。

## 不确定 / 没机检

- 4 状态版**没整份重编**（只证了两个零件：halt 不可达、停机⇔在 ready）。
- `2|left|+5` 的下界没机检（与已证那条同构，按结构判断）。
- "这机器不能当解释器"是设计判断，不是定理；能机检的只是"它不写、不查表"。
- 探针 `/tmp/a6.lean`（halt 不可达 / 不写 / 一步反例）、`/tmp/a7.lean`（下界）、`/tmp/a8.lean`（补的公理检查）——已删；仓库内没留任何 `.lean`。
