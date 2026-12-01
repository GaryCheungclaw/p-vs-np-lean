# AUDIT5_新三份 —— TapeLayout / AlgAskedFree / Wiring 的账

日期：2026-12-01　执行：S2-N84-audit5（只查账；仓库零改动，探针全在 `/tmp`，已删）
前置：`AUDIT3_新定理账.md`、`AUDIT4_最后五个文件.md`（方法照旧）

## 0. 方法 + 一句结论

`/tmp` 抄基线（`TapeLayout` 没 olean，整份复制再追加），`lake env lean` 只编单文件；`Wiring` 的 14 个 import 全有 olean，复制即编。
本轮**没只做 `True` 替换**，而是直接**把反方向补齐/造反例**去判定真伪。

**一句结论**：`parse_layout` **不缺内容，只缺另一半**（反方向是真的，我已机检）；`step_local` 的 `k ≤ 6` 是**纯装饰**（`k` 只在那一处出现，`∃k,k≤6 ≡ True`）；
`AskedNonvac` **不是换说法**（`wMachine@t=0` 机检反例将它从 `Asked` 上严格分开），但它两条「不白送」定理用的 `S` 都是**退化家族** `topEqStatement`；
`Wiring` 四个 `example` 都编译（EXIT 0），但第 1 个是**零多项式退化实例**（`certPeak 0 1 ≡ 77`，等于没查）。

## 1. 总表

| 对象（文件:行） | 查的那一项 | 结论 | 证据 |
|---|---|---|---|
| `parse_layout`（TapeLayout:128） | 反方向成不成立 | **成立**（`layout` 单射、无信息丢失），只是文件没证 | 探针 `parse_some_layout` 机检过（公理仅 propext） |
| `parse`（TapeLayout:84） | 是否对任意串返 `some` | **否**，只在 `layout` 像上成功 | `parse [] = none`、`[sep,data0,data1]→none`、`[sep,mark,data0,tick]→none` 均机检 |
| `step_local`（:236） | `k ≤ 6` 是否常数账 | **装饰**：`k` 全程只出现于 `k≤6`（:239） | 证明 `⟨2,…⟩`（:243）；` ∃k,k≤6` 取 `0` 即真，无约束 |
| 同上 | `w'.length` 不变（:243） | **冗余**：由 `w' = pre ++ c :: mark :: suf` 自动成立（同长） | 两条都是 `pre/suf + [mark,c]↔[c,mark]` 换序 |
| 同上 | 真正的「常数格改写」 | 是 `w' = pre ++ c :: mark :: suf`（2 格相邻交换） | 与 `tapeFwd_stepRight_local`（:209）同义；但 `step_local` 是**抽象版**，不挂 `tapeFwd` |
| `asked_not_imply_askedNonvac`（AlgAskedFree:105） | `S` 是否退化 | **退化**：`topEqStatement`、`t=0`，与 `AlgAskedVsSoft` 同族 | 机制即 `algOracleBit_ne_top`（前提恒假） |
| `asked_nonvac_not_free`（:116） | 同上 | **退化且非 `machineStatement`**；只挡「空前提」这一族 | `S=topEqStatement`，非某机器命题 |
| `askedNonvac_holds`（:129） | `nbits` 真是 2？ | **是**：`(p,nbits,m)=(3,2,1)` | 命中 `AlgMachineSep2.algOracleBit_wQuery_true`（:120） |
| `AskedNonvac` 全体 | 能否对所有 `machineStatement` 都成立 | **不能**（是真实强化） | `wMachine@t=0`：命题恒假，`Asked` 白送成立、`AskedNonvac` 假（`/tmp/ac.lean` 机检） |
| `Wiring` ex1（:44） | 退化？ | **零多项式退化**：`certPeak 0 1 n = 77` 常数 | 手算 `(0+1)+(1+1)+2+8·3²=77`；实例命题=`77 ≤ n^D+D` |
| `Wiring` ex2（:47） | 钉住 `certVerify_spec`？ | **忠实全陈述** | 整份 `Wiring` 编译 EXIT 0 |
| `Wiring` ex3（:52） | 钉住坍缩定理？ | 忠实，但定理本身只 `codeOracle2` | 同一份编译 |
| `Wiring` ex4（:55） | 钉住单层屏障？ | **忠实全 ∀**（连冗余 `hF` 都在） | 同上 |

## §A `parse_layout` 是**双向真**，不是丢信息

`layout`（:66）是 `[tick^state] sep [左带反序] mark [当前] [右带]`，`parse`（:84）是它的反解。
反方向 `parse w = some cfg → w = layout cfg` **真的成立**：`parseState`（:71）只接受 `tick^* sep` 前缀，
`parseTape`（:77）只接受 `data^* mark data data^*` 磁带区——成功集**恰等于** `layout` 的像。
我在 `/tmp` 把反方向、以及 `layout` 单射都机检通过（公理仅 `propext`），所以 `parse_layout` 的**唯一问题是没有补这半边**，不是内容虚。

但有个**结构脱节**要记：§1 的 `layout` 用**反序**左带，§2 的 `tapeFwd`（:161）用**正序**——而 `parse` 只解反序。**没有 `tapeFwd` 的 codec / roundtrip**。
换句话说：「读编码」那一半边只覆盖了反序布局，正序布局（能做常数步移动的那种）**没有解码定理**。真要装解释器，这块是缺的。

## §B `k ≤ 6` 是装饰，真内容在 `w'` 等式

`step_local`（:236）的陈述里，`k` **只出现一次**（`k ≤ 6`），后面 `headPos`/`w'`/`length` 四 conjunct **一个都不提 `k`**。
所以 `∃ k, k ≤ 6 ∧ P` 逻辑上等于 `P`（取 `k:=0` 即满足 `k≤6`），**`k≤6` 不约束任何东西**；证明也是 `⟨2, …⟩` 硬写（:243），`2` 和「改了几格」**没有任何定理把二者接起来**。
真正的「常数格改写」内容是 `w' = pre ++ c :: mark :: suf`（:243 第 4 conjunct）——相对输入 `pre ++ mark :: c :: suf` 只是**相邻两格换序**，别处逐字不变。
最后那条 `w'.length = 输入.length`（:243 第 5 conjunct）**由换序自动成立**（同一组符号重排），是冗余装饰。
另外 `step_local` 是**抽象列表命题**，不引用 `tapeFwd`；真正挂机器的是 `tapeFwd_stepRight_local`（:209）。卡把 `step_local` 当主定理，其实它是 `:209` 的形状化包装。

## §C `AskedNonvac` 是真强化，但「不白送」只打了退化靶

**关键问题（会不会对所有 `machineStatement` 都成立）——不会。** 取 `wMachine`、`t=0`：`machineStatement wMachine 0 wCfg` 对**任何** oracle 都假（起始态 `0 ≠ accept 1`），
于是 `AskedNonvac` 的第二合取项（要 `∃f, S(alg f)`）**永不成立**；而 `Asked` 因上游无条件仍成立。`/tmp/ac.lean` 机检 `¬AskedNonvac` + `Asked` 同时成立。
所以 `AskedNonvac` 在 `machineStatement` 族里**也是严格强于 `Asked`**，不是「换个说法」。`nbits=2` 的核对也过（`askedNonvac_holds` 命中 `(3,2,1)`，`wQuery` 解出 `x0=2,j=1`，答 `true`）。

**但两条「不白送」定理打的都是退化靶**：`asked_not_imply_askedNonvac`（:105）与 `asked_nonvac_not_free`（:116）的 `S` 全是 `topEqStatement`（`O=⊤`），
和 `AlgAskedVsSoft` 的 `topEqStatement`、之前的 `botStatement` 是**同一族极值反例**；`asked_nonvac_not_free` 说的「任何机器都满足不了」本质是「代数 oracle 到不了 `⊤` ⇒ 恒假前提」，**与 `machineStatement` 无关**（那个 `S` 根本不是某台机器）。
⇒ 缺一块：**没有「`¬Sharp` 的 `machineStatement` 被 `AskedNonvac` 挡住」的例子**。当前「强化」的演示靠的是极值 `S`，而非机器族内部。

## §D `Wiring` 四个 `example`：都编译，但第 1 个是空账

整份 `Wiring` 复制到 `/tmp` 编译 **EXIT 0**，四例都是合法应用（没有隐式参数被填成 `True`）。但：
- **ex1（:44）`certPeak 0 1`**：`q=0` ⇒ `b=0`、`u=1`、`W=2` ⇒ `certPeak 0 1 n = 77`（与 `n` 无关）。实例命题退化成 `∃D,∀n, 77 ≤ n^D+D`，**没查任何多项式增长**，只是「名字能对上类型」。
- **ex2（:47）**：逐字是 `certVerify_spec` 的 `∀w ↔ ∃s z S,…` 全陈述，**忠实强钉**。
- **ex3（:52）**：逐字是 `exists_collapse_of_sliceGap`，忠实；但该定理本身只对 `codeOracle2` 一个 oracle，**scope 窄是定理的事，不是 example 的事**。
- **ex4（:55）**：逐字是 `natural_barrier_single` 的整条 `∀`（连冗余 `hF : F∈PPoly` 都在），**忠实强钉**。

## 可弱化 / 可加强清单

- **加强 A1**：补 `parse_some_layout`（反方向）+ `layout_injective`。已机检可过（公理 propext）。**`parse_layout` 立刻变双向。**
- **加强 A2**（更重要）：给正序 `tapeFwd` 配 `parseFwd` + roundtrip，否则 §1/§2 是两块不连的砖（现只有反序 codec）。
- **弱化 B1**：删 `∃ k, k ≤ 6`（零约束）；若要「常数」就明写「`w'` 与输入只差 2 格」。
- **弱化 B2**：删 `w'.length = …`（由 `w'` 等式自动）。
- **加强 C1**：把 `asked_not_imply_askedNonvac` 换成非退化版：`S := machineStatement wMachine 0 wCfg`（`Asked` 真、`AskedNonvac` 假）。已机检。
- **加强 C2**（补靶）：给一个 **`¬Sharp` 的 `machineStatement`** 同时 `¬AskedNonvac`——目前只有极值 `topEqStatement`，机器族内部这块空着。

## 不确定 / 没机检

- `certPeak 0 1 n = 77` 是**手算**（`certPeak` 非可计算，没 `#eval`）。
- ex3 的「只 `codeOracle2`」是读定理类型得出，非机检其不可推广。
- `TapeLayout`、`AlgAskedFree` 全库**零消费者**、且**都没进 `Wiring`**（`Wiring` 编于 `baea005`，早于这两个文件）——属叶子件现状，不影响正确性。
- §B 的 `tapeFwd` vs `layout` 反序/正序脱节，是靠阅读判断，未尝试构造 `parseFwd`。

## 附录：探针（全 `/tmp`，已删；`export PATH="$HOME/.elan/bin:$PATH"` 后 `lake env lean`）

- `tl_rev.lean`：`TapeLayout` 整份 + `map_data_toNat_of_all` / `parseState_shape` / `parseTape_shape` / `parse_some_layout` / `layout_injective`，EXIT 0，`parse_some_layout` 公理 `[propext]`。
- `ac.lean`：复制 `AskedNonvac` 定义，证 `wMachine0_not_askedNonvac` + `wMachine0_asked`，EXIT 0（公理 `propext/choice/Quot.sound`）。
- `w.lean`：`Wiring` 整份复制，EXIT 0（四例全过）。
- 未 `lake build`、未跑 `tools/gate.sh`、未动 `.lake`、仓库内未新建任何 `.lean`。本轮 token 约 8–10 万。
