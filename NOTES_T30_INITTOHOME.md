# T30 · `InitToHomeAtBridge` 的判决

**结论：不可证 —— 因为它是假命题，而且它的否定已经是定理。**

## 选哪条路

**第 2 条（假命题/反例）**，并且比要求的更强：不只造出「满足前件而无 `FlipAccept`」的机器，
而是直接证出桥的否定。

`PvsNP/InitToHome.lean`：

| 定理 | 内容 |
|---|---|
| `bridge_iff_residual` | `InitToHomeAtBridge j ↔ ResidualMachine j`（逐点） |
| `bridge_jWalk_false` | `¬ InitToHomeAtBridge jWalk` |
| `bridge_refutable` | `∃ j, ¬ InitToHomeAtBridge j` |
| `bridge_false_of_prefix_gap` | 非空前缀缺口 ⇒ 桥假（一般形式） |
| `bridge_false_of_gap_jWalk` | 同上，`jWalk` 显式缺口语料 |
| `strictness_jWalk` | 同一点：`ComplementDeciderInit` 有解 ∧ 任何 `B` 都不满足 `FlipAccept` |
| `bridge_jReject` | `jReject` 上桥为真（非空话） |
| `bridge_nontrivial` | 桥既不恒真也不恒假 |

## 依据（四步链）

1. `UniversalSim.complementDeciderInit_all j`：`ComplementDeciderInit j` 对**每个** `j` 成立（T21，无条件）。
2. 桥 = `ComplementDeciderInit → ResidualMachine`；前件恒真 ⇒ 桥 ≡ `ResidualMachine`（`Iff`，非趋势）。
3. `PrefixGap.OtmAccept_not_prefix_closed_ne`：`jWalk` 上 `OtmAccept [true,true]` 真、`OtmAccept [true]` 假。
4. `SyncLemma.flipAccept_otmAccept_prefix_closed` ⇒ `flipAccept_needs_prefix_gap` ⇒ `residualMachine_jWalk_false`。
   于是 `¬ ResidualMachine jWalk` ⇒ `¬ InitToHomeAtBridge jWalk`。∎

## 与 T27 判词的关系（重要修正）

T27 写的是「这是**表示层**问题不是可计算性问题」。事实层面没错（`init` 形状 `∀ j` 免费），
但结论要改：**这不是「还没找到办法」，而是「不可能有办法」**。
`FlipAccept` 强加 `OtmAccept` 的非空前缀封闭，`init` 形状不强加；两者之间是**语义严格强弱**，
不是同一台机器换一下收尾工序就行的表示差异。任何「加一台收尾机把读头带回起点」的构造，
在 `jWalk` 这类目标上都会撞上前缀缺口 —— 收尾机只能整理带子，改不了目标语言。

所以「唯一剩的那一格」不是桥，而是 `ResidualMachine` 本身（≡ 桥），它在前缀封闭的 `j` 上仍开放，
在 `jWalk` 上确定假。T27 的 `ResidualMachine j` 定义不变，但**不该再挂一个 `InitToHomeAtBridge` 的盼望**。

## 还剩什么

* 正面问题：前缀封闭的那些 `j` 上，`ResidualMachine j` 是否成立？（本棒未触及，也不该被
  `init` 形状的免费定理误导）
* `UniversalSpaceSimFin`（有限状态真 UTM）仍缺（T21 遗留，与本棒正交）。

## 判据

`lake env lean PvsNP/InitToHome.lean` → `EXIT=0`；零 `sorry`/`admit`；
`#print axioms` 全 8 条 ⊆ `{propext, Classical.choice, Quot.sound}`。
未改任何已存在 `.lean`（只补生成 `FinalStatement.olean`，源文件未动）。
