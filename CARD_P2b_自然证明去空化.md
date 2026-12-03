# CARD P2b · 自然证明屏障「去空化」（现在那 26 条是空定理）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限，到点停手交已完成部分
- 新文件 `PvsNP/NaturalFix.lean`

## 1. 问题（`cc8de67` 已机检）
`NaturalBarrier.lean` / `NaturalNoGo.lean` 那 26 条屏障定理是**空定理**：
`SecureAgainstSmallDag`（c ≥ 1 且有见证）不可满足 —— 单点测试 DAG 规模 1、密度 1/2、优势恒 1/2。
且 `hsize` 在证明体里从未被使用 ⇒ 它们实质是 `pure_largeness_barrier` 的改写，RR 内容没进定理。

## 2. 任务：不是修补，是重新表述
先判断，**报告里必须明确选哪条并说理由**：

**路线 A（推荐先试）**：把「优势」从「对所有 DAG」改成「对**均匀随机 DAG 的期望**」或「对某个显式分布族」，
    并要求密度 `δ` 可调（不是硬钉 1/2）。
**路线 B**：把单点 DAG 从允许范围里排除（要求 `|DAG| ≥ 2` 或至少一条边），
    并证明排除后 `SecureAgainstSmallDag` 有可满足实例（**给具体见证，别只说存在**）。
**路线 C**：承认空定理，改注释 + 在文件头写清适用范围，**不重证**。

## 3. 交付（按选路）
- 若 A/B：给出新定义 + **可满足性见证**（必须具体、可 `decide` 或可构造） + 至少一条屏障定理在新定义下成立
- 若 C：改注释只在**新文件**里做（写一份 `NaturalFix.lean` 记录结论与建议），**不改原文件**

### 3.1 硬要求
- 任何新定理**必须真的用到规模/密度前提**（用 `#print axioms` 之外，还要在报告里说明 `hsize` 用在哪一行）
- 不许把前提做成不可满足的样子来「证完」

## 4. 禁止
不引新 axiom；不用 `native_decide`（`decide` 可以）；不许 sorry；不改任何已有文件

## 5. 判据
单文件 `lake env lean` + `lake build PvsNP.NaturalFix` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 6. 报告（≤ 18 行）
首句：选哪条路 + 为什么。然后：新定义、可满足性见证（具体值）、新屏障定理成没成、`hsize` 用在哪、commit、行数、EXIT、公理表。
