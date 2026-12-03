# CARD L15aks — 头偏移实测（小步版，20 分钟硬时限）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/HeadOffset.lean`（唯一可写文件）

## 背景
上一轮 L15ak 跑了 1 小时 49 分没成，留下带 `sorryAx` 的 `ReadsWithinTheorem.lean`（里面有 `actual_max_four`、`off_formula` 这些看着有用的东西），已移出到 `quarantine/20261203_2327/`。

这轮**只要实测数字**，不要一般定理。

## 只做两件事
1. `headOffset`：定义「跑 n 步期间，头相对起点的偏移绝对值最大值」（`Nat` 值，用 `Nat` 递归或 `Finset` 都行，能算就行）
2. `#eval` 一张表：`w = 4, 5`、`k = 5` 各跑一圈（`lapCostW w k` 步），打印 `(w, k, 最大偏移)`
   - 同时把 `k = 0, 1, 15, 29, 30` 也打出来（`w = 5` 那一档）
3. `offset_le`：对上面实测出来的每一个值，用 `decide` 证它 ≤ 那个实测上界（例如实测最大是 4，就证 `headOffset ... ≤ 4`）

## 明确不要做
- 不要证「任意 k 偏移 ≤ 10」（那是大卡，会炸）
- 不要在定理里假设 `ReadsWithin`
- 不要引入 axiom / sorry
- 不要碰 `ReadSetBound.lean`

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/HeadOffset.lean`；不改任何已入库文件
- 不要 `ls` 仓库；只读卡片 + `CapstoneW5.lean` 里 `lapCostW` / `startKw` 的签名
- 只 `git add PvsNP/HeadOffset.lean`
- 只跑 `lake env lean PvsNP/HeadOffset.lean`（不要跑全库 build）
- **时限 20 分钟**：到点没绿就移回 `quarantine/`，报告卡在哪
- 编译过立刻 commit，message：`L15aks 头偏移实测: w=4/5 一圈最大偏移<数字>; 数字<实测>≠10; 零sorry零axiom lean EXIT=0`

## 报告（≤6 行）
实测表长什么样（把数字直接写进报告）｜最大偏移是多少、出现在哪个 (w,k)｜没成就一句话说卡在哪｜commit｜EXIT
