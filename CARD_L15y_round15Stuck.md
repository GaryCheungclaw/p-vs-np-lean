# CARD L15y — 为什么第 17 圈后整机不闭合：定位断点

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/Round15Stuck.lean`（唯一可写文件）

## 背景
L15v（`PvsNP/BlockWrapMachine.lean`，commit `ec6edfc`）报告里点出一个关键限制：

> 真机上只有 w=4 和 w=5 端点做过实证；库里已有的 `round15_stuck` 说 **`k > 16` 整机不闭合**（块里是 k 的低 w 位，但整机那一圈跑不下来）。`run_prefix` 只到 `2^w − 2`。

换句话说：**块层面绕回是干净的，但整机在第 17 圈那儿会卡住**。这张卡要把「卡在哪」查清楚并形式化下来。

## 要做（先诊断，再定论；两条出路都算成果）
1. `trace_17`：把 `k = 17` 那一圈的逐步运行打印出来（`#eval` 打印每步的 state / head / 块读数 / 关键带格值），定位**第一个**与 `k ≤ 16` 不同的步
2. 判定断点性质，二选一并有证据：
   - **A 模型限制**：断在「块只有 4 位、写不进 17」这类编码问题 → 给出 `block_bits_limit : k > 2^w - 1 → ¬ lap_closeable k`（若这成立，就说明只要加宽块就没事，`w = 5` 应该能跑到 31 圈，附 `#eval` 到 31 的实测）
   - **B 真限制**：断在「回扫靠撞空白停」这类结构性前提（L15l 已经证过玩具版 `∀ ph, ¬ R24p' ph`）→ 给出对应的一般化反例配置，并写清它与 `BandOK` 的关系
3. `stuck_if`：把上面判定写成一条具名命题（带 `w` 参数），能证就证，证不动就写成显式假设并在文件头标「假设」
4. `w5_check`：`#eval` 跑 `w = 5` 到第 31 圈，逐圈比对块读数与 `wrap 5 k`，打印是否全 `true`
5. 不许把 `round15_stuck` 删掉或改宽——它是既有结论，只许引用或在它之上加强

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/Round15Stuck.lean`；不改任何已有文件（特别是 `SavitchK14.lean`、`BlockWrapMachine.lean`）
- 只 `git add PvsNP/Round15Stuck.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.Round15Stuck`
- 零 sorry / admit / 新 axiom
- 编译过立刻 commit，message：`L15y 第17圈断点: 定位在<A或B>+w5跑31圈实测; 数字16≠17; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
断点在第几步、哪个格｜判定是 A（编码）还是 B（结构）｜w=5 到 31 圈成不成｜数字（带 ≠ 的实测）｜commit｜行数｜EXIT｜公理表
