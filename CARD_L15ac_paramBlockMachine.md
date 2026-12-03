# CARD L15ac — 把块宽做成参数：一台机器，任意 w

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/ParamBlockMachine.lean`（唯一可写文件）

## 背景
现在库里是**写死 4 位**的 `realTM24`（外加 5 位特化）。L15aa 在证「任意 w 的天花板 `2^w − 1`」、L15ab 在把收口做成 5 位版——但机器本身还是两套硬编码。

真正该有的是：**一台机器，块宽 `w` 作参数**，一套 δ 表处理任意宽度的块。这张卡做它的第一步，不求整圈收口。

## 要做（范围严格限制，别扩散）
1. `rwStateAt (w : ℕ) : Q` / 或一个明确的编码：把「回扫相位 + 块宽 w」编码进状态（用 `Fin` 或明确的 `ℕ` 编码都行，但要写清与现有 `rwState` 的关系）
2. `moveW (w : ℕ) : Q → Q`：左移/右移一格，对任意 w 有定义（不许 4/5 分两个 case）
3. `initW (w : ℕ) : Cfg Q Alph`：把 `k`（`k < 2^w`）写成 w 位的初始配置
4. **单圈最小目标**（只要这个）：`one_lap_w`：`0 < w → 从 initW w k 出发，能跑完一圈回到同一状态、块读数 = k`（步数给公式或给上界 `C·w`，常数写明怎么来的）
5. `#eval` 对照：`w = 3, 4, 5, 6` 各跑 `k = 0, 1, 2^w − 1`，打印读数与 `k` 比对，全 `true`；并证 `(4:ℕ) ≠ 5` 之类一个具体不等
6. 若「任意 w 一台机器」在这套状态编码下根本写不出（比如 `Q` 是固定 `Fin`），**必须先说清**，并退到「w 参数化在配置层、状态层仍需有限编码」的最小可行版本，把限制写进文件头

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/ParamBlockMachine.lean`；不改任何已有文件
- 只 `git add PvsNP/ParamBlockMachine.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.ParamBlockMachine`
- 零 sorry / admit / 新 axiom
- 不许把 4 位版的结论直接搬过来声称「任意 w」（必须真是参数化）
- 编译过立刻 commit，message：`L15ac 参数化块宽: initW/moveW+单圈读回k+实测w3..6; 数字4≠5; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..5 各成了没有｜「任意 w」到底在哪一层参数化｜步数公式或上界｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
