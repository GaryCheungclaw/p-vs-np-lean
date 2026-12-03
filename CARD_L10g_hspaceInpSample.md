# CARD L10g · `hspaceInp_of_layers` 的非空转样板（具体层迹 + 具体数）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchHSpaceInpSample.lean`｜**25 分钟**
- 🔴 只读下面 2 个

## 只读这两个
- `PvsNP/SavitchHSpaceInput.lean`（`hspaceInp_of_layers` / `HSpaceInp` / `emptyTape` 相关）
- `PvsNP/SavitchSpaceCount.lean`（`Move` / `Tape` / `frameWidth` / `tapeRun_replicate_right`）

## 任务（100–150 行）
用**具体** `n=4, d=1, x=[true,true,true,true], start=emptyTape, layers=[List.replicate 13 Move.right]`
实例化 `hspaceInp_of_layers`，证明它不是空转：

1. **`sample_hspaceInp`（验收）**：
   `∀ j ≤ 13, (tapeRun emptyTape (List.replicate j Move.right)).space ≤ 4 + spaceBudget 4`
   - `hstart`：`emptyTape.space = 1 ≤ 4`
   - `hlen`：`layers.length = 1 ≤ 1`
   - `hframe`：`rightMoves (List.replicate 13 .right) = 13 ≤ frameWidth 4 = 13`
   - `hd`：`1 ≤ Nat.log2 4 + 1 = 3`（`decide`）
   - 注意 `layers.flatten = replicate 13 right`，`take j` 就是 `replicate j`
2. **`sample_at_end`**：`(tapeRun emptyTape (List.replicate 13 Move.right)).space = 14`，
   且 `14 ≤ 4 + spaceBudget 4`、`14 ≠ 13`
3. **`sample_budget`**：`spaceBudget 4 = 52`（`decide`），所以界 = **56**，写出 `56` 这个数
4. **`empty_layers`**：`d=0`、`layers=[]`、同样 `x`，空间 = 1 ≤ 56（空层也非空转）
5. 文件头注释：写清「这是 `hspaceInp_of_layers` 的非空转见证，不是 Savitch 定理；
   层迹是人为给的，真机轨迹还没接上」

## 硬要求
- 第 1 条必须真调用 `hspaceInp_of_layers`，不许另证一遍弱命题
- 数字写死：13 / 14 / 52 / 56
- 零 `sorry` / `admit` / 新 `axiom`

## 判据
`lake env lean PvsNP/SavitchHSpaceInpSample.lean` 与
`lake build PvsNP.SavitchHSpaceInpSample` 均 EXIT=0；零 error / 零 warning；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`sample_hspaceInp` 成了没（首句，带 56）｜`sample_at_end` 的数｜commit｜行数｜EXIT｜公理表｜卡点
