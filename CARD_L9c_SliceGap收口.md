# CARD L9c · `SliceGapFor` 收口：把三项 + 外部假设组装成条件式定理

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchSliceGapFinal.lean`｜**35 分钟**｜**12 分钟没进展先提交**
- 🔴 **不许通读**：只读下面四个，其余 grep

## 只读这四个
- `PvsNP/SavitchGapClose.lean`（240 行，`SliceGapFor` 三项要求、`savitch_machine_gap`）
- `PvsNP/SavitchGapBridge2.lean`（281 行，步数界 `100*(S+1)*6^S+1`、`gapRequirements_shape`、n 与 x 的判定）
- `PvsNP/SavitchSpaceBridge.lean`（149 行，`space_le_doubling`、`savitch_space_bound`）
- `PvsNP/SavitchNoPend.lean`（312 行，`stateCountFor_eq = 32` 与 `phaseCountFor n = 8`）

## 任务（180–260 行）
1. **`HSpace` 显式声明**：把「机器跑在 `spaceBudget n` 内」写成一个**具名前提**（不是 axiom，是定理的 hypothesis）
2. **`NSize` 显式声明**：`n ≤ |x|` 同样作为具名前提
3. **`slice_gap_for_conditional`（唯一验收）**：`HSpace → NSize → SliceGapFor`（或 `SliceGapFor` 的三项分别给出）
4. **`what_is_missing`**：把还缺的**逐条形式化成 Prop**，每条带一句为什么缺
5. **`conditional_is_not_vacuous`**：给一个具体 `n, x` 使两个前提**同时可满足**（证明不是空转）

### 硬要求
- **第 3 条是唯一验收**
- **第 5 条必须有**：今天已经栽过「前提永不可满足、定理空转」的坑
- 结论要**点名引用**前面各文件的定理，不许重证
- 前提不许藏进 `def` 里，必须出现在定理签名上

## 判据
`lake env lean` + `lake build PvsNP.SavitchSliceGapFinal` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
条件式成了没（首句）、两个前提怎么写的、非空转的具体 n/x、还缺几条、commit、行数、EXIT、公理表。
