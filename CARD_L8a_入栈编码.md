# CARD L8a · 入栈编码：把 `eval` 结果接进 `pushRd`（今天差的最后一跳）

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchEnterStack.lean`｜30 分钟｜**10 分钟没进展先提交能编译的部分**

## 现状（`cd05fdf`，481 行，96 态 `realTM10`）
- ✅ `full_decide` 能从 `init` 读输入、`orSG`/`andSG`、到 `halt`，一真一假硬核
- 🔴 **它没走 `pushRd`/栈那一段**：公式进栈、递归求值这条路一次都没跑过
- 🔴 差的就是这一跳：`eval` 之后把结果编码进栈，转 `pushRd`

## 任务（200–300 行）
1. **`encResult`**：把 `eval` 得到的进位符写成栈里的一帧（结果位放哪、帧头怎么写），带面级逐字
2. **`enterStack_run`**：从 `eval` 出口构型跑 N 步落到 `pushRd` 的**入栈入口构型**（栈上已有一帧），步数闭式
3. **`enterStack_face`**：出口带面**逐字**等于 `pushRd` 入口要求（这是唯一验收）
4. 若 `pushRd` 的入口要求与现 `eval` 出口差超过一帧（形状不兼容），**指出差几格、差什么**

## 判据
`lake env lean` + `lake build PvsNP.SavitchEnterStack` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
跳过去没（首句）、步数、带面差几格（若没过去）、commit、行数、EXIT、公理表。
