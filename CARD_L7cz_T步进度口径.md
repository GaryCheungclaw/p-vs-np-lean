# CARD L7cz · T 步进度口径：d=0 / d=−1 抽不出进度，怎么办

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/TStepProgress.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 已定论（`9419926`，312 行）
- ✅ `step2Real` 从出口构型**逐字**取带面/读头，出口参数回写
- ✅ d=+1：每轮 `v + 2`（`TStepReal_one_v`），**真进度**
- ✅ 非恒等：`TStepReal_one_ne`
- 🔴 **d=0 / d=−1 前移量 = 0**（`exitHeadPos_zero/two` 都是 0），因为出口读头停在 `start` ⇒ **光看 headPos 抽不出进度**

## 任务（150–250 行）
1. **给 d=0 / d=−1 找真正的进度量**：进度不一定要是 headPos。候选：
   - 出口带面内容（`exitTape 0 v s'` 与入口带面的差）
   - `s'`（三腿里 `s'` 会不会变？）
   - 带面长度
2. 对每条腿证一条：**「n 轮后某个量真的变了」**（`≠` 或 `= 初值 + n·常数`）
3. 若三条腿中有的**真的一点不变**（连 s' 也不变），**就明说它是一步到底的腿，不需迭代** —— 这也是有效结论

### 硬要求
- **每条腿都要有一个可测的变化量，或者一条「确实不变」的定理**
- 不许用「视图装箱后不同」这种平凡差异当进度（那是标签不同，不是机器进度）
- 结论写进文件头（中文，5 行）

## 判据
单文件 `lake env lean` + `lake build PvsNP.TStepProgress` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
三条腿各自的进度量（或「不变」）（首句）、哪个量最靠谱、commit、行数、EXIT、公理表。
