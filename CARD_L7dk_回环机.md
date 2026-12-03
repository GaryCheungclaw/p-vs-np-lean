# CARD L7dk · 造回环机：让「第二轮」是接着跑，不是换台机器重跑

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `ddbec46`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 20 分钟额度｜新文件 `PvsNP/StepLoopMachine.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`ddbec46`，284 行）
- ✅ `TStepFull_zero_two_stable`：d=0/d=2 跑 n 轮，带面/读头/`v` 全不变，**但完整构型靠状态始终不等**（`exitSt 0 = phAcc` vs `exitSt 2 = PhL.base phAcc`）
- ✅ `TStepFull_dir` 方向守恒；d=1 `v ↦ v+2n`
- ✅ 单轮焊真机：`TStepFull_{zero,one,two}_weld`（起始出口带面 = `run 49/58/75` 停机带面）
- 🔴 **n 轮焊不上**，缺两件（原话）：
  - (a) **停机配置 `St(stepV2Wire…)` → 入口 `St(stepV2…)` 的嵌入引理缺失** ⇒ 第二轮是「换机器重跑」不是「接着跑」
  - (b) d=1 每轮 `run 58` 的参数在变（`v, v+2, …`），库里只有单参数版

## 任务（200–300 行）
1. **(a) 优先**：写嵌入引理 `haltToEntry`，或直接造一台**回环机** `stepV2Loop`：它的接受态**就是**下一轮的 `initCfg`
   - 优先做「回环机」：这是通用机该有的样子，也是 BGS 对角化真正要的东西
2. **(b)**：`stepDirDecide_run` 的参数化版（`v` 作参数，不写死）
3. **`loopRun n`**：n 轮跑通，d=1 时 `v ↦ v+2n`，d=0/d=2 时配置回到原点但状态可分
4. 若回环机构造超出额度，就把 (a) 的嵌入引理单独证出来交

### 硬要求
- **第 1 条是核心**：这台「会重复的机器」是 T 步真正的地基
- 不许把「换机器重跑」当「迭代」糊过去（`ddbec46` 已经点出这是两回事）
- 做不完交第 1 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepLoopMachine` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
回环机成了没（首句）、嵌入引理怎么写的、`loopRun` 三条腿各自什么样、commit、行数、EXIT、公理表。
