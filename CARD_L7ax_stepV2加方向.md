# CARD L7ax · stepV2 加 d=±1：写完状态后再挪头（九段 → 十一分支）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/StepV2Dirs.lean`

## 现状
- `StepFinal2.stepV2_run2`（`2e57e14`）：48 步，零 Leg 假设，但**只覆盖 d=0（不挪头）**
- 两条腿都证好了：
  - 右：`WriteRewindShift.writeRewindShift_run`（`3e0d4ee`）
  - 左：`WriteStateTripleL.writeStateRewindShiftL_run`（`aa0f1da`）
  - 写状态右：`WriteStateTriple.writeStateRewindShift_run`（`1b438b2`）

## 任务（200–300 行）
在 `stepV2` 的「写状态」段之后**按 d 分派**：
- `d = 0` ⇒ 直接 done（现有 48 步）
- `d = 1` ⇒ 接右挪头
- `d = 2`（即 -1 那档）⇒ 接左挪头

### 定理
1. `stepV2_dir_right`：k=1，d=1 时到 accept，步数 = 48 + 挪头步数
2. `stepV2_dir_left`：d=-1 分支同上
3. `stepV2_dirs`：三分支合一（`if` 或 `Fin 3` 匹配）

**缺什么就明说缺什么，别硬凑。** 若分派需要新的相位写法，先只做 `stepV2_dir_right` 一条。

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2Dirs` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
右向成没成（首句）、左向成没成、合一成没成、步数、commit、行数、EXIT、公理表。
