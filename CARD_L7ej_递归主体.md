# CARD L7ej · 递归主体：`descend` 之后要能回到上一层并合并结果

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `b4d1658`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchRecurse.lean`
- 🔴 改 .lean 用整文件 `write`
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（`b4d1658`，254 行）
- ✅ **`realTM5` 是真合取机**：`[T,T]` 接受，`[T,F]` `[F,T]` `[F,F]` 全拒绝，四实例本体跑出
- ✅ 累积相与 `acc`：`.bl` 时记入第一位，此后 `z1∧z1=z1` 其余 `z0`
- ✅ 状态数 36 字面，`d = 15` 不变
- ✅ 前置件全齐：`init`（真读）、`test`（真分支）、`descend`（1 步）、中点（`dc(l+r)` 步）、`push`/`pop`（`2·frameWidth n` 步，无队列）、空间账（`≤ 4(log₂n+2)²`）

## 任务（200–280 行）
1. **`popMerge`**：子问题算完后**弹栈回到父层**，并把子结果**合并进位**（存在型 ∨、全称型 ∧）
2. **`popMerge_run`**：步数闭式 + 出口构型逐字
3. **`twoLevel`**：跑「父 → 左子 → 回父 → 右子 → 回父」一整轮，给步数闭式与出口构型
4. 若要判完整的「两个量词交替」，**说明还差什么**（例如量词类型要存哪）

### 硬要求
- **第 3 条是验收**：一整轮（下潜两次、回溯两次）跑出来，构型逐字
- 步数全部闭式
- 状态数变了就写字面数并证不随 n 变

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchRecurse` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
一整轮成了没（首句）、`popMerge` 步数、差什么（若有）、状态数、commit、行数、EXIT、公理表。
