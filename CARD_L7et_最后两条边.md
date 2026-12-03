# CARD L7et · 补最后两条边，然后真跑完一个 ∀∃

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `1ba3bdd`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜30 分钟额度｜新文件 `PvsNP/SavitchFinalLoop.lean`
- 🔴 改 .lean 用整文件 write
- 🔴 **10 分钟没进展就先提交能编译的部分**

## 只剩两条边（`1ba3bdd` 的 `plan_table` 已给相数）
1. **`back → merge*`**：**2 相**（`bkShift` 右移 + `bkJoin` 并格）。头在进位格，要移到 scratch 头并改栈/草稿
2. **`backOpen → readParent`**：**`2W+3` 相**（`peekN` 走格器，头走到 `parentAccOffset n = 2W+2`）

已落地 3 条：`popRd→base`（1 相）、`depthInc→pushRd`（1 相）、`merge*→depthDec`（1 相）。当前 `realTM9` = **76 态**（19 相位 × 4）。

## 任务（250–350 行）
1. **`back→merge*` 真 δ**：两相，`bkShift` + `bkJoin`，各自 `step_eq` 逐字
2. **`backOpen→readParent` 真 δ**：`peekN` 走格器 `2W+3` 相，给 `readParentSteps`
3. **`realTM10`**：状态数写字面（76 + 新的，自己算），δ 内容无关
4. **`full_decide`（本卡唯一验收）**：从 `init` 起，真机器一路跑到 `halt`，判一个 ∀∃ 实例，**出口 `z1`**；再来一个**假实例**，出口 `z0`。两个都 `decide` 或 `rfl` 硬核

### 硬要求
- **第 4 条是唯一验收**：两个实例、一真一假、**全程真 δ**、从 `init` 起跑（不是从 `pushRd`，不是塞草稿）
- 若中途断链，**指出断在哪一相位、缺什么**，不许绕
- 状态数字面写死，不随 n 变
- 做不完按 1→2→3 顺序交，第 4 条做不了就明确说「差哪一段」

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchFinalLoop` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
两条边成了没、`full_decide` 一真一假成了没（首句要这个）、断在哪（若有）、状态数、commit、行数、EXIT、公理表。
