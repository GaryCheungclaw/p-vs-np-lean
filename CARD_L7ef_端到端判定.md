# CARD L7ef · 端到端：让整机真判一个具体 TQBF 小实例

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `871d62d`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchEndToEnd.lean`
- 🔴 改 `.lean` 用整文件 `write`
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（全部件已齐）
- ✅ `init`（`|bs|+2` 步真读带面）、`test`（**真分支**，`test_branch_ne`）、`descend`（1 步）、中点（`dc(l+r)` 步，`midOf_eq` 带面逐字）
- ✅ 真机器：`realTM`（32 态）→ `realTM2`（36 态，含 pop/back）→ `realTM3`（36 态，含 init/test/descend）
- ✅ 空间界：`savitch_space_bound ≤ 4(log₂n+2)²`；`SpaceDecider` 的 `d = 15`
- 🔴 **从来没真判过一个公式**：所有定理都是「某段跑到某构型」，没有一条「输出 = 正确布尔值」

## 任务（180–260 行）
1. **挑最小实例**：一个 1 到 2 个变元的 TQBF（或等价的小公式），把它编进带面（用现成的 `enc` / 带面布局）
2. **`run_to_halt`**：从 `init` 跑到真 halt，步数给闭式或具体数值
3. **`decides_correctly`**：出口进位符 = 该公式的真值（**这条是本卡唯一验收**）。用 `decide` 或 `rfl` 硬核，不许「应当」
4. 另一个实例取反（一个真、一个假），**两个都要对**

### 硬要求
- **第 3 条是唯一验收**：两个实例、一真一假、出口值都对
- 如果有任何一段走不通（例如中途需要还没做的东西），**指出断在哪一段**，别绕
- `#eval` 输出抄进报告当证据

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchEndToEnd` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
两个实例判对了没（首句）、步数、断在哪（若有）、`#eval` 输出、commit、行数、EXIT、公理表。
