# CARD L8b · 递归一轮真跑：`pushRd → descend → base → back → merge`（96 态本体）

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchRound96.lean`｜30 分钟｜**10 分钟没进展先提交能编译的部分**

## 现状
- ✅ `realTM10`（96 态）已连：`back→merge*`（3 步）、`backOpen→readParent`（`2W+3` 步）、`popRd→base`、`depthInc→pushRd`、`merge*→depthDec`（`cd05fdf`）
- 🔴 **从 `pushRd` 起连续跑一整轮（下潜→base→回溯→merge）从来没人跑过**，都是单段验证

## 任务（200–300 行）
1. **`roundFromPush`**：从 `pushRd` 入口构型起，跑完整一轮：压帧 → `test` → `descend` → 压子帧 → `popRd`/`base` → `back` → `merge` → `depthDec`，落回 `pushRd`（或 `back`），**步数闭式**
2. **`round_face`**：出口带面逐字（唯一验收）
3. **`round_twice`**：连跑两轮，构型逐字，证明可以迭代
4. 若某一段跑不通，**指出断在哪一相位、缺什么**

## 硬要求
- **第 1 条是唯一验收**：一整轮连续跑，不是分段
- 不许用 `run_add` 把分段包装成整轮
- 步数必须给

## 判据
`lake env lean` + `lake build PvsNP.SavitchRound96` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
一整轮连续跑通了没（首句）、步数、两轮成没、断在哪（若有）、commit、行数、EXIT、公理表。
