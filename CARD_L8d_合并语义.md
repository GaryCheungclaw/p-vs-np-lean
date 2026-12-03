# CARD L8d · 合并语义正确：`merge` 的结果必须等于公式真值

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchMergeCorrect.lean`｜30 分钟｜**10 分钟没进展先提交能编译的部分**

## 背景
`mergeAll`（∧）/`mergeAny`（∨）现在只证了「按 τ 位选两支，两支结果不同」（`merge_two_branches`）。
**没有人证过：merge 的结果等于公式的真值。** 这是语义正确性，跟机器跑得动是两件事。

## 任务（180–260 行）
1. **真值定义**：`evalQF : QF → (赋值 → Bool)`，标准递归语义（∀ 取 all、∃ 取 any）
2. **`merge_sem`**：`mergeAll` 的结果 = `evalQF (∀ 段)`，`mergeAny` 的结果 = `evalQF (∃ 段)`（**唯一验收**）
3. **`merge_two_level`**：两层交替（`∀x∃y φ`）时，merge 链的结果 = `evalQF` 的对应值
4. 给一个反例保护：若把 ∧/∨ 对调，结果会不同（证明语义真的被区分）

## 硬要求
- **第 2 条是唯一验收**：merge 结果 = 真值，逐字或 `iff`
- 第 4 条必须给**具体赋值**让两支不同
- 与机器无关的部分可以纯函数做，但结论必须能接回 `mergeAll`/`mergeAny`

## 判据
`lake env lean` + `lake build PvsNP.SavitchMergeCorrect` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
merge = 真值成了没（首句）、两层交替成没、对调反例、commit、行数、EXIT、公理表。
