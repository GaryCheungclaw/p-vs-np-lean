# CARD L8h · 语义总桥：机器接受 ↔ 公式真值

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchSemantics.lean`｜30 分钟｜**10 分钟没进展先提交**

## 现状
- `mergeAll_sem` / `mergeAny_sem`：merge 结果 = `evalQF` 真值（`SavitchMergeCorrect.lean`）
- `merge_two_level`：两层交替也对
- 🔴 **没有人证过：整台机器接受一个公式 ⟺ 那个公式为真**

## 任务（200–280 行）
1. **`Accept` 定义**：机器在给定输入构型下跑到 `halt` 且进位为 `z1`
2. **`accept_iff_true`（唯一验收）**：`Accept φ σ ↔ evalQF φ σ = true`，对一到两层量词的公式给全
3. **`accept_iff_true_two`**：`∀x∃y` 形态，两层
4. **反例保护**：把 ∧/∨ 对调后 `accept_iff_true` 不成立（给具体赋值）

## 硬要求
- 结论必须能**接回真机**（用 `mergeAll`/`mergeAny` 或 `stepK`），不许只在纯函数层
- 一到两层量词够，不用做全递归
- 第 4 条必须给具体值

## 判据
`lake env lean` + `lake build PvsNP.SavitchSemantics` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
iff 成了没（首句）、覆盖几层量词、反例、接回真机的方式、commit、行数、EXIT、公理表。
