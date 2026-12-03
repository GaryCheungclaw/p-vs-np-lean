# CARD L9b · 任意层递归：两层推到任意深度

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchAnyDepth.lean`｜**35 分钟**｜**12 分钟没进展先提交**
- 🔴 **不许通读**：只读下面三个，其余按名字 grep

## 只读这三个
- `PvsNP/SavitchSemantics.lean`（300 行，`accept_iff_true` / `accept_iff_true_two` / `machVal` / `chainAll_eq_stepK_fold`）
- `PvsNP/SavitchMergeCorrect.lean`（342 行，`mergeAll_sem` / `mergeAny_sem` / `merge_two_level`）
- `PvsNP/SavitchDepth2.lean`（538 行，`descend_run` 与互斥出口）

## 任务（250–300 行）
1. **深度参数化** `QFn : ℕ → Type`：`0` 层 = 原子，`k+1` 层 = 量词包 `QFn k`
2. **`evalQFn`**：标准递归语义（偶数层 ∀、奇数层 ∃，或按你的类型定，写清楚）
3. **`chain_depth`**：k 层折叠 = `evalQFn k`
4. **`accept_iff_true_k`（唯一验收）**：`Accept k φ σ ↔ evalQFn k φ σ = true`，**对任意 k**（归纳，不是只给 k=2）
5. `two_is_instance`：`k=2` 时与 `accept_iff_true_two` 一致（一致性检查）

### 硬要求
- **第 4 条是唯一验收**：任意 k，用归纳，不许「k ≤ 2 都试了一遍」
- 语义定义必须**交替**（∀∃∀∃…），不许全 ∀ 或全 ∃ 冒充
- 第 5 条要真对上现有定理的结论（`iff` 或 `rfl`）

## 判据
`lake env lean` + `lake build PvsNP.SavitchAnyDepth` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
任意 k 成了没（首句）、交替语义怎么定义的、k=2 一致性对上没、commit、行数、EXIT、公理表。
