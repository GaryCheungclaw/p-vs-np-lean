# CARD L9a · `hspace`：真机轨迹跑在空间预算内（最硬的一条）

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchSpaceInvariant.lean`｜**40 分钟**｜**12 分钟没进展先提交能编译的部分**
- 🔴 **不许烧 token 在通读上**：只读下面列的三个文件，别的按名字 grep

## 只读这三个
- `PvsNP/SavitchGapBridge2.lean`（281 行，`spaceBudget n = W n*(3W n+1)`、步数界、`gapRequirements_shape`）
- `PvsNP/SavitchSpaceBridge.lean`（149 行，`Cfg.space = left.len+1+right.len`、`space_le_doubling`）
- `PvsNP/SavitchNoPend.lean`（312 行，帧布局与 `frame_on_tape_ok`/`frame_on_tape_in_budget`）

## 任务（250–350 行）
1. **不变式** `inv : Cfg → Prop`：当前构型的 `space` ≤ `spaceBudget n`，且栈深 ≤ d
2. **`inv_init`**：初始构型满足
3. **`inv_step`（核心）**：`inv c → inv (realTM11.step c)`，逐相位给；push/pop 相位最关键（那是唯一会涨空间的地方）
4. **`inv_run`**：`inv c → inv (realTM11.run t c)`（对 t 归纳）
5. **`hspace_proved`（唯一验收）**：`realTM11.run t c0` 的空间 ≤ `spaceBudget n`

### 硬要求
- **第 5 条是唯一验收**，且必须是**无条件**（不是把 `hspace` 当假设再证一遍，那等于没做）
- 逐相位 `step` 必须用**真 δ**（`delta11`），不许用设计层函数
- 哪个相位证不出来，**明确列出来 + 说明它涨多少**，其余照交
- **中途不许把预算改成 n 的函数以外的量**

## 判据
`lake env lean` + `lake build PvsNP.SavitchSpaceInvariant` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
无条件证成没（首句）、覆盖几个相位 / 共几个、证不出的相位列出来 + 涨多少、commit、行数、EXIT、公理表。
