# CARD L7eh · 收口：用 `realTM4` 重填 `SpaceDecider`，本体判两个实例

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `1d8681c`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜15 分钟额度｜新文件 `PvsNP/SavitchDecider2.lean`
- 🔴 改 `.lean` 用整文件 `write`
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（`1d8681c`，252 行）
- ✅ **`realTM4`（`Fin 36` 本体）能判假了**：`[false]` → `z0`（state 34），`[true]` → `z1`（state 35）
- ✅ 病根定位在**相位层**：`realTM3.init` 读到空白时强制写 `.bl`，丢掉最后读到的符号
- ✅ 修法两处：`init` 空白步保留进位符（`st2 .test (carryOf2 q)`）；`test` 同时读头格与进位符
- ✅ `not_always_accepts` / `accepts_true_case` / `decides_singleton` 全部本体跑出

## 任务（120–200 行）
1. **重填 `savitch36' = ⟨36, 5, realTM4, d=15⟩`**：把 `04ab1c4` 那台换成 `realTM4`，`decider_ok` 重证
2. **`decider_rejects`**：`acceptsInSpace` 对 `[false]` 为假（这以前不可能，现在要成立）
3. **两实例端到端（本体）**：`x∧y` 的 `[T,T]` / `[T,F]`，用 `realTM4` 系列真跑，出口进位符一真一假
4. 若第 3 条需要还没做的「两变元读入」相位，**指明缺哪个相位**，做完 1–2 就交

### 硬要求
- **第 2 条是验收**：`acceptsInSpace` 对具体输入返回假
- 必须用 `realTM4` 本体，不许造新玩具机
- `d = 15` 若因状态数变化而需要改，**自己重算并说明**

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchDecider2` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`decider_rejects` 成了没（首句）、`d` 还是不是 15、两实例成没、缺哪个相位（若有）、commit、行数、EXIT、公理表。
