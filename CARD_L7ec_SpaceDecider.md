# CARD L7ec · 把 36 态机器接成 `SpaceDecider`，填 `SliceGapFor` 第一项

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `7f6963e`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchDecider.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（三件已齐，全部真机器层）
- ✅ `7bbc9a3`：`realTM : TM (Fin 32) (Fin 5)`，`step_eq`（push 两相）+ `step_eq_idle`（六相）+ `run_eq`
- ✅ `7f6963e`：**状态数 36**（`popE` 拆 `popRd`/`popMv` ×4 进位），`step_eq_pop` / `step_eq_back` 逐字
- ✅ **分相的根因已证**：`pop_two_space` —— 单带不能凭空删格，带格总数守恒
- 🔴 `SliceGapFor`（`TqbfRoute.lean:130`）要 3 项，**第一项「一台 `SpaceDecider`（δ 表 + 固定指数 `s.d`）」现在有料可填**

## 任务（200–280 行）
1. **读 `SpaceDecider` 的定义**，列出它要哪些字段（机器？指数？接受判据？）
2. **造实例**：用 36 态机器填进去，指数 `s.d` 给具体值并说明依据（Savitch 的 `O(log²n)` ⇒ `d` 是多少，自己算）
3. **`decider_ok`**：接受判据正确（跑完 hit halt 的状态对应什么布尔值）
4. **`space_field`**：空间字段 ≤ `|x|^d + d`（若这项要求输入长度口径，而现有的是图规模口径，**列出换算缺口**，别硬填）

### 硬要求
- **第 2 条必须给 `d` 的具体数值**
- 第 4 条口径对不上就列差，不许拿图规模冒充输入长度
- 真机器必须是 `7f6963e` 那台，不许另造一台弱化版

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchDecider` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`SpaceDecider` 填上了没（首句）、`d` 的值、接受判据、空间口径差在哪、commit、行数、EXIT、公理表。
