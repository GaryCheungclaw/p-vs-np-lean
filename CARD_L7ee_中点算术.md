# CARD L7ee · 中点算术：把「区间对半」做成机器能算的，接上 `descend`

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `048a80b`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchMidpoint.lean`
- 🔴 改 `.lean` 用整文件 `write`
- 🔴 **8 分钟没进展就先提交能编译的部分**（上一轮有子线静默挂 26 分钟，文件带错留在盘上）

## 现状（`048a80b`，272 行）
- ✅ `test` **真分支**：头格 `md` → `.descend`，否则 → `.halt .z1`；`test_branch_ne` 是见证，不是恒等相位
- ✅ `init`：逐格读带面，`|bs|+2` 步（空输入 1 步），出口构型逐字
- ✅ `descend`：左摆一格、写回、读左邻（1 步）；`descend_then_halt` / `descend_then_split` 两格读入分派（2 步逐字）
- ✅ **状态数 36 字面**（9 相位 × 4 进位），`realTM3`，δ 内容无关
- 🔴 **诚实标注：区间对半的二进制中点运算没做**，只做了头摆 + 两格读入的形状

## 任务（180–260 行）
1. **中点算术**：给区间 `[l, r]` 算 `mid = (l+r)/2`，**用带上的计数器**（`24deea8` 的一元计数器可直接用，或二进制）完成加减右移
2. **`mid_run`**：步数闭式 + 出口构型逐字（`mid` 落在指定格）
3. **`descend_mid`**：`descend` 之后接着算中点，一条链给出两段区间 `[l,mid]`、`[mid,r]` 压栈的入口形态
4. 若一元计数器做除法太慢（步数爆炸），**改用二进制并给新的步数闭式**，说明为什么换

### 硬要求
- **第 1 条是验收**：中点必须**机器算出来**，不许用 `Nat.div` 这种「数学算」
- 步数全部闭式
- 状态数若变，写字面数并证不随 n 变

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchMidpoint` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
中点成了没（首句）、用的什么计数制、步数闭式、状态数、commit、行数、EXIT、公理表。
