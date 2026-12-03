# CARD L7ce · 发带机段 B/C（`eBack`+`eBackWrite`，然后 `eFwd`+`eFwdWrite`）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`EmitTM.lean` 只 import）｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限，**一个小段一 commit**｜新文件 `PvsNP/EmitRun.lean`

## 现状（`16e3174`，283 行，段 A 全绿）
- ✅ 8 个相位 δ 全表、总函数、14 条逐相位转移引理
- ✅ 双向走（`emitTM_two_way`）
- ✅ 插入 vs 替换：`eFwdWrite` 用 `symCode/symDec` 把原符号带进状态右移
- ✅ 关键修正：`eBack` 按已知前缀长 `3(k+1)` **数步左走**，不探空（越过左端会在 `left` 造 blank，`flat` 就不等 `emitFrame`）
- ✅ `eTail` 的 `s` 烘进 δ（不是带上 0 步补）

## 任务（200–300 行）
1. **段 B**：`eBack_run`（`3(k+1)` 步到底）+ `eBackWrite_run`（写 `start`，右移一格）
2. **段 C**：`eFwd_run`（右走到项尾）+ `eFwdWrite_run`（带符号右移 + 块首写 `hd`）
3. 每段给出：步数、出口相位、出口带面（逐字写清，别写「类似」）

### 硬要求
- **先 B 后 C**，B 不通不碰 C
- `eBack` 的步数用步计数，别用「探到空白为止」
- 出口带面必须给出显式 `blk` 分解，别用「原样」

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitRun` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
段到第几（首句）、各段步数、出口带面写法、commit、行数、EXIT、公理表。
