# CARD L7en · 全程真 δ 的端到端：`realTM7` 本体判 ∀∃ 两实例

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `6a6c241`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchFullRun.lean`
- 🔴 改 .lean 用整文件 write
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（`6a6c241`，592 行）
- ✅ **16 相位全部真 δ**：`popE`（两相 `popRd`/`popMv`）、`merge`（`mergeAll` ∧ / `mergeAny` ∨，按 τ 位选，见证 `merge_two_branches`）、`depthInc`/`depthDec`（二进制进位链，最坏 `W+1` 微步）、`backOpen`
- ✅ **状态数 `Fin 64`**（16 相位 × 4 进位），不随 n 变，`step_eq` 覆盖全部 16 相位逐字
- ✅ 机器里**已经没有任何恒等相位**
- 🔴 还从来没让这台机器**从头跑到尾判一个公式**

## 任务（180–260 行）
1. **`fullRun`**：从 `init` 起，真机器一路跑到真 halt（含下潜、base、回溯、merge 全段），给步数闭式或具体数
2. **`fullRun_accept`**：∀∃ 的一个**真**实例，出口 `z1`，`decide` 或 `rfl` 硬核
3. **`fullRun_reject`**：同公式的一个**假**实例，出口 `z0`
4. 若中途某段接不上（相位衔接、编码偏移），**指出断在哪一相位**

### 硬要求
- **第 2、3 条是唯一验收**：一真一假，本体机器，出口值硬核
- 不许用设计层函数顶替（`SavitchAlternation` 的 `twoLevel_forall_exists` 已经有了，本卡要真 δ 跑出来的）
- 步数必须给

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchFullRun` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
本体从头跑到尾成了没（首句）、两实例出口值、步数、断在哪（若有）、commit、行数、EXIT、公理表。
