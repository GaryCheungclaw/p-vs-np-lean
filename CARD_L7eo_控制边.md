# CARD L7eo · 连控制边：`init → test → descend → pushRd`，`back → merge`，`popRd → base`

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `f7b8e99`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchControl.lean`
- 🔴 改 .lean 用整文件 write
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 病根（`f7b8e99` 全跑打出来的）
- 🔴 **`realTM7.start` 是个死点**：`init` 相位**无名入边也无出边**，`run k start = start`（`never_halts_from_start` 已钉死）
- 🔴 **五项仍是恒等相位**：`init / test / descend / back / backOpen`
- 🔴 **控制边全缺**：`test→descend`、`descend→pushRd`、`back→合并`；`popRd/base/popMv/merge*/depth*` **无入边**（`back` 是汇）
- ✅ 已成的：`run_eq_iterK` 引擎（任意 `k,s`），一真一假两实例 `run 3` 硬核

## 任务（220–300 行）
1. **`init` 出边**：读到空白 → 转 `test`（真 δ，不是恒等）
2. **`test → descend`**、**`descend → pushRd`**：两条控制边，符号相关（`md` 与非 `md` 分两支）
3. **`back → merge`**：回溯后按 τ 位进 `mergeAll` 或 `mergeAny`
4. **`popRd → base`**：弹到最后一级转 base 判定
5. **`control_complete`**：15 个相位**每个都有入边或就是 start**（这条是本卡验收，形式化：给出每个相位的入边来源）

### 硬要求
- **第 5 条是唯一验收**：不能有第二个死点
- 每条边都要给 `#eval` 或定理证据
- 状态数若变，写字面数并证不随 n 变
- 做不完按 1→2→3→4→5 顺序交，**并明确指出还剩几个死点**

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchControl` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
还剩几个死点（首句）、连了哪几条边、`control_complete` 成没、状态数、commit、行数、EXIT、公理表。
