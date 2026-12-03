# CARD L7dh · 完整构型跑 n 轮：`TStepFull` 与真机的对应

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（HEAD 应含 `90094e4`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/TStepFullRun.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 已定（`90094e4`，325 行）
- ✅ `fullCfg_separates`：d=0 与 d=2 完整构型**不等**，靠**状态分量**分开（带面与 headPos 都相同）
- ✅ 状态结构 `LegSt := PhD ⊕ (PhE ⊕ PhL)`，三定理焊死真实停机相位
- ✅ `fullCfg_roundtrip`：全 d 成立，`entryFromFull (exitFullCfg d v s') = ⟨d, v+exitHeadPos d v s', s'⟩`
- ✅ d=1 `v ↦ v+2`；d=2 方向读回 2（带面版读成 0）
- ✅ 焊真机一条：`exitFullCfg_tape_zero_is_run`

## 任务（180–260 行）
1. **`TStepFull n`**：`Nat.rec` 迭代 `step2Full`（用 `entryFromFull` 建下一轮）
2. **`TStepFull_dir`**：方向在 n 轮里守恒（三条腿各自不变）
3. **`TStepFull_one_v`**：d=1 的 `v` 每轮 `+2`，n 轮后 `v + 2n`（真计数）
4. **`TStepFull_zero_two_stable`**：d=0/d=2 n 轮后 `v` 不变，**但状态分量逐轮保持可区分**（这是本卡的新东西：证明「不动」不等于「退化」，两条腿靠状态仍然分得开）
5. 若能把 n 轮的结果焊到真机（`stepDirDecide_run_*` 的 n 次复合），加一条 `TStepFull_agree_run`；做不到就说明缺什么

### 硬要求
- **第 4 条是本卡的核心理由**：上次栽在「迭代不变 = 假进度」，这次要证清「不变的是 v，不变的是哪一件，以及为什么这不算退化」
- 第 5 条做不到不扣分，但要说清缺什么

## 判据
单文件 `lake env lean` + `lake build PvsNP.TStepFullRun` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
第 4 条成了没（首句）、第 5 条焊没焊上、n 轮后三条腿分别什么样、commit、行数、EXIT、公理表。
