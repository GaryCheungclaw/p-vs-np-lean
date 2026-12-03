# CARD L7bu · 用 `Seg` 做三方向分派（`stepDir`）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepDispatch.lean`

## 弹药
- `LayeredSim.Seg`（`977048a`）：`structure Seg (M : TM Q Γ) {n, entry, exit, run_eq}`，`trans_same` / `trans_blank`（单向）/ `chain`
- 44 步？ 不 —— 三条腿：
  - d=0：`StepFinal2.stepV2_run2`（48 步）
  - d=1：`StepV2Compose.stepV2_shift_right_run`（57 步）
  - d=-1：`StepV2ComposeL.stepV2_shift_left_run`（71 步，两腿链）

## 任务（120–200 行）
1. 把三条腿各包成一个 `Seg`
2. `stepDir`：按 `d ∈ Fin 3` 选段（`d=0`→48、`d=1`→57、`d=2`→71）
3. `stepDir_run`：无论哪条，**出口构型都是同一族的「一步模拟结束」形态**（写清差在哪、用 `TapeBlankEq` 还是逐字）
4. `decide` 小测三条各一次

### 硬要求
- **三条腿的出口形态必须对照写清**（今天栽在这上面三次）
- 若出口不能统一成一个谓词，**明说不能**，并给出「至少要统一到哪一层」的建议
- 别碰 `stepV2Decide`（另一条线在改）

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepDispatch` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
三条腿都包成 Seg 了没（首句）、出口能否统一、步数三个、commit、行数、EXIT、公理表。
