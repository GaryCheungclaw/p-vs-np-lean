# CARD L7ei · 补 `pairRead`：把「只看最后一位」改成真合取

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `0980665`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜15 分钟额度｜新文件 `PvsNP/SavitchPairRead.lean`
- 🔴 改 `.lean` 用整文件 `write`
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（`0980665`，265 行）
- ✅ `decider_rejects`：`acceptsInSpace realTM4 [false] 15 = false`
- ✅ `d` 仍 15，状态数仍 36 字面
- ✅ `[T,T]` → 接受、`[T,F]` → 拒绝
- 🔴 **诚实缺口：`realTM4.init` 只保留最后读到的符号 ⇒ `[F,T]` 也被接受，不是合取**
- 线索：可复用现恒等的 `pushRd/pushWr` 两相做累加，状态空间仍 `Fin 36`、`d=15`

## 任务（150–220 行）
1. **`pairRead` 相位**：读到第一位时**先记进进位符**，第二位与之相与；不是覆盖
2. **`realTM5`**：状态数写字面（若能保持 36 就 36），δ 内容无关
3. **四个实例全对**（本卡唯一验收，用 `realTM5` 本体）：
   - `[T,T]` → 接受
   - `[T,F]` → 拒绝
   - `[F,T]` → **拒绝**（现在错的那个）
   - `[F,F]` → 拒绝
4. 每条都要 `#eval` 或 `decide` 硬核

### 硬要求
- **第 3 条是唯一验收**：四个实例全对，`[F,T]` 必须翻过来
- 必须用本体机器，不许造玩具机
- 若 `Fin 36` 装不下累加状态，**写出需要多少状态并说明原因**

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchPairRead` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
四个实例全对了没（首句，逐个列）、状态数、`[F,T]` 翻过来没、commit、行数、EXIT、公理表。
