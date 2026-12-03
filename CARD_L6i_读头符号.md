# CARD L6i · 读头符号机 `readHeadTM`（扫到 `hd` 读出载荷）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit；单文件 15 分钟内
- 新文件 `PvsNP/ReadHeadTM.lean`

## 1. 背景
`TapeV2.lean` 布局：`start · 左带(d n) · hd n · 右带(d n) · endCfg · 状态块 · endSt`
头符号就是 `hd` 格的载荷 `n`（已按 k 位块语义存）。
本卡：一台机器扫到 `hd`，把载荷 `n` 读进状态（有限）。这是 `stepTM` 的第三个相位。

## 2. 任务（220–320 行）

```lean
def readHeadTM (k : ℕ) : TM (Fin (2^k + 2)) (Option V2Sym)
```
- 右扫找 `hd n`；找到后读它的载荷 `n`（`n < 2^k` 情形下直接进 accept，状态值 = n）
- ⚠️ 若 `hd` 的载荷是**裸 ℕ 编号**（不是 k 位块），那就不能直接读 —— 先看 `TapeV2.lean` 里 `hd` 的载荷类型：
  - 若是 `ℕ`：本卡**只做「扫到 hd」**并把结论写成「状态 = accept、读头停在 hd」，值读取留给后续（报告里说明为什么）
  - 若是块/有限编码：照 `readStateTM` 的做法读出来
- 撞 `endCfg` / 空白 → reject；带子一字不改

### 2.1 定理
1. `readHead_find`：右扫 `d` 格到 `hd`，`d+2` 步后 accept（步数口径同 `SeekTM`）
2. `readHead_run`（若载荷可读）：状态 = n，带子不变
3. `readHead_tape_eq`：左右带逐字不变
4. `readHead_reject`：撞 `endCfg`/空白 ⇒ reject、带子不变
5. `readHead_wf`：`SeqTM.WF`
6. `decide` 小测

### 2.2 禁止
不引 new axiom；不用 `native_decide`；状态里不许塞 List

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadHeadTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
`hd` 载荷真类型是什么、选了哪条路、状态类型、commit、行数、EXIT、公理表。
