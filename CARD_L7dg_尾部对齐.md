# CARD L7dg · 修 `eTail` 尾部对齐：让出口带面逐字等于 `emitFrame`

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`EmitTM.lean` 的 δ 表**如需改要先在报告里请示**）｜**写文件前先 `ls`**
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜15 分钟硬限｜新文件 `PvsNP/EmitTailFix.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 已钉死（`2fcdef0` + `ffe09f8`，437 行）
- ✅ 六段全通，总账 `emit_full_run`：**`16k+26` 步**（`#eval` 验 k=0/1/2 → 26/42/58）
- 🔴 **出口带面 ≠ `emitFrame`**，两处逐字差（`emit_full_face` / `emit_full_gap` 已证）：
  - 差①：`hd` 后**整块缺 `cellm nd`**（k+1 格被尾串前 k+1 格覆盖）—— `eTail` 的 δ 是**就地写**，没先走过 `cellm nd`
  - 差②：末尾**多一格 blank**（`k+3 > k+1`）
- 实际带面：`start · na · nq' · na' · hd · endCfg · cellm s · endSt · blank`
- 目标带面：`… · hd · cellm nd · endCfg · cellm s · endSt`

## 任务（150–250 行）
1. **先诊断**：`cellm nd` 那块是不是根本没被写？（读 `eTail` 的 δ 与 `cellm nd` 的关系）
2. `eTailSel`：新尾段，先**右走 `k+1` 格**越过（或先写掉）`cellm nd`，再写 `endCfg · cellm s · endSt`
3. **`eTailSel_run`**：步数 + 出口带面**逐字等于** `emitFrame`（这条是本卡验收）
4. 若改不到位，给出「差在哪一格、为什么不能修」的结论

### 硬要求
- **第 3 条是唯一验收**：带面不逐字相等就算没修
- **不许改老文件**；新尾段独立成 `eTailSel`，老 `eTail` 留着不动
- 若必须改 `EmitTM.lean` 的 δ 表，**停下问**，别自己动

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitTailFix` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
带面逐字相等成了没（首句）、差①差②各自怎么修的、新总步数、commit、行数、EXIT、公理表。
