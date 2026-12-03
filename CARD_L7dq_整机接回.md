# CARD L7dq · 把 `eTailSel` 接回整机：`emit_full_run'` 出口逐字等于 `emitFrame`

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `3343462`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/EmitFullFixed.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状
- ✅ 老整机：`emit_full_run`（`ffe09f8`）六段 `16k+26` 步落 `eAcc`，**但出口带面 ≠ `emitFrame`**（两处差）
- ✅ 新尾段：`eTailSel_run`（`3343462`，292 行）**出口带面逐字等于 `emitFrame`**，`eTailSel` 恰 `2k+4` 步，自带 δ 不改老文件
- 老尾段 `eTail` 是 `k+4` 步

## 任务（150–220 行）
1. **串新整机**：`eBack` → `eBackWrite` → `eFwd` → `eFwdWrite` → `eTailSel` → `eHome`，记 `emit_full_run_fixed`
2. **重算总账**：老 `16k+26` 里 `eTail` 占 `k+4`，新的占 `2k+4` ⇒ 新总账应为 **`17k+26`**（自己核，别信我这句）
3. **`emit_full_face_fixed`**：出口带面**逐字等于** `emitFrame`（本卡唯一验收）
4. 若整机接起来某段衔接不上（新尾段的入口带面跟前一段的出口带面不匹配），**写出具体差哪一格**

### 硬要求
- **第 3 条是唯一验收**：逐字相等
- 总账自己算，算出来跟我说的不一样就以你算的为准并写明
- 老文件一个字不改

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitFullFixed` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
带面逐字相等成了没（首句）、新总账多少步、衔接有没有问题、commit、行数、EXIT、公理表。
