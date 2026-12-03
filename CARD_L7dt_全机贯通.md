# CARD L7dt · 收尾：`eTailSel` 给配置级出口，全机贯通到 `eAcc`

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `87557fc`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`EmitTailFix.lean` 是你上一轮的文件，允许续写）｜**写文件前先 `ls`**
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`；暂存区里若有别人的文件先 `git status` 看清**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/EmitAccReach.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`87557fc`，129 行）
- ✅ `emit_full_face_fixed`：出口带面**逐字等于** `emitFrame`
- ✅ 新账：A–D 段 `11k+14` + 尾段 `2k+4` = `13k+18` 到 `eHome` 入口
- ✅ 接老 `eHome_run` 再 `5k+8` ⇒ 全机 **`18k+26`**（我卡上写 `17k+26` 又算错了，以 `87557fc` 为准）
- 🔴 **唯一没形式化**：`eTailSel_run` 只给**带面**，没给**配置级**出口 ⇒ `eHome` 接不上

## 任务（100–180 行）
1. **`eTailSel_run_cfg`**：把 `eTailSel_run` 升级成**配置级**（给出完整 `Cfg`，含状态与读头），这样下一段才能直接接
2. **`eHome_reach`**：从该配置接老 `eHome_run`，证落 `eAcc`
3. **`emit_acc_run`**：全机一条定理，`18k+26` 步到 `eAcc`，出口带面逐字等于 `emitFrame`
4. 若 `eTailSel_run_cfg` 的证明需要重跑一遍尾段（因为原证明只跟踪带面），**接受这个代价**，别绕

### 硬要求
- **第 3 条是唯一验收**：一条定理、`18k+26` 步、带面逐字相等
- 不许用 `run_add` 把「两段分别跑」包装成一条
- 提交前 `git status` 看清暂存区，别把别人的文件带进来

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitAccReach` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
全机一条定理成了没（首句）、总步数、`eHome` 接上了没、commit、行数、EXIT、公理表。
