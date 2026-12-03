# CARD L10j · `OPEN_GAPS.md` 刷新到当前 HEAD + 机检对账

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**只允许改 `OPEN_GAPS.md` 一个已有文件**，其余已有文件一律不动
- 🔴 只 `git add` `OPEN_GAPS.md` + 自己新文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/OpenGapsRefresh.lean`｜**35 分钟**
- 🔴 只读下面 4 个

## 只读这四个
- `OPEN_GAPS.md`（要改的唯一已有文件）
- `PvsNP/NondetTM.lean`（证明 NTM 已存在，反 `OPEN_GAPS.md:40` 的旧话）
- `PvsNP/SavitchRealControl.lean`（五条边的旧清单）
- `PvsNP/SavitchControlEdgesLedger.lean`（如果已存在，读它的 `five_edges_complete`；不存在就跳过）

## 任务（120–180 行 Lean + 文档更新）
1. **新文件 `PvsNP/OpenGapsRefresh.lean`**：只做 `#check` 对账，每条对应 `OPEN_GAPS.md` 的一句事实：
   - `#check PvsNP.NTM` / `#check PvsNP.NTM.NStep`（NTM 存在）
   - `#check` 五条边里**已存在**的定理（按真名；先 `grep` 再写，不许猜）
   - `#check` `PvsNP.SavitchSpaceCount.space_le_of_depth`、`PvsNP.SavitchHSpaceInput.hspaceInp_of_layers`、
     `PvsNP.SavitchSpaceBudgetMono.gapHSpaceReal_false_len1000`、`PvsNP.SavitchGapHSpaceInpReal.GapHSpaceReal.toInp`
   - 加 `example : (5 : ℕ) = 5 := rfl` 一类无害自检，确保文件能编译
2. **更新 `OPEN_GAPS.md`**（只改这一个已有文件）：
   - 顶部 HEAD 改成当前 `git rev-parse --short HEAD`
   - 删掉/改正「仓库没有非确定机器模型」这类过期话，改成 `NondetTM.lean:64`
   - ①-b 的五条边：逐条写「已闭合 / 仍缺」，**带定理名和 commit**；如果 L10i 还没落地，
     就写「L10b/L10d 已闭合 back→merge 与 backOpen→readParent，其余三条在 Ph10」
   - 新增一节「2026-12-03 口径修正」：旧 `HSpace` 假（1000/374/626）、`HSpaceInp` 是唯一正确口径、
     旧 `GapHSpaceReal` 假、`GapHSpaceInpReal` 是修正项
   - ② 自然证明加一句 D13：26 条头条前提不可满足（真空真），别当 RR 实例
3. 文档里每个数字/定理名都必须能在新 Lean 文件里 `#check` 到；对不上就改文档，不许编

## 硬要求
- 只改 `OPEN_GAPS.md`，别碰 `OpenGaps.lean` 或别的 `.md`
- 零 `sorry` / `admit` / 新 `axiom`
- 文档更新后 `lake env lean PvsNP/OpenGapsRefresh.lean` 必须 EXIT=0

## 判据
`lake env lean PvsNP/OpenGapsRefresh.lean` + `lake build PvsNP.OpenGapsRefresh` 均 EXIT=0；
零 error / 零 warning；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
文档刷新了几处（首句）｜`#check` 对账几条｜五条边现状（几条闭合）｜commit｜行数｜EXIT｜公理表｜卡点
