# CARD L10f · 修正版缺口 `GapHSpaceInpReal`：旧 ⇒ 新 + 旧版反例接入

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchGapHSpaceInpReal.lean`｜**30 分钟**
- 🔴 只读下面 3 个

## 只读这三个
- `PvsNP/SavitchHSpaceInput.lean`（`HSpaceInp` / `RunsInSpaceInp`）
- `PvsNP/SavitchSpaceBudgetMono.lean`（`gapHSpaceReal_false_len1000` / `spaceBudget_mono`）
- `PvsNP/SavitchSliceGapFinal.lean`（`NSize` / `HSpace` / `GapHSpaceReal`）

## 任务（100–160 行）
1. **`HSpace.toInp`**：`HSpace M n x → HSpaceInp M n x`
   - 两边都是 `∀ i ≤ configCount …`，只是界从 `spaceBudget n` 放宽到 `|x| + spaceBudget n`
   - `omega`
2. **`GapHSpaceInpReal`** 定义：`∃ n, NSize n x ∧ HSpaceInp realTM11 n x`
3. **`GapHSpaceReal.toInp`（验收）**：`GapHSpaceReal x → GapHSpaceInpReal x`
   - 解构 `⟨n, hns, hsp⟩`，用第 1 条
4. **旧版反例接入**：`example (x) (hx : x.length = 1000) : ¬ GapHSpaceReal x :=`
   `SavitchSpaceBudgetMono.gapHSpaceReal_false_len1000 x hx`
   （如果名字不完全一致，先 `grep -n "len1000\|len_thousand"` 找真名，报告里写真名）
5. **文件头注释**：写清「旧 `GapHSpaceReal` 假、修正版 `GapHSpaceInpReal` 是唯一正确口径；
   本文件只证旧 ⇒ 新，不证新口径对 `realTM11` 成立（那要真机轨迹界，仍是缺口）」

## 硬要求
- 第 1、3 条必须真证，不许把结论写成假设
- 零 `sorry` / `admit` / 新 `axiom`
- 不许改 `SavitchSliceGapFinal.lean` 的旧定义

## 判据
`lake env lean PvsNP/SavitchGapHSpaceInpReal.lean` 与
`lake build PvsNP.SavitchGapHSpaceInpReal` 均 EXIT=0；零 error / 零 warning；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`GapHSpaceReal.toInp` 成了没（首句）｜旧版反例真名｜commit｜行数｜EXIT｜公理表｜卡点
