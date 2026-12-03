# CARD L8i · 空间与步数口径：接回 `SliceGapFor`

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchGapBridge2.lean`｜30 分钟｜**10 分钟没进展先提交**

## 现状（`cefd8e2` 列过三项口径差）
1. 图规模 `n` 与串长 `|x|` 的换算：库内没有（`GraphScaleBridge` 只钉纯算术）
2. 单带步数界只给 `≤ |x|+1+configCount`，推不出 `≤ S`
3. `savitch_space_bound ≤ 4(log₂n+2)²`（`ebea94b`）与 `SliceGapFor` 要的形态不一致

## 任务（200–280 行）
1. **步数界**：给单带一步的构型数上界，推出 `run t` 的步数 `≤` 某个只依赖 `W` 的量，**闭式**
2. **空间界接形**：把 `4(log₂n+2)²` 改写成 `SliceGapFor` 要的形态（或指出差哪个因子）
3. **`n` 与 `|x|`**：给一个明确的换算或明确判定「库内无法换算，需外部假设」，**不许编**
4. **`gap_requirements`**：三项各给「已满足 / 差什么」，能形式化成表就形式化

## 硬要求
- **第 1 条是唯一验收**：步数界闭式，且是从真 δ 推的，不是假设
- 第 3 条做不到就明说，**不许糊**
- 不做假定理

## 判据
`lake env lean` + `lake build PvsNP.SavitchGapBridge2` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
步数界闭式（首句）、空间界接上了没、n 与 |x| 判定、三项各差什么、commit、行数、EXIT、公理表。
