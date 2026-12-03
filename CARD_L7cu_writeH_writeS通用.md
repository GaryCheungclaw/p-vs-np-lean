# CARD L7cu · 通用 k 最后两组 leg：writeH + writeS

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限，两组各一 commit｜新文件 `PvsNP/LegGeneral3.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 已完成（模板全齐）
- `legH_general`（`25c240d`）：`m = 2k+5`
- `legs_rew_general`（`df9523b`）：**四段严格同构**，`m = xs.length + 1`（**不随 k 变**）
- `legS_general`（`b1773db`）：`m = 3k+7`（k=1 退化 10）

## 任务（200–280 行）
1. **writeH**：`legW_H_general (k) (hk) (v s')`，步数公式带 k，给闭式
2. **writeS**：把 `preList 1 [] v []` → `preList k [] v []`、`bits 1 s'` → `bits k s'`，给闭式
3. 两组各自 `Leg` 落到流水线下一相位

### 硬要求
- 两组分开 commit
- writeS 的替换若牵连 `preVal` 的长度引理，**先证长度引理再证 leg**
- 若某组实际与 k 无关（像 rew 那样），明说并省掉

## 判据
单文件 `lake env lean` + `lake build PvsNP.LegGeneral3` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
两组各成没成（首句）、两个 `m` 闭式、有没有与 k 无关的、commit、行数、EXIT、公理表。
