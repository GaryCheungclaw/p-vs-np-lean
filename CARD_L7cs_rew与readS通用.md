# CARD L7cs · 通用 k 第二、三组 leg：`rew2–rew5` 一条 + `readS`

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限，一组一 commit｜新文件 `PvsNP/LegGeneral2.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`25c240d`，180 行，`legH_general` 已通用）
模板与结论：
- `m=7` 是**步数（块宽类）**：`preList` 宽 `k+3` + 收尾 `k+2` = `2k+5`，k=1 退化 7
- 相位下标九站表与 k 无关
- 旧 `legH` 的 `hv : v < 2` 就是 `v < 2^1`，**证明内部无别的硬编码**

## 其余六段清单（上一线给的，照此推）
1. ① **rew2–rew5 共用一条「沿途恒 go」引理**，`m` 不变 ← 本卡做这组
2. ② **readS 同构照抄**，条件换 `s' < 2^k` ← 本卡做这组
3. ③ writeH 步数公式带 k（下一卡）
4. ④ writeS 把 `preList 1`→`preList k`、`bits 1`→`bits k`（下一卡）
5. ⑤ 48 步总账变 `Σ mᵢ(k)`，`(7,1,10,4,2,3,6)` 全是步数、无相位下标（最后收口）

## 任务（200–280 行）
1. **组一**：`leg_rew_general` —— 四条重写 leg（rew2/3/4/5）共用一条「沿途恒 go」引理，一次收四条
2. **组二**：`leg_readS_general` —— 照 `legH_general` 同构，条件换 `s' < 2^k`，步数 `m` 显式含 k
3. 两组的 `m` 各给闭式

### 硬要求
- **组一二分开 commit**
- 组一若发现四段并非同构，**明说哪段不一样**
- 别碰 writeH / writeS

## 判据
单文件 `lake env lean` + `lake build PvsNP.LegGeneral2` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
两组各成没成（首句）、rew 是否真同构、两个 `m` 闭式、commit、行数、EXIT、公理表。
