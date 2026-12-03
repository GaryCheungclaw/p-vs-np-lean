# CARD L7dj · 攻克 `leg_transport_m`，收口 `stepV2_run_general_fully_closed`

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `4f60c49`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 20 分钟额度｜新文件 `PvsNP/LegTransportM.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`4f60c49`，378 行，九条桥全证）
- ✅ `c2g_eq` … `c9g_eq` 九条通用 k 桥全成
- ✅ 步数：`m₅ = k+3`、`m₆ = k+1`、`m₇ = k+2`、`m₈ = 2k+4`
- 🔴 **`fully_closed` 未写**，原话原因：
  > `Leg.transport` 与 `▸` 搬运后 `.m` **不透明（非 defeq）**，`leg_transport_m` 的 dependent elimination 失败
- 建议两条路：**① 证 `leg_transport_m`**（把 `.m` 的等式提成定理）**② 直接构造八条 `Leg`**（`rw [c*g_eq]` 进 hne/hacc，不走 transport）

## 任务（150–250 行）
1. **先看清 `Leg` 结构**：`m` 是字段还是定义，`transport` 怎么搬的
2. 走**路线 ①**：`leg_transport_m : (Leg.transport h L).m = L.m` 之类
   - 若 dependent elimination 卡住，试 `cases L` 后 `rfl`、或 `Eq.rec` 消去、或改用 `▸` + `simp only [eqRec_eq_cast]`
3. 路线 ① 不行就转**路线 ②**：直接造八条 `Leg`，每条 `m` 显式给，`hne/hacc` 用已有桥
4. 最后：`stepV2_run_general_fully_closed`（**不带任何 `c*_eq` 前提**的版本），总步数 `12k+36`

### 硬要求
- **本卡唯一验收是第 4 条**，其它都是过程
- 两条路线都试过还不行，写清「卡在哪个 tactic 状态」，别硬凑
- 20 分钟后无论到哪一步都交

## 判据
单文件 `lake env lean` + `lake build PvsNP.LegTransportM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`fully_closed` 成没成（首句）、走的哪条路线、`m` 怎么变的可见、commit、行数、EXIT、公理表。
