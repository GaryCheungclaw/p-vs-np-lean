# CARD A20 · 三块拼一条：`t` 步 = 规模 `9·t·(2t+1)` 的 DAG

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeCompact.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeCompact.lean`｜**25 分钟**

## 背景（三块已经齐了）
- A15/A16（`SpaceTimeBridge`）：每格 **9 门**，`totalGatesClosed t m = 9tm + 0`，常数项为 0。
- A18（`SpaceTimeBand`）：`cellAt_one_eq_step` 无前提、`band_step_any` 唯一前提 `¬ halted`。
- A19（`SpaceTimeTruncate`）：`beyond_reach`（超半径 `t` 的格不变）+ `truncate_ok`（窗口内由初始 `t` 窗 + 状态决定）+ `headAt_natAbs_le`，`windowCount t = 2t+1`。
- **缺的就是把它们拼成一条**：`t` 步计算 ↔ 一个规模 `9·t·(2t+1)` 的有限 DAG。

## 只读这几个
- `PvsNP/SpaceTimeTruncate.lean`（`beyond_reach` / `truncate_ok` / `windowCount`）
- `PvsNP/SpaceTimeBridge.lean`（`totalGatesClosed` / `stepGate`）
- `PvsNP/SpaceTimeBand.lean`（`cellAt_one_eq_step`）

## 任务（120–170 行）

1. **规模公式（验收 1，核心）**：
   ```lean
   theorem spaceTimeSize (t) : spaceTimeSize t = 9 * t * (2 * t + 1)
   ```
   （`spaceTimeSize` 自己定义：`t` 个时刻 × `2t+1` 格 × 每格 `stepGate` 门数。）
2. **截断后仍算得对（验收 2）**：
   ```lean
   theorem compact_agrees (t p) (h : |p| ≤ t) : 截断 DAG 在 (t,p) 的取值 = cellAt t p
   ```
   用 `truncate_ok` 拿窗口内决定权，用 `beyond_reach` 说明边界外不参与。
3. **规模-时间对照（验收 3）**：给一条可直接引用的不等式，说明「`t` 步计算 ⇒ 规模 `9t(2t+1)` 的 DAG」成立，并列出 `t=1..5` 的数值 `[9·1·3, 9·2·5, 9·3·7, 9·4·9, 9·5·11] = [27,90,189,288,405]`。
4. **数字**：`#eval` 上面五个值；证 `(27:ℕ) ≠ 9`、`(405:ℕ) ≠ 45`、`(9:ℕ) ≠ 19`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 拼不上就报「哪一块的接口对不上（窗口内 vs 窗口外 / 门数口径 / 时刻索引）」，不许把三条定理并列放着冒充拼接

## 判据
两条命令 EXIT=0；`spaceTimeSize` 闭式 + `compact_agrees`；`27 ≠ 9`

## 报告（≤ 9 行）
拼成没成（首句）｜规模公式｜`t=1..5` 五个值｜接口哪块对不上（若没成）｜数字｜
commit｜行数｜EXIT｜公理表
