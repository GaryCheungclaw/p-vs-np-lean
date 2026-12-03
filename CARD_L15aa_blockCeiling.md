# CARD L15aa — 任意块宽 w 的天花板：2^w − 1

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/BlockCeiling.lean`（唯一可写文件）

## 背景
L15y（`PvsNP/Round15Stuck.lean`，commit `3a0dcb9`）已经查清并证死了一件事：

- 断点**不在第 17 圈**：`C 17 = C 1` 逐字相等，第 17 圈前 35 步与第 1 圈全等，照常落到 `C 18`
- 真断点在 **`k = 15` 的第 40 步**：写回块 `15→14→12→8→0`，第 4 次进位把 `16` 冲出 4 位丢掉，带面第 5 格残留 `z1`，逐字 ≠ `C 0`
- 判定 = **编码限制**（不是结构限制）：`k ≥ 2^w` 时字段永远读不出 `k`
- `w = 5` 跑到 31 圈全部正常（`w5_top_read`：417 步读出 `some 31`）

但它留了一条：**「一般端圈失败」在文件头标为显式假设**，只 `decide` 了 `w = 4 / 5` 两个实例。

## 要做
1. `ceiling_carry`：一般地证「4 次以上进位一定溢出」——形式化 `w` 位加法在 `k + 1 = 2^w` 时进位链必然走到底并丢掉最高位（纯 `Nat` / `Nat.mod` 算术，不许引机器）
2. `field_ceiling`：`k ≥ 2^w → 该字段读出值 = k % 2^w ≠ k`（对任意 `w`，这条 L15n 已有 `wrap` 版，这里要接成「字段」版并写清与 `wrap` 的对应）
3. `end_lap_fails_general`：`w ≥ 1 → 第 (2^w − 1) 圈的写回会丢位`（把 L15y 的显式假设换成本卡的定理；证不动就明确报「还差哪条」）
4. `top_read_general`：`w ≥ 1 → 第 (2^w − 1) 圈可以正常完成、读出 `some (2^w − 1)`，第 `2^w` 圈读出 `0`（把 L15y 的 `w5_top_read` 一般化）
5. 特化对账：`w = 4 → 15`、`w = 5 → 31`、`w = 6 → 63`，逐条与 L15y 的数对上；证 `15 ≠ 31`、`31 ≠ 63`
6. `#eval`：`w = 6` 跑到第 63 圈，打印块读数与 `wrap 6 k` 逐项一致

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/BlockCeiling.lean`；不改 `Round15Stuck.lean` / `BlockWrapMachine.lean` / `BlockWrap.lean`
- 只 `git add PvsNP/BlockCeiling.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.BlockCeiling`
- 零 sorry / admit / 新 axiom
- 编译过立刻 commit，message：`L15aa 任意块宽天花板: 2^w-1+进位溢出一般证+w6跑63圈; 数字15≠31; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..6 各成了没有｜L15y 那条假设换掉没有｜w=6 到 63 圈成不成｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
