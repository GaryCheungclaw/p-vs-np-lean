# CARD L6s · 续证 `writeStateTM`（先破 `range_bitAt`，再补 run 与往返）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜**不改 `PvsNP/WriteStateTM2.lean`**（只 import 复用其机器与单步引理）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit；**15 分钟硬时限，到点必停**
- 新文件 `PvsNP/WriteStateFull.lean`

## 1. 上轮卡点（原文）
`range_bitAt`：`(range k).map (bitAt k n ·) = ((range k).map (n / 2^· % 2)).reverse` 的归纳没做出来
（`range_succ_eq_map` 下 `map_congr_left` 槽位没对齐），连带 `block_map` 卡住，
所以 `writeState_run`、`writeState_cells_eq`、`writeState_reject`、`writeState_align` 都没证。

**上轮自己给的方案**：用 `List.getElem_reverse` 走 `get` 路线绕开 map/range 重排。

## 2. 任务（200–320 行，按顺序，能证几条交几条）

1. **`range_bitAt`**（第一优先，30–60 行）
   - `bitAt k n i = n / 2^(k-1-i) % 2`
   - 目标：`(range k).map (bitAt k n ·) = ((range k).map (fun i => n / 2^i % 2)).reverse`
   - 走 `getElem_reverse` 路线：两边取第 j 位相等即可，避免整体 map 重排

2. **`block_map`**：块映射对齐（依赖 1）

3. **`writeState_run`**：扫描距离 + 1 + k 步后，k 格 = `stateBlockR k n`，accept

4. **`writeState_align`（往返，本卡最值钱）**：写 n 之后再读，读回 n
   - 可 import `ReadStateTM`，用其 `readState_run` 对同一带子实例化

5. （有余力）`writeState_cells_eq`、`writeState_reject`

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改 `WriteStateTM2.lean` / `ReadStateTM.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteStateFull` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 15 行）
`range_bitAt` 通没通（句首要答）、`writeState_align` 通没通、commit、行数、EXIT、公理表、剩余缺口。
