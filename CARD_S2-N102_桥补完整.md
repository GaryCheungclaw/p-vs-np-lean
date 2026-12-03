# CARD S2-N102 · 把 simStep 的桥补完整（左移也要对上）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`dc8da78`

**要读的文件（只读，不改）**：
- `PvsNP/InterpStepTM.lean`（448 行）：`chain5`、`chain5_tape_right`、`chain5_tape_left`、`chain5_steps`、
  `simStep_right`、`simStep_stay`、`chain4_tape_stay`、`simStep_right_matches_of_left_nil`
  ★ 现状：`stay` 精确对上；`right` / `left` 只在 `cfg.left = []` 时对上
- `PvsNP/TapeLayout.lean`：`moveLeftCons cfg pre d a'`、`moveRightCons`、`tapeFwd`、`tapeFwd_stepLeft_local`、`headPos`
- `PvsNP/FixedStateBlock.lean`：`layoutFixed width cfg = stateBlock width cfg.state ++ Sym.sep :: tapeFwd cfg`

## 1. 任务

新建 `PvsNP/SimStepBridge.lean`，把**左移与右移在 `cfg.left` 非空时**也对上 `c.simStep`。

具体要求：

1. **右移**：给出 `layoutFixed width (c.simStep cfg) = layoutFixed width (moveRightCons ⟨k', c.left, c.head, c.right⟩ r1 rs)`，
   去掉现有定理里 `hleft : cfg.left = []` 这个前提。如果真去不掉，**必须给出反例说明它为什么去不掉**。
2. **左移**：同样给出对应的等号，前提只保留 `cfg.left = pre ++ [d]`（`d` 是左边相邻那格）+ 方向判据 + 状态/符号判据。
3. **左带空**（`moveLeftBlank`）那一支顺带补上。
4. 每条配 `#print axioms`，只许 `propext` / `Classical.choice` / `Quot.sound`。

## 2. 两条可选路线（先试小的，别一上来动布局）

- **路线 A（推荐先试）**：只加引理。核心大概是「`layoutFixed` 的左带是 `left.reverse.map data`，而 `moveLeftCons`
  给的 `pre` 是原序」⇒ 需要一个 `reverse` 的对齐引理，把 `(pre ++ [d]).reverse` 与 `d :: pre.reverse` 接起来。
  这类引理通常就是 `List.reverse_append` + `simp`，先在 `/tmp` 试一行能不能过。
- **路线 B**：如果 A 走不通，说明呈现顺序本身不匹配，那就**不要改 `layoutFixed`**（那是别人文件，不许动），
  改成在本文里定义 `layoutLeft width cfg := stateBlock … ++ sep :: (tapeFwd 用另一套左带顺序)`
  并证明两套布局之间可以互相转换（一个 `map`/`reverse` 的双射），再让桥走新布局。
  这条路要写清楚「为什么不能直接用现成的 `layoutFixed`」。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许三条
- 只新建 `PvsNP/SimStepBridge.lean`；**不改任何已存在文件**，尤其不许动 `layoutFixed` 和 `TM`
- 200 到 350 行；`git add` 只加新文件，单独 commit
- 验证只跑 `lake env lean PvsNP/SimStepBridge.lean`（`lake` 在 `~/.elan/bin/lake`，PATH 里没有）
- **不许** `lake build`、不许全库、不许 `tools/gate.sh`
- 单次 lean 超 3 分钟就拆小引理

## 4. 老规矩：形状别信我

我给的形状今天已经被打掉六次（`∀ S`、`∃ k ≤ 6`、`≤ +2`、`∀ w`、缺单射、`rewindM` 零参数）。
开工前在 `/tmp` 用 `example` 试：真假、前提是否为空、是不是只证到上界。汇报逐条回答。

## 5. 卡住就交半成品 + 量化

写清楚：已证到哪条、缺哪个引理、为什么难、试过什么、差多少行。

## 6. 汇报格式

1. commit + 行数
2. 三条桥定理的完整签名
3. lean 退出码
4. `hleft : cfg.left = []` 到底能不能去掉：能，怎么去的；不能，反例是什么
5. 三条自检结论 + 卡点
