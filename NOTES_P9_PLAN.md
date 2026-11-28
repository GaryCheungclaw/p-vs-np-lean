# P9 侦察：`stepHTM` 能不能直接装进预算壳做一个回合

起点 `1bac70e`。只读侦察，结论先写死。

## Q1 入口纸带能直接对齐吗？—— 不能，差三块（+ 两处小账）

`stepHTM_run` 入口（左带，靠读头往远写）：

    cntRev q m g ++ hctr :: c0 :: C ++ hs :: reverse(BL ++ ho^(q+1) ++ [hz]) | hz | segsH(pre++[a,b,c]) ++ blk sg ++ hd::rest

`shellTM6` / `budgetLoopH3` 入口：

    hz^c ++ hw^n ++ ho :: L0 | ho | ho^q ++ hz :: t

逐块对：

1. **预算+状态子块自相似**：`shellTM6` 的 `hw^n`（罐）与 `stepHTM` 的 `BL`（全是
   `hz`）不是同一形态；但 `stepHTM` 出口左带 = `reverse(hz^(|BL|+q-q') ++ ho^(q'+1) ++ [hz])`，
   正是入口那一族的下一项（`BL' := hz^(|BL|+q-q')`、`q := q'`）。**这一块不用搬，白送。**
2. **格区方向反了**：入口格区 `C = cells.dropLast.reverse` 在 `hs` **左边**（带上读起来
   是倒序）；出口格区 `cellsOf vsL ++ cell g' ++ headcell u ++ cellsOf vsR` 在 `hs`
   **右边**（正序）。下回合要回左侧倒序 ⇒ 需要一台「格串整体反向搬运」机（变宽格
   `ho^(v+1)hz`，要数宽度），仓库里没有。
3. **计数器要重灌**：出口把 `cntRev q m g`、`hctr`、`c0` 全吃掉了；下回合入口要
   `cntRev q' m g ++ hctr :: c0' :: C'`。`cntRev` 是 `q*m+g` 的一元计数 ⇒ 需要一元乘法
   /累加机（`ArithTM.mulTM` 类有底子，但没接上带子布局）。仓库里没有现成件。
4. 小账一：出口右带尾巴是 `hm :: trace.reverse ++ hd :: rest`，入口右带是
   `segsH(...) ++ blk sg ++ hd :: rest` ⇒ 需要一台「跳弃置区」机（erase/skip）。
5. 小账二：相位 `inr(inr(inr halt))` → `inl(inl(inl 1))`，纯状态改名（1 步，无搬运）。

## Q2 现成搬运/复位机能盖多少？

- `cbTM`：只**走位不改字**（写回原符号），盖「表区左行回配置段右墙 `hs`」——是 2/3 号
  缺口内部的一小段，不是缺口本身。
- `patchStateTM` / `applyTMTM`：在 `hs` 右侧改写状态段与格区 —— 只覆盖「已经摆好」的形态。
- `s1cTail` / `skipMul` / `read3`：读表段，不搬配置。
- `Chain*` / prep 件：在 `ΓL`（`Fin 7`）上，`ΓH` 里要 `mapSym` 抬，且都不是格串反向机。
- **净覆盖：格串反向 0/1、计数器重灌 0/1、弃置区跳过 0/1**（都可以用 `scanHW_state` 的
  套路新写，但要一台一台来）。⇒ 直接对齐这一轮做不到。

## Q3 判决用哪个？

用 `chkStateTM a r`（`BudgetLoopH3` 已把「判一趟继续/接受/拒绝」的全部步数证死，
外壳 `shellTM6` 只认 `R.accept/reject`）。直接看 `SetStateTM.St.halt` 只给「这一步跑完了」，
不给「接受/拒绝」——接受/拒绝是**预算壳**的语义（`inr 2` / `inr 3`），所以判决点必须在
状态格数字上，用 `chkStateTM a r`，`a` = 接受态编号、`r` = 拒绝态编号。

## 本轮交付（退路，不硬凑）

对齐做不到 ⇒ 按卡片退路：先交「回合接口 + 出口逐字 + 出口=下一入口」与两台搬运机的
**逐字规格**（`InterpRoundH.lean`：`interpRoundH` / `interpRound_run` /
`interpRound_exit_is_entry` / 预算-状态子块不变量 `blkState` 族 / `decide` 实例）。
格串反向机、计数器重灌机、弃置区跳过机留到下一轮（各自 `_run` + 步数）。
