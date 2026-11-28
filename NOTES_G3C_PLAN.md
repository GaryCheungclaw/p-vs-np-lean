# G3c 侦察（10 分钟）

## 侦察结论（grep 实测）
- `BudgetLoopH.bgtTM`：一元钟，1 步一回合「读 `hw` → 涂 `hz` + 右移」，撞 `hs`/`hz` 一步判停。**这就是带上计数器范式的骨架**（状态 `Fin 4`，无参数）。
- `TabTM.tabTM N / tabSteps / tabTM_spec`：把每段 `o^v z` 改写成计数块 `hw^v z`；**唯一非一致处**是 `start = 2N` 把段数塞进状态（因为 `unary 0 = [hz]` 与空白不可区分）。
- `ArithTM.mulTM a = tabTM a`：`a` 段 `o^b z` → 左带 `pile`，`nHw = a*b`；`nHw` 系列引理现成（`nHw_append / nHw_cons_z / nHw_rep_hw / nHw_blocks`）。
- `HeadTM4.scanGenAll`：**任意** `TM ℕ ΓH` + 任意 `q,q'`，`δ q ho=(q,μ,right)`、`δ q hz=(q',σ,right)` ⇒ 读一段 `o^j ++ z::t` 正好 `j+1` 步。这是「读段 + 记成计数块」的通用砖。
- `ChkStateH` 的饱和态写法本任务**不需要**（A 案无「两趟比数」）。

## 判定：哪一条路可行
`tabTM` 的非一致只来自「靠状态数数还剩几段」。**改成带上看终止符**即可：在输入末尾放 `hm`（7，与 blank `hz` 不同），
状态 2 读到 `hm` 就接受 ⇒ 机器是**固定** `TM ℕ ΓH`（start=2, accept=0, reject=3，无参数），一致性成立。

## 机器 `expandTM`（4 状态，单调右行）
- 1：段内，`ho→hw` 右移留 1；`hz→hz` 右移转 2；
- 2：段首，`ho→hw` 右移转 1；`hz→hz` 右移留 2（空段）；`hm→hm` stay 转 0（接受）。
入口 `cfH 2 L (segs tbl ++ hm :: rest)`，出口 `cfH 0 (pile tbl L) (hm :: rest)`，`expandSteps tbl = tbl.sum + tbl.length + 1`。

## 交付清单（A）
`expand_run`（逐段归纳，借 `scanGenAll`）、`expand_count`（`nHw (tapeBits ·) = tbl.sum`，`tbl = replicate a b` 时 = `a*b`）、`expand_noHalt`、`expand_space`（单步带长 ≤ +1 的通用引理）、`expand_decodes`、两条 `decide` 实例。
B（`powTM`）不做：自乘需要「复制输入段」= 又一个 A，超 40 分钟。

## 刹车
40 分钟不绿 → 只交本文件的设计 + 首个绿 commit。
