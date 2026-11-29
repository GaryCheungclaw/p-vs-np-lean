# scratch · E1 `hlink` 那一格的精确缺口 + 最小补法（不动手造机，只定位）

只读事实来源：`ChainJoin.oneStepOut_right_eq` / `phase12Out` / `oneStepThenPhase12Out`、
`StepOneStep.oneStepIn`（`PvsNP/StepOneStep.lean:634`）、`T9Loop2`（§3 note）、
`T9Loop3.hlink_false` / `hlink_cursor` / `skOut_right_ne_entry_right`、
`T9Loop4.roundIn/roundOut/round_closed_iff/oneStepOut_ne_roundIn_right`、`PolyLayout`（`|A| = S` 是分配）。

## 1. 三个候选「出口」逐字长什么样

记 `cell c = encCellW W c`、`cells vs = encCellsW W vs`、`cfgs q vs = encCfgW W q vs`。

### (a) `ChainJoin.oneStepThenPhase12Out`（`joinTM` 的出口，**本棒 `LoopSpec.step_run` 要喂进去的那个**）

```lean
state = Sum.inr (Sum.inr (Sum.inr (1 : Fin 3)))                  -- phase12.accept
left  = s :: (w^(W-(m+2)) ++ z :: (x^(m+1) ++ (s :: L)))
head  = o
right = (cells (phase12Cells m a A) ++ o^(k+1)).tail
          ++ x :: (w^(W-(k+2)) ++ (s :: o^(k+1) :: z :: R6))
其中 phase12Cells m a A = (m,false) :: (A ++ [(a,false)])
```

### (b) `StepOneStep.oneStepIn` 的入口（下一趟要的形状）

```lean
state = oneStepIn 的 start（Sum.inl (Sum.inl (0 : Fin 4))）
left  = s :: L
head  = o
right = (cfgs W' q' ((m',false) :: (A' ++ [(a',true),(v',false)]))).tail
          ++ (s :: o^(k'+1) :: z :: R6')
```

### (c) `T9Loop3.skOut`（`seekSlot` 的出口，第三批那个候选）

```lean
left  = s :: L        -- 与 (b) 逐字相等（hlink_cursor，已证）
head  = o
right = s :: encU m' ++ R
```

## 2. 差在哪（逐条，全部是硬不等，不是「再证一步」）

| # | 差异 | 状态 |
|---|---|---|
| 1 | **状态类型不同**：(a) 是 6 层 `Sum.inr`，(b) 是 `Sum.inl (…(0:Fin 4))` | `T9Loop3.hlink_false`（全参数否定） |
| 2 | **右文：格区标记位不同**：(a) 最后两格 `(a,false),(k,true)`；(b) 要求 `(a',true),(v',false)` —— 头格标记要从**最后一格**挪到**倒数第二格**，末格降为「目标格」 | 纯列表不等（`true ≠ false`），`T9Loop2` §3 note 已写死 |
| 3 | **右文：`skOut` 那里整整差一段格子串**：(c) 的 `s :: encU m'` 处，(b) 要求一格区（每格以 `o` 打头、≥1 格） | `T9Loop3.skOut_right_ne_entry_right`（`cons_s_ne_cells`） |
| 4 | **左文：`phase12Out` 的左文带着「状态格」那一段**：`s :: w^(W-(m+2)) z x^(m+1) :: s :: L`，(b) 只要 `s :: L`（状态格在右文里） | 全参数否定（`oneStepOut_ne_roundIn_right` 是同一类型的结论） |
| 5 | **左文/头**：(c) 的 `left/head` 与 (b) **逐字相等** | `T9Loop3.hlink_cursor`（正面，已证） |

一句话：**（c）只差右文那一段格子串（第 3 条）；（a）差标记位（第 2 条）+ 左文里那段状态格（第 4 条）。**
两条路都不是引理能补的——**每一格差异都要一台在带上干活的机**。

## 3. 最小补法：`bridge` 要做的四件事（按成本从低到高）

### ① 查表（零件齐）

从「状态槽里的内层状态 `q'`」+「头格符号 `a'`」查 `δ(q',a') = (m',k',dir)`。
`cmpU` / `search5` / `readDir` 三个零件都在（`Lookup` / `StepB` 的 8a–8c），
`StepB` 的口径是「查表结果**已经定位在带子上**」，缺的只是「把表区导航到光标下」的导航机
（`StepB` 文件头明说：缺件 D 的导航机不存在）。

### ② 写镜像格：`m ↦ m'`

`T9Loop4.mirrorWrite`（`mmIn`/`mmStep`/`mwSteps`）已有一台，但 `mmIn` 只有一个 `m` 参数
⇒ **要求状态格与镜像格同值**（`round_closed_iff` 把这个限制证成了充要条件：
`roundOut.right = roundIn.right ↔ m = m'`）。真跑 `b` 步时状态每步都变（`m ≠ m'`），
所以 `bridge` 必须走 **`mmInGen W q mir …`**（状态格 `q` 与镜像格 `mir` 两个独立参数）那条路。
**这是本格最小改动**：`mirrorWrite` 的 δ 不用改，只把入口/出口定理的**形状**一般化成两个参数。

### ③ 挪标记位（一格都不搬，纯写符号）

(a) 的末两格 `(a,false),(k,true)` → `(a,true),(k,false)`：
**格数与符号全不动，只翻两个 bool**。物理上 = 把「头格标记 `x`」从第 `S+2` 格写到第 `S+1` 格，
再把第 `S+2` 格写回非标记态。段长不变 ⇒ 不需要搬段机。

### ④ 把左文那段状态格搬回右文（**这一条才是真缺件**）

(a) 左文 = `s :: [状态格 + s] ++ L`，(b) 要 `left = s :: L` 且状态格回右文最前面。
`PolyLayout` 的口径：`|A| = S` 是**分配好的 S 格**，格区宽度固定；
但「左文里的一段要挪到右文」在单带 TM 上**不是就地改写**——那是 `T9Loop4` 已经定位的
「**搬段机**不存在」（`oneStepOut_ne_roundIn_right`：格块夹在中间，纯列表层面不可能相等）。

**结论（给下一棒）**：`bridge` 的顺序应当反过来做，绕开 ④——
即**不要**用 `phase12`（它把状态格写到左文去了），而用 `T9Loop4.roundTM = mirrorWrite ▸ seekSlot`
作为一步仿真的骨架，再把 ① 查表 + ③ 标记位 + 「补目标格」补上；
这样 `hlink` 那一格只需 ①③ + 一格格子串（第 3 条），
⑤ 左文/头已经由 `hlink_cursor` 免费拿到。

## 4. 数值对账（把 `LoopSpec` 喂满需要什么）

```lean
STEP := bridge ▸ roundTM                    -- 或 bridge ▸ joinTM（如果要 ④）
hs   := bridgeSteps + 1 + roundSteps W …    -- 一圈一步
ht   := 测试机步数（读带子判内层是否停机）
b    := queryBudget j m
```

对应的 `LoopSpec.step_run` 前提 = 「`bridge` 出口带子逐字 = 下一趟 `entry (i+1)` 的带子」，
其中的参数对应表见 `NOTES_E1_SIMLOOP.md` §4。
**本棒不造这台机**，只交了循环外壳 + 步数账（`PvsNP/SimLoopTM.lean`）。
