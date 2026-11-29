# E1 · 内层模拟的「重复到 halt」主循环机 `simLoopTM`（交接卡）

日期：2026-11-29 · HEAD 前一提交 `6c11876` · 新文件 `PvsNP/SimLoopTM.lean`（零 sorry、零 admit，
公理只 `propext` / `Quot.sound`）

## 1. 交付了什么

| 名字 | 内容 |
|---|---|
| `SimLoop.idTM` | 出口哑机（`start=accept=reject=0`），出口零额外步 |
| `SimLoop.simLoopTM STEP HT` | **主循环机**：`HT.branchLoop idTM STEP HT.start`（见下） |
| `SimLoop.up` / `exitCfg` | 抬进循环机 / 出口格局（状态 `inr (inl 0)` = 接受态） |
| `SimLoop.LoopSpec` | **接口束**：`STEP, HT, ht, hs, b, entry` + 8 条逐格显式前提 |
| `LoopSpec.run` | **主定理**：`b` 圈 + 最后一次测试 + 出口一步 = `cost` 步，带子逐字 = 内层第 `b` 步后的带子 |
| `LoopSpec.noHalt` | 整趟 `cost` 步里（`j < cost`）一个停机态都不撞 |
| `LoopSpec.run_rounds` | `k` 圈到第 `k` 次入口（`k ≤ b`） |
| `LoopSpec.run_iter` / `run_test` / `run_handoff` / `run_step` | 一圈四段：测试 `ht` → 交接 1 → 仿真 `hs` → 跳回 1 |
| `Toy.spec` + 3 条 `example` | 具体实例：`b = 2`，`cost = 10`，`decide` 真跑逐格核对 |

机器形状（`qhat := Qh ⊕ (Fin 1 ⊕ Qs)`）：

```
Sum.inl HT.start  ──HT(ht 步)──▶ Sum.inl HT.reject ──(1 步)──▶ Sum.inr (Sum.inr STEP.start)
      ▲                                                                  │
      │                                                       STEP(hs 步) │
      └──────────(1 步，branchLoop 的 loopTo)─────────────────┐          ▼
                                                             └── Sum.inr (Sum.inr STEP.accept)
Sum.inl HT.accept ──(1 步)──▶ Sum.inr (Sum.inl 0)   ← 整台机的 accept（出口）
```

状态里**没有任何计数器**：`b` 是靠「内层状态编码在带子上、测试机读带子」来推进的，
循环机的状态集只有 `Qh ⊕ (Fin 1 ⊕ Qs)`（测试机 / 出口 / 一步机）。

## 2. 步数账（闭式，就是 `b` 倍）

```
unit = ht + 1 + hs + 1          （一圈：测试 + 交接 + 仿真 + 跳回）
cost = b * unit + (ht + 1)      （b 圈 + 最后一次测试 + 出口那一步）
     = b * (ht + 2 + hs) + (ht + 1)          ← `LoopSpec.cost_eq`（ring 证的）
```

**和任务口径对账**：真实链条上 `hs := oneStepSteps + 1 + phase12Steps`（`joinTM` 一趟 = 263 步那个），
`ht := 查表补格子机的步数`（下一棒给）。代进去：

```
cost b = b * (oneStepSteps + 1 + phase12Steps + ht + 2) + (ht + 1)
```

即「每圈 `oneStepSteps + 1` 那一份」乘 `b`，外加每圈 `phase12Steps + ht + 2` 的固定开销与尾巴常数。
**不含任何非线性项**（没有 `b²`、没有 `b·lg b`）。若下一棒把「一步仿真」重新定义为
`simSteps := oneStepSteps + 1 + phase12Steps`（`joinTM` 的一整趟），则

```
cost b = b * (simSteps + ht + 2) + (ht + 1)         — 纯 `b` 倍 + 常数
```

`b` 与 `queryBudget j m` 的接口：`LoopSpec` 只认一个自然数 `b`，
`b := queryBudget j m` 是下一棒在实例化时填的（本文件不引入 `Collapse.queryBudget`，
保持 `SimLoopTM.lean` 不依赖 `Collapse`）。**注意**：`queryBudget` 是步数预算，
「内层在 `b` 步内 halt」是 `LoopSpec` 的前提（`step_run` 只对 `i < b` 给），
不是本文件证的结论。

## 3. `hlink` 那一格到底差什么（机器检查过的负结果）

`LoopSpec.step_run` 这一格要求

```lean
STEP.run hs ⟨STEP.start, (entry i).left, (entry i).head, (entry i).right⟩
  = ⟨STEP.accept, (entry (i+1)).left, (entry (i+1)).head, (entry (i+1)).right⟩
```

真实链条上 `STEP := joinTM` 时**接不上**，而且不是「缺引理」，是**缺一台机器**。三条已证事实：

1. `T9Loop3.hlink_false`：`oneStepOut = oneStepIn` 在**任何参数下**不成立
   （两边的状态是不同构造子）。
2. `T9Loop3.hlink_cursor`（正面）：`seekSlot` 出口的**左文与头逐字等于**下一趟入口的
   （取 `L' = L`）——游标回来了一半。
3. `T9Loop3.skOut_right_ne_entry_right`（负面）：`seekSlot` 出口的右文是 `s :: encU m' ++ R`
   （`s` 后直接是一元段），而任何 `oneStepIn` 的入口那里必须是**格子串**
   （≥1 格，每格以 `o` 打头）——所以右文**差一整段格子串**，是 `List.cons_ne` 级的硬不等。

逐字对比（`ChainJoin.oneStepOut_right_eq` 的出口 vs `StepOneStep.oneStepIn` 的入口，
`encCfgW W q cells` 前缀相同、只差 `cells`）：

```
oneStepOut 出口  cells = (m,false) :: A ++ [ (a,false), (k,true) ]      ← 头格标记在**最后一格**
oneStepIn  入口  cells = (m',false) :: A' ++ [ (a',true), (v',false) ]  ← 头格后面还差**一格**
```

`T9Loop2` 的 note 已经写死这一点：`oneStepOut` 的「头格画在最后一格」，
`oneStepIn` 要求「头格之后还有一格（目标格）」——纯列表层面不可能相等，**需要查表阶段补一格**。

## 4. 下一段「查表补格」子机的精确接口

要交的是一台 `bridge`，把「第 `r` 趟出口」搬到「第 `r+1` 趟入口」的**逐字**形状：

**入口**（`joinTM` 的出口，`ChainJoin.oneStepThenPhase12Out`）：
```lean
state = Sum.inr (sum.inr (sum.inr (1 : Fin 3)))        -- phase12.accept
left  = s :: (w^(W-(m+2)) ++ z :: (x^(m+1) ++ (s :: L)))
head  = o
right = (encCellsW W (phase12Cells m a A) ++ o^(k+1)).tail
          ++ x :: (w^(W-(k+2)) ++ (s :: o^(k+1) :: z :: R6))
```

**出口**（必须**逐字**等于）`ChainJoin.inject (StepB.oneStepIn W' q' m' k' a' v' A' L R6')`：
```lean
state = Sum.inl (oneStepIn 的 start)
left  = s :: L
head  = o
right = (encCfgW W' q' ((m',false) :: (A' ++ (a',true) :: (v',false) :: []))).tail
          ++ (s :: o^(k'+1) :: z :: R6')
```

**内容对应（查表算出来的那部分）**，写成 `bridge` 的 post-condition：

| 出口参数 | 由什么给 |
|---|---|
| `q'` | 出口状态槽里的内层状态 `m`（= 上一趟写进去的新状态） |
| `(m', k', dir)` | **表查** `δ(q', a')`，其中 `a' = k`（上一趟写出的符号） |
| `A'` | `A ++ [(a,false)]`（上一趟的头格降级进前缀；**这就是「补一格」的物理内容**） |
| `a'` | `k` |
| `v'` | `k'`（= 查表得到的目标符号） |

`bridge` 的三件事：①查表（`cmpU`/`search5`/`readDir` 零件已存在，`StepB` 的口径是「查表结果
已经定位在带子上」）；②把镜像格写成 `m'`（`T9Loop4.mirrorWrite` 有，但 `mmIn` 只吃
「状态格 = 镜像格」一个参数 ⇒ 一般化版本 `mmInGen` 要先做）；③把 `(a,false)` 那一格之后
**补一格**（`(v',false)` 的格子串），再回锚点。

最小补法（为什么不需要搬段机）：`PolyLayout.canon` 把段长物理钉死，格区有 `S` 格已分配的
`w`/空白垫片，**补的那一格正好落在垫片里**——只写不改长度、不右移任何段。细节见
`scratch/diff_E1.md`。

## 5. 还没做的（不属于本棒）

1. `bridge` 那台机本身（下一棒；接口见上，一格不缺）。
2. `mirrorWrite` / `mmIn` 的一般化（状态格 ≠ 镜像格）——`T9Loop4` 已把 `round_closed_iff`
   的「`m = m'` 才闭环」定位清楚，`bridge` 必须走 `mmInGen` 那条路。
3. `b := queryBudget j m` 的实例化 + 每圈前提（`hq/haW/hv/hk/hm/hA`）随圈递推
   （`step_run` 的 `∀ i < b` 那一格要按圈给参数族）。
4. 终点空间账（那是 §1 表格第 4 行的活）。
