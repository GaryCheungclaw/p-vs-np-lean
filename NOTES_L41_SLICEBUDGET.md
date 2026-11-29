# NOTES · L41 切片机的预算半（`BufBudgetRun`）

文件：`PvsNP/SliceFamilyBudget.lean`（340 行，`EXIT=0`，零 sorry / 零新公理）。

终稿第 3 条前提（L24 证否类级 `hB` 后的机器级口径）：

```
SliceFamilyBudget A sel := ∀ W q, W ∈ OracleP A → BufBudgetRun (sel W q).M A (sel W q).d
```

本文件把 `sel W q` 取成 §8 的**指名机器** `sliceMachineOracle B l m D`（`FinalBGS.SliceMachine` 实例），
交出「`BufBudgetRun` 的搬运 + 三段记账」的完整链条。

## 1. 交付清单（全绿）

| # | 定理 | 内容 |
|---|---|---|
| 1 | `wr_len_le_one` / `plain_buf_len` | 单步写入 ≤ 1 位；`plain` 后缓冲 = 旧 + 写入位数 |
| 2 | `ostep_buf_len_le` / `orun_buf_len_le` | **单步缓冲增量 ≤ 1**；整跑 `buf ≤ 初缓冲 + 步数` |
| 3 | `chainOTMRaw_bufBdd` | 整链 `buf.length ≤ T`（初缓冲空 ⇒ 增长全 ≤ 步数） |
| 4 | `chainOTMRaw_bufBdd_prefix` | **更紧**：`buf.length ≤ T − prefixTime`（前缀不产查询） |
| 5 | `chainOTM_bufBdd` | 同上，`Fin K` 形（`chainOTM`） |
| 6 | `toOTM_buf_eq` | 纯 `TM` 抬 `OTM`：**整跑缓冲恒等入口**（打印机/剥段/补白段） |
| 7 | `loopOTM_buf_nil_of_noWrite` | `B.wr ≡ none` ⇒ 枚举段缓冲恒空（`Bb = 0`） |
| 8 | `emb3_space` / `emb3_buf` | 三层 `embR` 不动空间 / 缓冲 |
| 9 | `chainOTMRaw_space_add_buf_le` | **组装**：前缀空间≤Spre + 枚举段空间≤S + 枚举段缓冲≤Bb ⇒ 整链 `space+buf ≤ max (Spre+prefixTime) (max Spre S + Bb)`，**对所有 T** |
| 10 | `reindex_space_buf` / `mapSym_space_buf` | `reindex`（状态重标）/`mapSym`（换字母表）都不动空间与缓冲长度 |
| 11 | `sliceChainOracle_bufBudget` | 整链界 ⇒ `BufBudgetRun (sliceChainOracle …) A D`（`d = D` 显式） |
| 12 | `sliceMachineOracle_bufBudget` | 同上，`SliceMachine` 形（`.M` 逐字相同，定义等） |
| 13 | `sliceMachineOracle_bufBudget_of_segments` | 三段界 + 算术 `hD` ⇒ `BufBudgetRun … D` |
| 14 | `sliceMachineOracle_bufBudget_of_segments_noWrite` | 不查询验证器：`Bb = 0` 自动，只剩两段空间 + `hD` |

公理 ⊆ `{propext, Classical.choice, Quot.sound}`（见文件尾 `#print axioms`）。

## 2. 每条子机的缓冲增量表

| 段 / 子机 | 单步缓冲增量 | 整段缓冲长度 | 空间 |
|---|---|---|---|
| 打印机 `encInputTMF.toOTM` | **0**（`TM.toOTM` 的 `wr ≡ none`，`toOTM_buf_eq`） | 恒 = 入口（空） | `Spre` 的一部分 |
| 剥段 `stripTM.toOTM` | 0 | 恒 = 入口 | `Spre` 的一部分 |
| 补白 `padBlankTM.toOTM` | 0 | 恒 = 入口 | `Spre` 的一部分 |
| 枚举 `loopOTM`·计数器半边（`inr qc`） | **0**（`loopOTM_wr_inr`） | = 入口 | ≤ `m+2`（`loopOTM_halts_space`） |
| 枚举 `loopOTM`·内层验证器半边（`inl qb`） | ≤ 1（沿用 `B.wr`） | ≤ 本段步数（≤ `b`；`ask` 分支把缓冲清空） | ≤ `m+2` |
| 整链 `chainOTMRaw`/`chainOTM` | ≤ 1 / 步（`ostep_buf_len_le`） | ≤ `T`；前缀后 ≤ `T − prefixTime` | ≤ `max Spre S` |

要点：`loopOTM` 的 `ask = inl B.ask`，而 `ostep` 的 `ask` 分支走 `answer`，**把 `buf` 清空**。
所以枚举段缓冲只在「一段内层运行内」增长，上界 = 该段步数；跨候选不累积（干净运行时回 `[]`）。

## 3. `d` 的显式下界

`sliceMachineOracle_bufBudget_of_segments` 的 `hD` 就是要的显式不等式：

```
D 需满足：  ∀ x,  max (Spre + prefixTime l m x) (max Spre S + Bb)  ≤  |x|^D + D
```

代入各段实测值（`tab := l.flatMap CodeBits.unary`）：

* `Spre ≈ |x| + 2·|encWord m tab| + m + c₀`（三段逐时刻空间，L37 §7 的 `Spre` 形）
* `S = m + 2`（`loopOTM_halts_space`，两出口停机全程空间 ≤ `m+2`）
* `Bb = b`（`CleanHaltsB_O B A m b` 的每候选步数；`ask` 清空 ⇒ 段内缓冲 ≤ `b`）；
  不查询验证器取 `Bb = 0`
* `prefixTime = firstTime(encWord m tab, x) + 1 + ((m+1)+(l.sum+l.length)) + 1 + ((2m+2)+1)`

于是 `B(x) := max (Spre + prefixTime) (max Spre S + Bb)` 是 `|x|` 的**线性（对固定 `m`）**量，
`m = q.eval |x|` 本身多项式 ⇒ 存在与 `enum_budget_fits`（L26/L36，§3）同量级的 `D`：

```
D = 1 + max(D_time, D_enum)
  D_time : prefixTime l m x ≤ |x|^{D_time} + D_time（打印机/剥段/补白的多项式步数）
  D_enum : enum_budget_fits 给出的单一指数（把 2^m 步枚举与 m 空间一起压进 n^D）
```

即 L36 NOTES §3 的说法：**`d` = `enum_budget_fits` 的 `D` 再抬一档**。
`hD` 是纯算术，一旦 `prefixTime` 的多项式界与 `S = m+2` 落地就直接 `omega`/`nlinarith`。

## 4. 诚实的边界（还差什么，差多少）

无条件（本条文件已证）：

* 缓冲增量（条目 2/3/4）、前缀三段缓冲恒空（条目 6）、不查询验证器的枚举段恒空（条目 7）、
  **组装**（条目 9：`space + buf ≤ max …`，对所有步数）、**搬运**（条目 11/12：⇒ `BufBudgetRun`）。

仍然作前提的**只有三件**，且都不是「空间有界」能白送的：

1. `hpre`：前缀逐时刻空间 ≤ `Spre` —— L37 §5 缺口 1。逐段长度账（`Cfg.space = left+1+right`），
   显式常数，机械可做；本文件保留为假设以免把 300 行长度账塞进来。
2. `hloopS`：枚举段空间 ≤ `S`（取 `m+2`）—— `loopOTM_halts_space` 已证，但要求**出口形状**
   `hK`/`hexit`（接受/穷尽两出口），即「枚举跑完」。作假设。
3. `hloopB`：枚举段缓冲 ≤ `Bb` —— **唯一真正的新缺口**。`oreInv`（L28）只记到
   「段内查询长度 ≤ `b`」，没记跨候选的缓冲总长；形态 3/4（接受/拒绝出口）不带缓冲信息。
   本文件给出两条真下界（条目 4 的 `T − prefixTime`、条目 7 的 `Bb = 0`），
   并把中间情形显式化成 `Bb`。要消掉它需要给 `oreInv` 加一个「缓冲 ≤ b」分量重证 `oreInv_step`
   （L28 那 300 行的镜像），那是 L28 的活，不在本文件。

**为什么不填 `hloopB` 就结束**：`BufMon.not_bufBudgetRun_spamOTM` 证明 `BufBudgetRun` 不会自动成立，
`oreInv` 的形态 3/4 又是「出口态但缓冲未记录」——硬填只能靠假定理。按规矩不干。

## 5. 与 L37 §5「三块缺口」的对照

| L37 §5 缺口 | 本文件 |
|---|---|
| ① 前缀逐时刻空间 | 组装完成（`Spre` 作假设，逐段账留给后续；`hpre` 形态与 L37 一致） |
| ② 枚举段缓冲账 | 增量 ≤1/步（无条件）、不含查询时恒空（无条件）、一般情形显式化为 `Bb`（差 `oreInv` 加缓冲分量） |
| ③ 步数 ↔ `configCount` 对齐 | **不需要**：`chainOTMRaw_space_add_buf_le` 的界对**所有** `T` 成立，`BufBudgetRun` 只查 `t ≤ configCount`，对齐是空的 |

## 6. 结论

* 第 1 条（`chainOTM_bufBdd`：整跑缓冲增量界）—— ✅ **成**，且给了更紧的 `T − prefixTime` 形。
* 第 2 条（`sliceMachineOracle_bufBudget`：对显式 `d` 的 `BufBudgetRun`）—— ✅ **成**（`d = D` 显式，
  `D` 的下界见 §3）；三段已打包成 `sliceMachineOracle_bufBudget_of_segments`。
  剩余前提为 `hpre`/`hloopS`/`hloopB` 三件，`hloopB` 是唯一新缺口（见 §4）。
* 第 3 条（某段缓冲恒空写成引理）—— ✅ `toOTM_buf_eq`（前缀三段）、`loopOTM_buf_nil_of_noWrite`（枚举段不查询时）。
