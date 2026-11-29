# NOTES_D1_ENUMCHAIN · D1 第一段交接卡（2026-11-29）

**一句话**：外层枚举链**早在 a03828e 前就串好了**（`chainTM = stripTM ▸ (padBlankTM ▸ loopTM)`，
判定/步数/空间账都有）；本段补的是它**前面那块**——「真实实例 `x` → 链入口」的前端机
接口与合成定理，把剩余缺口钉成**一台机器 + 一组算术件**。

## 1. 零件复用清单（一律**没改**，只 import）

| 零件 | 位置 | 用法 |
|---|---|---|
| `loopTM` / `loop_decidesPT` | `EnumLoop.lean:88` / `EnumLoopBlanks.lean:951` | 链的中段（判定定理的语义来源） |
| `padBlankTM` / `closeTM` | `EnumClose.lean:61` / `:225` | 补空白 + 入口（`tail = 1`，对上 `Bpar_cleanHaltsPTB`） |
| `stripTM` / `stripCloseTM` | `EnumStrip.lean:255` / `:806` | 剥前缀；`stripCloseTM = chainTM` |
| `chainTM` / `chainTM_blank` | `EnumChainTM.lean:53` / `:60` | 整链本体 |
| `stripClose_decides` | `EnumInit.lean:322` | 链级判定双向（**本段主定理的唯一语义输入**） |
| `seq_run_inl` / `seq_step_accept` / `seq_run_inr_any` | `SeqTM.lean:133` / `Seq.lean:105` / `EnumStrip.lean` | `TM.seq` 三段拆解 |
| `init_state` | `EnumLoop.lean:1410` | `(M.init x).state = M.start`（`cases x` 才 rfl，本段踩过） |
| `flatMap_unary_ne_nil` | `EnumStrip.lean:431` | 表段非空的提取 |
| `Bpar` / `Bpar_cleanHaltsPTB` | `EnumLoopBlanks.lean` | `decide` 实例与 `tail = 1` 的唯一真机实例 |

## 2. 本段新增（`PvsNP/EnumChainFull.lean`，392 行，零 sorry）

| 名字 | 内容 |
|---|---|
| `Triple` / `tap` / `ofTap` / `PaddedTape` | 带子三元组 + 「只差远端空白」关系（**不比较状态类型**；`EnumStrip.Padded` 做不到跨类型） |
| `move_padded` / `move_state` | `TM.move` 保 `PaddedTape`（六个方向/边界）；`move` 不改状态 |
| `step_padded` / `run_padded` | `step`/`run` 保 `PaddedTape` **且状态相同**（两台状态可用 `hss : s' = s` 对齐） |
| `entryTape` | 链入口的三元组：`(chainTM B |l|).init (encInput m tab (0^m))` |
| `ChainFront` | **前端机接口**：`blank`、步数 `p`、出口带形 `PaddedTape`（到链入口）、交接前不停机、负责的输入域 `dom` |
| **`chainFront_accept_iff`** | **主定理**：接口满足 ⇒ `(P ▸ chainTM)` 从 `TM.init x` 起**接受 ⟺ 存在长度 `mOf x` 的被拒候选**（双向） |
| `init_tap_eq` / `chainTM_inp` / `idAccTM` / `idAccTM_front` | 接口非空：零步直通机在「输入已是编码」上满足接口 |
| `chainFront_nonvacuous` | 非空性推论（与 `stripClose_decides` 同形，说明接口不是空约束） |
| `closeTM_Bpar_one_accept` / `loopTM_Bpar_one_step5` | `decide` 真跑：`closeTM Bpar` 在 `m=1` 上 **19 步**接受；枚举机 5 步走自增态 |

## 3. 步数与带形（主定理逐字）

入口：`TM.init x`（`x` 满足 `dom x`，候选长度 `mOf x`）。
中途：`p x` 步后带形与链入口 `PaddedTape` 等价（`hpad`），再 1 步交接（`seq_step_accept`），
之后 `N` 步由链自己走完。
出口：状态 `(P ▸ chainTM).accept = Sum.inr (chainTM.accept)`；**总步数 `p x + 1 + N`**（`N` 由
`stripClose_decides` 给出的存在量，不是闭式；闭式要 `EnumCandLen.loop_accept_budget` 那种上界，
链级已有但本段未重述）。

顺手证的带形事实（都在 `EnumChainFull`）：`PaddedTape` 在 `move` 下只多不少（带子最多长 `p+q`），
`step_of_halted` 下不变（走不动时不动）。

## 4. 空间账做到哪

- **已有**（不是本段）：`EnumChainTM.chainTM_space_le`（`Cs = 2, Ds = 1`，`|x|` = `encInput` 字长，
  链内三段都 ≤ `2(|x|+1)`），`chainTM_space_le_accept`（接受侧，走 `EnumCandLen.loop_accept_budget`）。
- **本段没加**合成空间账：前端阶段的带子最多比链入口长 `p+q` 格，用 `EnumChain.padded_space_run`
  可以把「链在入口上的空间」搬到「前端交出的带子上」；只要再补一条「前端自己的空间 ≤ `Cs(|x|+1)^Ds`」
  就得到整机 `≤ 2Cs(|x|+1)^Ds`（因子 2 可吸收，多项式不变）。**这一步是纯算术搬运，约 60–120 行**，
  留到前端机落地时一起做（现在做等于对空机器记账）。

## 5. 剩余缺口（精确）

| # | 缺什么 | 为什么必须 | 估计 |
|---|---|---|---|
| G1 | 一元物化机：`1^a` → `k` 份 `1^a`（或 `1^{k·a}`） | `EvalPolyTM` 卡在这一步（`DupTM` 只 `1^a ↦ 2a`） | 250–450 |
| G2 | 二进制→一元 + Horner 乘法链（`n ↦ q.eval n`） | `m = q.eval |x|` 的**值**要落到带上 | 400–700 |
| G3 | 计数器铺设：`n ↦ 0^{q.eval n}` 接 `1^{q.eval n} 0 tab` | 链入口的逐字形状（`encInput`） | 300–500 |
| G4 | 表段抄写 + 拼装（`l` 的一元编码） | `encInput` 的第二段 | 250–400 |
| G5 | （若走 `lenPrinter`）`OTM (Fin 4) Γ₃ → TM … (Option Bool)` 桥 + ask 应答 | 只在这条路成立时必需；且依赖缺口 #6 | 600–1000 |
| — | 合成空间账（§4） | 前端机落地后记账 | 60–120 |

**合计**：G1–G4 ≈ **1.2k–2k 行**；若走 `lenPrinter` 那条再加 600–1000。落地后，
本文件的 `ChainFront` 一填（`export` 三条：出口带形 / 步数 / 交接前不停机），
`chainFront_accept_iff` 直接给出「真实实例上的判定双向」，不需要再改任何已证定理。

## 6. 诚实清单

1. **链本身不是本段做的**。`chainTM` 的入口是 `encInput m tab (0^m)`，`m` 写在输入里；
   `m = q.eval |x|` 的求值**仍然没有**。本段只是把「求值之后」的合成都证完。
2. `chainFront_accept_iff` 的结论是**状态级**（到接受态的存在性），不是闭式步数；
   闭式步数要把 `stripClose_decides` 的存在量换成 `loop_accept_budget` 的上界（不改变结论）。
3. `ChainFront` 的 `dom` 参数是为了让「输入已是编码」的零步实例成立；
   真实前端机填 `dom = fun _ => True`。
4. `decide` 实例是**内核** `decide`（不是 `native_decide`），所以公理表干净；
   `native_decide` 会引入 `Lean.ofReduceBool`，**不许**。
