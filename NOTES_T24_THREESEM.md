# T24 · 三段机在真输入上的整趟语义（`PvsNP/ThreeSemantic.lean`）

承接 T23：`FourNoHalt.lean` 的 `three_run` 只是**结构**串接（从 `encL (encL c₁)` 起跑，
且把「每段沿途不停机」当假设）。T24 把 `prefixTM` / `zoneTM2` / `loopTM` 的**裸输入语义**
拼进链上，使 `threeTM` 真的能从 `init x` 跑起来。

## 1. 三件东西

| 段 | 步数 | 入口（带子逐字） | 出口 |
|---|---|---|---|
| `prefixTM q` | `threeS1 x = if x = [] then 1 else 2|x|+1` | `init x`（`⟨p1, [], inp b, pack bs⟩`） | `homeAt (inl q) 1^{|x|}`（`⟨inl q,[none], (|x|=0 ? none : some true), pack 1^{|x|-1}⟩`） |
| `zoneTM2 t q` | `threeS2 t n = 2(t+1)n + 2(t+1)² + 2(t+1)` | 上格带子 + 状态 `g (t+1)`（**0 步接缝**：`seam_retag`） | `homeAt (inl q) 0^{n+2(t+1)}` |
| `loopTM B` | `n₃`（调用方给） | 上格带子 + 状态 `inl B.start` | 调用方给的 `homeAt (inr 4) s`（accept） |

接缝各 1 步（`segmentTM` 的 `sδ` 把左段停机态重贴到右段 `start`），所以
**总步数 = `threeS1 x + threeS2 t |x| + n₃ + 2`**。

## 2. 关键技巧：no-halt 用「倒数第一步」倒推，不逐相位归纳

`zoneTM2` 的整趟要走 `2n+2tn+2t²+6t+4` 步（`t+1` 轮 × 每轮若干相位），逐相位写
「沿途不停机」要 6 个伴随归纳。T24 改走一条更短的路：

1. `bwd_run_pred`：回程相位**差最后一步**（`k+1` 步而不是 `k+2` 步）的落点；
2. `round_run_pred0`（`j = 0` 轮，`2|cs|+5` 步）、`all_run_pred`（整趟 `N-1` 步）：
   落点状态是 `inr (b 1)` —— **`b 1` 态不是停机态**（`zone_notHalted_b1`）；
3. `TM.not_halted_run_le`：`N-1` 不停机 ⇒ 所有 `j ≤ N-1` 都不停机。∎

这样只要「倒数第一步的内容」，不需要每个相位的伴随引理。
（`prefixTM` 同理：`prefix_run_pred` 给 `2|x|` 步的 `back` 态。）

## 3. `n = 0` 也对上了（同一公式）

裸输入 `x = []` 时前缀落点带子是 `⟨[none], none, []⟩`（比 `init []` 多一格左底 `[none]`），
`zone` 的空输入链 `zone_seam_step4`（4 步）落 `homeAt (nx q t) [false,false]`，正好与
`n ≥ 1` 的 `all_run` 入口衔接，于是**同一个 `threeS2` 公式**覆盖 `n = 0`，无需特例。

## 4. 定理清单（全绿，零 sorry）

- `prefix_run_pred` / `prefix_noHalt` —— 前缀段停机前一步内容 + 沿途不停机
- `bwd_run_pred` / `round_run_pred0` / `all_run_pred` —— 候选区整趟倒数第一步内容
- `zone_seam_step4` / `zone_run_seam` / `zone_notHalted_b1` / `zone_noHalt_seam` —— 候选区整趟
- `seam_retag` / `nextCfg_encR_homeAt` —— 接缝换状态那格
- `threeTM_init` —— `threeTM.init x = encL (encL (prefixTM.init x))`（三段 `inp`/`blank` 一致）
- **`three_run_from_init`** —— 裸输入整趟，`threeS1 x + threeS2 t |x| + n₃ + 2` 步
- **`three_halted`** —— 第三段到 accept ⇒ 整机停机
- `decide` 小例 ×2 + 段步数算术例（`x = []`、`t = 0`、`q = ()`、`demoB`；需 `maxRecDepth 200000`）

公理：`⊆ {propext, Quot.sound, Classical.choice}`（见文件末尾 `#print axioms`）。
未改任何已存在 `.lean`。

## 5. 剩余

- `three_run_from_init` 的 `n₃` 仍是**调用方给**（loop 的具体终点靠 `EnumLoop.loop_decides`
  或 `loop_*` 的显式引理喂）；把 `loop_decides` 的见证自动转成 `n₃, s` 是纯打包（~20 行）。
- `n₃` 的 no-halt 没做（`three_run` 里 `_h3` 本就未用；本文件的组合走 `nested_run`，也不需要）。
- 若要 `demoTM`（4 段、含 `shiftOneTM`）的裸输入语义：`shiftOneTM` 的入口/出口带子引理补齐即可
  复用本文件全部小件（差一个「前缀落点 = `shiftOne` 入口」的 retag）。
