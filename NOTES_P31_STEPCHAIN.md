# P33 C9 交接卡：四相位整链封口（`PvsNP/StepChainFinal.lean`）

- 仓库：`projects/frontier/p-vs-np-lean`，起点 `672149a`（C8）
- 新文件：`PvsNP/StepChainFinal.lean`（零 `sorry` / 零 `admit`）
- 验证：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/StepChainFinal.lean`
  → 零 error / 零 warning（只有 mathlib 本地改动的无关提示）
  （前置：`UniformStepFinal.olean` 当时不存在，用
  `lake env lean -o .lake/build/lib/lean/PvsNP/UniformStepFinal.olean PvsNP/UniformStepFinal.lean` 重建过）
- 公理体检（`#print axioms`，12 条）：全部落在 `propext / Quot.sound / Classical.choice`

## 1. C8 留的三件：都清了

| # | 内容 | 清法 |
|---|---|---|
| ① | `out3` 出口 → 删格机入口的逐字运输（含读头位置口径） | `dropEntry`（**定义**成 `out3` 出口左带 `.tail` ++ `hctr :: hz^p₀`）+ `out3_exit_to_dropEntry`（`rfl`）+ `out3_tail_eq_dropNeck` + `dropEntry_run`（真跑） |
| ② | `segOut3` 在「带 pad 入口」上的 run | `segOut3_run_pad`（**无条件**）+ `segOut3_run_pad_guard`（显式不变式版，两条互证） |
| ③ | 总步数闭式拼成整链一条 | `stepRTM_full_run`（四段真跑 + `chainSteps` 总账）+ `dropSteps_closed` / `chainSteps_closed` + 出口 `PadEq` |

## 2. ① 的实话：不是一台运输机，是「一格口径」的接口

`drop_exact_impossible*`（C6/C8）已证逐字删格物理不可能，所以 ① **不可能**是一台 TM，
只能是接口。接口的精确内容（全是定理）：

1. `out3_split`：`out3 q' g' dcode T = hz :: (delBlk dcode g' ++ o^q' ++ T)`；
2. `out3_tail_eq_dropNeck`：`.tail` 就是删格区本体 `delBlk ++ o^q' ++ T`；
3. `dropEntry`：**删格机入口 = `.tail` ++ 深端哨兵 `hctr :: hz^p₀`**，读头 `hk1`、右带 `x :: r`；
4. 读头位置口径：`out3` 出口那格近端 `hz`（离删格区最近、`out3` 左带首格）是
   删格机入口读头（`hk1`）**左边那格**；`dropTM` 从它左边起删 `|delBlk|` 格，删完读头回 `x`。
   即：**共享的那格 `hz` 既不是删格区第一格、也没被删**，与 C8 §3 的「读数口径」结论一致。

`dropEntry_run`：从该入口跑 `iterSteps |delBlk| |delBlk| (|o^q' ++ 计数区|) + 2` 步，
出口左带**逐字** `srcSeg q q' K ++ hz^(p₀+|delBlk|)`。`decide` 小例 `demo_dropEntry_run`
（`dcode=0, g'=0, q=0, q'=1, K=0, p₀=0`，30 步）真跑通。

## 3. ② 的实话：C8 的闸门用不上，换了一条（并给了无条件版）

C8 说「只差一条 segOut3 左带全程不空的不变式 + run_pad 一行」。实际检查后：

* **`run_pad` 那条闸门（全程左带不空）对 `segOut3` 是假的**：`hctr` 那一步左带恰好为空
  （`segOut3_run_pre` 的 `T7 : ⟨4, [], hctr, …⟩`），随后是**右移**；
* 真正需要的是「**只在左移时**左带不空」——`step_pad` 的证明里唯一用到 `L ≠ []` 的分支。
  本文件把这条抽成 `step_pad_weak` / `run_pad_weak`（闸门弱化版，足以覆盖 `segOut3`）；
* 但更直接：`segOut3_run_pre_pad` 把 C8/`SegTransportOut3` 那十段**逐字重跑一遍**
  （`s0,s1,s2,s2x,s3,s3x,s4,s4x,retPrev,s5_hs` 全部对左带参数化），只把
  `L := hz^p` 传进 `s4`（计数器末段）和 `s4x`/`retPrev`，得到**无条件**：

```
segOut3TM.run (2K+2q+2q'+10) ⟨0, srcSeg q q' K ++ hz^p, x, r0⟩
  = ⟨6, entryL (K+1) q q' ++ hz^p, hs, r0⟩
```

pad **原样带出**（它在 `hctr` 之外，读头永不越过 `hctr`）。`decide` 小例
`demo_segOut3_run_pad`（`q=q'=K=1, p=2`，16 步）。`segOut3_run_pad_guard` 是同一结论的
闸门版（`run_pad_weak` + `segOut3_run`），两条互证，防「闸门被悄悄放宽」。

## 4. ③ 整链 `stepRTM_full_run`：四段真跑 + 一条总账

四台机状态类型不同（`fetch3HTM : ℕ⊕ℕ`、`dropTM : DSt`、`segOut3TM : ℕ`、
`stepRTM : PS⊕SSt`），所以整链**不是**一条单机等式，而是：

```
① 读表   fetch3HTM.run N₁ c₁ = ⟨fetchHalt, out3 q' g' dcode (ctrSeg q K), hs, x :: R₀⟩
② 删格   dropTM.run (dropSteps …) (dropEntry …) = ⟨(0,DPh.halt), srcSeg q q' K ++ hz^pad, x, R₀⟩
③ 搬运   segOut3TM.run (segSteps …) ⟨0, srcSeg ++ hz^pad, x, R₀⟩ = ⟨6, entryL (K+1+pad) q q', hs, R₀⟩
④ 状态段 stepRTM.run (stepSteps …) ⟨inl PS.pre, entryL (K+1+pad) q q', hs, R₀⟩
           = ⟨inr SSt.done, exitL (K+1+pad) q q', hs, rtPayload ++ hm :: hw :: regionRight …⟩
⑤ 出口口径 PadEq pad (旧机口径 exitL (K+1)) (新链 exitL (K+1+pad))
```

其中 `pad = p₀ + |delBlk dcode g'| = p₀ + dcode + g' + 2`，
`R₀ = rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest`。

**步数一条闭式**（`chainSteps`，定义即四段相加；`chainSteps_closed` 把删格段也收成乘积）：

```
chainSteps = N₁
  + [ 2·m·(m + t) + 4m − m² + 2 ]      m = dcode+g'+2, t = |o^q' ++ 计数区|
  + [ 2K + 2q + 2q' + 10 ]
  + [ stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q' ]
```

**pad 的处理不需要新证明**：`entryL (n+m) = entryL n ++ hz^m`（`entryL_pad`，本文件）、
`exitL (n+m) = exitL n ++ hz^m`（C8 `exitL_pad`）——所以「深端垫 `pad` 格」**等价于把 `n` 加大**，
④ 直接用 `stepRTM_run_right` 取 `n := K+1+pad`，⑤ 的 `PadEq` 就是 `exitL_pad`。

## 5. 近似/未做的（如实，别当成已证）

1. **① 不是 TM**：它是接口（`out3` 出口带 → 删格机入口带的定义级改写：摘近端首格 `hz`、
   补哨兵 `hctr :: hz^p₀`、读头从 `hs` 换到 `hk1`）。物理原因：`cellCount_run_mono`
   （单带机格数单调不减）+ `drop_out3_srcSeg_impossible`。若哪天要「一台真机做这段」，
   得新写一台运输机（要写哨兵、改读头，格数只增不减，物理上可行但没做）。
2. **读表出口带形是显式前提**：`hf` 要求 fetch 出口正好落在 `out3 … (ctrSeg q K)` 上
   （即计数区是 `z·o^(q+1)·x^K` 形）。真实 `fetch3H_reads_tape` 的出口带是
   `L0.reverse ++ hctr :: (hx^… ++ (segsH … ++ (entry …)))` 再经 `read3TM` 成 `out3`——
   把它对成 `ctrSeg q K` 这一段**本文件没做**（是数据面/接线面的事，不是机器的事）。
3. **右带换相段是显式前提**：`hR₀` 要求搬运出口右带正好是 `rtCellsIn …/regionRight …` 形。
4. **出口对齐旧机**：⑤ 只给到「旧机口径 `exitL (K+1)`」→ 新链 `exitL (K+1+pad)` 的 `PadEq`；
   对**真旧机**（`stepHTM`，带 `trace`/`hd`/`BL` 那套前提）的对齐仍走 C8 的
   `stepFetch_final_run`（同一结论，未在本文件重推）。
5. 四段步数**不换算**（各自口径，如 C8）：`stepsPS`/`stepsSSt` 是状态段机的闭式，
   `iterSteps` 是删格段的，`2K+2q+2q'+10` 是搬运段的；`chainSteps` 只是把它们相加。

## 6. 下游怎么用

* 要「四段一步到位」：`stepRTM_full_run`（拿 4 条 run + `PadEq`，前提写在参数里）；
* 要总步数：`chainSteps_closed`（一条乘积式）；
* 只要搬运段带 pad：`segOut3_run_pad`（无条件）；
* 要一般机的垫片引理（闸门弱化版）：`step_pad_weak` / `run_pad_weak`（比 C8 `run_pad` 好用，
  `segOut3` 那种「中途左带空但右移」的机器也能用）。
