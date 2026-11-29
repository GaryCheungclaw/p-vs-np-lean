# NOTES_P31_RUNTIME_FETCH · 读表接线 + 与 `stepHTM` 出口对齐（C4 线，2026-11-29）

起点 `4872350`（C 线三件 `UniformStepWire` / `PhaseNoHaltD` / `UniformStepDL` 全绿）。
仓库 `projects/frontier/p-vs-np-lean`。**只新增**两个文件：
`PvsNP/UniformStepFetch.lean`（384 行）、`PvsNP/UniformStepAlign.lean`（132 行）。
没改任何已存在的 `.lean`；`PvsNP.lean` / `Audit.lean` 未登记（按分工只加自己的文件）。

## 0. 一句话

`stepRTM`（执行半边）此前把 `q'` 当入口显式给出。本棒把它接到 `fetch3H`（读表三件套）
后面，做成**一台机**：`stepFetchTM`（状态 `(ℕ⊕ℕ) ⊕ (PS⊕SSt)`）= 读表相位 ▸ **一步换相**
▸ 执行相位。三分支（`right`/`stay`/`left`）主规格齐活：入口带形 → 出口带形逐字，
步数 = 两段相加（`N₁ + 1 + N₂`），`stay`/`left` 的出口载荷分别是
`UniformStepDL` 的 `rtPayloadStay` / `rtPayloadLeft`。零 `sorry`、零 `admit`；
公理只有 `propext / Quot.sound / Classical.choice`。

## 1. 机器与交换（`UniformStepFetch.lean`）

```
stepFetchTM : TM ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH
  start  = inl fetch3HTM.start
  accept = reject = inr (inr SSt.done)
  δ (inl s) g = if s = fetchHalt (= inr 3) then (inr stepRTM.start, g, stay)   -- 换相一步
                else fetch3HTM.δ s g
  δ (inr s) g = inr (stepRTM.δ s g)
```

| 定理 | 内容 |
|---|---|
| `step_inl` | 读表相位单步运输（前提 `s ≠ fetchHalt`） |
| `step_switch` | `fetchHalt` 处**一步** `stay` 换相到 `stepRTM.start`，带子一字不动 |
| `halted_inr_iff` / `step_inr` | 执行相位单步运输——**无条件**（停机态两边一致，停机是吸收态） |
| `run_inl_fetch` | 读表相位整段运输（带显式闸门：`t < N₁` 步内不进 `fetchHalt`） |
| `run_inr_step` | 执行相位整段运输（无条件） |
| `stepFetch_run_glue` | 接线主引理：步数 `N₁ + 1 + N₂` |

## 2. 三分支主规格（步数 = 两段相加）

| 定理 | 出口载荷 | 步数 |
|---|---|---|
| `stepFetch_run_right` | `rtPayload W g' u vsL vsR` | `N₁ + 1 + (stepsPS … + 1 + stepsSSt q q')` |
| `stepFetch_run_stay` | `rtPayloadStay W g' u vsL vsR` | `N₁ + 1 + (stepsPSD … + 1 + stepsSSt q q')` |
| `stepFetch_run_left` | `rtPayloadLeft W g' u w vsL' vsR` | `N₁ + 1 + (stepsPSL … + 1 + stepsSSt q q')` |

出口左带一律 `exitL n q q'`；状态一律 `inr (inr SSt.done)`。
前提：`1 ≤ n`、`2 ≤ W`、`g'+3 ≤ W`、`v+2 ≤ W`、`1 ≤ g'`、`1 ≤ q'`（`left` 另需
`w+2 ≤ W`、`vsL' ≠ []`）——全部照抄 `UniformStepWire/DL` 的原前提，没有新增藏条件。

## 3. 「读 q / g' / d」的内容面

`fetch3H_reads` / `fetch3H_reads_tape`：`fetch3H` 出口左带 `out3 q' g' dcode X`
（`z o^dcode z o^g' z o^q' …`）、整条带上读出的三元组就是 `entry q' g' dcode`
（`o^q' z o^g' z o^dcode z`），跳过的表项原封不动。这就是「读出三元组」的证据面。

## 4. ⚠️ 两半之间的物理缺口（本文件用显式前提挡住，没假装填上）

`fetch3H` 的出口左带是 `out3 q' g' dcode X`（`o` 块），而 `stepRTM` 的入口左带是状态段
`entryL n q q'`（`hw^q'` 块 + `ho^(q+1)` 块）。**这两个表达式不相等**（符号不同、位置也不同），
仓库里也没有那台「`o` 块 → 状态段」的搬运机（`InterpRoundH` 的侦察结论同此：格串反向 /
计数器重灌 / 弃置区跳过三台搬运机都没有）。所以：

* `stepFetch_run_*` 的 `h1` 前提是「读表段跑完**落在执行半边的入口带形**上」——**显式前提**，
  不声称无条件；缺的那台搬运机要单独做（估计 150–250 行，和 `fetch3H` 的输出几何绑定）。
* **这不是证明瑕疵**：`h1` 是可满足的（取 `N₁ := 0`、`c₁` := 入口格局即可），
  `demo_stepFetch_right` 就是这样一个实例。

## 5. 与旧 `stepHTM` 出口对齐（`UniformStepAlign.lean`）

前提（全部显式）：
1. `hBL : BL.length = n + q' + 1`——同一带子、状态段前 `n` 格空白、`q'` 显式在带上
   （旧机 `stepHTM_run` 的 `hlen : q'+1 ≤ BL.length` 加上这个记账，就是「`n ≥ q'+1`」）；
2. `hrest : hw :: regionRight W g' q' Dir.right rest = trace ++ hd :: rest`——`hm` 之后那段
   （新机：常驻参数区；旧机：`δ` 读痕）逐字同一。

| 定理 | 内容 |
|---|---|
| `exitL_align` | `hBL` ⇒ `exitL n q q'` = 旧机出口左带 `reverse(hz^(|BL|+q−q') ++ ho^(q'+1) ++ [hz])` |
| `payload_align` / `_stay_` / `_left_` | 出口右带载荷**逐字**是旧机那段（`rfl`），三向各一条 |
| `align_exit_tape` | **出口带串逐字一致**：`tstr`（左带倒序 ++ 读头 :: 右带，跨状态类型）两边同一个表达式 |
| `accept_align` | 新机接受态 = `inr (inr SSt.done)`（旧机 `inr(inr(inr SetStateTM.St.halt))` 里同一台机） |

`stay`/`left` 与旧机的对齐已在 `UniformStepDL.agree_patchState_stay/_left`（右带同一表达式），
本文件不再重复。

## 6. `decide` 小实例

`demo_switch`（换相一步，带子不动）、`demo_stable`（接受态再跑 3 步不动）、
`demo_stepFetch_right`（`N₁=0`、`W=4`，换相 + 执行半边一条链）。

## 7. 剩余（如实）

| # | 活 | 估计 | 备注 |
|---|---|---|---|
| 1 | 「`o` 块 → 状态段」搬运机 | 150–250 | §4 的缺口；填上后 `stepFetch_run_*` 的 `h1` 就能从 `fetch3H_reads` 导出 |
| 2 | 读表相位的**闸门**（`run_inl_fetch` 的 `hg`） | 80–150 | 需 `skipMulTM` / `read3TM` 的状态不变量（`skipMul` 计数相奇数态、`read3` 状态 0/1/2/3 单调）；本棒没做，`hg` 作为显式前提 |
| 3 | `stepFetch_noHalt`（整步不停机） | 60 | 拼 `PhaseNoHaltD` 的闸门 + `hg`，机械 |
| 4 | 与 `stepHTM` **整步**对齐（步数换算） | 50 | 本棒只对齐出口带串；步数口径不同（新机把参数读进带上的代价摊在两段里），不换算 |

## 8. 复现

```bash
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/UniformStepFetch.lean        # 零错、零 sorry
lake env lean -o .lake/build/lib/lean/PvsNP/UniformStepFetch.olean \
  -i .lake/build/lib/lean/PvsNP/UniformStepFetch.ilean PvsNP/UniformStepFetch.lean
lake env lean PvsNP/UniformStepAlign.lean        # 零错、零 sorry
```

⚠️ `.lake` 里 `UniformStepDL.olean` 本棒开工时不存在（`PhaseNoHaltD` /
`UniformStepWire` 的 olean 是当天 11:10 的），先补编：

```bash
lake env lean -o .lake/build/lib/lean/PvsNP/UniformStepDL.olean \
  -i .lake/build/lib/lean/PvsNP/UniformStepDL.ilean PvsNP/UniformStepDL.lean
```
