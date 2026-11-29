# P33 C10 交接卡：读表出口带形 → `ctrSeg q K`（`PvsNP/FetchToCtr.lean`）

- 仓库：`projects/frontier/p-vs-np-lean`，起点 `240b850`（C9）
- 新文件：`PvsNP/FetchToCtr.lean`（零 `sorry` / 零 `admit`）
- 验证：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/FetchToCtr.lean`
  → 零 error / 零 warning（只有 mathlib 本地改动的无关提示）
  （前置：`StepChainFinal.olean`、`FetchPhaseNoHalt.olean` 当时不存在，用
  `lake env lean -o .lake/build/lib/lean/PvsNP/<M>.olean PvsNP/<M>.lean` 各重建一次）
- 公理体检（`#print axioms`，13 条）：全部落在 `propext / Quot.sound / Classical.choice`
- 差异报告：`scratch/diff_C10.md`（**先读它**）

## 1. 一句话结论

**这条前提接不上——但不是因为「差一点搬运」，是因为语义/编码不同，而且可证伪。**
C9 的 `hf`（读表出口落在 `out3 q' g' dcode (ctrSeg q K)`）在真管线上**永远不成立**：

* 真实出口剩余区 = `(segsH pre).reverse ++ hx^s ++ hctr :: L0`（`hw`/`hz`/`hx`/`hctr`）；
* C9 要的 `ctrSeg q K = hz :: o^(q+1) ++ x^K`（含 `ho` 块）；
* `ho` 一边必在、一边绝不在 ⇒ `fetchExitRest_ne_ctrSeg`（`ho ∉ L0`；`L0 = []` 无条件），
  进而 `fetch3H_exit_ne_ctrSeg`：**那一次真实运行的出口配置 ≠ C9 要的配置**。

按任务约定，**没硬接**，改为：证伪 + 把整链改成不需要这条前提。

## 2. 交付清单

| 件 | 名字 | 内容 |
|---|---|---|
| 真实出口 | `fetchExitRest` | `(segsH pre).reverse ++ (hx^s ++ hctr :: L0)`（C9 `ctrSeg` 的真对应物） |
| 主接线 | `fetchToCtr_run` | `fetch3H_reads` 的逐字重述：出口 `cfH 3 (out3 q' g' dcode (fetchExitRest pre s L0)) rest`，`s = |cntRev|+1`，**无条件** |
| 带子口径 | `fetchToCtr_tape` | `fetch3H_reads_tape` 的重述（`pre.take` 用 `hpre` 收掉） |
| 不停机 | `fetchToCtr_noHalt` | C5 `fetchPhase_noHalt` 的重述（`seq` 口径，`fetchToCtrSteps + 1` 步内 `≠ fetchHalt`） |
| 步数 | `fetchToCtrSteps` / `_eq` | `cntSteps + skipSteps + ((q'+1)+(g'+1)+(dcode+1))` |
| 证伪 | `ho_ne_*`、`ho_notMem_segsH`、`ho_notMem_fetchExitRest`、`ho_mem_ctrSeg` | `ho` 计数三件套 |
| 主 no-go | `fetchExitRest_ne_ctrSeg` / `_nil` | `fetchExitRest pre s L0 ≠ ctrSeg q K`（`ho ∉ L0` / `L0 = []`） |
| 出口层面 | `out3_inj`、`fetch3H_exit_ne_ctrSeg` / `_nil` | 真实运行结果的配置 ≠ C9 要的配置 |
| 前置结构 | `dropEntry_neck` | 删格入口左带 = `delBlk` → `o^q'` → `ctrSeg` → `hctr :: hz^p₀`（三个 `o` 块**已在位**） |
| 加强版整链 | `stepRTM_full_run'` | 读表段**是定理**（`fetchToCtr_run`）+ `TransportHyp`（缺失机器规格）+ 删格/搬运/状态段（均定理）+ `PadEq` |
| 总步数 | `chainSteps'` / `chainSteps'_closed` | 读表段用真步数、删格段用 `dropSteps_closed` 收成乘积 |
| 小例 | `demo_fetchExitRest`、`demo_ctrSeg`、`demo_not_ctrSeg`、`demo_ho_mem` | `decide` |

## 3. 前提账（C9 → C10）

C9 `stepRTM_full_run` 的读表侧前提：`N₁`、`c₁`、`hR₀`、`hf`（`hf` 是整段黑盒）。

C10 `stepRTM_full_run'` 的读表侧：`hk`、`hpre`、`pre`、`L0`（都是 `fetch3H_reads` 本来
就要的参数/前提）+ `Mtr`/`Ntr`/`htr`（`TransportHyp`）。

* `hf` → **消失**（被 `fetchToCtr_run` 取代，是定理）；
* `hR₀` → **消失**（`Rb` 内联）；
* `N₁`、`c₁` → **消失**（不再是自由变量）；
* **新增** `TransportHyp`（一台把 `fetchExitRest` 带搬到 `dropEntry` 带的机器的 run）。

净账：**显式前提少两条**（`hf`、`hR₀`），但缺口从「一个假的黑盒」变成
「一台规格明确、可造、仓库里还没有的机器」。

## 4. 那台缺失机器长什么样（给下一轮）

不是搬运，是**计数改写机**（`scratch/diff_C10.md` §3、§4）：

1. `delBlk dcode g'` 和 `o^q'` 两段**不用动**（`out3_split` + `dropEntry_neck` 已对齐）；
2. 要动的是剩余区 `fetchExitRest pre s L0 → ctrSeg q K ++ hctr :: hz^p₀`：
   - 数 `(segsH pre)` 里的 `hw` 格（=`q·m+g`）→ 得出 `q`（`m` 是参数，`g` 是参数）；
   - 写 `q+1` 个 `ho` + `K` 个 `hx`（`K` 是参数；也可从 `hx^s` 的个数 `s` 反推，
     但 `s = |cntRev|+1` 与 `K` 不同，别混）；
   - 补 `hctr`；
   - 其余旧格子覆 `hz`（格数只增不减 ⇒ 碎料并进 `hz^p₀`，`p₀` 自由）；
3. 可复用的件：`SkipMul` 的「数着走」骨架、`CntRefillH` / `ReemitH` 的吐块段；
4. **不要**试图用 C9 ① 那种「定义即接口」糊过去——`fetchExitRest ≠ ctrSeg` 已证，
   零步接口不存在。

（也可反过来：把 C9 的 `ctrSeg` 换成真实形，重做 `drop_out3_to_srcSeg`——那要动
`dropTM` 的输入语言，等于重写删格机，代价更大，不建议。）

## 5. 未做 / 近似（如实）

1. `TransportHyp` **没有**构造机器，只给了 run 规格（这就是缺口本身）；
2. `fetchToCtr_noHalt` 是 C5 `fetchPhase_noHalt` 的重述（`seq` 口径，带交接步 `+1`），
   不是对 ℕ 型两段式 `run` 的新证明；
3. `stepRTM_full_run'` 仍是「两段 run + 带形接口」（`Mtr` 与 `dropTM` 状态类型不同），
   与 C9 口径一致；
4. 右带换相段（C9 前提 2）和 → 真旧机 `stepHTM` 的对齐（C9 前提 3）**本轮没碰**，
   仍在 C9 的 `hR₀` 位置（现已内联为 `Rb` 的字面形）和 C8 `stepFetch_final_run`。

## 6. 下游怎么用

* 只要「读表出口到底是什么」：`fetchToCtr_run`（无条件）/ `fetchToCtr_tape`；
* 要「这条前提为什么接不上」的证据：`fetch3H_exit_ne_ctrSeg`；
* 要「整链（读表是定理版）」：`stepRTM_full_run'` + `chainSteps'_closed`；
* 要造那台机器：`dropEntry_neck` + `TransportHyp` 的语句就是验收标准。
