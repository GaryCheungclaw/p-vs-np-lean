# NOTES_L177 — 把 Horner 循环做成「一台机器」`hornerTM`

文件：`PvsNP/MulVarHornerTM.lean`（新文件，未改动任何已存在 `.lean`）。

## 交付（全部编译通过，`lake env lean` EXIT=0）

| 定理 / 定义 | 内容 |
|---|---|
| `HSt` | 扁平状态空间：`running (r : ℕ) (inner : ((ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ))`，`inner` 的 `Sum.inl` = 乘法相（`mulRound` 态），`Sum.inr` = 复制相（`dup` 态）；外加 `bad` |
| `hornerTM b c K` | 单机。`start = running K mulEntry`，`accept = running 0 (Sum.inr 0)`；`δ` 按相派发：乘法相照搬 `mulRound.δ`、`mulRound.accept` 处一步切复制相起点 `9`；复制相照搬 `dupT.δ`、`q = 0` 处一步切下一轮（`r-1`）或终态 |
| `hstep_mul` / `hstep_bridge(_list)` / `hstep_dup` / `hstep_reset(_list)` | 四类状态的**单步派发**引理，与子机 `step` 逐字对齐 |
| `mulRound_noHalt` | `mulRound` 在 `mulRoundSteps` 步内不停机（`seq_no_halt` + `mulU_hhalt` + `sepAdd_no_halt_uncond`） |
| `run_mul` | 乘法相整段与 `mulRound.run` 逐字同步（状态包成 `running r (Sum.inl ·)`） |
| `run_dup` | 复制相整段与 `dupT.run` 逐字同步（前提：前 `t` 步内态 `≥ 9`） |
| `round_run` | **一轮** = `mulRoundSteps + 1 + dupTSteps + 1` 步；落点 = `running (r-1) mulEntry`（`r≥2`）或接受态（`r=1`） |
| `hornerTM_step_K` / `hornerTM_run_K_eq` | `hornerTM b c K` 的 `δ/accept/reject/blank` 与 `K` 无关（只 `start` 变），故 `run` 也逐字相同 |
| `hornerTM_runK` | **`K` 轮**：`hornerTM b c (K+1)` 从 `running (K+1) mulEntry` 跑 `runLenC` 步落到接受态；累加器 `accC`、空白前缀 `blankC` 与 L172 `iterCfg` 同构 |

`#print axioms` 全部 ⊆ `[propext, Classical.choice, Quot.sound]`；零 `sorry` / `admit`。

## 与 L172 的关系 / 设计要点

- L172 的 `iterCfg` 是「每轮两次真 `TM.run` + 态归零」的**带子级协议**：`mulRound` 的出口态
  `Sum.inr (Sum.inr 9)` 回不到入口态 `Sum.inl 0`（`TM.seq` 复合机态轨迹不可逆），所以
  `seq` 不能自我串联。本文件把「还剩几轮」「乘法相 / 复制相」直接编进 `HSt`，`δ` 按相派发，
  出口处**用真实 `TM.step`（`Dir.stay`）切回下一轮起点** —— 这就是 L172 里「态归零不声称一步可达」
  那个诚实缺口的填平：现在是真步。

- **本机 `c` 固定**：`hornerTM b c K` 把同一个加数 `c` 迭代 `K` 次（`n ↦ n*b+c`）。
  这与「系数表每轮不同」的一般 Horner 有多轮 `c_k` 的差别：要把一般系数表也塞进单机，
  需让 `δ` 从 `r = K - k` 去查系数表 `cs`（例如把 `cs` 作为机器参数、`δ` 取 `cs.get? (K - r)`），
  或把系数留在带上读。这是**下一步**，不在本次范围。

## 唯一的未闭合前提：`COk`（= L177 卡点）

`round_run` / `hornerTM_runK` 都带前提 `hge` / `COk b c (K+1) a L`：

```
∀ i < dupTSteps (a*b+c) b,
  9 ≤ ((dupT b).run i (cfH 9 (hz :: hz^{a+b+1} ++ L) (hw^{a*b+c} ++ [hz]))).state
```

即「复制相（`dupT = roundMove`）在前 `dupTSteps` 步内，内态绝不早触 `0`」。它**真成立**
（`roundMove` 的态序列是 `9 → 10.. → 11+b → 0`，`0` 只在最后一步出现），但本次没证出来。

**为什么难**：`dupT = RoundMove.roundMove`，其 `accept = 1 / reject = 2`，`0` 是**工作终态**
（非停机态），且 `δ 0 = (0,·,stay)` 吸收。用 `no_halt_of_endpoint` 只给「`≠ 1,2`」，给不出「`≠ 0`」；
用状态不变式 `P cfg := 9 ≤ state` 又恰在**最后一步**跳到 `0` 破闭包。可行路线有两条：

1. **倒数第二态法**：证 `(roundMove b).run (N-1) entry).state = 11 + b`（`N = roundMoveSteps`），
   再用「`0` 吸收」反证 `∀ i < N, state ≠ 0`。`roundMove.lean` 已把四个相拆成
   `scan_phase / emit_run / approach_pos|zero / back_hx_hz`（均导出），只要把这几段在 `N-1`
   处拼一下即可拿到倒数第二态 —— 纯机械，但约 40–60 行。
2. **逐相覆盖**：直接对 `i < N` 分相给 `≥ 9`，复用同四个相引理。

拿到 `hge` 后，`COk` 由对 `K` 的简单递归（每轮 `hge` 之后接 `COk` 尾）直接 `And.intro` 构造，
`hornerTM_runK` 即**无条件**。

## 步数账

- 每轮精确：`mulRoundSteps a b c + 1 + dupTSteps (a*b+c) b + 1`（= L172 `roundSteps` 再 `+2`，
  多出两步是两个 `Dir.stay` 切换步：乘法→复制、复制→下一轮）。
- `K` 轮：`runLenC b c (K+1) a`（逐轮和），`hornerTM_runK` 用的就是这个精确和，不是估界。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；未改任何已存在 `.lean`。
