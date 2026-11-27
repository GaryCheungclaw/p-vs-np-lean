# S2 阶段机：把 S1b 循环复制机包成「可反复进入」的阶段

> 写在 `cb4491c`(第一层) / `9990ebe`(第二层) / `7a362cc`(回充机) / `d8f2f9e`(周期闭合) 之后。
> 零 sorry、零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。

## 1. 交付了什么

| 文件 | 行 | 内容 |
|---|---|---|
| `PvsNP/PhaseLoop.lean` | 263 | 阶段不变式 `InvR`/`EndR`、逐段版本 `iter_run_R`/`last_run_R`/`loop_run_R`、主定理 `phase_run`、步数形状 `phase_bound` |
| `PvsNP/PhaseHandoff.lean` | 122 | `endR_round_entry`（出口带子 = `roundTM2` 入口）、`phase_region_pass`（不变量封闭）、`phase_then_round`、总装 `phase_handoff`、`decide` 实测 |
| `PvsNP/PhaseRearm.lean` | 288 | 回充机 `rearmTM`（`Fin 7`）、`rearm_pre`/`rearm_run`/`rearm_safe`、`rearmCost = 2Q+2n+3` |
| `PvsNP/PhaseCycle.lean` | 190 | `Q-1` 回合的 `TS`/`loop_short`/`loop_short_safe`、周期两段 `cycle_loop`/`cycle_rearm`、交接 `cycle_handoff`、`cycle_bound` |

## 2. 主定理（完整签名）

```
theorem phase_run (n Q : ℕ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) :
    loopTM.run (TR n Q 0 reg0.length) (InvR n Q 0 reg0) = EndR n Q reg0
```

`InvR n Q i reg0`：计数器 `hw^Q`、源段 `hw^n`、副本区 `reg0 ++ (hw^n ctxB)^i`、读头贴在
第二道墙；`EndR n Q reg0`：计数器打平成 `ctxA^Q`（末尾一格变空白）、副本区多出 `Q` 块。

```
theorem phase_bound (n Q L0 : ℕ) (hQ : 1 ≤ Q) :
    TR n Q 0 L0
      ≤ (Q * (2 * n ^ 2 + 10 * n + 20) + (2 * n ^ 2 + 4 * n + 4) * (Q * Q))
        + Q * (2 * n + 2) * L0
```

即「表常数 + 副本区线性项」；`n` = 表宽、`Q` = 表行数，对被仿真机是常数，所以这一项就是
`C_表`，剩下的 `(2n+2)·Q·|reg0|` 是 `O(S)`（`S` = 已有副本区长度）。

周期闭合那两段：

```
theorem cycle_loop  … : loopTM.run (TS n (Q-1) 0 reg0.length) (InvR n Q 0 reg0) = InvR n Q (Q-1) reg0
theorem cycle_rearm … : rearmTM.run (rearmCost n Q) ⟨2, hw^n ++ (hs :: ctxA^(Q-1) ++ [hw]), hs, R⟩
                          = ⟨0, hw^n ++ (hs :: hw^Q), hs, R⟩
theorem cycle_handoff (n Q : ℕ) (reg0 : List ΓH) :
    (hw^n ++ (hs :: hw^Q), hs, reg0 ++ regOf n (Q-1))
      = ((InvR n Q 0 (reg0 ++ regOf n (Q-1))).left, ….head, ….right)
```

`cycle_handoff` 就是「停机时停在可继续的形态」的严格版本：回充后的**带子**逐字等于下一周期
入口的带子。数值验（`n=1,Q=2`）：第一段 `32` 步停在 `loopTM.start`，回充 `9` 步后带子等于
`InvR 1 2 0 [hw, ctxB]` 的带子。

```
theorem cycle_bound (n Q L0 : ℕ) (hQ : 2 ≤ Q) :
    cycCost n Q L0
      ≤ ((Q-1) * (2n²+10n+20) + (2n²+4n+4) * ((Q-1)*(Q-1)))
        + (Q-1) * (2n+2) * L0 + (2Q+2n+3)
```

## 3. 两个必须知道的事实（本轮撞出来的）

1. **单带头不能收缩带子**：`decCtr` 消费完最后一个 `hw` 时走的是 `dc4_hw_nil`（`run 1 ⟨4, [], hw, R⟩ = ⟨5, [], hz, ctxA :: R⟩`），
   于是带子左端多出一个空白格，计数器变成 `hz ++ ctxA^Q`。所以「跑满 `Q` 回合再回充」
   这条路上，回充只能把计数器恢复成 `hw^(Q+1)`（`q` 每圈涨一格），语义上是错的。
   本文件因此让阶段只跑 `Q-1` 回合（`loop_short`），保留 `hw^Q` 不变。
2. **一台机器内的整圈闭合还差一步**：`loopTM.seq rearmTM` 的交接点固定在 `loopTM.accept`，
   而 `Q-1` 回合后停在 `loopTM.start`（阶段起点态，非停机）。要在**同一台机器**里把
   「`Q-1` 回合 → 回充」串成闭环，得把 `decCtr` 的两条主规格推广到「计数器左边带空白」的
   形态（`decCtr_spec` / `decCtr_last` 各加一个 `L0 : List ΓH` 参数，约 250 行），
   本轮没做。现在给的是**两台机器 + 带子交接**的版本，`cycle_handoff` 已把接口钉死。

## 4. 没做的（下一步从这接）

* **读表 C、改写带子并移位**：读表那一半在 S3 线（`PvsNP/CarryBack.lean`、
  `PvsNP/CarryBackRead3.lean`，与本文件并行落地）已经串好；还缺的是**改写带子并移位**
  （S4 的 `applyTM` 与 S5 的 `setStateTM`）。本轮的阶段机覆盖的是「复制/表块」这一段
  （成本 = `C_表`）。一个模拟步的真实成本 `C_表 + O(S) + O(|Q|)` 里，`O(S)`（扫描配置找
  `hx`）与 `O(|Q|)`（改一元状态块）这两项还没有对应的机器。
* 单机闭环：见上面第 3 节第 2 条。
