# 12 月 5 日晚间小结

## 新增

- `cap3(7) = 24`。下界 24 是 Lean 机检 `maxCapacity3_7_ge`；上界来自 `tools/n7_audit.py` 的完整枚举：降到 `L_3(Q_6)=24`，120 个尺寸向量，104 个被代数不等式杀掉，16 个 case 全枚举，175,744,896 对，0 个 25 解。主控本机复跑一致。不是搜索，不是 SAT 旁证，但仍不是 Lean 机检。
- `KillWideTerms.kill_wide_exists`：`Σ(1-p)^w < 1` 则存在限制杀光全部宽项。
- `RestrictionExpectation.term_survive_prob`、`wide_expected_decrease`。
- `FssAssembly.fss_step`、`kill_all_wide_of_small`、`iterated_kill`。数值例：n=8、4 条宽 4 项、p=1/2，界 1/2 < 1，实际期望 1/4。
- `CircuitDnfBridge.toDNF_correct`、`circuit_parity_implies_wide`，远程 9050 模块全绿。

## 作废

- n=7「25 不可达」旧证明作废。距离 2 的点对公共偶邻居是 2 个不是 1 个，`158 ≤ 2Q` 与 `Q ≤ 155` 不矛盾，正确夹逼 `79 ≤ Q ≤ 155`。`Width3Capacity7Extremal.lean` 若依赖「155 < 158」会卡死。
- `SwitchingPerTerm` 逐项界 `147/8` 比并集界 `88/3` 紧，但仍 > 1，真空。真缺口是残余宽度分布或 Chernoff。

## 下一步

- 把 `L_3(Q_6)=24` 的枚举搬进 Lean，或重做 25 不可达论证。
- 同引擎在 n=8 得 `L_3(Q_7)=48 > 47`，改不动 `cap3(8) ≤ 47`，要换手段。
- 不声称任何 P≠NP。
