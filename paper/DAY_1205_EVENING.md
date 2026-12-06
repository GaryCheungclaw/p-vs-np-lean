# 12 月 5 日晚间小结

## 新增

- `cap3(7) = 24`。下界 24 是 Lean 机检 `maxCapacity3_7_ge`；上界来自 `tools/n7_audit.py` 的完整枚举：降到 `L_3(Q_6)=24`，120 个尺寸向量，104 个被代数不等式杀掉，16 个 case 全枚举，175,744,896 对，0 个 25 解。主控本机复跑一致。不是搜索，不是 SAT 旁证，但仍不是 Lean 机检。
- `KillWideTerms.kill_wide_exists`：`Σ(1-p)^w < 1` 则存在限制杀光全部宽项。
- `RestrictionExpectation.term_survive_prob`、`wide_expected_decrease`。
- `FssAssembly.fss_step`、`kill_all_wide_of_small`、`iterated_kill`。数值例：n=8、4 条宽 4 项、p=1/2，界 1/2 < 1，实际期望 1/4。
- `CircuitDnfBridge.toDNF_correct`、`circuit_parity_implies_wide`，远程 9050 模块全绿。

## 作废

- n=7「25 不可达」旧证明作废。距离 2 的点对公共偶邻居是 2 个不是 1 个，`158 ≤ 2Q` 与 `Q ≤ 155` 不矛盾，正确夹逼 `79 ≤ Q ≤ 155`。`Width3Capacity7Extremal.lean` 若依赖「155 < 158」会卡死。（旧上界；现行：有序 $\le 306$ / 无序 $\le 153$。）
- `SwitchingPerTerm` 逐项界 `147/8` 比并集界 `88/3` 紧，但仍 > 1，真空。真缺口是残余宽度分布或 Chernoff。

## 下一步

- 把 `L_3(Q_6)=24` 的枚举搬进 Lean，或重做 25 不可达论证。
- 同引擎在 n=8 得 `L_3(Q_7)=48 > 47`，改不动 `cap3(8) ≤ 47`，要换手段。
- 不声称任何 P≠NP。

## 附：其它 n 的「方法界 vs 真界」待统一清单（2026-12-05 夜，只列不改；同夜已按下文「文档一致性」行处理，本节保留作历史记录）

1. `paper/WIDTH_ASSESSMENT.md` §1 表 n=7 行：仍写「上界 `maxCapacity3_7_le_26`（26），精确值未定，只剩 25」，与同文 §0、§3.7、§6 的 `cap(7)=24`（`tools/n7_audit.py` 完整枚举）冲突。这是方法界 26 与真界 24 混用。
2. `paper/WIDTH_ASSESSMENT.md` 第 168 行：n=7 仍写「真值仍在 [24,26]」，同文 §3.7 已给 24；建议改为「真值 24，Lean 区间上界 26」。
3. `paper/LADDER.md` 十四节（172、184、237、357 行）：只登记 Lean 界 [24,26]，未提 `tools/n7_audit.py` 的 24，读者可能把 26 当最佳已知界；需注明「Lean 界 [24,26]，完整枚举给 24（非 Lean）」。
4. `paper/CAPACITY_SECTION.md` 第 19、51、52 行：n=12 的 512、n=13 的 944 都只是面拆分与鸽笼的方法界，真值未知；建议统一加「方法界」标签，避免被读成精确值。
5. `paper/ARTIFACT.md` 第 432 行：清单构成仍写「n=8 容量 2 条」，实际 §5b.4 已列 4 个文件（Face、Witness、Face47、Face47Card），计数过期。
6. 无需改：n=9/10/11 的 84/152/278 是当前唯一已知上界，没有真界可混；n=5 的 9 与真值 8、n=6 的 16 与真值 16 已在文中分清。

文档一致性：已清 6 处（WIDTH §1 表 n=7 行、WIDTH 第 168 行、LADDER n=7 定值口径、CAPACITY 的 512、CAPACITY 的 944、ARTIFACT 的 n=8 条数说明）；跳过 0 处。核对依据：`cap8_le_47`（`Width3Capacity8Face47.lean:157`）、`cap12_le_512`（`Width3Capacity12Face.lean:227`）、`cap13_le_944`（`Width3Capacity13Face.lean:226`）、`maxCapacity3_7_ge`（`Width3Capacity7Witness.lean:48`）、`tools/n7_audit.py`（`/tmp/pnp3/n7_result.json`，`upper_bound_complete=true`）。注意：ARTIFACT 原句「n=8 容量 2 条」指该次 verify_all 清单条目（实际就是 Face 与 Witness 两件），不是容量数值；47 是 `cap8_le_47` 的容量上界，两者口径不同，故只加澄清、未把 2 改成 47。
