# verify_all 全量复跑 2026-12-06

## 结果

- 命令：`bash verify_all.sh`（串行，单进程，`timeout 300` 每条）
- 输出：**117 passed, 0 failed**
- 总耗时：936 秒（约 15 分 36 秒）
- 日志目录：`/tmp/pnp_verify_all.t9LeOm`，主日志 `/tmp/verify_all_1206.log`
- 执行时间：2026-12-06 14:32 起

## 覆盖

清单 117 条，含今天新增的 12 个文件：

| 文件 | 内容 |
|---|---|
| `HakenNoGo.lean` | 三条不可能性合成墙定理 |
| `HakenBiasedWeight.lean` | 偏置测度整数化地基 |
| `HakenBiasedWeightGen.lean` | 任意三元权重总公式 |
| `HakenBiasedSanity.lean` | m=4n+1 四事件权重读数 |
| `HakenStructRestrict.lean` | 结构限制，php k 逐字嵌入 |
| `HakenStructWidth.lean` | 全负或宽 ≥ k 的 CNF 宽度下界 |
| `HakenStructCount.lean` | 结构族 union bound |
| `HakenGoodRestrict.lean` | GoodStep 修正定义（μ 恰降 1） |
| `HakenGoodCount.lean` | 修正定义下的计数与 2 倍壁垒读数 |
| `HakenTwoXBarrier.lean` | p 下界与转移上界 |
| `HakenWidthTransfer.lean` | 宽度转移引理（形式真、数值空前提） |
| `ParityDnfTight.lean` | PARITY DNF 紧界 |
| `ParityCircuitGap.lean` | DNF 下界与电路门数对照 |
| `ParityCnfLower.lean` | PARITY CNF 对偶紧界 |
| `ACC0BinaryXor.lean` | S2 二元 XOR 次数界 |
| `ACC0UnboundedGuard.lean` | S3 无界扇入护栏 |

## 边界

- 这次是逐文件 `lake env lean`，不是 `lake build` 全库；`ReadsWithinTheorem.lean` 仍按原规则排除（单文件峰值约 9.9GB）。
- 全部 PASS 只说明编译通过，不说明定理非空真；空真判定见 `paper/HAKEN_STATUS_1206.md` 与 `paper/BARRIER_php_restriction.md`。
- `HakenTailBound` 及其下游仍有 `native_decide` 私有公理，见 `paper/AUDIT_AXIOMS_1206.md`。
