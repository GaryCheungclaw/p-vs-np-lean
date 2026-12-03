# p-vs-np-lean

Lean 4 里的一个复杂度理论 artifact。机器可检验的东西都在 `PvsNP/`，要看"我们到底能说什么"先读 `CLAIMS.md`。

## 三十秒版本

- **无条件**：`DSPACEStrict ⊆ P^codeOracle2`，主定理 `pspace_subset_OracleP_unconditional_final` 零假设。
- **无条件**：存在 oracle 使 `P^A ≠ NP^A`（`bgs_separation`），但注意我们的 `OracleNP` 比教科书 `NP^A` 窄，口径见 `CLAIMS.md` C4。
- **条件式**：坍缩方向的屏障见证压在 `SliceGapFor codeOracle2` 上，没有无条件版。
- **工具层**：多线性扩展、代数化 oracle 第一层、Schwartz–Zippel 三形态、自校正引理、自然证明计数内核。
- **没证**：P ≠ NP；教科书 PSPACE ⊆ P^A；任何屏障的元定理。

## 验收怎么跑

```bash
bash scripts/reproduce.sh            # 一条命令：版本校验 → build → 导出 → 四个检查器 → 表格
```

结果会追加到 `VERIFY_RUNS.md`，覆盖表在 `VERIFY.md`。

## 文档地图

| 文件 | 作用 |
|---|---|
| `CLAIMS.md` | 主张分档：无条件已证 / 条件式 / 未证，每条带 Lean 定理名 |
| `VERIFY.md` | 检查器命令、实测耗时与内存、口径更正 |
| `AUDIT.md` | 主定理依赖的 40 条自定义定义清单 |
| `AUDIT_REVIEW.md` | 这些定义的语义审计与风险分级 |
| `SEMANTIC_BRIDGE.md` | 我们的类与教科书类差多少，对外口径与禁止措辞 |
| `REDTEAM.md` | 红队逐条攻击 CLAIMS 的结论 |
| `RELATED_WORK.md` | 核实过 DOI 的相邻工作 |
| `PAPER_DRAFT.md` | 英文技术报告草稿 |

## 三条硬规则（写在这个仓库里就有效）

1. 零 `sorry`、零 `admit`、零新增 `axiom`。证不出来的东西写成定理签名里的显式假设。
2. 任何"已证"的说法必须能指出 Lean 定理名，并说明它的假设。
3. 对外措辞必须先过一遍红队：中文描述最容易比 Lean 类型更强。
