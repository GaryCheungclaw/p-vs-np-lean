# 三屏障一页收口（BARRIER_CLOSEOUT）

## 1. 一句话结论

三屏障中，两道无条件机器可检验（相对化、自然证明定量版）、一道条件式（代数化）、一条 open problem（`alg_collapse_world_exists`）。
本库**不能**声称得到了 P ≠ NP 的证明：它只形式化「哪些手段推不出分离」，不给出分离本身。

## 2. 主表

| 屏障 | 定理（文件:行号） | 状态 | 前提 | 去掉前提会掉什么 |
|---|---|---|---|---|
| 相对化（BGS 1975） | `PvsNP/BarrierSummary.lean:45` `barrier_relativization` | 已证（无条件） | 无 | — |
| 自然证明（RR 1997，定量版） | `PvsNP/BarrierSummary.lean:68` `barrier_natural` | 已证 | 密度 `hL` + 小 DAG 测试 `hsize` + `IndistSmallDag` `hI` + 非空 `hne` | 抽掉 `hI`/`hsize` 即退回旧头条，其 `False` 已在 `SecureDagUnsat.lean` 机检证否；剩下的是空定理 |
| 代数化（AW 2009） | `PvsNP/BarrierSummary.lean:114` `barrier_algebrization` | **条件式** | `∃ A, AlgCollapseWitness A ∧ OracleP A = OracleNP A`（`AlgBarrierConditional.lean:251`） | 去掉「落在像里」这一步，只剩 `unrestricted_collapse_barrier`（`AlgBarrierConditional.lean:257`，`def : Prop`，未证）→ 掉成 open problem |

计数：3 道屏障 ≠ 2 道无条件（条件是第三道，别把它数进无条件）。

## 3. 三条附注

1. **第三道只能谈代数化，不能谈相对化**：`barrier_collapse_not_relativizing`（`PvsNP/BarrierSummary.lean:127`）——坍缩命题族本身不相对化，相对化屏障罩不住它。
2. **自然证明那条不是空对空**：`barrier_natural_not_vacuous`（`PvsNP/BarrierSummary.lean:92`）给出模型（`C ≡ univ`），前提集可满足，结论有真内容。
3. **条件式的约定诚实登记在** `PvsNP/AlgBarrierConditional.lean` §8（行 `237`）：`def alg_collapse_world_exists`（行 `251`）——登记为待证 Prop，不作断言。

## 4. Open problem

- **名字**：`alg_collapse_world_exists`
- **一句话**：现有坍缩见证落不进 `algOracleBit` 的像，因此逆否引擎只能作用于代数见证，不能作用于任意见证。
- **现状三连**：库里**不假设**它、**不把它写成定理**（只 `def : Prop`）、**不塞 axiom**（公理表只有 `propext / choice / Quot.sound`）。
- **若被证成**：`barrier_algebrization` 从条件式变无条件；桥已在 `alg_collapse_world_exists_implies_unrestricted`（`PvsNP/AlgBarrierConditional.lean:262`）。

## 5. 复现命令

> 首次（或依赖 olean 过期）先跑 `lake build PvsNP.BarrierSummary` 刷新依赖，再按下面顺序执行。

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/BarrierSummary.lean
lake env lean PvsNP/AlgBarrierConditional.lean
lake build PvsNP.BarrierSummary
# 公理检查
grep -n "#print axioms" PvsNP/BarrierSummary.lean
```

## 6. 对外口径

**中文**：本工作用 Lean 4 形式化验证了一个 BGS 方向的复杂度塌缩定理（一端无条件），并把三道已知屏障中的相对化、自然证明形式化为定理、代数化形式化为条件式。

**English**: This work formalizes in Lean 4 a BGS-style complexity collapse theorem (one end unconditional), and formalizes relativization and natural proofs among the three known barriers as theorems, with algebrization as a conditional statement.
