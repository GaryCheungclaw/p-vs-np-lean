# CARD_S2-N24 —— 一层电路 = 真机一步（整行对齐）

日期：2026-12-01 10:36
前置：
- `PvsNP/CircuitOneHot.lean`（`579f8fc`）：`eval_outStateBit` / `eval_outCellBit`
- `PvsNP/HeadBitEval.lean`（`48bce13`）：`eval_outHeadBit` / `toRowB_step_headAt`
- `PvsNP/CfgRowMove.lean`（`dcc90ad`）：`toRowB` / `toRowB_isOneHot` / `toRowB_step_cell_stay/_left/_right` / `toRowB_step_stateAt`
- `PvsNP/CircuitLayer.lean`（`6aeaa8b`）：`stepRowCirc` / `RowCirc.bitCirc`
- `PvsNP/DagLayer.lean`（`d4b815c`）：`dagStepRow` / `DagFamily.eval`
- `PvsNP/DagBridge.lean`（`0542b55`）：`eval_ofCircuit`

---

## 0. 目标（一句话）

把三段已经证好的「逐位对齐」拼成**整行对齐**：

```
(dagStepRow T k m M).eval (toRowB T M h c) = some (toRowB T M (stepHead (2T+1) h d) (M.step c))
```

这是「一层电路 = 真机一步」的收口。**只新建 `PvsNP/LayerStep.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/LayerStep.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 700 行。

## 2. 怎么做（按这个路线，别绕）

现成的三段，口径已经统一（都是「新行的这位 = 这个电路的求值」）：

| 位置 | 引理 |
|---|---|
| 状态段第 `q'` 位 | `CfgRowMove.toRowB_step_stateAt` |
| 格子段第 `p` 格第 `j` 位 | `CfgRowMove.toRowB_step_cell_stay` / `_left` / `_right` |
| 头位置段第 `p` 位 | `HeadBitEval.toRowB_step_headAt` |

所以：

1. 先证**逐位**版本：对任意位下标 `i : Fin (RowW T k m)`，把 `i` 拆到三段之一（用 `CircuitOneHot` 的
   `cellAt_unpack` / `stateAt_unpack` / `headAt_unpack` 或 `cellAt/stateAt/headAt` 的单射性做 case），
   再用对应的现成引理。
2. **`dagStepRow` 的求值**：`DagFamily.eval` 逐位用 `Dag.evalFin`，而每个位是
   `DagBridge.ofCircuit (stepRowCirc.bitCirc …)`。所以要用 `eval_ofCircuit` +
   `CircuitLayer.bitCirc_eval` 把「DAG 求值」换成「公式求值」，再落到第 1 步。

### 要交的定理

```lean
/-- 一层的语义：电路算出来的就是 `M` 的一步（窗口坐标）。 -/
theorem eval_dagStepRow (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (hc : ¬ M.halted c) (s : Fin k) (a : Fin m) (d : Dir)
    (hd : M.δ c.state c.head = (s, a, d))
    (hg : HeadBitEval.headGuard (2 * T + 1) h d) :
    (DagLayer.dagStepRow T k m M).eval (CfgRowMove.toRowB T M h c)
      = some (CfgRowMove.toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c))
```

**如果三段引理的前提形状不一致**（比如一条要 `IsOneHotRow`、另一条要 `hsym`），
就先把前提对齐（`toRowB_isOneHot` 能提供 one-hot；头下真符号由 `hd` 给），
把最终定理的前提写成**干净的、能由 `toRowB_isOneHot` + `hd` + `hg` 满足**的那一组。

## 3. 做不到怎么办

允许**降级**成交付逐位版本（`eval_dagStepRow_bit`：对每个 `i : Fin (RowW T k m)` 都有
`((dagStepRow …).bits i).evalFin … = some (… i)`），并把「整行」那一步的缺口写成一句话说明。

降级必须点名，不许默默换陈述。

## 4. 明确不做

1. 不做 T 层迭代（下一张卡）
2. 不碰 `P` / `PPoly` / 自然证明
3. 不改任何已存在文件

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**整行版交没交 / 降级了没**（必须点名）+ token
