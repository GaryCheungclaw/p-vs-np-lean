# CARD_S2-N31 —— 总装：`StepsSimulates` ⇒ `HasDagCircuitOfSize (testFn C m) (多项式)`

日期：2026-12-01 11:05
前置：
- `PvsNP/RowIO.lean`（`5fac0f5`）：`initFam` / `initFam_size_le` / `acceptDag` / `acceptDag_eval_toRowB` / `acceptBit_size_le`
- `PvsNP/DagLayer2.lean`（`1d451b9`）：`iterateS` / `eval_iterateS` / `size_compS_eq`
- `PvsNP/LayerStep.lean`（`a6f5de7`）：`eval_dagStepRow`
- `PvsNP/NaturalFinal.lean`（`ee4751a`）：`PolyTimeBridge` / `TestHasSmallDag` / `testFn_eq_decider_list`
- `PvsNP/NaturalProofs.lean`：`P` / `PolyTimeDecides` / `DecidesInTime`

---

## 0. 为什么先做这个

`S2-N30` 正在证 `eval_steps`（T 层 = 真机 T 步）。它一回来就要能立刻接上总装。
所以**现在把接口定死**：把「T 层模拟」写成一个具名谓词，总装以它为参数。
`S2-N30` 一交，只要一句 `exact` 就闭合。

**只新建 `PvsNP/BridgeAssembly.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
   **具名假设必须是参数。**
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BridgeAssembly.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 800 行。

## 2. 要交的四块

### §1 具名谓词（形状按 `eval_steps` 的实际陈述对齐）

```lean
/-- T 层模拟：迭代 `TB` 层电路 = 真机跑 `TB` 步（行编码意义下）。 -/
def StepsSimulates (k m : ℕ) (M : TM (Fin k) (Fin m)) (T : ℕ) : Prop :=
  ∀ (TB : ℕ) (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1)),
    TB ≤ T → ¬ M.halted c →
    ((DagLayer.dagStepRow T k m M).iterateS TB).eval (CfgRowMove.toRowB T M h c)
      = some (CfgRowMove.toRowB T M (…) (M.run TB c))
```

（头轨迹那一项按 `S2-N30` 卡面的写法/`TapeWindow` 的 `headTraj` 实际定义填；**别自造**。）

### §2 规模记账（纯算术，**必须交**）

```lean
/-- 总装规模：入口 + TB 层 + 出口。 -/
theorem size_total_le (T k m TB : ℕ) :
    (RowW T k m * 10 * (T + 1) * (m + 1))
      + TB * (RowW T k m * 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1))
      + 10 * (k + 1)
    ≤ 1000 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1) * (TB + 1)
```

（形状按 `size_compS_eq` / `size_iterateS` / `dagStepRow_size_le` / `initFam_size_le` / `acceptBit_size_le` 的**实际数字**重算，别照抄我这行；用 `nlinarith` 或 `omega` 收。）

### §3 组合成单个 DAG（**核心**）

```lean
/-- 入口族 + TB 层 + 出口：单个 DAG 计算 `testFn` 那一层的一位。 -/
noncomputable def bridgeDag (k m : ℕ) (M : TM (Fin k) (Fin m)) (T TB : ℕ)
    (n : ℕ) : Dag
-- 思路：`Dag.compose` 把 `initFam` 的输出接到 `(iterateS stepFam TB)` 的输入，
-- 再把结果接到 `acceptDag`。用 `Dag.compose` 两层嵌套即可（`DagModel` 里有）。

theorem bridgeDag_eval (…StepsSimulates… ) (x : Fin n → Bool) :
    (bridgeDag …).eval (Dag.extend x) = some (accept 的判定)
theorem bridgeDag_size_le : (bridgeDag …).size ≤ 1000 * (T + 1)^2 * (k + 1)^2 * (m + 1)^3 * (TB + 1)
```

### §4 接到 `PolyTimeBridge`

```lean
/-- **总装结论**：给定 `StepsSimulates` 与「多项式步数」，`testFn C m` 有 `(2^m)^K + K` 规模 DAG。 -/
theorem polyTimeBridge_of_steps (C : Property) (L : Language) (M : TM (Fin k) (Fin m))
    (hdec : ∀ m, testFn C m = 判定器在长度 2^m 的输入上的行为)   -- 由 `NaturalFinal.testFn_eq_decider_list` 提供
    (hsteps : StepsSimulates k m M (p.eval (2^m))) :
    PolyTimeBridge C K
```

`K` 由 `§2` 的界反解出来（`K` 必须显式给出，形如 `K = 12` 这种常数 + `k, m` 的组合；
按 `NaturalFinal.two_pow_pow_add_le` 的路子收）。

## 3. 做不到怎么办

`§3` 若 `Dag.compose` 的接线要求与 `initFam/acceptDag` 的输出下标对不上，允许**改成 `DagFamily` 逐位组装**
（`compS` 两段），但要求最终仍交出单 `Dag` + 规模界。降级必须点名。

## 4. 明确不做

1. 不证 `StepsSimulates`（那是 N30）
2. 不改任何已存在文件
3. 不碰屏障（`NaturalFinal` 已接好）

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`StepsSimulates` 的最终形状抄一遍**（我要跟 N30 对齐）+ 哪块降级 + token
