# CARD_S2-N21 —— DAG 层电路：把 `RowCirc` 搬进 DAG（规模加法记账）

日期：2026-12-01 10:25
前置：`PvsNP/CircuitLayer.lean`（`6aeaa8b`）、`PvsNP/DagModel.lean`（`d5bddc4`）、`PvsNP/DagBridge.lean`（`0542b55`）

---

## 0. 目标

`CircuitLayer.RowCirc` 是**公式**口径：`T` 层叠起来是 `S^T`（N14 机检过，乘积）。
`DagModel` 的复合是**加法**（`size_compose = size₁ + size₂`，N16 机检过）。

本卡把层电路搬到 DAG：**每个输出位一个 `Dag`，复合时把所有 `Dag` 依次拼起来，规模加法**。
只做结构与规模记账，**语义留到下一张卡**（依赖 N17 的格子对齐）。

**只新建 `PvsNP/DagLayer.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/DagLayer.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 700 行。

## 2. 数据结构

```lean
/-- 一层电路：每个输出位一个 DAG。`N` = 输入位数 = 输出位数 = `RowW T k m`。 -/
structure DagFamily (N : ℕ) where
  bits : Fin N → Dag

def DagFamily.size (F : DagFamily N) : ℕ          -- 各 `Dag.size` 之和

/-- 在同一个输入上求值，拼成一整条位。 -/
def DagFamily.eval (F : DagFamily N) (x : Fin N → Bool) : Option (Fin N → Bool)
-- 每个输出位都必须是 `some`，否则 `none`。
```

## 3. 从公式层搬过来

```lean
/-- `CircuitLayer.stepRowCirc` 的每个位电路，用 `DagBridge.ofCircuit` 嵌成 `Dag`。 -/
noncomputable def dagStepRow (T k m : ℕ) (M : TM (Fin k) (Fin m)) : DagFamily (RowW T k m)

theorem dagStepRow_size_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    (dagStepRow T k m M).size ≤ (RowW T k m + 1) * (400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1))
-- 常数随便，关键是这个式子；照 `CircuitLayer.stepRowCirc_size_le` 的界乘上位数
```

## 4. 复合（**核心，必须是加法**）

```lean
/-- 把 `F₂` 的输入位接到 `F₁` 的输出位上。
    实现：对 `F₂` 的每个位 `j`，用 `Dag.compose (F₁ 的全部门表拼起来) (lookup j) (F₂.bits j)`
    —— 注意 `Dag.compose` 只接受**一个** `Dag` 作为 `D₁`，所以先把 `F₁` 的所有门表拼成一个大 `Dag`。 -/
noncomputable def DagFamily.comp (F₂ F₁ : DagFamily N) : DagFamily N

theorem size_comp_le (F₂ F₁ : DagFamily N) :
    (F₂.comp F₁).size ≤ Ø -- 目标形状见下
```

**规模要求（这是全卡的意义）**：
`size (F₂.comp F₁) ≤ F₁.size + N * F₂.size`，即**加法型**（`N` 是输出位数，常数级放大）。
不允许出现 `size₁ ^ size₂`、`2 ^ size₁` 这类。**做不到就给 `F₁.size + (N+1) * F₂.size`，仍然是加法型。**

## 5. `T` 层叠加

```lean
noncomputable def DagFamily.iterate (F : DagFamily N) : ℕ → DagFamily N

theorem size_iterate_le (F : DagFamily N) (n : ℕ) :
    (F.iterate n).size ≤ (n + 1) * (N + 1) * (F.size + 1)
-- 只要是 `n` 的一次方乘多项式就行；具体常数按你实际推出来的写
```

## 6. 明确不做

1. 不证语义（`eval_iterate` 与真机 `T` 步的对应）—— 下一张卡
2. 不碰 `CircuitOneHot` / `CfgRow*`
3. 不改任何已存在文件

## 7. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`size_comp_le` 和 `size_iterate_le` 的精确式子（照抄）** + token
