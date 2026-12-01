# CARD_S2-N73 —— 把 `simStep` 做成仓库里一等 `TM`（全量版的第一步）

日期：2026-12-01 15:17
前置：`PvsNP/UniversalSpaceSim.lean`（`62f8a74`）—— `MachineCode` / `simStep` / `project_simStep` / `simCells_bound` 都在，但 `simStep` 还是**数学函数**，不是仓库的 `TM` 结构

---

## 0. 差在哪

`UniversalSpaceSim.lean` 交付的 `simStep` 是 `SimCfg → SimCfg` 的普通函数，
`project_simStep` 只证了「它和 `mkTM.step` 的投影一致」。
但 `InlineCertSearch` 要的是**一台真的 `TM`**（有限状态 + 转移表），能塞进 `SpaceDecider.M`。

本卡只做这一步：**把 `simStep` 编译成有限转移表**。

## 1. 交付

新建 `PvsNP/UnivSimTM.lean`：

### §1 状态设计（**先把状态数量算出来写进注释**）

模拟一个 `k` 状态、`m` 字母、单带、左右各无限远（用纯 `ℕ` 带子近似）的机器，
需要记住：被模拟机器的状态（`k` 个）、当前读到的符号（`m` 个）、以及自己走到哪一相。
**把 `stateCount` 写成 `k`、`m` 的显式表达式，并证明它有限。**

### §2 转移表

```lean
/-- 由机器编码造出的转移表。 -/
def transTable (c : MachineCode) : Fin (stateCount c.k c.m) × Fin (Σ + 1) → …
```

查表用 `MachineCode` 里已解码的规则列表（`c.rules`）。

### §3 核心正确性

```lean
/-- **编译正确**：编译出的 `TM` 单步 = `simStep`。 -/
theorem compile_step (c : MachineCode) (cfg : SimCfg) :
    (compile c).step cfg = c.simStep cfg
```

（形状按仓库 `TM` 的实际定义调；目标就是「`compile` 之后的机器跑出来的东西和 `simStep` 一模一样」）

### §4 空间

```lean
/-- 编译不吃额外带子（状态是有限的，编码在状态里）。 -/
theorem compile_space (c : MachineCode) (cfg : SimCfg) :
    cellsUsed ((compile c).step cfg) ≤ cellsUsed cfg + 1
```

## 2. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/UnivSimTM.lean`。**不改已存在文件**（`UniversalSpaceSim.lean` 一个字不动）
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/UnivSimTM.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 500 行。别整文件回读，只看错误行

## 3. 做不到就交

- §1 + 状态数上界做不出来 → 交「状态设计哪里崩了」，**这本身是重要信息**
- §3 做不出来 → 交 §1/§2 + 卡在哪一步（具体到哪个 `simp` 不通）

## 4. 汇报

行数 + commit + 做到 §几 + 定理名/行号/陈述 + `#print axioms` +
**`stateCount` 的显式表达式抄一遍** + 卡点 + token
