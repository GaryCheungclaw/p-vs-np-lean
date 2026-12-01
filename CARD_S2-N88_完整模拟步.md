# CARD_S2-N88 —— 拼成「完整一个模拟步」：读 → 查表 → 写符号 → 改状态

日期：2026-12-01 18:45
前置（**四块都齐了**）：
- `PvsNP/InterpStep.lean`（`f2ed7d8`）：5 状态、`interpStep_read_exact`（`|left|+3` 步读到 `sep`）、`interpStep_roundtrip`（`2|left|+5`）
- `PvsNP/FixedStateBlock.lean`（`9c7dfd3`）：`stateBlock` 定长、`setState_local` 定点改写 `width` 格、`carrySymbol_run`（`|left|+3` 步把 `a'` 搬到读头格）
- `PvsNP/TapeLayout.lean`（`2feab2a`）：`step_local` 两/三格相邻交换
- `PvsNP/UniversalSpaceSim.lean`：`MachineCode.lookupRule` / `simStep`

---

## 0. 目标（就一条）

> 一次「模拟步」= 读当前符号 → 查表得 `(a', 方向)` → 写 `a'` → 改状态块 → 按方向移一格。
> **给出总步数界，显式、与 `|left|`、`width` 的线性关系。**

这就是解释器的**最后一块拼板**。拼上之后，`n` 步 = 跑 `n` 次 + 一组可加的步数界。

## 1. 交付

新建 `PvsNP/InterpFull.lean`：

### §1 组合（数据层）

```lean
/-- 一次完整模拟步：布局 → 布局。 -/
def interpFullStep (c : MachineCode) (cfg : SimCfg) : SimCfg := c.simStep cfg

/-- **正确性**：拼出来的就是这个。 -/
theorem interpFullStep_eq_simStep (c : MachineCode) (cfg : SimCfg) :
    interpFullStep c cfg = c.simStep cfg := rfl
```

⚠️ 上面这条**必然是 `rfl`，没有内容**。真正要交的是下面两条。

### §2 步数（**真内容**）

```lean
/-- 显式步数上界：`A·|left| + width + B`。 -/
theorem interpFullStep_steps (c : MachineCode) (cfg : SimCfg) :
    ∃ (t : ℕ) (C : ℕ), t ≤ C * (cfg.cellsUsed + 1) + width ∧ …
```

`C` 必须是**常数**（不依赖 `c`、不依赖 `cfg`）。**把 `C` 的具体值写出来。**

### §3 空间（**真内容**）

```lean
theorem interpFullStep_space (c : MachineCode) (cfg : SimCfg) :
    (layoutFixed width (interpFullStep c cfg)).length ≤ (layoutFixed width cfg).length + 1
```

（`+1` 是 TM 走空白那一格；`FixedStateBlock.carrySymbol_space` 已证搬符号不涨。）

## 2. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/InterpFull.lean`。**不改已存在文件**，**不改 `TM` 结构**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/InterpFull.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 300 行。别整文件回读，只看错误行
7. **时间纪律**：先写 §2 就编译一次，别攒；单次 lean 超 3 分钟没动静就换小引理；**交半成品 + 卡点算成功**

## 3. 做不到就交

`C` 如果是**关于 `c` 的函数**（不是常数），**立刻停下并写清**：
哪一步的步数依赖了 `c` 的哪个量（状态数 `c.k`？字母表 `c.m`？规则数？）、依赖到什么程度。
**这个结论决定解释器还算不算"固定状态机"。**

## 4. 汇报

行数 + commit + 做到 §几 + 定理名/行号/陈述 + `#print axioms` +
**`C` 的具体值** + **`C` 到底是不是常数**（本卡核心）+ 卡点 + token
