# CARD_S2-N83 —— 单步解释器：把 `step_local` 接成「一个模拟步」

日期：2026-12-01 16:40
前置：
- `PvsNP/TapeLayout.lean`（`2feab2a`）：`parse_layout`（L128）、`step_local`（L236，`k=2`）、`tapeFwd_length`（L289）
- `PvsNP/TapeDecoder.lean`（`099fc1c`）：读头固定 3 状态
- `PvsNP/UniversalSpaceSim.lean`：`MachineCode` / `simStep`

---

## 0. 本卡要的**一个**结果

> 存在一台**固定状态数**的机器，输入是「布局好的配置 + 机器编码」，跑**有限步**以后
> 输出「下一步的布局」。状态数**与编码无关**。

这就是解释器的核心 —— 有了它，`n` 步就等于跑 `n` 次。

## 1. 交付

新建 `PvsNP/InterpStep.lean`：

### §1 目标形状

```lean
/-- 解释器单步：吃 `layout cfg` 加编码，吐 `layout (simStep cfg)`。 -/
theorem interpStep_correct
    (c : MachineCode) (cfg : SimCfg) (hk : 0 < c.k) (hm : 0 < c.m) :
    ∃ (t : ℕ) (w : List Sym),
      t ≤ T c cfg ∧                      -- 显式步数界（多项式于 |cfg|）
      w = TapeLayout.layout (c.simStep cfg) ∧
      …（说清这台机器怎么吃输入吐输出）
```

### §2 状态数必须固定

```lean
/-- 解释器状态数与 `c`（机器编码）无关。 -/
theorem interpStateCount_indep (c₁ c₂ : MachineCode) :
    stateCountOf c₁ = stateCountOf c₂
```

**这条不作弊**：不许把编码放进状态里（那样状态数就依赖 `c` 了，
等于把 `compile` 那套搬回来，而 `no_clean_tape_for_verify` 已经说明那条路在这里没用）。

### §3 空间

```lean
/-- 单步解释后，带子长度 ≤ 原长 + 2。 -/
theorem interpStep_space (c : MachineCode) (cfg : SimCfg) : …
```

## 2. 如果做不出来

**优先交 §2 和 §3**（状态数独立性 + 空间界），再交卡点：
具体是哪一步需要「非局部的信息」（比如改状态必须跑到状态块），跑一趟要多少步。

**这个卡点说明本身就是成果**：它把「解释器还剩多少」从 1500–3000 行的模糊估计，变成一条可测量的距离。

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/InterpStep.lean`。**不改已存在文件**，**不改 `TM` 结构**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/InterpStep.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 400 行。别整文件回读，只看错误行

## 4. 汇报

行数 + commit + 做到 §几 + 定理名/行号/陈述 + `#print axioms` +
**状态数到底能不能与编码无关（一句话）** + 若做不出，卡点量化（还差多少步 / 多少次往返）+ token
