# CARD_S2-N70 —— 通用空间模拟机：只做「能跑起来 + 空间账」，不做内联

日期：2026-12-01 15:10
前置：
- `PvsNP/SliceGapCert.lean`（`6238990`）：空间账已结清（`certPeak_le_pow`），
  缺口精确定位成 `InlineCertSearch` 里的那台 `M`
- 仓库自评：这台机器与 `SpaceInterp §8 的 hSim`、`DeciderExists.UniversalSpaceSim` 是**同一台**，1500–3000 行

---

## 0. 这次的范围（**砍到能做**）

全量通用空间模拟机是 1500–3000 行。**这张卡不做全量。**

只做**一台机器**：给定「被模拟机器的编码」和「输入」，用一个**固定的**空间预算跑它。
**不要求内联 `codeQuery`，不要求判定任何具体语言，不要求多项式时间。**

验收标准就三条：**能跑、结果对、空间账平**。

## 1. 具体交付

新建 `PvsNP/UniversalSpaceSim.lean`：

### §1 编码与解码

```lean
/-- 有限机器的编码（状态数 `k`、字母表大小 `m`、转移表、停机态）。 -/
structure MachineCode where …

/-- 编码成比特串，并证明「解码后再编码 = 原样」。 -/
def encodeMachine (c : MachineCode) : List Bool
theorem decode_encode (c : MachineCode) : decodeMachine (encodeMachine c) = some c
```

### §2 单步模拟

```lean
/-- 模拟机跑一步：读被模拟机器的当前状态 + 当前带符号，查表，改带、改状态。 -/
def simStep (c : MachineCode) (cfg : SimCfg) : SimCfg

/-- **核心正确性**：`simStep` 的投影 = 被模拟机器的一步。 -/
theorem simStep_project (c : MachineCode) (cfg : SimCfg) :
    project (simStep c cfg) = (decodeMachine …).step (project cfg)
```

（名字以实际结构为准；`step` 用仓库里已有的 `TM.step` / `SpaceDecider` 的步进函数）

### §3 空间账

```lean
/-- 模拟机跑 `t` 步，任何时刻吃的格子数 ≤ `O(被模拟机器吃的格子 + 编码长度)`。 -/
theorem simCells_bound (c : MachineCode) (t : ℕ) :
    cellsUsed (run t c cfg) ≤ simCells (encodeMachine c).length t
```

**系数必须是显式的**（不许写 `O(·)`），因为下游要接 `certPeak_le_pow` 那种 `n^D + D` 的账。

## 2. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/UniversalSpaceSim.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/UniversalSpaceSim.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 600 行。别整文件回读，只看错误行

## 3. 允许的分段

**§1 和 §2 可以先做**，§3 做不完就停在 §2，并交一份空间账的草稿（公式 + 卡在哪）。
**§2 都做不完就只交 §1 + 卡点**——编码解码本身是有用的零件。

**不许跳 §1 直接去写 §3**（没有可跑的机器，空间账无法验证）。

## 4. 明确不做

1. 不碰 `codeQuery` / 内联应答
2. 不判定任何具体语言
3. 不追求多项式时间
4. 不改接口（`SpaceDecider` 一个字不动）

## 5. 汇报

行数 + commit + 做到 §几 + 定理名/行号/陈述 + `#print axioms` +
**空间界的显式公式抄一遍** + 卡在哪 + token
