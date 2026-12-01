# CARD_S2-N81 —— 解释器第二块砖：把整个配置摆到一条带上

日期：2026-12-01 16:35
前置：
- `PvsNP/CertSearchAssemble.lean`（`ff6f72f`）`no_clean_tape_for_verify` —— `Wires` 路线已机检走不通
- `PvsNP/TapeDecoder.lean`（`099fc1c`）—— 读头机器固定 3 状态，解码砖已绿
- `NOTES_L269`：单带线性步解码不可能（`aⁿbⁿ` 对齐 Ω(n²/log n)）

---

## 0. 本卡范围

解释器要能「code 在带子上，δ 是固定表」。第一块砖（读编码）已绿。
第二块砖：**把被模拟机的整个配置（状态 + 左带 + 头下一格 + 右带）摆到一条带上，并做位置记账。**

**不做**：不做整台解释器、不追精确步数（只要求存在多项式界）、不加 `TM` 字段。

## 1. 交付

新建 `PvsNP/TapeLayout.lean`：

### §1 布局（纯数据）

```lean
/-- 一条带子上的配置布局：`[左带反序] 头标 [当前符号] 右带`，用标记符号分隔。 -/
def layout (cfg : SimCfg) : List Sym
def parse (w : List Sym) : Option SimCfg

/-- **布局-解析互逆**（这是本卡的承重定理）。 -/
theorem parse_layout (cfg : SimCfg) : parse (layout cfg) = some cfg
```

### §2 位置记账

```lean
/-- 头标在带子上的位置（从最左算起）。 -/
def headPos (w : List Sym) : Option ℕ

/-- **移动一格，只需常数步**：不需要重排整条带子。 -/
theorem step_local (w : List Sym) (h : headPos w = some p) :
    ∃ (k : ℕ) (w' : List Sym), k ≤ 6 ∧ headPos w' = some (p + 1) ∧ …
```

**这一条是本卡的核心**：不能靠「整体搬家」实现移位（那会退化到 `aⁿbⁿ` 的坑）。

## 2. 如果 §2 做不出来

**立刻回报并写清**：要实现「局部移动」必须让带子格数超过 `|配置|` 多少（比如留空位），
以及这会不会把空间账推到 `certPeak` 之外。**这个结论比硬凑一台机器有价值。**

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/TapeLayout.lean`。**不改已存在文件**，**不改 `TM` 结构**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/TapeLayout.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 350 行。别整文件回读，只看错误行

## 4. 汇报

行数 + commit + 做到 §几 + 定理名/行号/陈述 + `#print axioms` +
**「局部移动」到底要不要额外空位（一句话）** + 卡点 + token
