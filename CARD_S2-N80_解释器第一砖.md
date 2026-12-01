# CARD_S2-N80 —— 解释器第一块砖：从带子上读机器编码

日期：2026-12-01 15:44
前置：`PvsNP/CertSearchAssemble.lean`（`ff6f72f`）—— 已机检证明 `Wires` 路线走不通
（`no_clean_tape_for_verify`：空间单调 + 忠实嵌入 ⇒ 验证相无法带着枚举残留起步）

---

## 0. 现在只剩两条路

| 路 | 代价 |
|---|---|
| 解释器（code 在带子上，`δ` 是固定的通用转移表） | 仓库自评 1500–3000 行 |
| 放弃，`SliceGapFor codeOracle2` 留作具名条件 | 0 行 |

**本卡只做解释器的第一块砖**，不做整台，也不假装快做完了。

## 1. 要交的（**只这一件**）

新建 `PvsNP/TapeDecoder.lean`：

```lean
/-- 从带子上读出机器编码：头部 9 个一元数 + 规则表。 -/
def readNat (bits : List Bool) : Option (ℕ × List Bool)   -- 读一元数，返回值和剩余
def readNats (k : ℕ) (bits : List Bool) : Option (List ℕ × List Bool)

/-- **核心**：读到的东西，跑起来和一个**固定的**小机器等价。 -/
theorem readNat_by_fixed_machine : …
```

**要求**：`readNat` 必须是「一台**固定** `TM`（状态数与输入无关）能算出来的」，
不是一个 Python 式的递归函数然后声称它能算。**证明要靠给出那台机器的 `run`，
或者证明它属于仓库已有的某个可模拟类。**

如果这一步都做不成，**说明 1500–3000 行的估计是乐观的**，回报这个结论。

## 2. 明确不做

1. 不做整台解释器
2. 不碰 `δ` 的通用转移表
3. 不追多项式时间
4. 不改 `TM` 结构

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/TapeDecoder.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/TapeDecoder.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 350 行。别整文件回读，只看错误行

## 4. 汇报

行数 + commit + 做到哪 + 定理名/行号/陈述 + `#print axioms` +
**「这台读头机器是不是固定状态」这个问题的答案（一句话）** +
**如果做不成，1500–3000 行的估计是偏乐观还是偏悲观** + token
