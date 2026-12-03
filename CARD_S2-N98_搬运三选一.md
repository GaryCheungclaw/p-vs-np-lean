# CARD_S2-N98 —— 「`Sym` 无限」这笔账：把口径定死，并给出两栏对照

日期：2026-12-01 21:03
前置：
- `PvsNP/OnTapeProgram.lean`（`c3d80c2`）：`fetchM` **2 状态**、只读不写、`|left|+state+4` 步；
  它交代的硬结论：**要「真搬」`a'`，`δ` 输出得是 `some a'`；本项目 `Sym` 无限 ⇒ 有限状态存不下任意符号 ⇒ 单带上搬任意符号不可能**
- `PvsNP/SymEncoding.lean`（`17c761b`）：`shiftM` 4 状态、搬 `swidth` 比特、`swidth+2` 步/格
- `PvsNP/FixedStateBlock.lean`：`carryM` `2|Γ|+1` 状态、`|left|+3` 步
- `PvsNP/UniversalSpaceSim.lean`：`MachineCode`（`m` = 字母表大小，**有限**）

---

## 0. 这笔账是什么

同一个动作（把 `a'` 搬到读头下），有三种做法，代价各不相同，今天三条线各做了一条：

| 做法 | 状态数 | 步数 | 文件 |
|---|---|---|---|
| A 控制里存 `a'` | `2|Γ|+1`（随字母表涨） | `O(space)` | `FixedStateBlock.carryM` |
| B 控制里存 1 比特，逐块搬运 | 4（与 `|Γ|` 无关） | `Θ(space·log²|Γ|)` | `SymEncoding.shiftM` |
| C 只送头过去读 | 2（与 `c` 完全无关） | `|left|+state+4`，但**搬不回来** | `OnTapeProgram.fetchM` |

## 1. 本卡要做的一件事

**把口径定死，并让两栏对照成为定理，而不是散文。**

`Sym` 无限是编码层的方便；**被模拟的机器 `MachineCode.m` 是有限的**。所以：

```lean
/-- 解释器面向的口径：被模拟字母表 = `Fin c.m`（有限）。 -/
def Alphabet (c : MachineCode) := Fin c.m

/-- 编码块/配置块用 `Sym` 只是运输格式；搬运只需 `Fin c.m` 的有限性。 -/
theorem carry_finite_alphabet (c : MachineCode) : … -- 用 A 或 B 的做法，状态数写成 `f c.m`
```

## 2. 必须交的那个对照

```lean
/-- **两栏对照**：同一动作，A 与 B 的状态数/步数。 -/
theorem carry_tradeoff (c : MachineCode) : …
```

要求：**两栏都写具体式子**（不是 `∃ C`）。A 栏状态数 `2*c.m+1`、步数多少；B 栏状态数 4、步数多少。
两边都是多项式——**这才是这条线能对外说的结论**。

## 3. 不许做的事

- **不许改 `TM` 结构**、不许改 `MachineCode`
- **不许声称「单带上状态数与字母表都无关且步数线性」**——今天已证明三者不可兼得，谁再写谁就是造假

## 4. 形状自己定

我给的形状今天被打掉五次。**先在 `/tmp` 用 `example` 试真假、试有没有空前提**，再正式证。
汇报时逐条说明为什么不是空前提 / 不是恒真 / 不是只有上界。

## 5. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/CarryTradeoff.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CarryTradeoff.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. 预算 ≤ 250 行。别整文件回读，只看错误行
7. **时间纪律**：先把两栏的**数字**落成定理（哪怕只对具体小 `m`），再谈一般 `m`；交半成品 + 卡点算成功

## 6. 汇报

行数 + commit + 两栏的具体式子 + 定理名/行号 + **每条为什么不是空前提** + `#print axioms` +
**三种做法里哪一种你会推荐给解释器，为什么** + 卡点 + token
