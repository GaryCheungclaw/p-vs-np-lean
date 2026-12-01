# CARD_S2-N90 —— 符号也二进制化：让状态数与编码**完全**无关

日期：2026-12-01 18:52
前置：
- `PvsNP/InterpFull.lean`（`5026c28`）：`C = 5`、预算 `2|left| + width + 9`
- `PvsNP/FixedStateBlock.lean`：`carryM : TM CarryCtrl Sym`，状态数 `2|Γ|+1` ← **这就是缺口**

---

## 0. 缺口在哪（子线自己点出来的）

`InterpFull` 说「`C = 5` 是常数」，但同时交代：

> **状态数**则随符号表 `c.m` 涨（`carryM` 每个 `a'` 一对状态 ⇒ `2|Γ|+1`）。所以「固定状态机」只对固定字母表成立。

这等于说：**换一台字母表更大的机器，解释器就要重造** —— 那就不是通用解释器。

## 1. 本卡的核心想法（**先判断它成不成立，再动手**）

把**符号也二进制化**：带子上不放 `|Γ|` 种符号，只放 `{0,1,分隔}`。
于是「搬任意符号 `a'`」变成「搬 `⌈log₂|Γ|⌉` 个比特」，`carryM` 不再需要 `2|Γ|` 个状态，
只有「搬一个比特」的常数个状态 + 一个计数器。

## 2. 交付

新建 `PvsNP/SymEncoding.lean`：

### §1 编码

```lean
/-- 符号二进制编码，块长固定 `swidth`。 -/
def symBits (swidth : ℕ) (a : ℕ) : List Bool
theorem symBits_length (swidth a) (h : a < 2^swidth) : (symBits swidth a).length = swidth

/-- 带子按块切开再解码（块边界固定 ⇒ 不需要额外定界符）。 -/
def tapeToBits (swidth : ℕ) (w : List Sym) : List Bool
def bitsToTape (swidth : ℕ) (bs : List Bool) : Option (List Sym)

/-- **往返**（本卡承重定理）。 -/
theorem bitsToTape_tapeToBits (swidth : ℕ) (w : List Sym) :
    bitsToTape swidth (tapeToBits swidth w) = some w
```

### §2 状态数

```lean
/-- 搬一个符号 = 搬 `swidth` 个比特，状态数与 `|Γ|` 无关。 -/
theorem carryBits_stateCount (swidth : ℕ) : … ≤ 8
```

**这条是卡的目的**：把 `2|Γ|+1` 换成常数。

### §3 步数变化

```lean
/-- 代价：搬一个符号从「1 步 1 格」变成 `O(swidth)` 趟。 -/
theorem carryBits_steps (swidth : ℕ) : … ≤ 3 * swidth + 5
```

## 3. 必须正面回答

**二进制化之后，总步数界变成 `C'·(cellsUsed+1)·swidth + …` 还是仍是线性的？**
（`cellsUsed` 本身在编码后也乘以 `swidth`，所以可能是 `Θ(space · log |Γ|)`。）
**把结论写清楚，别糊过去。** 如果变成 `Θ(space·log|Γ|)` 也是可接受的——
只要它是**多项式**，`SliceGapFor` 那边就够用；但要如实说。

## 4. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/SymEncoding.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/SymEncoding.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 300 行。别整文件回读，只看错误行
7. **时间纪律**：先交 §1（往返定理）就编译一次；单次 lean 超 3 分钟没动静换小引理；交半成品 + 卡点算成功

## 5. 汇报

行数 + commit + §1 §2 §3 各做没做 + 定理名/行号/陈述 + `#print axioms` +
**状态数从 `2|Γ|+1` 变成几** + **总步数的量级** + 卡点 + token
