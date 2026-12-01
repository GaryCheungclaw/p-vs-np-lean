# CARD_S2-N92 —— `certPeak` 能不能吃下 `log|Γ|` 因子（决定整条路可行不）

日期：2026-12-01 19:00
前置：
- `PvsNP/SymEncoding.lean`（`17c761b`）：代价 `Θ(space · swidth²)`，`swidth = ⌈log₂|Γ|⌉`
- `PvsNP/SliceGapCert.lean`：`certPeak q K n = (b+1) + (u+1) + W + 8(W+1)²`、`certPeak_le_pow`
- `PvsNP/InterpFull.lean`：`interpBudget = 2L + width + 9`

---

## 0. 这条卡为什么最重要

解释器的空间从 `space` 变成 `space · swidth`（符号编码膨张）。
而 `certPeak_le_pow` 说的是：**峰值空间被单一指数 `n^D + D` 压住，`D` 只依赖 `q` 与 `K`。**

问题：**`swidth` 依赖 `|Γ|`，`|Γ|` 依赖机器 `M`，而 `M` 是量词里的变量。**

- 若 `D` 因此变成 `D(M)`（依赖机器）→ `certPeak` 那套「统一指数」就失效
- 若 `D` 仍是常数 → 一切照旧，只是常数变大

**本卡就是把这件事查清楚。答案两种都能交，但要机检。**

## 1. 交付

新建 `PvsNP/PeakVsAlphabet.lean`：

### §1 先立事实

```lean
/-- 符号编码后带子长的精确膨张比。 -/
theorem cells_scaled (swidth : ℕ) (w : List ℕ) :
    (SymEncoding.tapeToBits swidth w).length = w.length * swidth
```

（`SymEncoding.cells_blowup` 已有，引用即可；如果没有就补。）

### §2 关键问题

```lean
/-- `D` 是否可取自 `q, K` 而不含 `|Γ|`。 -/
theorem peak_exponent_indep_of_alphabet :
    ∃ D : ℕ, ∀ (M : MachineCode) (n : ℕ), … ≤ n^D + D
```

**能证就证。证不出来就证反方向，见下。**

### §3 如果证不出来，证这个

```lean
/-- 反方向：若要求统一 `D`，则 `D` 必须 `≥` 某个含 `log|Γ|` 的量。 -/
theorem peak_exponent_must_depend :
    ¬ ∃ D : ℕ, ∀ (M : MachineCode), …
```

**这一条同样是成果**，它说明「统一指数」在单带编码下不成立，
那么 `SliceGapFor` 的条件就得改成「对每个 `M` 各自一个 `D`」，那是个**不同的定理**，得重新看它够不够用。

## 2. 卡上限制

**不许改 `SliceGapCert.lean`**。只新建文件、只引用。
`certPeak_le_pow` 是真的就引用它，不要重证。

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/PeakVsAlphabet.lean`
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/PeakVsAlphabet.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. 预算 ≤ 250 行。别整文件回读，只看错误行
7. **时间纪律**：先写 §1 就编译；单次 lean 超 3 分钟没动静换小引理；交半成品 + 卡点算成功

## 4. 汇报

行数 + commit + §1 §2 §3 各做没做 + 定理名/行号/陈述 + `#print axioms` +
**一句话：`D` 能不能不含 `|Γ|`** + 卡点 + token
