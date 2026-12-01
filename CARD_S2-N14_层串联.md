# CARD_S2-N14 —— 层串联：整行电路 + T 层叠起来

日期：2026-12-01 10:00
前置：`PvsNP/CircuitOneHot.lean`（`579f8fc`）、`PvsNP/CircuitSim.lean`（`0cbb4cd`）、`PvsNP/TapeWindow.lean`（`f132490`）

---

## 0. 硬规则

1. 只新建 `PvsNP/CircuitLayer.lean`，**不改任何已存在文件**。
2. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CircuitLayer.lean`。
   import 上游前先按需编 olean（**只准 `-o`**，一次一行）：
   ```
   lake env lean -o .lake/build/lib/lean/PvsNP/CircuitSim.olean PvsNP/CircuitSim.lean
   lake env lean -o .lake/build/lib/lean/PvsNP/CircuitOneHot.olean PvsNP/CircuitOneHot.lean
   lake env lean -o .lake/build/lib/lean/PvsNP/TapeWindow.olean PvsNP/TapeWindow.lean
   ```
   **禁止 `lake build` / `tools/gate.sh` / 全库。**
4. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
5. `git add` 只加新文件。预算 ≤ 800 行。

## 1. 问题在哪

`Circuit` 只有**一个**输出位。所以「算出一整行」不能是一个 `Circuit`，必须是一族：每个输出位一个电路。
把它们打包、再把「上一层的输出」接进「下一层的输入」——这就是本卡。

## 2. 要交的东西

```lean
/-- 一整行的电路：状态段 `k` 位、格子段 `(2T+1)(m+1)` 位、头位置段 `2T+1` 位，各给一个电路。 -/
structure RowCirc (T k m : ℕ) where
  st   : Fin k → Circuit (RowW T k m)
  cell : Fin (2 * T + 1) → Fin (m + 1) → Circuit (RowW T k m)
  head : Fin (2 * T + 1) → Circuit (RowW T k m)

/-- 总规模 = 各份之和。 -/
def RowCirc.size (R : RowCirc T k m) : ℕ

/-- 求值：把 `RowW` 位输入喂进去，得到 `RowW` 位输出。 -/
def RowCirc.eval (R : RowCirc T k m) (x : Fin (RowW T k m) → Bool) : Fin (RowW T k m) → Bool
-- 定义上就是：把每个输出位的电路在 `x` 上求值，再按 `cellAt/stateAt/headAt` 的位区摆回去。
```

### §1 单步 → `RowCirc`

```lean
/-- 由 `CircuitOneHot` 的三族位函数拼成整行电路。 -/
noncomputable def stepRowCirc (T k m : ℕ) (M : TM (Fin k) (Fin m)) : RowCirc T k m

theorem stepRowCirc_size_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    (stepRowCirc T k m M).size ≤ 200 * (T + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)
-- 常数随便，关键是 T 一次方、k/m 多项式
```

### §2 复合（**核心**）

```lean
/-- 把 `R₂` 的输入位换成 `R₁` 算出来的位。 -/
def RowCirc.comp (R₂ R₁ : RowCirc T k m) : RowCirc T k m

theorem eval_comp (R₂ R₁ : RowCirc T k m) (x : Fin (RowW T k m) → Bool) :
    (R₂.comp R₁).eval x = R₂.eval (R₁.eval x)

theorem size_comp_le (R₂ R₁ : RowCirc T k m) :
    (R₂.comp R₁).size ≤ R₂.size * R₁.size
-- 用 `Circuit.subst`（在 `CircuitSim.lean` 里已有）及其 size 引理；
-- 若拿不到 `R₂.size * R₁.size` 这么紧，退成 `R₂.size * (R₁.size + 1)` 也行，**但必须是乘积，不许是指数**。
```

### §3 `T` 层叠加

```lean
/-- `n` 层：`step` 的 `n` 次迭代（`n = 0` 时是恒等行电路）。 -/
noncomputable def RowCirc.iterate (R : RowCirc T k m) : ℕ → RowCirc T k m

theorem eval_iterate (R : RowCirc T k m) (n : ℕ) (x : Fin (RowW T k m) → Bool) :
    (R.iterate n).eval x = R.eval^[n] x

/-- **规模界：`T` 层 ≤ `T * S`（S = 单层规模）。** 这是整座桥的规模记账核心。 -/
theorem size_iterate_le (R : RowCirc T k m) (n : ℕ) :
    (R.iterate n).size ≤ n * R.size + 1
```

### §4（有余力）与 `TapeWindow` 对接

```lean
/-- 窗口够大 ⇒ `T` 层的语义就是真机 `T` 步。 -/
theorem layer_semantics (M : TM (Fin k) (Fin m)) (T : ℕ) ... : ...
```

---

## 3. 明确不做

1. 不做 `Cfg` ↔ 位串的编解码（下一张卡）
2. 不定 `P` / `PPoly`，不改 `NaturalBarrier` / `NaturalNoGo`
3. 不改 `Circuit` 的定义（**就接受它单输出**，用 `RowCirc` 打包）

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 + 哪条没做完和缺什么 + token
