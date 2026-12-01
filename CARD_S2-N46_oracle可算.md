# CARD_S2-N46 —— 从插件公式到 oracle 实现：`2^m` 项的显式求值函数

日期：2026-12-01 12:40
前置（都已提交）：
- `PvsNP/AlgExtFormula.lean`（`a287ccf`）：**`extPoly_eval_sum`**、**`sum_terms_count`**
- `PvsNP/AlgOracleBit.lean`（`204fef2`）：`extPoly` / `encQuery` / `decQuery` / **`algOracleBit`**

---

## 0. 要什么

`extPoly_eval_sum` 说了「扩展值 = 立方体上 `2^m` 项的和」，但那还是**多項式**的语言。
`algOracleBit` 里用的是 `MvPolynomial.eval x (extPoly f)` —— 一个多項式求值。

**这张卡把两者接上**：写一个纯函数的求和式 `cubeSum`，证明它等于多项式求值，
于是「oracle 回答的那一位」= **枚举 `2^m` 个立方体点算出来的一个数**。
这是「代数 oracle 不是魔法」这件事的最终落点（函数层面，不上机器）。

**只新建 `PvsNP/AlgOracleCompute.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgOracleCompute.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 350 行。**别整文件回读，只看错误行。**

## 2. 要交的三块

### §1 纯函数求值（**核心 1**）

```lean
/-- 按定义数出来的扩展值：遍历立方体 `{0,1}^m`，每点权重 `∏ i, (y i ? x i : 1 - x i)`。 -/
def cubeSum {p : ℕ} [Fact p.Prime] {m : ℕ} (f : (Fin m → Bool) → Bool) (x : Fin m → ZMod p) :
    ZMod p :=
  ∑ y : Fin m → Bool, (if f y then (1 : ZMod p) else 0) * ∏ i, (if y i then x i else 1 - x i)

/-- 它就是插件公式的右边。 -/
theorem cubeSum_eq_eval {p : ℕ} [Fact p.Prime] {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x : Fin m → ZMod p) :
    cubeSum f x = MvPolynomial.eval x (extPoly (ZMod p) f)
```

（`cubeSum` 写成 `def` 还是 `noncomputable def` 看你需不需要；`Finset.sum` over `Fintype` 是可计算的。）

### §2 oracle 的那一位就是它（**核心 2**）

```lean
/-- 位编码 oracle 在 `(x, j)` 处的回答 = `cubeSum` 那个数的第 `j` 位。 -/
theorem algOracleBit_eq_cubeSum {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) (x : Fin m → ZMod p) (j : ℕ) :
    algOracleBit p nbits m f (encQuery p nbits m x j) = (cubeSum f x).val.testBit j
```

### §3 代价登记（**必交**）

```lean
/-- 一次回答要遍历 `2^m` 个点，每点 `m` 次乘法：`m · 2^m` 的工作量下界（记账用，不是复杂度定理）。 -/
theorem cubeSum_cost (m : ℕ) : m * 2 ^ m ≤ (2 ^ m) * (m + 1)
```

外加 Lean 注释写清：
「`2^m` 项 ⇒ `m = O(log n)` 时 oracle 是多项式时间可算的；`m` 一大就不是。
这是 AW 里『低次扩展必须在小维数上』的记账层，**不构成任何复杂度结论**。」

## 3. 做不到怎么办

- §2 若 `algOracleBit` 的 `decQuery`/`encQuery` 往返引理要求额外前提（如 `0 < m`），照实加进签名并点名
- §1/§3 不许省；如果 §2 卡住，就把 §1 单独交并在汇报里说明卡在哪

## 4. 明确不做

1. 不改任何已存在文件
2. 不造机器（TM 层面仿真 oracle 是另一个阶段，几百行的活）
3. 不碰屏障、不碰 `P`/`NP` 定义

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§2 交没交（没交说清卡在哪）** + token
