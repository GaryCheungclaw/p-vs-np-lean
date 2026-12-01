# CARD_S2-N34 —— 把 `hK` 这条算术缺口证掉

日期：2026-12-01 11:18
前置：
- `PvsNP/BridgeAssembly.lean`（`c4f57a6`）：`polyTimeBridge_of_steps` 里那条具名假设 `hK`
- `PvsNP/SizeArith.lean`（`9ec8768`）：`le_two_pow` / `poly_le_two_pow` / `pow_le_two_pow_mul`
- 仓库里关于多项式求值上界的东西：`grep -rn "eval_le_pow_add\|Polynomial" PvsNP/ | head`

---

## 0. 目标（一句话）

`BridgeAssembly` 里还剩一条纯算术假设没证：

```lean
hK : ∀ m, 20000 * (((p.eval (2^m) + 1) * (k + 1) * (m + 1)) ^ 5) * (p.eval (2^m) + 1) ≤ (2^m)^K + K
```

要交的是：**这个 `K` 存在，而且能显式给出来**（作为 `p` 的系数/次数与常数 `k` 的函数）。

**只新建 `PvsNP/PolyGrowth.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/PolyGrowth.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 500 行。**别整文件回读，只看错误行。**

## 2. 路线（照这个走，别硬碰 `nlinarith` 大爆炸）

### §1 多项式求值上界

先 `grep` 仓库里有没有现成的（`eval_le_pow_add` 之类）。有就直接用；没有就自己证一条够用的：

```lean
/-- 次数 `d`、系数都 `≤ C` 的多项式，在 `N ≥ 1` 上 `p.eval N ≤ (d+1) * C * N^d`。 -/
theorem eval_le_of_coeff_le (p : ℕ[X]) (C d : ℕ)
    (hdeg : p.natDegree ≤ d) (hcoeff : ∀ i, p.coeff i ≤ C) (N : ℕ) (hN : 1 ≤ N) :
    p.eval N ≤ (d + 1) * C * N ^ d
```

（`natDegree` / `coeff` / `eval` 的 API 在 `Mathlib` 里都有；用 `Finset.sum` 界 + `pow_le_pow_left`。）

结论形状只要够用：

```lean
theorem eval_two_pow_le (p : ℕ[X]) :
    ∃ C d : ℕ, ∀ m, 1 ≤ m → p.eval (2 ^ m) ≤ C * (2 ^ m) ^ d
```

### §2 五次幂与 `(2^m)` 合并

```lean
/-- 核心合并：`((p(2^m)+1)(k+1)(m+1))^5 · (p(2^m)+1) ≤ 2^(K·m)`，给出显式 `K`。 -/
theorem size_bound_to_pow (p : ℕ[X]) (k : ℕ) :
    ∃ K : ℕ, ∀ m, 1 ≤ m →
      20000 * (((p.eval (2 ^ m) + 1) * (k + 1) * (m + 1)) ^ 5) * (p.eval (2 ^ m) + 1)
        ≤ (2 ^ m) ^ K + K
```

**`K` 的取法建议**：`K := 6*d + 20`（具体数字你用 §1 的 `C, d` 算出来，`C` 也折进指数：
`C ≤ 2^(log₂C)`，用 `Nat.log2` 或直接 `C ≤ 2^C`）。关键工具：
- `le_two_pow`：`m ≤ 2^m`
- `pow_le_two_pow_mul`：`a^k ≤ 2^(k*a)` 型
- `Nat.pow_le_pow_left` / `Nat.mul_le_mul` 单调性

### §3 `m = 0` 分支

`m = 0` 时 `(2^0)^K + K = 1 + K`，而左边是 `20000·((p(1)+1)(k+1)·1)^5·(p(1)+1)`，
**取 `K` 足够大就能压住**（左边对 `p, k` 是常数）。所以最终陈述写成：

```lean
theorem hK_holds (p : ℕ[X]) (k : ℕ) :
    ∃ K : ℕ, ∀ m,
      20000 * (((p.eval (2 ^ m) + 1) * (k + 1) * (m + 1)) ^ 5) * (p.eval (2 ^ m) + 1)
        ≤ (2 ^ m) ^ K + K
```

**注意**：`K` 要同时压住 `m = 0` 和 `m ≥ 1`，所以 `K ≥ 左边在 m=0 的值`；把它直接塞进 `K` 的
定义里（`K = max (6d+20) (左边在 0 的值)`），这样 `m = 0` 分支 `omega` 就能收。

## 3. 做不到怎么办

如果 `Polynomial` 的 API 在本地 `Mathlib` 版本上不好用，允许**换口径**：
把 `p.eval (2^m)` 换成「存在 `C d`，`p.eval N ≤ C·N^d`」作为**假设参数**，
只证 §2 的合并（这是真正难的算术）。降级必须点名。

## 4. 明确不做

1. 不改 `BridgeAssembly.lean`
2. 不碰停机 / 层电路 / 屏障

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`K` 的显式公式抄一遍** + 哪块降级 + token
