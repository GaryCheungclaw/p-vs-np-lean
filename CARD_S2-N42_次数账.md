# CARD_S2-N42 —— 次数的账：`extPoly` 到底多「低次」（+ 二次不唯一反例）

日期：2026-12-01 12:30
前置：`PvsNP/AlgModel.lean`（`db04d95`）：`cubePt` / `Multilinear` / `mulExt` / `mulExt_eval` / `multilinear_unique`

---

## 0. 为什么单独一张卡

Aaronson–Wigderson 整个论证靠一句话：**低次扩展的次数是 `≤ 1`（每个变量）**。
今天 `Multilinear` 只是「定义」，**次数的账还没算过**。这张卡把账算清楚，并且诚实标出「为什么必须是 1，2 就不行」。

和 `S2-N41`（把零件焊进 `P^A`/`NP^A`）**完全独立**，只共用 `AlgModel`，可以并行。

**只新建 `PvsNP/AlgDegree.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgDegree.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 450 行。**别整文件回读，只看错误行。**

## 2. 要交的四块

### §1 逐变量次数（直接由多线性可得）

```lean
theorem mulExt_degreeOf_le_one {R} [CommRing R] {m} (f : (Fin m → Bool) → R) (i : Fin m) :
    (mulExt f).degreeOf i ≤ 1
theorem mulExt_mem_support_squarefree … -- 每条单项式每个变量次数 ≤ 1
```

### §2 总次数 ≤ `m`（**这条要算真账**）

```lean
/-- 多线性多项式的总次数不超过变量个数。 -/
theorem totalDegree_mulExt_le {R} [CommRing R] {m} (f : (Fin m → Bool) → R) :
    (mulExt f).totalDegree ≤ m
```

（`MvPolynomial.totalDegree` 的 API 先 grep；如果它对 `∑` 不好用，改用
`∀ s ∈ support, s.degree ≤ m` 或 `∑ i, s i ≤ m` 的口径，并在汇报里点名。）

### §3 系数是整数（**可计算性的前提**）

```lean
/-- 立方体上的值取自 `{0,1}` 时，多线性扩展的系数都是整数（`±整数`），没有分母。 -/
theorem mulExt_coeff_int …
-- 口径自定：写成 ℤ 上展开后 map 到 R，或者直接证 `∃ c : ℤ, …`
```

这条的意义：**`extPoly` 在 `ZMod p` 上算得出来**（没有除法），是 N40 那条位编码 oracle 能落地的前提。
如果你发现这条在现有 API 下要写很多，**允许只证 `m ≤ 2` 并点名**，但要说清一般情形缺什么。

### §4 反例：次数 `≤ 2` 时唯一性失效（**必交**）

```lean
/-- 把「多线性」放宽到「每变量次数 ≤ 2」，唯一性立刻失效：
    `X` 和 `X²` 在 `{0,1}` 上一致，但 `p ≠ q`，而两者次数都 ≤ 2。 -/
theorem not_unique_degree_two :
    ∃ p q : MvPolynomial (Fin 1) (ZMod 3),
      (∀ i, p.degreeOf i ≤ 2) ∧ (∀ i, q.degreeOf i ≤ 2) ∧
      (∀ x : Fin 1 → Bool, eval (cubePt x) p = eval (cubePt x) q) ∧ p ≠ q
```

**这条是这张卡的价值所在**：它用一条机器可检验的反例说明
「为什么 AW 用 `≤ 1`（多线性）而不是 `≤ 2`」——次数一放宽，表示就不唯一，扩展就失去定义性。

⚠️ 这条和 `AlgModel.uniqueness_fails_without_multilinear` 的差别：
那条只说「去掉多线性就不唯一」，**这条说的是「放宽到二次也不行」**，是更强的否定。
不许直接引用前面那条了事，要真的把 `degreeOf ≤ 2` 两个前提写进去。

## 3. 做不到怎么办

- §2/§3 的 API 太硬就降级到 `m ≤ 2`，但必须点名缺口
- §1、§4 不许降级

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§2/§3 是完整 `m` 还是 `m ≤ 2`** + **§4 的 `p`、`q` 怎么取、怎么区分** + token
