# CARD S2-N113 · 代数 oracle 求值的 PSPACE 片段（枚举 2^m 点）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`1393bb0`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景

`ALGEBRAIZATION.md` 缺口 ① 说：要证代数化屏障，需要「一台代数 oracle 求值落在 PSPACE 的机器」，
实测 2600–3800 行。整台太重，本卡只做**它的数学心脏**：

`algOracleBit p nbits m f (encQuery p nbits m x j)` 的那一位，等于
**枚举 `y ∈ {0,1}^m` 个点、按插值公式（`extPoly_eval_sum`）加出 `2^m` 项**。
这件事的**空间**只要 `O(m + log p)`（一个计数器 + 一个累加器），时间是 `2^m · poly`。
也就是说：**求值是「空间小、时间指数」**——这正是 ALGEBRAIZATION.md 里说的「`2^m` 仍指数」，也是为什么它进不了 PSPACE 的**时间**账、但**空间**账是干净的。

必读（只读，不改）：
- `PvsNP/AlgExtFormula.lean`：`extPoly_eval_sum`、`sum_terms_count`
- `PvsNP/AlgOracleCompute.lean`：`cubeSum_eq_eval`、`algOracleBit_eq_cubeSum`
- `PvsNP/AlgOracleBit.lean`：`algOracleBit`、`encQuery`、`decQuery`、`encQuery_bit_cost`
- `PvsNP/AlgDegree.lean`：`totalDegree_mulExt_le`、`mulExt_coeff_int`

## 2. 任务：新建 `PvsNP/AlgOracleSpace.lean`（300–500 行）

### ① 枚举器的纯函数版（必须先做，最稳）
```lean
-- 按二进制计数器枚举 {0,1}^m 的全部点，逐个喂给插值项
def enumPoints (m : ℕ) : List (Fin m → Bool) := …      -- 长度 2^m，无重复，覆盖全部
theorem enumPoints_length (m : ℕ) : (enumPoints m).length = 2 ^ m
theorem enumPoints_nodup (m : ℕ) : (enumPoints m).Nodup
theorem enumPoints_complete (m : ℕ) (x : Fin m → Bool) : x ∈ enumPoints m
```

### ② 求值 = 一次折叠（把 `cubeSum` 变成可执行循环）
```lean
def foldSum (m : ℕ) (f : (Fin m → Bool) → Bool) (x : Fin m → Bool) : ℤ :=
  (enumPoints m).foldl (fun acc y => acc + term f x y) 0

theorem foldSum_eq_cubeSum (m : ℕ) (f …) (x …) : foldSum m f x = cubeSum …   -- 接回已有定理
```
`term` 按 `extPoly_eval_sum` 的公式定义（`f y * ∏ i, (if y i then x i else 1 - x i)`，系数环按 `ZMod p` 或 `ℤ`，以能证通为准）。

### ③ 空间账（这是本卡的核心结论）
给一个精确的**计数器状态空间**定义并证界：
```lean
def enumSpace (m p : ℕ) : ℕ := …      -- 计数器 m 位 + 累加器 (log2 p) 位 + 常数
theorem enumSpace_le (m p : ℕ) : enumSpace m p ≤ 2 * m + Nat.log2 p + 8
theorem enumSpace_poly_in_m (m p : ℕ) (hp : p ≤ 2 ^ m) : enumSpace m p ≤ 4 * (m + 1)
```
说明：**空间是 `O(m)`，时间是 `2^m`**。这两句分开写，不要合成「多项式」。

### ④ 诚实登记（不许假装）
在文件头写清楚：
- 这**不是**那台 2600–3800 行的机器，只交了它的数学心脏（枚举 + 折叠 + 空间账）
- 「求值落在 PSPACE」还差「把 `foldSum` 实现成一台 `SpaceDecider`」，本文件不声称做到
- 如果 `AlgOracleCompute` 已有等价定理，就用 `example` 对齐，不要重造

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/AlgOracleSpace.lean`；不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/AlgOracleSpace.lean`
- 不许 `lake build` / 全库 / `gate.sh`

## 4. 形状别信我（今天第 13 次）

边界逐条验：`m = 0`（只有一个点，空积 = 1）、`p = 2`（`ZMod 2` 上 `1 - x i` 的写法）、`x` 全 0 / 全 1。
`2 ^ m` 在 `m` 大时不能真算——`enumPoints` 必须是**惰性构造**还是**长度证明先行**，你先在 `/tmp` 试清楚再写正文。

## 5. 汇报格式

1. commit + 行数
2. ① 三条枚举定理签名
3. ② `foldSum_eq_cubeSum`（或实际接法）
4. ③ `enumSpace` 精确式子 + 两条界
5. lean 退出码 + 三个边界自检
6. 一句话：空间账是「真证出来了」还是「只证到界」
