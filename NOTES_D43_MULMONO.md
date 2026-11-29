# D43：`MulU.mulSteps` 对首参单调 + 无条件闭式（`PvsNP/MulStepsMono.lean`）

绿：`lake env lean PvsNP/MulStepsMono.lean` **EXIT=0**。零 sorry/admit；未改任何已存在 `.lean`；
axioms 实测：`mulSteps_mono_left` = `[propext, Quot.sound]`（连 `Classical.choice` 都不用），
`iterStepsKP_closed_form'` = `[propext, Quot.sound, Classical.choice]`。

## 0. 破循环的关键观察（D42 没看到）

D42 的边是 `roundSteps_mono ⟸ mulSteps_mono`，看起来循环。其实**不是**：
`IterPhysical.roundSteps` 里的 `mulSteps` 来自 `singleSteps`，而 **`MulU.roundSteps`
里没有 `mulSteps`**——它是 `preSteps + innerChain + resetSteps`，全由 `k*a`、`b-k-1`、
`a-1-j-1` 这类**线性原子**和 `Nat` 加法组成。所以 `MulU` 这一侧的单调性可以
**自底向上**直接证，不需要任何循环论证，也不需要 majorant。

## 1. 显式等式（全 `omega` + `List.length` 展开，4 条）✅
* `preTail_len  ： (preTail a b k).length = k*a + b + a`（需 `1≤a`、`k+1≤b`）
* `preSteps_eq  ： preSteps a b k = 2*(k*a) + (b-k-1) + b + a + 5`
* `innerSteps_eq： innerSteps a b k j = 2*(k*a) + 2*j + 2*b + 2*a + 7`（需 `j+2≤a`、`k+1≤b`）
* `resetSteps_eq： resetSteps a k = 3*(a-1) + k + 6`（需 `1≤a`）
* `zeroBSteps_eq： zeroBSteps a = 2*a + 3`（需 `1≤a`；`a=0` 时 `(0-1)+1=1≠0`，所以这条假设**必要**）

坑：`Nat` 的 `(a-1)+1 = a`、`(b-k-1)+(k+1) = b` 都要 `≥` 前提，`omega` 不会自己造；
缺了它只报「could not prove」/「no usable constraints」，别怀疑陈述本身。

## 2. 逐段单调（对首参）✅
* `preSteps_mono` / `innerSteps_mono` / `resetSteps_mono`：`Nat.mul_le_mul_left k h` 拿
  `k*a ≤ k*a'`，其余项同形，`omega`。
* `innerChain_mono`：对计数 `n` 归纳（前提 `n+1 ≤ a`），步进用 `innerSteps_mono`。
* **`innerChain_le_add` / `innerChain_le`**：`innerChain` 对计数本身也单调（纯 `ℕ` 和）。
  这条是必须的——`roundSteps` 里的计数是 `a-1`，换到 `a'` 侧要 `a'-1`，
  而 `innerChain_mono` 只给同计数。
* **`roundSteps_mono_mul`**：`MulU.roundSteps` 三段相加（`1≤a`、`k+1≤b`）。
* **`loopChain_mono`**：对轮数归纳，第 `i` 轮用 `roundSteps_mono_mul`。
* `finSteps_mono`：直接接已有 `MulU.finSteps_eq = 2ab+2a+2b+4`，`Nat.mul_le_mul_right b h`。

## 3. `mulSteps` 三分支显式形 ✅
* `mulSteps_zero_b b : mulSteps 0 b = b + 2`
* `mulSteps_zero_a a (1≤a) : mulSteps a 0 = 3*a + 5`
* `mulSteps_gen a b (1≤a) (1≤b) : mulSteps a b = (a+2) + (loopChain a b 0 b + finSteps a b)`

## 4. 主定理 ✅
* **`mulSteps_mono_left : a ≤ a' → MulU.mulSteps a b ≤ MulU.mulSteps a' b`**
  三分支：(a=0 且 a'=0 / a=0<b 或 a=0,b=0 的跨支 / a≥1 时 b=0 或一般)。
  跨支 `a=0 → a'≥1` 只要 `b+2 ≤ finSteps a' b`（`=2a'b+2a'+2b+4`），`omega`。

## 5. 回填：无条件（去假设）✅
* `roundSteps_mono_uncond {x y n c} (x ≤ y) : IterPhysical.roundSteps x n c ≤ ... y ...`
  = `RoundStepsMono.roundSteps_mono h (mulSteps_mono_left h)`。
* **`iterStepsKP_closed_form' n c K a (1≤n)`**：
  `iterStepsKP n c K a ≤ K * roundSteps ((a+c)*(n+1)^K) n c` —— **无任何单调性假设**。
  直接传 `fun x y h => roundSteps_mono_uncond h` 进 D42 的 `iterStepsKP_closed_form`。
* `wholeRun_closed_form'`：同式别名。

即：D42 的「唯一硬格」已补，`iterStepsKP` 的物理步数无条件闭式成立。

## 剩余（精确）
1. 相六 `singleTM5` 端点等式（须**新文件**定义 δ 不同于 `singleTM4` 的新机 + 证
   `singleTM5.run = stamp.run ∘ unpark.run ∘ singleTM4.run`）——本轮 40min 窗口没做。
2. 系数路线搬运机（D22 遗留）。
3. 可选加固：`preSteps_eq`/`innerSteps_eq` 目前依赖 `k+1≤b`（`1≤a`）；若能以
   `(b-k-1)` 形式保留在原式里即可去假设，但不是当前任何下游所需。

## 6. 附赠
* `singleSteps_mono_uncond {x y n c} (x ≤ y)`：`IterPhysical.singleSteps` 对首参**无条件**单调
  （= `RoundStepsMono.singleSteps_mono h (mulSteps_mono_left h)`）。
