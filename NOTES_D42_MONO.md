# D42：`roundSteps` 单调性 + 无条件闭式上界（`PvsNP/RoundStepsMono.lean`）

绿：`lake env lean PvsNP/RoundStepsMono.lean` EXIT=0。零 sorry/admit；未改任何已存在 `.lean`；
axioms = `[propext, Quot.sound, Classical.choice]`（`#print axioms` 实测）。

## 1. 线性组分（无条件单调）✅
* `addSteps_mono_left` / `addSteps_mono_right`：`addSteps p q = 2*(p+q)+3` → `omega`。
* `roundMoveSteps_mono_left`：`roundMoveSteps m c = 2*(m+c)+4` → `omega`。

## 2. `roundSteps` 单调性：归约到唯一一格 ✅（归约完成，mulSteps 未证）
* `roundSteps a n c = singleSteps a n c + (a*n+c+1+n) + 1`。
* `singleSteps` 里只有 **`MulU.mulSteps a n`** 一个非线性项（其余：`roundMoveSteps`、
  `addSteps`、线性块）。
* `singleSteps_mono` / `roundSteps_mono`：前提 `a ≤ a'` + **`mulSteps a n ≤ mulSteps a' n`**
  ⇒ 结论单调。`Nat.mul_le_mul_right n ha` 把 `a*n ≤ a'*n`（及 `+c` 版）拿到，
  逐段单调拼起来，`omega` 收口。
* ⚠️ **仅剩一格**：`mulSteps` 对首参的单调性。`mulSteps a b` 走 `if a = 0` 分支 +
  `loopChain a b 0 b`（每轮 `roundSteps a b k`，其内 `innerChain` 再套 `a-1` 个
  `innerSteps`，含 `k*a`、`(a-1)`、`a-1-j`、`inTail.length`）。真单调但需对
  `loopChain/innerChain` 做双重归纳（或先给一个单调的粗多项式上界作 majorant），
  D42 时间窗内未做。**D43 只需补这一条引理**，其余已闭合。

## 3. acc 链单调 ✅（`1 ≤ n`）
* `accK_ge`：`a ≤ accK n c K a`。归纳：`accK (k+1) a = accK k (a*n+c)`，
  且 `a ≤ a*n+c ≤ accK k (a*n+c)`。

## 4. 无条件：`K` 拍 ≤ `K × roundSteps(末拍 acc)` ✅
* `iterStepsKP_last_bound`：`iterStepsKP n c K a ≤ K * roundSteps (accK n c K a) n c`，
  只依赖 `hmono : ∀ x y, x ≤ y → roundSteps x n c ≤ roundSteps y n c`。
  归纳时用 `accK (k+1) a = accK k (a*n+c)`（rfl）+ `accK_ge` 保证
  `a ≤ accK (k+1) a`，最后一拍也套上同一个常数；收口 `calc ... = (k+1)*R`（`ring`）。

## 5. 无条件闭式 ✅（mod 单调性一格）
* `iterStepsKP_closed_form`：`iterStepsKP n c K a ≤ K * roundSteps ((a+c)*(n+1)^K) n c`。
  `iterStepsKP_last_bound` + `InitBridgeWire.accK_le`（`accK K a ≤ (a+c)*(n+1)^K`）
  + `hmono` 把 `routeSteps` 换成上界值 + `Nat.mul_le_mul_left K`。
* `wholeRun_closed_form`：同一闭式的整趟口径（`wholeRun` 步账）。

## 6. 相六（未做）
* `singleδ5`（并掉翻转 `unparkTM` + 成戳 `stampTM`）需要**改 `singleTM4` 的停机边**
  （`69+c+n → 70+c+n` → 相六入口），属改机器 → 违反「不改已存在 `.lean`」，
  且时间窗内无余量。仍留 D43：新建 `singleTM5`（δ 除停机边全同 `singleTM4`）在**新文件**里
  定义，再证 `singleTM5.run = stamp.run ∘ unpark.run ∘ singleTM4.run` 的端点等式。

## 剩余（精确）
1. `mulSteps_mono_left : a ≤ a' → mulSteps a b ≤ mulSteps a' b`（唯一硬格；可先立
   单调 majorant `MB a b` 再证 `mulSteps ≤ MB`）。
2. 相六 `singleTM5`（新机、新文件）与端点等式。
3. 系数路线搬运机（D22 遗留）。
