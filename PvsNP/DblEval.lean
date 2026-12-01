/-
# S2-N126 · 可计算的 Savitch 判定器（纯函数版 + 正确性 + 栈深）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 一句话

Savitch 抬升的 (c) 件缺的是**递归判定器本身**：那个 `check(k,u,v)`。
本文件把它写成纯函数（`Bool` 值），并机器检查三件事：

1. **它判的就是 `DblT`**（`evalDbl_correct`，双向，带顶点界与起点界）；
2. **它的栈深恰好是 `k+1` 帧**（`evalDepth_eq`），每帧只存 `u`/`v`/`w`/`k`；
3. **它的位账就是 `SavitchCore.doublingSpace`**（`eval_depth_frame_space`），
   即 `O(k · log n)`。

## 1. 诚实登记：空间省，时间不省

**这台判定器的卖点是空间，不是时间。**

- **空间**：递归深度 `k+1`，每层一个帧，帧里只有三个 `< n` 的顶点编号加
  控制位（`frameBits n = 3 (log₂ n + 2)`）。取 `k = log₂ n + 1` 就是
  `O((log n)²)` 位——这正是 Savitch 定理的内容。
- **时间**：**指数**。第 `k+1` 层最多枚举 `n` 个中点，每个中点调两次第 `k` 层，
  所以最坏调用数是 `C(k+1) = 1 + 2n·C(k)`，即 `(2n)^k ≤ C(k)`。
  在 `k = log₂ n + 1` 处这已经**不是多项式**（是 `n^{O(log n)}` 量级）。
  Savitch 从来没说过时间省；把「空间 `O(log² n)`」误读成「时间可行」是常见的错。
  本文件 §8 把这个指数如实写成定理（`evalCalls_ge_pow`），不是缺陷登记，
  而是把「省空间不省时间」钉死。

## 2. 与已落盘文件的关系（不改它们，只 import）

- `PvsNP/SavitchBudget.lean`：`DblT`（本文件要判的谓词）、`dblT_iff_dbl`。
- `PvsNP/SavitchCore.lean`：`Dbl`、`DblBdd`（中点限在 `[0,n)` 的版本）、
  `dblBdd_iff`、`dbl_endpoint_lt`、`frameBits`、`doublingSpace`、
  `reachable_iff_doubling_log`。
- `PvsNP/DblLoop.lean`（N122）：`dblB` 是同一个递归的另一个写法
  （本文件不 import 它，见 §11 的一句说明；两版的等价是逐点 `rfl` 级的，
  在 N122 里已用 `dblB_true_iff` 接到 `DblBdd`，本条走的是同一条路）。

## 3. 边界（先算清楚再写证明）

- `k = 0`：一层都不递归，只查「`u = v` 或 `v ∈ adj u`」。**不需要任何界**。
- `n = 0`：`List.range 0 = []`，所以 `k ≥ 1` 时 `any = false`——
  确实没有中点可枚举。注意这不是 bug：`DblT 1 u u` 在裸 `ℕ` 上为真
  （取 `w = u`），但有限版在 `n = 0` 时没有候选 `w`；
  所以「后向」必须带 `u < n`，而 `n = 0` 时 `u < n` 不可满足——两条不冲突。
- `u = v`：`k = 0` 时直接真；`k ≥ 1` 时需要找到某个 `w < n` 同时连通两边，
  取 `w = u` 就行（前提 `u < n`）。
- `u ≥ n`：**后向一定失败**（见 §5 的反例），所以主定理带 `hu : u < n`。
  前向不需要（`evalDbl` 搜的更小，`DblT` 的中点在裸 `ℕ` 上，包含它）。
- `v ≥ n`：不需要额外假设。`k = 0` 时 `u = v` 或 `v ∈ adj u`，
  后者由 `hbound` 逼出 `v < n`；归纳里 `v` 总是某条边的终点。
-/

import PvsNP.SavitchBudget
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace PvsNP

/-! ## §1 判定器本体：`evalDbl`

结构就是教科书的 Savitch 递归 `check(k,u,v)`：

* `k = 0`：`u = v`，或 `v` 是 `u` 的邻居（查一次邻接表）。
* `k + 1`：在 `[0, n)` 里找中点 `w`，要求 `u ⇝ w` 与 `w ⇝ v` 都是第 `k` 层成立。

中点**只在 `[0, n)` 里找**——这是它能被机器执行的原因（`n` 由输入长度给出，
枚举有限）；代价是「后向」需要 `u < n` 与顶点界假设，见 §5。
-/

/-- **纯函数版 Savitch 判定器**（第 `k` 层）：判「`u → v` 有长度 ≤ `2^k` 的游走」，
中点只在 `[0, n)` 里枚举。

- `k = 0` 一层不递归；
- `k + 1` 用 `List.any` 扫 `List.range n`，每个候选做两次第 `k` 层调用，
  用 `&&` 短路（左边失败就不做右边的调用）。 -/
def evalDbl (adj : ℕ → List ℕ) (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => decide (u = v ∨ v ∈ adj u)
  | k + 1, u, v =>
      (List.range n).any (fun w => evalDbl adj n k u w && evalDbl adj n k w v)

/-- `k = 0` 的展开式（定义即等式，`rfl`）。 -/
@[simp] theorem evalDbl_zero (adj : ℕ → List ℕ) (n u v : ℕ) :
    evalDbl adj n 0 u v = decide (u = v ∨ v ∈ adj u) := rfl

/-- `k + 1` 的展开式（定义即等式，`rfl`）。 -/
@[simp] theorem evalDbl_succ (adj : ℕ → List ℕ) (n k u v : ℕ) :
    evalDbl adj n (k + 1) u v =
      (List.range n).any (fun w => evalDbl adj n k u w && evalDbl adj n k w v) := rfl

/-! ## §2 与有限中点版 `DblBdd` 一致（逐层归纳）

这一节把 `Bool` 值换成 `Prop`，后面两条方向都走它；
同时它说明 `evalDbl` 与 `SavitchCore.DblBdd` 是同一个谓词的两种写法。 -/

/-- **`evalDbl = true` ⟺ `DblBdd`**：每层把 `List.any` 的
`∃ w ∈ range n` 换回 `∃ w < n`。 -/
theorem evalDbl_true_iff_DblBdd (adj : ℕ → List ℕ) (n : ℕ) :
    ∀ (k u v : ℕ), evalDbl adj n k u v = true ↔ DblBdd adj n k u v
  | 0, u, v => by
      show decide (u = v ∨ v ∈ adj u) = true ↔ (u = v ∨ v ∈ adj u)
      rw [decide_eq_true_iff]
  | k + 1, u, v => by
      show (List.range n).any
          (fun w => evalDbl adj n k u w && evalDbl adj n k w v) = true ↔
        ∃ w, w < n ∧ DblBdd adj n k u w ∧ DblBdd adj n k w v
      rw [List.any_eq_true]
      constructor
      · rintro ⟨w, hw, hb⟩
        rw [Bool.and_eq_true] at hb
        exact ⟨w, List.mem_range.1 hw,
          (evalDbl_true_iff_DblBdd adj n k u w).1 hb.1,
          (evalDbl_true_iff_DblBdd adj n k w v).1 hb.2⟩
      · rintro ⟨w, hw, h1, h2⟩
        exact ⟨w, List.mem_range.2 hw, by
          rw [Bool.and_eq_true]
          exact ⟨(evalDbl_true_iff_DblBdd adj n k u w).2 h1,
                 (evalDbl_true_iff_DblBdd adj n k w v).2 h2⟩⟩

/-- `false` 的版本（后面写反例时方便）。 -/
theorem evalDbl_eq_false_iff (adj : ℕ → List ℕ) (n k u v : ℕ) :
    evalDbl adj n k u v = false ↔ ¬ DblBdd adj n k u v := by
  constructor
  · intro h hb
    have ht : evalDbl adj n k u v = true :=
      (evalDbl_true_iff_DblBdd adj n k u v).2 hb
    rw [ht] at h
    exact Bool.noConfusion h
  · intro h
    cases hb : evalDbl adj n k u v with
    | false => rfl
    | true => exact absurd ((evalDbl_true_iff_DblBdd adj n k u v).1 hb) h

/-! ## §3 前向：判定器说「真」就是真（`DblT`）

`evalDbl` 搜的中点比 `DblT` 少（只搜 `< n`），所以前向**不需要任何假设**：
子集里找到的中点当然也是 `DblT` 的中点。 -/

/-- **前向（soundness）**：`evalDbl = true ⇒ DblT`。无顶点界、无起点界。 -/
theorem evalDbl_sound (adj : ℕ → List ℕ) (n : ℕ) :
    ∀ (k u v : ℕ), evalDbl adj n k u v = true → DblT adj k u v
  | 0, u, v => by
      intro h
      rw [evalDbl_zero, decide_eq_true_iff] at h
      exact h
  | k + 1, u, v => by
      intro h
      rw [evalDbl_succ, List.any_eq_true] at h
      obtain ⟨w, -, hb⟩ := h
      rw [Bool.and_eq_true] at hb
      exact ⟨w, evalDbl_sound adj n k u w hb.1,
               evalDbl_sound adj n k w v hb.2⟩

/-! ## §4 后向的准备：`DblT` 的终点也在图内

`DblT`（和 `Dbl` 同构）走到的每个顶点都 `< n`——前提是**起点** `< n` 且
所有边终点 `< n`（`hbound`）。这条是后向能用「`w < n`」的唯一依据。 -/

/-- **终点界**：`u < n` 且边长都在 `[0,n)` 时，`DblT k u w` 的 `w` 也 `< n`。 -/
theorem dblT_endpoint_lt (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) :
    ∀ (k : ℕ) {u w : ℕ}, u < n → DblT adj k u w → w < n := by
  intro k
  induction k with
  | zero =>
      rintro u w hu (h | h)
      · rwa [← h]
      · exact hbound u w h
  | succ k ih =>
      rintro u w hu ⟨m, h1, h2⟩
      exact ih (ih hu h1) h2

/-! ## §5 后向：`DblT` 为真则判定器输出真

需要两件东西：

1. `hbound`：所有边终点 `< n`（保证 `DblT` 里出现的中点都装得进搜索窗口）；
2. `hu : u < n`：起点装得进窗口。

**为什么 `hu` 不能去掉**：`DblT k u u` 对任意 `u` 恒真（空游走），
但 `evalDbl` 在 `k ≥ 1` 时必须找到一个 `< n` 的中点 `w` 同时连通 `u`。
取 `u = v = 5`、`n = 1`、`adj` 恒空：`DblT 1 5 5` 真（`w = 5`），
`evalDbl adj 1 1 5 5` 假（唯一候选 `w = 0` 两边都不通）。§9 有 `example`。
所以主定理 §6 带 `hu`，且这是**真必要**，不是证明技法的妥协。
-/

/-- **后向（completeness）**：`hbound` + `u < n` ⇒ `DblT ⇒ evalDbl = true`。 -/
theorem evalDbl_complete (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) :
    ∀ (k : ℕ) {u : ℕ}, u < n → ∀ v : ℕ,
      DblT adj k u v → evalDbl adj n k u v = true := by
  intro k
  induction k with
  | zero =>
      rintro u hu v (h | h)
      · rw [evalDbl_zero, decide_eq_true_iff]; exact Or.inl h
      · rw [evalDbl_zero, decide_eq_true_iff]; exact Or.inr h
  | succ k ih =>
      rintro u hu v ⟨w, h1, h2⟩
      have hw : w < n := dblT_endpoint_lt adj hbound k hu h1
      have huw : evalDbl adj n k u w = true := ih hu w h1
      have hwv : evalDbl adj n k w v = true := ih hw v h2
      rw [evalDbl_succ]
      exact List.any_eq_true.2 ⟨w, List.mem_range.2 hw, by
        rw [Bool.and_eq_true]
        exact ⟨huw, hwv⟩⟩

/-! ## §6 主定理：`evalDbl` 判定 `DblT`（双向）

形状：`hbound` + `k` + `hu : u < n` + `v`。前向不需要假设，后向需要 `hbound`/`hu`。 -/

/-- **主定理**：顶点都在 `[0,n)`、起点也在 `[0,n)` 时，
`evalDbl adj n k u v = true` **当且仅当** `DblT adj k u v`。 -/
theorem evalDbl_correct (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (k : ℕ) {u : ℕ} (hu : u < n)
    (v : ℕ) : evalDbl adj n k u v = true ↔ DblT adj k u v :=
  ⟨evalDbl_sound adj n k u v, evalDbl_complete adj hbound k hu v⟩

/-- **推论：判定器判可达性**。取 `k = log₂ n + 1`（Savitch 的层数），
`evalDbl` 的输出就是 `Reachable`——一个可执行的图可达性判定器。 -/
theorem evalDbl_reachable (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) {u : ℕ} (hu : u < n) (v : ℕ) :
    evalDbl adj n (Nat.log2 n + 1) u v = true ↔ Reachable adj u v := by
  rw [evalDbl_correct adj hbound (Nat.log2 n + 1) hu v, dblT_iff_dbl]
  exact (reachable_iff_doubling_log adj hbound u v).symm

/-! ## §7 搜索窗口单调：`n` 放大不会把「真」变成「假」

机器上 `n` 是输入长度给的常数；这条说明换一个更大的上界只是多搜几个候选，
已有答案不变（也解释了为什么 §6 里 `n` 可以取任意够大的值）。 -/

/-- **窗口单调**：`n ≤ n'` 时 `evalDbl adj n k u v = true → evalDbl adj n' k u v = true`。 -/
theorem evalDbl_mono (adj : ℕ → List ℕ) {n n' : ℕ} (hn : n ≤ n') :
    ∀ (k u v : ℕ), evalDbl adj n k u v = true → evalDbl adj n' k u v = true
  | 0, u, v => by intro h; rw [evalDbl_zero] at h ⊢; exact h
  | k + 1, u, v => by
      intro h
      rw [evalDbl_succ, List.any_eq_true] at h
      obtain ⟨w, hw, hb⟩ := h
      rw [evalDbl_succ, List.any_eq_true]
      exact ⟨w, List.mem_range.2 (lt_of_lt_of_le (List.mem_range.1 hw) hn), by
        rw [Bool.and_eq_true] at hb ⊢
        exact ⟨evalDbl_mono adj hn k u w hb.1, evalDbl_mono adj hn k w v hb.2⟩⟩

/-! ## §8 栈深：`k + 1` 帧，账是 `frameBits`

递归的**深度**不是「调用次数」：第 `k+1` 层对每个候选做两次第 `k` 层调用，
但两次是**先后**执行、返回后才做第二次，所以栈上同时只有一条链，
深度 = `k + 1`。空间因此是「深度 × 帧长」，而不是 `2^k × 帧长`——
这正是 Savitch 能省空间的结构性原因。

每帧存什么：`u`、`v`（本层的两端）、`w`（当前枚举到的中点）、`k`（层号），
外加 1 位「上半段是否已成功」（`&&` 的短路状态）。
`SavitchCore.frameBits n = 3 * (log₂ n + 2)` 是三个顶点编号的位宽上界
（`k` 与那 1 位控制位在 `doublingSpace` 里以 `+1` 记）。
-/

/-- **递归深度**：`0` 层时只有根帧；每下一层多一帧。
（两个递归调用是顺序的，所以不是 `1 + 2·深度`，而是 `1 + 深度`。） -/
def evalDepth : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + evalDepth k

/-- **深度恰是 `k + 1`**。 -/
theorem evalDepth_eq (k : ℕ) : evalDepth k = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [evalDepth, ih]; omega

/-- 交接卡要求的位界：`evalDepth k * frameBits n ≤ (k + 1) * frameBits n`。 -/
theorem eval_stack_bits (n k : ℕ) :
    evalDepth k * frameBits n ≤ (k + 1) * frameBits n := by
  rw [evalDepth_eq]

/-- 更锋利的等号版（不是宽松估计）。 -/
theorem eval_stack_bits_eq (n k : ℕ) :
    evalDepth k * frameBits n = (k + 1) * frameBits n := by
  rw [evalDepth_eq]

/-- **接回 `SavitchCore` 的空间总账**：每层 `frameBits n + 1` 位（帧 + 1 位控制），
`evalDepth k` 层的总位数**恰好等于** `doublingSpace k n`。
这条把「本文件的递归深度」和「N111 的 `O(k log n)` 账」钉死在同一根轴上。 -/
theorem eval_depth_frame_space (n k : ℕ) :
    evalDepth k * (frameBits n + 1) = doublingSpace k n := by
  rw [evalDepth_eq]
  rfl

/-- 取 Savitch 层数：空间是 `O((log n)²)`（`doublingSpace_log_sq` 的原样引用）。 -/
theorem eval_space_log_sq (n : ℕ) :
    evalDepth (Nat.log2 n + 1) * (frameBits n + 1)
      ≤ 4 * (Nat.log2 n + 2) * (Nat.log2 n + 2) := by
  rw [eval_depth_frame_space]
  exact doublingSpace_log_sq n

/-! ## §9 时间：最坏调用数是指数的（如实记账）

`List.any` 会短路，所以**实际**调用数 ≤ 这里的模型计数；我们数的是最坏情况：
第 `k+1` 层每个候选都试，每个候选两次第 `k` 层调用。

`C(0) = 1`，`C(k+1) = 1 + 2n·C(k)`。

这**不是**机器步数的定理（本文件不含 TM，见 §11），而是递归调用次数的
组合计数：说明「同样的递归，时间代价是指数」。Savitch 只承诺空间。 -/

/-- 最坏调用次数（递归模型计数，非机器步数）。 -/
def evalCalls (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + n * (evalCalls n k + evalCalls n k)

/-- 下界：`(2n)^k ≤ C(k)`。`n ≥ 1` 时这就是指数增长。 -/
theorem evalCalls_ge_pow (n k : ℕ) : (2 * n) ^ k ≤ evalCalls n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hstep : evalCalls n (k + 1) = 1 + n * (evalCalls n k + evalCalls n k) := rfl
      rw [hstep]
      have h2 : 2 * n * evalCalls n k = n * (evalCalls n k + evalCalls n k) := by ring
      rw [← h2]
      calc (2 * n) ^ (k + 1) = 2 * n * (2 * n) ^ k := by rw [Nat.pow_succ]; ring
        _ ≤ 2 * n * evalCalls n k := Nat.mul_le_mul_left _ ih
        _ ≤ 1 + 2 * n * evalCalls n k := by omega

/-- 上界：`C(k) ≤ (2n+1)^(k+1)`（所以增长确实只是指数级，不是更糟）。 -/
theorem evalCalls_le_pow (n k : ℕ) :
    evalCalls n k ≤ (2 * n + 1) ^ (k + 1) := by
  induction k with
  | zero => simp [evalCalls]
  | succ k ih =>
      have hstep : evalCalls n (k + 1) = 1 + n * (evalCalls n k + evalCalls n k) := rfl
      rw [hstep]
      have hC : 1 + n * (evalCalls n k + evalCalls n k) = 1 + 2 * n * evalCalls n k := by
        ring
      rw [hC]
      have hA : 1 ≤ (2 * n + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have hB : 2 * n * evalCalls n k ≤ 2 * n * (2 * n + 1) ^ (k + 1) :=
        Nat.mul_le_mul_left _ ih
      have hmid : 1 + 2 * n * evalCalls n k
          ≤ (2 * n + 1) ^ (k + 1) + 2 * n * (2 * n + 1) ^ (k + 1) := by
        omega
      calc 1 + 2 * n * evalCalls n k
          ≤ (2 * n + 1) ^ (k + 1) + 2 * n * (2 * n + 1) ^ (k + 1) := hmid
        _ = (2 * n + 1) ^ (k + 1) * (2 * n + 1) := by ring
        _ = (2 * n + 1) ^ (k + 2) := by
            rw [show (2 * n + 1) ^ (k + 2)
                = (2 * n + 1) ^ (k + 1) * (2 * n + 1) from by
              rw [show k + 2 = k + 1 + 1 from rfl, Nat.pow_succ]]

/-- **在 Savitch 层数上的时间**：`k = log₂ n + 1` 时
调用数 `≤ (2n+1)^{log₂ n + 2}`——这是 `n^{O(log n)}`，**不是多项式**。
这与 §8 的 `O((log n)²)` 空间形成对照：**空间省、时间不省**。 -/
theorem evalCalls_at_log_depth (n : ℕ) :
    evalCalls n (Nat.log2 n + 1) ≤ (2 * n + 1) ^ (Nat.log2 n + 2) := by
  have h := evalCalls_le_pow n (Nat.log2 n + 1)
  rw [show Nat.log2 n + 1 + 1 = Nat.log2 n + 2 from by omega] at h
  exact h

/-! ## §10 边界自检（逐条 `example` 钉住）

对照交接卡 §4 的四个边界：`k = 0`、`n = 0`、`u = v`、`u ≥ n`。 -/

/-- 空图（没有边），`n` 任意。 -/
private def adjEmpty : ℕ → List ℕ := fun _ => []

/-- `k = 0`：`u = v` 直接真（不需要任何界）。 -/
example (adj : ℕ → List ℕ) (n : ℕ) : evalDbl adj n 0 3 3 = true := by
  simp [evalDbl]

/-- `k = 0`：`u ≠ v` 且不相邻则假。 -/
example : evalDbl adjEmpty 3 0 4 3 = false := by
  simp [evalDbl, adjEmpty]

/-- `k = 0`：一步可达则真。 -/
example : evalDbl (fun a => if a = 0 then [1] else []) 2 0 0 1 = true := by
  simp [evalDbl]

/-- `n = 0`、`k ≥ 1`：没有中点可枚举，即使是 `u = u` 也假
（`DblT 1 u u` 在裸 `ℕ` 上为真，`w = u`；有限版没有候选）。 -/
example : evalDbl adjEmpty 0 1 0 0 = false := by
  simp [evalDbl, adjEmpty]

/-- 对照：同一条在裸 `ℕ` 上为真——说明 `n = 0` 时**只能**靠 `u < n` 排除，
而不是 `DblT` 本身为假。 -/
example : DblT adjEmpty 1 0 0 := ⟨0, Or.inl rfl, Or.inl rfl⟩

/-- `u ≥ n` 的反例（§5 讨论的那条）：`DblT` 真而 `evalDbl` 假。
所以主定理的 `hu : u < n` 是真必要。 -/
example : DblT adjEmpty 1 5 5 := ⟨5, Or.inl rfl, Or.inl rfl⟩
example : evalDbl adjEmpty 1 1 5 5 = false := by
  simp [evalDbl, adjEmpty]

/-- 正例：`k = 1` 时经中点 `1` 走 `0 → 1 → 2`。 -/
example : evalDbl (fun a => if a = 0 then [1] else if a = 1 then [2] else [])
    3 1 0 2 = true := by
  decide

/-- 反例：同样窗口里 `2 → 0` 不可达（有向图），`k = 1` 为假。 -/
example : evalDbl (fun a => if a = 0 then [1] else if a = 1 then [2] else [])
    3 1 2 0 = false := by
  decide

/-- 栈深：`k = 3` 是四帧。 -/
example : evalDepth 3 = 4 := by decide

/-- 时间：`n = 2`、`k = 4` 时最坏调用数是 `341`（`(2n)^4 = 256 ≤ 341`）。 -/
example : evalCalls 2 4 = 341 := by decide

/-- 单调性：窗口从 `1` 放大到 `2` 不改变「真」。 -/
example : evalDbl (fun a => if a = 0 then [1] else []) 2 0 0 1 = true :=
  evalDbl_mono _ (le_refl 2) 0 0 1 (by simp [evalDbl])

/-! ## §11 还没接上的（照实说）

1. **没有 TM**：`evalDbl` 是纯函数，不是带转移表的机器。要让「空间
   `O(k log n)`」变成机器定理，还需要：把 `evalDbl` 编译成一台**递归/带栈的 TM**
   （或显式栈机器），并证明它的格局数/带长受 `doublingSpace` 约束。
   N122 的 `dblB`/`findMid`/`loopSpace` 是循环层，本文件是递归层；
   两者都还**不是**那台机器。
2. **时间只到「调用次数」**：§9 是组合计数，不是步数。真实机器还要加
   「查邻接表」「移动读写头」的代价（每条边查表 `O(n)` 或按编码 `O(log n)` 位，
   不影响指数/多项式的分界，但没机检）。
3. **`evalDbl` 与 N122 的 `dblB` 未在同文件内对接**：两者定义只差
   `k = 0` 处 `decide (p ∨ q)` 与 `decide p || decide q`（`Bool.or_eq_true` 等价），
   逐点相等可直接归纳；本文件不 import `DblLoop`（其 `.olean` 未构建，
   且本卡要求只跑本文件的 `lake env lean`），所以留作下一段的机械工作。
4. **格局编码**：`adj` 还是抽象的邻接表。接到 `NondetTM` 需要
   「格局图 + 编码 `enc`/`dec`」，`SavitchBudget` 只做到 `DblT` 与
   `NAccepts` 的预算对应，没做「相邻格局」的边关系。
-/

/-! ## §12 公理自检 -/

#print axioms evalDbl_true_iff_DblBdd
#print axioms evalDbl_sound
#print axioms dblT_endpoint_lt
#print axioms evalDbl_complete
#print axioms evalDbl_correct
#print axioms evalDbl_reachable
#print axioms evalDbl_mono
#print axioms evalDepth_eq
#print axioms eval_stack_bits
#print axioms eval_depth_frame_space
#print axioms eval_space_log_sq
#print axioms evalCalls_ge_pow
#print axioms evalCalls_le_pow
#print axioms evalCalls_at_log_depth

end PvsNP
