/-
# E3 · succinct refutation 那一侧：猜描述机 + 定量账

本文件把 Williams 引擎里 `hRed`（succinct refutation）那一段的**「猜」这一侧**
落成一台真的非确定图灵机，并把「saving 算法 ⇒ refutation 时间 < 2^n」的定量账
写成零 sorry / 零 admit / 零新增 axiom 的条件式定理。

## 口径（必读）

1. **描述空间**：`m` 位描述 = `Fin (2 ^ m)` 的元素（`2^m` 个 m 位串）。
   这里直接用 `Fin (2^m)` 作索引，避免在机器里做解码；`#eval` 里直接数 `2^m`。
2. **展开**：`Magnification.expand S` 有 `(expand S).size = 2 ^ S.m` 个门
   （`Magnification.expand_size`）。猜描述机在猜之前先走一遍展开的规模
   （每门一步），所以停机步数 `N + 1` 在 `N = (expand S).size` 时就是 `2 ^ S.m + 1`。
3. **判定（求值）在机器里是一张表**：第 `N` 步的分支直接按 `dec : Fin (2^m) → Bool`
   分到接受/拒绝状态。`dec` 是**外部给定的 Bool 函数**（引擎里就是
   `CSATSolver.decide`），机器只是「调用」它；`dec` 自身的耗时**不**由这台机器
   支付，而在 §2 的账里作为 solver 的声明时间 `A.time` 单独记账 —— 与
   `WilliamsEngine` §3 相同口径（那里 `time` 也是声明量）。

## 本文件证明的东西

* `guessDesc_accepts_iff`：`AcceptsWithin` ⟺ `∃ i : Fin (2^m), dec i = true`。
* `guessDesc_paths`：第 `N + 1` 步的路径条数 = `2 ^ m`（猜的空间）。
* `guessDesc_steps`：整机停机步数 = `N + 1`；取 `N = (expand S).size` 得 `2 ^ S.m + 1`。
* `refutation_total_lt_two_pow`：若判定由 saving 算法（`time ≤ 2^κ/κ`）实现，
  则「展开（`2^κ` 步）+ 判定（`≤ 2^κ/κ`）」总时间 `< 2^(κ+2) ≤ 2^n`。

## 本文件没有做的（明写，不当定理）

* **`dec` 没编译成转移表**：`dec` 是分支表的一项，不是由更小的机器算出来的。
  真正的「逐门求值」电路模拟器（每门一步的具体转移表）没有构造；
  `N = (expand S).size` 只作为计数器走掉，不读带子（带子布局是已知建模粗糙处）。
* `Fin (2^m) ≃ (Fin m → Bool)` 这条双射没有显式构造（两边基数相同，
  `#eval` 直接数了 `2^m`）。
-/

import PvsNP.Magnification
import PvsNP.NondetTMReal
import PvsNP.WilliamsEngine
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP.SuccinctRefute

open PvsNP.Magnification
open PvsNP.NondetTMReal (NondetTM C Cfg init run Halted AcceptsWithin)

/-! ## §1 猜描述机 -/

/-- 空白符（`0`）。 -/
@[reducible] def bBlank : Fin 3 := 0

/-- 一个非空白符号（`1`），机器只用到「有符号 / 空白」两分。 -/
def bOne : Fin 3 := 1

/-- 起始态（`0`）。 -/
@[reducible] def stZero (N : ℕ) : Fin (N + 3 + 1) := ⟨0, by omega⟩

/-- 接受态（`N+1`）。 -/
@[reducible] def stAcc (N : ℕ) : Fin (N + 3 + 1) := ⟨N + 1, by omega⟩

/-- 拒绝态（`N+2`）。 -/
@[reducible] def stRej (N : ℕ) : Fin (N + 3 + 1) := ⟨N + 2, by omega⟩

/-- 「状态加一」（计数器步；饱和在 `N+3` 之上，永不越界）。 -/
def stSucc (N : ℕ) (q : Fin (N + 3 + 1)) : Fin (N + 3 + 1) :=
  if h : q.val + 1 < N + 3 + 1 then ⟨q.val + 1, h⟩ else q

/-- **猜描述机**。参数：

* `m`：描述位数，描述空间 `Fin (2 ^ m)`；
* `N`：展开前的「走一遍」计数器上限（账里取 `N = (expand S).size`）；
* `dec`：外部给定的判定函数（引擎里的 `CSATSolver.decide`）。

状态（`Fin (N + 4)`）：

* `0 … N-1`：展开计数器，每步 `+1`；
* `N`：猜描述：一步分成 `2^m` 支，按 `dec i` 分到接受/拒绝；
* `N+1`：接受态；`N+2`：拒绝态；两者都停机（`stepN = []`）；
* `N+3`：备用（保证类型非空）。

带头从不移动（`.stay`），带子部分全程不变；步数完全由状态计数器决定。 -/
@[reducible] def guessDesc (m N : ℕ) (dec : Fin (2 ^ m) → Bool) : NondetTM where
  nQ := N + 3
  nΓ := 2
  start := stZero N
  blank := bBlank
  inp := fun b => if b then bOne else ⟨2, by decide⟩
  stepN := fun q a =>
    if q.val < N then
      [(stSucc N q, a, NondetTMReal.Dir.stay)]
    else if q.val = N then
      (List.finRange (2 ^ m)).map (fun i =>
        ((if dec i then stAcc N else stRej N), a, NondetTMReal.Dir.stay))
    else []

/-- 第 `N+1` 步（判决）的格局：状态是接受或拒绝，带子是空的。 -/
@[reducible] def verdictCfg (m N : ℕ) (dec : Fin (2 ^ m) → Bool) (i : Fin (2 ^ m)) :
    C (guessDesc m N dec) :=
  ⟨(if dec i then stAcc N else stRej N), [], bBlank, []⟩

/-! ### §1.1 `step` 在三种状态上的形状 -/

theorem move_stay_eq (M : NondetTM) (s : Fin (M.nQ + 1))
    (l r : List (Fin (M.nΓ + 1))) (a : Fin (M.nΓ + 1)) :
    NondetTMReal.move M s l a r NondetTMReal.Dir.stay = ⟨s, l, a, r⟩ := rfl

/-- 计数器状态（`q.val < N`）下 `step` 是单元素表。 -/
theorem step_counter (m N : ℕ) (dec : Fin (2 ^ m) → Bool)
    (c : C (guessDesc m N dec)) (hc : c.state.val < N) :
    NondetTMReal.step (guessDesc m N dec) c =
      [⟨stSucc N c.state, c.left, c.head, c.right⟩] := by
  unfold NondetTMReal.step
  have h : (guessDesc m N dec).stepN c.state c.head =
      [(stSucc N c.state, c.head, NondetTMReal.Dir.stay)] := by
    simp [guessDesc, hc]
  rw [h]
  simp only [List.map_cons, List.map_nil]
  rw [move_stay_eq]

/-- 计数器状态下不停机。 -/
theorem stepN_counter_ne_nil (m N : ℕ) (dec : Fin (2 ^ m) → Bool)
    (q : Fin (N + 3 + 1)) (a : Fin 3) (hq : q.val < N) :
    (guessDesc m N dec).stepN q a ≠ [] := by
  simp [guessDesc, hq]

/-- `stSucc` 在计数器区间内的取值。 -/
theorem stSucc_val (N : ℕ) (q : Fin (N + 3 + 1)) (h : q.val < N) :
    (stSucc N q).val = q.val + 1 := by
  have h2 : q.val + 1 < N + 3 + 1 := by omega
  simp [stSucc, h2]

/-- 猜描述状态（`q.val = N`）下 `step` 是 `2^m` 支的列表。 -/
theorem step_guess (m N : ℕ) (dec : Fin (2 ^ m) → Bool)
    (c : C (guessDesc m N dec)) (hc : c.state.val = N) :
    NondetTMReal.step (guessDesc m N dec) c =
      (List.finRange (2 ^ m)).map (fun i =>
        ⟨(if dec i then stAcc N else stRej N), c.left, c.head, c.right⟩) := by
  unfold NondetTMReal.step
  have h : (guessDesc m N dec).stepN c.state c.head =
      (List.finRange (2 ^ m)).map (fun i =>
        ((if dec i then stAcc N else stRej N), c.head, NondetTMReal.Dir.stay)) := by
    have h1 : ¬ c.state.val < N := by omega
    simp [guessDesc, h1, hc]
  rw [h, List.map_map]
  exact List.map_congr_left (fun i _ =>
    move_stay_eq (guessDesc m N dec) (if dec i then stAcc N else stRej N) c.left c.right c.head)

/-- 猜描述状态不停机（`2 ^ m ≥ 1`）。 -/
theorem stepN_guess_ne_nil (m N : ℕ) (dec : Fin (2 ^ m) → Bool)
    (q : Fin (N + 3 + 1)) (a : Fin 3) (hq : q.val = N) :
    (guessDesc m N dec).stepN q a ≠ [] := by
  have h1 : ¬ q.val < N := by omega
  have h2 : (guessDesc m N dec).stepN q a =
      (List.finRange (2 ^ m)).map (fun i =>
        ((if dec i then stAcc N else stRej N), a, NondetTMReal.Dir.stay)) := by
    simp [guessDesc, h1, hq]
  rw [h2]
  apply List.ne_nil_of_length_pos
  rw [List.length_map, List.length_finRange]
  exact Nat.two_pow_pos m

/-- 接受/拒绝态（`N < q.val`）停机。 -/
theorem stepN_verdict_nil (m N : ℕ) (dec : Fin (2 ^ m) → Bool)
    (q : Fin (N + 3 + 1)) (a : Fin 3) (hq : N < q.val) :
    (guessDesc m N dec).stepN q a = [] := by
  have h1 : ¬ q.val < N := by omega
  have h2 : q.val ≠ N := by omega
  simp [guessDesc, h1, h2]

/-- 格局的四个字段相等 ⇒ 格局相等。 -/
theorem cfg_ext {nQ nΓ : ℕ} {a b : NondetTMReal.Cfg nQ nΓ} (h1 : a.state = b.state)
    (h2 : a.left = b.left) (h3 : a.head = b.head) (h4 : a.right = b.right) : a = b := by
  cases a; cases b; simp_all

/-! ### §1.2 前 `N` 步：单条路径、状态 = 步数、带子不动 -/

theorem run_counter (m N : ℕ) (dec : Fin (2 ^ m) → Bool) :
    ∀ t : ℕ, t ≤ N → ∃ c : C (guessDesc m N dec),
      run (guessDesc m N dec) t (init (guessDesc m N dec) []) = [c] ∧
      c.state.val = t ∧ c.head = bBlank ∧ c.left = [] ∧ c.right = [] := by
  intro t
  induction t with
  | zero =>
      intro _
      exact ⟨⟨stZero N, [], bBlank, []⟩, rfl, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
      intro ht
      obtain ⟨c, hrun, hval, hhead, hleft, hright⟩ := ih (by omega)
      have hlt : c.state.val < N := by omega
      refine ⟨⟨stSucc N c.state, c.left, c.head, c.right⟩, ?_, ?_, ?_, hleft, hright⟩
      · show (run (guessDesc m N dec) t (init (guessDesc m N dec) [])).flatMap
            (NondetTMReal.step (guessDesc m N dec)) = _
        rw [hrun]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [step_counter m N dec c hlt]
      · rw [stSucc_val N c.state hlt, hval]
      · rw [hhead]

/-- 前 `N` 步的格局刻画（唯一路径）。 -/
theorem mem_run_counter (m N : ℕ) (dec : Fin (2 ^ m) → Bool)
    (t : ℕ) (ht : t ≤ N) (c : C (guessDesc m N dec)) :
    c ∈ run (guessDesc m N dec) t (init (guessDesc m N dec) []) ↔
      c.state.val = t ∧ c.head = bBlank ∧ c.left = [] ∧ c.right = [] := by
  obtain ⟨c₀, hrun, hval, hhead, hleft, hright⟩ := run_counter m N dec t ht
  rw [hrun, List.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨hval, hhead, hleft, hright⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact cfg_ext (Fin.ext (by rw [h1, hval])) (by rw [h3, hleft]) (by rw [h2, hhead])
      (by rw [h4, hright])

/-! ### §1.3 第 `N + 1` 步：`2^m` 条路径 -/

/-- 第 `N+1` 步的全部格局：恰好 `2^m` 个，按 `dec i` 落进接受/拒绝态。 -/
theorem run_guess (m N : ℕ) (dec : Fin (2 ^ m) → Bool) :
    run (guessDesc m N dec) (N + 1) (init (guessDesc m N dec) []) =
      (List.finRange (2 ^ m)).map (verdictCfg m N dec) := by
  obtain ⟨c, hrun, hval, hhead, hleft, hright⟩ := run_counter m N dec N (le_refl N)
  show (run (guessDesc m N dec) N (init (guessDesc m N dec) [])).flatMap
      (NondetTMReal.step (guessDesc m N dec)) = _
  rw [hrun]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [step_guess m N dec c hval, hleft, hhead, hright]

/-- 第 `N+1` 步的格局刻画（前进方向）：带子空，状态是某个 `dec i` 的判决。 -/
theorem mem_run_guess (m N : ℕ) (dec : Fin (2 ^ m) → Bool)
    {c : C (guessDesc m N dec)}
    (hc : c ∈ run (guessDesc m N dec) (N + 1) (init (guessDesc m N dec) [])) :
    (∃ i : Fin (2 ^ m),
        c.state.val = (if dec i then N + 1 else N + 2)) ∧
      c.head = bBlank ∧ c.left = [] ∧ c.right = [] := by
  rw [run_guess, List.mem_map] at hc
  obtain ⟨i, -, hi⟩ := hc
  rw [← hi]
  exact ⟨⟨i, by by_cases hd : dec i = true <;> simp [stAcc, stRej, hd]⟩,
    rfl, rfl, rfl⟩

/-- 第 `N+1` 步的路径条数 = `2^m`。 -/
theorem guessDesc_paths (m N : ℕ) (dec : Fin (2 ^ m) → Bool) :
    (run (guessDesc m N dec) (N + 1) (init (guessDesc m N dec) [])).length = 2 ^ m := by
  rw [run_guess, List.length_map, List.length_finRange]

/-- 接受态集合：状态 `N+1`。 -/
def accSet (N : ℕ) : Fin (N + 3 + 1) → Bool := fun q => decide (q.val = N + 1)

/-- **主定理：接受 ⟺ 存在描述使 `dec` 为真**。 -/
theorem guessDesc_accepts_iff (m N : ℕ) (dec : Fin (2 ^ m) → Bool) :
    AcceptsWithin (guessDesc m N dec) (accSet N) [] (N + 1) ↔
      ∃ i : Fin (2 ^ m), dec i = true := by
  constructor
  · rintro ⟨s, hs, c, hc, hhalt, hacc⟩
    rcases Nat.lt_or_ge s (N + 1) with hlt | hge
    · -- `s ≤ N`：计数器/猜描述状态，都不停机
      obtain ⟨hval, -, -, -⟩ := (mem_run_counter m N dec s (by omega) c).mp hc
      rcases Nat.lt_or_eq_of_le (by omega : s ≤ N) with h | h
      · exact absurd hhalt (stepN_counter_ne_nil m N dec c.state c.head (by omega))
      · exact absurd hhalt (stepN_guess_ne_nil m N dec c.state c.head (by omega))
    · have hs' : s = N + 1 := by omega
      subst hs'
      obtain ⟨⟨i, hst⟩, -, -, -⟩ := mem_run_guess m N dec hc
      by_cases hd : dec i = true
      · exact ⟨i, hd⟩
      · have hdf : dec i = false := by simpa using hd
        have hval' : c.state.val = N + 2 := by rw [hst, hdf]; rfl
        simp [accSet, hval'] at hacc
  · rintro ⟨i, hi⟩
    refine ⟨N + 1, le_refl _, verdictCfg m N dec i, ?_, ?_, ?_⟩
    · rw [run_guess]
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    · unfold Halted
      refine stepN_verdict_nil m N dec (verdictCfg m N dec i).state bBlank ?_
      by_cases hd : dec i = true
      · simp [verdictCfg, stAcc, hd]
      · simp [verdictCfg, stRej, hd]
    · simp [accSet, verdictCfg, hi]

/-- 整机：`N + 1` 步后只剩判决态，且全部停机。 -/
theorem guessDesc_steps (m N : ℕ) (dec : Fin (2 ^ m) → Bool) :
    (run (guessDesc m N dec) (N + 1) (init (guessDesc m N dec) [])).length = 2 ^ m ∧
    (∀ c ∈ run (guessDesc m N dec) (N + 1) (init (guessDesc m N dec) []),
      Halted (guessDesc m N dec) c) := by
  refine ⟨guessDesc_paths m N dec, ?_⟩
  intro c hc
  obtain ⟨⟨i, hst⟩, -, -, -⟩ := mem_run_guess m N dec hc
  unfold Halted
  have hgt : N < c.state.val := by
    rw [hst]
    by_cases hd : dec i = true
    · simp [stAcc, hd]
    · simp [stRej, hd]
  exact stepN_verdict_nil m N dec c.state c.head hgt

/-- 停机步数换算到展开：`N = (expand S).size` 时是 `2^{S.m} + 1`。 -/
theorem guessDesc_steps_of_expand (S : SuccCirc) (dec : Fin (2 ^ S.m) → Bool) :
    (run (guessDesc S.m (expand S).size dec) ((expand S).size + 1)
        (init (guessDesc S.m (expand S).size dec) [])).length = 2 ^ S.m ∧
    (expand S).size + 1 = 2 ^ S.m + 1 := by
  refine ⟨guessDesc_paths S.m (expand S).size dec, ?_⟩
  rw [Magnification.expand_size]

/-! ## §2 定量账：saving 算法 ⇒ refutation 时间 < 2^n

这一段不含机器构造，只把 `WilliamsEngine.CSATSolver` 的 `saving` 字段
（声明步数 `≤ 2^n/n`）与展开的规模账（`2^κ` 门）接起来。每一步都标了前提：

* `A : CSATSolver C` —— 「存在 saving 算法」的具体化（`SavingAlgo C` 即 `Nonempty`）；
* `hn : 2 ≤ n` —— `2^n/n < 2^n` 需要的算术前提（`n = 1` 时 `2/1 = 2`，不严格小）；
* `hsz : C.size n c ≤ A.sizeLimit n` —— solver 只在门槛内保证正确/省时；
* `hn2 : κ + 2 ≤ n` —— 渐近门槛，把常数项吸收进 `2^(κ+2)`。
-/

/-- **saving 算法的单点时间界**：门槛内 `time < 2^n`。 -/
theorem solver_time_lt_two_pow {C : RouteWilliams3.CircuitClass}
    (A : WilliamsEngine.CSATSolver C) (n : ℕ) (hn : 2 ≤ n)
    (c : C.Circuit n) (hsz : C.size n c ≤ A.sizeLimit n) :
    A.time n c < 2 ^ n :=
  lt_of_le_of_lt (A.saving n c hsz) (WilliamsEngine.saving_lt_two_pow n hn)

/-- **纯算术**：`2^κ + t + 1 < 2^(κ+2)`，只要 `t ≤ 2^κ/κ`、`κ ≥ 2`。
    这是「展开（`2^κ`）+ 判定（`t`）+ 常数（`1`）」的合并界。 -/
theorem refutation_budget (κ t : ℕ) (hκ : 2 ≤ κ) (ht : t ≤ 2 ^ κ / κ) :
    2 ^ κ + t + 1 < 2 ^ (κ + 2) := by
  have hdiv : 2 ^ κ / κ ≤ 2 ^ κ := Nat.div_le_self _ _
  have hpos : 0 < 2 ^ κ := Nat.two_pow_pos κ
  have hpow : 2 ^ (κ + 2) = 4 * 2 ^ κ := by
    rw [Nat.pow_add]
    norm_num
    rw [Nat.mul_comm]
  rw [hpow]
  omega

/-- **refutation 时间 < 2^n**（渐近口径）。前提逐条列出：
`κ = S.m ≥ 2`、判定时间 `t ≤ 2^κ/κ`、`n ≥ κ + 2`。 -/
theorem refutation_budget_lt (κ t n : ℕ) (hκ : 2 ≤ κ) (ht : t ≤ 2 ^ κ / κ)
    (hn : κ + 2 ≤ n) :
    2 ^ κ + t + 1 < 2 ^ n :=
  lt_of_lt_of_le (refutation_budget κ t hκ ht) (Nat.pow_le_pow_right (by norm_num) hn)

/-- **主账（条件式）**：若

* `S : SuccCirc`，描述长度 `κ = S.m ≥ 2`；
* `C` 是电路类、`A : CSATSolver C` 是 saving 算法；
* refutation 电路 `cr : C.Circuit S.m` 落在 solver 的门槛内（`hsz`）；
* 输入长度 `n ≥ S.m + 2`，

则 `guessDesc` 走完展开（每门一步，共 `(expand S).size = 2^{S.m}` 步）再交给
saving 算法判定，总时间 **严格小于 `2^n`**：

    (expand S).size + A.time S.m cr + 1 < 2 ^ n。

`saving` 字段给 `A.time S.m cr ≤ 2^{S.m}/S.m`，`refutation_budget` 把三项并成
`< 2^{S.m+2}`，`n ≥ S.m + 2` 再放大到 `2^n`。 -/
theorem refutation_total_lt_two_pow (S : SuccCirc) {C : RouteWilliams3.CircuitClass}
    (A : WilliamsEngine.CSATSolver C) (hκ : 2 ≤ S.m)
    (cr : C.Circuit S.m) (hsz : C.size S.m cr ≤ A.sizeLimit S.m)
    (n : ℕ) (hn : S.m + 2 ≤ n) :
    (expand S).size + A.time S.m cr + 1 < 2 ^ n := by
  rw [Magnification.expand_size]
  exact refutation_budget_lt S.m (A.time S.m cr) n hκ (A.saving S.m cr hsz) hn

/-- **非空真检查**：`SavingAlgo` 的前提不是空的 —— `unitClass` 上有真的 solver
    （`WilliamsEngine.saving_unitClass`），其 `time = 0`，主账在那一类上退化成
    `2^κ + 1 < 2^n`，仍然成立。 -/
theorem refutation_total_lt_two_pow_unit (S : SuccCirc) (hκ : 2 ≤ S.m)
    (n : ℕ) (hn : S.m + 2 ≤ n) :
    (expand S).size + 0 + 1 < 2 ^ n := by
  rw [Magnification.expand_size]
  exact refutation_budget_lt S.m 0 n hκ (Nat.zero_le _) hn

/-- `SavingAlgo` 的具体化形式：存在一个 solver，使门槛内每个电路的时间都 `< 2^n`。 -/
theorem saving_implies_refute_lt {C : RouteWilliams3.CircuitClass}
    (h : WilliamsEngine.SavingAlgo C) :
    ∃ A : WilliamsEngine.CSATSolver C, ∀ (n : ℕ), 2 ≤ n →
      ∀ c : C.Circuit n, C.size n c ≤ A.sizeLimit n → A.time n c < 2 ^ n := by
  obtain ⟨A⟩ := h
  exact ⟨A, fun n hn c hsz => solver_time_lt_two_pow A n hn c hsz⟩

/-- **更锋利的形状**：saving 算法的 refutation 时间严格小于**展开的门数** `2^{S.m}`。
    （`A.time ≤ 2^κ/κ < 2^κ = (expand S).size`，`κ = S.m ≥ 2`。） -/
theorem refute_time_lt_gates (S : SuccCirc) {C : RouteWilliams3.CircuitClass}
    (A : WilliamsEngine.CSATSolver C) (hκ : 2 ≤ S.m)
    (cr : C.Circuit S.m) (hsz : C.size S.m cr ≤ A.sizeLimit S.m) :
    A.time S.m cr < (expand S).size := by
  rw [Magnification.expand_size]
  exact solver_time_lt_two_pow A S.m hκ cr hsz

/-- 数值证据（`κ = 3`）：saving 预算 `2^3/3 = 2`，门数 `2^3 = 8`，确实严格小。 -/
theorem refute_budget_instance_three : 2 ^ 3 / 3 < 2 ^ 3 := by norm_num

#eval (2 ^ 3 / 3, 2 ^ 3)
#eval (2 ^ 2 / 2, 2 ^ 2)

/-! ## §3 非平凡实例（`#eval`） -/

-- 展开门数（`m = 2` → 4 门，`m = 3` → 8 门）
#eval (expand ⟨2, 2, fun _ => ⟨true, true, true⟩⟩).size
#eval (expand ⟨2, 3, fun _ => ⟨true, false, true⟩⟩).size

-- 猜的空间（描述条数）
#eval (List.finRange (2 ^ 2)).length
#eval (List.finRange (2 ^ 3)).length

-- 机器的分支数（第 N 步）：应为 2^m
#eval ((guessDesc 2 4 (fun _ => true)).stepN ⟨4, by decide⟩ bBlank).length
#eval ((guessDesc 3 8 (fun _ => false)).stepN ⟨8, by decide⟩ bBlank).length

-- 整机：`m = 2, N = 4`，`dec i := (i = 1)`（恰好一条接受路径）
def exM : NondetTM := guessDesc 2 4 (fun i => decide (i.val = 1))

-- 第 4 步：单条路径（计数器阶段）
#eval (run exM 4 (init exM [])).length
-- 第 5 步：4 条路径，状态是判决（5 = 接受，6 = 拒绝）
#eval ((run exM 5 (init exM [])).map (fun c => c.state.val))
-- 路径条数 = 2^2 = 4
#eval (run exM 5 (init exM [])).length

-- `m = 3, N = 8`：8 条路径，`dec i := (i = 5)` 时状态序列里恰好一个 9（= N+1）
def exM3 : NondetTM := guessDesc 3 8 (fun i => decide (i.val = 5))
#eval ((run exM3 9 (init exM3 [])).map (fun c => c.state.val))

/-! ## §4 公理审计 -/

#print axioms PvsNP.SuccinctRefute.guessDesc_accepts_iff
#print axioms PvsNP.SuccinctRefute.guessDesc_paths
#print axioms PvsNP.SuccinctRefute.guessDesc_steps
#print axioms PvsNP.SuccinctRefute.guessDesc_steps_of_expand
#print axioms PvsNP.SuccinctRefute.refutation_budget
#print axioms PvsNP.SuccinctRefute.refutation_budget_lt
#print axioms PvsNP.SuccinctRefute.solver_time_lt_two_pow
#print axioms PvsNP.SuccinctRefute.refutation_total_lt_two_pow
#print axioms PvsNP.SuccinctRefute.saving_implies_refute_lt
#print axioms PvsNP.SuccinctRefute.refute_time_lt_gates

end PvsNP.SuccinctRefute
