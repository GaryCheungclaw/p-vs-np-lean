/-!
# E3 · R1a：算法推下界引擎里**可证的那一半**

本文件针对任务书「若 `NEXP ⊆ C`，则 C-电路 SAT 可在 `2^n / n^ω(1)` 时间内求解」
做一次**诚实的落库**。结论先说：

1. **任务书那条方向的字面形式不是无条件定理。** 反例口径：取 `C = P/poly`。
   `NEXP ⊆ P/poly` 至今既没被证明也没被推翻（IKW 只给出 `NEXP ⊆ P/poly ⇒ NEXP = MA`），
   而「一般多项式规模电路可满足性能在 `2^n/n^ω` 内解」本身就是一个重大突破
   （它会立即给出 CircuitSAT 的 sub-2^n 算法）。所以不能无条件地证它。
   真正无条件的 Williams 引擎是**反方向**：
   「C-SAT 有 sub-2^n 算法 + easy witness ⇒ `NEXP ⊄ C`」（见 `RouteWilliams3.williams_acc0`）。

2. **能无条件、机器检验地做完的是这几件**（本文件逐条给出，零 sorry / 零 axiom）：
   * 暴力算法的**精确**代价 `2^n * (size + 1)` 及其正确性（§2）；
   * 「判定 ⇒ 找见证」的自归约：`n` 次判定调用就能取出一个满足赋值，
     对比暴力的 `2^n` 次求值（§4，带 `#eval` 具体数字）；
   * 为什么**枚举易见证这条路到不了** `2^n/n^ω`：
     见证描述长度 `κ ≥ n` 时，光枚举就有 `2^κ ≥ 2^n` 个候选，已经**严格超过**
     目标时间界 `2^n/(n+2)^s`（§6，纯算术，可 `#eval`）；
   * 暴力算法**可证地**达不到任何 `2^n/(n+2)^s`（`s ≥ 1`）的界（§7）。
     这正是「反证时需要一台真的非暴力算法」的精确形式。

3. **诚实边界**：把 `NEXP ⊆ C` 变成算法，缺口是 IKW 的**构造版**
   （见证 = 小电路真值表，且要能按短描述枚举 + 用 C-SAT 算法做 succinct 检查）。
   本文件不把它写成「结论换皮」的假设：§6 用算术证明**纯枚举**版本必然失败，
   所以缺的不是「再努力一点」，而是 Williams 真正难的那半（succinct refutation 电路
   + C-SAT 算法本身）。这也解释了为什么任务书把这一半叫「可证」、那一半叫「硬」。

约定（同 `RouteWilliams.lean` / `RouteWilliams3.lean`）：电路在**算法层**取黑盒
`List Bool → Bool`（因为 Lean 里没有成本模型，见 §2 末的说明）；类成员关系
`InClass f n` 单独给，供 §5 的 containment 接口使用。

零 `sorry` / 零 `admit` / 零新增 `axiom`；无 import（只用 Init/Std）。
-/

namespace PvsNP

/-! ## §1 枚举全部 `n` 位赋值 -/

/-- 全部长度为 `n` 的布尔串。字典序按「先 false 后 true」展开。 -/
def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).map (fun t => false :: t) ++ (allBools n).map (fun t => true :: t)

/-- 枚举是**恰当**的：`x ∈ allBools n ↔ |x| = n`。这条是暴力算法正确性的地基。 -/
theorem mem_allBools : ∀ (n : Nat) (x : List Bool), x ∈ allBools n ↔ x.length = n
  | 0, x => by
      constructor
      · intro h
        simp [allBools] at h
        rw [h]
        rfl
      · intro h
        have hx : x = [] := List.eq_nil_of_length_eq_zero h
        subst hx
        simp [allBools]
  | n + 1, x => by
      cases x with
      | nil => simp [allBools]
      | cons b t =>
        cases b with
        | false =>
          have hiff : (false :: t) ∈ allBools (n + 1) ↔ t ∈ allBools n := by
            simp [allBools, List.mem_map]
          rw [hiff, mem_allBools n]
          simp
        | true =>
          have hiff : (true :: t) ∈ allBools (n + 1) ↔ t ∈ allBools n := by
            simp [allBools, List.mem_map]
          rw [hiff, mem_allBools n]
          simp

/-- 枚举的条数恰好是 `2^n`。 -/
theorem allBools_length : ∀ n, (allBools n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allBools, List.length_append, List.length_map, allBools_length n]
      rw [Nat.pow_succ]
      omega

#eval (allBools 3).length
#eval (allBools 4).length

/-! **验收数字（本机实测，lean 4.35.0，2026-12-04）**：

```
(allBools 3).length            = 8
(allBools 4).length            = 16
bruteWork ⟨4,  _, 10⟩          = 176          -- 2^4 * 11
bruteWork ⟨10, _, 10⟩          = 11264        -- 2^10 * 11
bruteCSAT ⟨2, (· == [true,false]), 3⟩ = true
bruteCSAT ⟨2, (· == [false,false,false]), 3⟩ = false
finder toyBruteDecider 2  ⟨2,  toyEval, 3⟩    = [true, false]        -- 2 次询问
finder toyBruteDecider 10 ⟨10, · == 十个 true, 4⟩ = [true × 10]
2^10 / (10+2)^2 = 7        vs  2^10 = 1024        -- §6 枚举障碍
2^20 / (20+2)^2 = 2166     vs  2^20 = 1048576
```

对比口径：暴力在 `n` 位上是 `2^n` 次求值；找见证只需 `n` 次**判定**调用
（`finderTime_le`：`n·(τ+3)`）。这就是「算法 ⇒ 见证」那半的精确账。 -/

/-! ## §2 CSAT 实例、暴力算法、精确代价 -/

/-- 一个 CSAT 实例：`n` 个变量、求值黑盒 `eval`、每求值一次的门数 `size`。
    （`size` 是**声明**的代价，不是从 `eval` 的定义里算出来的 —— Lean 没有成本模型。
      这与 `RouteWilliams3.ACCSSATAlgorithm.time` 的处理一致。） -/
structure CSATInst where
  n : Nat
  eval : List Bool → Bool
  size : Nat

/-- 可满足：存在长度正确的输入使 `eval` 为真。 -/
def Satisfiable (c : CSATInst) : Prop :=
  ∃ x : List Bool, x.length = c.n ∧ c.eval x = true

/-- 暴力算法：把全部 `2^n` 个赋值喂给 `eval`，任一为真即真。 -/
def bruteCSAT (c : CSATInst) : Bool :=
  (allBools c.n).any c.eval

/-- 暴力算法的**代价**：枚举 `2^n` 个赋值，每个求值花 `size + 1` 步。 -/
def bruteWork (c : CSATInst) : Nat :=
  (allBools c.n).length * (c.size + 1)

/-- 代价的闭式：`2^n * (size + 1)`（§1 的计数定理直接代入）。 -/
theorem bruteWork_eq (c : CSATInst) :
    bruteWork c = 2 ^ c.n * (c.size + 1) := by
  unfold bruteWork
  rw [allBools_length]

/-- 暴力算法**正确**。 -/
theorem bruteCSAT_correct (c : CSATInst) :
    bruteCSAT c = true ↔ Satisfiable c := by
  unfold bruteCSAT Satisfiable
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x, (mem_allBools c.n x).mp hx, he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨x, (mem_allBools c.n x).mpr hx, he⟩

/-- 具体数字（验收）：`n = 4`、`size = 10` 时暴力走 `16 * 11 = 176` 步。 -/
example : bruteWork ⟨4, fun _ => true, 10⟩ = 176 := by decide
#eval bruteWork ⟨4, fun _ => true, 10⟩
#eval bruteWork ⟨10, fun _ => true, 10⟩

-- 一个具体的两变量实例：只有 `[true, false]` 满足。
#eval bruteCSAT ⟨2, fun x => x == [true, false], 3⟩
#eval bruteCSAT ⟨2, fun x => x == [false, false, false], 3⟩

/-! ## §3 算法接口与「非平凡」 -/

/-- 一个 CSAT 判定算法：`run` 给答案，`time` 声明代价，`correct` 是正确性。 -/
structure CSATAlg where
  run : CSATInst → Bool
  time : CSATInst → Nat
  correct : ∀ c : CSATInst, run c = true ↔ Satisfiable c

/-- 暴力算法是这台接口的一个**非空实例**（防止接口空转）。 -/
def bruteAlg : CSATAlg where
  run := bruteCSAT
  time := bruteWork
  correct := bruteCSAT_correct

/-- 「非平凡」= 在**每个**实例上都快过暴力。 -/
def Nontrivial (A : CSATAlg) : Prop :=
  ∀ c : CSATInst, A.time c < bruteWork c

/-- 带多项式节省的时间界 `2^n / (n+2)^s`（`s ≥ 1` 才是真的 sub-2^n）。 -/
def WithinSaving (s : Nat) (A : CSATAlg) : Prop :=
  ∀ c : CSATInst, A.time c ≤ 2 ^ c.n / (c.n + 2) ^ s

/-- **真正的算术事实**：`2^n / (n+2)^s < 2^n`（`s ≥ 1`）。 -/
theorem saving_lt_two_pow (n s : Nat) (hs : 1 ≤ s) :
    2 ^ n / (n + 2) ^ s < 2 ^ n := by
  have hden : 1 < (n + 2) ^ s := by
    exact Nat.one_lt_pow (n := s) (a := n + 2) (by omega) (by omega)
  exact Nat.div_lt_self (Nat.two_pow_pos n) hden

/-- 于是「达到节省界」**蕴含**「非平凡」：节省界 < `2^n` ≤ 暴力代价。 -/
theorem nontrivial_of_withinSaving {s : Nat} {A : CSATAlg} (hs : 1 ≤ s)
    (h : WithinSaving s A) : Nontrivial A := by
  intro c
  have h1 : A.time c ≤ 2 ^ c.n / (c.n + 2) ^ s := h c
  have h2 : 2 ^ c.n / (c.n + 2) ^ s < 2 ^ c.n := saving_lt_two_pow c.n s hs
  have h3 : 2 ^ c.n ≤ bruteWork c := by
    rw [bruteWork_eq]
    exact Nat.le_mul_of_pos_right (2 ^ c.n) (Nat.succ_pos c.size)
  omega

/-! ## §4 真定理：判定 ⇒ 找见证（自归约）

这一节是**无条件**的组合事实，也是 Williams 论证里真正用到的「取出易见证」能力：
给定一个能回答「前缀 `p` 能否延伸成满足赋值」的判定器，用 `n` 次调用逐位定出一个
完整满足赋值 —— 而不是暴力枚举 `2^n` 个。

注意：判定器的接口必须允许**部分赋值**（`ExtDecider`），这是自归约的标准要求，
不是把结论塞进假设 —— 它比「判 CSAT」多给的只是「带前缀」这一维，下面的定理
把这一维用满、逐位构造，成本逐项记账。 -/

/-- `p` 是 `x` 的前缀（`x = p ++ t`）。 -/
def Extends (p x : List Bool) : Prop := ∃ t : List Bool, x = p ++ t

/-- 前缀 `p` 可以延伸成满足赋值。 -/
def SatExt (c : CSATInst) (p : List Bool) : Prop :=
  ∃ x : List Bool, x.length = c.n ∧ Extends p x ∧ c.eval x = true

/-- 带前缀的判定器。 -/
structure ExtDecider where
  run : CSATInst → List Bool → Bool
  time : CSATInst → List Bool → Nat
  correct : ∀ (c : CSATInst) (p : List Bool), p.length ≤ c.n →
    (run c p = true ↔ SatExt c p)

/-- 走一位：问「`p ++ [false]` 还能不能延伸」，能就走 false，否则走 true。 -/
def step (D : ExtDecider) (c : CSATInst) (p : List Bool) : List Bool :=
  if D.run c (p ++ [false]) then p ++ [false] else p ++ [true]

/-- 逐位定赋值。 -/
def finder (D : ExtDecider) : Nat → CSATInst → List Bool
  | 0, _ => []
  | k + 1, c => step D c (finder D k c)

/-- 对应代价：每次一步询问 + 常数。 -/
def finderTime (D : ExtDecider) : Nat → CSATInst → Nat
  | 0, _ => 0
  | k + 1, c => finderTime D k c + D.time c (finder D k c) + 2

/-- 走一位后的长度。 -/
theorem finder_len (D : ExtDecider) : ∀ (k : Nat) (c : CSATInst),
    (finder D k c).length = k
  | 0, _ => rfl
  | k + 1, c => by
      show (step D c (finder D k c)).length = k + 1
      unfold step
      by_cases h : D.run c (finder D k c ++ [false]) = true
      · rw [if_pos h]
        simp [List.length_append, finder_len D k c]
      · rw [if_neg h]
        simp [List.length_append, finder_len D k c]

/-- 前缀延伸的长度事实：同长前缀即相等。 -/
theorem extends_eq_of_length {p x : List Bool} (h : Extends p x)
    (hpx : p.length = x.length) : p = x := by
  obtain ⟨t, ht⟩ := h
  have hlen : t.length = 0 := by
    rw [ht, List.length_append] at hpx
    omega
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero hlen
  rw [ht, ht0, List.append_nil]

/-- 「空前缀可延伸」就是「可满足」。 -/
theorem satExt_nil (c : CSATInst) : SatExt c [] ↔ Satisfiable c := by
  unfold SatExt Satisfiable Extends
  constructor
  · rintro ⟨x, hx, ⟨t, ht⟩, he⟩
    exact ⟨x, hx, he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, ⟨x, by simp⟩, he⟩

/-- **核心不变量**：只要实例可满足，`k` 位之后的任何一步前缀都仍可延伸。 -/
theorem finder_sat (D : ExtDecider) (c : CSATInst) (h : Satisfiable c) :
    ∀ (k : Nat), k ≤ c.n → SatExt c (finder D k c)
  | 0, _ => (satExt_nil c).mpr h
  | k + 1, hk => by
      have hk' : k ≤ c.n := by omega
      have hp : SatExt c (finder D k c) := finder_sat D c h k hk'
      have hlen : (finder D k c).length = k := finder_len D k c
      obtain ⟨x, hx, ⟨t, ht⟩, he⟩ := hp
      -- `|t| = n - k ≥ 1`，故 `t = b :: t'`
      have htlen : t.length = c.n - k := by
        rw [ht, List.length_append, hlen] at hx
        omega
      have htne : t ≠ [] := by
        intro h0
        rw [h0] at htlen
        simp at htlen
        omega
      obtain ⟨b, t', hbt⟩ := List.exists_cons_of_ne_nil htne
      have hx' : x = (finder D k c ++ [b]) ++ t' := by
        rw [ht, hbt, List.append_assoc]
        rfl
      show SatExt c (step D c (finder D k c))
      unfold step
      by_cases hrun : D.run c (finder D k c ++ [false]) = true
      · rw [if_pos hrun]
        -- 判定器说 `++ [false]` 可延伸
        exact (D.correct c (finder D k c ++ [false]) (by
          simp [List.length_append, hlen]; omega)).mp hrun
      · rw [if_neg hrun]
        -- 走 true：由 `b = true`（`false` 会与 `run = false` 矛盾）
        have hbf : b = true := by
          cases b with
          | false =>
            exfalso
            have hsat : SatExt c (finder D k c ++ [false]) :=
              ⟨x, hx, ⟨t', hx'⟩, he⟩
            have : D.run c (finder D k c ++ [false]) = true :=
              (D.correct c (finder D k c ++ [false]) (by
                simp [List.length_append, hlen]; omega)).mpr hsat
            exact hrun this
          | true => rfl
        rw [hbf] at hx'
        exact ⟨x, hx, ⟨t', hx'⟩, he⟩

/-- 用找见证来做判定：取出 `n` 位前缀后直接求值。 -/
def finderDecide (D : ExtDecider) (c : CSATInst) : Bool :=
  c.eval (finder D c.n c)

/-- **自归约定理（无条件）**：`finderDecide` 也判 CSAT。 -/
theorem finderDecide_correct (D : ExtDecider) (c : CSATInst) :
    finderDecide D c = true ↔ Satisfiable c := by
  constructor
  · intro h
    exact ⟨finder D c.n c, finder_len D c.n c, h⟩
  · intro h
    have hs : SatExt c (finder D c.n c) := finder_sat D c h c.n (by omega)
    obtain ⟨x, hx, hpre, he⟩ := hs
    have hp : (finder D c.n c).length = c.n := finder_len D c.n c
    have hpx : finder D c.n c = x := extends_eq_of_length hpre (by rw [hp, hx])
    show c.eval (finder D c.n c) = true
    rw [hpx]
    exact he

/-- 代价账：每步 ≤ `τ + 2`，`n` 步总共 ≤ `n * (τ + 3)`。 -/
theorem finderTime_le (D : ExtDecider) (τ : Nat)
    (hτ : ∀ (c : CSATInst) (p : List Bool), D.time c p ≤ τ) :
    ∀ (k : Nat) (c : CSATInst), finderTime D k c ≤ k * (τ + 3)
  | 0, _ => Nat.zero_le _
  | k + 1, c => by
      have ih : finderTime D k c ≤ k * (τ + 3) := finderTime_le D τ hτ k c
      have hstep : D.time c (finder D k c) ≤ τ := hτ c (finder D k c)
      show finderTime D k c + D.time c (finder D k c) + 2 ≤ (k + 1) * (τ + 3)
      rw [Nat.succ_mul]
      omega

/-- 前缀的**可计算**判定：在全部 `2^n` 个赋值里找 `p` 的延伸且求值为真。 -/
def extCheck (c : CSATInst) (p : List Bool) : Bool :=
  (allBools c.n).any (fun x => (x.take p.length == p) && c.eval x)

/-- 「`x` 截到 `|p|` 得 `p`」等价于「`p` 是 `x` 的前缀」（在 `|p| ≤ |x|` 时）。 -/
theorem take_eq_iff_extends {p x : List Bool} (hp : p.length ≤ x.length) :
    x.take p.length = p ↔ Extends p x := by
  constructor
  · intro h
    refine ⟨x.drop p.length, ?_⟩
    have htad := List.take_append_drop p.length x
    rw [h] at htad
    exact htad.symm
  · rintro ⟨t, ht⟩
    rw [ht]
    exact List.take_left

/-- `extCheck` 正确：把「暴力枚举 + 前缀过滤」翻译成 `SatExt`。 -/
theorem extCheck_correct (c : CSATInst) (p : List Bool) (_hp : p.length ≤ c.n) :
    extCheck c p = true ↔ SatExt c p := by
  unfold extCheck SatExt
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hb⟩
    have hlen : x.length = c.n := (mem_allBools c.n x).mp hx
    rw [Bool.and_eq_true] at hb
    obtain ⟨hbeq, hev⟩ := hb
    have htake : x.take p.length = p := beq_iff_eq.mp hbeq
    exact ⟨x, hlen, (take_eq_iff_extends (by omega)).mp htake, hev⟩
  · rintro ⟨x, hlen, hpre, hev⟩
    refine ⟨x, (mem_allBools c.n x).mpr hlen, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr ((take_eq_iff_extends (by omega)).mpr hpre), hev⟩

/-- 用暴力 `extCheck` 当前缀判定器：接口的**非空实例**。 -/
def toyBruteDecider : ExtDecider where
  run := extCheck
  time := fun c _ => bruteWork c
  correct := extCheck_correct

/-- 具体数字：`n = 2` 时找见证只问 `2` 次（若每次询问花 1 步），暴力要 `2^2 = 4` 次求值。
    注意：这里 `toyBruteDecider` 的每次询问本身是 `2^n` 的（所以总账是 `n·2^n`）；
    `n` vs `2^n` 的对比是**询问次数**，不是本玩具的总时间。 -/
def toyEval : List Bool → Bool := fun x => x == [true, false]

#eval (finder toyBruteDecider 2 ⟨2, toyEval, 3⟩)
#eval (finder toyBruteDecider 10 ⟨10, fun x => x == List.replicate 10 true, 4⟩)

/-! ## §5 Containment 接口与它的非空性 -/

abbrev BinLang : Type := List Bool → Prop

/-- 电路类的最小接口（同 `RouteWilliams.lean` 的口径：按长度分层）。 -/
structure CircuitClass where
  InClass : (List Bool → Bool) → Nat → Prop
  sizeBound : Nat → Nat

/-- `L ∈ C`：每个长度上都有一个 C-电路正确计算 `L` 的限制。 -/
def SubsetC (C : CircuitClass) (L : BinLang) : Prop :=
  ∀ n : Nat, ∃ f : List Bool → Bool,
    C.InClass f n ∧ ∀ x : List Bool, x.length = n → (L x ↔ f x = true)

/-- NEXP 的单指数切片。 -/
def NEXP (NT : (Nat → Nat) → BinLang → Prop) (L : BinLang) : Prop :=
  ∃ k : Nat, NT (fun n => 2 ^ (n + k + 1)) L

/-- `NEXP ⊆ C`。 -/
def NEXPSubsetC (NT : (Nat → Nat) → BinLang → Prop) (C : CircuitClass) : Prop :=
  ∀ L : BinLang, NEXP NT L → SubsetC C L

/-- **任务书要的 CSAT 定义**：`C` 类电路在 `n` 个变量上的可满足性问题。 -/
def CSAT (C : CircuitClass) (n : Nat) : Prop :=
  ∃ f : List Bool → Bool, C.InClass f n ∧
    ∃ x : List Bool, x.length = n ∧ f x = true

/-- 实例化的接口：给定实例的 `eval` 落在 `C` 里，它就是一个 `C`-CSAT 查询。 -/
theorem csat_of_inst {C : CircuitClass} {c : CSATInst}
    (hmem : C.InClass c.eval c.n) (h : Satisfiable c) : CSAT C c.n :=
  ⟨c.eval, hmem, h⟩

/-- 恒真类（玩具，不是 P/poly 的模型）。 -/
def topClass : CircuitClass := ⟨fun _ _ => True, fun _ => 0⟩

/-- `NEXP ⊆ topClass` **无条件成立** —— 说明 §5 的前提不是空的，
    同时说明「containment」本身并不蕴含任何算法（`topClass` 的成员关系是平凡的）。 -/
theorem nexpSubsetC_top (NT : (Nat → Nat) → BinLang → Prop) :
    NEXPSubsetC NT topClass := by
  intro L _
  intro n
  classical
  refine ⟨fun x => decide (L x), trivial, ?_⟩
  intro x _
  simp

/-! ## §6 硬障碍：**纯枚举**易见证到不了 `2^n / n^ω`

这是本文件对任务书方向最重要的一条修正，而且它是纯算术、可机器检验的：

Williams 式论证把「NEXP ⊆ C」变成算法的唯一自然办法，是**枚举**所有「易见证」
（= 小 C-电路的真值表）。若该类电路在长度 `n` 上的描述长度是 `κ(n)`，
候选数就是 `2^{κ(n)}`。只要 `κ(n) ≥ n`（多项式规模电路必然如此），
`2^{κ} ≥ 2^n` 就已经**严格大于**目标时间 `2^n/(n+2)^s`：

    枚举候选数 * 每个候选的检查代价  ≥  2^κ  ≥  2^n  >  2^n/(n+2)^s .

所以纯枚举版本**不可能**给出任务书要的界。真要拿到 `2^n/n^ω`，必须绕过「把真值表
物化再检查」，改用 succinct refutation 电路 + 一个**真的 sub-2^n 的 C-SAT 算法**
（Williams 2011 的 50 页技术核心）。这就是「硬的那一半」，也正是本文件不做的那半。 -/

/-- **枚举障碍**：`κ ≥ n` 且 `s ≥ 1` 时，`2^κ` 不可能是 `2^n/(n+2)^s` 的子界。 -/
theorem enumeration_obstruction (n κ s : Nat) (hκ : n ≤ κ) (hs : 1 ≤ s) :
    ¬ (2 ^ κ ≤ 2 ^ n / (n + 2) ^ s) := by
  have hpow : 2 ^ n ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  have hlt : 2 ^ n / (n + 2) ^ s < 2 ^ n := saving_lt_two_pow n s hs
  omega

-- 具体数字：`n = 10, κ = 10, s = 1`：界是 `1024 / 144 = 7`，而枚举至少 `1024`。
example : 2 ^ 10 / (10 + 2) ^ 2 = 7 := by decide
example : ¬ (2 ^ 10 ≤ 2 ^ 10 / (10 + 2) ^ 2) := by decide
#eval (2 ^ 10 / (10 + 2) ^ 2, 2 ^ 10)
#eval (2 ^ 20 / (20 + 2) ^ 2, 2 ^ 20)

/-! ## §7 可证的「反向」陈述：暴力达不到节省界（将来接 Williams 反证用）

Williams 的反证要的是：**没有** sub-2^n 的算法 ⇒ 下界。它的第一步是「暴力不是那样的算法」。
这条在这里是**无条件定理**（不是假设），可以精确陈述成下面这个样子。 -/

/-- 暴力算法**可证地**不满足任何 `2^n/(n+2)^s` 的界（`s ≥ 1`）。 -/
theorem brute_not_withinSaving (s : Nat) (hs : 1 ≤ s) :
    ¬ WithinSaving s bruteAlg := by
  intro h
  -- 取 `n = 0`、`size = 0` 的实例：暴力 = `2^0 = 1`，界 = `1 / 2^s = 0`。
  have h0 : bruteWork ⟨0, fun _ => true, 0⟩ ≤ 2 ^ (0 : Nat) / (0 + 2) ^ s := by
    simpa [bruteAlg] using h ⟨0, fun _ => true, 0⟩
  have hb : bruteWork ⟨0, fun _ => true, 0⟩ = 1 := by decide
  have hz : 2 ^ (0 : Nat) / (0 + 2) ^ s = 0 := by
    have h1 : 1 < 2 ^ s :=
      Nat.one_lt_pow (n := s) (a := 2) (by omega) (by decide)
    show 1 / 2 ^ s = 0
    exact Nat.div_eq_of_lt h1
  rw [hb, hz] at h0
  omega

/-- 逆否形态（**精确陈述**，供将来接 Williams 反证）：
    若「每个成功算法都必须与暴力不同」（本文件已证 `brute_not_withinSaving`），
    且存在一个达到节省界的算法，则任务书那条蕴含的**算法端**成立。
    注意：这条是纯逻辑的 modus ponens，它的**全部内容**在前提里；
    本文件不把这种形态当成果 —— 列在这里只是把接口钉死。 -/
theorem saving_alg_ne_brute {s : Nat} {A : CSATAlg}
    (h : WithinSaving s A) (hs : 1 ≤ s) : A.time ≠ bruteAlg.time := by
  intro heq
  apply brute_not_withinSaving s hs
  intro c
  have hc : A.time c = bruteAlg.time c := congrFun heq c
  rw [← hc]
  exact h c

/-! ## §8 诚实边界（逐条）

1. **任务书方向不是无条件定理**（原因见文件头 1.）；本文件没有伪造它。
   真正的无条件 Williams 引擎在 `RouteWilliams3.williams_acc0`（算法 + EW + 层级 ⇒ 下界）。
2. **本文件真正无条件证完的**：§1 枚举恰当性；§2 暴力正确 + 精确代价；
   §3 接口非空 + 「节省界 ⇒ 非平凡」；§4 判定⇒找见证（`n` 次调用，成本 `n(τ+3)`）；
   §5 containment 接口非空（`topClass`）；§6 枚举障碍（`κ ≥ n` 时纯枚举必败）；
   §7 暴力达不到节省界 + 逆否形态。
3. **缺口（精确写法）**：把 `NEXP ⊆ C`（`C` 为 `2^{o(n)}` 可求值的类）变成
   `2^n/n^ω` 算法，需要：
   (a) IKW 的**构造版**：NEXP 的见证可取自「小 C-电路真值表」，且描述可枚举、可短编码；
   (b) Williams 的 succinct refutation：把「该真值表不是见证」压成一个小 C-电路；
   (c) 一个**真的** sub-2^n 的 C-SAT 算法（= 任务书说的「硬的那半」）。
   §6 证明 (a) 单独不够：`κ ≥ n` 时枚举本身就超过目标界。所以缺口不是「再试一次枚举」。
4. **强度比较**：若把 (a)(b)(c) 打包成假设 `H`，则 `H ⇒ 结论`；但 `H` **严格强于**
   `NEXP ⊆ C`（`NEXP ⊆ C` 只给非一致电路，`H` 给可枚举的短描述 + 算法）。
   把 `H` 写成 `NEXP ⊆ C → 结论` 就是 `RouteWilliams.EasyWitness` 那种「结论换皮」，
   本文件刻意不这么做。
-/

end PvsNP

#print axioms PvsNP.mem_allBools
#print axioms PvsNP.allBools_length
#print axioms PvsNP.bruteCSAT_correct
#print axioms PvsNP.bruteWork_eq
#print axioms PvsNP.nontrivial_of_withinSaving
#print axioms PvsNP.finder_len
#print axioms PvsNP.finderDecide_correct
#print axioms PvsNP.finderTime_le
#print axioms PvsNP.nexpSubsetC_top
#print axioms PvsNP.enumeration_obstruction
#print axioms PvsNP.brute_not_withinSaving
#print axioms PvsNP.saving_alg_ne_brute
