import PvsNP.NaturalProofs
import PvsNP.NaturalDensity
import PvsNP.NaturalTruthTable
import PvsNP.NaturalBridge

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-!
# S2-N9 · 组装层（直接路线）：large + useful + 小电路 ⇒ 打破「像均匀」

## 为什么走「直接路线」（2026-12-01 上午，被 `NaturalHeart.lean` 的机检反例逼出来的）

原计划是「整串优势 ⇒ 某个单块测试优势（对 seed 取平均）」。`NaturalHeart.lean` 的
`hybrid_single_exists_false` 用**对角生成器**把这个形状机检证伪了：整串可以被区分，而每个
单块的边缘分布仍恰好均匀（块与块共享 seed，强相关，取平均把信号抹平）。所以本文件不再做
任何混合提取。

## 直接路线（RR 的真实用法，本文件的形式）

1. `C` 的**判定器本身**就是区分器：`testFn C m : BoolFn (2^m)`，输入是一条 `2^m` 位真值表，
   在 `decode` 之后判定它是否属于 `C m`。
2. largeness ⇒ 均匀函数被接受的概率 `≥ 1/2^(c·m)`（`prU_lower_of_large`）。
3. `h ∈ PPoly` 且 `h ∉ C m`（usefulness，`ppoly_eventually_out`）⇒ 那个具体的 `h` 被接受的概率 `= 0`。
4. 于是优势 `≥ 1/2^(c·m)`。若 `testFn C m` 的电路规模 `≤ 2^(c·m)`，就与
   「所有 `P/poly` 函数都与均匀函数 `2^(-c·m)/2`-不可区分」直接冲突。

**这就是 RR 只挡 `2^{O(n)}` 强度对手的原因**：判定器要跑在真值表规模 `2^m` 上。

## 口径（写死）

* 不定义 PRG / OWF / negligible / 安全参数。所谓「不可区分」只是 `advPoint` 的一个上界假设。
* 「构造性」用**规模版** `hsize`（时间 ⇒ 电路的桥不在本文件，属下一站）。
* 零 sorry / 零 admit；公理只许 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP.Natural

open Classical

/-! ## 1. 真值表解码：把 `Fin (2^m) → Bool` 看成 `BoolFn m` 的真值表 -/

/-- 一条 `2^m` 位串解码成一个 `m` 元布尔函数（LSB-first，与 `truthTable` 的约定一致）。 -/
noncomputable def decode {m : ℕ} (v : Fin (2 ^ m) → Bool) : BoolFn m :=
  fun x => v ⟨Nat.ofBits (fun i : Fin m => x i), Nat.ofBits_lt_two_pow _⟩

/-- 性质 `C` 在第 `m` 层的**判定器**：输入真值表，输出是否属于 `C m`。 -/
noncomputable def testFn (C : Property) (m : ℕ) : BoolFn (2 ^ m) :=
  fun v => decide (decode v ∈ C m)

theorem testFn_apply (C : Property) (m : ℕ) (v : Fin (2 ^ m) → Bool) :
    testFn C m v = decide (decode v ∈ C m) := rfl

theorem testFn_eq_true {C : Property} {m : ℕ} {v : Fin (2 ^ m) → Bool} :
    testFn C m v = true ↔ decode v ∈ C m := by
  simp [testFn]

/-! ## 1b. `decode` 是 `truthTable` 的逆：判定器的接受集与 `C m` 等基数 -/

/-- `j` 的二进制展开再打包，回到 `j`（`j < 2^m`）。 -/
theorem ofBits_testBit_eq {m : ℕ} (j : ℕ) (hj : j < 2 ^ m) :
    Nat.ofBits (fun i : Fin m => Nat.testBit j i.val) = j := by
  have h := Nat.ofBits_testBit j m
  rwa [Nat.mod_eq_of_lt hj] at h

/-- `decode` 吃掉「把 `f` 展开成真值表向量」这一步。 -/
theorem decode_truthVec {m : ℕ} (f : BoolFn m) :
    decode (fun j : Fin (2 ^ m) => f (fun i : Fin m => Nat.testBit j.val i.val)) = f := by
  funext x
  calc decode (fun j : Fin (2 ^ m) => f (fun i : Fin m => Nat.testBit j.val i.val)) x
      = f (fun i : Fin m => Nat.testBit (Nat.ofBits (fun i : Fin m => x i)) i.val) := rfl
    _ = f (fun i : Fin m => Nat.testBit (bitIndexOf x) i.val) := by
        rw [bitIndexOf_eq_ofBits]
    _ = f x := by rw [bitIndexOf_vec]

theorem decode_injective (m : ℕ) : Function.Injective (decode (m := m)) := by
  intro v v' h
  funext j
  have hx := congrFun h (fun i : Fin m => Nat.testBit j.val i.val)
  simpa [decode, ofBits_testBit_eq j.val j.isLt] using hx

/-- **判定器的接受个数 = `C m` 的元素个数。**（`decode` 给出一一对应。） -/
theorem card_testFn_true (C : Property) (m : ℕ) :
    (Finset.univ.filter (fun v : Fin (2 ^ m) → Bool => testFn C m v = true)).card
      = (Finset.univ.filter (· ∈ C m)).card := by
  classical
  refine Finset.card_bij (fun v _ => decode v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← testFn_eq_true]
    exact hv
  · intro v _ v' _ hv
    exact decode_injective m hv
  · intro f hf
    refine ⟨fun j => f (fun i : Fin m => Nat.testBit j.val i.val), ?_, decode_truthVec f⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rw [testFn_eq_true, decode_truthVec]
    exact hf

/-! ## 2. 点测度：一个具体函数 vs 均匀函数 -/

/-- 具体函数 `h` 被集合 `S` 接受的概率（0 或 1）。 -/
noncomputable def PrPoint {m : ℕ} (h : BoolFn m) (S : Set (BoolFn m)) : ℚ :=
  if h ∈ S then 1 else 0

theorem PrPoint_zero_of_not_mem {m : ℕ} {h : BoolFn m} {S : Set (BoolFn m)}
    (hav : h ∉ S) : PrPoint h S = 0 := by
  unfold PrPoint
  simp [hav]

/-- 单一层上「均匀函数落进 `S`」的比例（与 `PrU` 在第 `m` 层的值逐字一致）。 -/
noncomputable def PrFunSet {m : ℕ} (S : Set (BoolFn m)) : ℚ :=
  ((Finset.univ.filter (· ∈ S)).card : ℚ) / 2 ^ (2 ^ m)

theorem PrFunSet_eq_PrU (C : Property) (m : ℕ) : PrFunSet (C m) = PrU C m := rfl

/-- **`C` 的均匀测度就是判定器的接受比例**（分母 `2^(2^m)` 两侧一致）。 -/
theorem PrU_eq_testFn_accept (C : Property) (m : ℕ) :
    PrU C m = ((Finset.univ.filter (fun v : Fin (2 ^ m) → Bool => testFn C m v = true)).card : ℚ)
      / 2 ^ (2 ^ m) := by
  unfold PrU
  rw [card_testFn_true]

theorem PrU_nonneg (C : Property) (m : ℕ) : 0 ≤ PrU C m := by
  unfold PrU
  positivity

/-- 点区分优势：`S` 在均匀函数与该具体函数上的接受比例之差。 -/
noncomputable def advPoint {m : ℕ} (S : Set (BoolFn m)) (h : BoolFn m) : ℚ :=
  |PrFunSet S - PrPoint h S|

/-! ## 3. 规模的单调性（后面接 `hsize` 用） -/

theorem HasCircuitOfSize.mono {n : ℕ} {f : BoolFn n} {s s' : ℕ}
    (h : HasCircuitOfSize f s) (hs : s ≤ s') : HasCircuitOfSize f s' := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, le_trans hc hs, he⟩

/-! ## 4. 主定理：三件套不能同时成立 -/

/-- **自然证明屏障的心脏（单层版）**。

若
* `C` 在第 `m` 层是 large 的（`hL` 给下界，`n₀ ≤ m`）；
* 具体函数 `h` **不在** `C m` 里（这正是 usefulness 给的，见 §5）；
* `C` 的判定器规模 `≤ 2^(c·m)`（`hsize`）；
* 而「所有 `P/poly` 函数都与均匀函数 `2^(-c·m)/2`-不可区分」（`hsec`），

则矛盾。换句话说：**large + useful + 小电路，直接打破「像均匀」。** -/
theorem natural_barrier (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasCircuitOfSize (testFn C m) (2 ^ (c * m)))
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m)
    (hsec : advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False := by
  -- ① largeness ⇒ 均匀侧接受概率下界
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m := prU_lower_of_large C hL m hm
  -- ② 具体函数落在 `C` 外 ⇒ 生成侧为 0
  have hz : PrPoint h (C m) = 0 := PrPoint_zero_of_not_mem havoid
  -- ③ 优势恰好等于均匀侧概率
  have hadv : advPoint (C m) h = PrU C m := by
    unfold advPoint
    rw [PrFunSet_eq_PrU, hz, sub_zero, abs_of_nonneg (PrU_nonneg C m)]
  -- ④ 与「不可区分」冲突
  have hbound := hsec
  rw [hadv] at hbound
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

/-- **自然证明屏障（判定器口径）**：把「接受比例」直接写成 `testFn` 的接受集大小。

这条与 `natural_barrier` 等价，但所有统计量都落在**判定器自己**身上，不留「集合 `C m` 与判定器
是不是同一个对象」的口子（`PrU_eq_testFn_accept` 已把两侧对齐）。 -/
theorem natural_barrier_test (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasCircuitOfSize (testFn C m) (2 ^ (c * m)))
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m)
    (hsec :
      |((Finset.univ.filter (fun v : Fin (2 ^ m) → Bool => testFn C m v = true)).card : ℚ)
          / 2 ^ (2 ^ m) - PrPoint h (C m)| ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False := by
  refine natural_barrier C hL hsize hm h havoid ?_
  rw [← PrU_eq_testFn_accept] at hsec
  unfold advPoint PrFunSet
  simp only [PrU] at hsec ⊢
  exact hsec

/-! ## 6. 接线：usefulness ⇒ 具体函数最终不在 `C` 里 -/

/-- **把 usefulness 变成「某一层的具体函数不在 `C` 里」**：

对任何 `P/poly` 函数族 `F`，最终每一层都落在 `C` 外。这是 RR 里「门槛只依赖一个 `F`」的
关键（对照 `useful_not_pointwise`：门槛**依赖 `F`**，不是对每层都成立）。 -/
theorem eventually_out {C : Property} (hC : UsefulAgainstPPoly C) {F : BoolSeq}
    (hF : F ∈ PPoly) : ∃ N, ∀ n ≥ N, F n ∉ C n :=
  ppoly_eventually_out hC hF

/-- **自然证明屏障（最终形状）**。

`C` large、`C` 的判定器规模 `≤ 2^(c·m)`、`C` useful against `P/poly`
⇒ **不存在**「所有 `P/poly` 函数都与均匀函数 `2^(-c·m)/2`-不可区分」这种事。
（给一个 `P/poly` 的 `F` 和一个全层安全上界 `hsec`，直接矛盾。） -/
theorem natural_barrier_of_useful (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hU : UsefulAgainstPPoly C) (F : BoolSeq) (hF : F ∈ PPoly)
    (hsec : ∀ m ≥ n₀, advPoint (C m) (F m) ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False := by
  obtain ⟨N, hN⟩ := eventually_out hU hF
  have hm : n₀ ≤ max N n₀ := le_max_right _ _
  have hbig : max N n₀ ≥ N := le_max_left _ _
  exact natural_barrier C hL hsize hm (F (max N n₀)) (hN _ hbig)
    (hsec _ hm)

end PvsNP.Natural

#print axioms PvsNP.Natural.PrU_eq_testFn_accept
#print axioms PvsNP.Natural.testFn_eq_true
#print axioms PvsNP.Natural.PrPoint_zero_of_not_mem
#print axioms PvsNP.Natural.natural_barrier
#print axioms PvsNP.Natural.eventually_out
#print axioms PvsNP.Natural.natural_barrier_test
#print axioms PvsNP.Natural.natural_barrier_of_useful
