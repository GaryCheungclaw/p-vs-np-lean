/-
S2-N28 · 端到端接口：`Constructive` + 具名桥 ⇒ `hsizeD` ⇒ 自然证明屏障（DAG 口径）

## 这个文件干什么（先说清楚口径，再给定理）

桥（`P ⊆ P/poly` 的 **时间 ⇒ DAG 规模** 那一步）还没做完。本文件把缺口**定死成一个
具名假设**，再把它接到 `NaturalSecureDag.natural_barrier_secure_dag` 上，得到最终形状：

* §1 `TestHasSmallDag C c`：`testFn C m` 有 `2^(c·m)` 规模的 DAG（屏障要的形状）。
  `PolyTimeBridge C k`：`testFn C m` 有 `(2^m)^k + k` 规模的 DAG（桥要的形状）。
  两者之间的**规模记账**（`poly_to_exp` + 更贴切的 `(2^m)^k + k ≤ 2^((k+1)·m)`）在本文件证完。
* §2 从 `Constructive` 走到桥门口：`testFn C m v = decide (truthTable (decode v) ∈ L)`，
  并且 `truthTable (decode v) = List.ofFn v` —— 也就是说判定器就是那个多项式时间语言 `L`
  **作用在输入向量 `v` 本身上**。**到这一步为止全部机器核验**；缺的只剩「TM 时间 ⇒ DAG 规模」。
* §3 端到端：`no_natural_proof_dag`（large + 桥 + 尺寸敏感安全 + useful ⇒ False）、
  `no_natural_property_dag`（`NaturalAgainstPPoly` 包装）、
  以及 `natural_barrier_dag_closed`（`NaturalAgainstPPoly` + `PolyTimeBridge` + 0 层补丁 +
  `c = k+1` 的安全 ⇒ False）。

## `P` 的实际定义（抄自 `PvsNP/Complexity.lean`，注意时间指数怎么写）

```
def DecidesInTime {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (L : Language) (T : ℕ → ℕ) : Prop :=
  ∀ x : List Bool, M.haltsWithin x (T x.length) ∧ (M.acceptsAt x (T x.length) ↔ x ∈ L)

def PolyTimeDecides {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (L : Language) : Prop :=
  ∃ p : ℕ[X], DecidesInTime M L (fun n => p.eval n)

def P : Set Language :=
  {L | ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (M : TM Q Γ),
    PolyTimeDecides M L}
```

**结论：`P` 里没有显式指数 `k`，时间界是任意多项式 `p : ℕ[X]` 的 `p.eval n`。**
所以「桥要的 `(2^m)^k + k`」这个 `k` **无法从 `P` 的定义里读出来**，只能作为桥自己的参数
（下面 `PolyTimeBridge C k` 的第一参数就是它）。这也正是桥必须单独做的原因。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.NaturalProofs
import PvsNP.NaturalBarrier
import PvsNP.NaturalSecureDag
import PvsNP.SizeArith

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel

/-! ## §1 具名桥假设与其规模记账 -/

/-- **屏障要的形状**：性质 `C` 的判定器（输入一条 `2^m` 位真值表）有 `2^(c·m)` 规模的 DAG。

`natural_barrier_secure_dag` 的第一个规模假设 `hsizeD` 就逐字是这个谓词。 -/
def TestHasSmallDag (C : Property) (c : ℕ) : Prop :=
  ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m))

/-- **桥（待证）**：判定器作为 `2^m` 元布尔函数，有 `(2^m)^k + k` 规模的 DAG。
这一条就是 `P ⊆ P/poly` 在 `testFn` 上的落地形状；`k` 是桥自己的多项式次数
（`P` 的定义里没有显式次数，见文件头）。 -/
def PolyTimeBridge (C : Property) (k : ℕ) : Prop :=
  ∀ m, HasDagCircuitOfSize (testFn C m) ((2 ^ m) ^ k + k)

/-- `TestHasSmallDag` 对 `c` 单调（指数变大 ⇒ 规模上界变松）。 -/
theorem TestHasSmallDag.mono {C : Property} {c c' : ℕ} (hc : c ≤ c')
    (h : TestHasSmallDag C c) : TestHasSmallDag C c' := by
  intro m
  exact PvsNP.SizeArith.hasDagCircuitOfSize_mono (h m)
    (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right m hc))

/-- **本卡的实质算术**：`(2^m)^k + k ≤ 2^((k+1)·m)`（`m ≥ 1`）。

注意 `SizeArith.poly_to_exp` 是**按元数**记的：`n^k + k ≤ 2^((k+1)·n)`，这里 `n = 2^m`，
给出的是 `2^((k+1)·2^m)`——比屏障要的 `2^((k+1)·m)` **松**。屏障要的是 `m` 版，
所以这里直接用同一个思路（`m ≤ 2^m`、`k ≤ 2^k`）把指数收小一档。 -/
theorem two_pow_pow_add_le (k m : ℕ) (hm : 1 ≤ m) :
    (2 ^ m) ^ k + k ≤ 2 ^ ((k + 1) * m) := by
  have h1 : (2 ^ m) ^ k = 2 ^ (k * m) := by
    rw [← pow_mul, Nat.mul_comm]
  have hkm : k ≤ k * m := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * m := Nat.mul_le_mul_left k hm
  have h2 : k ≤ 2 ^ (k * m) :=
    le_trans (PvsNP.SizeArith.le_two_pow_all k)
      (pow_le_pow_right' (a := 2) (by norm_num) hkm)
  have h3 : 2 ^ (k * m) + 2 ^ (k * m) = 2 ^ (k * m + 1) := by
    rw [← two_mul, mul_comm, ← pow_succ]
  calc (2 ^ m) ^ k + k ≤ 2 ^ (k * m) + 2 ^ (k * m) := by
        rw [h1]; exact Nat.add_le_add_left h2 _
    _ = 2 ^ (k * m + 1) := h3
    _ ≤ 2 ^ ((k + 1) * m) := by
        apply pow_le_pow_right' (a := 2) (by norm_num)
        rw [add_mul, one_mul]
        omega

/-- **桥 ⇒ 屏障要的形状（`m ≥ 1`）**：`(2^m)^k + k` 规模 ⇒ `2^((k+1)·m)` 规模。 -/
theorem polyTimeBridge_to_smallDag (C : Property) (k : ℕ) (h : PolyTimeBridge C k) :
    ∀ m, 1 ≤ m → HasDagCircuitOfSize (testFn C m) (2 ^ ((k + 1) * m)) := by
  intro m hm
  exact PvsNP.SizeArith.hasDagCircuitOfSize_mono (h m) (two_pow_pow_add_le k m hm)

/-- 直接用 `SizeArith.poly_to_exp` 的**按元数**版本（`n = 2^m`）：
`(2^m)^k + k` ⇒ `2^((k+1)·2^m)`。这条比上一条松（`(k+1)·m ≤ (k+1)·2^m`），
保留是为了把 `poly_to_exp` 这根线接上。 -/
theorem polyTimeBridge_to_arity (C : Property) (k : ℕ) (h : PolyTimeBridge C k) (m : ℕ) :
    HasDagCircuitOfSize (testFn C m) (2 ^ ((k + 1) * 2 ^ m)) :=
  PvsNP.SizeArith.poly_to_exp (f := testFn C m) (k := k) (h m)

/-- **桥 ⇒ `TestHasSmallDag C (k+1)`**：唯一补丁是 `m = 0` 那一层
（`2^((k+1)·0) = 1`，而桥在 `m = 0` 只承诺 `1 + k` 规模）。`m ≥ 1` 全部由 §1 的算术覆盖。 -/
theorem testHasSmallDag_of_polyBridge (C : Property) (k : ℕ) (h : PolyTimeBridge C k)
    (h0 : HasDagCircuitOfSize (testFn C 0) 1) : TestHasSmallDag C (k + 1) := by
  intro m
  cases m with
  | zero => simpa using h0
  | succ m => exact polyTimeBridge_to_smallDag C k h (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

/-! ## §2 从 `Constructive` 走到桥门口（这一段全部机器核验） -/

/-- 真值表向量的「第 `j` 行」：`decode` 的左逆（`decode_truthVec` 的镜像）。 -/
theorem decode_testBit_vec {m : ℕ} (v : Fin (2 ^ m) → Bool) (j : Fin (2 ^ m)) :
    decode v (fun i : Fin m => Nat.testBit j.val i.val) = v j :=
  congrArg v (Fin.ext (ofBits_testBit_eq j.val j.isLt))

/-- `decode` 是「真值表向量化」的可逆映射：把向量按 `truthTable` 的口径排成表，就是它本身。 -/
theorem truthTable_decode {m : ℕ} (v : Fin (2 ^ m) → Bool) :
    truthTable (decode v) = List.ofFn v := by
  rw [PvsNP.Natural.truthTable_eq_ofFn]
  exact congrArg List.ofFn (funext fun j => decode_testBit_vec v j)

/-- **判定器 = 真值表语言成员判定**：`Constructive` 给的 `L` 作用在 `decode v` 的真值表上，
与 `testFn C m v` 逐字相同。

这就是「同一台机器」在真值表口径上的说法：`testFn C m` 不是新对象，
它是 `L` 的指示函数在 `2^m` 位输入上的样子。 -/
theorem testFn_eq_decider {C : Property} {L : Language}
    (hL : ∀ n (f : BoolFn n), truthTable f ∈ L ↔ f ∈ C n)
    (m : ℕ) (v : Fin (2 ^ m) → Bool) :
    testFn C m v = decide (truthTable (decode v) ∈ L) := by
  rw [Bool.eq_iff_iff, testFn_eq_true, decide_eq_true_iff]
  exact (hL m (decode v)).symm

/-- **判定器直接吃输入向量**：把 `truthTable_decode` 代进上一条，
`testFn C m v = decide (List.ofFn v ∈ L)` —— 桥上要模拟的那台机器，
输入就是向量 `v`（长度 `2^m`）本身。

到这一步为止：「`L ∈ P`」⇒「`testFn C m` 就是某个多项式时间 TM 的接受指示函数」已经全部
机器核验。**缺的最后一步是「TM 在长度 `2^m` 的输入上至多 `p.eval (2^m)` 步 ⇒ DAG 规模
`(2^m)^k + k`」，即 `PolyTimeBridge`**（`P` 里没有显式次数 `k`，见文件头）。 -/
theorem testFn_eq_decider_list {C : Property} {L : Language}
    (hL : ∀ n (f : BoolFn n), truthTable f ∈ L ↔ f ∈ C n)
    (m : ℕ) (v : Fin (2 ^ m) → Bool) :
    testFn C m v = decide (List.ofFn v ∈ L) := by
  rw [testFn_eq_decider hL, truthTable_decode]

/-! ## §3 端到端（本卡核心） -/

/-- `Large` 的常数可以放大：`c ≤ c'` 时同一层数界在 `c'` 上仍成立。
（`no_natural_property_dag` 里 `Large` 给的 `c` 与桥给的 `k+1` 要对齐，靠这一条。） -/
theorem large_at_bigger_c {C : Property} {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    {c' : ℕ} (hc : c ≤ c') :
    ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c' * n) := by
  intro n hn
  refine le_trans (hL n hn) ?_
  exact Nat.mul_le_mul le_rfl
    (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right n hc))

/-- **自然证明屏障（端到端，DAG 口径）**：
large + 具名桥 + 尺寸敏感安全 + useful ⇒ 矛盾。

证明只有一句：`usefulness` 经 `eventually_out` 给出 `F` 在某层 `∉ C` 的见证，
在该层调用 `natural_barrier_secure_dag`（`hbridge` 正好就是它的 `hsizeD`）。 -/
theorem no_natural_proof_dag (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hbridge : TestHasSmallDag C c)
    (hsec : SecureAgainstSmallDag C c n₀)
    (hU : UsefulAgainstPPoly C) (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  obtain ⟨N, hN⟩ := eventually_out hU hF
  have hm : n₀ ≤ max N n₀ := le_max_right _ _
  have hN' : N ≤ max N n₀ := le_max_left _ _
  exact natural_barrier_secure_dag C hL (fun m => hbridge m) hsec hm
    (F (max N n₀)) (hN _ hN')

/-- **用 `NaturalAgainstPPoly` 包装**：三件事（构造性 / large / useful）从 `hNat` 里拆出来，
屏障用 `hNat` 的 `useful` 分支，`large` 的常数从上一条 `hL` 走。 -/
theorem no_natural_property_dag (C : Property) (hNat : NaturalAgainstPPoly C) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hbridge : TestHasSmallDag C c)
    (hsec : SecureAgainstSmallDag C c n₀)
    (F : BoolSeq) (hF : F ∈ PPoly) : False :=
  no_natural_proof_dag C hL hbridge hsec hNat.2.2 F hF

/-- `SecureAgainstSmallDag` 对 `n₀` 单调（门槛抬高 ⇒ 承诺变弱）。 -/
theorem SecureAgainstSmallDag.mono {C : Property} {c n₀ n₁ : ℕ}
    (h : SecureAgainstSmallDag C c n₀) (hn : n₀ ≤ n₁) :
    SecureAgainstSmallDag C c n₁ := by
  intro m hm S hS f hf
  exact h m (le_trans hn hm) S hS f hf

/-- **常数全部从 `NaturalAgainstPPoly` 里取**（不另设参数）：
`c, n₀` 来自 `Large`，`useful` 来自 `hNat`，桥与安全按 `c` 统一给出。

（`hbridge : ∀ c, ...` / `hsec : ∀ c, ...` 是「对所有常数都成立」的统一形式；
因 `TestHasSmallDag` / `SecureAgainstSmallDag` 对 `c` 单调，这等价于 `c = 0` 的那一档。） -/
theorem natural_barrier_dag_of_natural (C : Property) (hNat : NaturalAgainstPPoly C)
    (hbridge : ∀ c, TestHasSmallDag C c)
    (hsec : ∀ c, SecureAgainstSmallDag C c 0)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  obtain ⟨c, n₀, hL⟩ := hNat.2.1
  exact no_natural_property_dag C hNat hL (hbridge c)
    (SecureAgainstSmallDag.mono (hsec c) (Nat.zero_le n₀)) F hF

/-- **完全闭合的版本**：`NaturalAgainstPPoly` + `PolyTimeBridge C k`（显式次数）+ 0 层补丁
+ 统一尺寸敏感安全 ⇒ 矛盾。

`Large` 给的常数 `c₀` 与桥给的 `k+1` 对齐到 `c* = max c₀ (k+1)`（`large_at_bigger_c` /
`TestHasSmallDag.mono`）。安全假设取「对所有 `c`」的统一形式：`SecureAgainstSmallDag`
**对 `c` 不单调**（`c` 变大时测试类变大、允许优势变小），所以不能把 `c` 从 `k+1` 抬到
`c*`，只能一开始就按统一形式假设。**这是本卡的目标形状**：桥一做完，把 `PolyTimeBridge`
的证明填进来，整条就闭合。 -/
theorem natural_barrier_dag_closed (C : Property) (hNat : NaturalAgainstPPoly C) (k : ℕ)
    (hbridge : PolyTimeBridge C k)
    (h0 : HasDagCircuitOfSize (testFn C 0) 1)
    (hsec : ∀ c, SecureAgainstSmallDag C c 0)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  obtain ⟨c₀, n₀, hL₀⟩ := hNat.2.1
  have hc : c₀ ≤ max c₀ (k + 1) := le_max_left _ _
  have hkc : k + 1 ≤ max c₀ (k + 1) := le_max_right _ _
  refine no_natural_property_dag C hNat (large_at_bigger_c hL₀ hc) ?_
    (SecureAgainstSmallDag.mono (hsec (max c₀ (k + 1))) (Nat.zero_le n₀)) F hF
  exact TestHasSmallDag.mono hkc (testHasSmallDag_of_polyBridge C k hbridge h0)

/-- **`c = k+1` 的紧凑版**：如果 largeness 恰好在 `c = k+1` 上给出来
（`Large` 的常数放大只在 `k+1 ≥ c₀` 时自动成立），安全也只需在 `c = k+1` 上假设。 -/
theorem natural_barrier_dag_closed_at (C : Property) (hNat : NaturalAgainstPPoly C) (k : ℕ)
    {n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ ((k + 1) * n))
    (hbridge : PolyTimeBridge C k)
    (h0 : HasDagCircuitOfSize (testFn C 0) 1)
    (hsec : SecureAgainstSmallDag C (k + 1) n₀)
    (F : BoolSeq) (hF : F ∈ PPoly) : False :=
  no_natural_property_dag C hNat hL (testHasSmallDag_of_polyBridge C k hbridge h0) hsec F hF

end PvsNP.Natural

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.two_pow_pow_add_le
#print axioms PvsNP.Natural.polyTimeBridge_to_smallDag
#print axioms PvsNP.Natural.polyTimeBridge_to_arity
#print axioms PvsNP.Natural.testHasSmallDag_of_polyBridge
#print axioms PvsNP.Natural.decode_testBit_vec
#print axioms PvsNP.Natural.truthTable_decode
#print axioms PvsNP.Natural.testFn_eq_decider
#print axioms PvsNP.Natural.testFn_eq_decider_list
#print axioms PvsNP.Natural.large_at_bigger_c
#print axioms PvsNP.Natural.no_natural_proof_dag
#print axioms PvsNP.Natural.no_natural_property_dag
#print axioms PvsNP.Natural.SecureAgainstSmallDag.mono
#print axioms PvsNP.Natural.natural_barrier_dag_of_natural
#print axioms PvsNP.Natural.natural_barrier_dag_closed
#print axioms PvsNP.Natural.natural_barrier_dag_closed_at
