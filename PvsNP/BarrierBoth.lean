/-
S2-N63 · 合并两条无穷：`LargeInfUseful`

## 这张卡做什么

`BarrierInf.LargeInf` 与 `BarrierMenu.UsefulWeak` 各自的 `∃ n` 是**独立**取的，
不保证落在同一层——这正是 `AUDIT2_自然性质三件套.md` §C-1 记的堵点。

堵点在**陈述写法**，不在数学：把两件事塞进同一个 `∃ n`，两个无穷在定义层面就相交。

⚠️ **诚实声明**：`LargeInfUseful` 是把两个要求**合并成一条更强的前提**，
不是「两个弱化同时拿下」。它比「`LargeInf` + 完整 `Useful`」弱
（不要求 `Useful` 在整条尾巴上成立），比「完整 `Large` + `UsefulWeak`」弱
（不要求每层都大），但不等于两者同时成立。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.BarrierInf
import PvsNP.BarrierMenu

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.BarrierBoth

open PvsNP.Natural
open PvsNP.DagModel
open Classical

/-! ## §0 小工具 -/

/-- 常 `false` 族在 `P/poly` 里（`k = 0`：规模 `n^0 + 0 = 1` 的常电路）。 -/
theorem const_false_mem_PPoly : (fun (_ : ℕ) (_ : Fin _ → Bool) => false) ∈ PPoly := by
  refine ⟨0, fun n => ?_⟩
  simpa using (show HasCircuitOfSize (fun _ => false) (n ^ 0 + 0) from
    ⟨.const false, by simp [Circuit.size], rfl⟩)

/-! ## §1 定义：同一个 `n` 上「够大」且「逃出」 -/

/-- **合并两条无穷**：存在固定常数 `c`，使得对任意门槛 `N` 与任意 `P/poly` 族 `f`，
都能找到一个 `n ≥ N`，在该层 `C` 够大**且** `f` 逃出 `C`。

与 `LargeInf` + `UsefulWeak` 的区别：那里的两个 `∃ n` 各自独立，
这里**强求同一层**，所以两个无穷在定义层面就相交。 -/
def LargeInfUseful (C : Property) : Prop :=
  ∃ c : ℕ, ∀ (N : ℕ) (f : BoolSeq), f ∈ PPoly →
    ∃ n : ℕ, N ≤ n ∧ PvsNP.BarrierInf.LargeAt C c n ∧ f n ∉ C n

/-! ## §2 与已有前提的关系 -/

/-- `LargeInfUseful` ⇒ `LargeInf`（扔掉「逃出」那一半）。 -/
theorem largeInf_of_largeInfUseful {C : Property} (h : LargeInfUseful C) :
    PvsNP.BarrierInf.LargeInf C := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun N => ?_⟩
  obtain ⟨n, hn, hnL, _⟩ := hc N (fun _ _ => false) (const_false_mem_PPoly)
  exact ⟨n, hn, hnL⟩

/-- `LargeInfUseful` ⇒ `UsefulWeak`（扔掉「大」那一半）。 -/
theorem usefulWeak_of_largeInfUseful {C : Property} (h : LargeInfUseful C) :
    PvsNP.BarrierMenu.UsefulWeak C := by
  obtain ⟨c, hc⟩ := h
  intro f hf N
  obtain ⟨n, hn, _, hfn⟩ := hc N f hf
  exact ⟨n, hn, hfn⟩

/-! **反方向不成立（未机检，推理如下）**：`LargeInf` 与 `UsefulWeak` 的 `∃ n`
各自独立取，两者可以落在两个互不相交的无穷集上——例如让 `C` 在偶数层大但把
所有 `P/poly` 族在偶数层全收进来、在奇数层小但对全体 `P/poly` 族逃走。
此时两条都成立、`LargeInfUseful` 不成立。构造尚未形式化，**这里只登记，不作定理用**。 -/

/-! ## §3 终局头条：弱判定 + 无 `m = 0` 补丁 + 一条合并前提 -/

/-- **终局头条**：`ConstructiveWeak` + `LargeInfUseful` + 「从 `m ≥ 1` 起尺寸敏感安全」
+ 任意 `P/poly` 族 ⇒ 矛盾。

证明比 `BarrierInf.natural_barrier_inf` 更短：`LargeInfUseful` 直接给出
「同一层又大又逃出」，不需要先取尾巴再取层。 -/
theorem natural_barrier_both (C : Property)
    (hcon : PvsNP.BridgeOpen.ConstructiveWeak C)
    (hBoth : LargeInfUseful C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  -- 弱构造性 ⇒ 桥。
  obtain ⟨L, k, m₀, M, p, hdec, hC⟩ := hcon
  obtain ⟨K, hbridge⟩ :=
    PvsNP.BridgeOpen.polyTimeBridge_closed_exists_weak C L k m₀ M p hdec hC
  -- 合并前提 ⇒ 同一层：`n ≥ 1`（安全假设 `n₀ = 1`）、够大（常数 `c₀`）、`F` 逃出。
  obtain ⟨c₀, hc₀⟩ := hBoth
  obtain ⟨n, hn, hnL, hnU⟩ := hc₀ 1 F hF
  have hn1 : 1 ≤ n := hn
  -- 常数对齐。
  set c : ℕ := max c₀ (K + 1) with hcdef
  have hc₀le : c₀ ≤ c := le_max_left _ _
  have hKc : K + 1 ≤ c := le_max_right _ _
  have hlarge : PvsNP.BarrierInf.LargeAt C c n :=
    PvsNP.BarrierInf.largeAt_mono_c hnL hc₀le
  -- 桥 + 规模记账 ⇒ 本层判定器是小 DAG。
  have hsize : HasDagCircuitOfSize (testFn C n) (2 ^ (c * n)) :=
    PvsNP.SizeArith.hasDagCircuitOfSize_mono
      (polyTimeBridge_to_smallDag C K hbridge n hn1)
      (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right n hKc))
  -- 安全假设抬高到本层。
  have hsecn : SecureAgainstSmallDag C c n :=
    PvsNP.Natural.secure_mono (hsec c) hn1
  exact natural_barrier_secure_dag_layer C c n hlarge hsize hsecn (F n) hnU

/-! ## §4 非空泛检查 -/

/-- **`LargeInfUseful` 不是恒真式**：全函数性质不满足它
（常 `false` 在每层都在 `C` 里，永远没有逃出层）。
与 `BarrierMenu.not_usefulWeak_univ` 同一构造。 -/
theorem not_largeInfUseful_univ : ¬ LargeInfUseful (fun _ => Set.univ) := by
  intro h
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, -, -, hfn⟩ := hc 0 (fun _ _ => false) const_false_mem_PPoly
  exact hfn (Set.mem_univ _)

end PvsNP.BarrierBoth

/-! ## 公理审计 -/

#print axioms PvsNP.BarrierBoth.largeInf_of_largeInfUseful
#print axioms PvsNP.BarrierBoth.usefulWeak_of_largeInfUseful
#print axioms PvsNP.BarrierBoth.natural_barrier_both
#print axioms PvsNP.BarrierBoth.not_largeInfUseful_univ
