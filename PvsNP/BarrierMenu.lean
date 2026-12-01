/-
S2-N61 · 屏障的「选项菜单」：`Useful` 弱化版（`Large` 保持完整）

## 这张卡做什么

`AUDIT2_自然性质三件套.md` 有两条结论要一起读：

* §B：`UsefulAgainstPPoly` 的**全称强度**在证明里没被消费——只吃
  「`F ∈ PPoly` 且存在一层 `n ≥ n₀` 使 `F n ∉ C n`」。
* §C-1：`Large` 的弱化（`LargeInf`，见 `BarrierInf.lean`）与 `Useful` 的弱化
  **不能同时上**——两边给的层凑不到同一层，`C` 可以只在低层 large、`F` 只在高一层逃出。

所以本文件做**取舍版**（不是「全都拿下」）：

* 要 `Useful` 弱 ⇒ `Large` 必须留**完整**（本文件 §3 头条；
  `Large` 是「`n ≥ n₀` 的每一层都大」，于是只要 escape 门槛取 `≥ n₀`，
  逃出的那一层必然也是 large 层，两层相交不需要额外假设）。
* 要 `Large` 弱 ⇒ `Useful` 必须留强（那是 `BarrierInf.lean` 的 `natural_barrier_inf`）。

§4 有一张表，把三个头条各自「要什么 / 放弃什么」写清楚。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.BarrierInf

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.BarrierMenu

open PvsNP.Natural
open PvsNP.DagModel
open Classical

/-! ## §1 `UsefulWeak`：只要「每个门槛之上都有某一层逃出」

形状取自 `AUDIT2_自然性质三件套.md` §B 机检通过的「单层」版
（`useful_one_layer_chain`：`∃ n, n₀ ≤ n ∧ f n ∉ C n`），但把门槛写成 `∀ N`
而不是固定的 `n₀`。

**为什么要 `∀ N`**：头条要与 `Large` 的 `n₀` 相交。单层版给的 `n ≥ n₀ᵁ` 可能落在
`Large` 的 `n₀` 之下（§C-1 说的正是这个病）；写成「对任意门槛 `N` 都有 `n ≥ N` 逃出」
后，取 `N := n₀` 就必然落在 large 层里。这仍然是**单层**（不承诺尾巴），不是尾巴版。

**比 `UsefulAgainstPPoly` 弱在哪**：后者（经 `eventually_out`）给出
`∃ N, ∀ n ≥ N, f n ∉ C n`——整条尾巴都逃出；本定义只要求「每个门槛之上有一个
逃出点」，允许 `C` 在别处无穷多次重新收进 `f`（例如 `C n` 在偶数层含 `f n`、
奇数层不含：本定义成立，`UsefulAgainstPPoly` 不成立）。§2 证明强 ⇒ 弱。 -/

/-- **弱 usefulness**：对任意 `P/poly` 族 `f` 与任意门槛 `N`，`f` 在某个 `n ≥ N`
层逃出 `C`。（只承诺单层逃出，不承诺尾巴。） -/
def UsefulWeak (C : Property) : Prop :=
  ∀ f : BoolSeq, f ∈ PPoly → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ∉ C n

/-! ## §2 强 ⇒ 弱 -/

/-- `UsefulAgainstPPoly` ⇒ `UsefulWeak`：尾巴版直接给出每个门槛之上的逃出点。 -/
theorem usefulWeak_of_useful {C : Property} (h : UsefulAgainstPPoly C) :
    UsefulWeak C := by
  intro f hf N
  -- 尾巴：`∃ N₀, ∀ n ≥ N₀, f n ∉ C n`。
  obtain ⟨N₀, hN₀⟩ := eventually_out h hf
  -- 从 `max N N₀` 那一层取逃出点（同时满足两个门槛）。
  exact ⟨max N N₀, le_max_left _ _, hN₀ _ (le_max_right _ _)⟩

/-- **非空泛检查**：`UsefulWeak` 不是恒真——「全体函数」这个性质就不满足它
（常 `false` 在每层都在 `C` 里，没有逃出点）。所以 §3 头条并不是靠一个空假设过关。 -/
theorem not_usefulWeak_univ : ¬ UsefulWeak (fun _ => Set.univ) := by
  intro h
  -- 常 `false` 有大小 1 的电路（`k = 0`：`n^0 + 0 = 1`），故在 `P/poly` 里。
  obtain ⟨n, -, hfn⟩ := h (fun _ _ => false) ⟨0, fun n => ⟨.const false, by simp [Circuit.size], rfl⟩⟩ 0
  exact hfn (Set.mem_univ _)

/-! ## §3 头条：`Large` 完整 + `Useful` 弱化

与 `BarrierInf.natural_barrier_inf` 一一对照：那边 `LargeInf` + 强 `Useful`；
这边反过来——`Large`（完整）+ `UsefulWeak`。

证明流水线与 `BarrierInf` 相同（弱构造性 → 桥 → 规模记账 → 安全抬高 → 单层屏障），
差别只在「取哪一层」：

* `BarrierInf`：从 `LargeInf` 的无穷多层里取 `n ≥ max N 1`（`N` 来自尾巴）；
* 本文件：从 `UsefulWeak` 取 `n ≥ max n₀ 1`（`n₀` 来自 `Large`）——`Large` 是
  「`n ≥ n₀` 的每一层都大」，所以这一层自动 large，无需任何相交假设。 -/

/-- **终局头条（取舍版）**：`ConstructiveWeak` + `UsefulWeak` + **完整 `Large`**
+ 「从 `m ≥ 1` 起尺寸敏感安全」+ 任意 `P/poly` 族 ⇒ 矛盾。

前提里 `Large` 是 `NaturalProofs.lean:121` 的原版（每一层都大），只把 `Useful` 换弱。 -/
theorem natural_barrier_large_weakuseful (C : Property)
    (hcon : PvsNP.BridgeOpen.ConstructiveWeak C)
    (hU : UsefulWeak C)
    (hL : Large C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  -- 弱构造性 ⇒ 桥（与 `BarrierFinal` §2 / `BarrierInf` §3 同一条）。
  obtain ⟨L, k, m₀, M, p, hdec, hC⟩ := hcon
  obtain ⟨K, hbridge⟩ :=
    PvsNP.BridgeOpen.polyTimeBridge_closed_exists_weak C L k m₀ M p hdec hC
  -- `Large` 的常数与门槛。
  obtain ⟨c₀, n₀, hL₀⟩ := hL
  -- `UsefulWeak`：在门槛 `max n₀ 1` 之上取逃出点（`≥ n₀` 保证该层 large，`≥ 1` 配合无补丁）。
  obtain ⟨n, hn, hFn⟩ := hU F hF (max n₀ 1)
  have hnL : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  -- 常数对齐：`c = max c₀ (K+1)`。
  set c : ℕ := max c₀ (K + 1) with hcdef
  have hc₀ : c₀ ≤ c := le_max_left _ _
  have hKc : K + 1 ≤ c := le_max_right _ _
  -- 本层大（`Large` 原版直接给，常数放大到 `c`）。
  have hlarge : PvsNP.BarrierInf.LargeAt C c n :=
    PvsNP.BarrierInf.largeAt_mono_c (hL₀ n hnL) hc₀
  -- 桥 + 规模记账 ⇒ 本层判定器是 `2^(c·n)` 规模的小 DAG（只用 `n ≥ 1`）。
  have hsize : HasDagCircuitOfSize (testFn C n) (2 ^ (c * n)) :=
    PvsNP.SizeArith.hasDagCircuitOfSize_mono
      (polyTimeBridge_to_smallDag C K hbridge n hn1)
      (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right n hKc))
  -- 安全假设抬高到本层（`n₀ = 1 ≤ n`）。
  have hsecn : SecureAgainstSmallDag C c n :=
    PvsNP.Natural.secure_mono (hsec c) hn1
  -- 单层屏障：large 与本层逃出点冲突。
  exact natural_barrier_secure_dag_layer
    C c n hlarge hsize hsecn (F n) hFn

/-! ## §4 三个头条的取舍表

`Large` 与 `Useful` 的弱化**二选一**（`AUDIT2` §C-1：两层不相交）。三个头条各自：

```
头条                                    | Large            | Useful                | 构造性            | 安全门槛
----------------------------------------|------------------|-----------------------|-------------------|--------------
natural_barrier_inf                     | LargeInf（弱）   | UsefulAgainstPPoly 强 | ConstructiveWeak  | hsec 从 m=1
（BarrierInf.lean / S2-N60）            | 无穷多层，可稀疏 | 尾巴（整条逃出）      | 弱判定桥          | 无 m=0 补丁
----------------------------------------|------------------|-----------------------|-------------------|--------------
no_natural_property_dag_closed_final    | Large 完整       | UsefulAgainstPPoly 强 | NaturalAgainstPPolyWeak | hsec 从 m=1
（BarrierFinal.lean / S2-N56）          | 每层都大         | 尾巴                  | 打包成一个 hNat   | 无 m=0 补丁
----------------------------------------|------------------|-----------------------|-------------------|--------------
natural_barrier_large_weakuseful        | Large 完整       | UsefulWeak（弱）      | ConstructiveWeak  | hsec 从 m=1
（本文件 / S2-N61）                     | 每层都大         | 每门槛之上单层逃出    | 弱判定桥          | 无 m=0 补丁
```

放弃什么 / 为什么：

* 行 1 放弃 `Large` 的全称（只留无穷多层），代价是 `Useful` 必须留尾巴——
  否则 `LargeInf` 的见证层可以全部低过 `Useful` 的逃出层，屏障落空（§C-1）。
* 行 3 放弃 `Useful` 的尾巴（只留单层），代价是 `Large` 必须留全称——
  靠「`n ≥ n₀` 的每层都大」保证逃出层同时是 large 层；若 `Large` 也弱成 `LargeInf`，
  两层就不相交了，正是行 1 的反面。
* 行 2 两边都不弱，但把构造性 + large + useful 打包成一个大前提（`hNat`），
  调用方少拆参数、也少一条「参数对得上」的负担。
* 三行都保留 `ConstructiveWeak` 与 `hsec : ∀ c, SecureAgainstSmallDag C c 1`
  （弱判定 + 无 `m = 0` 补丁，S2-N54/N56 的成果），差别只在 `Large` / `Useful` 的强弱。
-/

end PvsNP.BarrierMenu

/-! ## 公理审计 -/

#print axioms PvsNP.BarrierMenu.usefulWeak_of_useful
#print axioms PvsNP.BarrierMenu.not_usefulWeak_univ
#print axioms PvsNP.BarrierMenu.natural_barrier_large_weakuseful
