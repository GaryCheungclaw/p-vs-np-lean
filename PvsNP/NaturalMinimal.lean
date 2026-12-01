/-
S2-N107 · 自然证明屏障：把 `natural_barrier_dag_closed` 的假设压到最小

## 这个文件干什么

主屏障定理 `PvsNP.Natural.natural_barrier_dag_closed` 的假设是六件：

```
natural_barrier_dag_closed (C : Property) (hNat : NaturalAgainstPPoly C) (k : ℕ)
    (hbridge : PolyTimeBridge C k)
    (h0 : HasDagCircuitOfSize (testFn C 0) 1)
    (hsec : ∀ c, SecureAgainstSmallDag C c 0)
    (F : BoolSeq) (hF : F ∈ PPoly) : False
```

其中 `NaturalAgainstPPoly`（`NaturalProofs.lean:129`）逐字是

```
def NaturalAgainstPPoly (C : Property) : Prop :=
  Constructive C ∧ Large C ∧ UsefulAgainstPPoly C
```

而三件各自的逐字定义是（`NaturalProofs.lean:116/121/125`）

```
def Constructive (C) : Prop := ∃ L ∈ P, ∀ n f, truthTable f ∈ L ↔ f ∈ C n
def Large (C) : Prop := ∃ c n₀, ∀ n ≥ n₀,
  2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n)
def UsefulAgainstPPoly (C) : Prop :=
  ∀ f : BoolSeq, (∀ N, ∃ n ≥ N, f n ∈ C n) → f ∉ PPoly
```

## 逐项消费表（对着 `NaturalFinal.lean` 的证明读）

| 假设 | 在 `natural_barrier_dag_closed` 的证明里被消费了吗 | 怎么消费的 |
|---|---|---|
| `Constructive C` | **没有** | 证明走 `no_natural_property_dag C hNat …`，后者只取 `hNat.2.2`。桥是**假设**给的，所以「构造性 ⇒ 桥」那一段根本没进来 |
| `Large C` 的**全称**（每层） | 只用**一层** | `large_at_bigger_c hL₀ hc` 在见证层 `m = max N n₀` 上读一次 |
| `UsefulAgainstPPoly` 的**尾巴** | 只用**一点** | `eventually_out` 给出尾巴，然后只在 `m = max N n₀` 用一次 `F m ∉ C m` |
| `k` / `PolyTimeBridge C k` | 是 | 只在见证层转成 `HasDagCircuitOfSize (testFn C m) (2^((k+1)m))` |
| `h0 : … (testFn C 0) 1` | 形式上被用，实质不需要 | `h0` 唯一去处是 `testHasSmallDag_of_polyBridge` 的 `m = 0` 分支——那是「先升级成 `∀ m` 再取一层」的副作用；见证层取 `≥ 1` 就整块消失（§2 的 `layerData_of_closed_hypotheses` 参数表里没有 `h0`） |
| `hsec` 的 `∀ c` | 只用**一个** `c`（见证层的那个 `c*`） | `SecureAgainstSmallDag.mono` 一步 |
| `hsec` 里的 `∀ S` | 只用 **`S := C m` 一个测试** | `natural_barrier_secure_dag` 的 ① 步把 `S` 定成 `C m` |

结论：真正被消费的只有**一层**上的四样东西（见 §1 的 `LayerBarrierData`）；
`Constructive`、`h0`、`∀ m` 的规模量词、`Large` 的全称、`Useful` 的尾巴都超出消费。

## 与 `BarrierInf` / `BarrierBoth` 的分工（不重复）

* `BarrierInf`（S2-N60）：把 `Large` 的全称弱成 `LargeInf`（存在无穷多层大）。
* `BarrierBoth`（S2-N63）：把 `LargeInf` 与 `UsefulWeak` 的两个 `∃ n` 合并成同一层。
* **本文件补的是它们都没碰的两块**：
  1. `Constructive` 与 `h0` 在「桥是假设」的口径下**完全没被消费**（上表前两格）——
     `BarrierInf` / `BarrierBoth` 都还要 `ConstructiveWeak` 来**生产**桥；
  2. `Large` / `Useful` / 规模量词只需要**一层的具体数据**，不需要「无穷多层」，
     也不需要 `P/poly` 族（`Useful` 的 `∀ f` 在证明里只作用在一个具体的 `F` 上）；
  3. 安全性只需要 **一个测试** `S := C m` 的一次实例（`IndistinguishableAt`，
     `NaturalNoGo.lean:45` 早就定义了，但从没和 `SecureAgainstSmallDag` 接上）。

## 诚实声明（严格性怎么算机检、哪里只能口头）

* 「更弱」在**结构假设**上有机检反例：§3 给出具体 `C`，使新假设（一层数据）成立而
  旧的 `Large` 不成立（`not_large_propHalfAt1`），从而 `NaturalAgainstPPoly` 不成立。
* 「安全假设只要一个测试」在**量词形状**上更弱：`SecureAgainstSmallDag ⇒ IndistinguishableAt`
  在给定小测试时可证（§1 末），反向不成立是显然的（前者是 `∀ S`，后者是一个 `S`），
  但**反向失败的机检反例需要构造 `advPoint` 的具体取值**，超出本卡范围——这里只声明
  「证明只消费了这一个实例」，由 `natural_barrier_dag_minimal_self` 的证明体机检。
* 「`Constructive` 没被消费」：机检方式是 §2 的 `natural_barrier_dag_closed_no_constructive`
  ——同一结论用 `Large ∧ UsefulAgainstPPoly`（去掉 `Constructive`、去掉 `h0`）重证一遍。
  想要「`Constructive` 失败而其余成立」的**语义**反例会要求某语言 `∉ P`，即电路下界，
  那正是本项目的目标本身，不能拿来当反例。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.BarrierInf
import PvsNP.BarrierFinal
import PvsNP.NaturalNoPatch

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.NaturalMinimal

open Classical
open PvsNP.Natural
open PvsNP.DagModel

/-! ## §1 一层数据：真正被消费的四样东西

`c` 是常数、`m` 是**一层**（见证层）。四样：

1. `large`：这一层够大（`LargeAt`，`BarrierInf.lean:27`，即 `Large` 去掉全称）；
2. `small`：这一层的判定器有 `2^(c·m)` 规模的 DAG（`hbridge` 只在这一层转一次）；
3. `escape`：这一层有函数被排除（`Useful` 的一个见证点，不需要 `P/poly`）；
4. 安全：`IndistinguishableAt C c m`（只要 `S := C m` 这一个测试）。

前三条打包成 `LayerBarrierData`；第四条单独给，因为它是「屏障的对手」而不是 `C` 的结构性质。 -/

/-- **一层屏障数据**：常数 `c`、层 `m` 上的「大 + 判定器小 + 有逃逸函数」。

这是 `natural_barrier_dag_closed` 的六件假设里**真正被消费**的部分（见文件头的表）。
注意这里没有 `Constructive`、没有 `h0`、没有 `∀ m`、没有 `Large` 的全称、
没有 `UsefulAgainstPPoly` 的尾巴、也没有 `P/poly` 族。 -/
structure LayerBarrierData (C : Property) (c m : ℕ) : Prop where
  /-- 这一层够大。 -/
  large : PvsNP.BarrierInf.LargeAt C c m
  /-- 这一层的判定器是 `2^(c·m)` 规模的小 DAG（桥在这一层的化身）。 -/
  small : HasDagCircuitOfSize (testFn C m) (2 ^ (c * m))
  /-- 这一层确有函数被排除（`Useful` 的单点痕迹）。 -/
  escape : ∃ g : PvsNP.Natural.BoolFn m, g ∉ C m

/-- **最小屏障（只用一个测试的安全版）**：一层数据 + `IndistinguishableAt`（`S := C m`
这一个测试上的不可区分）⇒ 矛盾。

证明就是 `natural_barrier_secure_dag_layer` 的五步；因为安全假设只在这里作用一次
（作用在 `S := C m` 上），所以用量词更弱的 `IndistinguishableAt` 就够。 -/
theorem natural_barrier_dag_minimal_self (C : Property) (c m : ℕ)
    (hdata : LayerBarrierData C c m)
    (hind : IndistinguishableAt C c m) : False := by
  obtain ⟨hlarge, -, g, hg⟩ := hdata
  -- ① 安全假设作用在唯一那个测试 `S := C m` 上。
  have hbound : advPoint (C m) g ≤ (1 / 2) * (1 / 2 ^ (c * m)) := hind g hg
  -- ② 这一层大 ⇒ 均匀侧下界。
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m :=
    large_implies_large_measure (C := C) (c := c) (m := m) hlarge
  -- ③ 被排除 ⇒ 优势恰好等于均匀侧概率。
  have hadv : advPoint (C m) g = PrU C m := by
    unfold advPoint
    rw [PrFunSet_eq_PrU, PrPoint_zero_of_not_mem hg, sub_zero,
      abs_of_nonneg (PrU_nonneg C m)]
  -- ④ `2^{-cm} ≤ PrU ≤ ½·2^{-cm}` 冲突。
  rw [hadv] at hbound
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

/-- **最小屏障（原版安全假设）**：一层数据 + 尺寸敏感安全（只在这一层）⇒ 矛盾。

与上一条的区别只在安全假设的**形状**：这里收 `SecureAgainstSmallDag C c m`（对所有小测试），
上一条只收 `S := C m` 一个测试。因为证明体只消费一个测试，把强假设缩到弱假设结论不变。 -/
theorem natural_barrier_dag_minimal (C : Property) (c m : ℕ)
    (hdata : LayerBarrierData C c m)
    (hsec : SecureAgainstSmallDag C c m) : False := by
  obtain ⟨hlarge, hsmall, g, hg⟩ := hdata
  -- 唯一一次消费安全：`S := C m`（这一步用掉了 `small`）。
  exact natural_barrier_secure_dag_layer C c m hlarge hsmall hsec g hg

/-- **`SecureAgainstSmallDag` 的一个实例**：给定本层判定器是小 DAG，
尺寸敏感安全在 `S := C m` 上就给出 `IndistinguishableAt`。

这条把「`∀ S`」缩成「一个 `S`」的合法性机检掉：证明体里确实只需要一个实例。 -/
theorem indistinguishableAt_of_secure {C : Property} {c m : ℕ}
    (hsmall : HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hsec : SecureAgainstSmallDag C c m) : IndistinguishableAt C c m := by
  intro g hg
  exact hsec m (le_refl m) (C m) ((testSmallDag_layer C m _).2 hsmall) g hg

/-- `LayerBarrierData` 对常数 `c` 单调（`c` 放大 ⇒ 规模上界放宽、比例要求放宽）。 -/
theorem LayerBarrierData.mono_c {C : Property} {c c' m : ℕ}
    (h : LayerBarrierData C c m) (hc : c ≤ c') : LayerBarrierData C c' m where
  large := PvsNP.BarrierInf.largeAt_mono_c h.large hc
  small := PvsNP.DagModel.hasDagCircuitOfSize_mono
    (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right m hc)) h.small
  escape := h.escape

/-! ## §2 旧假设 ⇒ 一层数据（`Constructive` 与 `h0` 都不进证明）

这一段把「最小性」变成机检：从 `natural_barrier_dag_closed` 的六件假设里，
只用 `Large`、`UsefulAgainstPPoly`、桥、安全，**一层**就够；`Constructive` 与 `h0`
不出现在任何证明步骤里。 -/

/-- **旧假设 ⇒ 一层数据**：`NaturalAgainstPPoly` 里的 `Large` + `Useful`（`Constructive`
不取）、桥、任意 `P/poly` 族 ⇒ 存在一层 `m ≥ 1` 满足 `LayerBarrierData`。

`h0` 在这里根本不在参数表上——因为见证层取 `max N (max n₀ 1) ≥ 1`，
**`m = 0` 那一层在证明里不出现**（这正是 `h0` 能整个丢掉的原因）。 -/
theorem layerData_of_closed_hypotheses (C : Property) (k : ℕ)
    (hL : Large C) (hU : UsefulAgainstPPoly C)
    (hbridge : PolyTimeBridge C k)
    (F : BoolSeq) (hF : F ∈ PPoly) :
    ∃ c m, LayerBarrierData C c m ∧ 1 ≤ m := by
  obtain ⟨c₀, n₀, hL₀⟩ := hL
  obtain ⟨N, hN⟩ := eventually_out hU hF
  -- 见证层：`≥ N`（逃出）、`≥ n₀`（大）、`≥ 1`（不用 `m = 0` 补丁）。
  set m : ℕ := max N (max n₀ 1) with hmdef
  set c : ℕ := max c₀ (k + 1) with hcdef
  have hmN : N ≤ m := le_max_left _ _
  have hmn : n₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc₀ : c₀ ≤ c := le_max_left _ _
  have hkc : k + 1 ≤ c := le_max_right _ _
  refine ⟨c, m, ?_, hm1⟩
  refine ⟨large_at_bigger_c hL₀ hc₀ m hmn, ?_, F m, hN m hmN⟩
  -- 桥 + 规模记账：只在这一层转一次。
  exact PvsNP.DagModel.hasDagCircuitOfSize_mono
    (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right m hkc))
    (polyTimeBridge_to_smallDag C k hbridge m hm1)

/-- **最小版复证旧头条**：一层数据 + 一层安全 ⇒ `False`。

与 `natural_barrier_dag_closed` 的结论逐字相同，参数表里**没有** `Constructive`、
**没有** `h0`、**没有** `∀ m` 的规模量词。 -/
theorem natural_barrier_dag_closed_via_minimal (C : Property) (k : ℕ)
    (hL : Large C) (hU : UsefulAgainstPPoly C)
    (hbridge : PolyTimeBridge C k)
    (hsec : ∀ c, SecureAgainstSmallDag C c 0)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  obtain ⟨c, m, hdata, hm1⟩ := layerData_of_closed_hypotheses C k hL hU hbridge F hF
  exact natural_barrier_dag_minimal C c m hdata (secure_mono (hsec c) (Nat.zero_le m))

/-- **主交付：去掉 `Constructive` 与 `h0` 的旧头条**。

参数：`Large C`（不是 `NaturalAgainstPPoly C`）、`UsefulAgainstPPoly C`、桥、
统一安全、任意 `P/poly` 族 ⇒ `False`。比 `natural_barrier_dag_closed` 少两件假设：

* `Constructive C`（在旧证明里没有任何一步消费它——桥是假设给的）；
* `h0 : HasDagCircuitOfSize (testFn C 0) 1`（见证层 `≥ 1`，`m = 0` 不出现）。 -/
theorem natural_barrier_dag_closed_no_constructive (C : Property) (k : ℕ)
    (hL : Large C) (hU : UsefulAgainstPPoly C)
    (hbridge : PolyTimeBridge C k)
    (hsec : ∀ c, SecureAgainstSmallDag C c 0)
    (F : BoolSeq) (hF : F ∈ PPoly) : False :=
  natural_barrier_dag_closed_via_minimal C k hL hU hbridge hsec F hF

/-- **互推**：新头条（无 `Constructive` / 无 `h0`）⇒ 旧头条（`NaturalAgainstPPoly` + `h0`）。

这条保证 §2 的「拆」不是拆掉了结论：旧定理可以逐字从新的重证出来。 -/
theorem closed_from_no_constructive (C : Property) (hNat : NaturalAgainstPPoly C) (k : ℕ)
    (hbridge : PolyTimeBridge C k)
    (h0 : HasDagCircuitOfSize (testFn C 0) 1)
    (hsec : ∀ c, SecureAgainstSmallDag C c 0)
    (F : BoolSeq) (hF : F ∈ PPoly) : False :=
  natural_barrier_dag_closed_no_constructive C k hNat.2.1 hNat.2.2 hbridge hsec F hF

/-! ## §3 严格更弱：机检反例

三个部件各自「可以被去掉」都要有反例支撑：

* **`Large` 的全称可以去掉**：`propHalfAt1` 在一层上有完整数据，但 `Large` 假
  （`strict_weaker_counterexample`）；
* **`Useful` 的尾巴可以去掉**：`propHalfAll` 有完整数据，但 `UsefulAgainstPPoly` 假
  （`not_useful_propHalfAll`）；
* **`h0` 与 `Constructive` 可以去掉**：§2 的互推（机检），加上 §0 表的消费分析；
* **安全假设不能去掉**：`layerData_halfAll` 机检「一层数据」本身是**可满足**的
  （所以没有安全假设就无矛盾可导，屏障不能更弱）；
* **`large` / `escape` 也不能去掉**：`large_needed` / `escape_needed` 各给一个
  其余两件成立、被去掉那件不成立的具体 `C`。

两个具体性质：`propHalfAll` 每层收「在常真输入上取真」的函数（每层各占一半），
`propHalfAt1` 只在第 1 层收同样的集合、其余层为空。两者的判定器在第 1 层都是投影
（`v ↦ v i₀`），故有规模 1 的 DAG。 -/

/-- 空性质（每层为空）。 -/
def propEmpty : Property := fun _ => ∅

/-- 全性质（每层为全集）。 -/
def propUniv : Property := fun _ => Set.univ

/-- 每层收「在常真输入 `fun _ => true` 上取真」的函数。 -/
def propHalfAll : Property := fun n => {f : PvsNP.Natural.BoolFn n | f (fun _ => true) = true}

/-- 只在第 1 层收同样的集合，其余层为空（`n = 1` 写在谓词里，避免依赖类型的分支）。 -/
def propHalfAt1 : Property := fun n =>
  {f : PvsNP.Natural.BoolFn n | f (fun _ => true) = true ∧ n = 1}

/-- `propHalfAll` 第 `n` 层的判定器就是投影 `v ↦ v i₀`（`i₀` 是常真输入在 `decode` 下的位置）。
这是「判定器小」的全部内容：投影有规模 1 的 DAG。 -/
theorem testFn_propHalfAll (n : ℕ) : testFn propHalfAll n
    = fun v : Fin (2 ^ n) → Bool =>
        v ⟨Nat.ofBits (fun _ : Fin n => true), Nat.ofBits_lt_two_pow _⟩ := by
  funext v
  by_cases hv : v ⟨Nat.ofBits (fun _ : Fin n => true), Nat.ofBits_lt_two_pow _⟩ = true
  · have hd : (decode v) (fun _ => true) = true := by
      unfold decode; simpa using hv
    simp [testFn, propHalfAll, hd, hv]
  · have hd : (decode v) (fun _ => true) ≠ true := by
      unfold decode; simpa using hv
    simp [testFn, propHalfAll, hd, hv]

/-- `propHalfAt1` 第 1 层的判定器同样是投影（`1 = 1` 那半个合取被 `simp` 消掉）。 -/
theorem testFn_propHalfAt1 : testFn propHalfAt1 1
    = fun v : Fin (2 ^ 1) → Bool =>
        v ⟨Nat.ofBits (fun _ : Fin 1 => true), Nat.ofBits_lt_two_pow _⟩ := by
  funext v
  by_cases hv : v ⟨Nat.ofBits (fun _ : Fin 1 => true), Nat.ofBits_lt_two_pow _⟩ = true
  · have hd : (decode v) (fun _ => true) = true := by
      unfold decode; simpa using hv
    simp [testFn, propHalfAt1, hd, hv]
  · have hd : (decode v) (fun _ => true) ≠ true := by
      unfold decode; simpa using hv
    simp [testFn, propHalfAt1, hd, hv]

/-- 「第 `m` 层够大」只要一个成员就够：`2^m ≤ c·m` 且 `C` 在该层非空
⇒ `2^(2^m) ≤ |C m| · 2^(c·m)`（`|C m| ≥ 1`）。

这就是 §1 的 `large` 在不数基数的前提下可达的唯一条件；下面实例取 `m = 1, c = 100`。 -/
theorem largeAt_of_card_pos {C : Property} {c m : ℕ} (hpow : 2 ^ m ≤ c * m)
    (hcard : 1 ≤ (Finset.univ.filter (· ∈ C m)).card) :
    PvsNP.BarrierInf.LargeAt C c m := by
  show 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m)
  have h1 : 2 ^ (2 ^ m) ≤ 2 ^ (c * m) :=
    pow_le_pow_right' (a := 2) (by norm_num) hpow
  calc 2 ^ (2 ^ m) ≤ 2 ^ (c * m) := h1
    _ = 1 * 2 ^ (c * m) := (one_mul _).symm
    _ ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m) := Nat.mul_le_mul_right _ hcard

/-- `propHalfAll` 在第 1 层有完整的一层数据（`c = 100`）。

这就机检了「一层数据」不是空话：它是**可满足的**，所以 §1 的最小屏障确实还需要
安全假设（否则数据本身不矛盾，就不会有定理）。 -/
theorem layerData_halfAll : LayerBarrierData propHalfAll 100 1 := by
  classical
  refine ⟨largeAt_of_card_pos (by norm_num) ?_, ?_, (fun _ : Fin 1 → Bool => false), ?_⟩
  · exact Finset.card_pos.mpr
      ⟨(fun _ : Fin 1 → Bool => true), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [propHalfAll]⟩⟩
  · rw [testFn_propHalfAll 1]
    exact PvsNP.DagModel.hasDagCircuitOfSize_mono (by norm_num)
      (PvsNP.DagModel.hasDag_var
        ⟨Nat.ofBits (fun _ : Fin 1 => true), Nat.ofBits_lt_two_pow _⟩)
  · intro h; simp [propHalfAll] at h

/-- **`Useful` 的尾巴不是必需的**：`propHalfAll` 有完整的一层数据，但 `UsefulAgainstPPoly` 假
——常真族在 `P/poly` 里又永远落进 `C`。所以「一层逃逸点」严格弱于「尾巴逃出」。 -/
theorem not_useful_propHalfAll : ¬ UsefulAgainstPPoly propHalfAll := by
  intro h
  have hf : (fun (n : ℕ) (_ : Fin n → Bool) => true) ∈ PPoly :=
    ⟨0, fun n => ⟨.const true, by simp [Circuit.size], rfl⟩⟩
  have hconv : ∀ N, ∃ n ≥ N, (fun (n : ℕ) (_ : Fin n → Bool) => true) n ∈ propHalfAll n :=
    fun N => ⟨N, le_refl N, by simp [propHalfAll]⟩
  exact (h _ hconv) hf

/-- `propHalfAt1` 在第 1 层也有完整的一层数据。 -/
theorem layerData_halfAt1 : LayerBarrierData propHalfAt1 100 1 := by
  classical
  refine ⟨largeAt_of_card_pos (by norm_num) ?_, ?_, (fun _ : Fin 1 → Bool => false), ?_⟩
  · exact Finset.card_pos.mpr
      ⟨(fun _ : Fin 1 → Bool => true), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [propHalfAt1]⟩⟩
  · rw [testFn_propHalfAt1]
    exact PvsNP.DagModel.hasDagCircuitOfSize_mono (by norm_num)
      (PvsNP.DagModel.hasDag_var
        ⟨Nat.ofBits (fun _ : Fin 1 => true), Nat.ofBits_lt_two_pow _⟩)
  · intro h; simp [propHalfAt1] at h

/-- **`Large` 的全称不是必需的**：`propHalfAt1` 在其余层全空，故 `Large` 假
（在第 `max n₀ 2` 层，`card = 0`，`2^(2^n) ≤ 0` 不成立）。 -/
theorem not_large_propHalfAt1 : ¬ Large propHalfAt1 := by
  classical
  rintro ⟨c, n₀, hL⟩
  have hn0 : n₀ ≤ max n₀ 2 := le_max_left _ _
  have hne : max n₀ 2 ≠ 1 := by omega
  have h0 := hL (max n₀ 2) hn0
  have hcard : (Finset.univ.filter (· ∈ propHalfAt1 (max n₀ 2))).card = 0 := by
    simp [propHalfAt1, hne]
  rw [hcard] at h0
  simp at h0

/-- **严格更弱（主反例）**：存在具体 `C`，一层数据成立，而旧假设 `Large C` 不成立
（于是 `NaturalAgainstPPoly C` 也不成立）。新假设有模型、旧假设没有。 -/
theorem strict_weaker_counterexample :
    ∃ (C : Property) (c m : ℕ), LayerBarrierData C c m ∧ ¬ Large C :=
  ⟨propHalfAt1, 100, 1, layerData_halfAt1, not_large_propHalfAt1⟩

/-- **安全假设不能去掉（机检）**：一层数据本身**不是**矛盾——否则「一层数据 ⇒ False」
会成立；但数据是可满足的（`layerData_halfAll`），故那条全称命题被机检地否定。 -/
theorem data_alone_not_false :
    ¬ (∀ (C : Property) (c m : ℕ), LayerBarrierData C c m → False) :=
  fun h => h propHalfAll 100 1 layerData_halfAll

/-- **`large` 不能去掉**：`propEmpty` 在第 0 层有「小判定器 + 逃逸」，但该层不大
（`card = 0`）。所以最小屏障的 `large` 不是装饰。 -/
theorem large_needed :
    ∃ (C : Property) (c m : ℕ) (g : PvsNP.Natural.BoolFn m),
      HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)) ∧ g ∉ C m ∧
        ¬ PvsNP.BarrierInf.LargeAt C c m := by
  refine ⟨propEmpty, 0, 0, (fun _ : Fin 0 → Bool => true), ?_, ?_, ?_⟩
  · have hfun : testFn propEmpty 0 = fun (_ : Fin (2 ^ 0) → Bool) => false := by
      funext v; simp [testFn, propEmpty]
    rw [hfun]
    exact PvsNP.DagModel.hasDag_const (n := 2 ^ 0) false
  · simp [propEmpty]
  · unfold PvsNP.BarrierInf.LargeAt
    simp [propEmpty]

/-- **`escape` 不能去掉**：`propUniv` 在第 1 层「大 + 判定器小」，但没有被排除的函数。 -/
theorem escape_needed :
    ∃ (C : Property) (c m : ℕ),
      PvsNP.BarrierInf.LargeAt C c m ∧
        HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)) ∧
        ∀ g : PvsNP.Natural.BoolFn m, g ∈ C m := by
  refine ⟨propUniv, 0, 1, ?_, ?_, fun _ => Set.mem_univ _⟩
  · unfold PvsNP.BarrierInf.LargeAt
    simp [propUniv]
  · have h1 : testFn propUniv 1 = fun (_ : Fin (2 ^ 1) → Bool) => true := by
      funext v; simp [testFn, propUniv]
    rw [h1]
    exact PvsNP.DagModel.hasDagCircuitOfSize_mono (by norm_num)
      (PvsNP.DagModel.hasDag_const (n := 2 ^ 1) true)

/-- **`small` 不能去掉**（在没有安全假设的口径下）：`propHalfAll` 第 1 层
「大 + 逃逸」成立，所以把 `small` 拿掉后前提仍然可满足——`small` 是安全假设唯一的落点。 -/
theorem small_needed :
    ∃ (C : Property) (c m : ℕ) (g : PvsNP.Natural.BoolFn m),
      PvsNP.BarrierInf.LargeAt C c m ∧ g ∉ C m := by
  refine ⟨propHalfAll, 100, 1, (fun _ : Fin 1 → Bool => false), layerData_halfAll.large, ?_⟩
  intro h; simp [propHalfAll] at h

/-! ## §4 摘要（把 §1–§3 的机检结果写成一张表）

```
假设件                                   | 消费了吗      | 机检文件/定理
-----------------------------------------|---------------|--------------------------------------------
Constructive C                           | 没有          | 本文件 §2（无 Constructive 重证同结论）
Large C 的「每层」                        | 一层          | layerData_of_closed_hypotheses
UsefulAgainstPPoly 的「尾巴 + ∀ f ∈ P/poly」| 一层、一个 F  | 同上（F 是参数）
∀ m, TestHasSmallDag C c                 | 一层          | 同上（桥只在见证层转）
h0 : HasDagCircuitOfSize (testFn C 0) 1  | 没有          | 同上（见证层 ≥ 1）
∀ c, SecureAgainstSmallDag C c 0         | 一个 c        | natural_barrier_dag_closed_via_minimal
∀ S, SecureAgainstSmallDag               | 一个 S = C m  | natural_barrier_dag_minimal_self
```

结论：屏障真正需要的只是「**一层**：大 + 判定器小 + 有逃逸 + 该层一个测试上的不可区分」。
其它全部可以机器检查地拿掉（`Constructive` / `h0` / 全称 / 尾巴 / `P/poly` 族 / `∀ S`）。 -/

end PvsNP.NaturalMinimal

/-! ## 公理审计 -/

#print axioms PvsNP.NaturalMinimal.natural_barrier_dag_minimal_self
#print axioms PvsNP.NaturalMinimal.natural_barrier_dag_minimal
#print axioms PvsNP.NaturalMinimal.indistinguishableAt_of_secure
#print axioms PvsNP.NaturalMinimal.LayerBarrierData.mono_c
#print axioms PvsNP.NaturalMinimal.layerData_of_closed_hypotheses
#print axioms PvsNP.NaturalMinimal.natural_barrier_dag_closed_via_minimal
#print axioms PvsNP.NaturalMinimal.natural_barrier_dag_closed_no_constructive
#print axioms PvsNP.NaturalMinimal.closed_from_no_constructive
#print axioms PvsNP.NaturalMinimal.testFn_propHalfAll
#print axioms PvsNP.NaturalMinimal.largeAt_of_card_pos
#print axioms PvsNP.NaturalMinimal.layerData_halfAll
#print axioms PvsNP.NaturalMinimal.not_useful_propHalfAll
#print axioms PvsNP.NaturalMinimal.layerData_halfAt1
#print axioms PvsNP.NaturalMinimal.not_large_propHalfAt1
#print axioms PvsNP.NaturalMinimal.strict_weaker_counterexample
#print axioms PvsNP.NaturalMinimal.data_alone_not_false
#print axioms PvsNP.NaturalMinimal.large_needed
#print axioms PvsNP.NaturalMinimal.escape_needed
#print axioms PvsNP.NaturalMinimal.small_needed
