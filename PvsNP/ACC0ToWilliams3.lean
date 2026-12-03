/-
  PvsNP/ACC0ToWilliams3.lean  —  E11: ACC⁰ 语法（E8）↔ Williams 第三步接口（E7/W3）的桥

  ## 这个文件补的洞

  E8 的 `PvsNP/ACC0Syntax.lean` 把 ACC⁰ 落成了**真语法**：
  `Circuit` 是具体节点表，`ACC0 d m : Class` 是「深度 ≤ d、规模 ≤ (n+3)^c、
  只用模数 m 的 MOD 门」的语言集合。但 E8 里那条 `acc0_subset_circuitClass`
  对接的是 E1 版 `RouteWilliams.lean` 的 `CircuitClass`
  （`InClass : (Nat → Bool) → Nat → Prop` 形状），**不是** E7 的
  `PvsNP/RouteWilliams3.lean` 里的那套接口。

  W3 的 `CircuitClass` 是**抽象类型 + 规模 + 求值 + 真值表**形状：

  ```
  structure CircuitClass where
    Circuit : Nat → Type
    size : (n : Nat) → Circuit n → Nat
    eval : (n : Nat) → Circuit n → List Bool → Bool
    truthTable : (n : Nat) → Circuit n → List Bool
    truthTable_length : ∀ n c, (truthTable n c).length = 2 ^ n
  ```

  `SubsetC C L := ∀ n, ∃ c : C.Circuit n, ∀ x, x.length = n → (L x ↔ C.eval n c x = true)`。

  本文件在两者之间建**单向桥**：把 E8 的语法电路包装成 W3 的 `Circuit n`
  （用 subtype 把 `WellFormed / UsesModOnly m / depth ≤ d / size ≤ (n+3)^c`
  四条语法约束带进类型），于是

  * `acc0_to_williams3 : ACC0 d m L → ∃ C, SubsetC C L`（§2，真证）；
  * 深度 0 的切片在桥的两侧都恰是「恒假语言」：
    `ACC0 0 m L ↔ SubsetC (toWilliams3 0 m c) L`（§3，对应 E8 的 `acc0_zero_iff`），
    所以桥不是空转；
  * E8 的 `Narrow` / `size ≤ (fanin+1)^depth` 与 W3 的 `hSize` 的对齐（§4）：
    - `hSize` 说的是两个**外部函数** `Sr` 与 `alg.sizeLimit` 的大小关系，
      它不是 ACC⁰ 语法的推论，必须作为显式假设保留；
    - 能推的部分：一旦给出「算法门槛支配某个多项式界」这条数值假设，
      E8 的规模界（`(n+3)^c` 或 `Narrow ⇒ (fanin+1)^depth`）就直接给出 `hSize`；
    - `Narrow` **不能**由 `WellFormed` 推出（§4 给了机器检验的反例：
      宽度不受限），所以它是真前提而不是装饰。

  ## 逐条状态（详见 §2–§4）

  | 目标 | 状态 |
  |---|---|
  | `ACC0 d m L → ∃ C, SubsetC C L` | ✅ 真证（§2，`acc0_to_williams3`） |
  | 保留多项式指数 `c` 的版本 | ✅（§2，`acc0_to_williams3_exp`） |
  | 深度 0 两侧同义 | ✅ `ACC0 0 m L ↔ SubsetC (toWilliams3 0 m c) L`（§3） |
  | E8 窄性界 → `size ≤ (F+1)^D` | ✅（§4，`narrow_size_le_of_bounds`） |
  | E8 规模界 → 算法门槛（电路级） | ✅ 条件性（§4，`accCircuit_le_sizeLimit` / `narrow_le_sizeLimit`）：给定显式 `hlim`（门槛支配该界） |
  | W3 的 `hSize`（类级） | ⚠️ 条件性（§4，`hSize_of_bound` / `hSize_of_acc0_poly` / `hSize_of_narrow`）：需显式数值假设「算法门槛支配该界」 |
  | `Narrow` 由 `WellFormed` 推出 | ❌ 假，机器检验反例（§4.2） |
  | `sizeLimit` 受接口约束 | ❌ 假，`sizeLimit ≡ 0` 的合法实例（§4.3） |
  | refute 电路本身是 ACC⁰ 电路 | ⚠️ 不在 E8 范围（属于 W3 的 `SuccinctRefutation` 假设） |

  「接不上」的部分只有一处，且是**接口层**的：W3 的 `hSize` 比较的是
  `Sr`（归约产出的电路规模）与 `hAlg.sizeLimit`（算法门槛），而
  `sizeLimit` 在 `ACCSATAlgorithm` 里没有任何约束。所以 `hSize` 不能由
  E8 的语法事实**单独**推出；本文件把它拆成「E8 规模界（可证）」+
  「门槛支配该界（显式假设）」两条，并把后者用 `sizeLimit ≡ 0` 的
  合法实例证伪为「接口推论」。

  ## 不是什么

  * 没有构造 ACC⁰ 的 SAT 算法（那是研究级假设 `ACCSATAlgorithm`，不在本文件）；
  * 没有证明 `NEXP ⊄ ACC⁰`，没有证明 P ≠ NP；
  * `truthTable` 只证了长度 `2^n`（W3 接口唯一要求的字段），
    没有证「第 i 位 = 第 i 个赋值的 eval」（W3 自己也没有形式化这条语义），
    也没有证枚举无重复；见 §1 末尾的诚实说明。
-/

import PvsNP.ACC0Syntax
import PvsNP.RouteWilliams3

set_option linter.unusedVariables false

namespace PvsNP
namespace ACC0ToWilliams3

open PvsNP.ACC0Syntax

/-! ## §0 长度 n 的全部输入（`truthTable` 的枚举）

`truthTable n C` 必须是长度 `2^n` 的 `List Bool`。这里用
`k ∈ [0, 2^n)` 的二进制位（`Nat.testBit`）枚举全部 n 位串：
`bitsOfNat n k` 取 `k` 的低 n 位。长度引理是纯 `simp`。 -/

/-- `k` 的低 `n` 位，作为长度 n 的布尔串。 -/
def bitsOfNat (n k : Nat) : List Bool :=
  (List.range n).map (fun i => k.testBit i)

@[simp] theorem bitsOfNat_length (n k : Nat) : (bitsOfNat n k).length = n := by
  simp [bitsOfNat]

/-- 长度 n 的全部输入（按 `k ∈ [0, 2^n)` 枚举）。 -/
def allInputs (n : Nat) : List (List Bool) :=
  (List.range (2 ^ n)).map (bitsOfNat n)

@[simp] theorem allInputs_length (n : Nat) : (allInputs n).length = 2 ^ n := by
  simp [allInputs]

/-! ## §1 把 E8 的语法电路包装成 W3 的 `CircuitClass`

W3 的 `Circuit n` 是**按输入长度索引的类型**。E8 的 `Circuit` 不带索引，
所以这里用 subtype：`AccCircuit d m c n` 的元素是「满足 ACC⁰ 四条语法约束
（`WellFormed`、`UsesModOnly m`、`depth ≤ d`、`size ≤ (n+3)^c`）的电路」。

这样包装之后：

* `size` / `eval` 直接投影到 E8 的具体定义；
* `truthTable` = 在 `allInputs n` 上逐点求值，长度由 `allInputs_length` 给出；
* `SubsetC` 展开后与 `ACC0` 的定义**逐字对应**（见 §2 的证明）。 -/

/-- 长度 `n` 的 ACC⁰ 语法电路：subtype 把四条语法约束放进类型。 -/
def AccCircuit (d m c n : Nat) : Type :=
  { C : Circuit // C.WellFormed ∧ C.UsesModOnly m ∧ C.depth ≤ d ∧ C.size ≤ (n + 3) ^ c }

/-- E8 语法 → W3 接口的 `CircuitClass` 实例。 -/
def toWilliams3 (d m c : Nat) : RouteWilliams3.CircuitClass where
  Circuit := fun n => AccCircuit d m c n
  size := fun _ C => C.1.size
  eval := fun _ C x => C.1.eval x
  truthTable := fun n C => (allInputs n).map (fun x => C.1.eval x)
  truthTable_length := by
    intro n C
    simp [allInputs]

/- 投影引理：把 `toWilliams3` 的字段投影展开成 E8 的具体定义。
   这些是 `rfl`（结构字面量的字段投影），下游 `simp` 用得上。 -/

@[simp] theorem toWilliams3_size (d m c n : Nat) (C : AccCircuit d m c n) :
    (toWilliams3 d m c).size n C = C.1.size := rfl

@[simp] theorem toWilliams3_eval (d m c n : Nat) (C : AccCircuit d m c n)
    (x : List Bool) :
    (toWilliams3 d m c).eval n C x = C.1.eval x := rfl

@[simp] theorem toWilliams3_truthTable (d m c n : Nat) (C : AccCircuit d m c n) :
    (toWilliams3 d m c).truthTable n C = (allInputs n).map (fun x => C.1.eval x) := rfl

/- 诚实说明（`truthTable` 的语义）：

   `allInputs n` 是 `k ∈ [0, 2^n)` 经 `Nat.testBit` 得到的 n 位串，`length` 已证。
   本文件**未**证：

   1. `x ∈ allInputs n → x.length = n`（需要 `Nat.testBit` 的位引理）；
   2. 枚举无重复（需要 `bitsOfNat` 在 `[0, 2^n)` 上的单射性）。

   W3 的 `CircuitClass.truthTable_length` 只要求长度；`EasyWitnessCircuits`
   只把 `truthTable` 当作见证串使用，没有把「第 i 位 = 第 i 个赋值的 eval」形式化
   （E7 在 RouteWilliams3.lean §8 已承认这条语义留白）。所以这两条不是本桥的缺口，
   而是接口本身没有要求的性质。若将来 W3 补上逐位语义，只需给 `bitsOfNat` 补
   位引理，§1 的 `truthTable` 定义不需要改。 -/

/-! ## §2 主桥：`ACC0 d m L → ∃ C, SubsetC C L` -/

/-- **单向桥（E8 语法 → W3 接口）**。

给定 `ACC0 d m L`（存在多项式指数 `c`，每个长度都有合法 ACC⁰ 电路计算 `L`），
构造 W3 的 `CircuitClass`：长度 `n` 的电路类型就是 `AccCircuit d m c n`，
规模/求值取 E8 的定义，真值表在 `allInputs n` 上求值。

`SubsetC` 的证明是定义的直接展开：`ACC0` 给出的 `Cn` 连同它的四条语法证据
恰好就是 `AccCircuit d m c n` 的元素，`hev` 就是所需的 `L x ↔ eval = true`。 -/
theorem acc0_to_williams3 {d m : Nat} {L : List Bool → Prop}
    (h : ACC0 d m L) :
    ∃ C : RouteWilliams3.CircuitClass, RouteWilliams3.SubsetC C L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨toWilliams3 d m c, ?_⟩
  intro n
  obtain ⟨Cn, hWF, hMod, hd, hsz, hev⟩ := hc n
  exact ⟨⟨Cn, hWF, hMod, hd, hsz⟩, hev⟩

/-- 显式指数版本：`ACC0 d m L` 的多项式指数 `c` 被保留在桥的结论里。 -/
theorem acc0_to_williams3_exp {d m c : Nat} {L : List Bool → Prop}
    (hc : ∀ n : Nat, ∃ C : Circuit,
      C.WellFormed ∧ C.UsesModOnly m ∧ C.depth ≤ d ∧ C.size ≤ (n + 3) ^ c ∧
      ∀ x : List Bool, x.length = n → (L x ↔ C.eval x = true)) :
    RouteWilliams3.SubsetC (toWilliams3 d m c) L := by
  intro n
  obtain ⟨Cn, hWF, hMod, hd, hsz, hev⟩ := hc n
  exact ⟨⟨Cn, hWF, hMod, hd, hsz⟩, hev⟩

/-! ## §3 防退化：深度 0 的两侧都恰是「恒假语言」

E8 的 `acc0_zero_iff : ACC0 0 m L ↔ ∀ x, ¬ L x`。这里证明桥的另一侧
（W3 的 `SubsetC`）在深度 0 时给出**同一个**谓词，于是

  `ACC0 0 m L ↔ SubsetC (toWilliams3 0 m c) L`

对任意 `c` 成立。这条等价同时说明：

* 桥不是空转（恒假语言确实在像里，用空电路实现）；
* 桥没有把类放大（深度 0 时它排除一切在某个输入上为真的语言）。 -/

/-- 深度 0 的 `SubsetC` 恰是恒假语言。 -/
theorem subsetC_toWilliams3_zero_iff (m c : Nat) (L : List Bool → Prop) :
    RouteWilliams3.SubsetC (toWilliams3 0 m c) L ↔ ∀ x, ¬ L x := by
  constructor
  · -- 深度 0 ⇒ 电路节点表为空 ⇒ eval 恒 false。
    intro h x hx
    obtain ⟨C, hC⟩ := h x.length
    have hd0 : C.1.depth = 0 := by
      have hle : C.1.depth ≤ 0 := C.2.2.2.1
      omega
    have hnil : C.1.nodes = [] := by
      cases hns : C.1.nodes with
      | nil => rfl
      | cons a as =>
          have ha : a ∈ C.1.nodes := by rw [hns]; simp
          have hlt := C.2.1.2.1 a ha
          rw [hd0] at hlt
          exact absurd hlt (Nat.not_lt_zero a.level)
    have hev : C.1.eval x = false := by
      simp [Circuit.eval, Circuit.vals, hnil]
    have hiff := hC x rfl
    change L x ↔ C.1.eval x = true at hiff
    rw [hev] at hiff
    exact absurd (hiff.mp hx) (by simp)
  · -- 反向：恒假语言用空电路实现（每个长度都是同一个空电路）。
    intro h n
    refine ⟨⟨⟨[], 0, 0⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [Circuit.WellFormed]
    · simp [Circuit.UsesModOnly]
    · simp
    · simp [Circuit.size]
    · intro x _
      have hx : ¬ L x := h x
      change L x ↔ (⟨[], 0, 0⟩ : Circuit).eval x = true
      simp [Circuit.eval, Circuit.vals, hx]

/-- **E8 的 `acc0_zero_iff` 与桥完全一致**：深度 0 时语法侧与 W3 侧同义。 -/
theorem acc0_zero_iff_subsetC (m c : Nat) (L : List Bool → Prop) :
    ACC0 0 m L ↔ RouteWilliams3.SubsetC (toWilliams3 0 m c) L :=
  (acc0_zero_iff m L).trans (subsetC_toWilliams3_zero_iff m c L).symm

/-- 非空性：恒假语言在深度 0 的像里。 -/
example (m c : Nat) :
    RouteWilliams3.SubsetC (toWilliams3 0 m c) (fun _ => False) :=
  (subsetC_toWilliams3_zero_iff m c _).mpr (fun _ h => h)

/-- 非退化：深度 0 的像**不**包含恒真语言（否则桥会把类放大）。 -/
example (m c : Nat) :
    ¬ RouteWilliams3.SubsetC (toWilliams3 0 m c) (fun _ => True) := by
  intro h
  have hf := (subsetC_toWilliams3_zero_iff m c (fun _ => True)).mp h []
  exact hf trivial

/-- 深度 1 的像里有**非常值**语言（`x ↦ x₀`）：单节点 `inp 0` 电路，
    深度 1、规模 1、模数约束空洞成立。这排除了「桥只装得下恒假语言」的退化读法。 -/
theorem x0_mem_toWilliams3 :
    RouteWilliams3.SubsetC (toWilliams3 1 2 0) (fun x => x.getD 0 false = true) := by
  intro n
  refine ⟨⟨{ nodes := [⟨Gate.inp 0, 0⟩], fanin := 0, depth := 1 }, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro m hm
      simp only [List.mem_singleton] at hm
      subst hm
      simp [Gate.arity]
    · intro m hm
      simp only [List.mem_singleton] at hm
      subst hm
      simp
    · intro j m hj i hi
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          have hm : m = ⟨Gate.inp 0, 0⟩ := by simpa using hj.symm
          subst hm
          simp [Gate.refs] at hi
      | succ k => simp at hj
  · intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    simp [Gate.AllModEq]
  · simp
  · simp [Circuit.size]
  · intro x _
    change (x.getD 0 false = true) ↔
      Circuit.eval ({ nodes := [⟨Gate.inp 0, 0⟩], fanin := 0, depth := 1 } : Circuit) x = true
    simp [Circuit.eval, Circuit.vals, Circuit.step, Gate.eval]

end ACC0ToWilliams3
end PvsNP

namespace PvsNP
namespace ACC0ToWilliams3

open PvsNP.ACC0Syntax

/-! ## §4 E8 的 `Narrow` / 规模界 与 W3 的 `hSize` 对齐

先复述两边的形状（不改任何定义）：

* E8：`Narrow C := C.size ≤ C.depth * C.fanin`，
  `size_le_pow_of_narrow : Narrow C → C.size ≤ (C.fanin + 1) ^ C.depth`；
  另外 `ACC0` 的定义本身就带 `C.size ≤ (n + 3) ^ c`。
* W3：`hSize : ∀ n, Sr n ≤ hAlg.sizeLimit (n ^ c)`。

`hSize` 比较的是**两个外部函数** `Sr`（归约产出的 refute 电路规模）与
`hAlg.sizeLimit`（SAT 算法的规模门槛）。它不是 ACC⁰ 语法的推论：
`sizeLimit` 是 `ACCSATAlgorithm` 结构里没有约束的字段（§4.3 给了机器检验的实例）。
所以下面的对齐分三层：

1. **电路级**（可推）：E8 的规模界给出具体数值上界
   `size ≤ (n+3)^c` 或（窄电路）`size ≤ (fanin+1)^depth ≤ (F+1)^D`；
2. **门槛级**（可推，但需一条数值假设）：若算法门槛支配上述界，则
   该电路的规模落在门槛内 —— 这正是 `hSize` 对单个 `n` 的内容；
3. **接口级**（推不出，显式假设）：`Narrow` 本身不能由 `WellFormed` 推出；
   `sizeLimit` 支配多项式界也不能由任何定义推出。两条都如实留作假设。 -/

/-- E8 的窄性规模界（原样复用，不改 E8）。 -/
theorem narrow_size_le (C : Circuit) (hN : Narrow C) :
    C.size ≤ (C.fanin + 1) ^ C.depth :=
  size_le_pow_of_narrow C hN

/-- 带外部扇入/深度上界的窄性规模界：`size ≤ (F+1)^D`。
    这是把 E8 的 `(fanin+1)^depth` 变成与具体电路无关的常数界的那一步，
    也是 `hSize` 里 `Sr` 的自然候选上界。 -/
theorem narrow_size_le_of_bounds {C : Circuit} (hN : Narrow C) {F D : Nat}
    (hF : C.fanin ≤ F) (hD : C.depth ≤ D) :
    C.size ≤ (F + 1) ^ D := by
  have h1 : C.size ≤ (C.fanin + 1) ^ C.depth := size_le_pow_of_narrow C hN
  have h2 : (C.fanin + 1) ^ C.depth ≤ (F + 1) ^ C.depth :=
    Nat.pow_le_pow_left (by omega) _
  have h3 : (F + 1) ^ C.depth ≤ (F + 1) ^ D :=
    Nat.pow_le_pow_right (by omega : 0 < F + 1) hD
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- `AccCircuit` 的规模直接受 ACC⁰ 的多项式界控制（subtype 的第四条约束）。 -/
theorem accCircuit_size_le (d m c₀ n : Nat) (C : AccCircuit d m c₀ n) :
    C.1.size ≤ (n + 3) ^ c₀ :=
  C.2.2.2.2

/-- 电路级对齐（多项式界 → 门槛）：若门槛支配 `(n+3)^c₀`，
    则任何 `AccCircuit` 都落在门槛内。 -/
theorem accCircuit_le_sizeLimit (d m c₀ n : Nat) (C : AccCircuit d m c₀ n)
    {limit : Nat} (hlim : (n + 3) ^ c₀ ≤ limit) :
    C.1.size ≤ limit :=
  Nat.le_trans (accCircuit_size_le d m c₀ n C) hlim

/-- 电路级对齐（窄性界 → 门槛）：窄电路在 `fanin ≤ F`、`depth ≤ D` 时
    规模 ≤ `(F+1)^D`，因此落在任何支配该界的门槛内。 -/
theorem narrow_le_sizeLimit {C : Circuit} (hN : Narrow C) {F D : Nat}
    (hF : C.fanin ≤ F) (hD : C.depth ≤ D) {limit : Nat}
    (hlim : (F + 1) ^ D ≤ limit) :
    C.size ≤ limit :=
  Nat.le_trans (narrow_size_le_of_bounds hN hF hD) hlim

/-- **`hSize` 的通用转移引理**：把「`Sr` 被某个界 `B` 控制」与
    「算法门槛支配 `B`」两条合成 W3 的 `hSize`。

    两条前提都是**显式**的：第一条来自 E8（`B` 取 `(n+3)^c` 或 `(F+1)^D`），
    第二条是算法门槛的数值性质，不能从定义推出（见 §4.3）。 -/
theorem hSize_of_bound {CL : RouteWilliams3.CircuitClass}
    (alg : RouteWilliams3.ACCSATAlgorithm CL) (c : Nat)
    (Sr B : Nat → Nat)
    (hSr : ∀ n, Sr n ≤ B n)
    (hlim : ∀ n, B n ≤ alg.sizeLimit (n ^ c)) :
    ∀ n, Sr n ≤ alg.sizeLimit (n ^ c) :=
  fun n => Nat.le_trans (hSr n) (hlim n)

/-- `hSize` 的 ACC⁰ 多项式版：`B n = (n^c + 3)^c₀`。
    这正是「refute 电路也是长度 `n^c` 的 ACC⁰ 电路」时的规模上界。 -/
theorem hSize_of_acc0_poly {CL : RouteWilliams3.CircuitClass}
    (alg : RouteWilliams3.ACCSATAlgorithm CL) (c c₀ : Nat) (Sr : Nat → Nat)
    (hSr : ∀ n, Sr n ≤ (n ^ c + 3) ^ c₀)
    (hlim : ∀ n, (n ^ c + 3) ^ c₀ ≤ alg.sizeLimit (n ^ c)) :
    ∀ n, Sr n ≤ alg.sizeLimit (n ^ c) :=
  hSize_of_bound alg c Sr (fun n => (n ^ c + 3) ^ c₀) hSr hlim

/-- `hSize` 的窄性版：`B n = (F+1)^D`（`F`、`D` 是全局扇入/深度上界）。 -/
theorem hSize_of_narrow {CL : RouteWilliams3.CircuitClass}
    (alg : RouteWilliams3.ACCSATAlgorithm CL) (c F D : Nat) (Sr : Nat → Nat)
    (hSr : ∀ n, Sr n ≤ (F + 1) ^ D)
    (hlim : ∀ n, (F + 1) ^ D ≤ alg.sizeLimit (n ^ c)) :
    ∀ n, Sr n ≤ alg.sizeLimit (n ^ c) :=
  hSize_of_bound alg c Sr (fun _ => (F + 1) ^ D) hSr hlim

/-! ### §4.2 `Narrow` 不能由 `WellFormed` 推出（机器检验的反例）

E8 的诚实说明是「一层可以任意宽」。这里把它钉成一个具体反例：
5 个 `inp` 门、深度 1、扇入 0 的电路是 `WellFormed` 的，但
`size = 5 > depth * fanin = 0`，所以 `Narrow` 假。

（这同时说明 `Narrow` 是真前提：没有它，`(fanin+1)^depth` 界不成立，
例如 5 个互不相干的输入门就被 `(0+1)^1 = 1` 排除。） -/

/-- 宽度不受 `WellFormed` 限制：5 个输入门、深度 1、扇入 0。 -/
def wideCircuit : Circuit where
  nodes := List.replicate 5 ⟨Gate.inp 0, 0⟩
  fanin := 0
  depth := 1

theorem wideCircuit_wf : wideCircuit.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hne : n = ⟨Gate.inp 0, 0⟩ := List.eq_of_mem_replicate hn
    subst hne
    simp [Gate.arity]
  · intro n hn
    have hne : n = ⟨Gate.inp 0, 0⟩ := List.eq_of_mem_replicate hn
    subst hne
    simp [wideCircuit]
  · intro j n hj i hi
    have hmem : n ∈ wideCircuit.nodes := List.mem_of_getElem? hj
    have hne : n = ⟨Gate.inp 0, 0⟩ := List.eq_of_mem_replicate hmem
    subst hne
    simp [Gate.refs] at hi

theorem wideCircuit_not_narrow : ¬ Narrow wideCircuit := by
  intro h
  simp [Narrow, wideCircuit, Circuit.size] at h

/-- `Narrow` **不是** `WellFormed` 的推论：显式反例。 -/
theorem narrow_not_implied_by_wellFormed :
    ∃ C : Circuit, C.WellFormed ∧ ¬ Narrow C :=
  ⟨wideCircuit, wideCircuit_wf, wideCircuit_not_narrow⟩

/-! ### §4.3 `sizeLimit` 也不受接口约束（`hSize` 必须显式假设）

W3 的 `ACCSATAlgorithm` 只要求 `correct` 与 `time_spec`；
`sizeLimit` 可以是任意函数。下面给一个合法的（空电路类的）算法实例，
其 `sizeLimit ≡ 0`。于是「`Sr n ≤ sizeLimit (n^c)`」不可能从接口推出：
取 `Sr ≡ 1` 就在 `n = 0` 处失败。 -/

/-- 空电路类（没有电路，故 SAT 算法空洞地正确）。 -/
def emptyClass : RouteWilliams3.CircuitClass where
  Circuit := fun _ => Empty
  size := fun _ e => Empty.elim e
  eval := fun _ e _ => Empty.elim e
  truthTable := fun _ e => Empty.elim e
  truthTable_length := fun _ e => Empty.elim e

/-- 空类上的合法 SAT 算法：`sizeLimit = 0`、`time = 0`。 -/
def emptyAlg : RouteWilliams3.ACCSATAlgorithm emptyClass where
  sizeLimit := fun _ => 0
  time := fun _ => 0
  saving := 1
  saving_pos := Nat.le_refl 1
  decide := fun _ e => Empty.elim e
  correct := fun _ e => Empty.elim e
  time_spec := fun _ => Nat.zero_le _

/-- 接口不约束门槛：存在合法实例使 `sizeLimit` 恒 0。 -/
theorem sizeLimit_unconstrained :
    ∃ (CL : RouteWilliams3.CircuitClass) (alg : RouteWilliams3.ACCSATAlgorithm CL),
      ∀ n, alg.sizeLimit n = 0 :=
  ⟨emptyClass, emptyAlg, fun _ => rfl⟩

/-- 因此 `hSize` 不能作为接口的推论：对 `emptyAlg`，任何 `Sr 0 ≥ 1` 都失败。 -/
theorem hSize_needs_explicit_hypothesis (Sr : Nat → Nat) (hSr : 1 ≤ Sr 0) :
    ¬ ∀ n, Sr n ≤ emptyAlg.sizeLimit n := by
  intro h
  have h0 : Sr 0 ≤ 0 := h 0
  omega

/-! ## §5 公理足迹自检 -/

#print axioms acc0_to_williams3
#print axioms acc0_to_williams3_exp
#print axioms subsetC_toWilliams3_zero_iff
#print axioms acc0_zero_iff_subsetC
#print axioms x0_mem_toWilliams3
#print axioms narrow_size_le_of_bounds
#print axioms accCircuit_le_sizeLimit
#print axioms narrow_le_sizeLimit
#print axioms hSize_of_bound
#print axioms hSize_of_acc0_poly
#print axioms hSize_of_narrow
#print axioms narrow_not_implied_by_wellFormed
#print axioms sizeLimit_unconstrained
#print axioms hSize_needs_explicit_hypothesis

end ACC0ToWilliams3
end PvsNP
