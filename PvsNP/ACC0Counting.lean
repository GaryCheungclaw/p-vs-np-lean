/-
  PvsNP/ACC0Counting.lean — M2k：把 Shannon 计数法搬到「带 mod 门」的门语法上（ACC⁰ 型）

  ## 0. 先回答一个决定结论形状的问题：`Gate` 能计数吗？

  `PvsNP/ACC0Concrete.lean` 的 `Gate n d`：

  * `modG (m : Nat) (hm : 2 ≤ m) (args : List Nat)` ——
    **`m` 是无界自然数**（只带一个 `2 ≤ m` 的证明），`args` 是**任意长度**的下标列表。

  ⇒ 对固定 `(n,d)`，`Gate n d` 是**无限类型**（`modG 2 …`、`modG 3 …`、`modG 4 …`
  全是不同门），没有 `Fintype` 实例，`Fintype.card` 根本不存在。
  见下面 `gate_no_fintype`：这条不是「技术困难」，是**定义上就不可能**。

  所以计数必须落在**显式有界片段**上（本文件 §1 的 `BGate n s M`）：

  * 扇入 ≤ 2（每条连接两个下标，和 `CountingBound.GC` 同规格）；
  * mod 模数 `m ∈ [2, M+1]`（编码用 `Fin M`，`m = val + 2`）；
  * 下标 `∈ Fin (n+s+1)`（`n` 个输入 + 最多 `s` 个门值 + 1 个越界位，越界读 `false`）。

  **和 `Gate` 的关系（§6）**：`and/or/not/输入/mod` 的**求值语义逐字等于**
  `ACC0Concrete.Gate.eval`（§2 四条 `*_eq_gate` 引理）；但 `Gate` 允许无界 `m`、无界扇入，
  本文件只数 `m ≤ M+1`、扇入 2 的电路 —— 所以结论是关于**这个显式类**的，
  不能直接读成「不在 ACC⁰」。

  ## 1. 结果

  * `Kacc0 n s M = (5 + M)·(n+s+1)²`：一扇门的可选项数（**精确等式**，`card_BGate`）；
  * `card_codes_acc`：`size ≤ s` 的电路编码数 = `Kacc0^s · (n+s+1)`（精确等式）；
  * `exists_hard_acc0`（**无条件**）：`Kacc0^s·(n+s+1) < 2^(2^n) → ∃ 函数，本类电路算不出来`；
  * 具体实例 `(n,s,M) = (5,3,4)`：`729³·9 = 3 486 784 401 < 2^32`；
  * `acc0_counting_limit`：天花板仍是 `2^n`；并且**层次差**写在 §6（本轮最重要的诚实边界）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.CountingBound

set_option linter.unusedVariables false

namespace PvsNP
namespace ACC0Counting

open PvsNP.BitsOfN (bitsOf)
open PvsNP.ACC0Concrete (Gate)
open PvsNP.CountingBound (bit evalBasic Basic foldl_append_length card_bool_funs)

/-! ## §0 `Gate n d` 不能计数：`m` 无界 ⇒ 类型无限 -/

/-- `Gate n d` 是无限类型：`k ↦ modG (k+2) _ []` 是 `Nat` 到门的单射。 -/
theorem gate_infinite (n d : Nat) : Infinite (Gate n d) := by
  refine Infinite.of_injective (fun k : Nat => Gate.modG (k + 2) (by omega) []) ?_
  intro a b h
  have hm : a + 2 = b + 2 := by
    have := congrArg (fun g => match g with | .modG m _ _ => m | _ => 0) h
    simpa using this
  omega

/-- 所以 `Gate n d` 上没有 `Fintype` 实例 —— 计数必须另起有界片段。 -/
theorem gate_no_fintype (n d : Nat) : ¬ Nonempty (Fintype (Gate n d)) :=
  fun ⟨h⟩ => (gate_infinite n d).not_finite h.finite

/-! ## §1 有界门编码 `BGate n s M` 与门数 `Kacc0`

一扇门要选：门型 + 一两个下标。

* `Basic n s`（复用 `CountingBound.Basic`）：`tag ∈ Fin 5` = 输入/∧/∨/¬/常数；
* `ModM n s M`：`Fin M` 选 `m = val + 2 ∈ [2, M+1]`，加两个下标；
* 下标空间统一 `Fin (n+s+1)`：`n` 输入 + 最多 `s` 门值 + 1 越界位（读 `false`）。 -/

/-- mod 门编码：模数 `m = mr.val + 2 ∈ [2, M+1]`，加两个操作数下标。 -/
abbrev ModM (n s M : Nat) : Type := Fin M × Fin (n + s + 1) × Fin (n + s + 1)

/-- 一扇门的全部编码：`inl` = 普通门（输入/∧/∨/¬/常数），`inr` = mod 门。 -/
abbrev BGate (n s M : Nat) : Type := Basic n s ⊕ ModM n s M

/-- **门数**：`Kacc0 n s M = (5 + M)·(n+s+1)²`（5 种基本门型 + `M` 种 mod 模数，配 `a²` 对下标）。 -/
def Kacc0 (n s M : Nat) : Nat :=
  let a := n + s + 1
  (5 + M) * (a * a)

/-- 因式形式（给人看；`#eval` 用展开式，定理用这个）。 -/
theorem Kacc0_eq (n s M : Nat) : Kacc0 n s M = (M + 5) * (n + s + 1) ^ 2 := by
  simp only [Kacc0]; ring

/-- **一扇门的选择数**：恰好 `Kacc0 n s M`（等式，不是估计）。 -/
theorem card_BGate (n s M : Nat) : Fintype.card (BGate n s M) = Kacc0 n s M := by
  simp [BGate, ModM, Kacc0, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- `Kacc0 ≥ 2`（后面天花板定理要用）。 -/
theorem Kacc0_ge_two (n s M : Nat) : 2 ≤ Kacc0 n s M := by
  have ha : 1 ≤ n + s + 1 := by omega
  have haa : 1 ≤ (n + s + 1) * (n + s + 1) := Nat.mul_le_mul ha ha
  have h5 : 5 ≤ 5 + M := by omega
  have := Nat.mul_le_mul h5 haa
  simp only [Kacc0]
  omega

/-! ## §2 语义：与 `ACC0Concrete.Gate.eval` 逐字对齐

`bit`/`evalBasic` 直接复用 `CountingBound`（同一套下标约定、同一套 `getD` 越界读 `false`）。 -/

/-- mod 门求值：`(v[i] + v[j]) % m = 0`，`m = mr.val + 2 ≥ 2`。 -/
def evalModM {n s M : Nat} (vals : List Bool) (g : ModM n s M) : Bool :=
  decide (((if bit vals g.2.1.val then 1 else 0)
            + (if bit vals g.2.2.val then 1 else 0)) % (g.1.val + 2) = 0)

/-- 单门求值（分派到普通门 / mod 门）。 -/
def evalBGate {n s M : Nat} (x vals : List Bool) : BGate n s M → Bool
  | Sum.inl g => evalBasic x vals g
  | Sum.inr g => evalModM vals g

/-- 按顺序算完全部门，得到门值表（长度 `s`）。 -/
def evalAllAcc {n s M : Nat} (x : List Bool) (c : Fin s → BGate n s M) : List Bool :=
  (List.ofFn c).foldl (fun vals g => vals ++ [evalBGate x vals g]) []

/-- `evalAllAcc` 的长度恰为 `s`。 -/
theorem evalAllAcc_length {n s M : Nat} (x : List Bool) (c : Fin s → BGate n s M) :
    (evalAllAcc x c).length = s := by
  have h := foldl_append_length (β := Bool)
    (f := fun vals g => vals ++ [evalBGate (n := n) (s := s) (M := M) x vals g])
    (fun vals a => by simp) (List.ofFn c) []
  simpa [evalAllAcc, List.length_ofFn] using h

/-- `bit` 就是 `List.getD` 的 `getElem?` 形式；显式化以便 `simp` 对齐两边。 -/
theorem bit_eq_getD (vals : List Bool) (k : Nat) : bit vals k = vals[k]?.getD false := by
  simp [bit, List.getD_eq_getElem?_getD]

/-- ⋀ 门：`evalBasic` 的 tag 1 与 `Gate.andG` 同值。 -/
theorem eval_and_eq_gate {n s} (x vals : List Bool) (i j : Fin (n + s + 1)) :
    evalBasic x vals ((1 : Fin 5), i, j) = @Gate.eval n 2 x vals (@Gate.andG n 2 i.val j.val) := by
  simp [evalBasic, Gate.eval, Gate.bit, bit_eq_getD]

/-- ⋁ 门：tag 2 与 `Gate.orG` 同值。 -/
theorem eval_or_eq_gate {n s} (x vals : List Bool) (i j : Fin (n + s + 1)) :
    evalBasic x vals ((2 : Fin 5), i, j) = @Gate.eval n 2 x vals (@Gate.orG n 2 i.val j.val) := by
  simp [evalBasic, Gate.eval, Gate.bit, bit_eq_getD]

/-- ¬ 门：tag 3 与 `Gate.notG` 同值。 -/
theorem eval_not_eq_gate {n s} (x vals : List Bool) (i j : Fin (n + s + 1)) :
    evalBasic x vals ((3 : Fin 5), i, j) = @Gate.eval n 2 x vals (@Gate.notG n 2 i.val) := by
  simp [evalBasic, Gate.eval, Gate.bit, bit_eq_getD]

/-- 输入门：下标 `< n` 时 tag 0 与 `Gate.inpG` 同值（`inpG` 要求 `Fin n`，
    所以这条只在 `i.val < n` 成立；越界下标读 `false`，`Gate` 里没有对应物）。 -/
theorem eval_inp_eq_gate {n s} (x vals : List Bool) (i j : Fin (n + s + 1))
    (hi : i.val < n) :
    evalBasic x vals ((0 : Fin 5), i, j) =
      @Gate.eval n 2 x vals (@Gate.inpG n 2 ⟨i.val, hi⟩) := by
  simp [evalBasic, Gate.eval]

/-- **mod 门：与 `Gate.modG` 同值**（这是本轮最要紧的桥：
    `Gate.modG m _ [i,j]` 的 `List.sum` 正好是 `b_i + b_j`）。 -/
theorem eval_mod_eq_gate {n s M} (x vals : List Bool) (g : ModM n s M) :
    evalModM vals g =
      @Gate.eval n 2 x vals
        (@Gate.modG n 2 (g.1.val + 2) (by omega) [g.2.1.val, g.2.2.val]) := by
  simp [evalModM, Gate.eval, Gate.bit, bit_eq_getD]

/-! ## §3 电路编码与计数 -/

/-- `s` 个门的电路编码 + 输出下标（输出取门值表第 `out` 项，越界为 `false`）。 -/
abbrev CircuitCodeAcc (n s M : Nat) : Type :=
  (Fin s → BGate n s M) × Fin (n + s + 1)

/-- **电路数**：恰好 `Kacc0^s · (n+s+1)`（`size ≤ s` 可补常数门到恰好 `s`，常数门就在编码里）。 -/
theorem card_codes_acc (n s M : Nat) :
    Fintype.card (CircuitCodeAcc n s M) = Kacc0 n s M ^ s * (n + s + 1) := by
  have h : Fintype.card (CircuitCodeAcc n s M)
      = Fintype.card (BGate n s M) ^ s * (n + s + 1) := by
    simp [CircuitCodeAcc, Fintype.card_prod, Fintype.card_fin]
  rw [h, card_BGate]

/-- 编码电路的求值。 -/
def evalCodeAcc {n s M : Nat} (x : List Bool) (c : CircuitCodeAcc n s M) : Bool :=
  (evalAllAcc x c.1).getD c.2.val false

/-- 编码电路对应的布尔函数。 -/
def codeToFunAcc (n s M : Nat) (c : CircuitCodeAcc n s M) : Fin (2 ^ n) → Bool :=
  fun i => evalCodeAcc (bitsOf n i.val) c

/-- 「`f` 能被本类 `size ≤ s` 的电路算出来」。 -/
def ComputableAcc (n s M : Nat) (f : Fin (2 ^ n) → Bool) : Prop :=
  ∃ c : CircuitCodeAcc n s M, f = codeToFunAcc n s M c

/-! ## §4 主定理：存在算不出来的函数（无条件，鸽笼） -/

/-- **主定理（无任何假设，除一条对具体 `(n,s,M)` 可判定的数值不等式）**：
    若 `Kacc0^s·(n+s+1) < 2^(2^n)`，则存在 `n` 变量布尔函数，
    本类**任何** `size ≤ s` 的电路都算不出来。

    因为本类（扁平、任意层序）**包含**任意 `depth ≤ 2` 的同规格电路，
    所以结论对「depth ≤ 2 且 size ≤ s」的电路也成立（不可被大类算 ⇒ 不可被子类算）。 -/
theorem exists_hard_acc0 (n s M : Nat)
    (h : Kacc0 n s M ^ s * (n + s + 1) < 2 ^ (2 ^ n)) :
    ∃ f : Fin (2 ^ n) → Bool, ¬ ComputableAcc n s M f := by
  by_contra hnot
  have hcov : ∀ f : Fin (2 ^ n) → Bool, ComputableAcc n s M f := by
    intro f
    by_contra hf
    exact hnot ⟨f, hf⟩
  have hsurj : Function.Surjective (codeToFunAcc n s M) := by
    intro f
    obtain ⟨c, hc⟩ := hcov f
    exact ⟨c, hc.symm⟩
  have hle : Fintype.card (Fin (2 ^ n) → Bool) ≤ Fintype.card (CircuitCodeAcc n s M) :=
    Fintype.card_le_of_surjective _ hsurj
  rw [card_bool_funs, card_codes_acc] at hle
  omega

/-! ## §5 具体实例：数字 -/

/-- `Kacc0 5 3 4 = 9·81 = 729`。 -/
theorem Kacc0_5_3_4 : Kacc0 5 3 4 = 729 := by norm_num [Kacc0]

/-- `(n,s,M) = (5,3,4)`：`729³·9 = 3 486 784 401 < 2^32 = 4 294 967 296`。
    结论：存在 5 变量函数，本类 `size ≤ 3`（mod `m ≤ 5`）的电路算不出来。 -/
theorem hard_5_3_M4 : ∃ f : Fin 32 → Bool, ¬ ComputableAcc 5 3 4 f :=
  exists_hard_acc0 5 3 4 (by norm_num [Kacc0])

/-- `(n,s,M) = (6,5,4)`：`1296⁵·12 ≈ 4.4·10¹⁶ < 2^64 ≈ 1.84·10¹⁹`。 -/
theorem hard_6_5_M4 : ∃ f : Fin 64 → Bool, ¬ ComputableAcc 6 5 4 f :=
  exists_hard_acc0 6 5 4 (by norm_num [Kacc0])

/-- `(n,s,M) = (6,5,11)`：`2304⁵·12 ≈ 7.8·10¹⁷ < 2^64`（模数放到 `m ≤ 13` 仍成立）。 -/
theorem hard_6_5_M11 : ∃ f : Fin 64 → Bool, ¬ ComputableAcc 6 5 11 f :=
  exists_hard_acc0 6 5 11 (by norm_num [Kacc0])

/-- 一个显式编码（全常数门），用来证明 `ComputableAcc` 不空（否则「算不出来」是空话）。 -/
def someCode (n s M : Nat) : CircuitCodeAcc n s M :=
  (fun _ => (Sum.inl ((0 : Fin 5), (⟨0, by omega⟩ : Fin (n + s + 1)),
    (⟨0, by omega⟩ : Fin (n + s + 1))) : BGate n s M),
   (⟨0, by omega⟩ : Fin (n + s + 1)))

/-- `ComputableAcc` 有实例：至少每个编码函数都是可算的。 -/
theorem computableAcc_nonempty (n s M : Nat) :
    ComputableAcc n s M (codeToFunAcc n s M (someCode n s M)) := ⟨_, rfl⟩

/-- **鸽笼说不出是「哪一个」**：可算与不可算的函数同时存在，
    所以 `exists_hard_acc0` 的 ∃ 不能被具体化成任何指定函数。 -/
theorem hard_and_computable (n s M : Nat)
    (h : Kacc0 n s M ^ s * (n + s + 1) < 2 ^ (2 ^ n)) :
    (∃ f, ¬ ComputableAcc n s M f) ∧ (∃ f, ComputableAcc n s M f) :=
  ⟨exists_hard_acc0 n s M h, ⟨_, computableAcc_nonempty n s M⟩⟩

/-! ## §6 诚实边界（本轮最重要的一节，读三遍）

### 6.1 天花板同样是 `2^n`

`s ≥ 2^n` 时前提必假（`Kacc0 ≥ 2`），所以计数法最多只能做到 `s < 2^n` —— 指数级 size。
可 P vs NP 要的是**多项式** size 的下界（而且是对**具体**语言）。差一个指数。

### 6.2 「存在某个函数」 vs 「具体语言（SAT）」—— 整整差一个层次

`exists_hard_acc0` 说：**存在**一个函数，任何本类 `size ≤ s` 的电路都算不出。
Williams（2011，本仓库另一条线）要的是：**具体语言** `SAT`（或 NEXP 里某个具体语言）
不在**多项式 size** 的 ACC⁰ 里。差距是双重的：

1. **量化**：`∃ f` ↛ `SAT`。鸽笼只告诉你难函数**存在**，指不出名字；
   而 P vs NP 恰恰是关于 SAT 这个**指定**函数（见 `hard_and_computable`：可算的也在）。
2. **size 量级**：`s ≈ 2^n/n`（指数） vs `s = n^k`（多项式）。窗口只在指数级打开。

### 6.3 更狠的一点：就算把 6.1/6.2 都补齐，AC⁰/ACC⁰ 的下界也不等于 P ≠ NP

* `PARITY ∉ AC⁰`（Furst–Saxe–Sipser 1981 / Håstad 1986）是**无条件**的，比计数法强得多
  （多项式 size、具体函数），它都没能给出 P ≠ NP；
* Williams 的 `NEXP ⊄ ACC⁰` 是**真定理**，也**不**直接蕴含 P ≠ NP ——
  因为 ACC⁰ 是一个**很小的类**（`ACC⁰ ⊆ TC⁰ ⊆ NC¹`），
  「某个类不在小类里」离「P 与 NP 不同」还隔着整条层级。
* 所以本文件的定理**连 Williams 的一步都不是**：它是「下界**存在**」的记账练习，
  把 `CountingBound` 的算盘从 `and/or/not` 扩到 `mod` 门而已，**没有新增数学力量**。

### 6.4 还有一条：本文件数的是**片段**，不是 `Gate`/ACC⁰ 全体

`m ≤ M+1`、扇入 2 —— 而 `Gate` 允许无界 `m` 与无界扇入（`gate_no_fintype`）。
所以「本类算不出来」**不能**直接读成「不在 ACC⁰」。它是关于一个显式定义的小类的真命题。

**结论：这一轮不是通往 P ≠ NP 的一步。计数法在任何精度下都到不了那里。**
-/

/-- **天花板**：`s ≥ 2^n` 时主定理前提必假（`Kacc0 ≥ 2`）。 -/
theorem acc0_counting_limit (n s M : Nat) (hs : 2 ^ n ≤ s) :
    ¬ (Kacc0 n s M ^ s * (n + s + 1) < 2 ^ (2 ^ n)) := by
  intro h
  have hK : 2 ≤ Kacc0 n s M := Kacc0_ge_two n s M
  have h1 : 2 ^ s ≤ Kacc0 n s M ^ s := Nat.pow_le_pow_left hK s
  have h2 : 2 ^ (2 ^ n) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hpos : 0 < n + s + 1 := by omega
  have h3 : Kacc0 n s M ^ s ≤ Kacc0 n s M ^ s * (n + s + 1) :=
    Nat.le_mul_of_pos_right _ hpos
  have h4 : 2 ^ (2 ^ n) ≤ Kacc0 n s M ^ s * (n + s + 1) := le_trans h2 (le_trans h1 h3)
  omega

/-- 例：`n = 5` 时计数法在 `s ≥ 32` 处必然失效。 -/
theorem acc0_dies_at_32 : ¬ (Kacc0 5 32 4 ^ 32 * 38 < 2 ^ (2 ^ 5)) :=
  acc0_counting_limit 5 32 4 (by norm_num)

/-! ## §7 `#eval`：数值对照 -/

-- 一扇门的选项数 `Kacc0`
#eval [(5, 3, 4), (5, 3, 8), (6, 5, 4), (6, 5, 11), (7, 9, 4)].map
  (fun t => (t.1, t.2.1, t.2.2, Kacc0 t.1 t.2.1 t.2.2))

-- 电路数（左） vs 函数数（右）；`true` = 计数法可用
#eval [(5, 3, 4), (6, 5, 4), (6, 5, 11), (7, 9, 4), (4, 3, 4)].map
  (fun t =>
    let n := t.1; let s := t.2.1; let M := t.2.2
    (n, s, M, Kacc0 n s M ^ s * (n + s + 1), 2 ^ (2 ^ n),
      decide (Kacc0 n s M ^ s * (n + s + 1) < 2 ^ (2 ^ n))))

-- `M` 从 2 涨到 16（模数上限 4..18）在 (6,5) 上的窗口宽度变化（全 true = 窗口都还在）
#eval [2, 4, 8, 11, 14, 16].map
  (fun M => (M, Kacc0 6 5 M, decide (Kacc0 6 5 M ^ 5 * 12 < 2 ^ (2 ^ 6))))

/-! ## §8 非空性实测：一个真的 mod 门电路（XOR） -/

/-- XOR，4 个门（下标空间 `Fin 7`，`size = 4`，`M = 2` 即 `m ∈ {2,3}`）：
    `0:x0  1:x1  2: mod₂(0,1)`（= XNOR）`3: ¬2`（= XOR），输出 3。 -/
def xorAcc : CircuitCodeAcc 2 4 2 :=
  (fun k =>
    match k.val with
    | 0 => Sum.inl ((0 : Fin 5), (⟨0, by decide⟩ : Fin 7), (⟨0, by decide⟩ : Fin 7))
    | 1 => Sum.inl ((0 : Fin 5), (⟨1, by decide⟩ : Fin 7), (⟨0, by decide⟩ : Fin 7))
    | 2 => Sum.inr ((0 : Fin 2), (⟨0, by decide⟩ : Fin 7), (⟨1, by decide⟩ : Fin 7))
    | _ => Sum.inl ((3 : Fin 5), (⟨2, by decide⟩ : Fin 7), (⟨0, by decide⟩ : Fin 7)),
   (⟨3, by decide⟩ : Fin 7))

-- 真值表：应为 [false, true, true, false]；门值表长度应为 4
#eval (List.finRange 4).map (fun i => evalCodeAcc (bitsOf 2 i.val) xorAcc)
#eval (evalAllAcc (bitsOf 2 1) xorAcc.1).length

-- 与手算 XOR 逐位对照（全 true）
#eval (List.finRange 4).map (fun i =>
  let x := bitsOf 2 i.val
  (evalCodeAcc x xorAcc) == (x.getD 0 false != x.getD 1 false))

end ACC0Counting
end PvsNP
