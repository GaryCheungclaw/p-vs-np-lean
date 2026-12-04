/-
  PvsNP/CountingBound.lean — M2j：仓库里**第一条真正的电路下界**（Shannon 1949 计数法）

  前面所有结果都是「哪条路不通」。这一张做最古老也最干净的下界：**数数**。

  ## 想法（三行）

  1. 一个 `s` 个门、`n` 个输入的电路，只是一个「门表」：每个门从有限的门型集合里挑一个，
     再从 `n + s + 1` 个可选下标里挑一两个。所以**电路总数 ≤ K(n,s)^s · (n+s+1)**，
     其中 `K(n,s) = (s+6)·(n+s+1)²` 是**一扇门的可选项数上界**（下面 §1）。
  2. `n` 变量布尔函数一共 `2^(2^n)` 个（每个真值表一位）。
  3. 若 `K(n,s)^s·(n+s+1) < 2^(2^n)`，则**电路比函数少** —— 必有一个函数没被任何
     `size ≤ s` 的电路算出来。这就是 `exists_hard_function`，**无条件真定理**，
     不含任何假设（唯一前提是那条数值不等式，而它是对具体 `(n,s)` 可判定的）。

  ## 门的模型（明确写出来，避免「假电路」）

  计数用的语法 `GC n s` 是「**扇入 ≤ 2 的 de Morgan 基 + 常数 + mod 门**」：

  * `tag 0`：输入门，读 `x[i]`；
  * `tag 1/2/3`：`v[i] ∧ v[j]`、`v[i] ∨ v[j]`、`¬v[i]`；
  * `tag 4`：常数门（按 `j` 的奇偶给 `true`/`false`）；
  * `Sum.inr`：mod 门 `(v[i] + v[j]) % (m+2) = 0`，`m+2 ∈ [2, s+1]`。

  下标一律取 `Fin (n+s+1)`：下标记的是**此前算出的门值表**（长度 ≤ `s`），
  越界读 `false`（与 `ACC0Concrete.Gate.bit` 的 `getD` 约定一致）。
  这一层比 `Circuit n d` 的语法**宽**（多给了越界下标、常数门、mod 门），
  对「存在算不出来的函数」只会**更强**，不会更弱。

  ## 诚实边界（§6，必须读）

  计数法给出的是 `s > 2^n / n` 量级的下界，而且只是「**存在某个**函数难」，
  不是「某个**具体**函数（SAT、CLIQUE…）难」。P vs NP 需要的恰恰是后者 +
  多项式界。所以本文件的结论**对 P vs NP 无用**——Shannon 1949 就知道这件事。
  它是「下界存在」的第一个严格样本，不是最后一步。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；`#print axioms` 只应见
  `{propext, Classical.choice, Quot.sound}` 的子集（本文件连这些都未必用得上）。
-/

import PvsNP.ACC0Concrete

set_option linter.unusedVariables false

namespace PvsNP
namespace CountingBound

open PvsNP.BitsOfN (bitsOf)

/-! ## §1 门编码与门数上界 `K(n,s)`

一个门要选的就是：**门型** + **一两个操作数下标**。
可选下标是 `n + s + 1` 个（`n` 个输入 + 最多 `s` 个门值 + 一个越界位，越界读 `false`）。 -/

/-- 非 mod 门的编码：`tag ∈ {0,…,4}`（输入/∧/∨/¬/常数），加两个下标。 -/
abbrev Basic (n s : Nat) : Type := Fin 5 × Fin (n + s + 1) × Fin (n + s + 1)

/-- mod 门的编码：模数 `m = m.val + 2`（保证 `≥ 2`），加两个下标。 -/
abbrev ModG (n s : Nat) : Type := Fin (s + 1) × Fin (n + s + 1) × Fin (n + s + 1)

/-- 一个门的全部编码：`inl` = 普通门，`inr` = mod 门。 -/
abbrev GC (n s : Nat) : Type := Basic n s ⊕ ModG n s

/-- `s` 个门的电路编码 + 输出下标（输出取门值表第 `out` 项，越界为 `false`）。

    注意：这里是**恰好 `s` 个门**。`size ≤ s` 的电路总能拿常数门补齐到恰好 `s` 个门
    （常数门就在 `GC` 里），所以「恰好 `s`」这一层也覆盖了「`size ≤ s`」。 -/
abbrev CircuitCode (n s : Nat) : Type := (Fin s → GC n s) × Fin (n + s + 1)

/-- **门数上界**（显式、可计算）：

    `K(n,s) = 5·a² + (s+1)·a²`，其中 `a = n + s + 1`

    = `(s+6)·(n+s+1)²` —— 5 种非 mod 门型 + `s+1` 种 mod 模数，各配 `a²` 对下标。 -/
def GK (n s : Nat) : Nat :=
  let a := n + s + 1
  5 * (a * a) + (s + 1) * (a * a)

/-- `K` 的因式形式（给人看的；`#eval` 用左边，定理用右边）。 -/
theorem GK_eq (n s : Nat) : GK n s = (s + 6) * (n + s + 1) ^ 2 := by
  simp only [GK]; ring

/-! ## §2 语义：门 → 值表 -/

/-- 取门值表第 `k` 项，越界读 `false`（与 `ACC0Concrete.Gate.bit` 一致）。 -/
def bit (vals : List Bool) (k : Nat) : Bool := vals.getD k false

/-- 普通门求值：tag 0 = 输入；1 = ∧；2 = ∨；3 = ¬；4 = 常数（`j` 偶为 `true`）。 -/
def evalBasic {n s : Nat} (x vals : List Bool) (g : Basic n s) : Bool :=
  match g.1.val with
  | 0 => x.getD g.2.1.val false
  | 1 => bit vals g.2.1.val && bit vals g.2.2.val
  | 2 => bit vals g.2.1.val || bit vals g.2.2.val
  | 3 => !bit vals g.2.1.val
  | _ => decide (g.2.2.val % 2 = 0)

/-- mod 门求值：`(v[i] + v[j]) % m = 0`，`m = m.val + 2 ≥ 2`。 -/
def evalMod {n s : Nat} (vals : List Bool) (g : ModG n s) : Bool :=
  decide (((if bit vals g.2.1.val then 1 else 0)
            + (if bit vals g.2.2.val then 1 else 0)) % (g.1.val + 2) = 0)

/-- 单门求值（分派到普通门 / mod 门）。 -/
def evalG {n s : Nat} (x vals : List Bool) : GC n s → Bool
  | Sum.inl g => evalBasic x vals g
  | Sum.inr g => evalMod vals g

/-- 按顺序算完全部 `s` 个门，得到门值表（长度 `s`）。 -/
def evalAll {n s : Nat} (x : List Bool) (c : Fin s → GC n s) : List Bool :=
  (List.ofFn c).foldl (fun vals g => vals ++ [evalG x vals g]) []

/-- 电路求值：门值表第 `out` 项；空表/越界为 `false`。 -/
def evalCode {n s : Nat} (x : List Bool) (c : CircuitCode n s) : Bool :=
  (evalAll x c.1).getD c.2.val false

/-- 一般的「每步追加一项」折叠的长度引理。 -/
theorem foldl_append_length {α β : Type} (f : List β → α → List β)
    (hf : ∀ vals a, (f vals a).length = vals.length + 1) :
    ∀ (l : List α) (init : List β), (l.foldl f init).length = init.length + l.length := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a rest ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (f init a), hf init a]
      simp only [List.length_cons]
      omega

/-- `evalAll` 的长度恰为门数 `s`（后面算例子要用）。 -/
theorem evalAll_length {n s : Nat} (x : List Bool) (c : Fin s → GC n s) :
    (evalAll x c).length = s := by
  have h := foldl_append_length (β := Bool)
    (f := fun vals g => vals ++ [evalG (n := n) (s := s) x vals g])
    (fun vals a => by simp) (List.ofFn c) []
  simpa [evalAll, List.length_ofFn] using h

/-! ## §3 计数：电路数 vs 函数数 -/

/-- **一扇门的选择数**：恰好 `K(n,s)`（等式，不是估计）。 -/
theorem card_GC (n s : Nat) : Fintype.card (GC n s) = GK n s := by
  simp [GC, Basic, ModG, GK, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- **电路数上界**：`size ≤ s` 的电路编码不超过 `K(n,s)^s · (n+s+1)`。 -/
theorem card_codes (n s : Nat) :
    Fintype.card (CircuitCode n s) = GK n s ^ s * (n + s + 1) := by
  have h : Fintype.card (CircuitCode n s)
      = Fintype.card (GC n s) ^ s * (n + s + 1) := by
    simp [CircuitCode, Fintype.card_prod, Fintype.card_fin]
  rw [h, card_GC]

/-- **函数数**：`n` 变量布尔函数（真值表）共 `2^(2^n)` 个。 -/
theorem card_bool_funs (n : Nat) :
    Fintype.card (Fin (2 ^ n) → Bool) = 2 ^ (2 ^ n) := by
  simp [Fintype.card_fin, Fintype.card_bool]

/-! ## §4 主定理：存在算不出来的函数 -/

/-- 编码电路对应的布尔函数（真值表向量）。 -/
def codeToFun (n s : Nat) (c : CircuitCode n s) : Fin (2 ^ n) → Bool :=
  fun i => evalCode (bitsOf n i.val) c

/-- 「`f` 能被 `size ≤ s` 的电路算出来」。 -/
def Computable (n s : Nat) (f : Fin (2 ^ n) → Bool) : Prop :=
  ∃ c : CircuitCode n s, f = codeToFun n s c

/-- **主定理（Shannon 1949，无条件）**：

    若 `K(n,s)^s·(n+s+1) < 2^(2^n)`，则存在一个 `n` 变量布尔函数，
    **任何** `size ≤ s` 的电路都算不出来。

    证明就是鸽笼：若每个函数都可算，则 `codeToFun` 是从电路到函数的满射，
    于是 `函数数 ≤ 电路数`，与 `电路数 < 函数数` 矛盾。 -/
theorem exists_hard_function (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) :
    ∃ f : Fin (2 ^ n) → Bool, ¬ Computable n s f := by
  by_contra hnot
  -- 反设：每个函数都可算
  have hcov : ∀ f : Fin (2 ^ n) → Bool, Computable n s f := by
    intro f
    by_contra hf
    exact hnot ⟨f, hf⟩
  -- 于是 `codeToFun` 满射
  have hsurj : Function.Surjective (codeToFun n s) := by
    intro f
    obtain ⟨c, hc⟩ := hcov f
    exact ⟨c, hc.symm⟩
  -- 满射 ⇒ 函数数 ≤ 电路数
  have hle : Fintype.card (Fin (2 ^ n) → Bool) ≤ Fintype.card (CircuitCode n s) :=
    Fintype.card_le_of_surjective _ hsurj
  rw [card_bool_funs, card_codes] at hle
  omega

/-! ## §5 具体实例：把不等式算成数字

`(n,s) = (5,3)`：`K(5,3) = 9·9² = 729`，`729³·9 = 3 486 784 401 < 2^32 = 4 294 967 296`。
于是「**存在一个 5 变量函数，需要超过 3 个门**」。
`(6,5)`、`(7,9)` 是更大的窗口（`s` 更大，结论更强）。 -/

/-- `K(6,5) = 1584`，`1584⁵·12 ≈ 1.20·10¹⁷ < 2^64 ≈ 1.84·10¹⁹`。 -/
theorem GK_6_5 : GK 6 5 = 1584 := by norm_num [GK]

/-- `K(7,9) = 4335`，`4335⁹·17 ≈ 9.19·10³³ < 2^128 ≈ 3.40·10³⁸`。 -/
theorem GK_7_9 : GK 7 9 = 4335 := by norm_num [GK]

/-- `K(5,3) = 729`，`729³·9 = 3 486 784 401 < 2^32 = 4 294 967 296`。 -/
theorem GK_5_3 : GK 5 3 = 729 := by norm_num [GK]

/-- **具体下界 1**：存在 5 变量函数，任何 `size ≤ 3` 的电路都算不出来。 -/
theorem hard_5_3 : ∃ f : Fin 32 → Bool, ¬ Computable 5 3 f :=
  exists_hard_function 5 3 (by norm_num [GK])

/-- **具体下界 2**：存在 6 变量函数，需要超过 5 个门。 -/
theorem hard_6_5 : ∃ f : Fin 64 → Bool, ¬ Computable 6 5 f :=
  exists_hard_function 6 5 (by norm_num [GK])

/-- **具体下界 3**：存在 7 变量函数，需要超过 9 个门。 -/
theorem hard_7_9 : ∃ f : Fin 128 → Bool, ¬ Computable 7 9 f :=
  exists_hard_function 7 9 (by norm_num [GK])

/-! ## §6 诚实边界：计数法只能到 `2^n / n`，对 P vs NP 无用

上面三个下界都是**真的**，但都停在 `s ≈ 2^n/n` 量级。下面这条定理把它钉死：
**只要 `s ≥ 2^n`，那条数值不等式就不可能成立** —— 计数法的假设自动失败。
（因为 `K ≥ 2`，所以 `K^s ≥ 2^s ≥ 2^(2^n)`。）

这意味着计数法能证明的最好情形也只是 `s < 2^n`：**指数级**下界。

对 P vs NP 为什么没用，三条（都是文献里的常识，不是本文件的定理）：

1. P vs NP 要的是**多项式**下界（`s ≥ n^k` 都不够，要不成立任意多项式）；
   计数法给的 `2^n/n` 远在多项式之外，方向对但量级差一个指数。
2. 计数法只证明「**存在某个**难函数」，说不出是哪一个。SAT、CLIQUE、PARITY
   这些**具体**函数，计数法一个字都给不了。
3. 对具体函数要下界，就撞上自然证明屏障（Razborov–Rudich 1997）等；
   这正是本仓库 `NaturalProofs.lean` / `NaturalNoGo.lean` 那条线的主题。

所以：**Shannon 1949 的结论是「下界存在」的第一个严格样本，不是 P ≠ NP 的一步。** -/

/-- **计数法的天花板**：`s ≥ 2^n` 时主定理的前提必然为假。 -/
theorem counting_requires_exponential (n s : Nat) (hs : 2 ^ n ≤ s) :
    ¬ (GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) := by
  intro h
  -- `K ≥ 2`
  have hK : 2 ≤ GK n s := by
    have ha : 1 ≤ n + s + 1 := by omega
    have haa : 1 ≤ (n + s + 1) * (n + s + 1) := by simp
    have h5 : 5 ≤ 5 * ((n + s + 1) * (n + s + 1)) := by simp
    have hle : 5 * ((n + s + 1) * (n + s + 1)) ≤ GK n s := by
      simp only [GK]
      exact Nat.le_add_right _ _
    omega
  -- `2^s ≤ K^s`
  have h1 : 2 ^ s ≤ GK n s ^ s := Nat.pow_le_pow_left hK s
  -- `2^(2^n) ≤ 2^s`（假设 `2^n ≤ s`）
  have h2 : 2 ^ (2 ^ n) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  -- 再乘上 `n+s+1 ≥ 1` 只会更大
  have hpos : 0 < n + s + 1 := by omega
  have h3 : GK n s ^ s ≤ GK n s ^ s * (n + s + 1) := Nat.le_mul_of_pos_right _ hpos
  have h4 : 2 ^ (2 ^ n) ≤ GK n s ^ s * (n + s + 1) := le_trans h2 (le_trans h1 h3)
  omega

/-- 例：`n = 5` 时，计数法在 `s ≥ 32 = 2^5` 处必然失效（`s = 32` 时前提已不可能成立）。 -/
theorem counting_dies_at_2_pow_n_5 : ¬ (GK 5 32 ^ 32 * 38 < 2 ^ (2 ^ 5)) :=
  counting_requires_exponential 5 32 (by norm_num)

/-! ## §7 `#eval`：数值对照表

`K(n,s)`、`K^s·(n+s+1)`、`2^(2^n)` 三个数并排，看不等式在哪一列翻转。 -/

-- 一扇门的选项数
#eval [(3, 2), (4, 3), (5, 3), (5, 4), (6, 5), (6, 6), (7, 9)].map
  (fun p => (p.1, p.2, GK p.1 p.2))
-- 电路数（左） vs 函数数（右）；`true` = 计数法可用（电路数 < 函数数）
-- 注意 `n = 3, 4` 两行是 `false`：`2^(2^n)` 只有 256 / 65536，窗口太窄，计数法无话可说。
-- 这正是 §6 的天花板在数值上的样子：`n` 一大才有窗口，而窗口宽度只有 `≈ 2^n/n`。
#eval [(3, 2), (4, 3), (5, 3), (5, 4), (6, 5), (6, 6), (7, 9)].map
  (fun p =>
    let n := p.1; let s := p.2
    (n, s, GK n s ^ s * (n + s + 1), 2 ^ (2 ^ n),
      decide (GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n))))

-- 字面版：`K(n,s)`、`(K·s)^s`、`2^(2^n)` 在 `n = 3,4,5` 的对照
#eval [(3, 2), (4, 3), (5, 3)].map
  (fun p =>
    let n := p.1; let s := p.2
    (n, s, GK n s, (GK n s * s) ^ s, 2 ^ (2 ^ n)))

/-! ## §8 非空性：一个真电路（XOR）确实被这套语法算出来

不然上面「存在函数算不出来」可能是空话（如果 `Computable` 从来为假就无所谓了）。
用 `n = 2, s = 7` 手搭一个 XOR，`#eval` 出真值表 `[false, true, true, false]`。 -/

/-- XOR 的 7 个门：
    0:`x0` 1:`x1` 2:`¬x0` 3:`¬x1` 4:`x0∧¬x1` 5:`¬x0∧x1` 6:`4∨5`。 -/
def xorCode : CircuitCode 2 7 :=
  ((fun k =>
    ( #v[ (Sum.inl ((0 : Fin 5), (0 : Fin 10), (0 : Fin 10)) : GC 2 7)
       , (Sum.inl ((0 : Fin 5), (1 : Fin 10), (0 : Fin 10)) : GC 2 7)
       , (Sum.inl ((3 : Fin 5), (0 : Fin 10), (0 : Fin 10)) : GC 2 7)
       , (Sum.inl ((3 : Fin 5), (1 : Fin 10), (0 : Fin 10)) : GC 2 7)
       , (Sum.inl ((1 : Fin 5), (0 : Fin 10), (3 : Fin 10)) : GC 2 7)
       , (Sum.inl ((1 : Fin 5), (2 : Fin 10), (1 : Fin 10)) : GC 2 7)
       , (Sum.inl ((2 : Fin 5), (4 : Fin 10), (5 : Fin 10)) : GC 2 7) ] : Vector (GC 2 7) 7).get k),
  (6 : Fin 10))

-- 真值表：应为 [false, true, true, false]
#eval (List.finRange 4).map (fun i => evalCode (bitsOf 2 i.val) xorCode)

-- 门值表长度 = 7（确认 `evalAll` 没少算门）
#eval (evalAll (bitsOf 2 1) xorCode.1).length

end CountingBound
end PvsNP
