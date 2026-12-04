/-
  PvsNP/HardWitness.lean — M2n：把「存在硬函数」变成「就是它」（小规模具体见证）

  `CountingBound.exists_hard_function`（commit 6a434c0）只证明：
  **存在**某个 `n` 变量函数，任何 `size ≤ s` 的电路都算不出来。它指不出是哪一个。

  本文件在**最小可能的规模**上把存在性变成具体见证：

  * 主定理 `exists_hard_witness`：真值表 `[false, false, false, true]`
    （即 `x₀ ∧ x₁`，二元 AND）**不能**被任何 `Circuit 2 d`（`d` 任意）
    在 `size ≤ 1` 下算出来；特别地 `Circuit 2 1` 也不行。
    真值表长度 `4 = 2^2`，逐位核对（§2）。

  ## 为什么是 `size ≤ 1` 而不是 `size ≤ 2`

  `ACC0Concrete.Circuit.size` 把 `inpG`（读输入）**也算一个门**。
  所以 `size ≤ 1` 的电路只有一个门：它要么读一个输入位，要么在**空值表**
  （`vals = []`）上求值——此时 `∧/∨/¬/mod` 全部退化成常数。
  于是 `size ≤ 1` 只能算出 4 个二元函数：`const false`、`const true`、`x₀`、`x₁`
  （`eval_two_forms` 是**完全**刻画：对任意电路证明，不是枚举抽样）。
  16 个二元函数里差 12 个，AND 是其中之一。

  `size ≤ 2` 时（§3 的 `#eval` 计算证据）可算出的函数是 6 个：
  `false, true, x₀, x₁, ¬x₀, ¬x₁`，仍缺 AND / OR / XOR / NAND / NOR / 蕴含（差 10 个）。
  ⚠️ **§3 只是对语法子族的枚举计算，没有为 `size ≤ 2` 给出内核证明**；
  本文件的内核定理只有 `size ≤ 1` 这一档。两者不混为一谈。

  ## 诚实边界（必须读）

  1. 这是 `(n, s) = (2, 1)` 的**一个小窗口**，不许外推：`s` 一给够，
     这几条具体函数立刻可算（AND 只要 3 个门：`inpG 0`、`inpG 1`、`andG 0 1`）。
  2. 它没有、也不可能触及 P vs NP：这只说明「计数法的窗口在小规模上可以具体化」，
     不是「AND 真的难」。真下界要 `s` 超过一切多项式。
  3. 计数法（`CountingBound`）的窗口是 `s ≈ 2^n / n`；`s = 1` 远在窗口内，
     见证存在是意料之中——本文件的价值是**把它指出来并逐位验证**，不是新下界。
  4. `§3` 的 `#eval` 只是计算证据（对语法子族枚举），不是内核定理；内核定理只有 `s = 1`。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.ACC0Concrete

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace HardWitness

open ACC0Concrete
open PvsNP.BitsOfN (bitsOf)

/-! ## §1 逐层折叠 = 摊平后的门序列折叠 -/

variable {n d : Nat}

/-- `size` 就是摊平后的门数（后面用来把 `size ≤ 1` 变成列表长度 ≤ 1）。 -/
theorem flatten_length_eq_size (c : Circuit n d) :
    c.layers.flatten.length = c.size := by
  simp [Circuit.size, List.length_flatten]

/-- 逐层折叠等价于对摊平的门列表做一次左折叠（层边界不影响值表累积）。 -/
theorem foldLayers_eq_foldl (x : List Bool) (ls : List (List (Gate n d)))
    (vals : List Bool) :
    Circuit.foldLayers x ls vals
      = ls.flatten.foldl (fun v g => v ++ [Gate.eval x v g]) vals := by
  induction ls generalizing vals with
  | nil => simp [Circuit.foldLayers]
  | cons l rest ih =>
      simp only [Circuit.foldLayers, List.flatten_cons]
      rw [ih, List.foldl_append]

/-! ## §2 主定理：`size ≤ 1` 只能算出 `false / true / x₀ / x₁` -/

/-- 空值表上的单个门值：`∧/∨/¬/mod` 全退化成常数（与 `x` 无关），`inpG` 读输入。 -/
theorem eval_and_const (x : List Bool) (a b : Nat) :
    Gate.eval (n := n) (d := d) x [] (Gate.andG a b) = false := by
  simp [Gate.eval, Gate.bit]

theorem eval_or_const (x : List Bool) (a b : Nat) :
    Gate.eval (n := n) (d := d) x [] (Gate.orG a b) = false := by
  simp [Gate.eval, Gate.bit]

theorem eval_not_const (x : List Bool) (a : Nat) :
    Gate.eval (n := n) (d := d) x [] (Gate.notG a) = true := by
  simp [Gate.eval, Gate.bit]

/-- `(l.map (fun _ => 0)).sum = 0`。 -/
theorem sum_map_zero_nat (l : List Nat) : (l.map (fun _ => 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ _ => simp

/-- 空值表下 mod 门：所有操作数读 `false`，和是 0，`0 % m = 0`，恒 `true`。 -/
theorem eval_mod_const (x : List Bool) (m : Nat) (hm : 2 ≤ m) (args : List Nat) :
    Gate.eval (n := n) (d := d) x [] (Gate.modG m hm args) = true := by
  have h : (args.map (fun i => if Gate.bit ([] : List Bool) i then 1 else 0)).sum = 0 := by
    have hf : (fun i => if Gate.bit ([] : List Bool) i then 1 else 0)
        = (fun _ => (0 : Nat)) := by
      funext i; simp [Gate.bit]
    rw [hf]; exact sum_map_zero_nat args
  simp only [Gate.eval]
  rw [h]
  simp

/-- **完全刻画**：`size ≤ 1` 的 `2` 输入电路，其求值只可能是四种形式之一
（作为 `x` 的函数，而不是对每个 `x` 各挑一种）。 -/
theorem eval_two_forms (c : Circuit 2 d) (hs : c.size ≤ 1) :
    (∀ x, Circuit.eval c x = false) ∨
    (∀ x, Circuit.eval c x = true) ∨
    (∀ x, Circuit.eval c x = x.getD 0 false) ∨
    (∀ x, Circuit.eval c x = x.getD 1 false) := by
  have hlen : c.layers.flatten.length ≤ 1 := by
    rw [flatten_length_eq_size]; exact hs
  match hfl : c.layers.flatten with
  | [] =>
      left
      intro x
      simp only [Circuit.eval]
      rw [foldLayers_eq_foldl]
      simp [hfl]
  | [g] =>
      have hval : ∀ x, Circuit.eval c x = Gate.eval x [] g := by
        intro x
        simp only [Circuit.eval]
        rw [foldLayers_eq_foldl]
        simp [hfl]
      cases g with
      | andG a b => left; intro x; rw [hval x]; exact eval_and_const x a b
      | orG a b => left; intro x; rw [hval x]; exact eval_or_const x a b
      | notG a => right; left; intro x; rw [hval x]; exact eval_not_const x a
      | modG m hm args => right; left; intro x; rw [hval x]; exact eval_mod_const x m hm args
      | inpG i =>
          fin_cases i
          · right; right; left
            intro x; rw [hval x]; simp [Gate.eval]
          · right; right; right
            intro x; rw [hval x]; simp [Gate.eval]
  | _ :: _ :: _ =>
      exfalso
      have h2 : 2 ≤ c.layers.flatten.length := by simp [hfl]
      omega

/-- 二元 AND 的真值表（`bitsOf` 是 LSB 在前：`00, 01, 10, 11`）。 -/
def andTT : List Bool := [false, false, false, true]

/-- 四个输入索引上的 `bitsOf`（用于逐位核对）。 -/
theorem bitsOf_two_zero : bitsOf 2 0 = [false, false] := by decide
theorem bitsOf_two_one : bitsOf 2 1 = [true, false] := by decide
theorem bitsOf_two_two : bitsOf 2 2 = [false, true] := by decide
theorem bitsOf_two_three : bitsOf 2 3 = [true, true] := by decide

/-- 两个列表在第 `i` 位上的 `getD` 不同 ⇒ 两个列表不同。 -/
theorem ne_of_getD_ne {l₁ l₂ : List Bool} {i : Nat}
    (h : l₁.getD i false ≠ l₂.getD i false) : l₁ ≠ l₂ :=
  fun he => h (by rw [he])

/-- **核心**：`size ≤ 1` 的电路算不出 AND。 -/
theorem truthTable_ne_andTT (c : Circuit 2 d) (hs : c.size ≤ 1) :
    truthTable c ≠ andTT := by
  rcases eval_two_forms c hs with h | h | h | h
  · -- 常数 false：在第 3 位（`11`）上与 AND 的 `true` 冲突
    refine ne_of_getD_ne (i := 3) ?_
    have h1 : (truthTable c).getD 3 false = false := by
      rw [truthTable_getD c (by norm_num)]
      exact h (bitsOf 2 3)
    have h2 : andTT.getD 3 false = true := by decide
    rw [h1, h2]; decide
  · -- 常数 true：在第 0 位（`00`）上与 AND 的 `false` 冲突
    refine ne_of_getD_ne (i := 0) ?_
    have h1 : (truthTable c).getD 0 false = true := by
      rw [truthTable_getD c (by norm_num)]
      exact h (bitsOf 2 0)
    have h2 : andTT.getD 0 false = false := by decide
    rw [h1, h2]; decide
  · -- 投影 `x₀`：在第 1 位（`10`）上为 `true`，AND 为 `false`
    refine ne_of_getD_ne (i := 1) ?_
    have h1 : (truthTable c).getD 1 false = true := by
      rw [truthTable_getD c (by norm_num), h (bitsOf 2 1), bitsOf_two_one]
      decide
    have h2 : andTT.getD 1 false = false := by decide
    rw [h1, h2]; decide
  · -- 投影 `x₁`：在第 2 位（`01`）上为 `true`，AND 为 `false`
    refine ne_of_getD_ne (i := 2) ?_
    have h1 : (truthTable c).getD 2 false = true := by
      rw [truthTable_getD c (by norm_num), h (bitsOf 2 2), bitsOf_two_two]
      decide
    have h2 : andTT.getD 2 false = false := by decide
    rw [h1, h2]; decide

/-- **主定理（具体见证）**：`n = 2`、`s = 1`。

    存在一条具体真值表（二元 AND，`[false,false,false,true]`），长度为 `2^2 = 4`，
    任何深度预算 `1`、`size ≤ 1` 的电路都算不出它。 -/
theorem exists_hard_witness :
    ∃ f : List Bool, f.length = 2 ^ 2 ∧
      ∀ (c : Circuit 2 1), c.size ≤ 1 → truthTable c ≠ f :=
  ⟨andTT, by decide, fun c hs => truthTable_ne_andTT c hs⟩

/-- 同一条见证在任意深度预算下也成立（比任务书要求更强，且不需要深度前提）。 -/
theorem exists_hard_witness_any_depth :
    ∃ f : List Bool, f.length = 2 ^ 2 ∧
      ∀ (d : Nat) (c : Circuit 2 d), c.size ≤ 1 → truthTable c ≠ f :=
  ⟨andTT, by decide, fun _ c hs => truthTable_ne_andTT c hs⟩

/-! ## §3 `#eval` 证据（只是计算，不是内核证明）

用一个**忠实**的有限门编码枚举小电路（下标 `Fin (n+s+1)`、模数 `2..s+2`、
mod 扇入 `≤ 2`），枚举到的电路直接构造成真的 `Circuit 2 s`（单层），
用真的 `truthTable` 求值——语义没有第二套。 -/

/-- 有限的单门编码：`(tag,a,b)`（tag 0/1/2 = ∧/∨/¬）⊕ 输入门 ⊕
    `(模数, 参数个数, a, b)` 的 mod 门。 -/
abbrev BGate (n s : Nat) : Type :=
  (Fin 3 × Fin (n + s + 1) × Fin (n + s + 1)) ⊕ (Fin n) ⊕
    (Fin (s + 1) × Fin 3 × Fin (n + s + 1) × Fin (n + s + 1))

/-- mod 门的参数列表：长度由 `k` 指定（0、1 或 2）。 -/
def modArgs {n s : Nat} (k : Fin 3) (a b : Fin (n + s + 1)) : List Nat :=
  match k.val with
  | 0 => []
  | 1 => [a.val]
  | _ => [a.val, b.val]

/-- 编码 → 真的 `ACC0Concrete.Gate`（逐字对应，无第二套语义）。 -/
def BGate.toGate {n s : Nat} : BGate n s → Gate n s
  | Sum.inl (t, a, b) =>
      match t.val with
      | 0 => Gate.andG a.val b.val
      | 1 => Gate.orG a.val b.val
      | _ => Gate.notG a.val
  | Sum.inr (Sum.inl i) => Gate.inpG i
  | Sum.inr (Sum.inr (m, k, a, b)) =>
      Gate.modG (m.val + 2) (by omega) (modArgs k a b)

/-- `BGate 2 s` 的全部元素（纯列表，避开 `Fintype`/`Quot` 的不可求值问题）。 -/
def allBGate (s : Nat) : List (BGate 2 s) :=
  (List.finRange 3).flatMap (fun t =>
    (List.finRange (2 + s + 1)).flatMap (fun a =>
      (List.finRange (2 + s + 1)).map (fun b => Sum.inl (t, a, b))))
  ++ (List.finRange 2).map (fun i => Sum.inr (Sum.inl i))
  ++ (List.finRange (s + 1)).flatMap (fun m =>
      (List.finRange 3).flatMap (fun k =>
        (List.finRange (2 + s + 1)).flatMap (fun a =>
          (List.finRange (2 + s + 1)).map (fun b => Sum.inr (Sum.inr (m, k, a, b))))))

/-- 从候选表里取长度恰为 `n` 的全部列表（笛卡尔积）。 -/
def allListsOfLen {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => xs.flatMap (fun x => (allListsOfLen xs n).map (fun l => x :: l))

/-- 把 `s` 个编码门摆成单层电路。 -/
def mkCircuit (s : Nat) (gates : List (Gate 2 s)) : Circuit 2 s := ⟨[gates]⟩

/-- `s` 门电路的一个忠实枚举（每个元素都是真的 `Circuit 2 s`）。 -/
def circuits (s : Nat) : List (Circuit 2 s) :=
  (allListsOfLen (allBGate s) s).map
    (fun gates => mkCircuit s (gates.map (fun g => g.toGate)))

/-- 去重（值总在 16 种以内，线性扫描足够）。 -/
def uniqTTs (ts : List (List Bool)) : List (List Bool) :=
  ts.foldl (fun acc t => if t ∈ acc then acc else t :: acc) []

/-- `s` 门电路能算出的**不同**真值表。 -/
def computableTTs (s : Nat) : List (List Bool) :=
  uniqTTs ((circuits s).map (fun c => truthTable c))

-- 门编码数：`|BGate 2 s| = 3·(3+s)² + 2 + (s+1)·3·(3+s)²`
#eval (allBGate 1).length   -- 146 = 3·16 + 2 + 2·48
#eval (allBGate 2).length   -- 302 = 3·25 + 2 + 3·75
-- 电路数（`s=1`: 146，`s=2`: 302² = 91204）
#eval (circuits 1).length
#eval (circuits 2).length
-- 能算出的**不同**真值表个数
#eval (computableTTs 1).length   -- 4（与 eval_two_forms 完全一致）
#eval (computableTTs 2).length   -- 6（枚举证据；内核定理未覆盖此档）
-- `s = 1` 算出的 4 条真值表（顺序按枚举），以及 AND 不在里面
#eval computableTTs 1
#eval decide (andTT ∈ computableTTs 1)    -- false
#eval decide (andTT ∈ computableTTs 2)    -- false（枚举证据）

-- `s = 3` 时 AND 出现了（窗口到此关闭，不许外推）：手搭一条 3 门电路
-- `inpG 0`（值表 [x₀]）、`inpG 1`（值表 [x₀,x₁]）、`andG 0 1`（= x₀∧x₁）
def andCircuit : Circuit 2 3 :=
  ⟨[[Gate.inpG (0 : Fin 2), Gate.inpG (1 : Fin 2), Gate.andG 0 1]]⟩

#eval truthTable andCircuit      -- [false, false, false, true]
#eval (truthTable andCircuit == andTT)   -- true：只用了 3 个门

-- 逐位核对 AND 真值表 = 手算的 `x₀ ∧ x₁`
#eval (List.finRange 4).map (fun i =>
  let x := bitsOf 2 i.val
  (x.getD 0 false && x.getD 1 false) == andTT.getD i.val false)  -- 全 true

-- 零 sorry / 零 admit / 零新增 axiom：把两条主定理的依赖打出来
#print axioms exists_hard_witness
#print axioms exists_hard_witness_any_depth

end HardWitness
end PvsNP
