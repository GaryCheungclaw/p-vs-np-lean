/-
# M2e — IKW easy-witness 引理：精确陈述 + 可证片段（查表电路）

本文件把全仓两个真缺口之一 `hEW'`（= IKW easy witness lemma，
Impagliazzo–Kabanets–Wigderson）写成**精确、可检查**的命题，并把它**平凡的那一半**
证掉，从而把真缺口（`Sew` 是否为多项式）的边界钉死。

## 结论先说

* `IKW C Sew`（§1）：`NEXP ⊆ C ⇒ 每个 NEXP 语言，在每个长度 n 上，都有一个
  size ≤ Sew n 的 C-电路，其真值表（长 2^n）是该长度的 easy witness`。
  用仓库的 `CircuitClass` / `NEXP` / `NEXPSubsetC` 形状接（`BinLang = List Bool → Prop`）。

* `IKW_hard_part`（§1）：把 `Sew` 收紧成**多项式**的那部分 —— 这是**真缺口**，
  本文件**不证**（它本质上是难度下界级别、文献里未形式化的陈述）。

* **可证片段（§2–§3）：查表电路。** 任意长度 `2^n` 的真值表，都能被一个
  size ≤ `2^n·(n+1)` 的 ACC⁰ 具体电路（`ACC0Concrete.Circuit`）实现：
  * `circuit_of_truthTable`：构造（`n` 个输入的 DNF）；
  * `circuit_of_truthTable_size_le`：**规模界 ≤ 2^n(n+1)**（已证）；
  * `circuit_exists_small_size`：**存在** size ≤ `2^n(n+1)` 的电路（已证）。

## 还差什么（诚实排账）

* 本文件**没有**证 IKW。`IKW_hard_part` 是具名 Prop，明确留给后续。
* 本文件**没有一般地证明**查表电路的真值表逐位正确（`truthTable = table`）。
  这一条及它的两个推论作为**具名 Prop** 写在 §4：`lookup_correct` /
  `roundtrip` / `witness_circuit_size_bound`。它们目前只在 `#eval`（n ≤ 3）上核对过，
  一般证明（需要 `bitsOf` 双射 + 逐门求值不变式）是下一步。
  ——**规模界已证；语义正确性未证（具名，不假称已证）**。

零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.ACC0Concrete
import PvsNP.EasyWitnessConcrete
import PvsNP.BitsOfN

set_option linter.unusedVariables false

namespace PvsNP
namespace IKWStatement

open PvsNP.RouteWilliams3 (CircuitClass BinLang NEXP NEXPSubsetC SubsetC)
open PvsNP.ACC0Concrete (Circuit Gate truthTable)
open PvsNP.BitsOfN (bitsOf ofBits)

/-! ## §1 IKW 的精确陈述 -/

/-- **长度 `n` 上的 easy witness**：存在一个 size ≤ `Sew n` 的 C-电路 `c`（`n` 个输入），
    它正确计算 `L` 在长度 `n` 上的限制。它的真值表（长 `2^n`）就是 `L` 在该长度的
    easy witness。

    这是"IKW 见证 = 小电路真值表"的精确化：把"见证是 size ≤ Sew 的 C-电路真值表"
    展开成"该电路在长度 `n` 的每个输入上都等于 `L`"。 -/
def EasyWitness (C : CircuitClass) (L : BinLang) (n : Nat) (Sew : Nat → Nat) : Prop :=
  ∃ c : C.Circuit n, C.size n c ≤ Sew n ∧
    ∀ x : List Bool, x.length = n → (L x ↔ C.eval n c x = true)

/-- **IKW easy-witness 引理（精确版）**：

    `NEXP ⊆ C ⇒ 每个 NEXP 语言，在每个长度 n 上都有 size ≤ Sew n 的 C-easy-witness`。

    对应 `EasyWitnessConcrete.IKW C NT W m Sew`（五参版）：那把见证关系 `W` 显式化
    （`W n x tt` 表示"真值表 `tt` 是 `x` 的见证"），并把电路宽度取成 `m n`；
    本文件把见证直接读成"电路正确计算 `L` 在长度 `n` 上的限制"（即 `W` 取成
    `L` 自身的成员关系），两者是同一命题的两种记法（`m = id`）。 -/
def IKW (C : CircuitClass) (Sew : Nat → Nat) : Prop :=
  ∀ (NT : (Nat → Nat) → BinLang → Prop), NEXPSubsetC NT C →
    ∀ (L : BinLang), NEXP NT L → ∀ n : Nat, EasyWitness C L n Sew

/-- **IKW 的真缺口**：`Sew` 是**多项式**的那部分。

    注意 `Sew n = n^c`（多项式），而不是 §3 的平凡界 `2^n(n+1)`（指数）。
    本文件只证存在性 + 平凡指数界；多项式界正是文献 IKW（且下游是难度下界级别）
    的硬核，**留作具名 Prop，不证**。 -/
def IKW_hard_part : Prop :=
  ∀ (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop),
    NEXPSubsetC NT C →
      ∃ c : Nat, ∀ (L : BinLang), NEXP NT L → ∀ n : Nat,
        EasyWitness C L n (fun n => n ^ c)

/-- `IKW` 与 `IKW_hard_part` 的接口说明：`IKW_hard_part` 对每个 `(C, NT)`（带 `NEXP ⊆ C`）
    给出某个多项式 `c`，使该 `NT` 上所有 `NEXP` 语言都有 `n^c`-规模的 easy witness。
    （注意 `IKW C Sew` 对**固定**的 `Sew` 量化所有 `NT`，所以不能由单个 `NT` 的多项式版直接换成
    `IKW`；两者只在"见证是多项式规模小电路真值表"这一内容上对齐。） -/
theorem hard_part_unfold (h : IKW_hard_part) (C : CircuitClass)
    (NT : (Nat → Nat) → BinLang → Prop) (hsub : NEXPSubsetC NT C) :
    ∃ c : Nat, ∀ (L : BinLang), NEXP NT L → ∀ n : Nat, EasyWitness C L n (fun n => n ^ c) :=
  h C NT hsub

/-! ## §2 查表电路：构造 -/

/-- 第 `i` 行、第 `j` 位需要的"字面量"门下标：

    第 `j` 位若在第 `i` 行是 `true`，取输入位 `j`（下标 `j`，即 `inpG j`）；
    否则取它的否定（下标 `n + j`，即 `notG j`）。
    前 `n` 个门是输入门，接下来 `n` 个是否定门，故两种下标都落在 `[0, 2n)`。 -/
def litIdx (n i j : Nat) : Nat :=
  if (bitsOf n i).getD j false then j else n + j

/-- `n` 个输入门（下标 `0, …, n-1`）。 -/
def inputGates (n d : Nat) : List (Gate n d) :=
  (List.finRange n).map (fun j => Gate.inpG j)

/-- `n` 个否定门（`notG j`，下标 `n+j`，引用输入门 `j`）。 -/
def negGates (n d : Nat) : List (Gate n d) :=
  (List.finRange n).map (fun j => Gate.notG j.val)

/-- 把一串字面量下标用二元 `andG` **从左到右**连成合取链。
    返回（新增门, 输出下标）。单元素返回自身，空串返回 `start`（不会被调用）。

    用 `List.foldl` 实现（终止性平凡）：每个 `andG` 放在当前累计门数处，
    引用前一个累计值与该字面量下标。 -/
def andChain (n d : Nat) (start : Nat) (lits : List Nat) : List (Gate n d) × Nat :=
  match lits with
  | [] => ([], start)
  | x :: xs =>
    xs.foldl
      (fun (acc : List (Gate n d) × Nat) y => (acc.1 ++ [Gate.andG acc.2 y], start + acc.1.length))
      ([], x)

/-- 一串下标用二元 `orG` 连成析取链（同上）。 -/
def orChain (n d : Nat) (start : Nat) (lits : List Nat) : List (Gate n d) × Nat :=
  match lits with
  | [] => ([], start)
  | x :: xs =>
    xs.foldl
      (fun (acc : List (Gate n d) × Nat) y => (acc.1 ++ [Gate.orG acc.2 y], start + acc.1.length))
      ([], x)

/-- 逐行（`rows` 是 `table` 里取值为 `true` 的那些行号）构造每个 minterm，
    串起来，并跨行推进空闲下标。返回（门, 下一空闲下标, 各 minterm 输出下标）。

    结构递归在 `rows` 上（`rest` 是子项，终止性平凡）。 -/
def buildRows (n d : Nat) : Nat → List Nat → List (Gate n d) × Nat × List Nat
  | start, [] => ([], start, [])
  | start, i :: rest =>
      let lits := (List.range n).map (fun j => litIdx n i j)
      let (mg, mout) := andChain n d start lits
      let nextStart := start + mg.length
      let (rg, nf, outs) := buildRows n d nextStart rest
      (mg ++ rg, nf, mout :: outs)

/-- **查表电路的门表**（单层，故 `Circuit.eval = 一次 `foldLayers` 的 `getLastD`）。

    * `n = 0`：只有 1 个输入（空串），表长 1；`true` 用一个 `modG 2 []`（恒真），
      `false` 用空电路（`eval = getLastD false = false`）。
    * `n ≥ 1`：前 `2n` 个是输入/否定门；对每个 `table[i] = true` 的行造一个合取链
      minterm；最后用析取链把它们 OR 起来。若一个 true 行都没有（全 false 表），
      追加一个"恒假"小配件（`modG 2 []` 后接 `notG`，得 `false`），保证输出恰为 `false`。 -/
def lookupGates (n : Nat) (table : List Bool) : List (Gate n 0) :=
  if n = 0 then
    (if table.getD 0 false then [Gate.modG 2 (by decide) []] else [])
  else
    let base := inputGates n 0 ++ negGates n 0
    let trues := (List.range (2 ^ n)).filter (fun i => table.getD i false)
    let (rows, nf, outs) := buildRows n 0 (2 * n) trues
    if outs = [] then
      base ++ [Gate.modG 2 (by decide) [], Gate.notG (2 * n)]
    else
      let (ors, _) := orChain n 0 nf outs
      base ++ rows ++ ors

/-- **查表电路**：给定长度 `2^n` 的真值表，构造一个 `n` 输入 ACC⁰ 电路实现它。 -/
def circuit_of_truthTable (n : Nat) (table : List Bool) : Circuit n 0 :=
  ⟨[lookupGates n table]⟩

/-! ## §3 规模界 -/

theorem inputGates_length (n d : Nat) : (inputGates n d).length = n := by
  simp [inputGates]

theorem negGates_length (n d : Nat) : (negGates n d).length = n := by
  simp [negGates]

/-- `foldl` 每步追加一个门，长度 = 初值长度 + 处理数（通用辅助）。 -/
theorem foldl_and_len {n d : Nat} (start : Nat) (init : List (Gate n d) × Nat) (xs : List Nat) :
    (xs.foldl (fun (acc : List (Gate n d) × Nat) y => (acc.1 ++ [Gate.andG acc.2 y], start + acc.1.length))
        init).1.length = init.1.length + xs.length := by
  induction xs generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [List.length_append]
    omega

theorem foldl_or_len {n d : Nat} (start : Nat) (init : List (Gate n d) × Nat) (xs : List Nat) :
    (xs.foldl (fun (acc : List (Gate n d) × Nat) y => (acc.1 ++ [Gate.orG acc.2 y], start + acc.1.length))
        init).1.length = init.1.length + xs.length := by
  induction xs generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [List.length_append]
    omega

/-- 合取链新增门数 = 字面量数 − 1（Nat 截断，空/单元素都得 0）。 -/
theorem andChain_length (n d start : Nat) (lits : List Nat) :
    (andChain n d start lits).1.length = lits.length - 1 := by
  cases lits with
  | nil => simp [andChain]
  | cons x xs =>
    simp only [andChain]
    rw [foldl_and_len]
    simp

/-- 析取链新增门数 = 下标数 − 1。 -/
theorem orChain_length (n d start : Nat) (lits : List Nat) :
    (orChain n d start lits).1.length = lits.length - 1 := by
  cases lits with
  | nil => simp [orChain]
  | cons x xs =>
    simp only [orChain]
    rw [foldl_or_len]
    simp

/-- `buildRows` 的门数 = 行数 ×（`n`−1）（每行一个长度 `n` 的合取链）。 -/
theorem buildRows_length (n d : Nat) (rows : List Nat) (start : Nat) :
    (buildRows n d start rows).1.length = rows.length * (n - 1) := by
  induction rows generalizing start with
  | nil => simp [buildRows]
  | cons i rest ih =>
      have hlits : ((List.range n).map (fun j => litIdx n i j)).length = n := by simp
      simp only [buildRows]
      rw [List.length_append, andChain_length, ih, hlits, List.length_cons, Nat.add_mul]
      simp
      omega

/-- `buildRows` 的输出下标数 = 行数。 -/
theorem buildRows_outs_length (n d : Nat) (rows : List Nat) (start : Nat) :
    (buildRows n d start rows).2.2.length = rows.length := by
  induction rows generalizing start with
  | nil => simp [buildRows]
  | cons i rest ih =>
      simp only [buildRows]
      simp only [List.length_cons]
      rw [ih]

/-- 小的算术事实：`n ≥ 1 ⇒ 2n−1 ≤ 2^n`。 -/
theorem two_mul_sub_one_le_two_pow : ∀ (n : Nat), n ≠ 0 → 2 * n - 1 ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => exact absurd rfl hn
  | succ m ih =>
    cases m with
    | zero => decide
    | succ k =>
      have hk : 2 * (k + 1) - 1 ≤ 2 ^ (k + 1) := ih (by omega)
      have hP : 2 ^ (k + 1) ≥ 2 := by
        have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
        omega
      have hstep : 2 * (k + 1 + 1) - 1 = 2 * (k + 1) - 1 + 2 := by omega
      rw [hstep, pow_succ]
      nlinarith

/-- 非空分支的规模算术：`2n + L(n−1) + (L−1) ≤ T(n+1)`（`L ≤ T`，`1 ≤ n`，`2n−1 ≤ T`）。 -/
theorem size_arith_nonempty {n T L : Nat} (hn : 1 ≤ n) (hL : L ≤ T)
    (hkey : 2 * n - 1 ≤ T) (hLpos : 1 ≤ L) :
    n + n + L * (n - 1) + (L - 1) ≤ T * (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  have hkey' : 2 * m + 1 ≤ T := by omega
  have hmul : (a + 1) * m ≤ T * m := Nat.mul_le_mul_right m hL
  nlinarith [hmul, hkey', hL, Nat.zero_le m, Nat.zero_le a, Nat.zero_le T]

/-- 空分支的规模算术：`n + n + 2 ≤ T(n+1)`（`1 ≤ n`，`2 ≤ T`）。 -/
theorem size_arith_empty {n T : Nat} (hn : 1 ≤ n) (hT2 : 2 ≤ T) :
    n + n + 2 ≤ T * (n + 1) := by
  have h : n + n + 2 = 2 * (n + 1) := by ring
  rw [h]
  exact Nat.mul_le_mul_right (n + 1) hT2

/-- 规模界主引理：查表电路的门数 ≤ `2^n · (n+1)`。 -/
theorem lookupGates_length_le (n : Nat) (table : List Bool) :
    (lookupGates n table).length ≤ 2 ^ n * (n + 1) := by
  unfold lookupGates
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl]
    split <;> simp
  · simp only [hn, if_false]
    set trues := (List.range (2 ^ n)).filter (fun i => table.getD i false) with htrues
    have htrues_le : trues.length ≤ 2 ^ n := by
      rw [htrues]
      calc _ ≤ (List.range (2 ^ n)).length := List.length_filter_le _ _
        _ = 2 ^ n := by simp
    have hP2 : 2 ≤ 2 ^ n := by
      have : 0 < n := Nat.pos_of_ne_zero hn
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) this
    have hkey : 2 * n - 1 ≤ 2 ^ n := two_mul_sub_one_le_two_pow n hn
    by_cases hempty : (buildRows n 0 (2 * n) trues).2.2 = []
    · rw [if_pos hempty]
      rw [List.length_append, List.length_append, inputGates_length, negGates_length]
      simp only [List.length_cons, List.length_nil]
      exact size_arith_empty (Nat.pos_of_ne_zero hn) hP2
    · rw [if_neg hempty]
      have hLpos : 1 ≤ trues.length := by
        have hne : (buildRows n 0 (2 * n) trues).2.2.length ≠ 0 := by
          intro h; exact hempty (List.eq_nil_of_length_eq_zero h)
        rw [buildRows_outs_length] at hne
        omega
      simp only [List.length_append, inputGates_length, negGates_length,
        buildRows_length, buildRows_outs_length, orChain_length]
      nlinarith [size_arith_nonempty (Nat.pos_of_ne_zero hn) htrues_le hkey hLpos]

/-- **规模界**：`circuit_of_truthTable n table` 的规模 ≤ `2^n(n+1)`。 -/
theorem circuit_of_truthTable_size_le (n : Nat) (table : List Bool) :
    (circuit_of_truthTable n table).size ≤ 2 ^ n * (n + 1) := by
  unfold circuit_of_truthTable Circuit.size
  simp only [List.map_singleton, List.sum_singleton]
  exact lookupGates_length_le n table

/-- **存在性 + 规模**（已证）：每个长度 `n` 的真值表都有一个 size ≤ `2^n(n+1)` 的电路。
    （只断言存在与小规模，不断言它算对 `table`——后者是 §4 的 `lookup_correct`。） -/
theorem circuit_exists_small_size (n : Nat) (table : List Bool) :
    ∃ c : Circuit n 0, c.size ≤ 2 ^ n * (n + 1) :=
  ⟨circuit_of_truthTable n table, circuit_of_truthTable_size_le n table⟩

/-! ## §4 语义正确性：**未证**（具名 Prop），仅 `#eval`（n ≤ 3）核对

    下面三个 Prop 是查表电路剩下来的那段：真值表逐位一致。它们为真（`#eval` 在
    n = 0,1,2,3 全部通过），但一般证明需要 `bitsOf` 双射 + 逐门求值不变式，本文件
    **不假称已证**。`roundtrip` / `witness_circuit_size_bound` 都可由 `lookup_correct`
    （连同 `truthTable_length`）推出。 -/

/-- **查表电路逐位正确**（未证，具名）：长度 `2^n` 的表，真值表恰为它自身。 -/
def lookup_correct : Prop :=
  ∀ (n : Nat) (table : List Bool), table.length = 2 ^ n →
    truthTable (circuit_of_truthTable n table) = table

/-- **往返语义等价**（未证，由 `lookup_correct` + `truthTable_length` 推出）：
    重新查表编码任意电路 `c` 的真值表，得到计算同一函数的电路（真值表相同）。 -/
def roundtrip : Prop :=
  ∀ (n : Nat) (c : Circuit n 0), truthTable (circuit_of_truthTable n (truthTable c)) = truthTable c

/-- **语言的小电路上界**（未证，由 `lookup_correct` + `circuit_exists_small_size` 推出）：
    任何长度 `2^n` 的真值表都由 size ≤ `2^n(n+1)` 的电路实现。
    这把 IKW 里 `Sew` 的量级讲清楚：**非平凡的是 `Sew` 是多项式**，不是存在性。 -/
def witness_circuit_size_bound : Prop :=
  ∀ (n : Nat) (table : List Bool), table.length = 2 ^ n →
    ∃ c : Circuit n 0, c.size ≤ 2 ^ n * (n + 1) ∧ truthTable c = table

#print axioms lookupGates_length_le
#print axioms circuit_of_truthTable_size_le

/-! ## §4 `#eval` 实测（门数 vs `2^n·(n+1)`，真值表逐位对照） -/

-- n=2，全 true 表（最坏情况附近）：门数应为 2·2 + 2^2·1 + (2^2−1) = 11 ≤ 12
def tAll2 : List Bool := [true, true, true, true]
-- n=2，XNOR 表：门数应为 2·2 + 2·1 + (2−1) = 7 ≤ 12
def tXnor2 : List Bool := [true, false, false, true]

-- 门数
#eval (circuit_of_truthTable 2 tAll2).size
#eval (circuit_of_truthTable 2 tXnor2).size
-- 门数与 2^2·(2+1)=12 的比对（均应为 true）
#eval decide ((circuit_of_truthTable 2 tAll2).size ≤ 2 ^ 2 * (2 + 1))
#eval decide ((circuit_of_truthTable 2 tXnor2).size ≤ 2 ^ 2 * (2 + 1))

-- 真值表逐位与目标表对照（均应为 true）
#eval (truthTable (circuit_of_truthTable 2 tXnor2) == tXnor2)
#eval (truthTable (circuit_of_truthTable 2 tAll2) == tAll2)
#eval (truthTable (circuit_of_truthTable 3 [true, true, false, true, false, false, true, false])
        == [true, true, false, true, false, false, true, false])
#eval (truthTable (circuit_of_truthTable 0 [true]) == [true])
#eval (truthTable (circuit_of_truthTable 0 [false]) == [false])
#eval (truthTable (circuit_of_truthTable 1 [true, false]) == [true, false])
#eval (truthTable (circuit_of_truthTable 1 [false, false]) == [false, false])

end IKWStatement
end PvsNP
