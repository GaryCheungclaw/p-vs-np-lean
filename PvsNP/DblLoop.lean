/-
# S2-N122 · 中点枚举循环（Savitch 抬升第 (c) 件的第 1 段）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 诚实登记（先读这一段）

本文件只做 Savitch 抬升三件里 **(c)「真机」的第 1 段：中点枚举循环**。具体是：

1. 纯函数 `findMid n test`：用给定的「第 k 层判定器」`test : ℕ → Bool` 扫
   `0, 1, …, n-1`，找到第一个合格的中点就停（`List.find?`）。
   配三条 spec：`some` 时的界与见证真、`none` 的刻画、存在性。
2. 第 k 层判定器的**可执行版** `dblB adj n k u v : Bool`：它就是那台「循环」里
   被反复调用的子程序（第 k-1 层判定器的机器版，逐层往下的有限搜索）。
   证明 `dblB = true ↔ DblBdd`（`SavitchCore` 的有限中点版），由此给出
   `Decidable (DblBdd …)` 实例；并在给定顶点界 `n`、起点 `< n` 时给出
   `Decidable (DblT …)`（`decidableDblT`）。
3. 循环本身的位账 `loopSpace n = log₂ n + 1 + 3`：一个 `w` 计数器
   （`log₂ n + 1` 位，`Vertex.lean` 的 `vertex_bits` 保证够用）+ 3 个固定控制位
   （运行 / 找到 / 结束）。**不**含 `u`/`v`/`k`——它们从栈帧读，属下一段。
4. 接回 `DblT`：`dblT_succ_iff_findMid`，即「第 k+1 层 `DblT` ⟺ 循环找到某个
   中点」，以及「没找到 ⟺ 第 k+1 层不成立」（`…_none`）。

**没有**的东西（别拿它吹）：

- **没有递归栈**：本文件的循环是**单层**的；`k` 层的递归调用只是参数 `test`
  （抽象成一个 `Bool` 函数），栈深、压帧、回溯都不在本文件。
- **没有真 `TM` 转移表**：`dblB` / `findMid` 是纯函数，不是 `TM` 的 δ 表，
  也没有「每步只改常数个带格」的证明。`NondetTM` / `TM` 的语法层没有被触碰。
- **没有逐格局空间账**：不含 `Cfg.space`，不含「运行时磁带每格怎么摆」。
  `loopSpace` 只是**循环层的位账**（计数器 + 控制位），不是整台机器的空间。
- 因此**不能**据此声称 Savitch 定理的机器版、`NL ⊆ DSPACE(log² n)` 或 `NP ⊆ PSPACE`。
  本文件只机检「枚举循环正确 + 循环自己的位账 + 与 `DblT` 的接线」。

## 1. 形状勘察

- `findMid` 用 `List.find?`，所以**第一个**合格中点胜出（确定性），
  后半句「找到 ⇔ 存在」不依赖选哪一个。
- `n = 0`：`List.range 0 = []`，`findMid 0 _ = none`，空循环，恒「没找到」。
- `n = 1`：只试 `w = 0`；`log₂ 1 = 0`，计数器 1 位就够。
- `k = 0`：`DblT 0` 只有「自己或邻居」，**没有中点**；
  本文件的定理一律针对 `DblT (k+1)`，`k` 从 `0` 起（第 1 层起）才有中点。
- `test` 恒 `false`：`findMid n _ = none`，对应「这一层没有可用中点」。
-/

import PvsNP.SavitchBudget
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace PvsNP

/-! ## §1 纯函数版：`findMid` 扫 `0 … n-1` -/

/-- **中点枚举循环**：用第 k 层判定器 `test` 扫 `0, 1, …, n-1`，
返回第一个让 `test` 为真的 `w`（没有就 `none`）。

机器上这就是「`w := 0; while w < n ∧ ¬test w: w++」那两行；
这里用 `List.find?` 写成纯函数，好处是它**确定性地**给出一个中点。 -/
def findMid (n : ℕ) (test : ℕ → Bool) : Option ℕ :=
  List.find? test (List.range n)

/-- **`some` 的 spec**：找到的 `w` 一定 `< n`，且 `test w` 真。 -/
theorem findMid_spec (n : ℕ) (test : ℕ → Bool) {w : ℕ}
    (h : findMid n test = some w) : w < n ∧ test w = true := by
  unfold findMid at h
  exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), List.find?_some h⟩

/-- **`none` 的刻画**：循环啥也没找到 ⟺ `[0, n)` 内 `test` 处处假。 -/
theorem findMid_none_iff (n : ℕ) (test : ℕ → Bool) :
    findMid n test = none ↔ ∀ w < n, test w = false := by
  unfold findMid
  rw [List.find?_eq_none]
  constructor
  · intro h w hw
    have h' := h w (List.mem_range.2 hw)
    by_contra hc
    rcases hb : test w with _ | _
    · exact hc hb
    · exact h' hb
  · intro h w hw ht
    have h' := h w (List.mem_range.1 hw)
    rw [ht] at h'
    simp at h'

/-- **`isSome` 的 Bool 版**（接第 ③ 件用，`isSome` 在 Lean 4 里是 `Bool`）。 -/
theorem findMid_isSome_iff (n : ℕ) (test : ℕ → Bool) :
    (findMid n test).isSome = true ↔ ∃ w < n, test w = true := by
  unfold findMid
  rw [List.find?_isSome]
  constructor
  · rintro ⟨w, hw, ht⟩; exact ⟨w, List.mem_range.1 hw, ht⟩
  · rintro ⟨w, hw, ht⟩; exact ⟨w, List.mem_range.2 hw, ht⟩

/-- **存在性**：能找到 ⇔ 存在一个合格中点（不管挑的是哪一个）。 -/
theorem findMid_exists_iff (n : ℕ) (test : ℕ → Bool) :
    (∃ w, findMid n test = some w) ↔ ∃ w < n, test w = true :=
  (Option.isSome_iff_exists).symm.trans (findMid_isSome_iff n test)

/-! ## §2 第 k 层判定器：`dblB`（循环里被调用的那个子程序）

`DblT adj k u v` 的中点 `w` 在 `ℕ` 上量词，机器不能枚 `ℕ`。
但给定顶点数 `n`（所有边终点 `< n`）时，中点只需在 `[0, n)` 里找，
这就是 `SavitchCore.DblBdd`。`dblB` 是它的**可执行版**（`Bool` 值，
逐层往下递归，每层一个 `List.any` 循环）。 -/

/-- **第 k 层判定器的可执行版**：`dblB adj n k u v = true` 意为
「在顶点界 `n` 下，`DblBdd adj n k u v` 成立」。

- `k = 0`：`u = v`，或 `v` 是 `u` 的邻居（一次查表）。
- `k + 1`：枚举 `w ∈ [0, n)`，试 `u ⇝w` 与 `w ⇝ v` 两个第 `k` 层判定。 -/
def dblB (adj : ℕ → List ℕ) (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => decide (u = v) || decide (v ∈ adj u)
  | k + 1, u, v =>
      (List.range n).any (fun w => dblB adj n k u w && dblB adj n k w v)

/-- **`dblB` 的正确性**：`Bool` 值 ⟺ 有限中点版 `DblBdd`。逐层归纳，
每层把 `List.any` 的 `∃ w ∈ range n` 换回 `∃ w < n`。 -/
theorem dblB_true_iff (adj : ℕ → List ℕ) (n : ℕ) :
    ∀ (k u v : ℕ), dblB adj n k u v = true ↔ DblBdd adj n k u v
  | 0, u, v => by
      show (decide (u = v) || decide (v ∈ adj u)) = true ↔ (u = v ∨ v ∈ adj u)
      rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  | k + 1, u, v => by
      show (List.range n).any
          (fun w => dblB adj n k u w && dblB adj n k w v) = true ↔
        ∃ w, w < n ∧ DblBdd adj n k u w ∧ DblBdd adj n k w v
      rw [List.any_eq_true]
      constructor
      · rintro ⟨w, hw, hb⟩
        rw [Bool.and_eq_true] at hb
        exact ⟨w, List.mem_range.1 hw,
          (dblB_true_iff adj n k u w).1 hb.1,
          (dblB_true_iff adj n k w v).1 hb.2⟩
      · rintro ⟨w, hw, h1, h2⟩
        exact ⟨w, List.mem_range.2 hw, by
          rw [Bool.and_eq_true]
          exact ⟨(dblB_true_iff adj n k u w).2 h1,
                 (dblB_true_iff adj n k w v).2 h2⟩⟩

/-! ## §3 可判定性：有限搜索

两层：

1. **`Decidable (DblBdd adj n k u v)`** 是**真** instance（`n` 就是搜索上界，
   归纳在 `k` 上，每层一次有限枚举）。它可以直接 `decide`。
2. **`Decidable (DblT adj k u v)`** 只在给定顶点界与起点界时成立（`decidableDblT`）。
   **为什么不做成全局 instance**：`DblT` 的中点量词在裸 `ℕ` 上（`∃ w, …`），
   没有上界时是无穷搜索，不可构造地判定；机器能判是因为它**手里有 `n`**
   （输入长度决定常数上界）。这正是下一段「真机」要显式拿的参数。 -/

/-- **有限中点版可判**：`n` 就是枚举上界。 -/
instance instDecidableDblBdd (adj : ℕ → List ℕ) (n : ℕ) (k u v : ℕ) :
    Decidable (DblBdd adj n k u v) :=
  decidable_of_bool (dblB adj n k u v) (dblB_true_iff adj n k u v)

/-- **`DblT` 与有限中点版在顶点界下相等**（起点 `< n` 时）。
串 `dblT_iff_dbl` 与 `dblBdd_iff` 两条已证定理。 -/
theorem dblT_iff_dblBdd (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (k : ℕ) {u : ℕ} (hu : u < n) (v : ℕ) :
    DblT adj k u v ↔ DblBdd adj n k u v :=
  (dblT_iff_dbl adj k u v).trans (dblBdd_iff adj hbound k hu).symm

/-- **`DblT` 的可判定版（带顶点界）**：给定 `hbound` 与起点 `u < n`，
`DblT adj k u v` 可由有限搜索判定。**不是**全局 instance——见 §3 说明。 -/
def decidableDblT (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (k : ℕ) {u : ℕ} (hu : u < n) (v : ℕ) :
    Decidable (DblT adj k u v) :=
  decidable_of_decidable_of_iff (dblT_iff_dblBdd adj hbound k hu v).symm

/-- 顺手：在这个可判定性下，`decide (DblT …)` 与 `dblB` 一致
（两条 `↔` 合起来看：`dblB` 就是这台判定器的输出，`decide` 只是把它转成 `Decidable`）。 -/
theorem dblT_decide_eq (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (k : ℕ) {u : ℕ} (hu : u < n) (v : ℕ)
    (h : @decide (DblT adj k u v) (decidableDblT adj hbound k hu v) = true) :
    dblB adj n k u v = true := by
  have h1 : DblT adj k u v :=
    (@decide_eq_true_iff (DblT adj k u v) (decidableDblT adj hbound k hu v)).1 h
  exact (dblB_true_iff adj n k u v).2 ((dblT_iff_dblBdd adj hbound k hu v).1 h1)

/-! ## §4 循环自己的位账：`log₂ n + 1 + 3`

循环体只干一件事：拿 `w`，判 `test w`，`w++`。所以循环层的**活动位**是：

- **`w` 计数器**：`w ∈ [0, n)`，需要 `log₂ n + 1` 位
  （`vertex_bits`：`w < n ⇒ w < 2^(log₂ n + 1)`）。
- **3 个固定控制位**：`running`（循环没停）、`found`（找到过）、`done`（已退出）。

`u` / `v` / `k` **不在**这里——它们从栈帧读（下一段的递归栈）。
所以这只是一个「循环层」的账，不是整机空间。 -/

/-- **循环层的位数**：`log₂ n + 1` 位计数器 + 3 位控制。 -/
def loopSpace (n : ℕ) : ℕ := Nat.log2 n + 1 + 3

/-- 精确式（`+1+3` 就是 `+4`；这里两个都留着，方便看账目结构）。 -/
theorem loopSpace_eq (n : ℕ) : loopSpace n = Nat.log2 n + 4 := by
  unfold loopSpace; omega

/-- 交接卡要求的界：`loopSpace n ≤ log₂ n + 4`（等号，所以是真界）。 -/
theorem loopSpace_le (n : ℕ) : loopSpace n ≤ Nat.log2 n + 4 := by
  rw [loopSpace_eq]

/-- 账目拆开：`(log₂ n + 1)` 位计数器 + 3 位控制。 -/
theorem loopSpace_counter (n : ℕ) : loopSpace n = (Nat.log2 n + 1) + 3 := by
  unfold loopSpace; omega

/-- 计数器够用的**内容**（不是空不等式）：任意 `w < n` 都装得下。 -/
theorem loopSpace_counter_suffices {n w : ℕ} (hw : w < n) :
    w < 2 ^ (Nat.log2 n + 1) :=
  vertex_bits hw

/-- 循环层的账**装得进一个栈帧**（`frameBits n = 3 (log₂ n + 2)`）：
这解释了为什么下一段可以「每层一个帧」。 -/
theorem loopSpace_le_frameBits (n : ℕ) : loopSpace n ≤ frameBits n := by
  unfold loopSpace frameBits; omega

/-- `n = 0`：没有计数器内容（`log₂ 0 = 0`），只剩 4 位控制。 -/
theorem loopSpace_zero : loopSpace 0 = 4 := by unfold loopSpace; simp

/-- `n = 1`：`log₂ 1 = 0`，同样 4 位。 -/
theorem loopSpace_one : loopSpace 1 = 4 := by unfold loopSpace; simp

/-! ## §5 接回 `DblT`：第 k+1 层 ⟺ 循环找到中点

`test w := dblB adj n k u w && dblB adj n k w v` 就是「`u ⇝ w ⇝ v` 两次
第 k 层判定都过」。于是：

- 第 `k+1` 层 `DblT` 成立 ⟺ 循环 `isSome`（找到某个中点）；
- 第 `k+1` 层不成立 ⟺ 循环跑完 `= none`（一个都不合格）。

前提 `hbound : ∀ a b, b ∈ adj a → b < n` 用来说明「中点不会跑出 `n`」，
`hu : u < n` 是递归入口的合法起点（第 `k` 层判定器也要求它）。 -/

/-- **主接线**：`DblT adj (k+1) u v ⟺ findMid 找到某个 `w < n`**。

注意 `isSome` 在 Lean 4 里是 `Bool`，所以写成 `= true`（交接卡里的
`(findMid …).isSome` 当命题用要补 `= true`）。 -/
theorem dblT_succ_iff_findMid (adj : ℕ → List ℕ) (n : ℕ)
    (hbound : ∀ a b, b ∈ adj a → b < n) (k u v : ℕ) (hu : u < n) :
    DblT adj (k + 1) u v ↔
      (findMid n (fun w => dblB adj n k u w && dblB adj n k w v)).isSome = true := by
  rw [findMid_isSome_iff]
  constructor
  · intro h
    obtain ⟨w, h1, h2⟩ := (dblT_succ_iff adj k u v).1 h
    have hw : w < n := dbl_endpoint_lt adj hbound k hu ((dblT_iff_dbl adj k u w).1 h1)
    refine ⟨w, hw, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(dblB_true_iff adj n k u w).2 ((dblT_iff_dblBdd adj hbound k hu w).1 h1),
           (dblB_true_iff adj n k w v).2 ((dblT_iff_dblBdd adj hbound k hw v).1 h2)⟩
  · rintro ⟨w, hw, hb⟩
    rw [Bool.and_eq_true] at hb
    exact (dblT_succ_iff adj k u v).2
      ⟨w, (dblT_iff_dblBdd adj hbound k hu w).2 ((dblB_true_iff adj n k u w).1 hb.1),
          (dblT_iff_dblBdd adj hbound k hw v).2 ((dblB_true_iff adj n k w v).1 hb.2)⟩

/-- **反面形式**：第 `k+1` 层不成立 ⟺ 循环跑完是 `none`（「跑完了，没中点」）。
这条正是「循环返回 `none` 是可靠答案」的机器语义。 -/
theorem dblT_succ_iff_findMid_none (adj : ℕ → List ℕ) (n : ℕ)
    (hbound : ∀ a b, b ∈ adj a → b < n) (k u v : ℕ) (hu : u < n) :
    ¬ DblT adj (k + 1) u v ↔
      findMid n (fun w => dblB adj n k u w && dblB adj n k w v) = none := by
  cases hf : findMid n (fun w => dblB adj n k u w && dblB adj n k w v) with
  | none =>
      have hnot : ¬ DblT adj (k + 1) u v := by
        intro hd
        have hsome := (dblT_succ_iff_findMid adj n hbound k u v hu).1 hd
        rw [hf] at hsome
        simp at hsome
      simp [hnot]
  | some w =>
      have hyes : DblT adj (k + 1) u v :=
        (dblT_succ_iff_findMid adj n hbound k u v hu).2 (by rw [hf]; rfl)
      simp [hyes]

/-! ## §6 边界自检（逐条 `example` 钉住） -/

-- `n = 0`：空循环，必 `none`
example (test : ℕ → Bool) : findMid 0 test = none := by
  unfold findMid; simp

-- `n = 0`：`isSome` 也是 `false`（机器语义：一次都不试）
example (test : ℕ → Bool) : (findMid 0 test).isSome = false := by
  unfold findMid; simp

-- `test` 恒 `false`：任何 `n` 都是 `none`
example (n : ℕ) : findMid n (fun _ => false) = none := by
  rw [findMid_none_iff]; intro w _; rfl

-- `n = 1`：只试 `w = 0`，`test 0 = true` 就找到 `0`
example : findMid 1 (fun w => decide (w = 0)) = some 0 := by
  unfold findMid; simp

-- 三条 spec 的「接口形状」（`some` / `none` / 存在）
example (n : ℕ) (test : ℕ → Bool) {w : ℕ} (h : findMid n test = some w) :
    w < n ∧ test w = true := findMid_spec n test h

example (n : ℕ) (test : ℕ → Bool) :
    findMid n test = none ↔ ∀ w < n, test w = false := findMid_none_iff n test

example (n : ℕ) (test : ℕ → Bool) :
    (∃ w, findMid n test = some w) ↔ ∃ w < n, test w = true :=
  findMid_exists_iff n test

-- 具体小图 `adjCycle3`（`0 → 1 → 2 → 0`）上：`dblB` 真算
-- `0 → 1 → 2` 在第 0 层是两条边，第 1 层预算成立
example : dblB adjCycle3 3 1 0 2 = true :=
  (dblB_true_iff adjCycle3 3 1 0 2).2
    ⟨1, by norm_num,
     by simp [DblBdd, adjCycle3],
     by simp [DblBdd, adjCycle3]⟩

-- 同一图上 `DblT 0` 到不了 `0 → 2`，`dblB` 也是 `false`
example : dblB adjCycle3 3 0 0 2 = false := by
  have h : ¬ DblBdd adjCycle3 3 0 0 2 := by simp [DblBdd, adjCycle3]
  cases hb : dblB adjCycle3 3 0 0 2
  · rfl
  · exact absurd ((dblB_true_iff adjCycle3 3 0 0 2).1 hb) h

-- **`k = 0` 边界**：主接线是 `DblT (0+1)` ⟺ 循环找到中点，
-- 而不是 `DblT 0`（第 0 层没有中点）。三环上 `0 → 1 → 2`：
example : (findMid 3 (fun w => dblB adjCycle3 3 0 0 w && dblB adjCycle3 3 0 w 2)).isSome
    = true :=
  (dblT_succ_iff_findMid adjCycle3 3 adjCycle3_bound 0 0 2 (by norm_num)).1
    ⟨1, by simp [DblT, adjCycle3], by simp [DblT, adjCycle3]⟩

-- 反面：`DblT (0+1) 0 0` 成立（空游走），循环必找到（`w = 0` 就够）
example : DblT adjCycle3 1 0 0 := dblT_refl adjCycle3 0 1

example : (findMid 3 (fun w => dblB adjCycle3 3 0 0 w && dblB adjCycle3 3 0 w 0)).isSome
    = true :=
  (dblT_succ_iff_findMid adjCycle3 3 adjCycle3_bound 0 0 0 (by norm_num)).1
    (dblT_refl adjCycle3 0 1)

-- `n = 0` 时主接线的前提 `hu : u < 0` 不可能成立 ——
-- 这不是漏洞：顶点界为 0 的图**没有起点**，机器根本不会进入循环。
example (u : ℕ) (h : u < 0) : False := absurd h (by omega)

-- 位账的边界：`n = 0`、`n = 1` 都是 4 位；`n = 2` 起 `log₂` 开始涨
example : loopSpace 0 = 4 := loopSpace_zero
example : loopSpace 1 = 4 := loopSpace_one
example : loopSpace 2 = 5 := by unfold loopSpace; norm_num

/-! ## §7 公理自证 -/

#print axioms findMid_spec
#print axioms findMid_none_iff
#print axioms findMid_isSome_iff
#print axioms findMid_exists_iff
#print axioms dblB_true_iff
#print axioms dblT_iff_dblBdd
#print axioms decidableDblT
#print axioms dblT_decide_eq
#print axioms loopSpace_eq
#print axioms loopSpace_le
#print axioms loopSpace_le_frameBits
#print axioms dblT_succ_iff_findMid
#print axioms dblT_succ_iff_findMid_none

end PvsNP
