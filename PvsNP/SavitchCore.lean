/-
# S2-N111 · Savitch 的可机检核心（`SliceGap` 唯一的真缺口）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 侦察结论

`git grep -n "Nondet" 8f34e3a -- 'PvsNP/*.lean'` 与
`git grep -nE "(structure|def|inductive) +(Nondet)?NTM" 8f34e3a -- 'PvsNP/*.lean'`
在 HEAD `8f34e3a` 上都是 **0 命中**（`EnumChainTM` / `padChainTM` 只是名字带 `TM` 子串，
不是非确定性模型）。
所以本文件走**图论核心版**：Savitch 的心脏与机器模型无关——
「`u` 到 `v` 有游走」⟺「`log₂ n + 1` 层的二分谓词成立」（`n` = 顶点数），
递归深度 `k + 1`、每层 `O(log n)` 位 ⇒ 取 `k = log₂ n + 1` 得 `O(log² n)` 空间。

## 1. 结论清单

| 定理 | 内容 |
|---|---|
| `reachable_iff_doubling` | `Reachable ↔ ∃ k, Dbl k`（无顶点数假设，双向） |
| `reachable_iff_doubling_log` | 顶点都 `< n` 时 `Reachable ↔ Dbl (log₂ n + 1)`（双向） |
| `reachable_iff_doubling_bdd` | 有限版：每层只需枚举 `< n` 个中点（机器入口） |
| `doublingSpace_bound` | `doublingSpace k n ≤ 4 (k+1) (log₂ n + 2)`，即 `O(k log n)` |
| `doublingSpace_log_sq` | `k = log₂ n + 1` 时 `≤ 4 (log₂ n + 2)²`，即 `O(log² n)` |
| `stack_bits_le` | 每条根—叶路径的栈位数 `≤ doublingSpace k n` |

## 2. 没接上的部分（照实说）

把上表接回 `SpaceSim.PSPACE`（`NP^{PSPACE} ⊆ PSPACE` 的机器层）需要**一台真机**：
仓库只有确定性 `TM` / `OTM`（上面 grep 零命中），没有非确定性的语法层；
也没有「输入 → 格局图」的编码与 `Cfg.space` 的逐格局账。§7 把这些写成具名待办，
**不写成假定理**。

## 3. 形状自检

`Reachable u u`（空路径，`L = 0`）；`Dbl 0 u v = (u = v ∨ v ∈ adj u)`（长度 ≤ 1）；
`WalkLen .. 0 ↔ v = u`、`WalkLen .. 1 ↔ v ∈ adj u`；`log₂ 0 = 0`、`log₂ 1 = 0`；
`n = 0` 时 `hbound` 逼图无任何边、定理退化为 `u = v`。§6 逐条 `example` 钉住，
并在三环 `adjCycle3` 上真算一遍（非空验证）。
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Duplicate
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace PvsNP

/-! ## §1 有向图与游走 -/

/-- 从 `u` 出发、按 `rest` 的边序走、终点为 `v`。
空边序时终点就是起点（这就是「空路径」的约定）。 -/
def WalkTo (adj : ℕ → List ℕ) : ℕ → List ℕ → ℕ → Prop
  | u, [], v => v = u
  | u, b :: rest, v => b ∈ adj u ∧ WalkTo adj b rest v

/-- 长度**恰为** `L` 的游走：`L = 0` 时就是 `u = v`。 -/
def WalkLen (adj : ℕ → List ℕ) (u v L : ℕ) : Prop :=
  ∃ rest : List ℕ, rest.length = L ∧ WalkTo adj u rest v

/-- 可达：存在某条有限游走。空路径也算，所以 `u = u` 永远可达。 -/
def Reachable (adj : ℕ → List ℕ) (u v : ℕ) : Prop :=
  ∃ L : ℕ, WalkLen adj u v L

/-- 空边序的游走：终点就是起点。 -/
@[simp] theorem walkTo_nil (adj : ℕ → List ℕ) (u v : ℕ) :
    WalkTo adj u [] v ↔ v = u := Iff.rfl

/-- **长度 0 的边界**：只有 `u = v`。 -/
theorem walkLen_zero_iff (adj : ℕ → List ℕ) (u v : ℕ) :
    WalkLen adj u v 0 ↔ v = u := by
  constructor
  · rintro ⟨rest, hlen, hwalk⟩
    have hnil : rest = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simpa using hwalk
  · intro h
    exact ⟨[], rfl, h⟩

/-- **长度 1 的边界**：就是一条边。 -/
theorem walkLen_one_iff (adj : ℕ → List ℕ) (u v : ℕ) :
    WalkLen adj u v 1 ↔ v ∈ adj u := by
  constructor
  · rintro ⟨rest, hlen, hwalk⟩
    obtain ⟨b, rfl⟩ : ∃ b, rest = [b] := by
      cases rest with
      | nil => simp at hlen
      | cons b r => cases r with
        | nil => exact ⟨b, rfl⟩
        | cons c r => simp at hlen
    obtain ⟨hb, hvb⟩ := by simpa [WalkTo] using hwalk
    rwa [hvb]
  · intro h
    exact ⟨[v], rfl, ⟨h, rfl⟩⟩

/-- **空路径边界**：`u` 到 `u` 永远可达。 -/
theorem reachable_self (adj : ℕ → List ℕ) (u : ℕ) : Reachable adj u u :=
  ⟨0, [], rfl, rfl⟩

/-! ### 拼接 -/

/-- 游走拼接：`p ++ q` 从 `u` 走 `p` 到某个中点、再从该中点走 `q` 到 `v`。 -/
theorem walkTo_append (adj : ℕ → List ℕ) (u : ℕ) :
    ∀ (p q : List ℕ) (v : ℕ),
      WalkTo adj u (p ++ q) v ↔ ∃ w, WalkTo adj u p w ∧ WalkTo adj w q v := by
  intro p
  induction p generalizing u with
  | nil =>
    intro q v
    constructor
    · intro h; exact ⟨u, rfl, h⟩
    · rintro ⟨w, hw, hq⟩
      obtain rfl : w = u := hw
      simpa using hq
  | cons b p' ih =>
    intro q v
    constructor
    · rintro ⟨hb, h⟩
      obtain ⟨w, h1, h2⟩ := (ih b q v).1 h
      exact ⟨w, ⟨hb, h1⟩, h2⟩
    · rintro ⟨w, ⟨hb, h1⟩, h2⟩
      exact ⟨hb, (ih b q v).2 ⟨w, h1, h2⟩⟩

/-- 在游走中间劈开：`p ++ x :: q` 意味着「走 `p` 到某个 `w`、`x` 是 `w` 的邻居、
再从 `x` 走 `q` 到 `v`」。 -/
theorem walkTo_cons_decomp (adj : ℕ → List ℕ) (u x v : ℕ) :
    ∀ (p q : List ℕ), WalkTo adj u (p ++ x :: q) v →
      ∃ w, WalkTo adj u p w ∧ x ∈ adj w ∧ WalkTo adj x q v := by
  intro p
  induction p generalizing u with
  | nil =>
    intro q h
    obtain ⟨hx, hq⟩ := by simpa [WalkTo] using h
    exact ⟨u, by simp [WalkTo], hx, hq⟩
  | cons b p' ih =>
    intro q h
    simp only [List.cons_append, WalkTo] at h
    obtain ⟨hb, h'⟩ := h
    obtain ⟨w, hw, hx, hq⟩ := ih b q h'
    exact ⟨w, ⟨hb, hw⟩, hx, hq⟩

/-- 丢掉一个环：`A ++ x :: mid ++ x :: q` 与 `A ++ x :: q` 走出同一个终点。 -/
theorem walkTo_drop_dup (adj : ℕ → List ℕ) (u v x : ℕ) (A mid q : List ℕ)
    (h : WalkTo adj u (A ++ x :: mid ++ x :: q) v) :
    WalkTo adj u (A ++ x :: q) v := by
  -- 先归一化 `::`/`++` 的结合
  have h' : WalkTo adj u (A ++ x :: (mid ++ x :: q)) v := by
    simpa [List.append_assoc] using h
  -- 第一刀：走到第一个 `x`
  obtain ⟨w, hA, hx, hrest⟩ := walkTo_cons_decomp adj u x v A (mid ++ x :: q) h'
  -- 第二刀：从第二个 `x` 之后继续
  obtain ⟨_, _, _, hq⟩ := walkTo_cons_decomp adj x x v mid q hrest
  -- `A ++ [x]` 从 `u` 走到 `x`
  have h1 : WalkTo adj u (A ++ [x]) x := by
    rw [walkTo_append]
    exact ⟨w, hA, ⟨hx, rfl⟩⟩
  have hgoal : WalkTo adj u (A ++ x :: q) v ↔
      ∃ w, WalkTo adj u (A ++ [x]) w ∧ WalkTo adj w q v := by
    rw [show A ++ x :: q = (A ++ [x]) ++ q from by simp]
    exact walkTo_append adj u (A ++ [x]) q v
  exact hgoal.2 ⟨x, h1, hq⟩

/-! ## §2 二分判定（Savitch 的心脏） -/

/-- `Dbl adj k u v`：`u → v` 有长度 ≤ `2^k` 的游走。
`k = 0` 退化成「`u = v` 或一条边」；每上一层把长度预算翻倍。 -/
def Dbl (adj : ℕ → List ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v ∨ v ∈ adj u
  | k + 1, u, v => ∃ w, Dbl adj k u w ∧ Dbl adj k w v

/-- **`k = 0` 的边界**：`Dbl 0` 就是长度 ≤ 1 的游走。 -/
theorem dbl_zero_iff (adj : ℕ → List ℕ) (u v : ℕ) :
    Dbl adj 0 u v ↔ u = v ∨ v ∈ adj u := Iff.rfl

/-- 自反：`Dbl k u u` 对任意 `k`。 -/
theorem dbl_refl (adj : ℕ → List ℕ) (u : ℕ) : ∀ k : ℕ, Dbl adj k u u := by
  intro k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => exact ⟨u, ih, ih⟩

/-- 在任意位置劈开一条定长游走。 -/
theorem walkLen_split (adj : ℕ → List ℕ) (u v : ℕ) :
    ∀ (L j : ℕ), j ≤ L → WalkLen adj u v L →
      ∃ w, WalkLen adj u w j ∧ WalkLen adj w v (L - j) := by
  rintro L j hj ⟨rest, hlen, hwalk⟩
  have hjlen : j ≤ rest.length := by omega
  have hsplit : rest.take j ++ rest.drop j = rest := List.take_append_drop j rest
  obtain ⟨w, h1, h2⟩ :=
    (walkTo_append adj u (rest.take j) (rest.drop j) v).1 (by rw [hsplit]; exact hwalk)
  refine ⟨w, ⟨rest.take j, ?_, h1⟩, ⟨rest.drop j, ?_, h2⟩⟩
  · rw [List.length_take, Nat.min_eq_left hjlen]
  · rw [List.length_drop]; omega

/-- **游走 ⇒ 二分**：长度 ≤ `2^k` 的游走使 `Dbl k` 成立。 -/
theorem dbl_of_walk (adj : ℕ → List ℕ) (u v : ℕ) :
    ∀ (k L : ℕ), L ≤ 2 ^ k → WalkLen adj u v L → Dbl adj k u v := by
  intro k
  induction k generalizing u v with
  | zero =>
    intro L hL hw
    have hL1 : L ≤ 1 := by simpa using hL
    interval_cases L
    · exact Or.inl ((walkLen_zero_iff adj u v).1 hw).symm
    · exact Or.inr ((walkLen_one_iff adj u v).1 hw)
  | succ k ih =>
    intro L hL hw
    by_cases hLk : L ≤ 2 ^ k
    · exact ⟨v, ih u v L hLk hw, dbl_refl adj v k⟩
    · have hLj : 2 ^ k ≤ L := le_of_lt (Nat.lt_of_not_le hLk)
      have hLL : L ≤ 2 ^ k + 2 ^ k := by
        have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
        omega
      obtain ⟨w, h1, h2⟩ := walkLen_split adj u v L (2 ^ k) hLj hw
      exact ⟨w, ih u w (2 ^ k) le_rfl h1, ih w v (L - 2 ^ k) (by omega) h2⟩

/-- **二分 ⇒ 游走**：`Dbl k` 给出长度 ≤ `2^k` 的游走。 -/
theorem walkLen_of_dbl (adj : ℕ → List ℕ) (u v : ℕ) :
    ∀ (k : ℕ), Dbl adj k u v → ∃ L, L ≤ 2 ^ k ∧ WalkLen adj u v L := by
  intro k
  induction k generalizing u v with
  | zero =>
    rintro (h | h)
    · exact ⟨0, by simp, [], rfl, by simpa [WalkTo] using h.symm⟩
    · exact ⟨1, by norm_num, [v], rfl, ⟨h, rfl⟩⟩
  | succ k ih =>
    rintro ⟨w, h1, h2⟩
    obtain ⟨L1, hL1, r1, hr1, hw1⟩ := ih u w h1
    obtain ⟨L2, hL2, r2, hr2, hw2⟩ := ih w v h2
    refine ⟨L1 + L2, ?_, r1 ++ r2, by rw [List.length_append, hr1, hr2], ?_⟩
    · have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
      omega
    · exact (walkTo_append adj u r1 r2 v).2 ⟨w, hw1, hw2⟩

/-- **主定理 1：可达 ⟺ 某一层二分成立**（`k` 存在；层数够不够由顶点数决定，下一节收紧）。 -/
theorem reachable_iff_doubling (adj : ℕ → List ℕ) (u v : ℕ) :
    Reachable adj u v ↔ ∃ k : ℕ, Dbl adj k u v := by
  constructor
  · rintro ⟨L, hw⟩
    exact ⟨L, dbl_of_walk adj u v L L (le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))) hw⟩
  · rintro ⟨k, h⟩
    obtain ⟨L, _, hw⟩ := walkLen_of_dbl adj u v k h
    exact ⟨L, hw⟩

/-! ## §3 层数收紧：`log₂ n + 1` 层就够 -/

/-- 游走只走 `< n` 的顶点。 -/
theorem walkTo_all_lt (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (u v : ℕ) :
    ∀ rest : List ℕ, WalkTo adj u rest v → ∀ x ∈ rest, x < n := by
  intro rest
  induction rest generalizing u with
  | nil => intro _ x hx; simp at hx
  | cons b r ih =>
    intro h x hx
    obtain ⟨hb, hr⟩ := h
    rcases List.mem_cons.1 hx with hxb | hx'
    · rw [hxb]; exact hbound u b hb
    · exact ih b hr x hx'

/-- 无重复 + 都在 `< n` ⇒ 表长 ≤ `n`（鸽笼）。 -/
theorem nodup_length_le {n : ℕ} {l : List ℕ}
    (hall : ∀ x ∈ l, x < n) (h : l.Nodup) : l.length ≤ n := by
  have hsub : l.toFinset ⊆ Finset.range n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.2 (hall x hx)
  have h1 : l.toFinset.card ≤ (Finset.range n).card := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h, Finset.card_range] at h1
  exact h1

/-- 重复元素的位置分解：`l = A ++ x :: mid ++ x :: q`。 -/
theorem duplicate_decomp {x : ℕ} :
    ∀ {l : List ℕ}, List.Duplicate x l →
      ∃ A mid q : List ℕ, l = A ++ x :: mid ++ x :: q
  | _, List.Duplicate.cons_mem hx => by
      obtain ⟨s, t, hs⟩ := List.mem_iff_append.1 hx
      exact ⟨[], s, t, by rw [hs]; rfl⟩
  | _, List.Duplicate.cons_duplicate (y := y) ih => by
      obtain ⟨A, mid, q, hA⟩ := duplicate_decomp ih
      exact ⟨y :: A, mid, q, by rw [hA]; rfl⟩

/-- **简单路径引理**：顶点都 `< n` 时，任何游走都能压到长度 ≤ `n`。
证明用强归纳：无重复就走鸽笼，有重复就丢环（`walkTo_drop_dup`）。 -/
theorem exists_walkLen_le_of_walkTo (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) :
    ∀ (m : ℕ) (u v : ℕ) (rest : List ℕ), rest.length = m →
      WalkTo adj u rest v → ∃ L, L ≤ n ∧ WalkLen adj u v L := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u v rest hlen hwalk
    have hall : ∀ x ∈ rest, x < n := walkTo_all_lt adj hbound u v rest hwalk
    by_cases hnodup : rest.Nodup
    · exact ⟨rest.length, nodup_length_le hall hnodup, rest, rfl, hwalk⟩
    · obtain ⟨x, hdup⟩ := List.exists_duplicate_iff_not_nodup.2 hnodup
      obtain ⟨A, mid, q, hrest⟩ := duplicate_decomp hdup
      subst hrest
      have hdrop : WalkTo adj u (A ++ x :: q) v :=
        walkTo_drop_dup adj u v x A mid q hwalk
      have hlen' : (A ++ x :: q).length < m := by
        rw [← hlen]
        simp only [List.length_append, List.length_cons]
        omega
      exact ih _ hlen' u v (A ++ x :: q) rfl hdrop

/-- `2^(log₂ n + 1) > n`（`n = 0` 也对：`0 < 2`）。 -/
theorem lt_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  simpa [Nat.log2_eq_log_two, Nat.succ_eq_add_one] using h

/-- **主定理 2：`log₂ n + 1` 层就够**（双向）：顶点都 `< n` 时可达 ⟺ 第 `log₂ n + 1` 层二分。 -/
theorem reachable_iff_doubling_log (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (u v : ℕ) :
    Reachable adj u v ↔ Dbl adj (Nat.log2 n + 1) u v := by
  constructor
  · rintro ⟨_, rest, hlen, hwalk⟩
    obtain ⟨L, hLn, hw⟩ :=
      exists_walkLen_le_of_walkTo adj hbound rest.length u v rest rfl hwalk
    exact dbl_of_walk adj u v (Nat.log2 n + 1) L
      (le_trans hLn (le_of_lt (lt_pow_log2_succ n))) hw
  · intro h
    obtain ⟨L, _, hw⟩ := walkLen_of_dbl adj u v (Nat.log2 n + 1) h
    exact ⟨L, hw⟩

/-! ## §4 空间账：`O(k · log n)`（Savitch 的内容） -/

/-- `< n` 的顶点编号只需 `log₂ n + 1` 位（`n = 0` 也对：编号不存在）。 -/
theorem vertex_bits {n v : ℕ} (hv : v < n) : v < 2 ^ (Nat.log2 n + 1) :=
  lt_trans hv (lt_pow_log2_succ n)

/-- 一层栈帧的位数：栈上要存 `u`、`v`、正在枚举的中点 `w` —— 三个顶点编号，
每个 `log₂ n + 1` 位、再各留 1 位余量，所以是 `3 · (log₂ n + 2)`。 -/
def frameBits (n : ℕ) : ℕ := 3 * (Nat.log2 n + 2)

/-- 深度 `k + 1` 的递归，每层一个帧，再加 1 位控制位（「上半段是否已成功」）。 -/
def doublingSpace (k n : ℕ) : ℕ := (k + 1) * (frameBits n + 1)

/-- Savitch 用的层数：`log₂ n + 1`。 -/
def doublingDepth (n : ℕ) : ℕ := Nat.log2 n + 1

/-- 递归每往下一层，就多压一个帧（这就是「栈深 = 深度」的定量版）。 -/
theorem doublingSpace_succ (k n : ℕ) :
    doublingSpace (k + 1) n = doublingSpace k n + (frameBits n + 1) := by
  unfold doublingSpace
  rw [Nat.add_mul, Nat.one_mul]

/-- **主定理 3：`doublingSpace k n ≤ 4 (k+1) (log₂ n + 2)`**，即 `O(k · log n)`。 -/
theorem doublingSpace_bound (k n : ℕ) :
    doublingSpace k n ≤ 4 * (k + 1) * (Nat.log2 n + 2) := by
  unfold doublingSpace frameBits
  have h1 : 3 * (Nat.log2 n + 2) + 1 ≤ 4 * (Nat.log2 n + 2) := by omega
  calc (k + 1) * (3 * (Nat.log2 n + 2) + 1)
      ≤ (k + 1) * (4 * (Nat.log2 n + 2)) := Nat.mul_le_mul_left _ h1
    _ = 4 * (k + 1) * (Nat.log2 n + 2) := by ring

/-- 取 `k = log₂ n + 1`：空间是 `O((log n)²)`，这就是 Savitch 的 `log²` 界。 -/
theorem doublingSpace_log_sq (n : ℕ) :
    doublingSpace (doublingDepth n) n ≤ 4 * (Nat.log2 n + 2) * (Nat.log2 n + 2) := by
  unfold doublingDepth doublingSpace frameBits
  have h1 : 3 * (Nat.log2 n + 2) + 1 ≤ 4 * (Nat.log2 n + 2) := by omega
  calc (Nat.log2 n + 1 + 1) * (3 * (Nat.log2 n + 2) + 1)
      ≤ (Nat.log2 n + 1 + 1) * (4 * (Nat.log2 n + 2)) := Nat.mul_le_mul_left _ h1
    _ = 4 * (Nat.log2 n + 2) * (Nat.log2 n + 2) := by ring

/-- 每条根—叶路径的栈位数（`k+1` 帧、每帧三个 `< n` 的编号）：
只需 `3 (log₂ n + 1)` 位每帧，已包含在 `doublingSpace k n` 的预算里。 -/
theorem stack_bits_le (k n : ℕ) :
    (k + 1) * (3 * (Nat.log2 n + 1)) ≤ doublingSpace k n := by
  unfold doublingSpace frameBits
  have h : 3 * (Nat.log2 n + 1) ≤ 3 * (Nat.log2 n + 2) + 1 := by omega
  exact Nat.mul_le_mul_left _ h

/-- Savitch（图论形式，命名版）：`log₂ n + 1` 层二分、每层 `O(log n)` 位。 -/
theorem savitch_graph_space (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (u v : ℕ) :
    Reachable adj u v ↔ Dbl adj (doublingDepth n) u v :=
  reachable_iff_doubling_log adj hbound u v

/-! ## §5 有限搜索版（机器枚举的入口）

`Dbl` 的中点 `w` 在 `ℕ` 上量词，机器不能直接枚举；但顶点都 `< n` 时只需枚举
`w < n`（`DblBdd`）——这是「把递归判定器落成一台真机」唯一需要的**有限性**事实。 -/

/-- 可达点也 `< n`（起点 `< n` 时）：每层中点都在图内。 -/
theorem dbl_endpoint_lt (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) :
    ∀ (k : ℕ) {u w : ℕ}, u < n → Dbl adj k u w → w < n := by
  intro k
  induction k with
  | zero =>
    rintro u w hu (h | h)
    · rw [← h]; exact hu
    · exact hbound u w h
  | succ k ih =>
    rintro u w hu ⟨m, h1, h2⟩
    exact ih (ih hu h1) h2

/-- `Dbl` 的有限版：中点只需在 `{0, …, n-1}` 里找。 -/
def DblBdd (adj : ℕ → List ℕ) (n : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v ∨ v ∈ adj u
  | k + 1, u, v => ∃ w, w < n ∧ DblBdd adj n k u w ∧ DblBdd adj n k w v

/-- 有限版与 `Dbl` 等价（起点 `< n` 时）。 -/
theorem dblBdd_iff (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) :
    ∀ (k : ℕ) {u v : ℕ}, u < n → (DblBdd adj n k u v ↔ Dbl adj k u v) := by
  intro k
  induction k with
  | zero => intro u v _; rfl
  | succ k ih =>
    intro u v hu
    constructor
    · rintro ⟨w, _, h1, h2⟩
      have h1' : Dbl adj k u w := (ih hu).1 h1
      have h2' : Dbl adj k w v := (ih (dbl_endpoint_lt adj hbound k hu h1')).1 h2
      exact ⟨w, h1', h2'⟩
    · rintro ⟨w, h1, h2⟩
      have hw : w < n := dbl_endpoint_lt adj hbound k hu h1
      exact ⟨w, hw, (ih hu).2 h1, (ih hw).2 h2⟩

/-- **主定理 2 的有限版**：`log₂ n + 1` 层、每层只枚举 `< n` 个中点。 -/
theorem reachable_iff_doubling_bdd (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) {u v : ℕ} (hu : u < n) :
    Reachable adj u v ↔ DblBdd adj n (Nat.log2 n + 1) u v := by
  rw [reachable_iff_doubling_log adj hbound u v]
  exact (dblBdd_iff adj hbound (Nat.log2 n + 1) hu).symm

/-! ## §6 边界自检（逐条 `example` 钉住） -/

/-- 具体小图：`0 → 1 → 2 → 0` 的三环（非空验证用）。 -/
def adjCycle3 : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | 2 => [0]
  | _ => []

/-- 三环满足顶点界 `< 3`。 -/
theorem adjCycle3_bound : ∀ a b, b ∈ adjCycle3 a → b < 3 := by
  intro a b hb
  match a with
  | 0 => simp [adjCycle3] at hb; omega
  | 1 => simp [adjCycle3] at hb; omega
  | 2 => simp [adjCycle3] at hb; omega
  | n + 3 => simp [adjCycle3] at hb

-- 空路径 / `u = v` / `k = 0` / 长度 0、1
example (adj : ℕ → List ℕ) (u : ℕ) : Reachable adj u u := reachable_self adj u
example (adj : ℕ → List ℕ) (u : ℕ) : Dbl adj 7 u u := dbl_refl adj u 7
example (adj : ℕ → List ℕ) (u v : ℕ) : Dbl adj 0 u v ↔ u = v ∨ v ∈ adj u := dbl_zero_iff adj u v
example (adj : ℕ → List ℕ) (u v : ℕ) : WalkLen adj u v 0 ↔ v = u := walkLen_zero_iff adj u v
example (adj : ℕ → List ℕ) (u v : ℕ) : WalkLen adj u v 1 ↔ v ∈ adj u := walkLen_one_iff adj u v

-- `n = 0`（`hbound` 逼图无边）/ `n = 1`（`log₂ 1 = 0`）
example (adj : ℕ → List ℕ) (u v : ℕ) (h : ∀ a b, b ∈ adj a → b < 0) :
    Reachable adj u v ↔ Dbl adj (Nat.log2 0 + 1) u v := reachable_iff_doubling_log adj h u v
example (adj : ℕ → List ℕ) (u v : ℕ) (h : ∀ a b, b ∈ adj a → b < 1) :
    Reachable adj u v ↔ Dbl adj (Nat.log2 1 + 1) u v := reachable_iff_doubling_log adj h u v

-- 三环上真算：`0 → 1 → 2`（两层二分 / 可枚举版 / 主定理逐字可用）
example : Reachable adjCycle3 0 2 := ⟨2, [1, 2], rfl, by simp [WalkTo, adjCycle3]⟩
example : Dbl adjCycle3 1 0 2 := ⟨1, by simp [Dbl, adjCycle3], by simp [Dbl, adjCycle3]⟩
example : DblBdd adjCycle3 3 1 0 2 :=
  ⟨1, by omega, by simp [DblBdd, adjCycle3], by simp [DblBdd, adjCycle3]⟩
example : Reachable adjCycle3 0 2 ↔ Dbl adjCycle3 (Nat.log2 3 + 1) 0 2 :=
  reachable_iff_doubling_log adjCycle3 adjCycle3_bound 0 2

/-! ## §7 与 `PSPACE` 的接线（**未完成**，缺什么写在这里）

`SliceGapProbe.sliceGapFor_iff_forall_slice_mem_pspace` 把 `SliceGapFor A` 归到
「每个切片语言 `oracleSliceLang A j q` 落在 `PSPACE`」，其语义 = `NP^{PSPACE} ⊆ PSPACE`。
本文件机检的是它的**图论心脏**（上表），但**没有**接回 `SpaceSim.PSPACE`：接线上缺三样
「有一台机器」的东西（都不与 BGS 相关）：

1. **非确定性/证书机模型**：仓库只有确定性 `TM`/`OTM`（本文件 §0 的 `grep` 零命中）。
   Savitch 的机器版要能「猜中点」，必须先在语法层有非确定性机或「证书 + 验证器」。
   本文件已给出正确性（`reachable_iff_doubling_log`）与**有限搜索**（`reachable_iff_doubling_bdd`），
   这正是那台机器要枚举的东西，但「枚举 + 递归调用」还没写成 `TM` 的转移表。
2. **图编码**：把一个输入 `x : List Bool` 编成「格局图」`adj`，并证明
   `x ∈ L ↔ Reachable adj (start x) (accept x)`，且图的顶点数 `n ≤ |x|^c`、
   邻接表能在 `|x|^d + d` 空间内**可构造地**给出（`hbound` 只是这个编码的副产品）。
3. **装配**：`SpaceSim.PSPACE` 的定义要求一台 `SpaceDecider`（`TM` 字段），
   `acceptsInSpace` 的空间口径是 `|x|^d + d` 逐格局；递归栈的 `doublingSpace`
   （§4）必须被翻译成 `Cfg.space` 的逐步账。

**结论一句话**：Savitch 在这里已是「三条可机检定理 + 一张空间账」，剩下的全是「写一台机」
（非确定性语法层 + 图编码 + `Cfg.space` 逐格局账），不是数学猜想。
-/

#print axioms reachable_iff_doubling
#print axioms reachable_iff_doubling_log
#print axioms reachable_iff_doubling_bdd
#print axioms dblBdd_iff
#print axioms doublingSpace_succ
#print axioms doublingSpace_bound
#print axioms doublingSpace_log_sq
#print axioms stack_bits_le

end PvsNP
