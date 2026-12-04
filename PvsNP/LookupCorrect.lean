/-
# M2g — 查表电路（`circuit_of_truthTable`）的语义正确性

`IKWStatement.lean`（M2e）证了查表电路的**规模界**，把**语义正确性**留成具名 Prop
`lookup_correct`。本文件把它证掉（并诚实报告一个反例）。

## 结论先说

* `lookup_correct` 作为**全称**命题（`∀ n table`）是**假的**：`n = 1`、
  `table = [false, true]` 时 `truthTable (circuit_of_truthTable 1 table) = [true, false]`。
  原因：`n = 1` 时每行的合取链、以及只有一行时的析取链都**不产生门**
  （`andChain` / `orChain` 对单元素返回 `[]`），于是电路的「最后一个门」退化成 base 里
  的 `notG 0`，输出成了 `!x0`。`#eval` 已核对（见 §7）。
* 正确版本（本文件**已证**）：
  `n ≠ 1 → table.length = 2^n → truthTable (circuit_of_truthTable n table) = table`
  即 `lookup_correct_ne_one`，涵盖 `n = 0` 与全部 `n ≥ 2`。

## 证明骨架

1. `layerVals`：把「单层电路逐门折出值表」写成显式 `foldl`；`Circuit.eval` 一层时
   恰好是它的 `getLastD`。
2. `chainFrom`：把 `andChain` / `orChain` 的 `foldl` 构造重写成结构递归形式并证明
   两者**定义相等**（`foldl_chainFrom`）；于是合取/析取链的**逐门取值**可以按
   `foldl` 归纳（`chainFrom_vals`）——第 k 个门 = 「前面全为真 且/或 第 k+1 个字面量」。
3. base（`2n` 个输入/否定门）取值：第 `j` 个输入位是 `x j`，第 `n+j` 个是否定。
   于是 `litIdx n i j` 处取值 = `x j == (bitsOf n i) j`。
4. `buildRows`：第 k 行的**最后一个** minterm 门取值 = 第 k 行真值表项的 `all`。
5. 或链取值 = 各 minterm 的 `any`；结合 `bitsOf` 单射（`i < 2^n` 时）得
   `any = table.getD n0 false`。

零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.IKWStatement

set_option linter.unusedVariables false

namespace PvsNP
namespace LookupCorrect

open PvsNP.IKWStatement
open PvsNP.ACC0Concrete (Circuit Gate truthTable)
open PvsNP.BitsOfN (bitsOf ofBits bitsOf_length ofBits_bitsOf bitsOf_ofBits)

/-! ## §0 列表小工具（`List.getD` 的 append / getElem 桥） -/

theorem getD_append_left (a b : List Bool) (k : Nat) (hk : k < a.length) :
    (a ++ b).getD k false = a.getD k false := by
  induction a generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [show (x :: xs ++ b).getD (k + 1) false = (xs ++ b).getD k false from rfl,
        show (x :: xs).getD (k + 1) false = xs.getD k false from rfl]
      exact ih k (by simpa using hk)

theorem getD_append_right (a b : List Bool) (k : Nat) :
    (a ++ b).getD (a.length + k) false = b.getD k false := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, show xs.length + 1 + k = xs.length + k + 1 by omega,
      show (x :: xs ++ b).getD (xs.length + k + 1) false = (xs ++ b).getD (xs.length + k) false
        from rfl]
    exact ih

theorem getD_eq_getElem (l : List Bool) {k : Nat} (hk : k < l.length) : l.getD k false = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < as.length := by simpa using hk
      rw [show (a :: as).getD (k + 1) false = as.getD k false from rfl, ih hk']
      exact (List.getElem_cons_succ a as k hk).symm

theorem getD_nat_eq_getElem (l : List Nat) {k : Nat} (hk : k < l.length) : l.getD k 0 = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < as.length := by simpa using hk
      rw [show (a :: as).getD (k + 1) 0 = as.getD k 0 from rfl, ih hk']
      exact (List.getElem_cons_succ a as k hk).symm

theorem getLastD_eq_getD : ∀ (l : List Bool), l.getLastD false = l.getD (l.length - 1) false
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => getLastD_eq_getD (y :: ys)

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) (l : List α) (b : β)
    (h : ∀ a ∈ l, ∀ c, f c a = g c a) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [h a (by simp)]
    exact ih _ (fun x hx c => h x (by simp [hx]) c)

theorem foldl_and_eq_all (b : Bool) (ls : List Nat) (f : Nat → Bool) :
    ls.foldl (fun acc l => acc && f l) b = (b && (ls.map f).all id) := by
  induction ls generalizing b with
  | nil => simp
  | cons l ls ih =>
    simp only [List.foldl_cons, List.map_cons, List.all_cons]
    rw [ih (b && f l)]
    cases b <;> cases f l <;> simp

theorem foldl_or_eq_any (b : Bool) (ls : List Nat) (f : Nat → Bool) :
    ls.foldl (fun acc l => acc || f l) b = (b || (ls.map f).any id) := by
  induction ls generalizing b with
  | nil => simp
  | cons l ls ih =>
    simp only [List.foldl_cons, List.map_cons, List.any_cons]
    rw [ih (b || f l)]
    cases b <;> cases f l <;> simp

/-! ## §1 单层求值 -/

/-- 单层电路逐门折值表（下标 = 门在本层中的序号）。 -/
def layerVals {n d : Nat} (x : List Bool) (init : List Bool) (L : List (Gate n d)) : List Bool :=
  L.foldl (fun acc g => acc ++ [Gate.eval x acc g]) init

theorem eval_of_truthTable (n : Nat) (table : List Bool) (x : List Bool) :
    Circuit.eval (circuit_of_truthTable n table) x
      = (layerVals x [] (lookupGates n table)).getLastD false := rfl

theorem layerVals_length {n d : Nat} (x : List Bool) (init : List Bool) (L : List (Gate n d)) :
    (layerVals x init L).length = init.length + L.length := by
  induction L generalizing init with
  | nil => simp [layerVals]
  | cons g gs ih =>
    rw [show layerVals x init (g :: gs) = layerVals x (init ++ [Gate.eval x init g]) gs from rfl,
      ih]
    simp; omega

theorem layerVals_getD_lt {n d : Nat} (x : List Bool) (init : List Bool) (L : List (Gate n d))
    (k : Nat) (hk : k < init.length) :
    (layerVals x init L).getD k false = init.getD k false := by
  induction L generalizing init with
  | nil => simp [layerVals]
  | cons g gs ih =>
    rw [show layerVals x init (g :: gs) = layerVals x (init ++ [Gate.eval x init g]) gs from rfl,
      ih _ (by simp; omega)]
    exact getD_append_left init [Gate.eval x init g] k hk

theorem layerVals_append {n d : Nat} (x : List Bool) (init : List Bool) (A B : List (Gate n d)) :
    layerVals x init (A ++ B) = layerVals x (layerVals x init A) B := by
  simp only [layerVals]
  exact List.foldl_append

/-! ## §2 合取/析取链：结构递归形式 + 逐门取值 -/

/-- `andChain` / `orChain` 的 `foldl` 构造的**结构递归等价形式**：
    第 k 个门是 `mk prev lits[k]`，其中 `prev` 是「上一个门的下标」（首门是初始字面量），
    门被放在下标 `idx, idx+1, …`。 -/
def chainFrom {n d : Nat} (mk : Nat → Nat → Gate n d) : Nat → Nat → List Nat → List (Gate n d)
  | _, _, [] => []
  | idx, prev, l :: ls => mk prev l :: chainFrom mk (idx + 1) idx ls

theorem foldl_chainFrom {n d : Nat} (mk : Nat → Nat → Gate n d) (start : Nat) :
    ∀ (rest : List Nat) (pre : List (Gate n d)) (prev : Nat),
      (rest.foldl (fun (acc : List (Gate n d) × Nat) y => (acc.1 ++ [mk acc.2 y], start + acc.1.length))
          (pre, prev)).1 = pre ++ chainFrom mk (start + pre.length) prev rest := by
  intro rest
  induction rest with
  | nil => intro pre prev; simp [chainFrom]
  | cons y ys ih =>
    intro pre prev
    rw [List.foldl_cons, ih (pre ++ [mk prev y]) (start + pre.length)]
    show pre ++ [mk prev y] ++ chainFrom mk (start + (pre ++ [mk prev y]).length) (start + pre.length) ys
        = pre ++ (mk prev y :: chainFrom mk (start + pre.length + 1) (start + pre.length) ys)
    rw [show (pre ++ [mk prev y]).length = pre.length + 1 from by simp,
      show start + (pre.length + 1) = start + pre.length + 1 by omega,
      List.append_assoc, List.singleton_append]

theorem andChain_eq_cons {n d start l0 : Nat} (rest : List Nat) :
    (PvsNP.IKWStatement.andChain n d start (l0 :: rest)).1 = chainFrom Gate.andG start l0 rest :=
  (foldl_chainFrom Gate.andG start rest [] l0).trans (by simp)

theorem orChain_eq_cons {n d start l0 : Nat} (rest : List Nat) :
    (PvsNP.IKWStatement.orChain n d start (l0 :: rest)).1 = chainFrom Gate.orG start l0 rest :=
  (foldl_chainFrom Gate.orG start rest [] l0).trans (by simp)

/-- 合取/析取链的**逐门取值**：第 `j` 个门（在 `v.length + j` 处）= 从 `v prev` 起，
    依次把 `ls[0..j]` 用 `op` 折起来。 -/
theorem chainFrom_vals {n d : Nat} (mk : Nat → Nat → Gate n d) (op : Bool → Bool → Bool)
    (x : List Bool)
    (heval : ∀ (vals : List Bool) (a b : Nat), a < vals.length → b < vals.length →
      Gate.eval x vals (mk a b) = op (vals.getD a false) (vals.getD b false)) :
    ∀ (ls : List Nat) (v : List Bool) (prev : Nat), prev < v.length → (∀ l ∈ ls, l < v.length) →
      ∀ j, j < ls.length →
        (layerVals x v (chainFrom mk v.length prev ls)).getD (v.length + j) false
          = (ls.take (j + 1)).foldl (fun acc l => op acc (v.getD l false)) (v.getD prev false) := by
  intro ls
  induction ls with
  | nil => intro v prev _ _ j hj; simp at hj
  | cons l ls ih =>
    intro v prev hp hl j hj
    have hl' : ∀ y ∈ ls, y < v.length := fun y hy => hl y (by simp [hy])
    have hg : Gate.eval x v (mk prev l) = op (v.getD prev false) (v.getD l false) :=
      heval v prev l hp (hl l (by simp))
    set v' := v ++ [Gate.eval x v (mk prev l)] with hv'
    have hlenv : v'.length = v.length + 1 := by simp [hv']
    have hstep : layerVals x v (mk prev l :: chainFrom mk (v.length + 1) v.length ls)
        = layerVals x v' (chainFrom mk (v.length + 1) v.length ls) := rfl
    have hstart : v'.getD v.length false = op (v.getD prev false) (v.getD l false) := by
      rw [hv']
      rw [show (v ++ [Gate.eval x v (mk prev l)]).getD v.length false
          = [Gate.eval x v (mk prev l)].getD 0 false from getD_append_right v _ 0]
      simp only [List.getD_cons_zero]
      exact hg
    cases j with
    | zero =>
      rw [chainFrom, hstep, layerVals_getD_lt _ _ _ _ (by have h := hlenv; omega), Nat.add_zero, hstart]
      rfl
    | succ j' =>
      rw [chainFrom, hstep, ← hlenv,
        show v.length + (j' + 1) = v'.length + j' from by rw [hlenv]; omega,
        ih v' v.length (by have h := hlenv; omega)
          (fun y hy => by rw [hlenv]; have := hl' y hy; omega) j'
          (by simp only [List.length_cons] at hj; omega),
        hstart,
        foldl_congr_mem (fun acc l' => op acc (v'.getD l' false))
          (fun acc l' => op acc (v.getD l' false)) (ls.take (j' + 1)) _
          (fun a ha c => by rw [getD_append_left v _ a (hl' a (List.mem_of_mem_take ha))]),
        show (l :: ls).take (j' + 1 + 1) = l :: ls.take (j' + 1) from
          List.take_succ_cons]
      exact List.foldl_cons

/-- `andChain` 的取值。 -/
theorem andChain_vals {n : Nat} (x v : List Bool) (lits : List Nat) (start : Nat)
    (hstart : start = v.length) (hls : ∀ l ∈ lits, l < v.length) :
    ∀ j, j + 1 < lits.length →
      (layerVals x v (andChain n 0 start lits).1).getD (start + j) false
        = ((lits.take (j + 2)).map (fun l => v.getD l false)).all id := by
  intro j hj
  cases lits with
  | nil => simp at hj
  | cons l0 rest =>
    have hp : l0 < v.length := hls l0 (by simp)
    have hls' : ∀ l ∈ rest, l < v.length := fun l hl => hls l (by simp [hl])
    rw [andChain_eq_cons, hstart]
    rw [chainFrom_vals Gate.andG (· && ·) x (fun vals a b _ _ => rfl)
      rest v l0 hp hls' j (by simpa using hj)]
    rw [show (l0 :: rest).take (j + 1 + 1) = l0 :: rest.take (j + 1) from
      List.take_succ_cons]
    rw [List.map_cons, List.all_cons]
    exact foldl_and_eq_all (v.getD l0 false) (rest.take (j + 1)) (fun l => v.getD l false)

theorem orChain_vals {n : Nat} (x v : List Bool) (lits : List Nat) (start : Nat)
    (hstart : start = v.length) (hls : ∀ l ∈ lits, l < v.length) :
    ∀ j, j + 1 < lits.length →
      (layerVals x v (orChain n 0 start lits).1).getD (start + j) false
        = ((lits.take (j + 2)).map (fun l => v.getD l false)).any id := by
  intro j hj
  cases lits with
  | nil => simp at hj
  | cons l0 rest =>
    have hp : l0 < v.length := hls l0 (by simp)
    have hls' : ∀ l ∈ rest, l < v.length := fun l hl => hls l (by simp [hl])
    rw [orChain_eq_cons, hstart]
    rw [chainFrom_vals Gate.orG (· || ·) x (fun vals a b _ _ => rfl)
      rest v l0 hp hls' j (by simpa using hj)]
    rw [show (l0 :: rest).take (j + 1 + 1) = l0 :: rest.take (j + 1) from
      List.take_succ_cons]
    rw [List.map_cons, List.any_cons]
    exact foldl_or_eq_any (v.getD l0 false) (rest.take (j + 1)) (fun l => v.getD l false)

/-! ## §3 base 门的取值（输入门 + 否定门，共 `2n` 个） -/

/-- base 部分（输入门 ++ 否定门）的取值表。 -/
def baseVals (x : List Bool) (n : Nat) : List Bool :=
  layerVals x [] (inputGates n 0 ++ negGates n 0)

theorem inputGates_eq (n d : Nat) :
    inputGates n d = (List.finRange n).map (fun j => (Gate.inpG j : Gate n d)) := rfl

theorem negGates_eq (n d : Nat) :
    negGates n d = (List.finRange n).map (fun j => (Gate.notG j.val : Gate n d)) := rfl

theorem layerVals_inpG {n d : Nat} (x : List Bool) (init : List Bool) (xs : List (Fin n)) :
    layerVals x init (xs.map (fun i => (Gate.inpG i : Gate n d)))
      = init ++ xs.map (fun i => x.getD i.val false) := by
  induction xs generalizing init with
  | nil => simp [layerVals]
  | cons i is ih =>
    rw [List.map_cons,
      show layerVals x init (Gate.inpG i :: is.map (fun i => (Gate.inpG i : Gate n d)))
        = layerVals x (init ++ [x.getD i.val false]) (is.map (fun i => (Gate.inpG i : Gate n d)))
        from rfl, ih, List.map_cons]
    simp

theorem layerVals_notG {n d : Nat} (x v : List Bool) (xs : List (Fin n))
    (h : ∀ i ∈ xs, i.val < v.length) :
    layerVals x v (xs.map (fun i => (Gate.notG i.val : Gate n d)))
      = v ++ xs.map (fun i => !(v.getD i.val false)) := by
  induction xs generalizing v with
  | nil => simp [layerVals]
  | cons i is ih =>
    have hi : i.val < v.length := h i (by simp)
    have his : ∀ j ∈ is, j.val < v.length := fun j hj => h j (by simp [hj])
    rw [List.map_cons,
      show layerVals x v (Gate.notG i.val :: is.map (fun i => (Gate.notG i.val : Gate n d)))
        = layerVals x (v ++ [!(v.getD i.val false)])
            (is.map (fun i => (Gate.notG i.val : Gate n d))) from rfl,
      ih (v ++ [!(v.getD i.val false)]) (fun j hj => by
        rw [List.length_append, List.length_cons, List.length_nil]
        have := his j hj; omega),
      List.map_cons, List.append_assoc, List.singleton_append]
    have hmap : is.map (fun j => !(v ++ [!v.getD i.val false]).getD j.val false)
        = is.map (fun j => !(v.getD j.val false)) :=
      List.map_congr_left (fun j hj => by rw [getD_append_left _ _ _ (his j hj)])
    rw [hmap]

theorem finRange_map_getD (f : Nat → Bool) {n j : Nat} (hj : j < n) :
    (((List.finRange n).map (fun i : Fin n => f i.val)).getD j false) = f j := by
  rw [getD_eq_getElem _ (by simpa using hj), List.getElem_map, List.getElem_finRange]
  rfl

theorem baseVals_eq (x : List Bool) (n : Nat) :
    baseVals x n = (List.finRange n).map (fun i => x.getD i.val false)
      ++ (List.finRange n).map (fun i => !(x.getD i.val false)) := by
  rw [baseVals, inputGates_eq, negGates_eq, layerVals_append, layerVals_inpG, List.nil_append,
    layerVals_notG x _ (List.finRange n) (fun i _ => by simp)]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [finRange_map_getD (fun k => x.getD k false) i.isLt]

theorem baseVals_length (x : List Bool) (n : Nat) : (baseVals x n).length = 2 * n := by
  rw [baseVals_eq]; simp; omega

theorem baseVals_getD_lt (x : List Bool) (n : Nat) {j : Nat} (hj : j < n) :
    (baseVals x n).getD j false = x.getD j false := by
  rw [baseVals_eq, getD_append_left _ _ _ (by simp; omega),
    finRange_map_getD (fun k => x.getD k false) hj]

theorem baseVals_getD_ge (x : List Bool) (n : Nat) {j : Nat} (h1 : n ≤ j) (h2 : j < 2 * n) :
    (baseVals x n).getD j false = !(x.getD (j - n) false) := by
  rw [baseVals_eq]
  conv_lhs => rw [show j = (List.map (fun i : Fin n => x.getD i.val false) (List.finRange n)).length
      + (j - n) from by simp; omega]
  rw [getD_append_right, finRange_map_getD (fun k => !(x.getD k false)) (by omega)]

theorem litIdx_lt (n i j : Nat) (hj : j < n) : litIdx n i j < 2 * n := by
  unfold litIdx; split <;> omega

theorem baseVals_lit (x : List Bool) (n i : Nat) (j : Nat) (hj : j < n) :
    (baseVals x n).getD (litIdx n i j) false
      = ((bitsOf n i).getD j false == x.getD j false) := by
  by_cases hb : (bitsOf n i).getD j false
  · have hl : litIdx n i j = j := by unfold litIdx; exact if_pos hb
    rw [hl, baseVals_getD_lt x n hj, hb]
    simp
  · have hb2 : (bitsOf n i).getD j false = false := by
      rw [Bool.not_eq_true] at hb; exact hb
    have hl : litIdx n i j = n + j := by unfold litIdx; exact if_neg hb
    rw [hl, baseVals_getD_ge x n (by omega) (by omega), show n + j - n = j from by omega, hb2]
    simp

/-! ## §4 `buildRows` 的取值 -/

/-- 第 `i` 行的 minterm 在值表 `v` 上的真值。 -/
def mintermOf (v : List Bool) (n i : Nat) : Bool :=
  ((List.range n).map (fun j => v.getD (litIdx n i j) false)).all id

theorem mintermOf_congr {v v' : List Bool} {n i : Nat}
    (h : ∀ j, j < 2 * n → v'.getD j false = v.getD j false) :
    mintermOf v' n i = mintermOf v n i := by
  simp only [mintermOf]
  congr 1
  exact List.map_congr_left (fun l hl => h (litIdx n i l) (litIdx_lt n i l (List.mem_range.mp hl)))

theorem andChain_minterm {n : Nat} (x v : List Bool) (i : Nat) (hn : 2 ≤ n)
    {start : Nat} (hs : start = v.length) (h2n : 2 * n ≤ v.length) :
    (layerVals x v (andChain n 0 start ((List.range n).map (fun j => litIdx n i j))).1).getD
        (start + (n - 2)) false = mintermOf v n i := by
  have hlen : ((List.range n).map (fun j => litIdx n i j)).length = n := by simp
  have htake : (((List.range n).map (fun j => litIdx n i j)).take (n - 2 + 2))
      = (List.range n).map (fun j => litIdx n i j) := by
    rw [show n - 2 + 2 = n from by omega]
    exact List.take_of_length_le (by rw [hlen])
  have hval := andChain_vals (n := n) x v ((List.range n).map (fun j => litIdx n i j)) start hs
    (fun l hl => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
      exact lt_of_lt_of_le (litIdx_lt n i j (List.mem_range.mp hj)) h2n)
    (n - 2) (by rw [hlen]; omega)
  rw [hval, htake]
  simp only [mintermOf, List.map_map, Function.comp_def]

theorem chainSnd {n d : Nat} (mk : Nat → Nat → Gate n d) (start : Nat) :
    ∀ (rest : List Nat) (pre : List (Gate n d)) (c : Nat),
      (0 < pre.length → c = start + pre.length - 1) → 0 < pre.length + rest.length →
      (rest.foldl (fun (acc : List (Gate n d) × Nat) y =>
        (acc.1 ++ [mk acc.2 y], start + acc.1.length)) (pre, c)).2
        = start + (pre.length + rest.length) - 1 := by
  intro rest
  induction rest with
  | nil =>
    intro pre c hc h
    have hp : 0 < pre.length := by simpa using h
    show c = start + (pre.length + 0) - 1
    rw [hc hp, Nat.add_zero]
  | cons y ys ih =>
    intro pre c hc h
    rw [List.foldl_cons, ih (pre ++ [mk c y]) (start + pre.length)
      (by simp) (by simp)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem andChain_snd {n d start : Nat} (lits : List Nat) (hlen : 2 ≤ lits.length) :
    (PvsNP.IKWStatement.andChain n d start lits).2 = start + lits.length - 2 := by
  obtain ⟨l0, rest, rfl⟩ : ∃ l0 rest, lits = l0 :: rest := by
    cases lits with
    | nil => simp at hlen
    | cons l0 rest => exact ⟨l0, rest, rfl⟩
  have hne : rest ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hpos : 0 < rest.length := List.length_pos_of_ne_nil hne
  show (rest.foldl _ ([], l0)).2 = start + (l0 :: rest).length - 2
  rw [chainSnd Gate.andG start rest [] l0 (by simp)
    (by cases rest with | nil => exact absurd rfl hne | cons _ _ => simp),
    List.length_cons, List.length_nil, Nat.zero_add]
  show start + rest.length - 1 = start + (rest.length + 1) - 2
  omega

theorem buildRows_spec (n : Nat) (hn : 2 ≤ n) (x : List Bool) :
    ∀ (rows : List Nat) (v : List Bool) (start : Nat), v.length = start → 2 * n ≤ start →
      (buildRows n 0 start rows).2.1 = start + rows.length * (n - 1)
    ∧ (buildRows n 0 start rows).2.2.length = rows.length
    ∧ (∀ k, k < rows.length →
        (buildRows n 0 start rows).2.2.getD k 0 = start + k * (n - 1) + (n - 2))
    ∧ (∀ k, k < rows.length →
        (layerVals x v (buildRows n 0 start rows).1).getD (start + k * (n - 1) + (n - 2)) false
          = mintermOf v n (rows.getD k 0)) := by
  intro rows
  induction rows with
  | nil =>
    intro v start hs _
    refine ⟨by simp [buildRows], by simp [buildRows], ?_, ?_⟩
    · intro k hk; simp at hk
    · intro k hk; simp at hk
  | cons i rest ih =>
    intro v start hs h2n
    have hlits : ((List.range n).map (fun j => litIdx n i j)).length = n := by simp
    have hmg : (andChain n 0 start ((List.range n).map (fun j => litIdx n i j))).1.length = n - 1 := by
      rw [andChain_length, hlits]
    have hmgne : (List.range n).map (fun j => litIdx n i j) ≠ [] := by
      intro h; rw [h] at hlits; simp at hlits; omega
    have hv'len : start + (n - 1) =
        (layerVals x v (andChain n 0 start ((List.range n).map (fun j => litIdx n i j))).1).length := by
      rw [layerVals_length, andChain_length]
      have hlen2 : ((List.range n).map (fun j => litIdx n i j)).length = n := by simp
      rw [hlen2]
      omega
    obtain ⟨a, b, c, d⟩ := ih _ (start + (n - 1)) hv'len.symm (by omega)
    simp only [buildRows, hmg]
    refine ⟨by rw [a, List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
      by simp only [List.length_cons]; rw [b], ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [andChain_snd _ (by rw [hlits]; exact hn), hlits, Nat.zero_mul, Nat.add_zero]
        omega
      | succ k =>
        simp only [List.getD_cons_succ]
        rw [c k (by simpa using hk), Nat.add_mul, Nat.one_mul]
        omega
    · intro k hk
      cases k with
      | zero =>
        have hlt : start + (n - 2) <
            (layerVals x v (andChain n 0 start ((List.range n).map (fun j => litIdx n i j))).1).length := by
          rw [← hv'len]; omega
        rw [layerVals_append,
          show start + 0 * (n - 1) + (n - 2) = start + (n - 2) from by omega,
          layerVals_getD_lt x (layerVals x v (andChain n 0 start ((List.range n).map
            (fun j => litIdx n i j))).1)
            (buildRows n 0 (start + (n - 1)) rest).1 (start + (n - 2)) hlt,
          List.getD_cons_zero]
        exact andChain_minterm x v i (by omega) hs.symm (by omega)
      | succ k =>
        rw [layerVals_append,
          show start + (k + 1) * (n - 1) + (n - 2)
            = start + (n - 1) + k * (n - 1) + (n - 2) from by
            rw [Nat.add_mul, Nat.one_mul]; omega,
          List.getD_cons_succ, d k (by simpa using hk)]
        apply mintermOf_congr
        intro j hj
        exact layerVals_getD_lt x v (andChain n 0 start ((List.range n).map
          (fun j => litIdx n i j))).1 j (by rw [hs]; omega)

/-! ## §5 主定理 -/

theorem ext_getD {a b : List Bool} (h : a.length = b.length)
    (h' : ∀ j, j < a.length → a.getD j false = b.getD j false) : a = b := by
  apply List.ext_getElem h
  intro j h1 h2
  rw [← getD_eq_getElem a h1, ← getD_eq_getElem b h2]
  exact h' j h1

/-- 全 false 分支的尾巴：`base ++ [恒真, 否定]` 的最后一位是 `false`。 -/
theorem layer_allfalse_tail (n : Nat) (x : List Bool) :
    (layerVals x (baseVals x n)
      [(Gate.modG 2 (by decide) ([] : List Nat) : Gate n 0),
       (Gate.notG (2 * n) : Gate n 0)]).getLastD false = false := by
  have hv := baseVals_length x n
  have h1 : Gate.eval x (baseVals x n) (Gate.modG 2 (by decide) ([] : List Nat) : Gate n 0) = true := by
    simp [Gate.eval, Gate.bit]
  have hgd : (baseVals x n ++ [true]).getD (2 * n) false = true := by
    rw [show (baseVals x n ++ [true]).getD (2 * n) false = [true].getD 0 false from by
      rw [← hv]; exact getD_append_right _ _ 0]
    rfl
  have h2 : Gate.eval x (baseVals x n ++ [true]) (Gate.notG (2 * n) : Gate n 0) = false := by
    simp only [Gate.eval, Gate.bit, hgd]
    rfl
  have hstep : layerVals x (baseVals x n)
      [(Gate.modG 2 (by decide) ([] : List Nat) : Gate n 0), (Gate.notG (2 * n) : Gate n 0)]
      = baseVals x n ++ [true, false] := by
    simp only [layerVals, List.foldl_cons, List.foldl_nil]
    rw [h1, h2]
    simp
  rw [hstep, getLastD_eq_getD,
    show (baseVals x n ++ [true, false]).length - 1 = (baseVals x n).length + 1 from by simp,
    getD_append_right]
  rfl

theorem layer_allfalse (n : Nat) (x : List Bool) :
    (layerVals x [] ((inputGates n 0 ++ negGates n 0)
      ++ [(Gate.modG 2 (by decide) ([] : List Nat) : Gate n 0), (Gate.notG (2 * n) : Gate n 0)])).getLastD false
      = false := by
  have hv := baseVals_length x n
  have h1 : Gate.eval x (baseVals x n) (Gate.modG 2 (by decide) ([] : List Nat) : Gate n 0) = true := by
    simp [Gate.eval, Gate.bit]
  have hgd : (baseVals x n ++ [true]).getD (2 * n) false = true := by
    rw [show (baseVals x n ++ [true]).getD (2 * n) false = [true].getD 0 false from by
      rw [← hv]; exact getD_append_right _ _ 0]
    rfl
  have h2 : Gate.eval x (baseVals x n ++ [true]) (Gate.notG (2 * n) : Gate n 0) = false := by
    simp only [Gate.eval, Gate.bit, hgd]
    rfl
  rw [layerVals_append, show layerVals x [] (inputGates n 0 ++ negGates n 0) = baseVals x n from rfl]
  have hstep : layerVals x (baseVals x n)
      [(Gate.modG 2 (by decide) ([] : List Nat) : Gate n 0), (Gate.notG (2 * n) : Gate n 0)]
      = baseVals x n ++ [true, false] := by
    simp only [layerVals, List.foldl_cons, List.foldl_nil]
    rw [h1, h2]
    simp
  rw [hstep, getLastD_eq_getD,
    show (baseVals x n ++ [true, false]).length - 1 = (baseVals x n).length + 1 from by simp,
    getD_append_right]
  rfl

theorem idx_lt_len {start k len n : Nat} (hk : k < len) (hn : 2 ≤ n) :
    start + k * (n - 1) + (n - 2) < start + len * (n - 1) := by
  have h1 : k ≤ len - 1 := by omega
  have h2 := Nat.mul_le_mul_right (n - 1) h1
  have h3 : 1 ≤ n - 1 := by omega
  have hlen : len = (len - 1) + 1 := by omega
  rw [hlen, Nat.add_mul, Nat.one_mul]
  omega

/-- 或链：最后一位 = 各 minterm 的 `any`。 -/
theorem orChain_last {n : Nat} (x v1 : List Bool) (outs : List Nat) (nf start : Nat)
    (hnf : nf = v1.length) (hstartlen : start + outs.length * (n - 1) = v1.length)
    (hne : outs ≠ [])
    (hidx : ∀ k, k < outs.length → outs.getD k 0 = start + k * (n - 1) + (n - 2))
    (hn : 2 ≤ n) :
    (layerVals x v1 (orChain n 0 nf outs).1).getLastD false
      = (outs.map (fun o => v1.getD o false)).any id := by
  cases outs with
  | nil => exact absurd rfl hne
  | cons o0 rest =>
    cases rest with
    | nil =>
      have ho0 : o0 = v1.length - 1 := by
        have h := hidx 0 (by simp)
        simp only [List.getD_cons_zero, Nat.zero_mul, Nat.add_zero] at h
        have hs : start + (n - 1) = v1.length := by simpa using hstartlen
        rw [h, ← hs]
        omega
      rw [show (orChain n 0 nf [o0]).1 = [] from rfl, show layerVals x v1 [] = v1 from rfl,
        getLastD_eq_getD, show v1.length - 1 = o0 from ho0.symm]
      simp

    | cons o1 rest2 =>
      rw [getLastD_eq_getD]
      have hlen : (layerVals x v1 (orChain n 0 nf (o0 :: o1 :: rest2)).1).length
          = v1.length + (o0 :: o1 :: rest2).length - 1 := by
        rw [layerVals_length, orChain_length]; simp
      have hls : ∀ l ∈ (o0 :: o1 :: rest2), l < v1.length := by
        intro l hl
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
        calc (o0 :: o1 :: rest2)[k]'hk
            = (o0 :: o1 :: rest2).getD k 0 := (getD_nat_eq_getElem _ hk).symm
          _ = start + k * (n - 1) + (n - 2) := hidx k (by simpa using hk)
          _ < v1.length := by rw [← hstartlen]; exact idx_lt_len hk hn
      have hlen2 : 2 ≤ (o0 :: o1 :: rest2).length := by
        simp only [List.length_cons]; omega
      rw [show (layerVals x v1 (orChain n 0 nf (o0 :: o1 :: rest2)).1).length - 1
          = nf + ((o0 :: o1 :: rest2).length - 1 - 1) from by
        rw [hlen, hnf]; omega,
        orChain_vals (n := n) x v1 (o0 :: o1 :: rest2) nf hnf hls
          ((o0 :: o1 :: rest2).length - 1 - 1) (by omega),
        show (o0 :: o1 :: rest2).take ((o0 :: o1 :: rest2).length - 1 - 1 + 2)
            = (o0 :: o1 :: rest2) from by
          rw [show (o0 :: o1 :: rest2).length - 1 - 1 + 2 = (o0 :: o1 :: rest2).length from by
            omega, List.take_length]]


theorem range_map_getD (f : Nat → Bool) {n j : Nat} (hj : j < n) :
    ((List.range n).map f).getD j false = f j := by
  rw [getD_eq_getElem _ (by simpa using hj), List.getElem_map, List.getElem_range]

/-- minterm 为真 ⟺ 输入就是第 `k` 个赋值。 -/
theorem minterm_iff {n : Nat} {x : List Bool} (hx : x.length = n) {k : Nat} :
    mintermOf (baseVals x n) n k = true ↔ bitsOf n k = x := by
  constructor
  · intro h
    have hb : ∀ j, j < n → (bitsOf n k).getD j false = x.getD j false := by
      intro j hj
      have hall : ∀ b ∈ (List.range n).map (fun j => (baseVals x n).getD (litIdx n k j) false),
          b = true := by
        have h' := List.all_eq_true.mp h
        simpa using h'
      have h2 : (baseVals x n).getD (litIdx n k j) false = true :=
        hall _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      rw [baseVals_lit x n k j hj] at h2
      exact beq_iff_eq.mp h2
    apply ext_getD
    · rw [bitsOf_length, hx]
    · intro j hj
      rw [bitsOf_length] at hj
      exact hb j hj
  · intro h
    rw [mintermOf, List.all_eq_true]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    rw [baseVals_lit x n k j (List.mem_range.mp hj), h]
    simp

/-- 单层电路的取值：`LHS = any (minterm)`。 -/
theorem eval_layer (n : Nat) (hn : 2 ≤ n) (x : List Bool) (table : List Bool) :
    (layerVals x [] (lookupGates n table)).getLastD false
      = (((List.range (2 ^ n)).filter (fun k => table.getD k false)).map
          (fun k => mintermOf (baseVals x n) n k)).any id := by
  have hn0 : n ≠ 0 := by omega
  have hv : (baseVals x n).length = 2 * n := baseVals_length x n
  rw [lookupGates, if_neg hn0]
  dsimp only
  set trues := (List.range (2 ^ n)).filter (fun i => table.getD i false) with htrues
  obtain ⟨ha0, hb0, hc0, hd0⟩ :=
    buildRows_spec n hn x trues (baseVals x n) (2 * n) hv (by omega)
  set rows := (buildRows n 0 (2 * n) trues).1 with hrows
  set nf := (buildRows n 0 (2 * n) trues).2.1 with hnf
  set outs := (buildRows n 0 (2 * n) trues).2.2 with houts
  have ha : nf = 2 * n + trues.length * (n - 1) := hnf.trans ha0
  have hb : outs.length = trues.length := by rw [houts, hb0]
  by_cases hne : outs = []
  · rw [if_pos hne, layerVals_append,
      show layerVals x [] (inputGates n 0 ++ negGates n 0) = baseVals x n from rfl,
      layer_allfalse_tail]
    have htr : trues = [] := by rw [hne] at hb; simpa using hb.symm
    rw [htr]
    rfl
  · set v1 := layerVals x (baseVals x n) rows with hv1
    have hrowslen : rows.length = trues.length * (n - 1) := by
      rw [hrows]; exact buildRows_length n 0 trues (2 * n)
    have hv1len : v1.length = nf := by
      rw [hv1, layerVals_length, hv, hrowslen]
      exact ha.symm
    have hidx : ∀ k, k < outs.length → outs.getD k 0 = 2 * n + k * (n - 1) + (n - 2) := by
      intro k hk
      rw [houts, hc0 k (by rw [← hb]; exact hk)]
    have hstartlen : 2 * n + outs.length * (n - 1) = v1.length := by
      rw [hb]
      exact ha.symm.trans hv1len.symm
    have hmap : outs.map (fun o => v1.getD o false)
        = trues.map (fun k => mintermOf (baseVals x n) n k) := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_map, hb]
      · intro k h1 h2
        rw [List.getElem_map, List.getElem_map]
        have h1' : k < outs.length := by simpa using h1
        have hk : k < trues.length := by rw [← hb]; exact h1'
        have hd : v1.getD (2 * n + k * (n - 1) + (n - 2)) false
            = mintermOf (baseVals x n) n (trues.getD k 0) := by
          rw [hv1, hrows]; exact hd0 k hk
        rw [← getD_nat_eq_getElem outs h1', hidx k h1', hd, ← getD_nat_eq_getElem trues hk]
    rw [if_neg hne, layerVals_append, layerVals_append,
      show layerVals x [] (inputGates n 0 ++ negGates n 0) = baseVals x n from rfl, ← hv1,
      orChain_last x v1 outs nf (2 * n) hv1len.symm hstartlen hne hidx hn, hmap]


/-- `any minterm` = `table[i]`（输入正是第 `i` 个赋值时）。 -/
theorem any_minterm {n : Nat} {x : List Bool} (hx : x.length = n)
    (table : List Bool) (i : Nat) (hi : i < 2 ^ n) (hxi : x = bitsOf n i) :
    (((List.range (2 ^ n)).filter (fun k => table.getD k false)).map
        (fun k => mintermOf (baseVals x n) n k)).any id = table.getD i false := by
  by_cases hti : table.getD i false = true
  · rw [hti, List.any_eq_true]
    exact ⟨mintermOf (baseVals x n) n i,
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, hti⟩, rfl⟩,
      (minterm_iff hx).mpr hxi.symm⟩
  · have hti' : table.getD i false = false := by rw [Bool.not_eq_true] at hti; exact hti
    rw [hti', List.any_eq_false]
    intro b hb hbt
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
    have hkir : k < 2 ^ n := List.mem_range.mp hk1
    have hcm : mintermOf (baseVals x n) n k = true := by simpa using hbt
    have hbeq : bitsOf n k = x := (minterm_iff hx).mp hcm
    have hki : k = i := by
      have h1 : ofBits (bitsOf n k) = ofBits (bitsOf n i) := by rw [hbeq, hxi]
      rwa [ofBits_bitsOf hkir, ofBits_bitsOf hi] at h1
    subst hki
    rw [hti'] at hk2
    exact absurd hk2 (by simp)

/-- **`n ≥ 2` 的查表正确性**。 -/
theorem lookup_correct_ge2 (n : Nat) (hn : 2 ≤ n) (table : List Bool)
    (hlen : table.length = 2 ^ n) :
    truthTable (circuit_of_truthTable n table) = table := by
  apply ext_getD
  · rw [ACC0Concrete.truthTable_length, hlen]
  · intro j hj
    have hj2 : j < 2 ^ n := by rw [ACC0Concrete.truthTable_length] at hj; exact hj
    rw [ACC0Concrete.truthTable_getD _ hj2, eval_of_truthTable, eval_layer n hn (bitsOf n j) table,
      any_minterm (bitsOf_length n j) table j hj2 rfl]

/-- **`n = 0`**：表长 1，常数电路。 -/
theorem lookup_correct_zero (table : List Bool) (hlen : table.length = 2 ^ 0) :
    truthTable (circuit_of_truthTable 0 table) = table := by
  have h1 : table.length = 1 := by simpa using hlen
  obtain ⟨b, rfl⟩ : ∃ b : Bool, table = [b] := by
    cases table with
    | nil => simp at h1
    | cons b rest =>
      cases rest with
      | nil => exact ⟨b, rfl⟩
      | cons c cs => simp at h1
  cases b <;> decide

/-- **`n = 1` 是反例**（`andChain`/`orChain` 对单元素返回空，末门退化成 `notG 0`）。 -/
theorem lookup_correct_counterexample :
    truthTable (circuit_of_truthTable 1 [false, true]) ≠ [false, true] := by decide

/-- **主定理**（`n ≠ 1` 版本；全称版本因 `n = 1` 为假）。 -/
theorem lookup_correct_ne_one (n : Nat) (hn : n ≠ 1) (table : List Bool)
    (hlen : table.length = 2 ^ n) :
    truthTable (circuit_of_truthTable n table) = table := by
  rcases Nat.lt_or_ge n 1 with h | h
  · have h0 : n = 0 := by omega
    subst h0
    exact lookup_correct_zero table hlen
  · exact lookup_correct_ge2 n (by omega) table hlen

/-! ## §7 实测（`#eval`，n = 0/1/2/3） -/

#eval truthTable (circuit_of_truthTable 0 [true])
#eval truthTable (circuit_of_truthTable 0 [false])
#eval truthTable (circuit_of_truthTable 1 [false, true])
#eval truthTable (circuit_of_truthTable 2 [true, false, true, false])
#eval truthTable (circuit_of_truthTable 3 [true, false, true, true, false, false, true, false])

end LookupCorrect
end PvsNP
