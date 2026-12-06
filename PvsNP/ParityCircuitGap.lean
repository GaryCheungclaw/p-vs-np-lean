/-
  PvsNP/ParityCircuitGap.lean — 「DNF size 下界 ≠ 电路门数下界」

  `ParityDnfLower.parity_size_lower` 给出：逐点等于 `parityN n` 的 DNF `d`
  必有字面量数 `size d ≥ 2^(n-1)`（指数）。**但这推不出电路门数也要这么大**：
  本文件构造 `parityCircuit n`，只用常数个逻辑门（`gateCount = 2`）就算出
  `parityN n`（n ≥ 3 时 `2 ≤ n-1`）。主定理 `parity_dnf_not_circuit` 把
  「电路侧 gateCount ≤ n-1」与「DNF 侧 2^(n-1) ≤ size d」并列在同一个 PARITY
  函数上，显式暴露指数级鸿沟——所以拿 DNF 的 size 下界去断言电路下界是错的。

  构造：仓库 `Gate` 无 XOR 门；AND/OR/NOT 搭 XOR 链要 5(n-1) 个门，但
  `Gate.mod k args`（args 里 true 个数 ≡ 0 mod k）本身是奇偶累加器：
  `mod 2 [0..n-1]` 给偶校验，再接一个 `not` 翻成奇校验 = `parityN n`。
  于是“XOR 链”被压成 `mod 2` + `not` 两个逻辑门（`inp` 是导线不计门）。
  按实际实现 `gateCount (parityCircuit n) = 2`，比 `n-1` 更强。

  零 sorry / 零 admit / 零新增 axiom / 不用 native_decide。
-/
import Mathlib
import PvsNP.ParityDnfLower
import PvsNP.CircuitDnfBridge

namespace PvsNP.ParityCircuitGap
open PvsNP.Dnf
open PvsNP.ACC0Syntax
open PvsNP.CircuitDnfBridge

/-! ## §1 门数：输入读数是导线，逻辑门才计数 -/

def gateCount (C : Circuit) : ℕ :=
  (C.nodes.map (fun nd =>
    match nd.gate with
    | Gate.inp _ => 0
    | _ => 1)).sum

theorem sum_map_zero (l : List ℕ) : (l.map (fun _ => 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih => simp

def numTrue : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + numTrue bs

theorem numTrue_eq_sum (l : List Bool) :
    numTrue l = (l.map (fun b => if b then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp only [numTrue, List.map_cons, List.sum_cons, ih]

theorem one_add_mod_two_one (c : ℕ) : (1 + c) % 2 = 1 ↔ c % 2 = 0 := by
  have h : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
  have key : (1 + c) % 2 = (1 + c % 2) % 2 := by rw [Nat.add_mod]
  rw [key]
  rcases h with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

theorem decide_congr_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · have hq : ¬ q := fun x => hp (h.mpr x)
    simp [hp, hq]

theorem not_decide_one (c : ℕ) : (!(decide (c % 2 = 1))) = decide (c % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · rw [h]; rfl
  · rw [h]; rfl

theorem not_decide_zero (c : ℕ) : (!(decide (c % 2 = 0))) = decide (c % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · rw [h]; rfl
  · rw [h]; rfl

theorem bxor_true (b : Bool) : bxor true b = !b := by cases b <;> rfl

/-! ## §4 `xorAll` = 「true 个数为奇」 -/

theorem xorAll_eq (l : List Bool) : xorAll l = decide (numTrue l % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      rw [xorAll_cons, ih, numTrue]
      cases b with
      | false => simp [bxor]
      | true =>
          have hif : (if (true = true) then (1 : ℕ) else 0) = 1 := by simp
          rw [hif, bxor_true]
          rw [show decide ((1 + numTrue bs) % 2 = 1) = decide (numTrue bs % 2 = 0) from
                decide_congr_iff (one_add_mod_two_one (numTrue bs))]
          exact not_decide_one (numTrue bs)

/-! ## §5 构造 PARITY 的常数门电路 -/

def parityCircuit (n : ℕ) : Circuit where
  nodes := (List.range n).map (fun i => (⟨Gate.inp i, 0⟩ : Node))
            ++ [⟨Gate.mod 2 (List.range n), 0⟩,
                ⟨Gate.not n, 0⟩]
  fanin := n + 1
  depth := 1

theorem gateCount_parityCircuit (n : ℕ) : gateCount (parityCircuit n) = 2 := by
  have hmap : ((List.range n).map (fun i => (⟨Gate.inp i, 0⟩ : Node))).map
        (fun nd => match nd.gate with | Gate.inp _ => 0 | _ => 1)
      = (List.range n).map (fun _ => 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    rfl
  unfold gateCount parityCircuit
  rw [List.map_append, hmap, List.sum_append, sum_map_zero]
  simp

/-! ## §6 求值：先折叠输入，再 `mod`，再 `not` -/

theorem fold_inputs (x : ℕ → Bool) (l : List ℕ) (init : List Bool) :
    (l.map (fun i => (⟨Gate.inp i, 0⟩ : Node))).foldl (stepN x) init
      = init ++ l.map x := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [show stepN x init (⟨Gate.inp a, 0⟩ : Node) = init ++ [x a] from by
            simp [stepN, gateEval]]
      rw [ih (init ++ [x a]), List.append_assoc]
      simp

theorem valsN_parityCircuit (n : ℕ) (x : ℕ → Bool) :
    valsN (parityCircuit n) x
      = (List.range n).map x
        ++ [gateEval x ((List.range n).map x) (Gate.mod 2 (List.range n)),
            gateEval x ((List.range n).map x
              ++ [gateEval x ((List.range n).map x) (Gate.mod 2 (List.range n))])
              (Gate.not n)] := by
  unfold valsN parityCircuit
  rw [List.foldl_append, fold_inputs]
  simp only [List.nil_append, List.foldl_cons, List.foldl_nil, stepN]
  rw [List.append_assoc]
  rfl

theorem map_getD_range (n i : ℕ) (x : ℕ → Bool) (h : i < n) :
    ((List.range n).map x).getD i false = x i := by
  have hlen : i < ((List.range n).map x).length := by simpa using h
  have hgd : ((List.range n).map x).getD i false = ((List.range n).map x)[i] :=
    List.getD_eq_getElem ((List.range n).map x) false hlen
  rw [hgd, List.getElem_map]
  congr 1
  exact List.getElem_range (by simpa using h)

/-! ### 门求值的 `rfl` 展开引理（避开 `unfold` 不归约的坑） -/

theorem gateEval_not_form (x : ℕ → Bool) (vs : List Bool) (a : ℕ) :
    gateEval x vs (Gate.not a) = !(vs.getD a false) := rfl

theorem gateEval_mod_form (x : ℕ → Bool) (vs : List Bool) (k : ℕ) (args : List ℕ) :
    gateEval x vs (Gate.mod k args) =
      decide ((args.map (fun i => if vs.getD i false then 1 else 0)).foldr (· + ·) 0 % k = 0) :=
  rfl

theorem getD_app_right {α : Type} (a b : List α) (d : α) (i : ℕ)
    (h : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d :=
  List.getD_append_right a b d i h

theorem gateEval_mod (n : ℕ) (x : ℕ → Bool) :
    gateEval x ((List.range n).map x) (Gate.mod 2 (List.range n))
      = decide (numTrue ((List.range n).map x) % 2 = 0) := by
  rw [gateEval_mod_form]
  have hmap : (List.range n).map
        (fun i => if ((List.range n).map x).getD i false then 1 else 0)
      = (List.range n).map (fun i => if x i then 1 else 0) := by
    apply List.map_congr_left
    intro i hi
    rw [map_getD_range n i x (List.mem_range.mp hi)]
  have key : ((List.range n).map
        (fun i => if ((List.range n).map x).getD i false then 1 else 0)).foldr (· + ·) 0
      = numTrue ((List.range n).map x) := by
    rw [hmap, ← List.sum_eq_foldr, numTrue_eq_sum, List.map_map]
    rfl
  rw [key]

theorem notGate_eq (n : ℕ) (x : ℕ → Bool) :
    gateEval x ((List.range n).map x
        ++ [gateEval x ((List.range n).map x) (Gate.mod 2 (List.range n))])
        (Gate.not n)
      = parityN n x := by
  have hlen : ((List.range n).map x).length = n := by simp
  have hinner : ((List.range n).map x
        ++ [gateEval x ((List.range n).map x) (Gate.mod 2 (List.range n))]).getD n false
      = gateEval x ((List.range n).map x) (Gate.mod 2 (List.range n)) := by
    rw [getD_app_right _ _ _ _ (by simp [hlen])]
    rw [show n - ((List.range n).map x).length = 0 from by rw [hlen, Nat.sub_self]]
    rfl
  rw [gateEval_not_form, hinner, gateEval_mod, not_decide_zero]
  unfold parityN
  rw [xorAll_eq]

theorem circuitEval_parityCircuit (n : ℕ) (x : ℕ → Bool) :
    circuitEval (parityCircuit n) x = parityN n x := by
  rw [circuitEval, valsN_parityCircuit]
  have hsize : (parityCircuit n).size = n + 2 := by
    simp [Circuit.size, parityCircuit]
  rw [hsize, show n + 2 - 1 = n + 1 from rfl]
  rw [getD_app_right _ _ _ _ (by rw [List.length_map, List.length_range]; omega)]
  rw [show n + 1 - ((List.range n).map x).length = 1 from by
        rw [List.length_map, List.length_range]; omega]
  rw [List.getD_cons_succ, List.getD_cons_zero]
  exact notGate_eq n x

/-! ## §7 主定理：DNF size 下界推不出电路门数下界 -/

/-- 同一函数 `parityN n` 上：存在 `gateCount ≤ n-1` 的电路；同时任何 DNF
    `d` 若算出 `parityN n` 则 `2^(n-1) ≤ size d`。——DNF 的 size 下界不能
    推出电路门数下界。 -/
theorem parity_dnf_not_circuit {n : ℕ} (hn : 3 ≤ n) :
    (∃ C : Circuit, gateCount C ≤ n - 1 ∧ (∀ x : ℕ → Bool, circuitEval C x = parityN n x))
    ∧ (∀ d : DNF, (∀ x : ℕ → Bool, dnfEval x d = parityN n x) → 2 ^ (n - 1) ≤ size d) := by
  refine ⟨⟨parityCircuit n, ?_, circuitEval_parityCircuit n⟩, ?_⟩
  · rw [gateCount_parityCircuit]; omega
  · intro d hd
    exact PvsNP.ParityDnfLower.parity_size_lower (by omega) hd

/-! ## §8 n = 2 / 3 机检 + 门数 vs DNF 项数读数 -/

def circuitComputesParity (n : ℕ) (C : Circuit) : Bool :=
  (List.range (2 ^ n)).all (fun k =>
    circuitEval C (PvsNP.ParityDnfLower.bits n k)
      == parityN n (PvsNP.ParityDnfLower.bits n k))

theorem circuitComputesParity_parityCircuit (n : ℕ) :
    circuitComputesParity n (parityCircuit n) = true := by
  unfold circuitComputesParity
  rw [List.all_eq_true]
  intro k _
  rw [circuitEval_parityCircuit]
  cases parityN n (PvsNP.ParityDnfLower.bits n k) <;> rfl

-- 电路逐点等于 PARITY：n = 2、n = 3
example : circuitComputesParity 2 (parityCircuit 2) = true :=
  circuitComputesParity_parityCircuit 2
example : circuitComputesParity 3 (parityCircuit 3) = true :=
  circuitComputesParity_parityCircuit 3

-- 门数读数：与 n 无关，恒为 2
example : gateCount (parityCircuit 2) = 2 := gateCount_parityCircuit 2
example : gateCount (parityCircuit 3) = 2 := gateCount_parityCircuit 3

-- DNF 侧：项数恰为 2^(n-1)，与「门数 = 2」形成对照
example : (PvsNP.ParityDnfLower.parityDNF 2).length = 2 := by decide
example : (PvsNP.ParityDnfLower.parityDNF 3).length = 4 := by decide

-- #eval：门数 vs DNF 项数 vs DNF 字面量数
#eval gateCount (parityCircuit 2)                    -- 2
#eval gateCount (parityCircuit 3)                    -- 2
#eval (PvsNP.ParityDnfLower.parityDNF 2).length      -- 2
#eval (PvsNP.ParityDnfLower.parityDNF 3).length      -- 4
#eval size (PvsNP.ParityDnfLower.parityDNF 3)        -- 12 = 4 项 × 3 字面量

end PvsNP.ParityCircuitGap
