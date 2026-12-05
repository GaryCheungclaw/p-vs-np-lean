/-
  PvsNP/CircuitDnfBridge.lean — AR1: 电路 ↔ DNF 的具体桥
  `ACC0Syntax` 的 `Circuit`（输入 `List Bool`）与 `Dnf` 的 `Term`/`DNF`（输入
  `ℕ → Bool`）之间的**可执行翻译**：`andDNF` 做分配律展开、`++` 做拼接；`toDNF`
  逐节点翻译（每节点维护「值」与「非值」两份 DNF，即 De Morgan，故 NOT 不必只
  打叶子），门集含 MOD 时返回 none；`toDNF_correct` 给出 `dnfEval x d =
  circuitEval C x`（无额外前提：越界引用两侧都取 false，故不需要 WellFormed）；
  `circuit_parity_implies_wide` 把「奇偶性没有窄项」接到电路侧；`xorCircuit` 是
  机器算出的非平凡实例（宽度 ≥ 2）。零 sorry/admit/新 axiom，不用 native_decide。
-/
import Mathlib
import PvsNP.ACC0Syntax
import PvsNP.Dnf

namespace PvsNP.CircuitDnfBridge
open PvsNP.Dnf
open PvsNP.ACC0Syntax

/-! ## §1 Bool / List 小工具 -/
theorem bool_and_or (a b c : Bool) : ((a && b) || (a && c)) = (a && (b || c)) :=
  by cases a <;> cases b <;> cases c <;> rfl
theorem bool_or_and (a b c : Bool) : ((a && c) || (b && c)) = ((a || b) && c) :=
  by cases a <;> cases b <;> cases c <;> rfl
theorem bool_not_and (a b : Bool) : (!(a && b)) = ((!a) || (!b)) :=
  by cases a <;> cases b <;> rfl
theorem bool_not_or (a b : Bool) : (!(a || b)) = ((!a) && (!b)) :=
  by cases a <;> cases b <;> rfl
theorem bool_not_not (b : Bool) : (!(!b)) = b := by cases b <;> rfl

/-- 显式异或（避免 `!=` 与 `=` 同优先级带来的解析歧义）。 -/
def bxor (a b : Bool) : Bool := a != b

theorem bxor_false (b : Bool) : bxor false b = b := by cases b <;> rfl
theorem bxor_not_l (a b : Bool) : bxor (!a) b = (!(bxor a b)) := by cases a <;> cases b <;> rfl
theorem bxor_not_r (a b : Bool) : bxor a (!b) = (!(bxor a b)) := by cases a <;> cases b <;> rfl
theorem bxor_assoc (a b c : Bool) : bxor (bxor a b) c = bxor a (bxor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## §2 DNF 的合取 / 析取 -/
def andTerm (t : Term) : DNF → DNF
  | [] => []
  | s :: ss => (t ++ s) :: andTerm t ss

theorem andTerm_nil (t : Term) : andTerm t [] = [] := rfl
theorem andTerm_cons (t s : Term) (ss : DNF) :
    andTerm t (s :: ss) = (t ++ s) :: andTerm t ss := rfl

def andDNF : DNF → DNF → DNF
  | [], _ => []
  | t :: ts, d => andTerm t d ++ andDNF ts d

theorem andDNF_nil (d : DNF) : andDNF [] d = [] := rfl
theorem andDNF_cons (t : Term) (ts d : DNF) :
    andDNF (t :: ts) d = andTerm t d ++ andDNF ts d := rfl

theorem dnfEval_append (x : ℕ → Bool) (a b : DNF) :
    dnfEval x (a ++ b) = (dnfEval x a || dnfEval x b) := List.any_append

theorem dnfEval_andTerm (x : ℕ → Bool) (t : Term) :
    ∀ d : DNF, dnfEval x (andTerm t d) = (termEval x t && dnfEval x d)
  | [] => by rw [andTerm_nil, dnfEval]; cases termEval x t <;> rfl
  | s :: ss => by
      rw [andTerm_cons, dnf_eval_cons, term_eval_append, dnfEval_andTerm x t ss, dnf_eval_cons]
      exact bool_and_or _ _ _

theorem dnfEval_andDNF (x : ℕ → Bool) :
    ∀ a b : DNF, dnfEval x (andDNF a b) = (dnfEval x a && dnfEval x b)
  | [], b => by simp [andDNF_nil, dnfEval]
  | t :: ts, b => by
      rw [andDNF_cons, dnfEval_append, dnfEval_andTerm, dnfEval_andDNF x ts b, dnf_eval_cons]
      exact bool_or_and _ _ _

/-! ## §3 门求值：`List Bool` 口径 → `ℕ → Bool` 口径 -/
def gateEval (x : ℕ → Bool) (vs : List Bool) : Gate → Bool
  | Gate.inp i => x i
  | Gate.const b => b
  | Gate.and a b => vs.getD a false && vs.getD b false
  | Gate.or a b => vs.getD a false || vs.getD b false
  | Gate.not a => !vs.getD a false
  | Gate.mod k args =>
      decide ((args.map (fun i => if vs.getD i false then 1 else 0)).foldr (· + ·) 0 % k = 0)

theorem gateEval_compat (xs vs : List Bool) (g : Gate) :
    gateEval (fun i => xs.getD i false) vs g = g.eval xs vs := by cases g <;> rfl

def stepN (x : ℕ → Bool) (vs : List Bool) (n : Node) : List Bool :=
  vs ++ [gateEval x vs n.gate]

def valsN (C : Circuit) (x : ℕ → Bool) : List Bool := C.nodes.foldl (stepN x) []

def circuitEval (C : Circuit) (x : ℕ → Bool) : Bool := (valsN C x).getD (C.size - 1) false

/-- **口径桥**：新求值函数在 `x.getD · false` 上等于仓库原 `Circuit.eval`。 -/
theorem circuitEval_compat (C : Circuit) (xs : List Bool) :
    circuitEval C (fun i => xs.getD i false) = C.eval xs := by
  have h : ∀ (ns : List Node) (init : List Bool),
      ns.foldl (stepN (fun i => xs.getD i false)) init = ns.foldl (Circuit.step xs) init := by
    intro ns
    induction ns with
    | nil => intro init; rfl
    | cons n ns ih =>
      intro init
      have hs : stepN (fun i => xs.getD i false) init n = Circuit.step xs init n := by
        simp [stepN, Circuit.step, gateEval_compat]
      rw [List.foldl_cons, List.foldl_cons, hs]
      exact ih _
  rw [circuitEval, valsN, h, Circuit.eval, vals_length]

/-! ## §4 翻译：每节点维护「值」与「非值」两份 DNF
非值表用 `es.getD i [[]]` 读取：越界时得 `[[]]`（恒真），即「false 的否」。 -/
def ConvSpec (x : ℕ → Bool) (ds es : List DNF) (vs : List Bool) : Prop :=
  ds.map (dnfEval x) = vs ∧ es.map (dnfEval x) = vs.map (fun b => !b)

theorem ConvSpec_nil (x : ℕ → Bool) : ConvSpec x [] [] [] := ⟨by simp, by simp⟩

theorem map_getD {α β : Type} (f : α → β) (d : α) (b : β) (hf : f d = b) :
    ∀ (l : List α) (m : List β), l.map f = m → ∀ i, f (l.getD i d) = m.getD i b
  | [], m, h, i => by subst h; simp [hf]
  | a :: as, m, h, 0 => by cases h; simp
  | a :: as, m, h, k + 1 => by cases h; simpa using map_getD f d b hf as (as.map f) rfl k

def convGateT (ds es : List DNF) : Gate → DNF × DNF
  | Gate.inp i => ([[Lit.pos i]], [[Lit.neg i]])
  | Gate.const true => ([[]], ([] : DNF))
  | Gate.const false => (([] : DNF), [[]])
  | Gate.and a b => (andDNF (ds.getD a []) (ds.getD b []), es.getD a [[]] ++ es.getD b [[]])
  | Gate.or a b => (ds.getD a [] ++ ds.getD b [], andDNF (es.getD a [[]]) (es.getD b [[]]))
  | Gate.not a => (es.getD a [[]], ds.getD a [])
  | Gate.mod _ _ => (([] : DNF), [[]])

def gateOK : Gate → Bool
  | Gate.mod _ _ => false
  | _ => true

theorem convGateT_spec {x : ℕ → Bool} {ds es : List DNF} {vs : List Bool}
    (hs : ConvSpec x ds es vs) (g : Gate) (hg : gateOK g = true) :
    dnfEval x (convGateT ds es g).1 = gateEval x vs g ∧
    dnfEval x (convGateT ds es g).2 = !(gateEval x vs g) := by
  obtain ⟨hpos, hneg⟩ := hs
  have hp : ∀ a, dnfEval x (ds.getD a []) = vs.getD a false :=
    fun a => map_getD (dnfEval x) [] false rfl ds vs hpos a
  have hn : ∀ a, dnfEval x (es.getD a [[]]) = !(vs.getD a false) := fun a =>
    (map_getD (dnfEval x) [[]] (!false) rfl es (vs.map (fun b => !b)) hneg a).trans
      (by simpa using List.getD_map (l := vs) (f := (fun b => !b)) (d := false) (n := a))
  cases g with
  | inp i => refine ⟨?_, ?_⟩ <;> simp [convGateT, gateEval, dnfEval, termEval, litEval]
  | const b => cases b <;> refine ⟨?_, ?_⟩ <;> simp [convGateT, gateEval, dnfEval, termEval]
  | and a b =>
      refine ⟨?_, ?_⟩
      · show dnfEval x (andDNF (ds.getD a []) (ds.getD b [])) = (vs.getD a false && vs.getD b false)
        rw [dnfEval_andDNF, hp a, hp b]; rfl
      · show dnfEval x (es.getD a [[]] ++ es.getD b [[]]) = (!(vs.getD a false && vs.getD b false))
        rw [dnfEval_append, hn a, hn b]; exact (bool_not_and _ _).symm
  | or a b =>
      refine ⟨?_, ?_⟩
      · show dnfEval x (ds.getD a [] ++ ds.getD b []) = (vs.getD a false || vs.getD b false)
        rw [dnfEval_append, hp a, hp b]; rfl
      · show dnfEval x (andDNF (es.getD a [[]]) (es.getD b [[]])) = (!(vs.getD a false || vs.getD b false))
        rw [dnfEval_andDNF, hn a, hn b]; exact (bool_not_or _ _).symm
  | not a =>
      refine ⟨?_, ?_⟩
      · show dnfEval x (es.getD a [[]]) = (!(vs.getD a false)); exact hn a
      · show dnfEval x (ds.getD a []) = (!(!(vs.getD a false))); rw [hp a]; exact (bool_not_not _).symm
  | mod k args => simp [gateOK] at hg

/-! ## §5 表级翻译与正确性 -/
def convNodes (ds es : List DNF) : List Node → List DNF × List DNF
  | [] => (ds, es)
  | n :: ns =>
      convNodes (ds ++ [(convGateT ds es n.gate).1]) (es ++ [(convGateT ds es n.gate).2]) ns

theorem ConvSpec_snoc {x : ℕ → Bool} {ds es : List DNF} {vs : List Bool}
    (h : ConvSpec x ds es vs) {p r : DNF} {w : Bool}
    (hp : dnfEval x p = w) (hr : dnfEval x r = !w) :
    ConvSpec x (ds ++ [p]) (es ++ [r]) (vs ++ [w]) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [List.map_append, h1, List.map_cons, List.map_nil, hp]
  · rw [List.map_append, h2, List.map_cons, List.map_nil, List.map_cons, List.map_nil, hr]

theorem convNodes_spec (x : ℕ → Bool) :
    ∀ (ns : List Node) (ds es : List DNF) (vs : List Bool),
      (∀ n ∈ ns, gateOK n.gate = true) → ConvSpec x ds es vs →
      ConvSpec x (convNodes ds es ns).1 (convNodes ds es ns).2 (ns.foldl (stepN x) vs) := by
  intro ns
  induction ns with
  | nil => intro ds es vs _ hs; simpa [convNodes, List.foldl] using hs
  | cons n ns ih =>
      intro ds es vs hOK hs
      have hn : gateOK n.gate = true := hOK n (List.mem_cons.2 (Or.inl rfl))
      have hrest : ∀ m ∈ ns, gateOK m.gate = true :=
        fun m hm => hOK m (List.mem_cons.2 (Or.inr hm))
      have hg := convGateT_spec hs n.gate hn
      have hstep : (n :: ns).foldl (stepN x) vs
          = ns.foldl (stepN x) (vs ++ [gateEval x vs n.gate]) := by rw [List.foldl_cons]; rfl
      rw [hstep]
      exact ih (ds ++ [(convGateT ds es n.gate).1]) (es ++ [(convGateT ds es n.gate).2])
               (vs ++ [gateEval x vs n.gate]) hrest (ConvSpec_snoc hs hg.1 hg.2)

/-- **主翻译**：门集不含 MOD 时给出 DNF，否则 none。 -/
def toDNF (C : Circuit) : Option DNF :=
  match C.nodes.all (fun n => gateOK n.gate) with
  | true => some ((convNodes [] [] C.nodes).1.getD (C.size - 1) [])
  | false => none

theorem toDNF_correct {C : Circuit} {d : DNF} (h : toDNF C = some d) (x : ℕ → Bool) :
    dnfEval x d = circuitEval C x := by
  have hOK : C.nodes.all (fun n => gateOK n.gate) = true := by
    cases hb : C.nodes.all (fun n => gateOK n.gate) with
    | true => rfl
    | false => simp [toDNF, hb] at h
  have hd : d = (convNodes [] [] C.nodes).1.getD (C.size - 1) [] := by
    simp [toDNF, hOK] at h; exact h.symm
  have hspec := convNodes_spec x C.nodes [] [] [] (List.all_eq_true.1 hOK) (ConvSpec_nil x)
  rw [hd]
  simpa [circuitEval, valsN] using
    map_getD (dnfEval x) [] false rfl _ _ hspec.1 (C.size - 1)

/-! ## §6 PARITY：DNF 算奇偶性 ⇒ 必有宽项 -/
def xorAll : List Bool → Bool
  | [] => false
  | b :: bs => bxor b (xorAll bs)

theorem xorAll_cons (b : Bool) (bs : List Bool) : xorAll (b :: bs) = bxor b (xorAll bs) := rfl

def flipAt (x : ℕ → Bool) (j : ℕ) : ℕ → Bool := fun i => if i = j then !x i else x i

def parityN (n : ℕ) (x : ℕ → Bool) : Bool := xorAll ((List.range n).map x)

theorem xorAll_append (l₁ l₂ : List Bool) :
    xorAll (l₁ ++ l₂) = bxor (xorAll l₁) (xorAll l₂) := by
  induction l₁ with
  | nil => simp [xorAll, bxor_false]
  | cons b bs ih => simp [xorAll, ih, bxor_assoc]

theorem map_flip_eq {l : List ℕ} {j : ℕ} (x : ℕ → Bool) (h : j ∉ l) :
    l.map (fun i => if i = j then !x i else x i) = l.map x := by
  apply List.map_congr_left
  intro i hi
  simp [show i ≠ j from fun he => h (he ▸ hi)]

theorem xorAll_flip {l : List ℕ} (hnd : l.Nodup) (x : ℕ → Bool) {j : ℕ} (hj : j ∈ l) :
    xorAll (l.map (fun i => if i = j then !x i else x i)) = !xorAll (l.map x) := by
  induction l with
  | nil => simp at hj
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ha, hnd'⟩ := hnd
      by_cases haj : a = j
      · subst haj
        rw [List.map_cons, map_flip_eq x (by simpa using ha), if_pos rfl,
            xorAll_cons, xorAll_cons]
        exact bxor_not_l (!x a) (xorAll (as.map x))
      · have hj' : j ∈ as := by
          rcases List.mem_cons.1 hj with h | h
          · exact absurd h.symm haj
          · exact h
        rw [List.map_cons, xorAll_cons, xorAll_cons, if_neg haj, ih hnd' hj']
        exact bxor_not_r (x a) (xorAll (as.map x))

theorem parityN_flip {n j : ℕ} (hj : j < n) (x : ℕ → Bool) :
    parityN n (flipAt x j) = !parityN n x := by
  show xorAll (List.map (fun i => if i = j then !x i else x i) (List.range n))
    = !xorAll (List.map x (List.range n))
  exact xorAll_flip List.nodup_range x (List.mem_range.2 hj)

theorem exists_var_not_mem {t : Term} {n : ℕ} (h : t.length < n) :
    ∃ j, j < n ∧ j ∉ termVars t := by
  by_contra hc
  push_neg at hc
  have hsub : Finset.range n ⊆ (termVars t).toFinset := fun j hj =>
    List.mem_toFinset.2 (hc j (Finset.mem_range.1 hj))
  have h2 : (termVars t).toFinset.card ≤ t.length := by
    simpa [termVars] using List.toFinset_card_le (termVars t)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  omega

/-- **§6 主定理**：`toDNF C = some d` 且 d 计算 PARITY n（n ≥ 1）⇒ d 有宽 ≥ n 的项。 -/
theorem circuit_parity_implies_wide {C : Circuit} {d : DNF} {n : ℕ}
    (hd : toDNF C = some d) (hn : 0 < n)
    (hpar : ∀ x : ℕ → Bool, circuitEval C x = parityN n x) :
    ∃ t ∈ d, n ≤ t.length := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x0, hx0⟩ : ∃ x0, parityN n x0 = true := by
    by_cases h : parityN n (fun _ => true) = true
    · exact ⟨fun _ => true, h⟩
    · have h' : parityN n (fun _ => true) = false := by
        cases hb : parityN n (fun _ => true) <;> simp_all
      exact ⟨flipAt (fun _ => true) 0, by rw [parityN_flip hn, h']; rfl⟩
  have hd0 : dnfEval x0 d = true := by rw [toDNF_correct hd x0, hpar x0, hx0]
  obtain ⟨t, ht, htt⟩ := List.any_eq_true.1 hd0
  obtain ⟨j, hjn, hj⟩ := exists_var_not_mem (hcon t ht)
  have hx1 : ∀ i, i ∈ termVars t → flipAt x0 j i = x0 i := by
    intro i hi
    have hne : i ≠ j := fun he => hj (he ▸ hi)
    simp [flipAt, hne]
  have htt1 : termEval (flipAt x0 j) t = true := by rw [termEval_congr hx1]; exact htt
  have hd1 : dnfEval (flipAt x0 j) d = true := List.any_eq_true.2 ⟨t, ht, htt1⟩
  have hp1 : parityN n (flipAt x0 j) = false := by rw [parityN_flip hjn x0, hx0]; rfl
  have hc1 : circuitEval C (flipAt x0 j) = false := by rw [hpar (flipAt x0 j), hp1]
  rw [← toDNF_correct hd (flipAt x0 j)] at hc1
  rw [hd1] at hc1
  simp at hc1

/-! ## §7 非平凡实例：XOR 电路 -/
def xorCircuit : Circuit where
  nodes :=
    [⟨Gate.inp 0, 0⟩, ⟨Gate.inp 1, 0⟩, ⟨Gate.not 0, 1⟩,
     ⟨Gate.not 1, 1⟩, ⟨Gate.and 0 3, 2⟩, ⟨Gate.and 2 1, 2⟩, ⟨Gate.or 4 5, 3⟩]
  fanin := 2
  depth := 4

def xorDNF : DNF := [[Lit.pos 0, Lit.neg 1], [Lit.neg 0, Lit.pos 1]]

/-- 翻译是**算出来**的（不是假设）：`decide` 直接验证。 -/
theorem toDNF_xorCircuit : toDNF xorCircuit = some xorDNF := by decide

theorem xorDNF_parity (x : ℕ → Bool) : dnfEval x xorDNF = parityN 2 x := by
  have hrange : List.range 2 = [0, 1] := by decide
  rw [parityN, hrange]
  cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [xorDNF, dnfEval, termEval, litEval, xorAll, bxor, h0, h1]

/-- 实例：真的从 §6 得到「有宽度 ≥ 2 的项」。 -/
theorem xor_width_instance : ∃ t ∈ xorDNF, 2 ≤ t.length :=
  circuit_parity_implies_wide (C := xorCircuit) (d := xorDNF) (n := 2)
    toDNF_xorCircuit (by norm_num)
    (fun x => by rw [← toDNF_correct toDNF_xorCircuit x, xorDNF_parity])

end PvsNP.CircuitDnfBridge
