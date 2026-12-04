import PvsNP.Ladner

/-!
# E1'-2 · Ladner 的机器层：口径缺陷、修正口径、真机器

## §1 `Ladner.PolyComputable` 的口径缺陷（可证伪，不是猜测）

`Ladner.PolyComputable` 把带字母表钉死成 `Bool`。于是 `blank : Bool`、`M.inp : Bool → Bool`，
两条**穷尽**情形：

* `M.inp` 单射 ⇒ 某个 `β` 满足 `M.inp β = M.blank` ⇒ `M.init [] = M.init [β]`；
* `M.inp` 不单射 ⇒ `M.inp false = M.inp true` ⇒ `M.init [false] = M.init [true]`。

两条都导致不同输入初始化成**同一个**格局 ⇒ 同一个 `run` ⇒ 同一个 `readout`。故

```
theorem not_polycomputable_of_inj_three (f)
    (h0 : f [] ≠ f [false]) (h1 : f [] ≠ f [true]) (h2 : f [false] ≠ f [true]) :
    ¬ PolyComputable f
```

即**凡在 `[]`、`[false]`、`[true]` 三点上单射的函数都不是 `PolyComputable`**。推论：

* `polycomputable_append_false`：`x ↦ x ++ 1^k`（`k ≥ 1`）不是；
* `polycomputable_pad_false`：`pad · m` 不是（任意 `m`）；
* `not_machineObligations`：**`Ladner.lean` §5 的 `MachineObligations` 是假命题**——
  它要求 `∀ m, PolyComputable (fun x => pad x m)`，第一支就被证伪。
  因此 `pad_reduces` / `padded_P_imp` / `ladner_of_step` 里以 `PolyComputable …` 为前提的那些
  定理全部**空真**；Ladner 路线要接着走，必须换口径（§3）。

## §2 三符号字母表上的真机器 `onesTM k`

`G3 = Fin 3`：`0` 空白、`1` = `false` 的编码、`2` = `true` 的编码（两个编码都 ≠ 空白，
所以「向右扫到空白」能真正找到输入的右端——这正是 `Bool` 口径做不到的）。

`onesTM k`（`k ≥ 1`）：扫到 `x` 的右端，再写 `k` 个墨。
真跑程 `onesTM_run`：`x.length + k + 1` 步后，带上正好是 `x` 的编码接 `k` 个墨（§2.3）。

## §3 修正口径 `PolyComputes` / `PolynomialComputable` 与第一个非平凡实例

* `PolyComputes M emb f p`：`M.inp = emb`、`emb` 避开空白、时钟 `p` 内**恰好**跑到
  出口格局 `endCfg (f x)`（出口 = 下一台机器的入口，故对复合封闭）；
* `PolynomialComputable f`：存在这样的 `(Q, Γ, M, emb, p)`，且 `emb` 单射；
* `ones_polycomputable`：`x ↦ x ++ 1^k` 的 `PolynomialComputable` 实例（时钟 `X + k + 1`）。
-/

namespace PvsNP
namespace LadnerMachines

open Polynomial
open PvsNP.Ladner

/-! ## §1 `PolyComputable` 的口径缺陷 -/

/-- 第一支：某个输入位映射到空白 ⇒ `init [] = init [β]`。 -/
theorem init_nil_eq_init_singleton {Q : Type} [DecidableEq Q] (M : TM Q Bool) {β : Bool}
    (h : M.inp β = M.blank) : M.init ([] : List Bool) = M.init [β] := by
  simp [TM.init, h]

/-- 第二支：`inp` 不单射 ⇒ `init [false] = init [true]`。 -/
theorem init_false_eq_init_true {Q : Type} [DecidableEq Q] (M : TM Q Bool)
    (h : M.inp false = M.inp true) : M.init [false] = M.init [true] := by
  simp [TM.init, h]

/-- 二值字母表上的穷尽二分：要么某个输入位是空白，要么 `inp` 在两个位上相同。 -/
theorem inp_dichotomy (f : Bool → Bool) (b : Bool) :
    (∃ β : Bool, f β = b) ∨ (f false = f true) := by
  by_cases h : ∃ β : Bool, f β = b
  · exact Or.inl h
  · right
    have h1 : f false ≠ b := fun hh => h ⟨false, hh⟩
    have h2 : f true ≠ b := fun hh => h ⟨true, hh⟩
    cases hf : f false <;> cases ht : f true <;> cases b <;> simp_all

/-- 初始化相同的两个输入，在各自时钟上的停机格局相同（停机格局是钉住的）。 -/
theorem run_eq_of_same_init_of_halted {Q : Type} [DecidableEq Q] (M : TM Q Bool)
    {x x' : List Bool} {t t' : ℕ} (h0 : M.init x = M.init x')
    (ht : M.haltsWithin x t) (ht' : M.haltsWithin x' t') :
    M.run t (M.init x) = M.run t' (M.init x') := by
  have hsame : M.run t' (M.init x) = M.run t' (M.init x') := congrArg (M.run t') h0
  have hsame' : M.run t (M.init x') = M.run t (M.init x) := congrArg (M.run t) h0.symm
  rcases Nat.le_total t t' with hle | hle
  · have hstab : M.run t' (M.init x) = M.run t (M.init x) := TM.run_stable M ht hle
    rw [← hsame, hstab]
  · have hstab : M.run t (M.init x') = M.run t' (M.init x') := TM.run_stable M ht' hle
    rw [← hsame', hstab]

/-- **口径缺陷（机器版）**：在 `[]`、`[false]`、`[true]` 上单射的函数不可能被
`Bool` 字母表的机器在时钟内算出。 -/
theorem not_computes_in_time {Q : Type} [DecidableEq Q] (M : TM Q Bool) (p : ℕ[X])
    (f : List Bool → List Bool) (h0 : f [] ≠ f [false]) (h1 : f [] ≠ f [true])
    (h2 : f [false] ≠ f [true]) : ¬ ComputesInTime M f p := by
  intro h
  have key : ∀ x x' : List Bool, M.init x = M.init x' → f x = f x' := by
    intro x x' hinit
    have hcfg := run_eq_of_same_init_of_halted M hinit (h x).1 (h x').1
    have hro : readout M (M.run (p.eval x.length) (M.init x))
        = readout M (M.run (p.eval x'.length) (M.init x')) := by rw [hcfg]
    rw [(h x).2, (h x').2] at hro
    exact hro
  rcases inp_dichotomy M.inp M.blank with ⟨β, hβ⟩ | hc
  · have hk := key [] [β] (init_nil_eq_init_singleton M hβ)
    cases β with
    | false => exact h0 hk
    | true => exact h1 hk
  · exact h2 (key [false] [true] (init_false_eq_init_true M hc))

/-- **口径缺陷**：在 `[]`、`[false]`、`[true]` 上单射的函数不是 `PolyComputable`。 -/
theorem not_polycomputable_of_inj_three (f : List Bool → List Bool)
    (h0 : f [] ≠ f [false]) (h1 : f [] ≠ f [true]) (h2 : f [false] ≠ f [true]) :
    ¬ PolyComputable f := by
  rintro ⟨Q, _hF, hD, M, p, h⟩
  exact @not_computes_in_time Q hD M p f h0 h1 h2 h

/-- `x ↦ x ++ 1^k`（`k ≥ 1`）在三条小输入上两两不同。 -/
theorem append_ones_three_ne (k : ℕ) (_hk : 1 ≤ k) :
    ((fun x : List Bool => x ++ List.replicate k true) [] ≠
        (fun x : List Bool => x ++ List.replicate k true) [false]) ∧
      ((fun x : List Bool => x ++ List.replicate k true) [] ≠
        (fun x : List Bool => x ++ List.replicate k true) [true]) ∧
      ((fun x : List Bool => x ++ List.replicate k true) [false] ≠
        (fun x : List Bool => x ++ List.replicate k true) [true]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hl := congrArg List.length h
    simp at hl
  · intro h
    have hl := congrArg List.length h
    simp at hl
  · intro h
    have := congrArg (List.head? ·) h
    simp at this

/-- `x ↦ x ++ 1^k`（`k ≥ 1`）不是 `PolyComputable`。 -/
theorem polycomputable_append_false (k : ℕ) (hk : 1 ≤ k) :
    ¬ PolyComputable (fun x : List Bool => x ++ List.replicate k true) := by
  obtain ⟨h0, h1, h2⟩ := append_ones_three_ne k hk
  exact not_polycomputable_of_inj_three _ h0 h1 h2

/-- `pad · m` 在三条小输入上两两不同。 -/
theorem pad_three_ne (m : ℕ) :
    (pad [] m ≠ pad [false] m) ∧ (pad [] m ≠ pad [true] m) ∧
      (pad [false] m ≠ pad [true] m) := by
  have hl : (pad [] m).length = 3 := by simp [pad, pair_eq, doubled]
  have hl2 : (pad [false] m).length = 4 + 2 ^ m := by
    simp [pad, pair_eq, doubled, List.length_replicate]
    ring
  have hl3 : (pad [true] m).length = 4 + 2 ^ m := by
    simp [pad, pair_eq, doubled, List.length_replicate]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh := congrArg List.length h
    rw [hl, hl2] at hh
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  · intro h
    have hh := congrArg List.length h
    rw [hl, hl3] at hh
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  · intro h
    have hh := congrArg (List.head? ·) h
    simp [pad, pair_eq, doubled] at hh

/-- **`pad · m` 不是 `PolyComputable`**（任意 `m`）。 -/
theorem polycomputable_pad_false (m : ℕ) :
    ¬ PolyComputable (fun x : List Bool => pad x m) := by
  obtain ⟨h0, h1, h2⟩ := pad_three_ne m
  exact not_polycomputable_of_inj_three _ h0 h1 h2

/-- **`Ladner.lean` §5 的 `MachineObligations` 是假命题。** -/
theorem not_machineObligations : ¬ MachineObligations := by
  intro h
  exact (polycomputable_pad_false 0) (h.1 0)

/-! ## §2 三符号字母表与 `onesTM` -/

/-- 工作字母表：`0` 空白，`1` = `false` 的编码，`2` = `true` 的编码。 -/
abbrev G3 := Fin 3

/-- 空白符。 -/
def bl3 : G3 := 0

/-- 输入编码（两个值都不是空白）。 -/
def emb3 : Bool → G3 := fun b => if b then 2 else 1

/-- 墨（`1` 的编码 = `emb3 true`）。 -/
def ink3 : G3 := 2

theorem emb3_false_eq : emb3 false = 1 := rfl
theorem emb3_true_eq : emb3 true = ink3 := rfl
theorem emb3_ne_bl (b : Bool) : emb3 b ≠ bl3 := by cases b <;> decide
theorem ink3_ne_bl : ink3 ≠ bl3 := by decide
theorem bl3_val : (bl3 : G3).val = 0 := rfl
theorem emb3_val_ne (b : Bool) : (emb3 b).val ≠ 0 := by cases b <;> decide
theorem ink3_val_ne : (ink3 : G3).val ≠ 0 := by decide

theorem emb3_injective : Function.Injective emb3 := by
  intro a b h
  cases a <;> cases b <;> simp_all [emb3]

/-- `run (n+1) c = run n (step c)`。 -/
theorem run_step_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.run n (M.step c) := rfl

/-- `run 1 = step`。 -/
theorem run_one_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

/-- `j ≤ k ⇒ j < k + 2`。 -/
theorem lt_succ_two {j k : ℕ} (h : j ≤ k) : j < k + 2 := by omega

/-- 停在原地的一步。 -/
theorem move_stay {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) : M.move s l a r Dir.stay = ⟨s, l, a, r⟩ := rfl

/-- 向右一步（闭式）。 -/
theorem move_right {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) : M.move s l a r Dir.right = ⟨s, a :: l, r.headD M.blank, r.tail⟩ := by
  cases r <;> rfl

/-- 下一个状态编号。 -/
def onesNext (k q : ℕ) (g : G3) : ℕ :=
  match q with
  | 0 => if g = bl3 then 1 else 0
  | (j + 1) => if j + 1 = k then k + 1 else if j + 1 = k + 1 then k + 1 else j + 2

/-- 写下的符号。 -/
def onesSym (k q : ℕ) (g : G3) : G3 :=
  match q with
  | 0 => if g = bl3 then ink3 else g
  | (j + 1) => if j + 1 = k then g else ink3

/-- 移动方向。 -/
def onesDir (k q : ℕ) (g : G3) : Dir :=
  match q with
  | 0 => Dir.right
  | (j + 1) => if j + 1 = k then Dir.stay else Dir.right

theorem onesNext_lt {k q : ℕ} (hq : q < k + 2) (g : G3) : onesNext k q g < k + 2 := by
  cases q with
  | zero =>
    show (if g = bl3 then 1 else 0) < k + 2
    split <;> omega
  | succ j =>
    show (if j + 1 = k then k + 1 else if j + 1 = k + 1 then k + 1 else j + 2) < k + 2
    split <;> (try split) <;> omega

/-- 尾部写 `k` 个 `1` 的机器：状态 `0` 扫、`1..k` 写、`k+1` 接受。 -/
def onesTM (k : ℕ) : TM (Fin (k + 2)) G3 where
  start := ⟨0, by omega⟩
  accept := ⟨k + 1, by omega⟩
  reject := ⟨k + 1, by omega⟩
  blank := bl3
  inp := emb3
  δ := fun q g =>
    (⟨onesNext k q.val g, onesNext_lt q.isLt g⟩, onesSym k q.val g, onesDir k q.val g)

theorem onesTM_accept_val (k : ℕ) : (onesTM k).accept.val = k + 1 := rfl
theorem onesTM_start_val (k : ℕ) : (onesTM k).start.val = 0 := rfl
theorem onesTM_blank (k : ℕ) : (onesTM k).blank = bl3 := rfl
theorem onesTM_inp (k : ℕ) : (onesTM k).inp = emb3 := rfl

/-- 由「`δ` 的闭式」推「一步的闭式」（`step` 的 `let` 在字面三元组上按 `rfl` 归约）。 -/
theorem step_of_delta {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (q : Q) (g : Γ)
    (l : List Γ) (r : List Γ) (s : Q) (a : Γ) (d : Dir)
    (hδ : M.δ q g = (s, a, d)) (hnb : ¬ M.halted ⟨q, l, g, r⟩) :
    M.step ⟨q, l, g, r⟩ = M.move s l a r d := by
  rw [TM.step, if_neg hnb, hδ]

/-- 扫描相位的 `δ`（状态保持 `q`）。 -/
theorem onesTM_delta_scan (k : ℕ) (b : Bool) (q : Fin (k + 2)) (hq : q.val = 0) :
    (onesTM k).δ q (emb3 b) = (q, emb3 b, Dir.right) := by
  have hδ : (onesTM k).δ q (emb3 b)
      = (⟨onesNext k q.val (emb3 b), onesNext_lt q.isLt (emb3 b)⟩,
          onesSym k q.val (emb3 b), onesDir k q.val (emb3 b)) := rfl
  have hst : (⟨onesNext k q.val (emb3 b), onesNext_lt q.isLt (emb3 b)⟩ : Fin (k + 2)) = q := by
    apply Fin.ext
    show onesNext k q.val (emb3 b) = q.val
    rw [hq]
    simp [onesNext, emb3_ne_bl b]
  rw [hδ, hst,
    show onesSym k q.val (emb3 b) = emb3 b from by rw [hq]; simp [onesSym, emb3_ne_bl b],
    show onesDir k q.val (emb3 b) = Dir.right from by rw [hq]; simp [onesDir]]

/-- 扫描到空白的 `δ`。 -/
theorem onesTM_delta_blank (k : ℕ) (q : Fin (k + 2)) (hq : q.val = 0) :
    (onesTM k).δ q bl3
      = (⟨onesNext k q.val bl3, onesNext_lt q.isLt bl3⟩, ink3, Dir.right) := by
  have hδ : (onesTM k).δ q bl3
      = (⟨onesNext k q.val bl3, onesNext_lt q.isLt bl3⟩,
          onesSym k q.val bl3, onesDir k q.val bl3) := rfl
  rw [hδ,
    show onesSym k q.val bl3 = ink3 from by rw [hq]; simp [onesSym],
    show onesDir k q.val bl3 = Dir.right from by rw [hq]; simp [onesDir]]

/-- 写相位的 `δ`。 -/
theorem onesTM_delta_write (k j : ℕ) (hj : j < k) (hj2 : j < k + 2) :
    (onesTM k).δ (⟨j, hj2⟩ : Fin (k + 2)) bl3
      = (⟨onesNext k j bl3, onesNext_lt hj2 bl3⟩, ink3, Dir.right) := by
  have hδ : (onesTM k).δ (⟨j, hj2⟩ : Fin (k + 2)) bl3
      = (⟨onesNext k j bl3, onesNext_lt hj2 bl3⟩, onesSym k j bl3, onesDir k j bl3) := rfl
  have hsym : onesSym k j bl3 = ink3 := by
    cases j with
    | zero => simp [onesSym]
    | succ j' => simp [onesSym, show j' + 1 ≠ k from by omega]
  have hdir : onesDir k j bl3 = Dir.right := by
    cases j with
    | zero => simp [onesDir]
    | succ j' => simp [onesDir, show j' + 1 ≠ k from by omega]
  rw [hδ, hsym, hdir]

/-- 收尾相位的 `δ`。 -/
theorem onesTM_delta_last (k : ℕ) (hk : 1 ≤ k) (h : k < k + 2) :
    (onesTM k).δ (⟨k, h⟩ : Fin (k + 2)) bl3
      = (⟨onesNext k k bl3, onesNext_lt h bl3⟩, bl3, Dir.stay) := by
  have hδ : (onesTM k).δ (⟨k, h⟩ : Fin (k + 2)) bl3
      = (⟨onesNext k k bl3, onesNext_lt h bl3⟩, onesSym k k bl3, onesDir k k bl3) := rfl
  rcases k with _ | k'
  · omega
  · have hsym : onesSym (k' + 1) (k' + 1) bl3 = bl3 := by simp [onesSym]
    have hdir : onesDir (k' + 1) (k' + 1) bl3 = Dir.stay := by simp [onesDir]
    rw [hδ, hsym, hdir]

/-! #### 单步 -/

theorem onesTM_step_scan (k : ℕ) (l : List G3) (b : Bool) (r : List G3)
    (q : Fin (k + 2)) (hq : q.val = 0) :
    (onesTM k).step ⟨q, l, emb3 b, r⟩ = ⟨q, emb3 b :: l, r.headD bl3, r.tail⟩ := by
  have hnb : ¬ (onesTM k).halted ⟨q, l, emb3 b, r⟩ := by
    rintro (h | h) <;> (have hv := congrArg Fin.val h; simp [onesTM] at hv; omega)
  rw [step_of_delta (onesTM k) q (emb3 b) l r q (emb3 b) Dir.right
    (onesTM_delta_scan k b q hq) hnb, move_right, onesTM_blank k]

theorem onesTM_step_blank (k : ℕ) (l : List G3) (q : Fin (k + 2)) (hq : q.val = 0) :
    (onesTM k).step ⟨q, l, bl3, []⟩
      = ⟨⟨onesNext k q.val bl3, onesNext_lt q.isLt bl3⟩, ink3 :: l, bl3, []⟩ := by
  have hnb : ¬ (onesTM k).halted ⟨q, l, bl3, []⟩ := by
    rintro (h | h) <;> (have hv := congrArg Fin.val h; simp [onesTM] at hv; omega)
  rw [step_of_delta (onesTM k) q bl3 l []
    ⟨onesNext k q.val bl3, onesNext_lt q.isLt bl3⟩ ink3 Dir.right
    (onesTM_delta_blank k q hq) hnb, move_right, onesTM_blank k]
  simp

theorem onesTM_step_write (k j : ℕ) (hj : j < k) (l : List G3) (hj2 : j < k + 2) :
    (onesTM k).step ⟨⟨j, hj2⟩, l, bl3, []⟩
      = ⟨⟨onesNext k j bl3, onesNext_lt hj2 bl3⟩, ink3 :: l, bl3, []⟩ := by
  have hnb : ¬ (onesTM k).halted ⟨⟨j, hj2⟩, l, bl3, []⟩ := by
    rintro (h | h) <;> (have hv := congrArg Fin.val h; simp [onesTM] at hv; omega)
  rw [step_of_delta (onesTM k) ⟨j, hj2⟩ bl3 l []
    ⟨onesNext k j bl3, onesNext_lt hj2 bl3⟩ ink3 Dir.right
    (onesTM_delta_write k j hj hj2) hnb, move_right, onesTM_blank k]
  simp

theorem onesTM_step_last (k : ℕ) (hk : 1 ≤ k) (l : List G3) (h : k < k + 2) :
    (onesTM k).step ⟨⟨k, h⟩, l, bl3, []⟩
      = ⟨⟨onesNext k k bl3, onesNext_lt h bl3⟩, l, bl3, []⟩ := by
  have hnb : ¬ (onesTM k).halted ⟨⟨k, h⟩, l, bl3, []⟩ := by
    rintro (h' | h') <;> (have hv := congrArg Fin.val h'; simp [onesTM] at hv)
  rw [step_of_delta (onesTM k) ⟨k, h⟩ bl3 l []
    ⟨onesNext k k bl3, onesNext_lt h bl3⟩ bl3 Dir.stay
    (onesTM_delta_last k hk h) hnb, move_stay]

theorem onesNext_zero (k : ℕ) : onesNext k 0 bl3 = 1 := by simp [onesNext]

theorem onesNext_of_lt {k j : ℕ} (hj : j < k) : onesNext k j bl3 = j + 1 := by
  cases j with
  | zero => simp [onesNext]
  | succ j' =>
    have h1 : j' + 1 ≠ k := by omega
    have h2 : j' + 1 ≠ k + 1 := by omega
    show (if j' + 1 = k then k + 1 else if j' + 1 = k + 1 then k + 1 else j' + 2) = j' + 1 + 1
    rw [if_neg h1, if_neg h2]

theorem onesNext_self {k : ℕ} (hk : 1 ≤ k) : onesNext k k bl3 = k + 1 := by
  rcases k with _ | k'
  · omega
  · simp [onesNext]

/-- `replicate (n+1) ink3 ++ l` 的展开。 -/
theorem replicate_ink_cons (n : ℕ) (l : List G3) :
    List.replicate (n + 1) ink3 ++ l = ink3 :: (List.replicate n ink3 ++ l) := by
  rw [List.replicate_succ, List.cons_append]

/-- 在末尾追加一个墨：两种写法相等。 -/
theorem replicate_append_ink (d : ℕ) (l : List G3) :
    List.replicate d ink3 ++ ink3 :: l = List.replicate (d + 1) ink3 ++ l := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [replicate_ink_cons (n := d) (l := ink3 :: l), ih]
    exact (replicate_ink_cons (n := d + 1) (l := l)).symm

/-! ### 2.2 扫描段与写段 -/

theorem onesTM_run_scan (k : ℕ) (q : Fin (k + 2)) (hq : q.val = 0) :
    ∀ (rs : List Bool) (c : Bool) (l : List G3),
      (onesTM k).run (rs.length + 1) ⟨q, l, emb3 c, rs.map emb3⟩
        = ⟨q, (rs.map emb3).reverse ++ emb3 c :: l, bl3, []⟩ := by
  intro rs
  induction rs with
  | nil =>
    intro c l
    show (onesTM k).run (0 + 1) ⟨q, l, emb3 c, []⟩ = ⟨q, [] ++ emb3 c :: l, bl3, []⟩
    rw [run_one_eq, onesTM_step_scan k l c [] q hq]
    simp
  | cons c' rs' ih =>
    intro c l
    have hlen : (c' :: rs').length + 1 = rs'.length + 1 + 1 := by
      simp only [List.length_cons]
    rw [hlen, run_step_eq]
    simp only [List.map_cons]
    rw [onesTM_step_scan k l c (emb3 c' :: rs'.map emb3) q hq]
    simp only [List.headD_cons, List.tail_cons]
    rw [ih c' (emb3 c :: l)]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem onesTM_run_write (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d j : ℕ), j + d = k → ∀ (l : List G3) (hj : j < k + 2),
      (onesTM k).run (d + 1) ⟨⟨j, hj⟩, l, bl3, []⟩
        = ⟨(onesTM k).accept, List.replicate d ink3 ++ l, bl3, []⟩ := by
  intro d
  induction d with
  | zero =>
    intro j hd l hj
    have hjk : j = k := by omega
    show (onesTM k).run 1 ⟨⟨j, hj⟩, l, bl3, []⟩
      = ⟨(onesTM k).accept, List.replicate 0 ink3 ++ l, bl3, []⟩
    have hlt : k < k + 2 := by omega
    rw [show (⟨j, hj⟩ : Fin (k + 2)) = ⟨k, hlt⟩ from Fin.ext (by simp [hjk])]
    rw [run_one_eq, onesTM_step_last k hk l hlt]
    rw [show (⟨onesNext k k bl3, onesNext_lt hlt bl3⟩ : Fin (k + 2)) = (onesTM k).accept from
      Fin.ext (by
        show onesNext k k bl3 = k + 1
        exact onesNext_self hk)]
    simp
  | succ d ih =>
    intro j hd l hj
    have hjk : j < k := by omega
    have hp : j + 1 < k + 2 := by omega
    show (onesTM k).run (d + 1 + 1) ⟨⟨j, hj⟩, l, bl3, []⟩
      = ⟨(onesTM k).accept, List.replicate (d + 1) ink3 ++ l, bl3, []⟩
    rw [run_step_eq, onesTM_step_write k j hjk l hj]
    rw [show (⟨onesNext k j bl3, onesNext_lt hj bl3⟩ : Fin (k + 2)) = ⟨j + 1, hp⟩ from
      Fin.ext (by
        show onesNext k j bl3 = j + 1
        exact onesNext_of_lt hjk)]
    have hjd : j + 1 + d = k := by omega
    rw [ih (j + 1) hjd (ink3 :: l) hp]
    rw [replicate_append_ink]

theorem onesTM_run_nil (k : ℕ) (hk : 1 ≤ k) :
    (onesTM k).run (k + 1) ((onesTM k).init ([] : List Bool))
      = ⟨(onesTM k).accept, List.replicate k ink3, bl3, []⟩ := by
  have hinit : (onesTM k).init ([] : List Bool) = ⟨(onesTM k).start, [], bl3, []⟩ := rfl
  have hq : (onesTM k).start.val = 0 := rfl
  have hp : (1 : ℕ) < k + 2 := by omega
  have hstart : (onesTM k).start = (⟨0, by omega⟩ : Fin (k + 2)) := rfl
  have h1 : (onesTM k).run 1 ⟨(onesTM k).start, [], bl3, []⟩
      = ⟨⟨1, hp⟩, ink3 :: [], bl3, []⟩ := by
    rw [run_one_eq, onesTM_step_blank k [] (onesTM k).start hq]
    rw [show (⟨onesNext k (onesTM k).start.val bl3,
          onesNext_lt (onesTM k).start.isLt bl3⟩ : Fin (k + 2)) = ⟨1, hp⟩ from
      Fin.ext (by
        show onesNext k (onesTM k).start.val bl3 = 1
        rw [hq]
        exact onesNext_zero k)]
  rw [hinit, show k + 1 = 1 + (k - 1 + 1) from by omega, TM.run_add, h1]
  rw [onesTM_run_write k hk (k - 1) 1 (by omega) (ink3 :: []) hp]
  rw [show List.replicate (k - 1) ink3 ++ ink3 :: ([] : List G3) = List.replicate k ink3 from by
    rw [replicate_append_ink, show k - 1 + 1 = k from by omega, List.append_nil]]

theorem onesTM_run_cons (k : ℕ) (hk : 1 ≤ k) (b : Bool) (bs : List Bool) :
    (onesTM k).run ((b :: bs).length + k + 1) ((onesTM k).init (b :: bs))
      = ⟨(onesTM k).accept, List.replicate k ink3 ++ ((b :: bs).map emb3).reverse, bl3, []⟩ := by
  have hinit : (onesTM k).init (b :: bs)
      = ⟨(onesTM k).start, [], emb3 b, bs.map emb3⟩ := rfl
  have hq : (onesTM k).start.val = 0 := rfl
  have hp : (0 : ℕ) < k + 2 := by omega
  have hstart : (onesTM k).start = (⟨0, hp⟩ : Fin (k + 2)) := rfl
  rw [hinit, show (b :: bs).length + k + 1 = (bs.length + 1) + (k + 1) from by
    simp only [List.length_cons]; ring, TM.run_add]
  rw [onesTM_run_scan k (onesTM k).start hq bs b []]
  rw [hstart]
  rw [onesTM_run_write k hk k 0 (by omega) ((bs.map emb3).reverse ++ emb3 b :: []) hp]
  rw [List.map_cons, List.reverse_cons]

/-- **`onesTM k` 的真跑程**：`|x| + k + 1` 步后，带上正好是 `x` 的编码接 `k` 个墨。 -/
theorem onesTM_run (k : ℕ) (hk : 1 ≤ k) (x : List Bool) :
    (onesTM k).run (x.length + k + 1) ((onesTM k).init x)
      = ⟨(onesTM k).accept, List.replicate k ink3 ++ (x.map emb3).reverse, bl3, []⟩ := by
  cases x with
  | nil => simpa using onesTM_run_nil k hk
  | cons b bs => exact onesTM_run_cons k hk b bs

/-! ### 2.3 读带 -/

/-- 全不是某符号的表，`dropWhile` 不动它。 -/
theorem dropWhile_eq_self_of_forall {Γ : Type} [DecidableEq Γ] (b : Γ) {l : List Γ}
    (h : ∀ a ∈ l, a ≠ b) : l.dropWhile (fun a => decide (a = b)) = l := by
  cases l with
  | nil => rfl
  | cons a t =>
    have ha : decide (a = b) = false := by
      rw [decide_eq_false_iff_not]
      exact h a (List.mem_cons_self ..)
    rw [List.dropWhile_cons, ha]
    simp

theorem readout_onesTM (k : ℕ) (x : List Bool) :
    readout (onesTM k)
        ⟨(onesTM k).accept, List.replicate k ink3 ++ (x.map emb3).reverse, bl3, []⟩
      = (x ++ List.replicate k true).map emb3 := by
  set S : List G3 := x.map emb3 ++ List.replicate k ink3 with hS
  have hSne : ∀ a ∈ S, a ≠ bl3 := by
    intro a ha
    rw [hS] at ha
    rcases List.mem_append.mp ha with h1 | h1
    · rcases List.mem_map.mp h1 with ⟨b, _hb, rfl⟩
      exact emb3_ne_bl b
    · rw [List.mem_replicate] at h1
      rw [h1.2]
      exact ink3_ne_bl
  have hleft : (List.replicate k ink3 ++ (x.map emb3).reverse).reverse = S := by
    rw [hS, List.reverse_append, List.reverse_reverse, List.reverse_replicate]
  simp only [readout]
  rw [hleft, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.dropWhile_cons, if_pos (by simp [onesTM_blank])]
  rw [show (S.reverse).dropWhile (fun a => decide (a = (onesTM k).blank)) = S.reverse from
    dropWhile_eq_self_of_forall (onesTM k).blank (fun a ha => hSne a (List.mem_reverse.mp ha))]
  rw [List.reverse_reverse, hS, List.map_append, List.map_replicate]
  rfl

/-! ## §3 修正口径 `PolyComputes` / `PolynomialComputable` -/

/-- 出口格局：状态 `accept`，带上正好是 `y` 的输入编码。 -/
def endCfg {Q Γ : Type} (M : TM Q Γ) (emb : Bool → Γ) (y : List Bool) : Cfg Q Γ :=
  match y with
  | [] => ⟨M.accept, [], M.blank, []⟩
  | b :: bs => ⟨M.accept, [], emb b, bs.map emb⟩

theorem endCfg_eq_restart {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (emb : Bool → Γ)
    (h : M.inp = emb) (y : List Bool) :
    endCfg M emb y = { M with start := M.accept }.init y := by
  cases y with
  | nil => rfl
  | cons b bs => simp [endCfg, TM.init, h]

theorem readout_endCfg {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ)
    (emb : Bool → Γ) (hne : ∀ b, emb b ≠ M.blank) (y : List Bool) :
    readout M (endCfg M emb y) = y.map emb := by
  cases y with
  | nil => simp [readout, endCfg]
  | cons b bs =>
    have hne' : ∀ a ∈ ((bs.map emb).reverse ++ [emb b]), a ≠ M.blank := by
      intro a ha
      rcases List.mem_append.mp ha with h1 | h1
      · rcases (List.mem_reverse.mp h1 |> List.mem_map.mp) with ⟨c, _hc, rfl⟩
        exact hne c
      · rw [List.mem_singleton] at h1
        subst h1
        exact hne b
    simp only [endCfg, readout, List.nil_append, List.reverse_cons, List.reverse_nil]
    rw [dropWhile_eq_self_of_forall M.blank hne']
    simp

/-- **`PolyComputes`（修正口径）**。 -/
structure PolyComputes {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) (emb : Bool → Γ)
    (f : List Bool → List Bool) (p : ℕ[X]) : Prop where
  inp : M.inp = emb
  ne_blank : ∀ b, emb b ≠ M.blank
  halt : ∀ x : List Bool, M.haltsWithin x (p.eval x.length)
  out : ∀ x : List Bool, readout M (M.run (p.eval x.length) (M.init x)) = (f x).map emb

/-- 一台具体机器 + 编码 + 时钟，把实例所需的一切都打包（**所有**字段都要给，
`DecidableEq` 显式传，避免 `∃` 匿名绑定子被当成实例）。 -/
structure PolyComputer (f : List Bool → List Bool) where
  /-- 状态字母表（有限）。 -/
  Q : Type
  /-- 带字母表（有限）。 -/
  Γ : Type
  fQ : Fintype Q
  dQ : DecidableEq Q
  fG : Fintype Γ
  dG : DecidableEq Γ
  M : TM Q Γ
  emb : Bool → Γ
  p : ℕ[X]
  inj : Function.Injective emb
  comp : @PolyComputes Q Γ dQ dG M emb f p

/-- 修正口径下的「多项式时间可计算」。 -/
def PolynomialComputable (f : List Bool → List Bool) : Prop := Nonempty (PolyComputer f)

theorem PolyComputes.readout_eq {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {M : TM Q Γ} {emb : Bool → Γ} {f : List Bool → List Bool} {p : ℕ[X]}
    (h : PolyComputes M emb f p) (x : List Bool) :
    readout M (M.run (p.eval x.length) (M.init x)) = (f x).map emb := h.out x

theorem onesTM_eval_clock (k n : ℕ) : ((X + C (k + 1) : ℕ[X]).eval n) = n + k + 1 := by
  simp [Polynomial.eval_add]
  ring

theorem onesTM_computes (k : ℕ) (hk : 1 ≤ k) :
    PolyComputes (onesTM k) emb3 (fun x => x ++ List.replicate k true) (X + C (k + 1)) where
  inp := rfl
  ne_blank := emb3_ne_bl
  halt := by
    intro x
    rw [onesTM_eval_clock]
    show (onesTM k).halted ((onesTM k).run (x.length + k + 1) ((onesTM k).init x))
    rw [onesTM_run k hk x]
    exact Or.inl rfl
  out := by
    intro x
    rw [onesTM_eval_clock, onesTM_run k hk x]
    exact readout_onesTM k x

/-- **`x ↦ x ++ 1^k` 是 `PolynomialComputable`**（`PolynomialComputable` 的第一个非平凡实例）。 -/
theorem ones_polycomputable (k : ℕ) (hk : 1 ≤ k) :
    PolynomialComputable (fun x : List Bool => x ++ List.replicate k true) :=
  ⟨{ Q := Fin (k + 2), Γ := G3, fQ := inferInstance, dQ := inferInstance,
     fG := inferInstance, dG := inferInstance, M := onesTM k, emb := emb3,
     p := X + C (k + 1), inj := emb3_injective, comp := onesTM_computes k hk }⟩

/-- 从打包的见证取出 `PolyComputes`。 -/
theorem PolynomialComputable.computes {f : List Bool → List Bool}
    (h : PolynomialComputable f) :
    ∃ (Q Γ : Type) (dQ : DecidableEq Q) (dG : DecidableEq Γ) (M : TM Q Γ) (emb : Bool → Γ) (p : ℕ[X]),
      Function.Injective emb ∧ @PolyComputes Q Γ dQ dG M emb f p := by
  obtain ⟨W⟩ := h
  exact ⟨W.Q, W.Γ, W.dQ, W.dG, W.M, W.emb, W.p, W.inj, W.comp⟩

/-! ### 3.3 组合封闭性：把缺口钉成一条机器级引理

到目前为止**唯一缺的一环**是「把两台机器接起来」：`PolyComputes` 的出口写在
`readout` 上（带子是「输出反着堆在左边、头停在空白」），而下游机器的入口要求
`init` 形态（头在第一格、其余在右边），所以复合不是简单拼接，得先有一台
「把输出搬到入口形态」的机器（`x ↦ x` 的正规化，和 `stripTM` 同一套活）。
下面把这条缺口**显式命名**，其余三条都是纯逻辑，已真证。 -/

/-- 修正口径下的多一归约（用 §3 的 `PolynomialComputable`，不是 §1 被证伪的 `Ladner.PolyComputable`）。 -/
def ReducesP (A B : Language) : Prop :=
  ∃ f : List Bool → List Bool, PolynomialComputable f ∧ ∀ x : List Bool, x ∈ A ↔ f x ∈ B

/-- **缺口：机器复合**。`ComposeClosed` 是它在函数层的影子。 -/
def ComposeClosed : Prop :=
  ∀ f g : List Bool → List Bool, PolynomialComputable f → PolynomialComputable g →
    PolynomialComputable (fun x => g (f x))

/-- **归约的传递性**（条件化在 `ComposeClosed` 上；余下全是纯逻辑）。 -/
theorem reducesP_trans (hcomp : ComposeClosed) {A B C : Language}
    (hAB : ReducesP A B) (hBC : ReducesP B C) : ReducesP A C := by
  obtain ⟨f, hf, hfA⟩ := hAB
  obtain ⟨g, hg, hgB⟩ := hBC
  exact ⟨fun x => g (f x), hcomp f g hf hg, fun x => by rw [hfA x, hgB (f x)]⟩

/-- 修正口径下的 `P`：特征函数多项式时间可计算。 -/
def InPPoly (L : Language) : Prop := by
  classical
  exact PolynomialComputable (fun x : List Bool => if x ∈ L then [true] else [false])

/-- **`A ≤p B ∧ B ∈ P ⇒ A ∈ P`**（条件化在 `ComposeClosed` 上）。 -/
theorem P_closed_under_reduces (hcomp : ComposeClosed) {A B : Language}
    (hAB : ReducesP A B) (hB : InPPoly B) : InPPoly A := by
  classical
  obtain ⟨f, hf, hfA⟩ := hAB
  have h := hcomp f (fun y : List Bool => if y ∈ B then [true] else [false]) hf hB
  have hfun : (fun x : List Bool =>
        (fun y : List Bool => if y ∈ B then [true] else [false]) (f x))
      = (fun x : List Bool => if x ∈ A then [true] else [false]) := by
    funext x
    show (if f x ∈ B then ([true] : List Bool) else [false])
        = (if x ∈ A then [true] else [false])
    by_cases hx : x ∈ A
    · rw [if_pos ((hfA x).1 hx), if_pos hx]
    · rw [if_neg (fun hc => hx ((hfA x).2 hc)), if_neg hx]
  rw [hfun] at h
  exact h

/-! ### 3.4 两个便宜但有用的推论：恒等机器、时钟放宽 -/

/-- 谓词在表上处处为假 ⇒ `dropWhile` 不动它（`Bool` 值版，绕开 `Decidable` 实例的项差异）。 -/
theorem dropWhile_eq_self_of_false {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = false) : l.dropWhile p = l := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [List.dropWhile_cons, h a (List.mem_cons_self ..)]
    rfl

/-- 单状态、永远停在接受态的机器（`δ` 任取）。 -/
def idTM : TM (Fin 1) G3 where
  start := 0
  accept := 0
  reject := 0
  blank := bl3
  inp := emb3
  δ := fun _ _ => (0, bl3, Dir.stay)

theorem idTM_halted (c : Cfg (Fin 1) G3) : idTM.halted c :=
  Or.inl (Fin.ext (by have := c.state.isLt; omega))

theorem idTM_step_self (c : Cfg (Fin 1) G3) : idTM.step c = c := by
  rw [TM.step, if_pos (idTM_halted c)]

theorem idTM_run_init (n : ℕ) (x : List Bool) : idTM.run n (idTM.init x) = idTM.init x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_step_eq, idTM_step_self, ih]

/-- 入口形态的带上读出就是 `x.map M.inp`（所有编码都不是空白）。 -/
theorem readout_init_of_ne_blank {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ)
    (h : ∀ b, M.inp b ≠ M.blank) (x : List Bool) :
    readout M (M.init x) = x.map M.inp := by
  cases x with
  | nil => simp [readout, TM.init]
  | cons b bs =>
    have hne : ∀ a ∈ ((bs.map M.inp).reverse ++ [M.inp b]), a ≠ M.blank := by
      intro a ha
      rcases List.mem_append.mp ha with h1 | h1
      · obtain ⟨c, _hc, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1)
        exact h c
      · rw [List.mem_singleton] at h1
        subst h1
        exact h b
    simp only [readout, TM.init, List.nil_append, List.reverse_cons, List.reverse_nil]
    rw [dropWhile_eq_self_of_false (fun a ha => by
      rw [decide_eq_false_iff_not]
      exact hne a ha), List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.reverse_reverse]
    rfl

theorem idTM_readout_init (x : List Bool) : readout idTM (idTM.init x) = x.map emb3 :=
  readout_init_of_ne_blank idTM emb3_ne_bl x

theorem id_polycomputes : PolyComputes idTM emb3 (fun x : List Bool => x) (X : ℕ[X]) where
  inp := rfl
  ne_blank := emb3_ne_bl
  halt := by
    intro x
    show idTM.halted (idTM.run ((X : ℕ[X]).eval x.length) (idTM.init x))
    rw [idTM_run_init]
    exact idTM_halted _
  out := by
    intro x
    rw [idTM_run_init, idTM_readout_init]

theorem id_polycomputable : PolynomialComputable (fun x : List Bool => x) :=
  ⟨{ Q := Fin 1, Γ := G3, fQ := inferInstance, dQ := inferInstance, fG := inferInstance,
     dG := inferInstance, M := idTM, emb := emb3, p := X, inj := emb3_injective,
     comp := id_polycomputes }⟩

/-- `ReducesP` 自反（**无条件**，用恒等机器）。 -/
theorem reducesP_refl (A : Language) : ReducesP A A :=
  ⟨fun x => x, id_polycomputable, fun _ => Iff.rfl⟩

/-- 时钟放宽：步数上界可以放大而不失正确性。 -/
theorem PolyComputes.mono {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {M : TM Q Γ}
    {emb : Bool → Γ} {f : List Bool → List Bool} {p q : ℕ[X]}
    (hpq : ∀ n, p.eval n ≤ q.eval n) (h : PolyComputes M emb f p) :
    PolyComputes M emb f q where
  inp := h.inp
  ne_blank := h.ne_blank
  halt := by
    intro x
    show M.halted (M.run (q.eval x.length) (M.init x))
    rw [TM.run_stable (M := M) (t := p.eval x.length) (t' := q.eval x.length) (h.halt x) (hpq x.length)]
    exact h.halt x
  out := by
    intro x
    rw [TM.run_stable (M := M) (t := p.eval x.length) (t' := q.eval x.length) (h.halt x) (hpq x.length)]
    exact h.out x

/-! ## §4 具体数字（`#eval`：编译时真跑） -/

-- `onesTM 3` 在 `x = [true,false]`（`|x| = 2`）上：步数 `|x| + k + 1 = 2 + 3 + 1 = 6`
#eval (2 + 3 + 1 : ℕ)
-- 终态编号 `k+1 = 4`（接受）
#eval ((onesTM 3).run 6 ((onesTM 3).init [true, false])).state.val
-- 带上内容：`[true,false] ++ 1^3` 的编码 = `[2,1] ++ [2,2,2]`
#eval readout (onesTM 3) ((onesTM 3).run 6 ((onesTM 3).init [true, false]))
-- 空输入、`k = 1`：步数 `0 + 1 + 1 = 2`
#eval ((onesTM 1).run 2 ((onesTM 1).init [])).state.val
#eval readout (onesTM 1) ((onesTM 1).run 2 ((onesTM 1).init []))
-- 空输入、`k = 5`：步数 `0 + 5 + 1 = 6`
#eval ((onesTM 5).run 6 ((onesTM 5).init [])).state.val
#eval readout (onesTM 5) ((onesTM 5).run 6 ((onesTM 5).init []))
-- 少一步（5 步）：还没接受
#eval ((onesTM 3).run 5 ((onesTM 3).init [true, false])).state.val

end LadnerMachines
end PvsNP
