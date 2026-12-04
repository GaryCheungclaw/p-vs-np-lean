/-
  PvsNP/CountingIsNatural.lean — M2s：计数法给出的性质，是不是「自然证明」？
  性质 `countingProperty s n` = 「`f : {0,1}^n → {0,1}` 不能被 `s` 个门的电路算出来」。
  1. **大性（§2，无条件）**：由 `card_codes` + 鸽笼，`ratio ≥ 1 - K(n,s)^s·(n+s+1)/2^(2^n)`（即 RR 的 `PrU`）；
     `(5,2)` 恰为 `2047/2048`，`(5,3)` 只剩 `808182895/2^32`。
  2. **构造性（§3，只给代价）**：候选数**精确** `K(n,s)^s·(n+s+1)`；`(5,3)` 是 `3486784401 > 2^31`，
     与整张真值表（`2^32`）同量级。本仓库没有「时间 ⇒ 电路」的 `P` 桥，故既不说成立也不说不成立。
  3. **有用性（§4，已证否定——真结论）**：`countingProperty 1` **不** useful against `P/poly`，
     因为 `XOR` 就在里面而 `XOR ∈ P/poly`。1 门电路只能算常数或投影（`codeFn_one_junta`），
     `XOR₂` 两者都不是（`xorFun_not_junta`）⇒ `¬ NaturalAgainstPPoly`。
  **结论（只声称这一边）**：计数性质不是自然证明；撞的是**有用性**腿，不是构造性腿。`s` 小到能保持
  大性时性质塞满 `P/poly` 函数（`XOR`），`s` 大到能排除 `P/poly` 时大性就塌
  （`CountingBound.counting_requires_exponential`）。与 Williams 的范式差别见 §5。
  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.NaturalBarrier
import PvsNP.CountingBound
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace PvsNP.CountingIsNatural
open PvsNP.Natural
open PvsNP.CountingBound
attribute [local instance] Classical.propDecidable
/-! ## §1 计数性质的定义。`evalCode` 吃长度 `n` 的赋值表；我们把 `Fin n → Bool` 直接摊成
`List.ofFn`，省掉 `bitsOf`/`Nat.ofBits` 位序引理（与 `codeToFun` 只差「哪条长度 n 的表」）。 -/
/-- 电路编码当作布尔函数：把赋值摊成表喂给 `evalCode`。 -/
def codeFn (n s : ℕ) (c : CircuitCode n s) : BoolFn n :=
  fun x => evalCode (List.ofFn x) c
/-- 「`f` 能被（恰好 `s` 个门的）某个电路编码算出来」。 -/
def GCComputable (n s : ℕ) (f : BoolFn n) : Prop := ∃ c : CircuitCode n s, codeFn n s c = f
/-- **计数性质**：`f` 不能被 `s` 个门的电路算出来。 -/
def countingProperty (s : ℕ) : Property := fun n => {f | ¬ GCComputable n s f}
theorem mem_countingProperty {s n : ℕ} {f : BoolFn n} :
    f ∈ countingProperty s n ↔ ¬ GCComputable n s f := Iff.rfl
/-! ## §2 大性：用 `card_codes` 与鸽笼直接算 -/
/-- 能被 `s` 门电路算出的函数，个数不超过电路编码数（`c ↦ codeFn c` 的像）。 -/
theorem card_gcComputable_le (n s : ℕ) :
    (Finset.univ.filter (GCComputable n s)).card ≤ Fintype.card (CircuitCode n s) := by
  classical
  have hsub : Finset.univ.filter (GCComputable n s)
      ⊆ Finset.univ.image (codeFn n s) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨c, rfl⟩ := hf
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
  calc (Finset.univ.filter (GCComputable n s)).card
      ≤ (Finset.univ.image (codeFn n s)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (CircuitCode n s)).card := Finset.card_image_le
    _ = Fintype.card (CircuitCode n s) := Finset.card_univ
/-- **补集下界（鸽笼）**：不能算出来的函数至少有 `2^(2^n) - #codes` 个。 -/
theorem card_countingProperty_ge (n s : ℕ) :
    2 ^ (2 ^ n) - Fintype.card (CircuitCode n s)
      ≤ (Finset.univ.filter (fun f : BoolFn n => ¬ GCComputable n s f)).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (BoolFn n))) (p := GCComputable n s)
  have hnot : {a ∈ (Finset.univ : Finset (BoolFn n)) | ¬ GCComputable n s a}
      = Finset.univ.filter (fun a => ¬ GCComputable n s a) := by
    ext a; simp
  rw [hnot, Finset.card_univ, card_boolFn] at hsplit
  have hP := card_gcComputable_le n s
  omega
/-- RR 的 largeness 比例：性质在第 `n` 层占的比例（分母 `2^(2^n)`）。 -/
noncomputable def countingRatio (s n : ℕ) : ℚ :=
  ((Finset.univ.filter (fun f : BoolFn n => ¬ GCComputable n s f)).card : ℚ) / 2 ^ (2 ^ n)
/-- **大性（一般形式）**：只要编码数不超过真值表总数，
`ratio ≥ 1 - #codes / 2^(2^n)`。这就是 RR 的 largeness，缺口形式。 -/
theorem counting_large_of_card_le (n s : ℕ)
    (hK : Fintype.card (CircuitCode n s) ≤ 2 ^ (2 ^ n)) :
    1 - (Fintype.card (CircuitCode n s) : ℚ) / 2 ^ (2 ^ n)
      ≤ countingRatio s n := by
  classical
  have hcard := card_countingProperty_ge n s
  unfold countingRatio
  have hD : (0 : ℚ) < 2 ^ (2 ^ n) := by positivity
  have hsub : ((2 ^ (2 ^ n) - Fintype.card (CircuitCode n s) : ℕ) : ℚ)
      = (2 ^ (2 ^ n) : ℚ) - (Fintype.card (CircuitCode n s) : ℚ) := by
    push_cast [Nat.cast_sub hK]; ring
  have hle : (2 ^ (2 ^ n) : ℚ) - (Fintype.card (CircuitCode n s) : ℚ)
      ≤ ((Finset.univ.filter (fun f : BoolFn n => ¬ GCComputable n s f)).card : ℚ) := by
    rw [← hsub]; exact_mod_cast hcard
  have hdiv := div_le_div_iff_of_pos_right hD |>.mpr hle
  have heq : ((2 ^ (2 ^ n) : ℚ) - (Fintype.card (CircuitCode n s) : ℚ)) / 2 ^ (2 ^ n)
      = 1 - (Fintype.card (CircuitCode n s) : ℚ) / 2 ^ (2 ^ n) := by
    rw [sub_div, div_self (ne_of_gt hD)]
  linarith [hdiv, heq]
/-- 具体数模板：把 `(n,s)` 的编码数与真值表数代进去。 -/
theorem counting_large_num {n s : ℕ} {K D : ℕ} {q : ℚ}
    (hK : Fintype.card (CircuitCode n s) = K) (hD : 2 ^ (2 ^ n) = D)
    (hKD : K ≤ D) (hq : 1 - (K : ℚ) / D = q) :
    q ≤ countingRatio s n := by
  have h := counting_large_of_card_le n s (by rw [hK, hD]; exact hKD)
  have hK' : (Fintype.card (CircuitCode n s) : ℚ) = K := by exact_mod_cast hK
  have hDq : ((2 : ℚ) ^ (2 ^ n)) = D := by exact_mod_cast hD
  rw [hK', hDq] at h
  linarith [h, hq]
/-- 具体数 1：`(n,s) = (5,2)`，编码数 `512^2·8 = 2 097 152`，缺口恰好 `1/2048`。 -/
theorem counting_large_5_2 : (2047 / 2048 : ℚ) ≤ countingRatio 2 5 := by
  have hK : Fintype.card (CircuitCode 5 2) = 2097152 := by rw [card_codes]; norm_num [GK]
  exact counting_large_num (D := 4294967296) hK (by norm_num) (by norm_num) (by norm_num)
/-- `s = 1`（被 §4 证否的那个性质）同样**大**：`343·7 = 2401` 个编码，缺口 `2401/2^32`。 -/
theorem counting_large_5_1 : (1 : ℚ) - 2401 / 4294967296 ≤ countingRatio 1 5 := by
  have hK : Fintype.card (CircuitCode 5 1) = 2401 := by rw [card_codes]; norm_num [GK]
  exact counting_large_num (D := 4294967296) hK (by norm_num) (by norm_num) (by norm_num)
/-- 具体数 2：`(n,s) = (5,3)`，编码数 `729^3·9 = 3 486 784 401`，只剩 `808182895/2^32`。 -/
theorem counting_large_5_3 : (808182895 / 4294967296 : ℚ) ≤ countingRatio 3 5 := by
  have hK : Fintype.card (CircuitCode 5 3) = 3486784401 := by rw [card_codes]; norm_num [GK]
  exact counting_large_num (D := 4294967296) hK (by norm_num) (by norm_num) (by norm_num)
/-! ## §3 构造性：只把代价钉成等式，不冒充结论。暴力判定的候选数**精确**是 `K(n,s)^s·(n+s+1)`
（`card_codes`）；RR 要「对真值表长度 `2^n` 多项式时间」，本仓库没有 `P` 机器桥，故不下结论。 -/
/-- `(n,s) = (5,3)` 的搜索空间：`3 486 784 401` 个候选。 -/
theorem search_space_5_3 : Fintype.card (CircuitCode 5 3) = 3486784401 := by
  rw [card_codes]; norm_num [GK]
/-! ## §4 有用性：`s = 1` 的性质不 useful（本轮真结论）。1 门 `GC` 电路只有六种形状：
读输入位（tag 0）/ `∧` / `∨` / `¬` / 常数门 / mod 门 —— 空读全是 `false`，所以算出的只能是
「常数」或「某个投影 `x i`」；`XOR₂` 两者都不是。 -/
/-- `XOR` 用到的第 0 位。 -/
def bit0 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
/-- `XOR` 用到的第 1 位。 -/
def bit1 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩
/-- 前两位之 `XOR`。 -/
def xorFun {n : ℕ} (hn : 2 ≤ n) : BoolFn n :=
  fun x => x (bit0 hn) != x (bit1 hn)
/-- `XOR` 的 9 门 de Morgan 公式：`(¬x₀ ∧ x₁) ∨ (x₀ ∧ ¬x₁)`。 -/
def xorCircuit {n : ℕ} (hn : 2 ≤ n) : Circuit n :=
  Circuit.or
    (Circuit.and (Circuit.not (Circuit.var (bit0 hn))) (Circuit.var (bit1 hn)))
    (Circuit.and (Circuit.var (bit0 hn)) (Circuit.not (Circuit.var (bit1 hn))))
theorem xorCircuit_size {n : ℕ} (hn : 2 ≤ n) : (xorCircuit hn).size = 9 := by
  simp [xorCircuit, Circuit.size]
theorem xorCircuit_eval {n : ℕ} (hn : 2 ≤ n) :
    (xorCircuit hn).eval = xorFun hn := by
  funext x
  simp only [xorCircuit, xorFun, Circuit.eval]
  cases h0 : x (bit0 hn) <;> cases h1 : x (bit1 hn) <;> simp [h0, h1]
/-- `s = 1` 时 `evalCode` 只可能是「第 0 号门」或「`false`」。 -/
theorem evalCode_one (n : ℕ) (c : CircuitCode n 1) (x : List Bool) :
    evalCode x c = if c.2.val = 0 then evalG x [] (c.1 0) else false := by
  have hsingle : ∀ (a : Bool) (k : ℕ) (d : Bool), [a].getD k d = if k = 0 then a else d := by
    intro a k d
    cases k with
    | zero => simp
    | succ k => simp
  obtain ⟨g, out⟩ := c
  have hof : List.ofFn g = [g 0] := by simp
  unfold evalCode evalAll
  rw [hof]
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append]
  rw [hsingle]
/-- **1 门电路只能算「常数」或「投影」**。 -/
theorem evalG_nil_junta (n : ℕ) (g : GC n 1) :
    (∃ i : Fin n, ∀ x : Fin n → Bool, evalG (List.ofFn x) [] g = x i) ∨
    (∀ x : Fin n → Bool, evalG (List.ofFn x) [] g = false) ∨
    (∀ x : Fin n → Bool, evalG (List.ofFn x) [] g = true) := by
  rcases g with b | b
  · obtain ⟨t, i, j⟩ := b
    fin_cases t
    · -- tag 0：读输入位
      rcases Nat.lt_or_ge i.val n with hi | hi
      · refine Or.inl ⟨⟨i.val, hi⟩, fun x => ?_⟩
        simp [evalG, evalBasic, bit, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi]
      · refine Or.inr (Or.inl fun x => ?_)
        have hni : ¬ i.val < n := by omega
        simp [evalG, evalBasic, bit, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hni]
    · exact Or.inr (Or.inl fun x => by simp [evalG, evalBasic, bit])
    · exact Or.inr (Or.inl fun x => by simp [evalG, evalBasic, bit])
    · exact Or.inr (Or.inr fun x => by simp [evalG, evalBasic, bit])
    · by_cases h : j.val % 2 = 0
      · exact Or.inr (Or.inr fun x => by simp [evalG, evalBasic, bit, h])
      · exact Or.inr (Or.inl fun x => by simp [evalG, evalBasic, bit, h])
  · -- mod 门：两个空读都是 false，`(0+0) % m = 0`，恒 true
    obtain ⟨m, i, j⟩ := b
    exact Or.inr (Or.inr fun x => by simp [evalG, evalMod, bit])
/-- 提升到编码层：`1` 门电路算出的函数是常数或投影。 -/
theorem codeFn_one_junta (n : ℕ) (c : CircuitCode n 1) :
    (∃ i : Fin n, ∀ x : Fin n → Bool, codeFn n 1 c x = x i) ∨
    (∀ x : Fin n → Bool, codeFn n 1 c x = false) ∨
    (∀ x : Fin n → Bool, codeFn n 1 c x = true) := by
  have hcode : ∀ x : Fin n → Bool,
      codeFn n 1 c x = if c.2.val = 0 then evalG (List.ofFn x) [] (c.1 0) else false :=
    fun x => evalCode_one n c (List.ofFn x)
  rcases evalG_nil_junta n (c.1 0) with ⟨i, hi⟩ | hf | ht
  · rcases Nat.eq_zero_or_pos c.2.val with hz | hp
    · refine Or.inl ⟨i, fun x => ?_⟩
      rw [hcode x, if_pos hz]; exact hi x
    · refine Or.inr (Or.inl fun x => ?_)
      rw [hcode x, if_neg (by omega)]
  · rcases Nat.eq_zero_or_pos c.2.val with hz | hp
    · exact Or.inr (Or.inl fun x => by rw [hcode x, if_pos hz]; exact hf x)
    · exact Or.inr (Or.inl fun x => by rw [hcode x, if_neg (by omega)])
  · rcases Nat.eq_zero_or_pos c.2.val with hz | hp
    · exact Or.inr (Or.inr fun x => by rw [hcode x, if_pos hz]; exact ht x)
    · exact Or.inr (Or.inl fun x => by rw [hcode x, if_neg (by omega)])
/-- **`XOR₂` 既不是常数也不是投影**。 -/
theorem xorFun_not_junta {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((∃ i : Fin n, ∀ x, xorFun hn x = x i) ∨
       (∀ x, xorFun hn x = false) ∨ (∀ x, xorFun hn x = true)) := by
  rintro (⟨i, hi⟩ | hf | ht)
  · rcases Nat.lt_or_ge i.val 2 with h2 | h2
    · have hcases : i.val = 0 ∨ i.val = 1 := by omega
      rcases hcases with h0 | h1
      · -- i = 0：取 x₀ = false, x₁ = true
        have hh := hi (fun j : Fin n => j.val = 1)
        simp [xorFun, bit0, bit1] at hh
        omega
      · -- i = 1：取 x₀ = true, x₁ = false
        have hh := hi (fun j : Fin n => j.val = 0)
        simp [xorFun, bit0, bit1] at hh
        omega
    · -- i ≥ 2：翻转第 i 位不影响 `xorFun`，但翻转 `x i`
      have hne0 : (bit0 hn) ≠ i := by
        intro h
        have hv := congrArg Fin.val h
        simp [bit0] at hv
        omega
      have hne1 : (bit1 hn) ≠ i := by
        intro h
        have hv := congrArg Fin.val h
        simp [bit1] at hv
        omega
      have hx := hi (fun j : Fin n => if j = i then true else false)
      simp [xorFun, hne0, hne1] at hx
  · have h1 := hf (fun j : Fin n => j.val = 0)
    simp [xorFun, bit0, bit1] at h1
  · have h1 := ht (fun _ : Fin n => true)
    simp [xorFun, bit0, bit1] at h1
/-- **`XOR₂` 不能被 1 个门的电路算出来。** -/
theorem xor_not_gc_one {n : ℕ} (hn : 2 ≤ n) : ¬ GCComputable n 1 (xorFun hn) := by
  rintro ⟨c, hc⟩
  refine xorFun_not_junta hn ?_
  have h := codeFn_one_junta n c
  rwa [hc] at h
/-- 全族：每层取前两位 `XOR`（`n < 2` 时取常数 `false`）。 -/
def xorFamily : BoolSeq := fun n => if h : 2 ≤ n then xorFun h else fun _ => false
/-- `XOR` 全族在 `P/poly` 里（每层 9 门公式，`n ≥ 2`；小 `n` 用常数门）。 -/
theorem xorFamily_mem_PPoly : xorFamily ∈ PPoly := by
  refine ⟨3, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · rw [xorFamily, dif_pos hn]
    refine ⟨xorCircuit hn, ?_, ?_⟩
    · rw [xorCircuit_size hn]
      have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
      omega
    · rw [xorCircuit_eval hn]
  · rw [xorFamily, dif_neg hn]
    exact ⟨Circuit.const false, by simp [Circuit.size], rfl⟩
/-- 全族有无穷多层落在计数性质里（每层 `n ≥ 2` 都进）。 -/
theorem xorFamily_infinitely_hard :
    ∀ N : ℕ, ∃ n ≥ N, xorFamily n ∈ countingProperty 1 n := by
  intro N
  refine ⟨max N 2, le_max_left _ _, ?_⟩
  have hn : 2 ≤ max N 2 := le_max_right _ _
  rw [mem_countingProperty, xorFamily, dif_pos hn]
  exact xor_not_gc_one hn
/-- **计数性质（`s = 1`）不是 useful against `P/poly`**。 -/
theorem counting_not_useful_one : ¬ UsefulAgainstPPoly (countingProperty 1) := by
  intro hU
  exact hU xorFamily xorFamily_infinitely_hard xorFamily_mem_PPoly
/-- **主定理：计数性质不是自然证明**（`s = 1`，走「有用性」腿）。 -/
theorem counting_property_not_natural : ¬ NaturalAgainstPPoly (countingProperty 1) :=
  fun h => counting_not_useful_one h.2.2
/-! ## §5 计数法 vs Williams：计数法给**存在**（见证不唯一，故指定不了语言）；Williams 是
「具体 `SAT` 算法 ⇒ `NEXP ⊄ ACC⁰` 型下界」。两者连结论的形状都不同——是范式差别，不是技术细节。 -/
/-- **见证不唯一**：`(n,s) = (5,2)` 有两个不同的难函数（不是"the" hard function）。 -/
theorem two_hard_functions : ∃ f g : BoolFn 5, f ≠ g ∧
      f ∈ countingProperty 2 5 ∧ g ∈ countingProperty 2 5 := by
  classical
  have hc := card_countingProperty_ge 5 2
  have hK : Fintype.card (CircuitCode 5 2) = 2097152 := by
    rw [card_codes]; norm_num [GK]
  have hD : (2 : ℕ) ^ (2 ^ 5) = 4294967296 := by norm_num
  rw [hK, hD] at hc
  have h2 : 1 < (Finset.univ.filter (fun f : BoolFn 5 => ¬ GCComputable 5 2 f)).card := by
    have : (2 : ℕ) ≤ 4294967296 - 2097152 := by norm_num
    omega
  obtain ⟨f, hf, g, hg, hfg⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_filter] at hf hg
  exact ⟨f, g, hfg, hf.2, hg.2⟩
/-- **范式差距的机检摘要**（三段全都证到）：
(i) 计数性质大（`2047/2048`）；(ii) 见证不唯一；(iii) 那个性质不 useful。 -/
theorem counting_vs_williams : (2047 / 2048 : ℚ) ≤ countingRatio 2 5 ∧
    (∃ f g : BoolFn 5, f ≠ g ∧ f ∈ countingProperty 2 5 ∧ g ∈ countingProperty 2 5) ∧
    ¬ UsefulAgainstPPoly (countingProperty 1) :=
  ⟨counting_large_5_2, two_hard_functions, counting_not_useful_one⟩
-- §6 数值对照：`(n,s)` → 编码数 vs 真值表总数；`true` = 大性窗口还在
#eval [(4, 2), (5, 2), (5, 3), (6, 3)].map (fun p =>
    let n := p.1; let s := p.2
    (n, s, GK n s ^ s * (n + s + 1), 2 ^ (2 ^ n),
      decide (GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n))))
end PvsNP.CountingIsNatural
#print axioms PvsNP.CountingIsNatural.counting_large_5_2
#print axioms PvsNP.CountingIsNatural.search_space_5_3
#print axioms PvsNP.CountingIsNatural.xorFun_not_junta
#print axioms PvsNP.CountingIsNatural.counting_property_not_natural
#print axioms PvsNP.CountingIsNatural.two_hard_functions
#print axioms PvsNP.CountingIsNatural.counting_vs_williams
