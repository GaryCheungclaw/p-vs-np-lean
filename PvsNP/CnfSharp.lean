/-
  PvsNP/CnfSharp.lean — §DD1：CNF 侧的**紧界** `n · 2^(n-1) ≤ size C`（DNF 侧的对偶）。

  与 `PvsNP/DnfCubeBridge.lean` 的 DNF 半边完全对称，但**逻辑不同**（CNF 是「被拒绝的点」一侧）：

  1. `live_dim_zero_cnf`：算 PARITY 的 CNF 里，每个**活子句**（被某点 falsify 的子句）
     必须提到全部 n 个变量。理由：若漏了变量 i，翻 i 后子句仍 false，
     于是 x 和 flip x 同时被 CNF 拒绝 —— 但一个偶一个奇，矛盾。
  2. `live_length_ge`：活子句至少 n 个字面量。
     `live_length_eq_of_nodup`（**诚实条款**）：若再加 `cl.Nodup`（无重复字面量），
     则恰好 `cl.length = n`；不加 `Nodup` 时长度可以更大（重复字面量），只能给 ≥ n。
  3. `cnf_size_lower_sharp`：**`n · 2^(n-1) ≤ cnfSize C`**（n ≥ 1）。
     计数需要：每个偶点必须被某子句拒绝（2^(n-1) 个偶点）；全宽子句至多拒绝一个点
     ⇒ 偶点 ↪ 子句（单射）；每个子句 ≥ n 字。
  4. `sharp_cnf_n3`：n = 3 时 12 可达（引用已有 `CnfParity.cnf_bound_sharp_n3`，不重定义）。
  5. `both_sides_sharp`：DNF / CNF 两侧的紧界并列成一条。

  零 sorry / admit / 新 axiom，不用 native_decide。
-/
import PvsNP.CnfParity
import PvsNP.DnfCubeBridge
set_option linter.unusedVariables false
namespace PvsNP.CnfSharp
open PvsNP.ParityDnf PvsNP.CnfParity
variable {n : ℕ}

/-! ## 1. 活子句必须全宽 -/

/-- 子句「活」：至少被一个输入 falsify。（恒真子句是死重量，不影响语义。） -/
def LiveClause (cl : Clause n) : Prop := ∃ x : Fin n → Bool, clauseEval x cl = false

/-- **DD1 核心**：算 PARITY 的 CNF 里，每个活子句都提到全部 n 个变量。
    （漏掉变量 i ⇒ 翻 i 子句仍 false ⇒ 两个点同时被拒绝，一偶一奇，矛盾。） -/
theorem live_dim_zero_cnf
    (hd : ∀ x : Fin n → Bool, cnfEval x C = true ↔ psum x = 1)
    {cl : Clause n} (hcl : cl ∈ C) (hl : LiveClause cl) :
    ∀ i : Fin n, ∃ b : Bool, (i, b) ∈ cl := by
  obtain ⟨x, hx⟩ := hl
  exact clause_mentions_all hd hcl hx

/-- 被 falsify ⇒ 每个字面量的极性都被唯一的见证值钉死。 -/
lemma litEval_eq_false_iff {x : Fin n → Bool} {l : Lit n} :
    litEval x l = false ↔ x l.1 = !l.2 := by
  obtain ⟨i, b⟩ := l
  cases hx : x i <;> cases hb : b <;> simp [litEval, hx]

/-- **DD1 定量**：活子句至少 n 个字面量（提到 n 个不同变量）。 -/
theorem live_length_ge
    (hd : ∀ x : Fin n → Bool, cnfEval x C = true ↔ psum x = 1)
    {cl : Clause n} (hcl : cl ∈ C) (hl : LiveClause cl) : n ≤ cl.length := by
  classical
  have hall := live_dim_zero_cnf hd hcl hl
  have hinj : Function.Injective (fun i : Fin n =>
      (⟨(i, Classical.choose (hall i)),
        List.mem_toFinset.mpr (Classical.choose_spec (hall i))⟩ :
        {l : Lit n // l ∈ cl.toFinset})) := by
    intro i j heq
    exact congrArg (fun p : {l : Lit n // l ∈ cl.toFinset} => p.1.1) heq
  have h1 : n ≤ cl.toFinset.card := by
    have h2 := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at h2
    rwa [Fintype.card_coe cl.toFinset] at h2
  exact le_trans h1 (List.toFinset_card_le cl)

/-- **诚实条款**：想要「恰好 n 个字面量」必须再加 `cl.Nodup`。
    反例（不加 Nodup）：`x₀ ∨ x₀ ∨ …` 重复字面量能任意加长而不改语义。 -/
theorem live_length_eq_of_nodup
    (hd : ∀ x : Fin n → Bool, cnfEval x C = true ↔ psum x = 1)
    {cl : Clause n} (hcl : cl ∈ C) (hl : LiveClause cl) (hnd : cl.Nodup) :
    cl.length = n := by
  classical
  have hge := live_length_ge hd hcl hl
  obtain ⟨x, hx⟩ := hl
  have hfst : ∀ a ∈ cl, ∀ b ∈ cl, a.1 = b.1 → a = b := by
    intro a ha b hb hab
    have e1 : (x a.1 == a.2) = false := by simpa [litEval] using any_eq_false_imp hx ha
    have e2 : (x b.1 == b.2) = false := by simpa [litEval] using any_eq_false_imp hx hb
    rw [hab] at e1
    have h2 : a.2 = b.2 := by
      cases hxb : x b.1 <;> cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all
    exact Prod.ext hab h2
  have hnd' : (cl.map Prod.fst).Nodup := List.Nodup.map_on hfst hnd
  have hle : cl.length ≤ n := by
    have hsub : (cl.map Prod.fst).toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    rw [List.toFinset_card_of_nodup hnd', List.length_map] at hcard
    exact hcard
  omega

/-! ## 2. 偶点 ↪ 子句，得到 n · 2^(n-1) ≤ size C -/

/-- 给一个偶点挑一个 falsify 它的子句。 -/
noncomputable def pickClause (C : CNF n) (x : Fin n → Bool) : Clause n :=
  if h : ∃ cl ∈ C, clauseEval x cl = false then Classical.choose h else []

lemma pickClause_mem {C : CNF n} {x : Fin n → Bool}
    (h : ∃ cl ∈ C, clauseEval x cl = false) : pickClause C x ∈ C := by
  unfold pickClause; rw [dif_pos h]; exact (Classical.choose_spec h).1

lemma pickClause_false {C : CNF n} {x : Fin n → Bool}
    (h : ∃ cl ∈ C, clauseEval x cl = false) : clauseEval x (pickClause C x) = false := by
  unfold pickClause; rw [dif_pos h]; exact (Classical.choose_spec h).2

/-- **主计数**：`n · 2^(n-1) ≤ size C`（n ≥ 1）。 -/
theorem cnf_size_lower_sharp (hn : 0 < n) (C : CNF n)
    (hd : ∀ x : Fin n → Bool, cnfEval x C = true ↔ psum x = 1) :
    n * 2 ^ (n - 1) ≤ cnfSize C := by
  classical
  -- 每个偶点都被某个子句 falsify
  have hex : ∀ x ∈ evenSet n, ∃ cl ∈ C, clauseEval x cl = false := by
    intro x hx
    have hpx : psum x = 0 := (Finset.mem_filter.mp hx).2
    have hcx : cnfEval x C = false := by
      have h : ¬ (cnfEval x C = true) := by
        intro h'
        have h2 := (hd x).mp h'
        rw [hpx] at h2
        exact zero_ne_one h2
      simpa using h
    exact all_eq_false_imp (p := fun cl => clauseEval x cl) hcx
  have hmem : ∀ x ∈ evenSet n, pickClause C x ∈ C.toFinset := fun x hx =>
    List.mem_toFinset.mpr (pickClause_mem (hex x hx))
  -- 偶点 ↪ 子句：全宽子句至多 falsify 一个点
  have hinj : Set.InjOn (pickClause C) ↑(evenSet n) := by
    intro x hx y hy hxy
    have hfx : clauseEval x (pickClause C x) = false := pickClause_false (hex x hx)
    have hfy : clauseEval y (pickClause C x) = false := by
      rw [hxy]; exact pickClause_false (hex y hy)
    exact clause_false_unique
      (live_dim_zero_cnf hd (pickClause_mem (hex x hx)) ⟨y, hfy⟩) hfx hfy
  have hcard : ((evenSet n).image (pickClause C)).card = (evenSet n).card :=
    Finset.card_image_of_injOn hinj
  -- 每个活子句 ≥ n 字
  have hlen : ∀ cl ∈ (evenSet n).image (pickClause C), n ≤ cl.length := by
    intro cl hcl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hcl
    exact live_length_ge hd (List.mem_toFinset.mp (hmem x hx)) ⟨x, pickClause_false (hex x hx)⟩
  have hsum1 : ((evenSet n).image (pickClause C)).card * n
      ≤ ∑ cl ∈ (evenSet n).image (pickClause C), cl.length := by
    have h := Finset.card_nsmul_le_sum ((evenSet n).image (pickClause C))
      (fun cl => cl.length) n hlen
    simpa [nsmul_eq_mul] using h
  have hsub : (evenSet n).image (pickClause C) ⊆ C.toFinset := by
    intro cl hcl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hcl
    exact hmem x hx
  have hsum2 : ∑ cl ∈ (evenSet n).image (pickClause C), cl.length ≤ cnfSize C := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun cl _ _ => Nat.zero_le _)) ?_
    have heq : ∑ cl ∈ C.toFinset, cl.length = (C.dedup.map List.length).sum := by
      rw [← List.sum_toFinset (fun cl => cl.length) (l := C.dedup) (List.nodup_dedup C)]
      congr 1
      ext cl
      simp
    rw [heq, cnfSize]
    exact PvsNP.DnfCube.sublist_sum_le (fun cl : Clause n => cl.length)
      (List.dedup_sublist C)
  calc n * 2 ^ (n - 1) ≤ n * (evenSet n).card := Nat.mul_le_mul_left n (even_card_ge hn)
    _ = n * ((evenSet n).image (pickClause C)).card := by rw [hcard]
    _ = ((evenSet n).image (pickClause C)).card * n := Nat.mul_comm _ _
    _ ≤ ∑ cl ∈ (evenSet n).image (pickClause C), cl.length := hsum1
    _ ≤ cnfSize C := hsum2

/-- Bool 版（逐点等于 `parity`）。 -/
theorem cnf_size_lower_sharp_bool (hn : 0 < n) (C : CNF n)
    (h : ∀ x : Fin n → Bool, cnfEval x C = parity x) :
    n * 2 ^ (n - 1) ≤ cnfSize C := by
  refine cnf_size_lower_sharp hn C ?_
  intro x
  rw [h x]
  exact beq_iff_eq

/-! ## 3. n = 3 取等：12 可达（引用既有 `cnf_bound_sharp_n3`） -/

theorem sharp_cnf_n3 :
    cnfSize parityCNF3 = 12 ∧
    computesParity3CNF parityCNF3 = true ∧
    (∀ x : Fin 3 → Bool, cnfEval x parityCNF3 = true ↔ psum x = 1) ∧
    minCnfSize3 = 12 :=
  ⟨by decide, by decide, by decide, cnf_bound_sharp_n3⟩

/-- 下界在 n = 3 取等：3 · 2^2 = 12 = n=3 最小 CNF 的规模。 -/
theorem bound_attained_n3 : 3 * 2 ^ (3 - 1) = minCnfSize3 := by
  rw [sharp_cnf_n3.2.2.2]; norm_num

#eval (3 * 2 ^ (3 - 1), cnfSize parityCNF3, minCnfSize3, cnfSize parityDNF3)

/-! ## 4. 两侧并列 -/

/-- **两侧紧界**：DNF 与 CNF 的 PARITY 表示都满足同一字面量下界 `n · 2^(n-1)`
    （n ≥ 1；n ≥ 2 是通常的说法，这里更强一点）。 -/
theorem both_sides_sharp (hn : 0 < n) (D : DNF n) (C : CNF n)
    (hdD : ∀ x : Fin n → Bool, dnfEval x D = parity x)
    (hdC : ∀ x : Fin n → Bool, cnfEval x C = true ↔ psum x = 1) :
    n * 2 ^ (n - 1) ≤ size D ∧ n * 2 ^ (n - 1) ≤ cnfSize C :=
  ⟨PvsNP.DnfCube.dnf_size_lower_sharp hn hdD,
   cnf_size_lower_sharp hn C hdC⟩

#print axioms live_dim_zero_cnf
#print axioms live_length_ge
#print axioms live_length_eq_of_nodup
#print axioms cnf_size_lower_sharp
#print axioms sharp_cnf_n3
#print axioms both_sides_sharp
end PvsNP.CnfSharp
