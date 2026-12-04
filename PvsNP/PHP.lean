/-
  PvsNP/PHP.lean

  ## 鸽巢原理（PHP）的 Resolution 代价 —— 证明复杂度的第一个真下界测试场

  `PvsNP/ProofAnalysis.lean` 给了 Resolution 的语法/语义/可靠性（`no_refutation_of_sat`），
  但那里所有下界都只是**具名 Prop**（`PolyBoundedRefutation` 还注明「一般情形为假」）。
  本文件把「下界」第一次落到一个**具体的公式族**上：鸽巢原理 `php n`。

  §1  编码：`phpVar p h := Nat.pair p h`（全局单射），
      `php n` = 「n+1 只鸽子、n 个洞」的标准 CNF：
        * 每只鸽子至少一个洞：`(p,0) ∨ … ∨ (p,n-1)`（长度 n）；
        * 每个洞至多一只鸽子：对每对 `p < q`、每个洞 h，`¬(p,h) ∨ ¬(q,h)`。
  §2  **`php_unsat`**：`¬ Satisfiable (php n)`。证明是纯组合：
      赋值 ⇒ 每只鸽子选一个洞（`Nat.find` 取最小洞）⇒ `Fin (n+1) → Fin n` 的鸽笼碰撞
      （`Fintype.exists_ne_map_eq_of_card_lt`）⇒ 对应的「至多一只鸽子」子句被证伪。
  §3  **非空真**（不做这一步，下面的下界全是空真）：`php 1` 有一条 2 步反驳
      `phpOneProof`，`proofSize = 6`。这同时说明 `6 ≤ proofSize` 这条下界**是紧的**（n = 1 时取等）。
  §4  **下界（本文件能真证到的部分）**：
      * `proofSize_ge_two_of_refutation`：**任意** CNF 的任意反驳都 `proofSize ≥ 2`
        （每条合法步左右句都非空，故单步 ≥ 2 个符号）；
      * `php_refutation_length_ge_three`：`n ≥ 2` 时 `php n` 的任何反驳都 ≥ 3 步
        （空句的父句在 pivot 上「单变量化」，而 `php n` 的公理没有单变量子句 ⇒ 父句必须是派生的，
         且左右父句不同 ⇒ 至少 3 步）；
      * `php_proofSize_ge_six`：`n ≥ 2` 时 `proofSize π ≥ 6`（3 步 × 每步 ≥ 2 符号）。
      * `php_no_short_refutation`：任务书要求的**最小可信版本**：`proofSize π ≤ 1 ⇒ 不是反驳`。
  §5  **真缺口（只登记，不证）**：
      * `PHPLinearLowerBound : Prop := ∀ n π, IsRefutation π (php n) → n ≤ proofSize π`
        —— 线性下界，本文件未达（记成具名目标）；
      * `HakenLowerBound : Prop := ∀ n π, IsRefutation π (php n) → 2 ^ (n / 20) ≤ proofSize π`
        —— **Haken 1985 的指数下界，本仓库未形式化**。这是真缺口，不是本文件的定理。

  口径说明：全部沿用 `ProofAnalysis.lean` 的 `Lit = ℕ × Bool`、`Clause = List Lit`、
  `proofSize` = 总符号数、`IsRefutation` = 合法派生 + 末句为空。
  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.ProofAnalysis
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

namespace PvsNP.PHP

open PvsNP.ProofAnalysis

/-! ## §1 编码 -/

/-- 命题变元编号：「鸽子 `p` 在洞 `h`」= `Nat.pair p h`（Cantor 配对，全局单射）。 -/
def phpVar (p h : ℕ) : ℕ := Nat.pair p h

/-- `phpVar` 单射（逐分量）。 -/
theorem phpVar_inj {p h q k : ℕ} (he : phpVar p h = phpVar q k) : p = q ∧ h = k :=
  Nat.pair_eq_pair.mp he

/-- 鸽子 `p` 的「至少一个洞」子句：`(p,0) ∨ … ∨ (p,n-1)`。 -/
def pigeonClause (n p : ℕ) : Clause :=
  (List.range n).map (fun h => (phpVar p h, true))

/-- 洞 `h` 的「至多一只鸽子」子句：`¬(p,h) ∨ ¬(q,h)`。 -/
def holeClause (p q h : ℕ) : Clause :=
  [(phpVar p h, false), (phpVar q h, false)]

/-- `php n`：n+1 只鸽子放进 n 个洞的标准 CNF 编码。 -/
def php (n : ℕ) : CNF :=
  -- 每只鸽子至少一个洞
  (List.range (n + 1)).map (pigeonClause n) ++
  -- 每个洞至多一只鸽子
  (List.range n).flatMap (fun h =>
    (List.range (n + 1)).flatMap (fun p =>
      ((List.range (n + 1)).filter (fun q => decide (p < q))).map
        (fun q => holeClause p q h)))

/-- 鸽子子句在 `php n` 中。 -/
theorem pigeonClause_mem_php {n p : ℕ} (hp : p < n + 1) : pigeonClause n p ∈ php n :=
  List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)

/-- 「洞-对」子句在 `php n` 中（要求 `p < q`、`h < n`、`p,q` 在范围内）。 -/
theorem holeClause_mem_php {n p q h : ℕ} (hp : p < n + 1) (hq : q < n + 1)
    (hlt : p < q) (hh : h < n) : holeClause p q h ∈ php n := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh, ?_⟩
  refine List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, ?_⟩
  refine List.mem_map.mpr ⟨q, ?_, rfl⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hq, by simp [hlt]⟩

/-! ## §2 不可满足性（鸽笼原理本体） -/

/-- 同一洞上两只鸽子（都被满足）会使「至多一只鸽子」子句被证伪。 -/
theorem not_clauseSat_holeClause {σ : ℕ → Bool} {p q h : ℕ}
    (hp : σ (phpVar p h) = true) (hq : σ (phpVar q h) = true) :
    ¬ ClauseSat (holeClause p q h) σ := by
  rintro ⟨l, hl, hsl⟩
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · exact Bool.false_ne_true (hsl.symm.trans hp)
  · exact Bool.false_ne_true (hsl.symm.trans hq)

/-- **`php n` 不可满足**（鸽笼原理）。
赋值 ⇒ 每只鸽子取一个被满足的洞（`Nat.find`）⇒ `Fin (n+1) → Fin n` 有碰撞
⇒ 碰撞的两只鸽子落在同一洞，与「至多一只鸽子」子句矛盾。 -/
theorem php_unsat (n : ℕ) : ¬ Satisfiable (php n) := by
  classical
  rintro ⟨σ, hσ⟩
  -- 每只鸽子 p 都有一个被满足的洞 h < n
  have hex : ∀ p : Fin (n + 1), ∃ h : ℕ, h < n ∧ σ (phpVar p.val h) = true := by
    intro p
    have hmem : pigeonClause n p.val ∈ php n := pigeonClause_mem_php p.isLt
    obtain ⟨l, hl, hsl⟩ := hσ _ hmem
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
    exact ⟨h, List.mem_range.mp hh, hsl⟩
  -- 取「最小洞」，得到 Fin (n+1) → Fin n 的映射
  let f : Fin (n + 1) → Fin n :=
    fun p => ⟨Nat.find (hex p), (Nat.find_spec (hex p)).1⟩
  -- 鸽笼碰撞
  obtain ⟨a, b, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (α := Fin (n + 1)) (β := Fin n) f (by simp)
  have hab : a.val ≠ b.val := fun h => hne (Fin.ext h)
  -- 两只鸽子在洞 h 上都被满足
  have hvaleq : Nat.find (hex a) = Nat.find (hex b) := congrArg Fin.val heq
  have ha : σ (phpVar a.val (Nat.find (hex a))) = true := (Nat.find_spec (hex a)).2
  have hb : σ (phpVar b.val (Nat.find (hex a))) = true := by
    have h := (Nat.find_spec (hex b)).2
    rw [← hvaleq] at h
    exact h
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · exact not_clauseSat_holeClause ha hb
      (hσ _ (holeClause_mem_php a.isLt b.isLt hlt (f a).isLt))
  · exact not_clauseSat_holeClause hb ha
      (hσ _ (holeClause_mem_php b.isLt a.isLt hgt (f a).isLt))

/-! ## §3 非空真：`php 1` 有 2 步反驳，`proofSize = 6`

不做这一步，§4 的下界全可能是空真的（「没有反驳」当然「没有短反驳」）。
`php 1` = 2 只鸽子 1 个洞：`(x₀)`、`(x₁)`、`(¬x₀ ∨ ¬x₁)`，两步归结即空。

⚠️ 边界：这里只机检了 n = 1 的非空真（下界 6 恰在此取等）。
`n ≥ 2` 时「`php n` 有反驳」依赖 Resolution 完备性（本仓库未形式化），
故 §4 对 n ≥ 2 的下界在该口径下**逻辑上仍可能是空真的** —— 数学上非空（PHP 可反驳
且 Haken 下界是著名真定理），但本仓库没证这一步。不掩盖。 -/

/-- 第一步：`(x₀)` 与 `(¬x₀ ∨ ¬x₁)` 消 `x₀`，得 `(¬x₁)`。 -/
def phpOneStepA : ResStep :=
  { pivot := phpVar 0 0
    left := [(phpVar 0 0, true)]
    right := [(phpVar 0 0, false), (phpVar 1 0, false)]
    out := [(phpVar 1 0, false)] }

/-- 第二步：`(x₁)` 与 `(¬x₁)` 消 `x₁`，得空句。 -/
def phpOneStepB : ResStep :=
  { pivot := phpVar 1 0
    left := [(phpVar 1 0, true)]
    right := [(phpVar 1 0, false)]
    out := [] }

/-- `php 1` 的 2 步反驳。 -/
def phpOneProof : ResProof := [phpOneStepA, phpOneStepB]

/-- **`php 1` 可反驳**（非空真实例）：`phpOneProof` 是 `php 1` 的合法反驳。 -/
theorem php_one_refutable : IsRefutation phpOneProof (php 1) :=
  isRefutationB_iff _ _ |>.mp (by decide)

/-- 该反驳的规模正好 6（≤ 6 的下界在 n = 1 处取等）。 -/
theorem php_one_proofSize : proofSize phpOneProof = 6 := by decide

/-- 下界 6 是**紧**的：`php 1` 有一条规模恰好 6 的反驳（故不能把常数压到 6 以下）。 -/
theorem php_bound_six_tight : IsRefutation phpOneProof (php 1) ∧ proofSize phpOneProof = 6 :=
  ⟨php_one_refutable, php_one_proofSize⟩

/-- 每条合法步至少占 2 个符号（左右父句各至少 1 个 pivot 字面量）。 -/
theorem two_le_step_size {s : ResStep} (h : s.Legal) :
    2 ≤ s.left.length + s.right.length + s.out.length := by
  have hl : 0 < s.left.length := List.length_pos_of_mem h.1
  have hr : 0 < s.right.length := List.length_pos_of_mem h.2.2.1
  omega

/-- 合法派生中每一步都合法（`ValidFrom` 的逐步展开）。 -/
theorem validFrom_legal_of_mem {avail : CNF} {steps : List ResStep} (hv : ValidFrom avail steps) :
    ∀ s ∈ steps, s.Legal := by
  induction steps generalizing avail with
  | nil => intro s hs; simp at hs
  | cons t rest ih =>
      obtain ⟨hleg, -, -, hvrest⟩ := hv
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hleg
      · exact ih hvrest s hmem

/-- `a ∈ l` ⇒ `a ≤ l.sum`（自然数列表）。 -/
theorem le_sum_of_mem : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.sum
  | [], a, h => by simp at h
  | b :: t, a, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · simp
      · have ih := le_sum_of_mem hmem
        simp only [List.sum_cons]
        omega

/-- **任意 CNF 的任意反驳 `proofSize ≥ 2`**（最基础的下界，与公式无关）。 -/
theorem proofSize_ge_two_of_refutation {φ : CNF} {π : ResProof}
    (h : IsRefutation π φ) : 2 ≤ proofSize π := by
  obtain ⟨s, hmem, hout⟩ := mem_of_lastOut h.2
  have hleg : s.Legal := validFrom_legal_of_mem h.1 s hmem
  have hsize : 2 ≤ s.left.length + s.right.length + s.out.length := two_le_step_size hleg
  have hstep : s.left.length + s.right.length + s.out.length ≤ proofSize π := by
    have := le_sum_of_mem (l := π.map (fun s => s.left.length + s.right.length + s.out.length))
      (List.mem_map.mpr ⟨s, hmem, rfl⟩)
    simpa [proofSize] using this
  omega

/-- 合法派生中任何一步的父句都在「公理 ∪ 全部派生句」里。 -/
theorem validFrom_parents_mem {avail : CNF} {steps : List ResStep} (hv : ValidFrom avail steps) :
    ∀ s ∈ steps,
      s.left ∈ avail ++ steps.map ResStep.out ∧
      s.right ∈ avail ++ steps.map ResStep.out := by
  induction steps generalizing avail with
  | nil => intro s hs; simp at hs
  | cons t rest ih =>
      obtain ⟨hleg, hl, hr, hvrest⟩ := hv
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨List.mem_append_left _ hl, List.mem_append_left _ hr⟩
      · have := ih hvrest s hs'
        exact ⟨by simpa [List.append_assoc, List.map_cons] using this.1,
               by simpa [List.append_assoc, List.map_cons] using this.2⟩

/-! ## §4 下界：`php` 没有 1 步反驳，`n ≥ 2` 时至少 3 步 / 6 个符号 -/

/-- 「子句的全部字面量都在变元 `v` 上」（pivot 单变量化后的形状）。 -/
def AllOnVar (v : ℕ) (c : Clause) : Prop := ∀ l ∈ c, l.1 = v

/-- 鸽子子句不是单变量子句（`(p,0)` 与 `(p,1)` 是两个不同变元，`n ≥ 2`）。 -/
theorem pigeonClause_not_all_on_var {n v p : ℕ} (hn : 2 ≤ n)
    (hv : AllOnVar v (pigeonClause n p)) : False := by
  have hp0 : 0 < n := by omega
  have hp1 : 1 < n := by omega
  have h0 : (phpVar p 0, true) ∈ pigeonClause n p :=
    List.mem_map.mpr ⟨0, List.mem_range.mpr hp0, rfl⟩
  have h1 : (phpVar p 1, true) ∈ pigeonClause n p :=
    List.mem_map.mpr ⟨1, List.mem_range.mpr hp1, rfl⟩
  have e0 : phpVar p 0 = phpVar p 1 := (hv _ h0).trans (hv _ h1).symm
  have := (phpVar_inj e0).2
  omega

/-- 洞-对子句不是单变量子句（`(p,h)` 与 `(q,h)` 是两个不同变元，`p < q`）。 -/
theorem holeClause_not_all_on_var {v p q h : ℕ} (hpq : p < q)
    (hv : AllOnVar v (holeClause p q h)) : False := by
  have h0 : (phpVar p h, false) ∈ holeClause p q h := by simp [holeClause]
  have h1 : (phpVar q h, false) ∈ holeClause p q h := by simp [holeClause]
  have e0 : phpVar p h = phpVar q h := (hv _ h0).trans (hv _ h1).symm
  have := (phpVar_inj e0).1
  omega

/-- `n ≥ 2` 时，`php n` 的公理里**没有**单变量子句。 -/
theorem php_no_all_on_var {n v : ℕ} (hn : 2 ≤ n) {c : Clause}
    (hc : c ∈ php n) (hv : AllOnVar v c) : False := by
  rcases List.mem_append.mp hc with hA | hB
  · obtain ⟨p, -, hpc⟩ := List.mem_map.mp hA
    exact pigeonClause_not_all_on_var hn (hpc ▸ hv)
  · obtain ⟨h, -, h1mem⟩ := List.mem_flatMap.mp hB
    obtain ⟨p, -, h2mem⟩ := List.mem_flatMap.mp h1mem
    obtain ⟨q, hq, hqc⟩ := List.mem_map.mp h2mem
    have hpq : p < q := by simpa using (List.mem_filter.mp hq).2
    exact holeClause_not_all_on_var hpq (hqc ▸ hv)

/-- 末步结论为空 ⇒ 两个父句的全部字面量都在 pivot 变元上（归结句必须为空）。 -/
theorem allOnVar_of_lastOut_nil {s : ResStep} (hleg : s.Legal) (hout : s.out = []) :
    AllOnVar s.pivot s.left ∧ AllOnVar s.pivot s.right := by
  -- 归结句 ⊆ 空句 ⇒ 归结句为空 ⇒ 两侧去掉 pivot 后无字面量
  have hres : s.resolventLits = [] := by
    cases hrl : s.resolventLits with
    | nil => rfl
    | cons x t =>
      exfalso
      have hx : x ∈ s.resolventLits := by rw [hrl]; simp
      have hm := (List.all_eq_true.mp hleg.2.2.2.2) x hx
      rw [hout] at hm
      simp at hm
  have hap : s.left.filter (fun l => decide (l.1 ≠ s.pivot)) ++
      s.right.filter (fun l => decide (l.1 ≠ s.pivot)) = [] := by
    simpa [ResStep.resolventLits] using hres
  obtain ⟨hlf, hrf⟩ := List.append_eq_nil_iff.mp hap
  have go : ∀ c : Clause, c.filter (fun l => decide (l.1 ≠ s.pivot)) = [] →
      AllOnVar s.pivot c := by
    intro c hc l hl
    by_contra hne
    have hmemf : l ∈ c.filter (fun l => decide (l.1 ≠ s.pivot)) := by
      simp [List.mem_filter, hl, hne]
    rw [hc] at hmemf
    exact List.not_mem_nil hmemf
  exact ⟨go s.left hlf, go s.right hrf⟩

/-- 两个互异元素的成员 ⇒ 长度 ≥ 2。 -/
theorem two_le_length_of_two_mem {α : Type*} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  match l with
  | [] => simp at ha
  | [_] =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hne
  | _ :: _ :: _ => simp

/-- 三元素互异 ⇒ 长度 ≥ 3。 -/
theorem length_ge_three_of_three_mem {α : Type*} :
    ∀ {l : List α} {a b c : α}, a ∈ l → b ∈ l → c ∈ l →
      a ≠ b → a ≠ c → b ≠ c → 3 ≤ l.length
  | [], _, _, _, ha, _, _, _, _, _ => by simp at ha
  | x :: t, a, b, c, ha, hb, hc, hab, hac, hbc => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · have hbt : b ∈ t := by
          rcases List.mem_cons.mp hb with h | h
          · exact absurd h.symm hab
          · exact h
        have hct : c ∈ t := by
          rcases List.mem_cons.mp hc with h | h
          · exact absurd h.symm hac
          · exact h
        have := two_le_length_of_two_mem hbt hct hbc
        simp only [List.length_cons]; omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have hct : c ∈ t := by
            rcases List.mem_cons.mp hc with h | h
            · exact absurd h.symm hbc
            · exact h
          have := two_le_length_of_two_mem ha' hct hac
          simp only [List.length_cons]; omega
        · rcases List.mem_cons.mp hc with rfl | hc'
          · have := two_le_length_of_two_mem ha' hb' hab
            simp only [List.length_cons]; omega
          · have := length_ge_three_of_three_mem ha' hb' hc' hab hac hbc
            simp only [List.length_cons]; omega

/-- **`n ≥ 2` 时任何 `php n` 的反驳至少 3 步。**
理由：末步父句若为公理则与 `php_no_all_on_var` 矛盾 ⇒ 两个父句都是更早的派生句；
左右父句因 pivot 极性不同而不相等 ⇒ 至少两个不同派生步 + 末步。 -/
theorem php_refutation_length_ge_three {n : ℕ} (hn : 2 ≤ n) {π : ResProof}
    (h : IsRefutation π (php n)) : 3 ≤ π.length := by
  obtain ⟨s, hmem, hout⟩ := mem_of_lastOut h.2
  have hleg : s.Legal := validFrom_legal_of_mem h.1 s hmem
  obtain ⟨hall_left, hall_right⟩ := allOnVar_of_lastOut_nil hleg hout
  have hpar := validFrom_parents_mem h.1 s hmem
  have hleft_notin : s.left ∉ php n := fun hc => php_no_all_on_var hn hc hall_left
  have hright_notin : s.right ∉ php n := fun hc => php_no_all_on_var hn hc hall_right
  have hleft_derived : ∃ t ∈ π, t.out = s.left := by
    rcases List.mem_append.mp hpar.1 with hin | hin
    · exact absurd hin hleft_notin
    · obtain ⟨t, htmem, ht⟩ := List.mem_map.mp hin
      exact ⟨t, htmem, ht⟩
  have hright_derived : ∃ t ∈ π, t.out = s.right := by
    rcases List.mem_append.mp hpar.2 with hin | hin
    · exact absurd hin hright_notin
    · obtain ⟨t, htmem, ht⟩ := List.mem_map.mp hin
      exact ⟨t, htmem, ht⟩
  obtain ⟨t1, ht1mem, ht1⟩ := hleft_derived
  obtain ⟨t2, ht2mem, ht2⟩ := hright_derived
  -- 左右父句不同（pivot 正文字只在左边）
  have hlr : s.left ≠ s.right := by
    intro he
    have hnot := hleg.2.2.2.1
    rw [← he] at hnot
    exact hnot hleg.1
  have ht12 : t1 ≠ t2 := by
    intro he
    exact hlr (by rw [← ht1, ← ht2, he])
  have ht1s : t1 ≠ s := by
    intro he
    have h1 := hleg.1
    rw [← ht1, he, hout] at h1
    exact List.not_mem_nil h1
  have ht2s : t2 ≠ s := by
    intro he
    have h1 := hleg.2.2.1
    rw [← ht2, he, hout] at h1
    exact List.not_mem_nil h1
  exact length_ge_three_of_three_mem ht1mem ht2mem hmem ht12 ht1s ht2s

/-- **`n ≥ 2` 时 `php n` 的任何反驳 `proofSize ≥ 6`**（3 步 × 每步 ≥ 2 符号）。 -/
theorem php_proofSize_ge_six {n : ℕ} (hn : 2 ≤ n) {π : ResProof}
    (h : IsRefutation π (php n)) : 6 ≤ proofSize π := by
  have hlen := php_refutation_length_ge_three hn h
  have hsteps : ∀ s ∈ π, 2 ≤ s.left.length + s.right.length + s.out.length :=
    fun s hs => two_le_step_size (validFrom_legal_of_mem h.1 s hs)
  have hsum : ∀ l : List ResStep,
      (∀ s ∈ l, 2 ≤ s.left.length + s.right.length + s.out.length) →
      2 * l.length ≤ (l.map (fun s => s.left.length + s.right.length + s.out.length)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons s t ih =>
        intro hh
        have hs : 2 ≤ s.left.length + s.right.length + s.out.length := hh s (by simp)
        have ht : ∀ x ∈ t, 2 ≤ x.left.length + x.right.length + x.out.length :=
          fun x hx => hh x (List.mem_cons_of_mem _ hx)
        have := ih ht
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
  have := hsum π hsteps
  have hdef : proofSize π =
      (π.map (fun s => s.left.length + s.right.length + s.out.length)).sum := rfl
  omega

/-- **任务书要求的最小可信版本**：`proofSize ≤ 1` 的证明不可能是 `php n` 的反驳。 -/
theorem php_no_short_refutation {n : ℕ} (hn : 2 ≤ n) {π : ResProof}
    (hsize : proofSize π ≤ 1) : ¬ IsRefutation π (php n) := by
  intro h
  have hsix := php_proofSize_ge_six hn h
  omega

/-- 更强的无名版本（不依赖 n ≥ 2，也不依赖 `php` 的具体形状）：任何 `proofSize ≤ 1` 的证明不是反驳。 -/
theorem no_one_step_refutation {φ : CNF} {π : ResProof} (hsize : proofSize π ≤ 1) :
    ¬ IsRefutation π φ := by
  intro h
  have htwo := proofSize_ge_two_of_refutation h
  omega

/-! ## §5 真缺口（只登记，不证）

下面的两个 `Prop` 是**未证目标**，不是本文件的定理。特别是 Haken 定理：
Resolution 反驳 PHP 需要指数长度（`2^Ω(n)`），1985 年结果，本仓库没有形式化。
§4 能真证到的只是「≥ 6 个符号」（n ≥ 2），与指数界差得很远 —— 这是诚实的边界。 -/

/-- **未证**：线性下界 `proofSize π ≥ n`。§4 只证到常数 6。 -/
def PHPLinearLowerBound : Prop :=
  ∀ (n : ℕ) (π : ResProof), IsRefutation π (php n) → n ≤ proofSize π

/-- 任务书里的名字 `php_requires_many_steps`（= `PHPLinearLowerBound`，**未证**）。 -/
def php_requires_many_steps : Prop := PHPLinearLowerBound

/-- **未证（Haken 1985）**：Resolution 反驳鸽巢原理需要指数规模。
按任务书取 `2^(n/20)` 的形状。本仓库**未形式化**，不要当定理引用。 -/
def HakenLowerBound : Prop :=
  ∀ (n : ℕ) (π : ResProof), IsRefutation π (php n) → 2 ^ (n / 20) ≤ proofSize π

/-! ## §6 `#eval` 实测 -/

-- 1) `php 2`（3 只鸽子 2 个洞）的子句数：3 条鸽子子句 + 2×3 = 6 条洞-对子句 = 9
#eval (php 2).length
-- 2) `php 2` 的总符号数（所有子句字面量之和）：3×2 + 6×2 = 18
#eval ((php 2).map List.length).sum
-- 3) `php 3`（4 只鸽子 3 个洞）：4 + 3×6 = 22 条子句，4×3 + 18×2 = 48 个符号
#eval ((php 3).length, ((php 3).map List.length).sum)
-- 4) 一条 1 步「假反驳」：拿两条鸽子子句硬消 `(0,0)`（pivot 在右句里是正文字，不合法）
def bogusPhpProof : ResProof :=
  [{ pivot := phpVar 0 0, left := pigeonClause 2 0, right := pigeonClause 2 1, out := [] }]
#eval isRefutationB bogusPhpProof (php 2)
-- 5) 真反驳：`php 1` 的 2 步反驳判 true，规模 6（恰等于 §4 的常数下界 ⇒ 紧）
#eval isRefutationB phpOneProof (php 1)
#eval proofSize phpOneProof
-- 6) 交叉：`php 1` 的证明套到 `php 2` 上（公理对不上）→ false
#eval isRefutationB phpOneProof (php 2)
-- 7) 变元编号：phpVar 0 0 = 0, phpVar 1 0 = 2（Cantor 配对）
#eval (phpVar 0 0, phpVar 1 0, phpVar 2 1)

end PvsNP.PHP
