/-
  PvsNP/HakenStandardize.lean — weakening 的定点标准化：做成了什么、做不到什么
  ## 结论
  * **做成（§1–§4、§7）**：`stdStep` 把结论换成恰好归结句（`dedup` 防重复字面量抬规模），
    `stdProof` 逐点应用。机检：每步仍 `Legal`；规模不增；末句仍空；标准子句是原子句的
    子集（`clausesOf_stdProof_sub`），故 `hvars`/`hwidth` 自动搬过去（`stdProof_vars_width`）。
    更强的正面结果：**无 weakening 时 `hvars` 自动成立**（`vars_of_noWeakening`，归结不引入
    新变元），主定理 `php_size_lower_noDrop_noWeakening` 因此**不收 hvars**：`2^(n/4) ≤ proofSize π`。
  * **做不到（§5–§6 机检反例）**：`ValidFrom` 不保（`gap_witness_std_invalid`）——父句引用会
    失配，所以 `stdProof π` 一般不是原公式的反驳。`hvars`/`hwidth` 也**不能**一般地推出：任何
    `php n` 反驳前面接一条「尾部污染」步（结论 = 归结句 ++ `n+1` 个窗口外变元）仍合法
    （`pad_prefix_refutable`），但有越窗变元、宽 > n；那些变元任何限制都不掉，
    `wideSet (n-1) = univ`，`|wideSet| = 3^v > 2^n·3^(v-n) = B`，**`hB` 必假**
    （`hB_fails_of_pad`，n ≥ 1 含 n = 8）。所以「任意反驳的 hB」是假命题，`hwidth` 也必须留。
  零 sorry / 零 admit / 零新增 axiom；只读 import `HakenSpaceV4`、`ResolutionWidth`。
-/
import PvsNP.HakenSpaceV4
import PvsNP.ResolutionWidth
set_option linter.unusedVariables false
namespace PvsNP.HakenStandardize
open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure (clausesOf wideSet)
open PvsNP.ResolutionWidth (clauseWidth clauseVars)
open PvsNP.HakenSpaceV4 (vOf iotaOf4 rhoOf4)

/-! ## §1 标准步 / 标准证明 -/
/-- 一步的符号数（与 `proofSize` 的口径一致：左 + 右 + 结论）。 -/
def stepSize (s : ResStep) : ℕ := s.left.length + s.right.length + s.out.length
/-- **标准步**：结论句换成**恰好的**归结句（去 weakening；`dedup` 防止重复字面量
把规模抬上去）。 -/
def stdStep (s : ResStep) : ResStep := { s with out := s.resolventLits.dedup }
/-- **标准证明**：逐点标准化。 -/
def stdProof (π : ResProof) : ResProof := π.map stdStep
@[simp] theorem stdStep_out (s : ResStep) : (stdStep s).out = s.resolventLits.dedup := rfl
@[simp] theorem stdStep_left (s : ResStep) : (stdStep s).left = s.left := rfl
@[simp] theorem stdStep_right (s : ResStep) : (stdStep s).right = s.right := rfl
@[simp] theorem stdStep_pivot (s : ResStep) : (stdStep s).pivot = s.pivot := rfl
theorem proofSize_eq_sum_stepSize (π : ResProof) : proofSize π = (π.map stepSize).sum := rfl
/-- `a` 无重复、逐字面量都在 `b` 里 ⇒ `a` 不长于 `b`。 -/
theorem length_le_of_nodup_subset {a b : List Lit} (hnd : a.Nodup)
    (h : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc a.toFinset.card ≤ b.toFinset.card := Finset.card_le_card (fun x hx => by
        rw [List.mem_toFinset] at hx ⊢
        exact h x hx)
    _ ≤ b.length := List.toFinset_card_le b
/-- **单步规模不增**（要 `Legal`：结论是归结句的超集，故不比它短）。 -/
theorem stepSize_stdStep_le {s : ResStep} (h : s.Legal) : stepSize (stdStep s) ≤ stepSize s := by
  have hlen : s.resolventLits.dedup.length ≤ s.out.length :=
    length_le_of_nodup_subset (List.nodup_dedup _)
      (fun x hx => h.mem_out ((List.mem_dedup).mp hx))
  unfold stepSize
  rw [stdStep_out, stdStep_left, stdStep_right]
  omega
/-- **整证明规模不增**。 -/
theorem proofSize_stdProof_le_of_legal {π : ResProof} (hleg : ∀ s ∈ π, s.Legal) : proofSize (stdProof π) ≤ proofSize π := by
  have h : (π.map (fun s => stepSize (stdStep s))).sum ≤ (π.map stepSize).sum := by
    revert hleg
    induction π with
    | nil => intro _; simp
    | cons s t ih =>
        intro hleg
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (stepSize_stdStep_le (hleg s (by simp)))
          (ih (fun u hu => hleg u (by simp [hu])))
  rw [proofSize_eq_sum_stepSize, proofSize_eq_sum_stepSize]
  simpa [stdProof, List.map_map, Function.comp_def] using h
theorem proofSize_stdProof_le {φ : CNF} {π : ResProof} (href : IsRefutation π φ) : proofSize (stdProof π) ≤ proofSize π :=
  proofSize_stdProof_le_of_legal (fun s hs => by
    obtain ⟨hvalid, -⟩ := href
    exact PvsNP.HakenIterate.legal_of_mem hvalid hs)

/-! ## §2 局部合法性：每一步仍合法 -/
/-- **标准步保持 `Legal`**：pivot 的四个条件一字未动，最后一条变成平凡的
`resolventLits ⊆ resolventLits.dedup`。 -/
theorem stdStep_legal {s : ResStep} (h : s.Legal) : (stdStep s).Legal := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hres : (stdStep s).resolventLits = s.resolventLits := rfl
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [hres]
  exact List.all_eq_true.mpr (fun l hl => by
    simp only [decide_eq_true_eq]
    exact (List.mem_dedup).mpr hl)
/-- 合法步的结论是空句 ⇒ 归结句本身就是空句（`resolventLits ⊆ out = []`）。 -/
theorem resolventLits_eq_nil_of_out_nil {s : ResStep} (h : s.Legal) (hout : s.out = []) : s.resolventLits = [] := by
  cases hres : s.resolventLits with
  | nil => rfl
  | cons l ls =>
      have hm : l ∈ s.out := h.mem_out (by rw [hres]; exact List.mem_cons_self)
      rw [hout] at hm
      simp at hm
/-- 非空证明前面接一步，`lastOut` 不变。 -/
theorem lastOut_cons_of_ne_nil {s : ResStep} {π : ResProof} (h : π ≠ []) : ResProof.lastOut (s :: π) = ResProof.lastOut π := by
  cases π with
  | nil => exact absurd rfl h
  | cons t rest => rfl
/-- **末句仍是空句**：标准化的最后一步结论仍为 `[]`。 -/
theorem stdProof_lastOut {φ : CNF} {π : ResProof} (href : IsRefutation π φ) : (stdProof π).lastOut = some [] := by
  obtain ⟨hvalid, hlast⟩ := href
  have hmap : (stdProof π).lastOut = (π.getLast?).map (fun c => (stdStep c).out) := by
    simp [stdProof, ResProof.lastOut, List.getLast?_map, Option.map_map, Function.comp_def]
  obtain ⟨c, hc, hcout⟩ : ∃ c, π.getLast? = some c ∧ c.out = [] := by
    have hlast' : π.getLast?.map ResStep.out = some [] := hlast
    obtain ⟨c, hc, hcout⟩ := Option.map_eq_some_iff.mp hlast'
    exact ⟨c, hc, hcout⟩
  have hmem : c ∈ π := by
    rw [List.getLast?_eq_some_iff] at hc
    obtain ⟨pre, rfl⟩ := hc
    simp
  have hleg : c.Legal := PvsNP.HakenIterate.legal_of_mem hvalid hmem
  have hres : c.resolventLits = [] := resolventLits_eq_nil_of_out_nil hleg hcout
  rw [hmap, hc]
  simp [stdStep, hres]

/-! ## §3 子句级别的收缩：标准子句 ⊆ 原子句 -/
/-- 原证明每步合法时，标准证明的每条子句都有原证明的子句作为超集。 -/
theorem clausesOf_stdProof_sub {π : ResProof} (hleg : ∀ s ∈ π, s.Legal) : ∀ c ∈ clausesOf (stdProof π), ∃ d ∈ clausesOf π, ∀ l ∈ c, l ∈ d := by
  induction π with
  | nil => intro c hc; simp [clausesOf, stdProof] at hc
  | cons s t ih =>
      have hleg_t : ∀ u ∈ t, u.Legal := fun u hu => hleg u (by simp [hu])
      have ih' := ih hleg_t
      intro c hc
      have hcases : c = (stdStep s).left ∨ c = (stdStep s).right ∨ c = (stdStep s).out
          ∨ c ∈ clausesOf (stdProof t) := by
        simpa [clausesOf, stdProof] using hc
      rcases hcases with rfl | rfl | rfl | hc
      · exact ⟨s.left, by simp [clausesOf], fun l hl => by simpa using hl⟩
      · exact ⟨s.right, by simp [clausesOf], fun l hl => by simpa using hl⟩
      · exact ⟨s.out, by simp [clausesOf],
          fun l hl => (hleg s (by simp)).mem_out ((List.mem_dedup).mp (by simpa using hl))⟩
      · obtain ⟨d, hd, hsub⟩ := ih' c hc
        exact ⟨d, by simp [clausesOf, hd], hsub⟩
/-- 逐字面量包含 ⇒ 宽度不增。 -/
theorem clauseWidth_le_of_litsub {c d : Clause} (h : ∀ l ∈ c, l ∈ d) : clauseWidth c ≤ clauseWidth d :=
  PvsNP.ResolutionWidth.clauseWidth_mono h
/-- **`hvars`/`hwidth` 从原证明搬到标准证明**（子句只会变短）。 -/
theorem stdProof_vars_width {v n : ℕ} {π : ResProof} (hleg : ∀ s ∈ π, s.Legal)
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < v)
    (hwidth : ∀ c ∈ clausesOf π, clauseWidth c ≤ n) :
    (∀ c ∈ clausesOf (stdProof π), ∀ l ∈ c, l.1 < v) ∧
      ∀ c ∈ clausesOf (stdProof π), clauseWidth c ≤ n := by
  refine ⟨?_, ?_⟩
  · intro c hc l hl
    obtain ⟨d, hd, hsub⟩ := clausesOf_stdProof_sub hleg c hc
    exact hvars d hd l (hsub l hl)
  · intro c hc
    obtain ⟨d, hd, hsub⟩ := clausesOf_stdProof_sub hleg c hc
    exact le_trans (clauseWidth_le_of_litsub hsub) (hwidth d hd)

/-! ## §4 无 weakening 的标准形：`hvars` 自动成立 -/
/-- **无 weakening**：每一步的结论都是恰好的归结句。 -/
def NoWeakening (π : ResProof) : Prop := ∀ s ∈ π, s.out = s.resolventLits
/-- **非空真实例**：`php 1` 的标准反证 `phpOneProof` 就是无 weakening 的
（故 `NoWeakening` 接口不空）。 -/
theorem phpOneProof_noWeakening : NoWeakening PvsNP.PHP.phpOneProof := by
  intro s hs
  simp only [PvsNP.PHP.phpOneProof, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> decide
/-- 归结句的字面量必来自某个父句。 -/
theorem mem_of_mem_resolventLits {s : ResStep} {l : Lit} (h : l ∈ s.resolventLits) : l ∈ s.left ∨ l ∈ s.right := by
  unfold ResStep.resolventLits at h
  rcases List.mem_append.mp h with h' | h'
  · exact Or.inl (List.mem_of_mem_filter h')
  · exact Or.inr (List.mem_of_mem_filter h')
/-- **无 weakening ⇒ 变元全在公理变元集里**：归纳（归结不引入新变元），
`avail ++ clausesOf steps` 里每条子句的变元都 `< v`。 -/
theorem vars_of_noWeakening {v : ℕ} :
    ∀ (steps : ResProof) (avail : CNF), (∀ c ∈ avail, ∀ l ∈ c, l.1 < v) →
      ValidFrom avail steps → NoWeakening steps →
      ∀ c ∈ avail ++ clausesOf steps, ∀ l ∈ c, l.1 < v := by
  intro steps
  induction steps with
  | nil =>
      intro avail hav _ _ c hc
      rcases List.mem_append.mp hc with h' | h'
      · exact hav c h'
      · exact absurd h' (by simp [clausesOf])
  | cons s t ih =>
      intro avail hav hv hnw
      simp only [ValidFrom] at hv
      obtain ⟨hleg, hl, hr, hrest⟩ := hv
      have hP : ∀ l ∈ s.left, l.1 < v := fun l l' => hav s.left hl l l'
      have hQ : ∀ l ∈ s.right, l.1 < v := fun l l' => hav s.right hr l l'
      have hO : ∀ l ∈ s.out, l.1 < v := by
        intro l l'
        rw [hnw s (by simp)] at l'
        rcases mem_of_mem_resolventLits l' with h' | h'
        · exact hP l h'
        · exact hQ l h'
      have hav' : ∀ c ∈ avail ++ [s.out], ∀ l ∈ c, l.1 < v := by
        intro c hc l l'
        rcases List.mem_append.mp hc with h' | h'
        · exact hav c h' l l'
        · rw [List.mem_singleton] at h'
          subst h'
          exact hO l l'
      have ih' := ih (avail ++ [s.out]) hav' hrest (fun u hu => hnw u (by simp [hu]))
      intro c hc l l'
      rcases List.mem_append.mp hc with h' | h'
      · exact hav c h' l l'
      · simp only [clausesOf, List.mem_cons] at h'
        rcases h' with rfl | rfl | rfl | h'
        · exact hP l l'
        · exact hQ l l'
        · exact hO l l'
        · exact ih' c (List.mem_append_right _ h') l l'
/-- 公理（`php n`）的变元都在窗口 `[0, vOf n)` 内。 -/
theorem php_vars_lt {n : ℕ} : ∀ c ∈ php n, ∀ l ∈ c, l.1 < vOf n := by
  intro c hc l hl
  rcases PvsNP.ResolutionWidth.mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hl
    exact PvsNP.HakenEncode.phpVar_lt_vOf hp (List.mem_range.mp hh')
  · simp only [holeClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact PvsNP.HakenEncode.phpVar_lt_vOf (by omega) hh
    · exact PvsNP.HakenEncode.phpVar_lt_vOf hb hh
/-- **`hvars`（不再是假设）**：无 weakening 反驳的每条子句变元都 `< vOf n`。 -/
theorem hvars_of_noWeakening {n : ℕ} {π : ResProof} (href : IsRefutation π (php n))
    (hnw : NoWeakening π) : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n := by
  obtain ⟨hvalid, -⟩ := href
  intro c hc l hl
  exact vars_of_noWeakening π (php n) php_vars_lt hvalid hnw c
    (List.mem_append_right _ hc) l hl
/-- 标准证明的每一步都合法。 -/
theorem stdProof_steps_legal {φ : CNF} {π : ResProof} (href : IsRefutation π φ) : ∀ s ∈ stdProof π, s.Legal := by
  obtain ⟨hvalid, -⟩ := href
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact stdStep_legal (PvsNP.HakenIterate.legal_of_mem hvalid ht)
/-! ## §5 `ValidFrom` 不保：具体见证 -/
/-- 见证用的公式：`(x₀) ∧ (¬x₀) ∧ (¬x₇)`。 -/
def gapPhi : CNF := [[(0, true)], [(0, false)], [(7, false)]]
/-- 一步合法归结，但结论被 weakening 加上了 `x₇`。 -/
def weakenStep : ResStep :=
  { pivot := 0, left := [(0, true)], right := [(0, false)], out := [(0, true), (7, true)] }
/-- 第二步把第一步**加宽后**的子句当父句用（pivot = 7）。 -/
def useStep : ResStep :=
  { pivot := 7, left := [(0, true), (7, true)], right := [(7, false)], out := [(0, true)] }
/-- 原证明是合法派生（第二步用到了第一步加宽后的结论）。 -/
theorem gap_witness_valid : ValidFrom gapPhi [weakenStep, useStep] :=
  (PvsNP.ProofAnalysis.validFromB_iff _ _).mp (by decide)
/-- **反例结论**：逐点标准化后，第二步的父句 `[(0,true),(7,true)]` 查无此句
（第一步的结论已缩成 `[(0,false)]`），故 `ValidFrom` 失效。 -/
theorem gap_witness_std_invalid : ¬ ValidFrom gapPhi (stdProof [weakenStep, useStep]) := by
  intro h
  have hb : PvsNP.ProofAnalysis.validFromB gapPhi (stdProof [weakenStep, useStep]) = true :=
    (PvsNP.ProofAnalysis.validFromB_iff _ _).mpr h
  have hf : PvsNP.ProofAnalysis.validFromB gapPhi (stdProof [weakenStep, useStep]) = false := by
    decide
  rw [hf] at hb
  exact Bool.false_ne_true hb

/-! ## §6 `hvars`/`hwidth` 去不掉（一般反例，含 n = 8） -/
/-- **尾部污染步**：真公理上做一次归结，但结论额外塞进 `n` 个窗口外变元
`vOf n + 1 + i`（`i < n`）的正文字。 -/
def padStep (n : ℕ) : ResStep :=
  { pivot := phpVar 0 0
    left := pigeonClause n 0
    right := holeClause 0 1 0
    out := (pigeonClause n 0).filter (fun l => decide (l.1 ≠ phpVar 0 0))
        ++ (holeClause 0 1 0).filter (fun l => decide (l.1 ≠ phpVar 0 0))
        ++ (List.range (n + 1)).map (fun i => (vOf n + 1 + i, true)) }
/-- 结论 = 归结句 ++ 尾部（`n+1` 个窗口外变元）。 -/
theorem padStep_out_eq (n : ℕ) : (padStep n).out = (padStep n).resolventLits
      ++ (List.range (n + 1)).map (fun i => (vOf n + 1 + i, true)) := rfl
theorem padStep_legal {n : ℕ} (hn : 1 ≤ n) : (padStep n).Legal := by
  refine ⟨List.mem_map.mpr ⟨0, List.mem_range.mpr hn, by simp [padStep]⟩, ?_, ?_, ?_, ?_⟩
  · simp [padStep, pigeonClause]
  · exact List.mem_cons_self
  · simp [padStep, holeClause]
  · refine List.all_eq_true.mpr ?_
    intro l hl
    simp only [decide_eq_true_eq]
    rw [padStep_out_eq]
    exact List.mem_append_left _ hl
/-- 尾部的第 `i` 个字面量在结论里。 -/
theorem pad_tail_mem (n i : ℕ) (hi : i ∈ List.range (n + 1)) : (vOf n + 1 + i, true) ∈ (padStep n).out := by
  rw [padStep_out_eq]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
/-- 尾部 `m` 个变元互不相同（`m` 个不同变元 ⇒ 宽 `m`）。 -/
theorem clauseWidth_tail (n m : ℕ) : clauseWidth ((List.range m).map (fun i => (vOf n + 1 + i, true))) = m := by
  have hinj : Function.Injective (fun i : ℕ => vOf n + 1 + i) := fun a b hab =>
    Nat.add_left_cancel hab
  have hnd : ((List.range m).map (fun i => vOf n + 1 + i)).Nodup :=
    List.Nodup.map hinj List.nodup_range
  have hcv : clauseVars ((List.range m).map (fun i => (vOf n + 1 + i, true)))
      = ((List.range m).map (fun i => vOf n + 1 + i)).toFinset := by
    simp [clauseVars, List.map_map, Function.comp_def]
  rw [clauseWidth, hcv, List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]
/-- **结论宽 ≥ n+1 > n**：尾部 `n+1` 个不同变元都还在。 -/
theorem pad_out_width_ge (n : ℕ) : n + 1 ≤ clauseWidth (padStep n).out := by
  have hsub : ∀ l ∈ (List.range (n + 1)).map (fun i => (vOf n + 1 + i, true)),
      l ∈ (padStep n).out := by
    intro l hl
    rw [padStep_out_eq]
    exact List.mem_append_right _ hl
  calc n + 1 = clauseWidth ((List.range (n + 1)).map (fun i => (vOf n + 1 + i, true))) :=
        (clauseWidth_tail n (n + 1)).symm
    _ ≤ clauseWidth (padStep n).out := clauseWidth_le_of_litsub hsub
/-- 限制后尾部一个字面量都不掉（窗口外变元任何 `ρ` 都读 `none`）。 -/
theorem width_restrict_pad_ge {n : ℕ} (i : PvsNP.HakenSpaceV4.iotaOf4 n) : n ≤ clauseWidth (PvsNP.ResolutionRestriction.restrictClause
      (PvsNP.HakenSpaceV4.rhoOf4 n i) (padStep n).out) := by
  have hnone : ∀ j, (PvsNP.HakenSpaceV4.rhoOf4 n i) (vOf n + 1 + j) = none := by
    intro j
    have hlt : ¬ (vOf n + 1 + j < vOf n) := by omega
    have h := PvsNP.HakenWideSetCount.toPartialV_of_not_lt
      (g := PvsNP.HakenWideSetCount.decode (vOf n) i) hlt
    simpa [PvsNP.HakenSpaceV4.rhoOf4, PvsNP.HakenWideSetCount.rhoOf, vOf,
      PvsNP.HakenEncode.vOf] using h
  have hsub : ∀ l ∈ (List.range (n + 1)).map (fun i => (vOf n + 1 + i, true)),
      l ∈ PvsNP.ResolutionRestriction.restrictClause
        (PvsNP.HakenSpaceV4.rhoOf4 n i) (padStep n).out := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    rw [PvsNP.ResolutionRestriction.mem_restrictClause]
    exact ⟨pad_tail_mem n j hj, hnone j⟩
  have hge : n + 1 ≤ clauseWidth (PvsNP.ResolutionRestriction.restrictClause
      (PvsNP.HakenSpaceV4.rhoOf4 n i) (padStep n).out) := by
    calc n + 1 = clauseWidth ((List.range (n + 1)).map (fun i => (vOf n + 1 + i, true))) :=
          (clauseWidth_tail n (n + 1)).symm
      _ ≤ clauseWidth (PvsNP.ResolutionRestriction.restrictClause
            (PvsNP.HakenSpaceV4.rhoOf4 n i) (padStep n).out) := clauseWidth_le_of_litsub hsub
  omega
/-- **核心：污染句的 `wideSet (n-1)` 是全集**（限制后宽度恒 ≥ n > n-1）。 -/
theorem wideSet_pad_eq_univ {n : ℕ} (hn : 1 ≤ n) : wideSet (n - 1) (PvsNP.HakenSpaceV4.rhoOf4 n) (padStep n).out = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  simp only [wideSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [PvsNP.HakenMeasure.wideSurvivesB, decide_eq_true_eq]
  have := width_restrict_pad_ge (n := n) i
  omega
/-- **`hB` 对污染反驳必假**：`|wideSet| = 3^v > 2^n·3^(v-n) = B`。 -/
theorem hB_fails_of_pad {n : ℕ} (hn : 1 ≤ n) {rest : ResProof} : ¬ ∀ c ∈ clausesOf (padStep n :: rest),
        (wideSet (n - 1) (PvsNP.HakenSpaceV4.rhoOf4 n) c).card
          ≤ 2 ^ n * 3 ^ (vOf n - n) := by
  intro h
  have hmem : (padStep n).out ∈ clausesOf (padStep n :: rest) := by simp [clausesOf]
  have hc := h _ hmem
  rw [wideSet_pad_eq_univ hn, Finset.card_univ, Fintype.card_fin] at hc
  have hv : n ≤ vOf n := PvsNP.HakenSpaceV4.le_vOf4 n
  have hsplit : 3 ^ vOf n = 3 ^ n * 3 ^ (vOf n - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hv]
  rw [hsplit] at hc
  have hpos : 0 < 3 ^ (vOf n - n) := pow_pos (by norm_num) _
  have hle : 3 ^ n ≤ 2 ^ n :=
    Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using hc) hpos
  have hlt : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega
/-- **任何 `php n` 反驳前面接污染步仍是反驳**（`n ≥ 1`）。 -/
theorem pad_prefix_refutable {n : ℕ} (hn : 1 ≤ n) {π : ResProof}
    (h : IsRefutation π (php n)) : IsRefutation (padStep n :: π) (php n) := by
  obtain ⟨hvalid, hlast⟩ := h
  have hne : π ≠ [] := by
    intro he
    rw [he] at hlast
    simp [ResProof.lastOut] at hlast
  refine ⟨⟨padStep_legal hn, pigeonClause_mem_php (n := n) (p := 0) (by omega),
    holeClause_mem_php (n := n) (p := 0) (q := 1) (h := 0)
      (by omega) (by omega) (by omega) (by omega), ?_⟩, ?_⟩
  · exact PvsNP.ProofAnalysis.ValidFrom.mono (php n) (php n ++ [(padStep n).out])
      (fun c hc => List.mem_append_left _ hc) π hvalid
  · rw [lastOut_cons_of_ne_nil hne]; exact hlast
/-- **推论 1–2**：存在 `php n` 的反驳同时违反 `hvars`（有 ≥ `vOf n` 的变元）与
`hwidth`（有宽 > n 的子句）。 -/
theorem exists_refutation_no_hvars_no_hwidth {n : ℕ} (hn : 1 ≤ n) {π : ResProof}
    (h : IsRefutation π (php n)) :
    ∃ π' : ResProof, IsRefutation π' (php n) ∧
      (∃ c ∈ clausesOf π', ∃ l ∈ c, vOf n ≤ l.1) ∧
      (∃ c ∈ clausesOf π', n < clauseWidth c) :=
  ⟨padStep n :: π, pad_prefix_refutable hn h,
    ⟨(padStep n).out, by simp [clausesOf], (vOf n + 1 + 0, true),
      pad_tail_mem n 0 (List.mem_range.mpr (Nat.succ_pos n)), by omega⟩,
    ⟨(padStep n).out, by simp [clausesOf], by have := pad_out_width_ge n; omega⟩⟩
/-- **推论 3（最狠的一条）**：`hB` 不能对任意反驳成立。 -/
theorem exists_refutation_hB_fails {n : ℕ} (hn : 1 ≤ n) {π : ResProof}
    (h : IsRefutation π (php n)) : ∃ π' : ResProof, IsRefutation π' (php n) ∧ ¬ ∀ c ∈ clausesOf π', (wideSet (n - 1) (PvsNP.HakenSpaceV4.rhoOf4 n) c).card
          ≤ 2 ^ n * 3 ^ (vOf n - n) :=
  ⟨padStep n :: π, pad_prefix_refutable hn h, hB_fails_of_pad hn⟩

/-! ## §7 主定理：无 weakening 时 `hvars` 自动（`hwidth` 仍需，§6 说明去不掉） -/
/-- **PHP 空间口径的 noDrop 下界（无 weakening 版）**：`n = 4k`、`k ≥ 2`。
`π` 是 `php n` 的无 weakening 反驳、子句宽 ≤ n，则 `2^(n/4) ≤ proofSize π`。
`hvars` 由 §4 自动供给（`hvars_of_noWeakening`），不再是假设。 -/
theorem php_size_lower_noDrop_noWeakening {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {π : ResProof} (href : IsRefutation π (php n)) (hnw : NoWeakening π)
    (hwidth : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n (fun _ => (none : Option Bool)) (n - 1)
      π (PvsNP.HakenSpaceV4.rhoOf4 n)) : 2 ^ (n / 4) ≤ proofSize π :=
  PvsNP.HakenSpaceV4.php_size_lower_noDrop_final hk hn href
    (hvars_of_noWeakening href hnw) hwidth hnotbad

end PvsNP.HakenStandardize