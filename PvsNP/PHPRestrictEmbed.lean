/-
  PvsNP/PHPRestrictEmbed.lean — Haken G2：残余公式的结构（存活鸽子 × 仍可用的洞）+ 宽度下界
  对 `php n` 施加限制 `ρ` 后，「还活着的鸽子」与「还没被封住的洞」重新组成一个小号鸽巢原理
  （见 `PHPRestriction.lean` §6 / `HakenMeasure.lean` §6 的 G2）。G1（计数）选好 `ρ`，
  G3（迭代）叠 n 轮，本文件补 G2：**残余公式就是一个 `php k` 的重命名，反驳它需要宽度 ≥ k。**
  §1 重命名件  §2 宽度不变（`proofWidth_rename`）  §3 残余公式（显式 CNF = 重命名版）
  §4 与 `php k` 的子句级双射（正映射/唯一原像/逆映射/两条往返）
  §5 宽度下界（`residual_width_lower`）  §6 非空真  §7 `#eval`
  ## 诚实条款
  * 没有形式化「π 反重命名成 `php k` 的反驳再引 `php_width_ge`」——那需要重命名下的合法性
    保持（`isRefutation_rename`），本文件没做。主定理走等价且独立的通用引理
    `width_ge_of_positive_clauses`，并用它**重证** `php_width_ge`（`php_width_ge_via_generic`）
    作一致性检查：两条路数学内容相同（「正文字子句宽度 ≥ k」）。
  * 双射是**子句集层面**的，不是公式字面同构；`renameCNF` 在变量空间图像之外无约束。
  * 残余公式 `residualCNF`/`residualExplicit` 是抽象形状（由「存活鸽子表 `ps`」「可用洞表 `hs`」
    两张表给出），本文件**没有**把它与 `applyCNF ρ (php n)` / `restrictCNF ρ (php n)` 逐字挂钩：
    真实限制还会多出单位句/冲突句，`residualCNF` 对应的是其中「存活鸽子 × 可用洞」那一块
    （G1 选出的好 `ρ` 负责保证这块存在且 `ps.length = hs.length + 1`）。
  * 零 `sorry` / `admit` / 新 `axiom`；只 import，不改任何既有文件。
-/
import PvsNP.PHPRestriction
import PvsNP.ResolutionWidth
import Mathlib.Data.List.GetD
namespace PvsNP.PHPRestrictEmbed
open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionWidth
/-! ## §1 重命名的语法件 -/
/-- 字面量重命名：只改变量编号，不动极性。 -/
def renameLit (r : ℕ → ℕ) (l : Lit) : Lit := (r l.1, l.2)
/-- 子句重命名：逐字面量改写。 -/
def renameClause (r : ℕ → ℕ) (c : Clause) : Clause := c.map (renameLit r)
/-- CNF 重命名：逐子句改写。 -/
def renameCNF (r : ℕ → ℕ) (φ : CNF) : CNF := φ.map (renameClause r)
/-- 归结算重命名：pivot 与三个子句同步改写（只关心宽度，合法性另论）。 -/
def renameStep (r : ℕ → ℕ) (s : ResStep) : ResStep :=
  ⟨r s.pivot, renameClause r s.left, renameClause r s.right, renameClause r s.out⟩
/-- 证明重命名：逐步改写。 -/
def renameProof (r : ℕ → ℕ) (π : ResProof) : ResProof := π.map (renameStep r)
/-- 鸽子子句重命名后的形状。 -/
theorem renameClause_pigeonClause (r : ℕ → ℕ) (n p : ℕ) :
    renameClause r (pigeonClause n p) =
      (List.range n).map (fun h => (r (phpVar p h), true)) := by
  simp [renameClause, renameLit, pigeonClause, List.map_map, Function.comp_def]
/-- 洞子句重命名后的形状：两个负文字。 -/
theorem renameClause_holeClause (r : ℕ → ℕ) (p q h : ℕ) :
    renameClause r (holeClause p q h) =
      [(r (phpVar p h), false), (r (phpVar q h), false)] := by
  simp [renameClause, renameLit, holeClause]
/-! ## §2 宽度在重命名下不变 -/
/-- 重命名后子句的变元集合 = 原变元集合在 `r` 下的像。 -/
theorem clauseVars_renameClause (r : ℕ → ℕ) (c : Clause) :
    clauseVars (renameClause r c) = (clauseVars c).image r := by
  unfold clauseVars
  rw [renameClause]
  ext v
  simp [List.mem_toFinset, List.mem_map, renameLit]
/-- **子句宽度在单射重命名下不变**。 -/
theorem clauseWidth_renameClause {r : ℕ → ℕ} (hr : Function.Injective r) (c : Clause) :
    clauseWidth (renameClause r c) = clauseWidth c := by
  unfold clauseWidth
  rw [clauseVars_renameClause, Finset.card_image_of_injective _ hr]
/-- 一步的宽度在重命名下不变。 -/
theorem stepWidth_renameStep {r : ℕ → ℕ} (hr : Function.Injective r) (s : ResStep) :
    stepWidth (renameStep r s) = stepWidth s := by
  unfold stepWidth renameStep
  rw [clauseWidth_renameClause hr, clauseWidth_renameClause hr, clauseWidth_renameClause hr]
/-- **证明宽度在重命名下不变**（只需单射；宽度只看子句，不看合法性）。 -/
theorem proofWidth_rename {r : ℕ → ℕ} (hr : Function.Injective r) (π : ResProof) :
    proofWidth (renameProof r π) = proofWidth π := by
  unfold proofWidth renameProof
  rw [List.map_map]
  apply congrArg (List.foldr max 0)
  apply List.map_congr_left
  intro s _
  simpa only [Function.comp_apply] using stepWidth_renameStep hr s
/-! ## §3 残余公式：显式定义与重命名定义 -/
/-- 变量嵌入：下标对 `(i,j)` ↦ 第 i 只存活鸽子的第 j 个可用洞（表外用自身兜底）。 -/
def embVar (ps hs : List ℕ) (v : ℕ) : ℕ :=
  let q := Nat.unpair v
  phpVar (ps.getD q.1 q.1) (hs.getD q.2 q.2)
/-- 逆变量映射：把实际编号取回表内下标。 -/
def idxVar (ps hs : List ℕ) (v : ℕ) : ℕ :=
  let q := Nat.unpair v
  phpVar (ps.idxOf q.1) (hs.idxOf q.2)
/-- 嵌入在 `Nat.pair`（即 `phpVar` 的定义体）上的取值。 -/
theorem embVar_pair (ps hs : List ℕ) (p h : ℕ) :
    embVar ps hs (Nat.pair p h) = Nat.pair (ps.getD p p) (hs.getD h h) := by
  unfold embVar
  simp only [Nat.unpair_pair]
  rfl
/-- 嵌入在 PHP 变元上的取值。 -/
theorem embVar_phpVar (ps hs : List ℕ) (p h : ℕ) :
    embVar ps hs (phpVar p h) = phpVar (ps.getD p p) (hs.getD h h) := by
  simpa only [phpVar] using embVar_pair ps hs p h
/-- **残余公式（重命名定义）**：把 `php (洞数)` 按 `embVar` 铺到存活鸽子 × 可用洞上。 -/
def residualCNF (ps hs : List ℕ) : CNF := renameCNF (embVar ps hs) (php hs.length)
/-- **残余公式（显式 CNF）**：鸽子子句（存活鸽子 × 可用洞）++ 洞子句（每个可用洞上的鸽子对）。 -/
def residualExplicit (ps hs : List ℕ) : CNF :=
  ps.map (fun p => hs.map (fun h => (phpVar p h, true))) ++
  (List.range hs.length).flatMap (fun j =>
    (List.range (hs.length + 1)).flatMap (fun i =>
      ((List.range (hs.length + 1)).filter (fun i' => decide (i < i'))).map
        (fun i' => [(phpVar (ps.getD i i) (hs.getD j j), false),
                    (phpVar (ps.getD i' i') (hs.getD j j), false)])))
/-- `range l.length` 逐下标取 `l.getD i i` 还原 `l`。 -/
theorem map_getD_range_self : ∀ (l : List ℕ),
    (List.range l.length).map (fun i => l.getD i i) = l
  | [] => by simp
  | a :: t => by
      have ih := map_getD_range_self t
      rw [List.length_cons, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, List.getD_cons_zero]
      have hcongr : List.map ((fun i => (a :: t).getD i i) ∘ Nat.succ) (List.range t.length)
          = List.map (fun i => t.getD i i) (List.range t.length) := by
        apply List.map_congr_left
        intro i hi
        have hi' : i < t.length := List.mem_range.mp hi
        simp only [Function.comp, List.getD_cons_succ]
        rw [List.getD_eq_getElem (l := t) (d := i + 1) hi',
            List.getD_eq_getElem (l := t) (d := i) hi']
      rw [hcongr, ih]
/-- 任意 `F` 下：`(range l.length).map (F ∘ getD) = l.map F`。 -/
theorem map_getD_map_self {β : Type*} (l : List ℕ) (F : ℕ → β) :
    (List.range l.length).map (fun i => F (l.getD i i)) = l.map F := by
  calc (List.range l.length).map (fun i => F (l.getD i i))
      = (List.range l.length).map (F ∘ fun i => l.getD i i) := rfl
    _ = ((List.range l.length).map (fun i => l.getD i i)).map F := List.map_map.symm
    _ = l.map F := by rw [map_getD_range_self]
/-- 表内下标取 `getD` 后仍是原值。 -/
theorem idxOf_getElem_self {l : List ℕ} (h : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  have hmem : l[i]'hi ∈ l := List.getElem_mem ..
  have hj : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_of_mem hmem
  have he : l[l.idxOf (l[i]'hi)]'hj = l[i]'hi := List.getElem_idxOf hj
  exact h.getElem_inj_iff.mp he
/-- 嵌入在 PHP 变元盒（`p < ps.length`、`h < hs.length`）上单射。 -/
theorem embVar_inj_on {ps hs : List ℕ} (hps : ps.Nodup) (hhs : hs.Nodup)
    {p h p' h' : ℕ} (hp : p < ps.length) (hp' : p' < ps.length)
    (hh : h < hs.length) (hh' : h' < hs.length)
    (he : embVar ps hs (phpVar p h) = embVar ps hs (phpVar p' h')) :
    p = p' ∧ h = h' := by
  rw [embVar_phpVar, embVar_phpVar] at he
  obtain ⟨e1, e2⟩ := phpVar_inj he
  rw [List.getD_eq_getElem (l := ps) (d := p) hp,
      List.getD_eq_getElem (l := ps) (d := p') hp'] at e1
  rw [List.getD_eq_getElem (l := hs) (d := h) hh,
      List.getD_eq_getElem (l := hs) (d := h') hh'] at e2
  exact ⟨hps.getElem_inj_iff.mp e1, hhs.getElem_inj_iff.mp e2⟩
/-- 往返（一）：`idxVar` 是 `embVar` 在 PHP 变元盒上的左逆。 -/
theorem idxVar_embVar {ps hs : List ℕ} (hps : ps.Nodup) (hhs : hs.Nodup)
    {p h : ℕ} (hp : p < ps.length) (hh : h < hs.length) :
    idxVar ps hs (embVar ps hs (phpVar p h)) = phpVar p h := by
  rw [embVar_phpVar]
  unfold idxVar
  simp only [phpVar, Nat.unpair_pair]
  rw [List.getD_eq_getElem (l := ps) (d := p) hp,
      List.getD_eq_getElem (l := hs) (d := h) hh]
  rw [idxOf_getElem_self hps hp, idxOf_getElem_self hhs hh]
/-- **显式 CNF = 重命名版**（需要 `ps` 恰比 `hs` 多一个）。 -/
theorem residualCNF_eq_explicit (ps hs : List ℕ) (hplen : ps.length = hs.length + 1) :
    residualCNF ps hs = residualExplicit ps hs := by
  unfold residualCNF residualExplicit renameCNF
  rw [php, List.map_append]
  congr 1
  · rw [List.map_map]
    have hout : List.range (hs.length + 1) = List.range ps.length := by rw [hplen]
    rw [hout]
    trans (List.range ps.length).map (fun i => hs.map (fun h => (phpVar (ps.getD i i) h, true)))
    · apply List.map_congr_left
      intro i _
      rw [Function.comp_apply, renameClause_pigeonClause]
      have hstep : (List.range hs.length).map (fun h => (embVar ps hs (phpVar i h), true))
          = (List.range hs.length).map (fun h => (phpVar (ps.getD i i) (hs.getD h h), true)) := by
        apply List.map_congr_left
        intro h _
        rw [embVar_phpVar]
      rw [hstep]
      set F : ℕ → Lit := (fun x => (phpVar (ps.getD i i) x, true)) with hF
      change (List.range hs.length).map (fun h => F (hs.getD h h)) = hs.map F
      rw [map_getD_map_self]
    · set F : ℕ → Clause := (fun x => hs.map (fun h => (phpVar x h, true))) with hF
      change (List.range ps.length).map (fun i => F (ps.getD i i)) = ps.map F
      rw [map_getD_map_self]
  · rw [List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    rw [List.map_map]
    apply List.map_congr_left
    intro i' _
    rw [Function.comp_apply, renameClause_holeClause, embVar_phpVar, embVar_phpVar]
/-! ## §4 与 `php k` 的子句级双射 -/
/-- 残余公式的成员 ↔ `php k` 子句的重命名像。 -/
theorem mem_residualCNF_iff {ps hs : List ℕ} {c : Clause} :
    c ∈ residualCNF ps hs ↔ ∃ d ∈ php hs.length, renameClause (embVar ps hs) d = c := by
  simp [residualCNF, renameCNF, List.mem_map]
/-- 正映射：`php k` 的每条子句重命名后都在残余公式里。 -/
theorem rename_php_mem {ps hs : List ℕ} {d : Clause} (hd : d ∈ php hs.length) :
    renameClause (embVar ps hs) d ∈ residualCNF ps hs :=
  mem_residualCNF_iff.mpr ⟨d, hd, rfl⟩
/-- `php k` 子句里每个变量的形状。 -/
theorem mem_php_var_bounds {k : ℕ} {c : Clause} (hc : c ∈ php k) :
    ∀ {v : ℕ} {b : Bool}, (v, b) ∈ c → ∃ p h, p < k + 1 ∧ h < k ∧ v = phpVar p h := by
  rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b', h, hab, hb', hh, rfl⟩
  · intro v b hv
    obtain ⟨h', hh', hv'⟩ := List.mem_map.mp hv
    simp only [Prod.mk.injEq] at hv'
    exact ⟨p, h', hp, List.mem_range.mp hh', hv'.1.symm⟩
  · intro v b hv
    simp only [holeClause, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv1 | hv1
    · simp only [Prod.mk.injEq] at hv1
      exact ⟨a, h, by omega, hh, hv1.1⟩
    · simp only [Prod.mk.injEq] at hv1
      exact ⟨b', h, by omega, hh, hv1.1⟩
/-- 只在两张表成员间要求单射的 `List.map` 消去。 -/
theorem map_inj_of_injOn {f : Lit → Lit} :
    ∀ {l₁ l₂ : List Lit}, l₁.length = l₂.length →
      (∀ x ∈ l₁, ∀ y ∈ l₂, f x = f y → x = y) → l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: t, b :: u, hlen, hinj, hmap => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      obtain ⟨hab, hmap'⟩ := hmap
      have hab' : a = b := hinj a (List.mem_cons_self ..) b (List.mem_cons_self ..) hab
      subst hab'
      have htail : t = u := map_inj_of_injOn (by simpa using hlen)
        (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hmap'
      rw [htail]
/-- 重命名字面量在 PHP 变元盒上单射。 -/
theorem renameLit_inj_on_php {ps hs : List ℕ} (hps : ps.Nodup) (hhs : hs.Nodup)
    {k : ℕ} (hplen : ps.length = k + 1) (hhlen : hs.length = k) {x y : Lit}
    (hx : ∃ p h, p < k + 1 ∧ h < k ∧ x.1 = phpVar p h)
    (hy : ∃ p h, p < k + 1 ∧ h < k ∧ y.1 = phpVar p h)
    (he : renameLit (embVar ps hs) x = renameLit (embVar ps hs) y) : x = y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨p, h, hp, hh, rfl⟩ := hx
  obtain ⟨p', h', hp', hh', hyv⟩ := hy
  simp only [renameLit, Prod.mk.injEq] at he
  obtain ⟨hvar, hb⟩ := he
  subst hyv
  have hp'' : p < ps.length := by rw [hplen]; exact hp
  have hp''' : p' < ps.length := by rw [hplen]; exact hp'
  have hh'' : h < hs.length := by rw [hhlen]; exact hh
  have hh''' : h' < hs.length := by rw [hhlen]; exact hh'
  obtain ⟨rfl, rfl⟩ := embVar_inj_on hps hhs hp'' hp''' hh'' hh''' hvar
  rw [hb]
/-- **重命名在 `php k` 的子句上是单射**。 -/
theorem renameClause_inj_on_php {ps hs : List ℕ} (hps : ps.Nodup) (hhs : hs.Nodup)
    {k : ℕ} (hplen : ps.length = k + 1) (hhlen : hs.length = k)
    {c₁ c₂ : Clause} (h1 : c₁ ∈ php k) (h2 : c₂ ∈ php k)
    (he : renameClause (embVar ps hs) c₁ = renameClause (embVar ps hs) c₂) : c₁ = c₂ := by
  have hlen : c₁.length = c₂.length := by
    have h := congrArg List.length he
    simpa [renameClause] using h
  exact map_inj_of_injOn hlen
    (fun x hx y hy hxy =>
      renameLit_inj_on_php hps hhs hplen hhlen
        (mem_php_var_bounds h1 hx) (mem_php_var_bounds h2 hy) hxy) he
/-- 往返引理（`php k` 上）：先 `embVar` 再 `idxVar` 是恒等。 -/
theorem idxVar_roundtrip {ps hs : List ℕ} (hps : ps.Nodup) (hhs : hs.Nodup)
    (hplen : ps.length = hs.length + 1) {c : Clause} (hc : c ∈ php hs.length) :
    renameClause (idxVar ps hs) (renameClause (embVar ps hs) c) = c := by
  unfold renameClause
  rw [List.map_map]
  trans c.map id
  · apply List.map_congr_left
    intro l hl
    obtain ⟨v, b⟩ := l
    obtain ⟨p, h, hp, hh, rfl⟩ := mem_php_var_bounds hc hl
    have hp' : p < ps.length := by rw [hplen]; exact hp
    show renameLit (idxVar ps hs) (renameLit (embVar ps hs) (phpVar p h, b)) = (phpVar p h, b)
    simp only [renameLit]
    rw [idxVar_embVar hps hhs hp' hh]
  · simp
/-- 往返引理（残余公式上）：先 `idxVar` 再 `embVar` 是恒等。 -/
theorem embVar_roundtrip {ps hs : List ℕ} (hps : ps.Nodup) (hhs : hs.Nodup)
    (hplen : ps.length = hs.length + 1) {c : Clause} (hc : c ∈ residualCNF ps hs) :
    renameClause (embVar ps hs) (renameClause (idxVar ps hs) c) = c := by
  obtain ⟨d, hd, rfl⟩ := mem_residualCNF_iff.mp hc
  rw [idxVar_roundtrip hps hhs hplen hd]
/-- 逆映射把残余子句送回 `php k`。 -/
theorem idxVar_maps_residual_to_php {ps hs : List ℕ} (hps : ps.Nodup) (hhs : hs.Nodup)
    (hplen : ps.length = hs.length + 1) {c : Clause} (hc : c ∈ residualCNF ps hs) :
    renameClause (idxVar ps hs) c ∈ php hs.length := by
  obtain ⟨d, hd, rfl⟩ := mem_residualCNF_iff.mp hc
  rw [idxVar_roundtrip hps hhs hplen hd]
  exact hd
/-- **唯一原像**：残余公式每条子句恰有一条 `php k` 原像。 -/
theorem exists_unique_preimage {ps hs : List ℕ} (hps : ps.Nodup) (hhs : hs.Nodup)
    (hplen : ps.length = hs.length + 1) {c : Clause} (hc : c ∈ residualCNF ps hs) :
    ∃! d, d ∈ php hs.length ∧ renameClause (embVar ps hs) d = c := by
  obtain ⟨d, hd, rfl⟩ := mem_residualCNF_iff.mp hc
  refine ⟨d, ⟨hd, rfl⟩, ?_⟩
  intro d' hd'
  exact renameClause_inj_on_php hps hhs hplen rfl hd'.1 hd hd'.2
/-- **子句级双射（打包）**：正映射 + 唯一原像 + 逆映射 + 两条往返。 -/
theorem residual_clause_bijection (ps hs : List ℕ) (hps : ps.Nodup) (hhs : hs.Nodup)
    (hplen : ps.length = hs.length + 1) :
    (∀ d ∈ php hs.length, renameClause (embVar ps hs) d ∈ residualCNF ps hs) ∧
    (∀ c ∈ residualCNF ps hs, ∃! d, d ∈ php hs.length ∧ renameClause (embVar ps hs) d = c) ∧
    (∀ c ∈ residualCNF ps hs, renameClause (idxVar ps hs) c ∈ php hs.length) ∧
    (∀ c ∈ php hs.length, renameClause (idxVar ps hs) (renameClause (embVar ps hs) c) = c) ∧
    (∀ c ∈ residualCNF ps hs, renameClause (embVar ps hs) (renameClause (idxVar ps hs) c) = c) :=
  ⟨fun _ hd => rename_php_mem hd,
   fun _ hc => exists_unique_preimage hps hhs hplen hc,
   fun _ hc => idxVar_maps_residual_to_php hps hhs hplen hc,
   fun _ hc => idxVar_roundtrip hps hhs hplen hc,
   fun _ hc => embVar_roundtrip hps hhs hplen hc⟩
/-! ## §5 宽度下界 -/
/-- **通用宽度下界**：每条含正文字的子句都宽 ≥ k ⇒ 任何反驳宽度 ≥ k（`php_width_ge` 的骨架）。 -/
theorem width_ge_of_positive_clauses {φ : CNF} {k : ℕ} {π : ResProof}
    (hpos : ∀ c ∈ φ, (∃ v, (v, true) ∈ c) → k ≤ clauseWidth c)
    (h : IsRefutation π φ) : k ≤ proofWidth π := by
  obtain ⟨hv, hlast⟩ := h
  cases π with
  | nil => simp [ResProof.lastOut] at hlast
  | cons s rest =>
      simp only [ValidFrom] at hv
      obtain ⟨hleg, hl, -, -⟩ := hv
      have hpivot : (s.pivot, true) ∈ s.left := hleg.1
      have hwide : k ≤ clauseWidth s.left := hpos s.left hl ⟨s.pivot, hpivot⟩
      calc k ≤ clauseWidth s.left := hwide
        _ ≤ stepWidth s := (clauseWidth_parts_le_stepWidth s).1
        _ ≤ proofWidth (s :: rest) := stepWidth_le_proofWidth (by simp)
/-- 一致性检查：同一台机器也重证 `php_width_ge`（正文字子句都是宽 n 的鸽子句）。 -/
theorem php_width_ge_via_generic {n : ℕ} {π : ResProof} (h : IsRefutation π (php n)) :
    n ≤ proofWidth π :=
  width_ge_of_positive_clauses (φ := php n) (k := n) (fun c hc hpos => by
    obtain ⟨v, hv⟩ := hpos
    obtain ⟨p, rfl⟩ := pigeon_of_pos_mem hc hv
    exact le_of_eq (pigeonClause_width n p).symm) h
/-- 残余公式含正文字的子句必是鸽子子句，其宽度恰为洞数。 -/
theorem residual_pos_clause {ps hs : List ℕ} (hhs : hs.Nodup) {c : Clause}
    (hc : c ∈ residualExplicit ps hs) (hpos : ∃ v, (v, true) ∈ c) :
    clauseWidth c = hs.length := by
  unfold residualExplicit at hc
  rcases List.mem_append.mp hc with hpig | hhole
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hpig
    have hnodup : (hs.map (fun h => phpVar p h)).Nodup :=
      hhs.map (fun a b hab => (phpVar_inj hab).2)
    have hcv : clauseVars (hs.map (fun h => (phpVar p h, true)))
        = (hs.map (fun h => phpVar p h)).toFinset := by
      simp [clauseVars, List.map_map, Function.comp_def]
    unfold clauseWidth
    rw [hcv, List.toFinset_card_of_nodup hnodup, List.length_map]
  · exfalso
    obtain ⟨j, -, hc'⟩ := List.mem_flatMap.mp hhole
    obtain ⟨i, -, hc''⟩ := List.mem_flatMap.mp hc'
    obtain ⟨i', -, rfl⟩ := List.mem_map.mp hc''
    obtain ⟨v, hv⟩ := hpos
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    rcases hv with ⟨-, hb⟩ | ⟨-, hb⟩ <;> exact Bool.noConfusion hb
/-- 显式残余公式版的宽度下界。 -/
theorem residualExplicit_width_lower (ps hs : List ℕ) (hhs : hs.Nodup) {π : ResProof}
    (h : IsRefutation π (residualExplicit ps hs)) : hs.length ≤ proofWidth π :=
  width_ge_of_positive_clauses (φ := residualExplicit ps hs) (k := hs.length)
    (fun _ hc hpos => le_of_eq (residual_pos_clause hhs hc hpos).symm) h
/-- **主接口（G2）**：残余公式有 k 个洞、k+1 只存活鸽子 ⇒ 任何反驳宽度 ≥ k。 -/
theorem residual_width_lower (k : ℕ) (ps hs : List ℕ) (hhs : hs.Nodup)
    (hk : hs.length = k) (hplen : ps.length = k + 1) {π : ResProof}
    (h : IsRefutation π (residualCNF ps hs)) : k ≤ proofWidth π := by
  obtain rfl : k = hs.length := hk.symm
  rw [residualCNF_eq_explicit ps hs hplen] at h
  exact residualExplicit_width_lower ps hs hhs h
/-! ## §6 非空真：`php 1` 的残余实例 -/
/-- `ps=[0,1]`、`hs=[0]` 的残余公式就是 `php 1`。 -/
theorem residual_eq_php_one : residualCNF [0, 1] [0] = php 1 := by
  rw [residualCNF_eq_explicit [0, 1] [0] (by decide)]
  decide
/-- 于是 `phpOneProof` 也是这条残余公式的反驳（主定理前提真的能成立）。 -/
theorem residual_php1_refutable : IsRefutation phpOneProof (residualCNF [0, 1] [0]) := by
  rw [residual_eq_php_one]
  exact php_one_refutable
/-- 主定理在该实例上读出 `1 ≤ proofWidth phpOneProof`（即 `1 ≤ 3`）——非空真。 -/
theorem residual_width_lower_instance : 1 ≤ proofWidth phpOneProof :=
  residual_width_lower 1 [0, 1] [0] (by decide) rfl (by decide) residual_php1_refutable
/-! ## §7 `#eval` 实测 -/
-- 残余公式恰是 `php 2`（3 鸽 2 洞）；显式 CNF 九条子句全宽 2；双射往返为真。
#eval residualCNF [0, 1, 2] [0, 1] == php 2
#eval (residualExplicit [0, 1, 2] [0, 1]).map clauseWidth
#eval renameClause (idxVar [0, 1, 2] [0, 1])
        (renameClause (embVar [0, 1, 2] [0, 1]) (pigeonClause 2 0)) == pigeonClause 2 0
-- 具体子句宽度 = 洞数；重命名不改证明宽度。
#eval clauseWidth (pigeonClause 2 0)
#eval (proofWidth phpOneProof, proofWidth (renameProof (embVar [0, 1] [0]) phpOneProof))
end PvsNP.PHPRestrictEmbed