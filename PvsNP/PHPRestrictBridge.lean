/-
  PvsNP/PHPRestrictBridge.lean — 把抽象残余公式 `residualCNF ps hs`（PHPRestrictEmbed）
  接到真实限制 `restrictCNF ρ (php n)`（ResolutionRestriction）上

  起点：`PHPRestrictEmbed` 造了「重命名的 `php |hs|`」并证了宽度下界 `residual_width_lower`，
  但它自己声明**没有**把这个抽象残余和真实限制挂钩。本文件补桥。

  桥的方向（真方向，不假称相等）：
  §1  从 ρ 读出存活鸽子表 `ps ρ n`、可用洞表 `hs ρ n` 与「只赋真」前提 `PinOnlyTrueOn`。
  §2  子句级工具：正文字包络宽度 = 列表长；鸽子句在 ρ 下活着 ⇔ 鸽子在 `ps` 里。
  §3  主定理（正向）：`restrictCNF ρ (php n)` 的每条**含正文字**子句 `d` 都逐字包含某个
      「重命名后的残余鸽子句」（`d` 可能更宽，**不相等**——真实鸽子句还带着被占洞的正文字），
      故 `|hs| ≤ clauseWidth d`。反向小分句：不含正文字的子句都来自洞子句，宽 ≤ 2。
  §4  反向：残余每条子句都有对应——鸽子句 ⇒ 在 `restrictCNF` 里有个超句；洞句 ⇒ 逐字相等。
  §5  宽度下界直接接在 `restrictCNF` 上（用 `residual_width_lower` 同一条引擎
      `width_ge_of_positive_clauses`）；另把 `residual_width_lower` 以 `|ps| = |hs|+1`
      为显式前提实例化到本 ρ 的残余公式上（前提在具体实例里机检）。
  §6  具体实例：n=2、鸽子 0 钉在洞 0 上——`ps=[1,2]`、`hs=[1]`、4 步反驳、宽度 ≥ 1，
      并给出「诚实反例」：[¬(1,0),¬(2,0)] 在 `restrictCNF` 里却不在 `residualCNF` 里。

  ## 诚实条款
  * **不**声称 `restrictCNF ρ (php n) = residualCNF ps hs`。真实限制还多出：
    (i) 半钉洞句收缩成的单位句；(ii) 被占洞上两只存活鸽子的配对句；(iii) 两只鸽子钉进
    同一洞时的空句冲突。它们都**不含正文字**（§3 末：宽 ≤ 2），故不影响正文字宽度下界；
    但这些配对句确实不在残余公式里（§6 反例）。若洞不被占、鸽子都在 `ps`，洞句逐字对上。
  * **没有**把 `residualCNF` 的反驳与 `restrictCNF` 的反驳互转（需 subclause 归结模拟，
    本仓库未做）。§5 的宽度界是直接对 `restrictCNF` 数正文字，不是定理搬迁；
    两条路数值同为 `|hs|`，共用同一条通用引理。
  * 只读 import 三个既有文件；零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.PHPRestrictEmbed
import PvsNP.PHPRestriction
import PvsNP.ResolutionRestriction

namespace PvsNP.PHPRestrictBridge

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionWidth
open PvsNP.PHPRestrictEmbed

/-! ## §1 从 ρ 读出 `ps`（存活鸽子）与 `hs`（可用洞） -/

/-- 变元 `(p,h)` 被 ρ 赋真：鸽子 `p` 钉在洞 `h` 上。 -/
def pinned (ρ : PvsNP.Partial) (p h : ℕ) : Bool := ρ (phpVar p h) == some true

/-- 鸽子 `p` 在某个 `h < n` 上被钉住 ⇒ 它的鸽子子句被满足、整条消失。 -/
def pinnedInRange (ρ : PvsNP.Partial) (n p : ℕ) : Bool :=
  (List.range n).any (fun h => pinned ρ p h)

/-- 洞 `h` 被某只 `p < n+1` 的鸽子占住 ⇒ 其它鸽子不能再用这个洞。 -/
def occupied (ρ : PvsNP.Partial) (n h : ℕ) : Bool :=
  (List.range (n + 1)).any (fun p => pinned ρ p h)

/-- **存活鸽子表**：`p < n+1` 且不存在 `h < n` 把它钉住。 -/
def ps (ρ : PvsNP.Partial) (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter (fun p => !pinnedInRange ρ n p)

/-- **可用洞表**：`h < n` 且没有被任何 `p < n+1` 的鸽子占住。 -/
def hs (ρ : PvsNP.Partial) (n : ℕ) : List ℕ :=
  (List.range n).filter (fun h => !occupied ρ n h)

/-- ρ 在盒子里只赋真、从不赋假：这是「钉鸽子」，而不是「写鸽子不在某洞」。 -/
def PinOnlyTrueOn (ρ : PvsNP.Partial) (n : ℕ) : Prop :=
  ∀ p h, p < n + 1 → h < n → ρ (phpVar p h) ≠ some false

lemma pinned_eq_true {ρ : PvsNP.Partial} {p h : ℕ} :
    pinned ρ p h = true ↔ ρ (phpVar p h) = some true := by simp [pinned]

lemma mem_ps {ρ : PvsNP.Partial} {n p : ℕ} :
    p ∈ ps ρ n ↔ p < n + 1 ∧ pinnedInRange ρ n p = false := by simp [ps]

lemma mem_hs {ρ : PvsNP.Partial} {n h : ℕ} :
    h ∈ hs ρ n ↔ h < n ∧ occupied ρ n h = false := by simp [hs]

lemma pinnedInRange_eq_false {ρ : PvsNP.Partial} {n p : ℕ} :
    pinnedInRange ρ n p = false ↔ ∀ h < n, ρ (phpVar p h) ≠ some true := by
  simp [pinnedInRange, List.any_eq_false, pinned_eq_true]

lemma occupied_eq_false {ρ : PvsNP.Partial} {n h : ℕ} :
    occupied ρ n h = false ↔ ∀ p < n + 1, ρ (phpVar p h) ≠ some true := by
  simp [occupied, List.any_eq_false, pinned_eq_true]

lemma ps_nodup (ρ : PvsNP.Partial) (n : ℕ) : (ps ρ n).Nodup :=
  List.Nodup.filter _ (List.nodup_range (n := n + 1))

lemma hs_nodup (ρ : PvsNP.Partial) (n : ℕ) : (hs ρ n).Nodup :=
  List.Nodup.filter _ (List.nodup_range (n := n))

lemma mem_ps_lt {ρ : PvsNP.Partial} {n p : ℕ} (hp : p ∈ ps ρ n) : p < n + 1 :=
  (mem_ps.mp hp).1

lemma mem_hs_lt {ρ : PvsNP.Partial} {n h : ℕ} (hh : h ∈ hs ρ n) : h < n :=
  (mem_hs.mp hh).1

/-- 既不是 `some false` 也不是 `some true` 的 `Option Bool` 只能是 `none`。 -/
lemma eq_none_of_not_true_not_false {ρ : PvsNP.Partial} {v : ℕ}
    (hf : ρ v ≠ some false) (ht : ρ v ≠ some true) : ρ v = none := by
  cases hv : ρ v with
  | none => rfl
  | some b => cases b <;> simp_all

/-- **`hs` 的洞对任何盒子里的鸽子都未赋值**：§3 超句关系的核心。 -/
lemma hs_unassigned {ρ : PvsNP.Partial} {n h : ℕ} (hpin : PinOnlyTrueOn ρ n)
    (hh : h ∈ hs ρ n) {p : ℕ} (hp : p < n + 1) : ρ (phpVar p h) = none :=
  eq_none_of_not_true_not_false (hpin p h hp (mem_hs_lt hh))
    ((occupied_eq_false.mp (mem_hs.mp hh).2) p hp)

/-! ## §2 子句级工具 -/

lemma pigeon_literal_mem {n p h : ℕ} (hh : h < n) : (phpVar p h, true) ∈ pigeonClause n p :=
  List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩

lemma not_pos_mem_holeClause {p q h v : ℕ} : (v, true) ∉ holeClause p q h := by
  simp [holeClause]

/-- 正文字包络 `[(p,h), h∈L]` 的宽度恰为 `|L|`（`L` 无重复）。 -/
lemma clauseWidth_posMap (L : List ℕ) (hnd : L.Nodup) (p : ℕ) :
    clauseWidth (L.map (fun h => (phpVar p h, true))) = L.length := by
  have hnodup : (L.map (fun h => phpVar p h)).Nodup :=
    hnd.map (fun a b hab => (phpVar_inj hab).2)
  have h : clauseVars (L.map (fun h => (phpVar p h, true)))
      = (L.map (fun h => phpVar p h)).toFinset := by
    simp [clauseVars, List.map_map, Function.comp_def]
  unfold clauseWidth
  rw [h, List.toFinset_card_of_nodup hnodup, List.length_map]

/-- 存活鸽子的鸽子子句不会被 ρ 满足。 -/
lemma pigeonClause_not_killed {ρ : PvsNP.Partial} {n p : ℕ} (hp : p ∈ ps ρ n) :
    ¬ PvsNP.ResolutionRestriction.ClauseKilled ρ (pigeonClause n p) := by
  rintro ⟨l, hl, hk⟩
  obtain ⟨h, hh, hhl⟩ : ∃ a < n, (phpVar p a, true) = l := by
    simpa [pigeonClause] using hl
  subst hhl
  have htrue : pinnedInRange ρ n p = true :=
    List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, pinned_eq_true.mpr hk⟩
  rw [(mem_ps.mp hp).2] at htrue
  exact Bool.noConfusion htrue

/-! ## §3 正向：正文字句 ⊇ 重命名残余鸽子句；无正文字 ⇒ 宽 ≤ 2 -/

/-- **主定理**：`restrictCNF ρ (php n)` 的每条含正文字子句 `d`，都有一只存活鸽子 `p`，
    使 `d` 逐字包含「`p` 在所有可用洞上」这串正文字（即重命名后的残余鸽子子句）。
    `d` 可能更宽，**不声称相等**。 -/
theorem positive_clause_contains_residual {ρ : PvsNP.Partial} {n : ℕ}
    (hpin : PinOnlyTrueOn ρ n) {d : Clause}
    (hd : d ∈ PvsNP.ResolutionRestriction.restrictCNF ρ (php n))
    (hpos : ∃ v, (v, true) ∈ d) :
    ∃ p, p < n + 1 ∧ p ∈ ps ρ n ∧ ∀ h ∈ hs ρ n, (phpVar p h, true) ∈ d := by
  obtain ⟨c, hc, hnk, rfl⟩ :=
    (PvsNP.ResolutionRestriction.mem_restrictCNF ρ (php n) d).mp hd
  obtain ⟨v, hv⟩ := hpos
  have hvc : (v, true) ∈ c :=
    ((PvsNP.ResolutionRestriction.mem_restrictClause ρ c (v, true)).mp hv).1
  rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, hcl⟩
  · refine ⟨p, hp, ?_, ?_⟩
    · cases hpir : pinnedInRange ρ n p with
      | false => exact mem_ps.mpr ⟨hp, hpir⟩
      | true =>
          obtain ⟨h, hh, hpt⟩ := List.any_eq_true.mp hpir
          exact absurd ⟨(phpVar p h, true), pigeon_literal_mem (List.mem_range.mp hh),
            pinned_eq_true.mp hpt⟩ hnk
    · intro h hhs
      exact (PvsNP.ResolutionRestriction.mem_restrictClause ρ (pigeonClause n p)
        (phpVar p h, true)).mpr ⟨pigeon_literal_mem (mem_hs_lt hhs), hs_unassigned hpin hhs hp⟩
  · rw [hcl] at hvc
    exact absurd hvc (not_pos_mem_holeClause)

/-- **宽度推论**：`restrictCNF ρ (php n)` 的每条正文字句宽 ≥ `|hs|`。 -/
theorem positive_clause_width_ge {ρ : PvsNP.Partial} {n : ℕ}
    (hpin : PinOnlyTrueOn ρ n) {d : Clause}
    (hd : d ∈ PvsNP.ResolutionRestriction.restrictCNF ρ (php n))
    (hpos : ∃ v, (v, true) ∈ d) : (hs ρ n).length ≤ clauseWidth d := by
  obtain ⟨p, _hp, _hpps, hcont⟩ := positive_clause_contains_residual hpin hd hpos
  calc (hs ρ n).length
      = clauseWidth ((hs ρ n).map (fun h => (phpVar p h, true))) :=
        (clauseWidth_posMap (hs ρ n) (hs_nodup ρ n) p).symm
    _ ≤ clauseWidth d := clauseWidth_mono (fun l hl => by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
        exact hcont h hh)

/-- 不含正文字的子句都来自洞子句，宽 ≤ 2：单位句、被占洞上的配对句、空句冲突都归这里。 -/
theorem negative_clause_width_le_two {ρ : PvsNP.Partial} {n : ℕ}
    (hpin : PinOnlyTrueOn ρ n) {d : Clause}
    (hd : d ∈ PvsNP.ResolutionRestriction.restrictCNF ρ (php n))
    (hneg : ∀ v, (v, true) ∉ d) : clauseWidth d ≤ 2 := by
  obtain ⟨c, hc, hnk, rfl⟩ :=
    (PvsNP.ResolutionRestriction.mem_restrictCNF ρ (php n) d).mp hd
  have hsub : ∀ l ∈ PvsNP.ResolutionRestriction.restrictClause ρ c, l ∈ c :=
    fun l hl => ((PvsNP.ResolutionRestriction.mem_restrictClause ρ c l).mp hl).1
  -- `c` 不含正文字：正文字被赋假 ⇒ 违反 `PinOnlyTrueOn`；未赋值 ⇒ 留在 `d`；赋真 ⇒ `c` 已被杀。
  have hcpos : ∀ v, (v, true) ∉ c := by
    intro v hvc
    obtain ⟨p, h, hp, hh, rfl⟩ := mem_php_var_bounds hc hvc
    cases hv : ρ (phpVar p h) with
    | none =>
        exact hneg (phpVar p h)
          ((PvsNP.ResolutionRestriction.mem_restrictClause ρ c (phpVar p h, true)).mpr ⟨hvc, hv⟩)
    | some b => cases b with
        | true => exact hnk ⟨(phpVar p h, true), hvc, hv⟩
        | false => exact hpin p h hp hh hv
  rcases Nat.eq_zero_or_pos n with hzero | hn
  · subst hzero
    rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, _⟩
    · simp [pigeonClause, PvsNP.ResolutionRestriction.restrictClause, clauseWidth, clauseVars]
    · exact absurd hh (by omega)
  · rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
    · exact absurd (pigeon_literal_mem (n := n) (p := p) (h := 0) hn) (hcpos (phpVar p 0))
    · exact le_trans (clauseWidth_mono hsub) (holeClause_width_le_two a b h)

/-! ## §4 反向：残余公式每条子句都有对应 -/

/-- 残余鸽子子句在重命名下就是 `hs` 上的一串正文字。 -/
lemma rename_pigeonClause_eq (L H : List ℕ) (i : ℕ) :
    renameClause (embVar L H) (pigeonClause H.length i)
      = H.map (fun h => (phpVar (L.getD i i) h, true)) := by
  rw [renameClause_pigeonClause]
  have hstep : (List.range H.length).map (fun h => (embVar L H (phpVar i h), true))
      = (List.range H.length).map (fun h => (phpVar (L.getD i i) (H.getD h h), true)) := by
    apply List.map_congr_left
    intro h _
    rw [embVar_phpVar]
  rw [hstep]
  exact map_getD_map_self H (fun h => (phpVar (L.getD i i) h, true))

lemma getD_idxOf_self {L : List ℕ} (_hnd : L.Nodup) {p : ℕ} (hp : p ∈ L) :
    L.getD (L.idxOf p) (L.idxOf p) = p := by
  have hlt := List.idxOf_lt_length_of_mem hp
  rw [List.getD_eq_getElem (l := L) (d := L.idxOf p) hlt]
  exact List.getElem_idxOf hlt

/-- **反向（鸽子句）**：残余第 `idxOf p` 条鸽子句（重命名后）是 `restrictCNF` 某条子句的
    字面量子集。 -/
theorem residual_pigeon_present {ρ : PvsNP.Partial} {n : ℕ}
    (hpin : PinOnlyTrueOn ρ n) {p : ℕ} (hp : p ∈ ps ρ n) :
    ∃ d ∈ PvsNP.ResolutionRestriction.restrictCNF ρ (php n),
      ∀ l ∈ renameClause (embVar (ps ρ n) (hs ρ n))
            (pigeonClause (hs ρ n).length ((ps ρ n).idxOf p)), l ∈ d := by
  have hpp := mem_ps_lt hp
  refine ⟨PvsNP.ResolutionRestriction.restrictClause ρ (pigeonClause n p), ?_, ?_⟩
  · exact (PvsNP.ResolutionRestriction.mem_restrictCNF ρ (php n) _).mpr
      ⟨pigeonClause n p, pigeonClause_mem_php hpp, pigeonClause_not_killed hp, rfl⟩
  · intro l hl
    rw [rename_pigeonClause_eq, getD_idxOf_self (ps_nodup ρ n) hp] at hl
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
    exact (PvsNP.ResolutionRestriction.mem_restrictClause ρ (pigeonClause n p)
      (phpVar p h, true)).mpr ⟨pigeon_literal_mem (mem_hs_lt hh), hs_unassigned hpin hh hpp⟩

/-- **反向（洞句）**：可用洞 `h` 上两只存活鸽子的残余洞子句在 `restrictCNF` 里逐字相等。 -/
theorem residual_hole_present {ρ : PvsNP.Partial} {n p q h : ℕ}
    (hpin : PinOnlyTrueOn ρ n) (hp : p ∈ ps ρ n) (hq : q ∈ ps ρ n)
    (hpq : p < q) (hh : h ∈ hs ρ n) :
    PvsNP.ResolutionRestriction.restrictClause ρ (holeClause p q h)
        = [(phpVar p h, false), (phpVar q h, false)] ∧
      [(phpVar p h, false), (phpVar q h, false)]
        ∈ PvsNP.ResolutionRestriction.restrictCNF ρ (php n) := by
  have hpp := mem_ps_lt hp
  have hqq := mem_ps_lt hq
  have hhn := mem_hs_lt hh
  have hres : PvsNP.ResolutionRestriction.restrictClause ρ (holeClause p q h)
      = [(phpVar p h, false), (phpVar q h, false)] := by
    simp [PvsNP.ResolutionRestriction.restrictClause, holeClause,
      hs_unassigned hpin hh hpp, hs_unassigned hpin hh hqq]
  refine ⟨hres, ?_⟩
  rw [← hres]
  refine (PvsNP.ResolutionRestriction.mem_restrictCNF ρ (php n) _).mpr
    ⟨holeClause p q h, holeClause_mem_php hpp hqq hpq hhn, ?_, rfl⟩
  rintro ⟨l, hl, hk⟩
  simp only [holeClause, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact hpin p h hpp hhn hk
  · exact hpin q h hqq hhn hk

/-! ## §5 宽度下界：直接接在 `restrictCNF` 上 -/

/-- **主推论**：`restrictCNF ρ (php n)` 的任何反驳宽度 ≥ `|hs|`（直接数正文字）。 -/
theorem restrictCNF_width_ge {ρ : PvsNP.Partial} {n k : ℕ}
    (hpin : PinOnlyTrueOn ρ n) (hk : (hs ρ n).length = k)
    {π : ResProof} (h : IsRefutation π (PvsNP.ResolutionRestriction.restrictCNF ρ (php n))) :
    k ≤ proofWidth π := by
  subst hk
  exact width_ge_of_positive_clauses (fun d hd hpos => positive_clause_width_ge hpin hd hpos) h

/-- 一致性：本 ρ 造出的残余公式一旦满足 `|ps| = |hs|+1`，就是一个 `php |hs|`，
    `residual_width_lower` 可直接套。 -/
theorem residual_width_lower_at {ρ : PvsNP.Partial} {n : ℕ}
    (hplen : (ps ρ n).length = (hs ρ n).length + 1) {π : ResProof}
    (hπ : IsRefutation π (residualCNF (ps ρ n) (hs ρ n))) :
    (hs ρ n).length ≤ proofWidth π :=
  residual_width_lower (hs ρ n).length (ps ρ n) (hs ρ n) (hs_nodup ρ n) rfl hplen hπ

/-! ## §6 具体实例：n=2、鸽子 0 钉在洞 0 上 -/

/-- 只把 `(0,0)` 钉住的限制。 -/
def ρpin00 : PvsNP.Partial := fun v => if v = phpVar 0 0 then some true else none

/-- 留下存活鸽子 `1,2`、可用洞 `1`：残余是 `php 1`，`|ps| = |hs| + 1`。 -/
example : ps ρpin00 2 = [1, 2] := by decide
example : hs ρpin00 2 = [1] := by decide
example : (ps ρpin00 2).length = (hs ρpin00 2).length + 1 := by decide

/-- `ρpin00` 在 `n=2` 上只赋真。 -/
theorem pinOnlyTrueOn_pin00 : PinOnlyTrueOn ρpin00 2 := by
  intro p h _ _
  by_cases hc : phpVar p h = phpVar 0 0 <;> simp [ρpin00, hc]

/-- 4 步反驳：两单位句把鸽子 1、2 推到洞 1，再用洞 1 配对句归结为空。 -/
def ρpinProof : ResProof :=
  [ ⟨phpVar 1 0, [(phpVar 1 0, true), (phpVar 1 1, true)], [(phpVar 1 0, false)],
      [(phpVar 1 1, true)]⟩,
    ⟨phpVar 2 0, [(phpVar 2 0, true), (phpVar 2 1, true)], [(phpVar 2 0, false)],
      [(phpVar 2 1, true)]⟩,
    ⟨phpVar 1 1, [(phpVar 1 1, true)], [(phpVar 1 1, false), (phpVar 2 1, false)],
      [(phpVar 2 1, false)]⟩,
    ⟨phpVar 2 1, [(phpVar 2 1, true)], [(phpVar 2 1, false)], []⟩ ]

theorem ρpinProof_isRefutation :
    IsRefutation ρpinProof (PvsNP.ResolutionRestriction.restrictCNF ρpin00 (php 2)) :=
  isRefutationB_iff _ _ |>.mp (by decide)

/-- 主推论在具体实例上读出 `1 ≤ proofWidth`（非空真）。 -/
theorem width_lower_concrete : 1 ≤ proofWidth ρpinProof :=
  restrictCNF_width_ge pinOnlyTrueOn_pin00 (by decide) ρpinProof_isRefutation

/-- **诚实反例**：`[¬(1,0), ¬(2,0)]` 在 `restrictCNF` 里（被占洞 0 上两只存活鸽子的配对），
    却不在残余公式 `residualCNF [1,2] [1]` 里。桥**不是**公式相等。 -/
theorem occupied_hole_pair_extra :
    ([(phpVar 1 0, false), (phpVar 2 0, false)] : Clause)
        ∈ PvsNP.ResolutionRestriction.restrictCNF ρpin00 (php 2) ∧
      ([(phpVar 1 0, false), (phpVar 2 0, false)] : Clause) ∉ residualCNF [1, 2] [1] := by
  refine ⟨by decide, ?_⟩
  rw [residualCNF_eq_explicit [1, 2] [1] (by decide)]
  decide

-- 两张表；残余子句数 = 3（php 1）；证明宽度 = 2；反例 = true ∧ false
#eval (ps ρpin00 2, hs ρpin00 2)
#eval (residualCNF [1, 2] [1]).length
#eval proofWidth ρpinProof
#eval ([(phpVar 1 0, false), (phpVar 2 0, false)] : Clause)
        ∈ PvsNP.ResolutionRestriction.restrictCNF ρpin00 (php 2)
#eval ([(phpVar 1 0, false), (phpVar 2 0, false)] : Clause) ∈ residualCNF [1, 2] [1]

end PvsNP.PHPRestrictBridge
