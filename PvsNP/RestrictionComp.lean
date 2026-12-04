/-
  PvsNP/RestrictionComp.lean — 限制的**复合律**（iterated restrictions 的机械前提）
  ## 诚实条款
  * 只证**机械恒等式**：两个限制「先 σ 后 ρ」作用 = 合并后的限制作用一次。
    这是第 5 步「迭代限制」的纯组合前提。
  * **不含任何概率断言**。switching lemma 的概率/计数部分完全不在这张卡。
  * 冲突情形**不假装成限制**：公共坐标上取值不同时并集不再合法，`compose` 记 `none`；
    此时等式**确实不成立**（§6 有反例：左边恒真、右边非恒真），所以主定理按判死条款
    写成**条件式**（前提 `compose ρ σ = some τ`，等价于 `AgreeOn ρ σ`），
    并分别陈述「无冲突时」与「有冲突时」。
  内容：`AgreeOn/compose`；`killsLit/satLit` 的并集律；`applyTermOpt/applyDNFOpt`；
  `applyTermR_union`（项级）；`applyDNF_union`（DNF 级，含「项被杀」「满足成空项」边界）；
  `applyTermR_comp/applyDNF_comp/applyDNF_iter`；§6 验算 + 冲突反例。
  零 `sorry` / `admit` / 新 `axiom`；不用 `native_decide`。
-/
import PvsNP.RestrictionBase
namespace PvsNP.RestrictionComp
open PvsNP.RestrictionBase Classical
/-! ## §1 相容（无冲突）与合成 -/
/-- `ρ` 与 `σ` 在公共坐标上取值一致 —— 即「无冲突」。 -/
def AgreeOn {n : ℕ} (ρ σ : Restriction n) : Prop :=
  ∀ p ∈ ρ, ∀ q ∈ σ, p.1 = q.1 → p.2 = q.2
/-- 合成：无冲突 ⇒ 并集；有冲突 ⇒ `none`（记「矛盾」）。 -/
noncomputable def compose {n : ℕ} (ρ σ : Restriction n) : Option (Restriction n) :=
  if AgreeOn ρ σ then some (ρ ∪ σ) else none
/-- `compose ρ σ = some τ` ⇒ 无冲突，且 `τ = ρ ∪ σ`。 -/
theorem compose_spec {n : ℕ} {ρ σ τ : Restriction n} (h : compose ρ σ = some τ) :
    AgreeOn ρ σ ∧ τ = ρ ∪ σ := by
  classical
  unfold compose at h
  by_cases hag : AgreeOn ρ σ
  · rw [if_pos hag] at h; exact ⟨hag, (Option.some.inj h).symm⟩
  · rw [if_neg hag] at h; exact absurd h (by simp)
/-- 有冲突时 `compose` 记「矛盾」（不断言任何改写等式）。 -/
theorem compose_none_of_not_agree {n : ℕ} {ρ σ : Restriction n} (h : ¬ AgreeOn ρ σ) :
    compose ρ σ = none := by
  classical
  unfold compose
  rw [if_neg h]
/-! ## §2 文字级：杀 / 满足 在并集上的行为 -/
lemma killsLit_union {n : ℕ} (ρ σ : Restriction n) (l : Dnf.Lit) :
    killsLit (ρ ∪ σ) l = (killsLit ρ l || killsLit σ l) := by
  simp only [killsLit, Finset.mem_union]
  by_cases hp : (l.var, !(need l)) ∈ ρ <;>
    by_cases hq : (l.var, !(need l)) ∈ σ <;> simp [hp, hq]
lemma satLit_union {n : ℕ} (ρ σ : Restriction n) (l : Dnf.Lit) :
    satLit (ρ ∪ σ) l = (satLit ρ l || satLit σ l) := by
  simp only [satLit, Finset.mem_union]
  by_cases hp : (l.var, need l) ∈ ρ <;>
    by_cases hq : (l.var, need l) ∈ σ <;> simp [hp, hq]
/-- 一致时：`σ` 若已满足某文字，则 `ρ` 不可能杀它。 -/
lemma killsLit_eq_false_of_agree_of_sat {n : ℕ} {ρ σ : Restriction n} {l : Dnf.Lit}
    (h : AgreeOn ρ σ) (hs : satLit σ l = true) : killsLit ρ l = false := by
  cases hk : killsLit ρ l with
  | false => rfl
  | true =>
      exfalso
      have h1 : (l.var, !(need l)) ∈ ρ := (killsLit_iff ρ l).mp hk
      have h2 : (l.var, need l) ∈ σ := (satLit_iff σ l).mp hs
      have hc := h (l.var, !(need l)) h1 (l.var, need l) h2 rfl
      cases l <;> simp [need] at hc
/-! ## §3 项级：复合律 -/
/-- 把改写提到 `Option` 上：`none`（该层已恒真/被杀）透传。 -/
def applyTermOpt {n : ℕ} (ρ : Restriction n) : Option Dnf.Term → Option Dnf.Term
  | none => none
  | some t => applyTermR ρ t
lemma applyTermR_cons_none {n : ℕ} {ρ : Restriction n} {l : Dnf.Lit} {t : Dnf.Term}
    (h : applyTermR ρ t = none) : applyTermR ρ (l :: t) = none := by
  rw [show applyTermR ρ (l :: t) = (match applyTermR ρ t with
      | none => none
      | some s => if killsLit ρ l then none
                  else if satLit ρ l then some s
                  else some (l :: s)) from rfl, h]
lemma applyTermR_cons_some {n : ℕ} {ρ : Restriction n} {l : Dnf.Lit} {t s : Dnf.Term}
    (h : applyTermR ρ t = some s) :
    applyTermR ρ (l :: t)
      = (if killsLit ρ l then none
         else if satLit ρ l then some s
         else some (l :: s)) := by
  rw [show applyTermR ρ (l :: t) = (match applyTermR ρ t with
      | none => none
      | some s => if killsLit ρ l then none
                  else if satLit ρ l then some s
                  else some (l :: s)) from rfl, h]
/-- **项级复合律**：无冲突时，「先 σ 后 ρ」=「并集一次」。 -/
theorem applyTermR_union {n : ℕ} {ρ σ : Restriction n} (h : AgreeOn ρ σ) (t : Dnf.Term) :
    applyTermOpt ρ (applyTermR σ t) = applyTermR (ρ ∪ σ) t := by
  induction t with
  | nil => rfl
  | cons l t ih =>
      cases ht : applyTermR σ t with
      | none =>
          have hu : applyTermR (ρ ∪ σ) t = none := by
            have h1 := ih; rw [ht] at h1
            simpa only [applyTermOpt] using h1.symm
          rw [applyTermR_cons_none ht, applyTermR_cons_none hu]
          rfl
      | some s =>
          have hu : applyTermR (ρ ∪ σ) t = applyTermR ρ s := by
            have h1 := ih; rw [ht] at h1
            simpa only [applyTermOpt] using h1.symm
          by_cases hk : killsLit σ l = true
          · have hkU : killsLit (ρ ∪ σ) l = true := by simp [killsLit_union, hk]
            have hσ : applyTermR σ (l :: t) = none := by
              rw [applyTermR_cons_some ht, if_pos hk]
            cases hr : applyTermR ρ s with
            | none =>
                have hu' : applyTermR (ρ ∪ σ) t = none := by rw [hu, hr]
                rw [hσ, applyTermR_cons_none hu']; rfl
            | some w =>
                have hu' : applyTermR (ρ ∪ σ) t = some w := by rw [hu, hr]
                have hU : applyTermR (ρ ∪ σ) (l :: t) = none := by
                  rw [applyTermR_cons_some hu', if_pos hkU]
                rw [hσ, hU]; rfl
          · have hkf : killsLit σ l = false := by
              cases hv : killsLit σ l with
              | false => rfl
              | true => exact absurd hv hk
            by_cases hs : satLit σ l = true
            · have hkr : killsLit ρ l = false := killsLit_eq_false_of_agree_of_sat h hs
              have hkU : killsLit (ρ ∪ σ) l = false := by simp [killsLit_union, hkf, hkr]
              have hsU : satLit (ρ ∪ σ) l = true := by simp [satLit_union, hs]
              have hσ : applyTermR σ (l :: t) = some s := by
                rw [applyTermR_cons_some ht, if_neg hk, if_pos hs]
              cases hr : applyTermR ρ s with
              | none =>
                  have hu' : applyTermR (ρ ∪ σ) t = none := by rw [hu, hr]
                  rw [hσ, applyTermR_cons_none hu']
                  simp only [applyTermOpt]; exact hr
              | some w =>
                  have hu' : applyTermR (ρ ∪ σ) t = some w := by rw [hu, hr]
                  have hU : applyTermR (ρ ∪ σ) (l :: t) = some w := by
                    rw [applyTermR_cons_some hu', if_neg (by simp [hkU]), if_pos hsU]
                  rw [hσ, hU]
                  simp only [applyTermOpt]; exact hr
            · have hsf : satLit σ l = false := by
                cases hv : satLit σ l with
                | false => rfl
                | true => exact absurd hv hs
              have hkU : killsLit (ρ ∪ σ) l = killsLit ρ l := by
                simp [killsLit_union, hkf, Bool.or_false]
              have hsU : satLit (ρ ∪ σ) l = satLit ρ l := by
                simp [satLit_union, hsf, Bool.or_false]
              have hσkeep : applyTermR σ (l :: t) = some (l :: s) := by
                rw [applyTermR_cons_some ht, if_neg hk, if_neg hs]
              rw [hσkeep]
              simp only [applyTermOpt]
              cases hr : applyTermR ρ s with
              | none =>
                  have hu' : applyTermR (ρ ∪ σ) t = none := by rw [hu, hr]
                  rw [applyTermR_cons_none hr, applyTermR_cons_none hu']
              | some w =>
                  have hu' : applyTermR (ρ ∪ σ) t = some w := by rw [hu, hr]
                  rw [applyTermR_cons_some hr, applyTermR_cons_some hu', hkU, hsU]
/-! ## §4 DNF 级：复合律 -/
/-- 把改写提到 `Option` 上：`none`（整体恒真）透传。 -/
def applyDNFOpt {n : ℕ} (ρ : Restriction n) : Option Dnf.DNF → Option Dnf.DNF
  | none => none
  | some d => applyDNF ρ d
lemma applyDNF_cons_kill {n : ℕ} {ρ : Restriction n} {t : Dnf.Term} {ts : Dnf.DNF}
    (h : applyTermR ρ t = none) : applyDNF ρ (t :: ts) = applyDNF ρ ts := by
  rw [show applyDNF ρ (t :: ts) = (match applyTermR ρ t with
      | none => applyDNF ρ ts
      | some u => if u.isEmpty then none
                  else match applyDNF ρ ts with
                       | none => none
                       | some us => some (u :: us)) from rfl, h]
lemma applyDNF_cons_true {n : ℕ} {ρ : Restriction n} {t : Dnf.Term} {ts : Dnf.DNF}
    (h : applyTermR ρ t = some []) : applyDNF ρ (t :: ts) = none := by
  rw [show applyDNF ρ (t :: ts) = (match applyTermR ρ t with
      | none => applyDNF ρ ts
      | some u => if u.isEmpty then none
                  else match applyDNF ρ ts with
                       | none => none
                       | some us => some (u :: us)) from rfl, h]
  simp
lemma applyDNF_cons_pos {n : ℕ} {ρ : Restriction n} {t : Dnf.Term} {ts : Dnf.DNF}
    {u : Dnf.Lit} {us : Dnf.Term} (h : applyTermR ρ t = some (u :: us)) :
    applyDNF ρ (t :: ts)
      = (match applyDNF ρ ts with
         | none => none
         | some ts' => some ((u :: us) :: ts')) := by
  rw [show applyDNF ρ (t :: ts) = (match applyTermR ρ t with
      | none => applyDNF ρ ts
      | some u => if u.isEmpty then none
                  else match applyDNF ρ ts with
                       | none => none
                       | some us => some (u :: us)) from rfl, h]
  simp
/-- **DNF 级复合律**：无冲突时，「先 σ 再 ρ」=「并集一次」。 -/
theorem applyDNF_union {n : ℕ} {ρ σ : Restriction n} (h : AgreeOn ρ σ) (d : Dnf.DNF) :
    applyDNFOpt ρ (applyDNF σ d) = applyDNF (ρ ∪ σ) d := by
  induction d with
  | nil => rfl
  | cons t ts ih =>
      have htU := applyTermR_union h t
      cases ht : applyTermR σ t with
      | none =>
          have hu : applyTermR (ρ ∪ σ) t = none := by
            have h1 := htU; rw [ht] at h1
            simpa only [applyTermOpt] using h1.symm
          rw [applyDNF_cons_kill ht, applyDNF_cons_kill hu]
          exact ih
      | some s =>
          have hu : applyTermR (ρ ∪ σ) t = applyTermR ρ s := by
            have h1 := htU; rw [ht] at h1
            simpa only [applyTermOpt] using h1.symm
          rcases s with _ | ⟨u, us⟩
          · have hσ : applyDNF σ (t :: ts) = none := applyDNF_cons_true ht
            have hu' : applyTermR (ρ ∪ σ) t = some [] := by rw [hu]; rfl
            have hU : applyDNF (ρ ∪ σ) (t :: ts) = none := applyDNF_cons_true hu'
            rw [hσ, hU]; rfl
          · have hσ : applyDNF σ (t :: ts)
                = (match applyDNF σ ts with
                   | none => none
                   | some ts' => some ((u :: us) :: ts')) := applyDNF_cons_pos ht
            cases hr : applyTermR ρ (u :: us) with
            | none =>
                have hu' : applyTermR (ρ ∪ σ) t = none := by rw [hu, hr]
                have hU : applyDNF (ρ ∪ σ) (t :: ts) = applyDNF (ρ ∪ σ) ts :=
                  applyDNF_cons_kill hu'
                rw [hσ, hU]
                cases hd : applyDNF σ ts with
                | none =>
                    dsimp only; simp only [applyDNFOpt]
                    have hz : applyDNF (ρ ∪ σ) ts = none := by
                      have h2 := ih; rw [hd] at h2
                      simpa only [applyDNFOpt] using h2.symm
                    rw [hz]
                | some ts' =>
                    dsimp only; simp only [applyDNFOpt]
                    have hz : applyDNF ρ ts' = applyDNF (ρ ∪ σ) ts := by
                      have h2 := ih; rw [hd] at h2
                      simpa only [applyDNFOpt] using h2
                    rw [applyDNF_cons_kill (t := u :: us) (ts := ts') hr, hz]
            | some s' =>
                rcases s' with _ | ⟨v, vs⟩
                · have hu' : applyTermR (ρ ∪ σ) t = some [] := by rw [hu, hr]
                  have hU : applyDNF (ρ ∪ σ) (t :: ts) = none := applyDNF_cons_true hu'
                  rw [hσ, hU]
                  cases hd : applyDNF σ ts with
                  | none => rfl
                  | some ts' =>
                      dsimp only; simp only [applyDNFOpt]
                      rw [applyDNF_cons_true (t := u :: us) (ts := ts') hr]
                · have hu' : applyTermR (ρ ∪ σ) t = some (v :: vs) := by rw [hu, hr]
                  have hU : applyDNF (ρ ∪ σ) (t :: ts)
                      = (match applyDNF (ρ ∪ σ) ts with
                         | none => none
                         | some us' => some ((v :: vs) :: us')) := applyDNF_cons_pos hu'
                  rw [hσ, hU]
                  cases hd : applyDNF σ ts with
                  | none =>
                      dsimp only; simp only [applyDNFOpt]
                      have hz : applyDNF (ρ ∪ σ) ts = none := by
                        have h2 := ih; rw [hd] at h2
                        simpa only [applyDNFOpt] using h2.symm
                      rw [hz]
                  | some ts' =>
                      dsimp only; simp only [applyDNFOpt]
                      have hz : applyDNF ρ ts' = applyDNF (ρ ∪ σ) ts := by
                        have h2 := ih; rw [hd] at h2
                        simpa only [applyDNFOpt] using h2
                      rw [applyDNF_cons_pos (u := v) (us := vs) hr, ← hz]
/-! ## §5 `compose` 口径的三条定理 -/
/-- **项级（`compose` 版）**。 -/
theorem applyTermR_comp {n : ℕ} {ρ σ τ : Restriction n} (h : compose ρ σ = some τ)
    (t : Dnf.Term) :
    applyTermOpt ρ (applyTermR σ t) = applyTermR τ t := by
  obtain ⟨hag, rfl⟩ := compose_spec h
  exact applyTermR_union hag t
/-- **主定理（`compose` 版）**：DNF 级复合律。 -/
theorem applyDNF_comp {n : ℕ} {ρ σ τ : Restriction n} (h : compose ρ σ = some τ)
    (d : Dnf.DNF) :
    applyDNFOpt ρ (applyDNF σ d) = applyDNF τ d := by
  obtain ⟨hag, rfl⟩ := compose_spec h
  exact applyDNF_union hag d
/-- **推论 `applyDNF_iter`**：`d` 上先套 `ρ₁` 再套 `ρ₂`，等价于套合并后的限制
    （`compose ρ₂ ρ₁`）一次 —— 正是 iterated restrictions 需要的那条。 -/
theorem applyDNF_iter {n : ℕ} {ρ₁ ρ₂ τ : Restriction n} (h : compose ρ₂ ρ₁ = some τ)
    (d : Dnf.DNF) :
    applyDNFOpt ρ₂ (applyDNF ρ₁ d) = applyDNF τ d :=
  applyDNF_comp h d
/-! ## §6 具体验算 -/
def exR₁ : Restriction 2 := {(0, true)}
def exS₂ : Restriction 2 := {(1, false)}
/-- `D = (x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)`（异或）。 -/
def exD₂ : Dnf.DNF :=
  [[Dnf.Lit.pos 0, Dnf.Lit.neg 1], [Dnf.Lit.neg 0, Dnf.Lit.pos 1]]
-- 无冲突：`compose` 给出并集（定理，不是 `#eval` —— `compose` 用了经典可判定性）
example : compose exR₁ exS₂ = some (exR₁ ∪ exS₂) := by
  have hag : AgreeOn exR₁ exS₂ := by
    intro p hp q hq heq
    simp [exR₁] at hp
    simp [exS₂] at hq
    subst hp; subst hq
    exact absurd heq (by simp)
  unfold compose
  exact if_pos hag
-- 两侧的 `Option DNF` **完全相等**（不只是同真值）
#eval decide (applyDNFOpt exR₁ (applyDNF exS₂ exD₂) = applyDNF (exR₁ ∪ exS₂) exD₂)
def exC₁ : Restriction 1 := {(0, true)}
def exC₂ : Restriction 1 := {(0, false)}
def exD₃ : Dnf.DNF := [[Dnf.Lit.neg 0]]
-- 冲突：`compose` 记矛盾（`none`）—— 同样是机器验证的定理
example : compose exC₁ exC₂ = none := by
  apply compose_none_of_not_agree
  intro hag
  have h1 : ((0, true) : ℕ × Bool) ∈ exC₁ := by simp [exC₁]
  have h2 : ((0, false) : ℕ × Bool) ∈ exC₂ := by simp [exC₂]
  have hc : true = false := hag (0, true) h1 (0, false) h2 rfl
  exact Bool.false_ne_true hc.symm
-- 冲突下等式**确实不成立**：左边恒真（none ⇒ true），右边不恒真（some [] ⇒ false）
#eval (applyDNFOpt exC₁ (applyDNF exC₂ exD₃)).isNone
#eval (applyDNF (exC₁ ∪ exC₂) exD₃).isNone
#eval decide (applyDNFOpt exC₁ (applyDNF exC₂ exD₃) = applyDNF (exC₁ ∪ exC₂) exD₃)
#print axioms applyDNF_union
#print axioms applyDNF_iter
end PvsNP.RestrictionComp
