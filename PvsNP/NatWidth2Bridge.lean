/-
  PvsNP/NatWidth2Bridge.lean — §M1 桥接：把「自然宽度 ≤2」这一自然电路类接回深度 3 下界。

  背景（审计 §L1，机检）：`depth3_all_gates_uncond` 的前提是 `widthOK (normA c)`，
  它只约束「归一化后孩子全是文字的门 ≤2 孩子」，且 `normA` 只摊平不拆细 ——
  二元 ∨-树归一化后变成 4 宽门 ⇒ 前提假。故定理覆盖面 <「所有宽度 ≤2 的深度 3 电路」。

  本文件：
  1. `NatWidth2 c`：原电路（不是 `normA c`）每个 ∧/∨ 门孩子数 ≤2；配 Bool 版互推。
  2. `nat_widthOK`：`NatWidth2 c → widthOK c`（真，结构归纳）。
  3. **`NatWidth2 c → widthOK (normA c)` 是假的**：`tree4` 是二元 ∨-树（每个门 2 孩子），
     `NatWidth2 tree4` 真但 `¬ widthOK (normA tree4)`（机检反例，n=4）。
  4. 仍可桥接的自然子类：`Alt c`（同型父子不出现，即门型严格交替）。
     证 `alt_normA : Alt c → normA c = c`，于是 `NatWidth2 ∧ Alt ⇒ widthOK (normA c)`，
     得到 `depth3_natWidth2_alt_uncond`。n=2 的 XOR 电路同时满足全部前提（非空真）。
  5. 诚实：完整 `NatWidth2` 类**未被**下界约束（`tree4` 反例）；只桥了 `NatWidth2 ∧ Alt`。

  零 sorry / admit / 新 axiom；不用 `native_decide`。
-/
import PvsNP.Depth3AllGates
open PvsNP.Target PvsNP.Depth3Normalize
set_option linter.unusedVariables false
namespace PvsNP.NatWidthBridge
open PvsNP.Depth3Capstone
variable {n : ℕ}

/-! ## 1 自然类：原电路每个 ∧/∨ 门孩子数 ≤2 -/
mutual
def NatWidth2 : Circuit n → Prop
  | .lit _ _ => True
  | .and cs => cs.length ≤ 2 ∧ NatWidth2L cs
  | .or cs => cs.length ≤ 2 ∧ NatWidth2L cs
def NatWidth2L : List (Circuit n) → Prop
  | [] => True
  | c :: cs => NatWidth2 c ∧ NatWidth2L cs
end

lemma NatWidth2L_forall : ∀ {cs : List (Circuit n)}, NatWidth2L cs → ∀ d ∈ cs, NatWidth2 d
  | [], _, d, hd => by simp at hd
  | c :: cs, h, d, hd => by
      obtain ⟨h1, h2⟩ := h
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact h1
      · exact NatWidth2L_forall h2 d hd'

/-! `NatWidth2` 的 Bool 版（可直接 `decide`）。 -/
mutual
def NatWidth2b : Circuit n → Bool
  | .lit _ _ => true
  | .and cs => decide (cs.length ≤ 2) && NatWidth2Lb cs
  | .or cs => decide (cs.length ≤ 2) && NatWidth2Lb cs
def NatWidth2Lb : List (Circuit n) → Bool
  | [] => true
  | c :: cs => NatWidth2b c && NatWidth2Lb cs
end

mutual
lemma NatWidth2b_eq : ∀ (c : Circuit n), NatWidth2b c = true ↔ NatWidth2 c
  | .lit _ _ => by simp [NatWidth2b, NatWidth2]
  | .and cs => by
      simp only [NatWidth2b, Bool.and_eq_true, decide_eq_true_eq, NatWidth2Lb_eq, NatWidth2]
  | .or cs => by
      simp only [NatWidth2b, Bool.and_eq_true, decide_eq_true_eq, NatWidth2Lb_eq, NatWidth2]
lemma NatWidth2Lb_eq : ∀ (cs : List (Circuit n)), NatWidth2Lb cs = true ↔ NatWidth2L cs
  | [] => by simp [NatWidth2Lb, NatWidth2L]
  | c :: cs => by simp [NatWidth2Lb, NatWidth2L, NatWidth2b_eq, NatWidth2Lb_eq]
end

/-! ## 2 `NatWidth2 ⇒ widthOK`（原电路，不经 normA） -/
lemma nat_widthOK : ∀ (c : Circuit n), NatWidth2 c → widthOK c
  | .lit _ _, _ => by simp [widthOK]
  | .and cs, h => by
      simp only [NatWidth2] at h
      simp only [widthOK]
      exact ⟨fun _ => h.1, fun d hd => nat_widthOK d (NatWidth2L_forall h.2 d hd)⟩
  | .or cs, h => by
      simp only [NatWidth2] at h
      simp only [widthOK]
      exact ⟨fun _ => h.1, fun d hd => nat_widthOK d (NatWidth2L_forall h.2 d hd)⟩

/-! ## 3 反例：`NatWidth2 c → widthOK (normA c)` 是**假**的 -/
def lit4 (i : Fin 4) (b : Bool) : Circuit 4 := .lit i b
/-- 二元 ∨-树：每个门恰好 2 个孩子。 -/
def tree4 : Circuit 4 :=
  .or [.or [lit4 0 true, lit4 1 true], .or [lit4 2 true, lit4 3 true]]

lemma tree4_nat : NatWidth2 tree4 := by rw [← NatWidth2b_eq]; decide
lemma tree4_depth : depthC tree4 ≤ 3 := by decide
lemma tree4_size : sizeC tree4 = 4 := by decide

/-! `widthOK` 的可判定版（本文件自带，避免依赖 /tmp 审计稿）。 -/
mutual
def widthOKb : Circuit n → Bool
  | .lit _ _ => true
  | .and cs => (if cs.all isLitC = true then decide (cs.length ≤ 2) else true) && widthOKLb cs
  | .or cs => (if cs.all isLitC = true then decide (cs.length ≤ 2) else true) && widthOKLb cs
def widthOKLb : List (Circuit n) → Bool
  | [] => true
  | c :: cs => widthOKb c && widthOKLb cs
end

mutual
lemma widthOKb_eq : ∀ (c : Circuit n), widthOKb c = true ↔ widthOK c
  | .lit _ _ => by simp [widthOKb, widthOK]
  | .and cs => by
      simp only [widthOKb, Bool.and_eq_true, widthOKLb_eq, widthOK]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        intro hall
        rw [if_pos hall] at h1
        exact of_decide_eq_true h1
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_cases hall : cs.all isLitC = true
        · simp [hall, decide_eq_true (h1 hall)]
        · simp [hall]
  | .or cs => by
      simp only [widthOKb, Bool.and_eq_true, widthOKLb_eq, widthOK]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        intro hall
        rw [if_pos hall] at h1
        exact of_decide_eq_true h1
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_cases hall : cs.all isLitC = true
        · simp [hall, decide_eq_true (h1 hall)]
        · simp [hall]
lemma widthOKLb_eq : ∀ (cs : List (Circuit n)), widthOKLb cs = true ↔ ∀ c ∈ cs, widthOK c
  | [] => by simp [widthOKLb]
  | c :: cs => by
      rw [widthOKLb, Bool.and_eq_true, widthOKLb_eq, widthOKb_eq]
      constructor
      · rintro ⟨h1, h2⟩ d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact h1
        · exact h2 d hd'
      · intro h
        exact ⟨h c (by simp), fun d hd => h d (by simp [hd])⟩
end

/-- **反例（机检）**：每个门 ≤2 孩子，但归一化把 2+2 摊成 4 宽字面门。 -/
lemma tree4_norm_fails : ¬ widthOK (normA tree4) := by
  rw [← widthOKb_eq]; decide

theorem nat_implies_hw_false :
    ∃ c : Circuit 4, NatWidth2 c ∧ ¬ widthOK (normA c) :=
  ⟨tree4, tree4_nat, tree4_norm_fails⟩

/-! ## 4 可桥接的自然子类：门型严格交替（同型父子不出现） -/
def isAndC : Circuit n → Bool
  | .and _ => true
  | _ => false
def isOrC : Circuit n → Bool
  | .or _ => true
  | _ => false

lemma bnot_true_elim {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

mutual
def Altb : Circuit n → Bool
  | .lit _ _ => true
  | .and cs => cs.all (fun d => !isAndC d) && AltLb cs
  | .or cs => cs.all (fun d => !isOrC d) && AltLb cs
def AltLb : List (Circuit n) → Bool
  | [] => true
  | c :: cs => Altb c && AltLb cs
end

/-- 门型严格交替（可判定版）。 -/
def Alt (c : Circuit n) : Prop := Altb c = true

lemma AltLb_forall : ∀ {cs : List (Circuit n)}, AltLb cs = true → ∀ d ∈ cs, Alt d
  | [], h, d, hd => by simp at hd
  | c :: cs, h, d, hd => by
      simp only [AltLb, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact h1
      · exact AltLb_forall h2 d hd'

mutual
/-- 门型交替 ⇒ `normA` 是恒等（没有同型父子可合并/摊平）。 -/
lemma alt_normA : ∀ (c : Circuit n), Alt c → normA c = c
  | .lit _ _, _ => rfl
  | .and cs, h => by
      simp only [Alt, Altb, Bool.and_eq_true] at h
      obtain ⟨hNo, hAlt⟩ := h
      show Circuit.and (normLA cs) = Circuit.and cs
      rw [alt_normLA cs (fun d hd => bnot_true_elim (List.all_eq_true.mp hNo d hd)) hAlt]
  | .or cs, h => by
      simp only [Alt, Altb, Bool.and_eq_true] at h
      obtain ⟨hNo, hAlt⟩ := h
      show Circuit.or (normLO cs) = Circuit.or cs
      rw [alt_normLO cs (fun d hd => bnot_true_elim (List.all_eq_true.mp hNo d hd)) hAlt]
lemma alt_normLA : ∀ (cs : List (Circuit n)), (∀ d ∈ cs, isAndC d = false) →
    AltLb cs = true → normLA cs = cs
  | [], _, _ => rfl
  | c :: cs, hNo, hAlt => by
      rw [normLA_cons]
      have hc : isAndC c = false := hNo c (by simp)
      simp only [AltLb, Bool.and_eq_true] at hAlt
      obtain ⟨hA1, hA2⟩ := hAlt
      have hcn : normA c = c := alt_normA c hA1
      have hnk : flatAndKids c = [c] := by
        unfold flatAndKids
        rw [hcn]
        cases c with
        | lit i b => rfl
        | and ds => simp [isAndC] at hc
        | or ds => rfl
      rw [hnk]
      rw [alt_normLA cs (fun d hd => hNo d (by simp [hd])) hA2]
      rfl
lemma alt_normLO : ∀ (cs : List (Circuit n)), (∀ d ∈ cs, isOrC d = false) →
    AltLb cs = true → normLO cs = cs
  | [], _, _ => rfl
  | c :: cs, hNo, hAlt => by
      rw [normLO_cons]
      have hc : isOrC c = false := hNo c (by simp)
      simp only [AltLb, Bool.and_eq_true] at hAlt
      obtain ⟨hA1, hA2⟩ := hAlt
      have hcn : normA c = c := alt_normA c hA1
      have hnk : flatOrKids c = [c] := by
        unfold flatOrKids
        rw [hcn]
        cases c with
        | lit i b => rfl
        | and ds => rfl
        | or ds => simp [isOrC] at hc
      rw [hnk]
      rw [alt_normLO cs (fun d hd => hNo d (by simp [hd])) hA2]
      rfl
end

/-- **桥接定理**：`NatWidth2` 且门型交替 ⇒ 主定理前提 `widthOK (normA c)` 成立。 -/
theorem nat_alt_hw (h1 : NatWidth2 c) (h2 : Alt c) : widthOK (normA c) := by
  rw [alt_normA c h2]; exact nat_widthOK c h1

/-- 覆盖面：`NatWidth2 ∧ Alt` 这一类被深度 3 下界约束。 -/
theorem depth3_natWidth2_alt_uncond (hn : 2 ≤ n) (c : Circuit n) (hd : depthC c ≤ 3)
    (hnat : NatWidth2 c) (halt : Alt c)
    (h : ∀ x : Fin n → Bool, evalC c x = PvsNP.ParityDnf.parity x) :
    2 ^ (n - 1 - n / 2) ≤ sizeC c :=
  depth3_all_gates_uncond hn c hd (nat_alt_hw hnat halt) h

/-! ## 5 非空真：n=2 的 XOR 电路满足全套前提，下界真的发射 -/
def lit2 (i : Fin 2) (b : Bool) : Circuit 2 := .lit i b
def xor2 : Circuit 2 :=
  .or [.and [lit2 0 true, lit2 1 false], .and [lit2 0 false, lit2 1 true]]

lemma xor2_nat : NatWidth2 xor2 := by rw [← NatWidth2b_eq]; decide
lemma xor2_alt : Alt xor2 := by rw [Alt]; decide
lemma xor2_depth : depthC xor2 ≤ 3 := by decide
lemma xor2_size : sizeC xor2 = 4 := by decide
lemma xor2_parity : ∀ x : Fin 2 → Bool, evalC xor2 x = PvsNP.ParityDnf.parity x := by decide

/-- 主定理在 `xor2` 上真的发射：`1 ≤ 4`。 -/
theorem xor2_bound : 2 ^ (2 - 1 - 2 / 2) ≤ sizeC xor2 :=
  depth3_natWidth2_alt_uncond (by norm_num) xor2 xor2_depth xor2_nat xor2_alt xor2_parity

/-- 反例不在桥接子类里（`tree4` 不是交替的）：两个类不可互相包含。 -/
lemma tree4_not_alt : ¬ Alt tree4 := by rw [Alt]; decide

/-- 最终覆盖类（本文件能保证的那一类）。 -/
def CoveredNat (n : ℕ) (c : Circuit n) : Prop :=
  depthC c ≤ 3 ∧ NatWidth2 c ∧ Alt c ∧ ∀ x : Fin n → Bool, evalC c x = PvsNP.ParityDnf.parity x

/-- **coverage_bridge**：`CoveredNat` 里任何电路都满足深度 3 下界。 -/
theorem coverage_bridge (hn : 2 ≤ n) {c : Circuit n} (h : CoveredNat n c) :
    2 ^ (n - 1 - n / 2) ≤ sizeC c :=
  depth3_natWidth2_alt_uncond hn c h.1 h.2.1 h.2.2.1 h.2.2.2

/-- 类 `hw`（宽字面门 ≤2、上层扇入不限）也不含全部 `NatWidth2`：
4 孩子 root 全是 2-文字 ∧ 时 `hw` 真、自然宽度 2 假。两族不可互相包含。 -/
def wideRoot : Circuit 4 :=
  .or [.and [lit4 0 true, lit4 1 true], .and [lit4 1 true, lit4 2 true],
       .and [lit4 2 true, lit4 3 true], .and [lit4 0 true, lit4 3 true]]
lemma wideRoot_hw : widthOK (normA wideRoot) := by rw [← widthOKb_eq]; decide
lemma wideRoot_not_nat : ¬ NatWidth2 wideRoot := by rw [← NatWidth2b_eq]; decide

-- 数值证据
#eval (NatWidth2b tree4, NatWidth2b (normA tree4), widthOKb (normA tree4), depthC tree4, sizeC tree4)
#eval (NatWidth2b xor2, widthOKb (normA xor2), depthC xor2, sizeC xor2)
#eval (NatWidth2b (.or [lit4 0 true, lit4 1 true, lit4 2 true, lit4 3 true]),
  widthOKb (normA (.or [lit4 0 true, lit4 1 true, lit4 2 true, lit4 3 true])))
#print axioms nat_widthOK
#print axioms nat_alt_hw
#print axioms depth3_natWidth2_alt_uncond
#print axioms xor2_bound
#print axioms nat_implies_hw_false
#print axioms coverage_bridge
#eval (NatWidth2b wideRoot, widthOKb (normA wideRoot))
end PvsNP.NatWidthBridge
