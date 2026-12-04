/-
  PvsNP/SubcubeParity.lean — §R23 自由子立方上的 PARITY（补 R19 的缺口；零 sorry）

  R19（`Depth3Conditional.depth3_lower_cond`）假设 ④「收缩后的公式在自由子立方上算
  PARITY_{n'}」但没证明。本文件证出来（一般 n；自由坐标 = 前 n' 个）：
  * `psum_pulls`：`psum (pulls ρ y) = psum y + fixedZ ρ n'`（对 n' 归纳）；
  * `subcube_eval_xor`：若 `d` 算 PARITY_n，则 `d` 在自由子立方上算 `PARITY_{n'} ⊕ b`，
    `b = (fixedZ ρ n' == 1)`，**只依赖 ρ、n'、不依赖 y**（判死条件因此不触发）；
  * `subcube_parity`：收缩后的公式同样算 `PARITY_{n'} ⊕ b`；`b_is_fixed_parity` 给出 b 的显式形式；
  * `xor_parity_dnf_terms_lower_bound`：算 `parity ≠ b` 的 DNF2 仍需 ≥ 2^(n-1) 个项；
  * `conditional_removes_hypothesis`：把 R19 的 ④ 换成「d 算 PARITY_n」这一标准假设。
  诚实条款见 §6：`hshort`（残余 ≤ 1）与「存在好 ρ 且 n' 够大」仍是未证前提（Håstad）。
-/
import PvsNP.Depth3Conditional

open scoped BigOperators
namespace PvsNP.SubcubeParity
open PvsNP.ShortClause PvsNP.Depth3Cond

/-! ## §1 固定部分的奇偶贡献与 `psum` 的尾部分解 -/

/-- 固定坐标（`i ≥ n'`）中取 true 的个数对 2 的贡献（在 `ZMod 2` 里）。 -/
def fixedZ {n : ℕ} (ρ : Restr n) (n' : ℕ) : ZMod 2 :=
  ∑ i : Fin n, if (i : ℕ) < n' then 0 else (if ρ i = some true then 1 else 0)

/-- 同一个量的 ℕ 版本：固定坐标中取 true 的个数。 -/
def fixedTrueCount {n : ℕ} (ρ : Restr n) (n' : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < n' ∧ ρ i = some true)).card

/-- `fixedZ` 的递推：`n' = k+1` 去掉头一位后就是 `k`。 -/
lemma fixedZ_succ {m k : ℕ} (ρ : Restr (m + 1)) :
    fixedZ ρ (k + 1) = fixedZ (fun i : Fin m => ρ i.succ) k := by
  unfold fixedZ
  rw [Fin.sum_univ_succ]
  have hzero : (if ((0 : Fin (m + 1)) : ℕ) < k + 1 then (0 : ZMod 2)
      else (if ρ 0 = some true then 1 else 0)) = 0 := by
    simp
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hc : ((i.succ : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by rw [Fin.val_succ]; omega
  exact if_congr hc rfl rfl

/-- `psum` 在头部拆开（`Fin.sum_univ_succ` 的直接翻译）。 -/
lemma psum_succ_split {n : ℕ} (f : Fin (n + 1) → Bool) :
    ParityDnf.psum f
      = (if f 0 then (1 : ZMod 2) else 0) + ParityDnf.psum (fun i : Fin n => f i.succ) := by
  unfold ParityDnf.psum
  rw [Fin.sum_univ_succ]

/-- `ZMod 2` 里「和等于 1」= 两个「等于 1」的异或。 -/
lemma zmod_add_beq_one (a b : ZMod 2) :
    (a + b == 1) = ((a == 1) != (b == 1)) := by
  rcases ParityDnf.zmod_two_eq a with rfl | rfl <;>
    rcases ParityDnf.zmod_two_eq b with rfl | rfl <;> decide

/-- **核心恒等式（`psum_tail_false` 的替代）**：把 ρ 的固定值塞进自由赋值 `y` 之后，
    总和 = 自由部分的和 + 固定部分的常贡献。右边只通过 `psum y` 依赖 `y`。 -/
lemma psum_pulls {n n' : ℕ} (hn : n' ≤ n) (ρ : Restr n) (y : Fin n' → Bool)
    (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n') :
    ParityDnf.psum (pulls ρ y) = ParityDnf.psum y + fixedZ ρ n' := by
  induction n' generalizing n with
  | zero =>
      have h0 : ∀ i : Fin n, ρ i ≠ none :=
        fun i h => Nat.not_lt_zero (i : ℕ) ((hfree i).mp h)
      have hpull : ∀ i : Fin n, pulls ρ y i = (ρ i).getD false := by
        intro i
        unfold pulls
        split_ifs with h
        · exact absurd h (Nat.not_lt_zero (i : ℕ))
        · rfl
      have hy : ParityDnf.psum y = 0 := by unfold ParityDnf.psum; simp
      rw [hy, zero_add]
      unfold fixedZ ParityDnf.psum
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hpull i]
      rw [show (if (i : ℕ) < 0 then (0 : ZMod 2) else if ρ i = some true then 1 else 0)
            = (if ρ i = some true then 1 else 0) from by simp]
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (h0 i)
      rw [hb]
      cases b <;> simp
  | succ k ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hkm : k ≤ m := by omega
      let ρ' : Restr m := fun i => ρ i.succ
      let y' : Fin k → Bool := fun j => y j.succ
      have hfree' : ∀ i : Fin m, ρ' i = none ↔ (i : ℕ) < k := by
        intro i
        have h := hfree i.succ
        simp only [Fin.val_succ] at h
        exact h.trans (by omega)
      have hpull : (fun i : Fin m => pulls ρ y i.succ) = pulls ρ' y' := by
        funext i
        unfold pulls ρ' y'
        simp only [Fin.val_succ]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      have h0 : pulls ρ y 0 = y 0 := by
        have hnone : ρ 0 = none := (hfree 0).mpr (Nat.zero_lt_succ k)
        unfold pulls
        simp only [hnone, Option.getD_none]
        split_ifs with h
        · exact congrArg y (Fin.ext rfl)
        · exact absurd (Nat.zero_lt_succ k) h
      calc ParityDnf.psum (pulls ρ y)
          = (if pulls ρ y 0 then (1 : ZMod 2) else 0)
              + ParityDnf.psum (fun i : Fin m => pulls ρ y i.succ) := psum_succ_split _
        _ = (if y 0 then (1 : ZMod 2) else 0) + ParityDnf.psum (pulls ρ' y') := by
              rw [hpull, h0]
        _ = (if y 0 then (1 : ZMod 2) else 0) + (ParityDnf.psum y' + fixedZ ρ' k) := by
              rw [ih hkm ρ' y' hfree']
        _ = ParityDnf.psum y + fixedZ ρ (k + 1) := by
              rw [psum_succ_split y]
              rw [show fixedZ ρ (k + 1) = fixedZ ρ' k from fixedZ_succ ρ]
              rw [add_assoc]

/-- `fixedZ` = 固定 true 个数的自然数强转（`ZMod 2`）。 -/
lemma fixedZ_eq_count {n n' : ℕ} (ρ : Restr n) :
    fixedZ ρ n' = (fixedTrueCount ρ n' : ZMod 2) := by
  unfold fixedZ fixedTrueCount
  have hpt : ∀ i : Fin n,
      (if (i : ℕ) < n' then (0 : ZMod 2) else if ρ i = some true then 1 else 0)
        = if (¬ (i : ℕ) < n' ∧ ρ i = some true) then 1 else 0 := by
    intro i
    by_cases h : (i : ℕ) < n' <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  rw [← Finset.sum_filter]
  simp

/-! ## §2 主定理：自由子立方上的求值 = 剩余 PARITY ⊕ 常数 -/

/-- 卡第 2 条（不重证，直接引用 `ShortClause.short_implies_small`）。 -/
theorem restrict_eval_compatible {n : ℕ} (d : DNF3 n) (ρ : Restr n)
    (H : ∀ T ∈ d, ∀ c ∈ T, residueLen ρ c ≤ 1) (x : Fin n → Bool) (hx : Agree ρ x) :
    dnf3Eval x d = dnf2Eval x (shortCollapse ρ d) :=
  short_implies_small d ρ H x hx

/-- **原公式在自由子立方上的求值**（不需要 `hshort`）：若 `d` 在全部 `Fin n` 上算
    PARITY_n，则在「自由 = 前 n' 个坐标、其余取 ρ 的值」的子立方上，`d` 算的是
    `PARITY_{n'}` 再整体异或 `b = (fixedZ ρ n' == 1)`。**b 不依赖 y**。 -/
theorem subcube_eval_xor {n n' : ℕ} (hn : n' ≤ n) (ρ : Restr n)
    (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n') (d : DNF3 n)
    (hpar : ∀ x : Fin n → Bool, dnf3Eval x d = ParityDnf.parity x) (y : Fin n' → Bool) :
    dnf3Eval (pulls ρ y) d = (ParityDnf.parity y != (fixedZ ρ n' == 1)) := by
  rw [hpar (pulls ρ y)]
  show (ParityDnf.psum (pulls ρ y) == 1)
      = ((ParityDnf.psum y == 1) != (fixedZ ρ n' == 1))
  rw [psum_pulls hn ρ y hfree, zmod_add_beq_one]

/-- **主定理 `subcube_parity`**：收缩后的公式在自由子立方上算「剩余变量的 PARITY
    （可能整体取反）」；`b` 显式给出。 -/
theorem subcube_parity {n n' : ℕ} (hn' : 0 < n') (hn : n' ≤ n) (d : DNF3 n) (ρ : Restr n)
    (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n')
    (hshort : ∀ T ∈ d, ∀ c ∈ T, residueLen ρ c ≤ 1)
    (hpar : ∀ x : Fin n → Bool, dnf3Eval x d = ParityDnf.parity x) :
    ∃ b : Bool, ∀ y : Fin n' → Bool,
      dnf2Eval y (compressDNF2 hn ⟨0, hn'⟩ (shortCollapse ρ d))
        = (ParityDnf.parity y != b) := by
  refine ⟨fixedZ ρ n' == 1, fun y => ?_⟩
  have h1 : dnf3Eval (pulls ρ y) d = dnf2Eval (pulls ρ y) (shortCollapse ρ d) :=
    short_implies_small d ρ hshort (pulls ρ y) (pulls_agree ρ y)
  have h2 : dnf2Eval (pulls ρ y) (shortCollapse ρ d)
      = dnf2Eval (fun j => pulls ρ y (emb hn j))
          (compressDNF2 hn ⟨0, hn'⟩ (shortCollapse ρ d)) :=
    dnf2Eval_compress hn ⟨0, hn'⟩ (pulls ρ y) (shortCollapse ρ d)
      (shortCollapse_lits_free hn ρ d hfree)
  have h3 : (fun j => pulls ρ y (emb hn j)) = y := funext (pulls_free hn ρ y hfree)
  calc dnf2Eval y (compressDNF2 hn ⟨0, hn'⟩ (shortCollapse ρ d))
      = dnf2Eval (fun j => pulls ρ y (emb hn j))
          (compressDNF2 hn ⟨0, hn'⟩ (shortCollapse ρ d)) := by rw [h3]
    _ = dnf2Eval (pulls ρ y) (shortCollapse ρ d) := h2.symm
    _ = dnf3Eval (pulls ρ y) d := h1.symm
    _ = (ParityDnf.parity y != (fixedZ ρ n' == 1)) := subcube_eval_xor hn ρ hfree d hpar y

/-- **`b_is_fixed_parity`**：`b` 就是「固定坐标里取 true 的个数」的奇偶：
    `(fixedZ ρ n' == 1) = ((fixedTrueCount ρ n' : ZMod 2) == 1)`。 -/
theorem b_is_fixed_parity {n n' : ℕ} (ρ : Restr n) :
    (fixedZ ρ n' == 1) = ((fixedTrueCount ρ n' : ZMod 2) == 1) := by
  rw [fixedZ_eq_count]

/-! ## §3 异或版计数下界（翻转一个变量把 `parity ≠ b` 化归到 `parity`） -/

/-- 翻转变量 `i` 的所有文字。 -/
def flipLit {n : ℕ} (i : Fin n) (l : Lit n) : Lit n :=
  (l.1, if l.1 = i then !l.2 else l.2)

lemma litEval_flipLit {n : ℕ} (i : Fin n) (x : Fin n → Bool) (l : ParityDnf.Lit n) :
    ParityDnf.litEval (ParityDnf.flip i x) l = ParityDnf.litEval x (flipLit i l) := by
  obtain ⟨a, b⟩ := l
  by_cases h : a = i
  · subst h
    simp only [flipLit, ParityDnf.litEval, ParityDnf.flip, Function.update_self]
    cases x a <;> cases b <;> simp
  · simp only [flipLit, ParityDnf.litEval, ParityDnf.flip, Function.update_of_ne h, h]
    simp

lemma termEval_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) (T : ParityDnf.Term n) :
    ParityDnf.termEval (ParityDnf.flip i x) T
      = ParityDnf.termEval x (T.map (flipLit i)) := by
  unfold ParityDnf.termEval
  rw [List.all_map]
  induction T with
  | nil => rfl
  | cons l t ih => simp [litEval_flipLit i x l, ih]

lemma dnfEval_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) (D : ParityDnf.DNF n) :
    ParityDnf.dnfEval (ParityDnf.flip i x) D
      = ParityDnf.dnfEval x (D.map (fun T => T.map (flipLit i))) := by
  unfold ParityDnf.dnfEval
  rw [List.any_map]
  exact any_congr_mem D _ _ (fun T _ => termEval_flip i x T)

lemma parity_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    ParityDnf.parity (ParityDnf.flip i x) = !(ParityDnf.parity x) := by
  unfold ParityDnf.parity
  rw [ParityDnf.psum_flip]
  rcases ParityDnf.zmod_two_eq (ParityDnf.psum x) with h | h <;> rw [h] <;> decide

/-- **异或版计数下界**：算 `parity ≠ b` 的深度 2 DNF 也需要 ≥ 2^(n-1) 个项。 -/
theorem xor_parity_dnf_terms_lower_bound {n : ℕ} (hn : 0 < n) (b : Bool) (D : DNF2 n)
    (h : ∀ x : Fin n → Bool, ParityDnf.dnfEval x D = (ParityDnf.parity x != b)) :
    2 ^ (n - 1) ≤ D.length := by
  cases b with
  | false =>
      refine parity_dnf_terms_lower_bound_bool hn D ?_
      intro x
      simpa using h x
  | true =>
      let i : Fin n := ⟨0, hn⟩
      let D' : DNF2 n := D.map (fun T => T.map (flipLit i))
      have hlen : D'.length = D.length := by simp [D', List.length_map]
      have hcomp : ∀ x : Fin n → Bool, ParityDnf.dnfEval x D' = ParityDnf.parity x := by
        intro x
        have h1 : ParityDnf.dnfEval x D' = ParityDnf.dnfEval (ParityDnf.flip i x) D :=
          (dnfEval_flip i x D).symm
        rw [h1, h (ParityDnf.flip i x), parity_flip]
        cases ParityDnf.parity x <;> decide
      have hb := parity_dnf_terms_lower_bound_bool hn D' hcomp
      rwa [hlen] at hb

/-! ## §4 深度 3：异或前提版 & 前提减少 -/

/-- `depth3_lower_cond` 的「异或版」：子立方上的函数是 `parity ≠ b`（不必是 `parity`）。 -/
theorem depth3_lower_cond_xor {n n' : ℕ} (hn' : 0 < n') (hn : n' ≤ n) (d : DNF3 n)
    (ρ : Restr n) (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n')
    (hshort : ∀ T ∈ d, ∀ c ∈ T, residueLen ρ c ≤ 1) (b : Bool)
    (hpar : ∀ y : Fin n' → Bool, dnf3Eval (pulls ρ y) d = (ParityDnf.parity y != b)) :
    2 ^ (n' - 1) ≤ clauseCount3 d := by
  classical
  let dflt : Fin n' := ⟨0, hn'⟩
  let C : DNF2 n := shortCollapse ρ d
  let C' : DNF2 n' := compressDNF2 hn dflt C
  have hC'ev : ∀ y : Fin n' → Bool, ParityDnf.dnfEval y C' = (ParityDnf.parity y != b) := by
    intro y
    have h1 : dnf3Eval (pulls ρ y) d = dnf2Eval (pulls ρ y) C :=
      short_implies_small d ρ hshort (pulls ρ y) (pulls_agree ρ y)
    have h2 : dnf2Eval (pulls ρ y) C
        = dnf2Eval (fun j => pulls ρ y (emb hn j)) C' :=
      dnf2Eval_compress hn dflt (pulls ρ y) C (shortCollapse_lits_free hn ρ d hfree)
    have h3 : (fun j => pulls ρ y (emb hn j)) = y := funext (pulls_free hn ρ y hfree)
    calc ParityDnf.dnfEval y C' = ParityDnf.dnfEval (fun j => pulls ρ y (emb hn j)) C' := by
          rw [h3]
      _ = dnf2Eval (pulls ρ y) C := h2.symm
      _ = dnf3Eval (pulls ρ y) d := h1.symm
      _ = (ParityDnf.parity y != b) := hpar y
  have hbound : 2 ^ (n' - 1) ≤ C'.length := xor_parity_dnf_terms_lower_bound hn' b C' hC'ev
  calc 2 ^ (n' - 1) ≤ C'.length := hbound
    _ = C.length := length_compressDNF2 hn dflt C
    _ ≤ d.length := length_shortCollapse_le ρ d
    _ = clauseCount3 d := rfl

/-- **前提减少**：R19 的假设 ④（收缩公式在自由子立方上算 PARITY）被替换成标准的
    「`d` 在全部 `Fin n` 上算 PARITY_n」；④ 由 `subcube_eval_xor` 导出。 -/
theorem conditional_removes_hypothesis {n n' : ℕ} (hn' : 0 < n') (hn : n' ≤ n) (d : DNF3 n)
    (ρ : Restr n) (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n')
    (hshort : ∀ T ∈ d, ∀ c ∈ T, residueLen ρ c ≤ 1)
    (hpar : ∀ x : Fin n → Bool, dnf3Eval x d = ParityDnf.parity x) :
    2 ^ (n' - 1) ≤ clauseCount3 d :=
  depth3_lower_cond_xor hn' hn d ρ hfree hshort (fixedZ ρ n' == 1)
    (fun y => subcube_eval_xor hn ρ hfree d hpar y)

/-! ## §5 具体例子：n = 4，固定 2 个变量（`#eval` 给真实数字） -/

/-- ρ：变量 2 ↦ true、变量 3 ↦ false；变量 0,1 自由（n' = 2）。 -/
def rhoEx : Restr 4 :=
  fun i => if (i : ℕ) < 2 then none else if (i : ℕ) = 2 then some true else some false

/-- 自由赋值：把 k 的低 2 位当作 (y 0, y 1)。 -/
def yEx (k : ℕ) : Fin 2 → Bool := fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)
-- 固定部分 true 的个数 = 1（变量 2 取 true）⟹ b = true
#eval fixedTrueCount rhoEx 2                              -- 1
#eval (fixedZ rhoEx 2 == 1)                               -- true
#eval (fixedZ rhoEx 2 == 1) == ((fixedTrueCount rhoEx 2 : ZMod 2) == 1)  -- true
-- 4 个自由赋值上逐点核对：parity(pulls ρ y) 与 (parity y != b) 处处相等
#eval (List.range 4).map (fun k =>
  (ParityDnf.parity (pulls rhoEx (yEx k)),
   (ParityDnf.parity (yEx k) != (fixedZ rhoEx 2 == 1))))
-- 期望：[(true,true),(false,false),(false,false),(true,true)]

/-! ## §6 诚实条款（必须读） -/

/-
  (1) **判死条件核查（是证明，不是检查）**：b := `(fixedZ ρ n' == 1)` 只由 ρ 与 n' 决定；
      `psum_pulls` 对**所有** y 成立，所以 b 不依赖 y。判死条件「b 依赖 y」不会触发。
  (2) **仍然未证的前提**：
      · `hshort`（clause 残余 ≤ 1）—— 这正是 Håstad 开关引理，本文件没做。
      · 「存在这样的 ρ 且 n' 够大」—— 同属 Håstad + 计数，未证。
      · 自由坐标 = 前 n' 个（`hfree` 的前缀形式）：一般自由集 F 需要重排（order iso），
        本质是重命名；R19 的接口就是前缀形式，故不影响接线，但「任意 F」未形式化。
  (3) **改善了 R19 的什么**：`conditional_removes_hypothesis` 只要求「d 算 PARITY_n」
      + `hfree` + `hshort`，④ 由 `subcube_eval_xor` 导出（后者只用 `hfree`，不用 `hshort`）。
  (4) **非平凡性**：§5 的 n = 4、固定 2 个变量例子中固定 true 个数 = 1，b = true；
      4 个自由赋值上 `parity(pulls)` 与 `parity(y) != b` 逐点相等（`#eval` 打印四对）。
-/

end PvsNP.SubcubeParity
