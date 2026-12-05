/-
  PvsNP/PHPLower.lean

  ## 鸽巢原理（PHP）的 Resolution **宽度**下界

  `PvsNP/PHP.lean` 已经把 `php n`（n+1 只鸽子、n 个洞）编成 CNF，证了它不可满足
  （`php_unsat`），并给出了常数级的下界（任意反驳 ≥ 3 步 / ≥ 6 符号）。
  本文件把下界推进到**与 n 同阶**的一档，而且是**宽度型**（不是 size 型）：

  §1  宽度口径：`stepWidth`（一步里左/右/结论三句的最长长度）、
      `proofWidth`（整条证明的最大步宽）。
  §2  **「带洞」可靠性**：若 σ 满足公理集里除 `pc` 以外的每个子句、且 `pc`
      在整条派生里从未被当过父句，则 σ 满足所有结论句（`validFrom_sound_except`）。
      这是「用到的公理必为不可满足集」的可机检版本，无需显式构造「用到的公理」列表。
  §3  **跳过映射**：n+1 只鸽子去掉一只后，剩下的 n 只可以单射进 n 个洞
      （`skipMap`）。对应的赋值 `skipAssign n pstar` 满足 `php n` 的
      **除 `pigeonClause n pstar` 以外的全部子句**（`skipAssign_sat_of_mem`）。
  §4  **主定理 `refutation_uses_pigeon`**：对每个 `p < n+1`，`php n` 的**任意**
      反驳都必有某一步以 `pigeonClause n p` 为父句。
      证明：否则用 §3 的赋值 + §2 的可靠性推出空句被满足，矛盾。
      —— 这条的内容是「反驳必须用上**全部** n+1 条鸽子子句」，比单条公理强。
  §5  **宽度下界**（本文件的主交付）：
      * `php_refutation_width_ge_n`：`n ≤ proofWidth π`（因鸽子子句宽度恰为 n）；
      * `php_refutation_width_ge_half`：`n / 2 ≤ proofWidth π`（任务书要的形状）；
      * `php_no_narrow_refutation`：所有步宽都 `< n` 的证明**不可能**是 `php n` 的反驳；
      * 附带一条 size 推论 `php_proofSize_ge_n`（同样来自主定理，**不是**把宽度当 size）。
  §6  非空真 / 紧性检查：`php 1` 的反驳 `phpOneProof` 宽度为 2（故 1 ≤ 2 非空真，
      但在 n = 1 处界不紧 —— 差 1，如实记账）。
  §7  **真缺口**：Haken 1985 的 `2^Ω(n)` **size** 下界未形式化（`PvsNP.PHP.HakenLowerBound`），
      从 width 到 size 还缺 size–width 权衡（Ben-Sasson–Wigderson 2001），本仓库也没有。
      本文件**只**证宽度下界，绝不冒充 size 下界。

  口径说明：沿用 `ProofAnalysis.lean` 的 `Lit = ℕ × Bool`、`Clause = List Lit`、
  `ResStep` / `ValidFrom` / `IsRefutation`；宽度按**字面量个数**（含重复）。
  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.PHP

namespace PvsNP.PHPLower

open PvsNP.ProofAnalysis
open PvsNP.PHP

/-! ## §1 宽度口径 -/

/-- 一步的宽度：左句、右句、结论句三者长度的最大值。 -/
def stepWidth (s : ResStep) : ℕ :=
  max (max s.left.length s.right.length) s.out.length

/-- 整条证明的宽度：所有步宽的最大值（空证明记 0）。 -/
def proofWidth (π : ResProof) : ℕ :=
  (π.map stepWidth).foldr max 0

/-- 列表中的元素不超过 `foldr max`。 -/
theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
      rcases List.mem_cons.mp h with heq | hmem
      · rw [List.foldr_cons, heq]
        exact le_max_left b (List.foldr max 0 t)
      · have := ih hmem
        simp only [List.foldr_cons]
        exact le_trans this (le_max_right b (List.foldr max 0 t))

/-- 证明里任何一步的宽度 ≤ 整条证明的宽度。 -/
theorem stepWidth_le_proofWidth {π : ResProof} {s : ResStep} (hs : s ∈ π) :
    stepWidth s ≤ proofWidth π :=
  le_foldr_max (l := π.map stepWidth) (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-! ## §2 「带洞」可靠性（用到的公理必为不可满足集的可机检形式）

若 σ 满足公理集 `avail` 中除 `pc` 外的每个子句，并且 `pc` 从未在派生里当过父句，
那么 σ 满足所有结论句。注意这里**不需要** `pc ∈ avail`，也不需要知道 σ 对 `pc` 的真值。 -/

theorem validFrom_sound_except (σ : ℕ → Bool) (pc : Clause) :
    ∀ (steps : List ResStep) (avail : CNF),
      (∀ c ∈ avail, c ≠ pc → ClauseSat c σ) →
      (∀ t ∈ steps, t.left ≠ pc ∧ t.right ≠ pc) →
      ValidFrom avail steps → ∀ t ∈ steps, ClauseSat t.out σ := by
  intro steps
  induction steps with
  | nil =>
      intro avail _ _ _ t ht
      simp at ht
  | cons s rest ih =>
      intro avail hav hne hv t ht
      obtain ⟨hleg, hl, hr, hvrest⟩ := hv
      have hsp : s ∈ s :: rest := List.mem_cons_self
      have hleft : ClauseSat s.left σ := hav s.left hl (hne s hsp).1
      have hright : ClauseSat s.right σ := hav s.right hr (hne s hsp).2
      have houtsat : ClauseSat s.out σ := clauseSat_of_legal hleg hleft hright
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact houtsat
      · refine ih (avail ++ [s.out]) ?_ ?_ hvrest t ht'
        · intro c hc hcne
          rcases List.mem_append.mp hc with h1 | h2
          · exact hav c h1 hcne
          · have hc' : c = s.out := by simpa using h2
            rw [hc']
            exact houtsat
        · intro u hu
          exact hne u (List.mem_cons_of_mem s hu)

/-! ## §3 跳过映射：n+1 只鸽子去掉一只 ⇒ n 只进 n 个洞

`skipMap pstar p` 把 `p ≠ pstar` 的鸽子 `p` 映到一个洞号：`pstar` 之前的原样不动，
之后的整体减 1。若 `pstar` 在范围内，这是 `{p | p < n+1, p ≠ pstar}` 到 `range n` 的单射。 -/

/-- 跳过 `pstar` 的重编号。 -/
def skipMap (pstar p : ℕ) : ℕ :=
  if p < pstar then p else p - 1

/-- 跳过后洞号仍在 `range n`（`p` 在 `range (n+1)` 内且 `p ≠ pstar ≤ n`）。 -/
theorem skipMap_lt {n pstar p : ℕ} (hps : pstar < n + 1) (hne : p ≠ pstar)
    (hp : p < n + 1) : skipMap pstar p < n := by
  unfold skipMap
  split <;> omega

/-- 跳过映射在 `{p | p < n+1, p ≠ pstar}` 上单射。 -/
theorem skipMap_inj {n pstar p q : ℕ}
    (_hp : p < n + 1) (_hq : q < n + 1) (hnep : p ≠ pstar) (hneq : q ≠ pstar)
    (heq : skipMap pstar p = skipMap pstar q) : p = q := by
  unfold skipMap at heq
  split at heq <;> split at heq <;> omega

/-- 「除 `pstar` 外每只鸽子站在自己洞上」的赋值：变元 `(p,h)` 为真 ⟺
`p` 在范围内、`p ≠ pstar` 且 `h = skipMap pstar p`。 -/
def skipAssign (n pstar : ℕ) : ℕ → Bool :=
  fun w => decide ((Nat.unpair w).1 < n + 1 ∧ (Nat.unpair w).1 ≠ pstar ∧
    (Nat.unpair w).2 = skipMap pstar (Nat.unpair w).1)

/-- `skipAssign` 在 `phpVar p h` 上的取值（`phpVar p h = Nat.pair p h`）。 -/
theorem skipAssign_eq (n pstar p h : ℕ) :
    skipAssign n pstar (phpVar p h) =
      decide (p < n + 1 ∧ p ≠ pstar ∧ h = skipMap pstar p) := by
  simp [skipAssign, phpVar, Nat.unpair_pair]

/-- `skipAssign` 为真的判定形式。 -/
theorem skipAssign_iff (n pstar p h : ℕ) :
    skipAssign n pstar (phpVar p h) = true ↔
      (p < n + 1 ∧ p ≠ pstar ∧ h = skipMap pstar p) := by
  rw [skipAssign_eq, decide_eq_true_eq]

/-- `skipAssign` 满足 `p ≠ pstar` 的鸽子子句（见证字面量是 `(p, skipMap pstar p)`）。 -/
theorem skipAssign_sat_pigeon {n pstar p : ℕ} (hps : pstar < n + 1) (hne : p ≠ pstar)
    (hp : p < n + 1) : ClauseSat (pigeonClause n p) (skipAssign n pstar) := by
  refine ⟨(phpVar p (skipMap pstar p), true), ?_, ?_⟩
  · exact List.mem_map.mpr
      ⟨skipMap pstar p, List.mem_range.mpr (skipMap_lt hps hne hp), rfl⟩
  · exact (skipAssign_iff n pstar p (skipMap pstar p)).mpr ⟨hp, hne, rfl⟩

/-- `skipAssign` 满足所有洞-对子句（至多一只鸽子：单射性保证两只鸽子不同洞）。 -/
theorem skipAssign_sat_hole {n pstar p q h : ℕ} (hpq : p < q) :
    ClauseSat (holeClause p q h) (skipAssign n pstar) := by
  by_cases h1 : skipAssign n pstar (phpVar p h) = true
  · refine ⟨(phpVar q h, false), by simp [holeClause], ?_⟩
    by_contra h2
    have h2' : skipAssign n pstar (phpVar q h) = true := by
      cases hv : skipAssign n pstar (phpVar q h) <;> simp_all
    obtain ⟨hp, hne, he⟩ := (skipAssign_iff n pstar p h).mp h1
    obtain ⟨hq, hneq, he'⟩ := (skipAssign_iff n pstar q h).mp h2'
    have heq : skipMap pstar p = skipMap pstar q := he.symm.trans he'
    have : p = q := skipMap_inj hp hq hne hneq heq
    omega
  · refine ⟨(phpVar p h, false), by simp [holeClause], ?_⟩
    by_contra h1'
    exact h1 (by simpa using h1')

/-- **§3 主引理**：`skipAssign n pstar` 满足 `php n` 中除 `pigeonClause n pstar` 外的
每个子句。 -/
theorem skipAssign_sat_of_mem {n pstar : ℕ} (hps : pstar < n + 1) {c : Clause}
    (hc : c ∈ php n) (hne : c ≠ pigeonClause n pstar) :
    ClauseSat c (skipAssign n pstar) := by
  rcases List.mem_append.mp hc with hA | hB
  · -- 鸽子子句
    obtain ⟨p, hpmem, hpc⟩ := List.mem_map.mp hA
    have hp : p < n + 1 := List.mem_range.mp hpmem
    have hpp : p ≠ pstar := by
      intro he
      exact hne (by rw [← hpc, he])
    rw [← hpc]
    exact skipAssign_sat_pigeon hps hpp hp
  · -- 洞-对子句
    obtain ⟨h, -, h1⟩ := List.mem_flatMap.mp hB
    obtain ⟨p, -, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨q, hq, hqc⟩ := List.mem_map.mp h2
    have hpq : p < q := by simpa using (List.mem_filter.mp hq).2
    rw [← hqc]
    exact skipAssign_sat_hole hpq

/-! ## §4 主定理：反驳必须用上每一条鸽子子句 -/

/-- **主定理**：`php n` 的任意反驳，对任意 `p < n+1`，都有一步以 `pigeonClause n p`
为父句。等价说法：**全部 n+1 条鸽子子句都必须被用到**（缺一条，公式就可满足）。 -/
theorem refutation_uses_pigeon {n p : ℕ} (hp : p < n + 1) {π : ResProof}
    (h : IsRefutation π (php n)) :
    ∃ s ∈ π, s.left = pigeonClause n p ∨ s.right = pigeonClause n p := by
  classical
  by_contra hcon
  have hne : ∀ s ∈ π, s.left ≠ pigeonClause n p ∧ s.right ≠ pigeonClause n p := by
    intro s hs
    exact ⟨fun he => hcon ⟨s, hs, Or.inl he⟩, fun he => hcon ⟨s, hs, Or.inr he⟩⟩
  have hsat := validFrom_sound_except (skipAssign n p) (pigeonClause n p) π (php n)
    (fun c hc hcne => skipAssign_sat_of_mem hp hc hcne) hne h.1
  obtain ⟨s, hmem, hout⟩ := mem_of_lastOut h.2
  have hs := hsat s hmem
  rw [hout] at hs
  exact not_clauseSat_nil _ hs

/-! ## §5 宽度下界 -/

/-- 鸽子子句宽度恰为 n。 -/
theorem pigeonClause_length (n p : ℕ) : (pigeonClause n p).length = n := by
  simp [pigeonClause]

/-- 若某一步以 `pigeonClause n p` 为父句，则该步宽度 ≥ n。 -/
theorem stepWidth_ge_of_pigeon {n p : ℕ} {s : ResStep}
    (hpar : s.left = pigeonClause n p ∨ s.right = pigeonClause n p) :
    n ≤ stepWidth s := by
  have hlen : (pigeonClause n p).length = n := pigeonClause_length n p
  unfold stepWidth
  rcases hpar with h' | h' <;> rw [h'] <;> omega

/-- **宽度下界（主交付）**：`php n` 的任意反驳宽度 ≥ n。
来源：§4 保证必须有一步拿宽度 n 的鸽子子句当父句。 -/
theorem php_refutation_width_ge_n {n : ℕ} {π : ResProof}
    (h : IsRefutation π (php n)) : n ≤ proofWidth π := by
  obtain ⟨s, hmem, hpar⟩ := refutation_uses_pigeon (p := 0) (Nat.succ_pos n) h
  exact le_trans (stepWidth_ge_of_pigeon hpar) (stepWidth_le_proofWidth hmem)

/-- 任务书要的形状：任意反驳宽度 ≥ n/2。 -/
theorem php_refutation_width_ge_half {n : ℕ} {π : ResProof}
    (h : IsRefutation π (php n)) : n / 2 ≤ proofWidth π :=
  le_trans (Nat.div_le_self n 2) (php_refutation_width_ge_n h)

/-- 下界的「否定形式」：所有步宽都 `< n` 的证明不可能是 `php n` 的反驳。 -/
theorem php_no_narrow_refutation {n : ℕ} {π : ResProof}
    (hnarrow : ∀ s ∈ π, stepWidth s < n) : ¬ IsRefutation π (php n) := by
  intro h
  obtain ⟨s, hmem, hpar⟩ := refutation_uses_pigeon (p := 0) (Nat.succ_pos n) h
  have h1 : n ≤ stepWidth s := stepWidth_ge_of_pigeon hpar
  have h2 : stepWidth s < n := hnarrow s hmem
  omega

/-- 宽度下界的 size 推论（同一主定理，**不是**把宽度当 size）：`proofSize π ≥ n`。 -/
theorem php_proofSize_ge_n {n : ℕ} {π : ResProof}
    (h : IsRefutation π (php n)) : n ≤ proofSize π := by
  obtain ⟨s, hmem, hpar⟩ := refutation_uses_pigeon (p := 0) (Nat.succ_pos n) h
  have hstep : n ≤ s.left.length + s.right.length + s.out.length := by
    have hpcl : (pigeonClause n 0).length = n := pigeonClause_length n 0
    rcases hpar with h' | h'
    · rw [h']; omega
    · rw [h']; omega
  have hmem' : s.left.length + s.right.length + s.out.length ∈
      π.map (fun s => s.left.length + s.right.length + s.out.length) :=
    List.mem_map.mpr ⟨s, hmem, rfl⟩
  have hsum := le_sum_of_mem hmem'
  show n ≤ (π.map (fun s => s.left.length + s.right.length + s.out.length)).sum
  omega

/-! ## §6 非空真 / 紧性检查 -/

/-- `php 1` 的 2 步反驳宽度是 2（故 §5 的 `1 ≤ 宽度` 在 n = 1 处非空真）。
同时说明 n = 1 时界不紧：实际宽度 2，界只给 1 —— 差 1，如实记账。 -/
theorem phpOneProof_width : proofWidth phpOneProof = 2 := by decide

/-- 非空真的合成陈述：`php 1` 可反驳且其宽度满足 §5 的界。 -/
theorem php_one_width_bound : IsRefutation phpOneProof (php 1) ∧ 1 ≤ proofWidth phpOneProof :=
  ⟨php_one_refutable, php_refutation_width_ge_n php_one_refutable⟩

/-- 非空真：`php 1` 的那条真反驳确实用上了它的鸽子子句（主定理的具体实例）。 -/
theorem phpOne_uses_pigeon_witness :
    ∃ s ∈ phpOneProof, s.left = pigeonClause 1 0 ∨ s.right = pigeonClause 1 0 :=
  refutation_uses_pigeon (n := 1) (p := 0) (by omega) php_one_refutable

/-! ## §7 真缺口（只登记，不证）

* `PvsNP.PHP.HakenLowerBound`：`2^(n/20) ≤ proofSize π` —— Haken 1985 的指数 **size** 下界。
  本文件**没有**证它，也没有任何 size 指数界；`php_proofSize_ge_n` 只是线性。
* **size–width 权衡**（Ben-Sasson–Wigderson 2001）：把宽度界变成 size 界的桥。本仓库没有。
  注意：对 `php n` 这个编码，公理本身宽度就是 n，故「宽度 ≥ n」推不出任何非平凡 size 界
  —— 这正是本文件不把它写成 size 下界的原因。
-/

/-- 未证目标的具名引用：Haken 的指数 size 下界（与 `PvsNP.PHP.HakenLowerBound` 同义）。 -/
def PHPSizeLowerBoundTarget : Prop := PvsNP.PHP.HakenLowerBound

/-! ## §8 `#eval` 实测 -/

-- 1) 宽度口径在两件具体东西上的值
#eval proofWidth phpOneProof          -- 2
#eval stepWidth phpOneStepA           -- max (max 1 2) 1 = 2
-- 2) `php 2` 的鸽子子句宽度 = 2（故 php 2 的任何反驳宽度 ≥ 2）
#eval (pigeonClause 2 0).length       -- 2
-- 3) 跳过映射：n = 2, pstar = 0 时，鸽子 1 ↦ 0，鸽子 2 ↦ 1（洞号合法）
#eval (skipMap 0 1, skipMap 0 2, skipMap 1 0, skipMap 1 2)
-- 4) 跳过赋值在 `pigeonClause 2 1` 的见证字面量上为真
#eval skipAssign 2 0 (phpVar 1 (skipMap 0 1))    -- true
-- 5) 同一赋值在「漏掉的那只鸽子」的洞上为假
#eval skipAssign 2 0 (phpVar 0 0)                -- false
-- 6) 复核：`php 1` 的反驳仍判 true（非空真）
#eval isRefutationB phpOneProof (php 1)          -- true

#print axioms PvsNP.PHPLower.refutation_uses_pigeon
#print axioms PvsNP.PHPLower.php_refutation_width_ge_n

end PvsNP.PHPLower
