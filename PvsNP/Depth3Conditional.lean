/-
  PvsNP/Depth3Conditional.lean — §R19「条件性深度 3 下界」（零 sorry / admit / 新 axiom）

  把已核验的三块拼成一条**条件性**下界，**条件全部写进定理类型**：
  - `ShortClause.short_implies_small`：clause 残余长度 ≤ 1 ⟹ 深度 3 = 深度 2 DNF（逐点）；
  - `ParityDnf` 的计数链：算 PARITY 的深度 2 DNF 需要 ≥ 2^(k-1) 个项（本文件把这条
    **项数版**的链重跑一遍并导出，原文件只导出了字面量总数版）；
  - 本文件的压缩：把收缩后的 DNF 从前 n' 个自由坐标压回 `Fin n'`。

  主定理 `depth3_lower_cond`：若限制 ρ ①在每个与它相容的输入上与它相容（`pulls` 自动成立）、
  ②让所有 clause 残余长度 ≤ 1、③自由变量恰为前 n' 个、④公式在该自由子立方上算 PARITY_{n'}，
  则 `2^(n'-1) ≤ clauseCount3 d`。**条件 ④ 见文末诚实条款**（它不是「d 算 PARITY_n」本身）。
-/
import PvsNP.ShortClause
import PvsNP.ParityDnf

namespace PvsNP.Depth3Cond
open PvsNP.ShortClause

/-! ## §1 项数、自由子立方、补全 -/

/-- 项数（= clause 数，本卡要下界的东西）。 -/
def clauseCount3 {n : ℕ} (d : DNF3 n) : ℕ := d.length

/-- 自由坐标嵌入（前 n' 个变量）。 -/
def emb {n n' : ℕ} (hn : n' ≤ n) : Fin n' → Fin n := fun j => ⟨j.1, lt_of_lt_of_le j.2 hn⟩

lemma emb_injective {n n' : ℕ} (hn : n' ≤ n) : Function.Injective (emb hn) :=
  fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.1) h)

/-- 用自由赋值 `y` 补全 `ρ`：已赋值处取 `ρ` 的值，自由处取 `y`。 -/
def pulls {n n' : ℕ} (ρ : Restr n) (y : Fin n' → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (if h : (i : ℕ) < n' then y ⟨i.1, h⟩ else false)

lemma pulls_agree {n n' : ℕ} (ρ : Restr n) (y : Fin n' → Bool) : Agree ρ (pulls ρ y) := by
  intro i b h; simp [pulls, h]

lemma pulls_free {n n' : ℕ} (hn : n' ≤ n) (ρ : Restr n) (y : Fin n' → Bool)
    (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n') :
    ∀ j : Fin n', pulls ρ y (emb hn j) = y j := by
  intro j
  have h1 : ρ (emb hn j) = none := (hfree _).mpr j.2
  simp only [pulls, h1, Option.getD_none]
  split_ifs with h2
  · exact congrArg y (Fin.ext rfl)
  · exact absurd j.2 h2

/-! ## §2 压缩回 `Fin n'`（保持求值 / 项数 / 字面量数） -/

/-- 把字面量压回 `Fin n'`：取 `σ` 的前像；不在像内时回落到 `dflt`。 -/
noncomputable def compressLit {n n' : ℕ} (σ : Fin n' → Fin n) (dflt : Fin n') (l : Lit n) :
    Lit n' := if h : ∃ j, σ j = l.1 then (Classical.choose h, l.2) else (dflt, l.2)

lemma compressLit_emb {n n' : ℕ} (hn : n' ≤ n) (dflt : Fin n') (j : Fin n') (b : Bool) :
    compressLit (emb hn) dflt ((emb hn j, b) : Lit n) = (j, b) := by
  unfold compressLit
  split_ifs with h
  · rw [emb_injective hn (Classical.choose_spec h)]
  · exact absurd ⟨j, rfl⟩ h

lemma litEval_compressed {n n' : ℕ} (hn : n' ≤ n) (dflt : Fin n') (x : Fin n → Bool)
    (j : Fin n') (b : Bool) :
    litEval x ((emb hn j, b) : Lit n)
      = litEval (fun j => x (emb hn j)) (compressLit (emb hn) dflt ((emb hn j, b) : Lit n)) := by
  rw [compressLit_emb]; simp [litEval]

/-- 整条 DNF 的压缩。 -/
noncomputable def compressDNF2 {n n' : ℕ} (hn : n' ≤ n) (dflt : Fin n') (C : DNF2 n) :
    DNF2 n' := C.map (fun T => T.map (compressLit (emb hn) dflt))

lemma term2Eval_compress {n n' : ℕ} (hn : n' ≤ n) (dflt : Fin n') (x : Fin n → Bool)
    (T : List (Lit n)) (h : ∀ l ∈ T, ∃ j b, l = ((emb hn j, b) : Lit n)) :
    term2Eval x T = term2Eval (fun j => x (emb hn j)) (T.map (compressLit (emb hn) dflt)) := by
  revert h
  induction T with
  | nil => intro _; rfl
  | cons l t ih =>
      intro h
      obtain ⟨j, b, rfl⟩ := h l (by simp)
      have h1 := litEval_compressed hn dflt x j b
      have ih' := ih (fun l' hl' => h l' (by simp [hl']))
      show (litEval x (emb hn j, b) && term2Eval x t)
        = (litEval (fun j => x (emb hn j)) (compressLit (emb hn) dflt (emb hn j, b))
          && term2Eval (fun j => x (emb hn j)) (List.map (compressLit (emb hn) dflt) t))
      rw [h1, ih']

lemma dnf2Eval_compress {n n' : ℕ} (hn : n' ≤ n) (dflt : Fin n') (x : Fin n → Bool)
    (C : DNF2 n) (h : ∀ T ∈ C, ∀ l ∈ T, ∃ j b, l = ((emb hn j, b) : Lit n)) :
    dnf2Eval x C = dnf2Eval (fun j => x (emb hn j)) (compressDNF2 hn dflt C) := by
  revert h
  induction C with
  | nil => intro _; rfl
  | cons T C ih =>
      intro h
      have hT := term2Eval_compress hn dflt x T (fun l hl => h T (by simp) l hl)
      have ih' := ih (fun T' hT' => h T' (by simp [hT']))
      show (term2Eval x T || dnf2Eval x C)
        = (term2Eval (fun j => x (emb hn j)) (T.map (compressLit (emb hn) dflt))
          || dnf2Eval (fun j => x (emb hn j)) (C.map (fun T => T.map (compressLit (emb hn) dflt))))
      rw [hT, ih']
      rfl

lemma length_compressDNF2 {n n' : ℕ} (hn : n' ≤ n) (dflt : Fin n') (C : DNF2 n) :
    (compressDNF2 hn dflt C).length = C.length := by simp [compressDNF2]

lemma size_compressDNF2 {n n' : ℕ} (hn : n' ≤ n) (dflt : Fin n') (C : DNF2 n) :
    ParityDnf.size (compressDNF2 hn dflt C) = ParityDnf.size C := by
  have key : ∀ C : DNF2 n,
      (C.map (fun T => (T.map (compressLit (emb hn) dflt)).length)).sum
        = (C.map List.length).sum := by
    intro C
    induction C with
    | nil => rfl
    | cons T C _ => simp [List.length_map]
  unfold ParityDnf.size compressDNF2
  rw [List.map_map]
  exact key C

/-! ## §3 收缩后的字面量只用自由坐标 -/

lemma length_shortCollapse_le {n : ℕ} (ρ : Restr n) (d : DNF3 n) :
    (shortCollapse ρ d).length ≤ d.length := by
  unfold shortCollapse
  rw [List.length_map]
  exact List.length_filter_le _ _

lemma shortCollapse_lits_free {n n' : ℕ} (hn : n' ≤ n) (ρ : Restr n) (d : DNF3 n)
    (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n') :
    ∀ T ∈ shortCollapse ρ d, ∀ l ∈ T, ∃ j b, l = ((emb hn j, b) : Lit n) := by
  intro T hT l hl
  unfold shortCollapse at hT
  rw [List.mem_map] at hT
  obtain ⟨T0, _, rfl⟩ := hT
  rw [List.mem_flatMap] at hl
  obtain ⟨c, _, hlc⟩ := hl
  unfold clauseTerm at hlc
  by_cases htrue : hasTrueLit ρ c = true
  · simp [htrue] at hlc
  · have hfalse : hasTrueLit ρ c = false := by cases hv : hasTrueLit ρ c <;> simp_all
    simp [hfalse] at hlc
    unfold residue at hlc
    rw [List.mem_filter] at hlc
    have hnone : ρ l.1 = none := by simpa using hlc.2
    have hlt : (l.1 : ℕ) < n' := (hfree l.1).mp hnone
    exact ⟨⟨l.1, hlt⟩, l.2, by cases l; rfl⟩

/-! ## §4 PARITY 的深度 2 DNF 需要 ≥ 2^(k-1) 个**项**
（重跑 `ParityDnf.parity_dnf_lower_bound` 的计数链，但停在 `D.length`） -/

theorem parity_dnf_terms_lower_bound_bool {n : ℕ} (hn : 0 < n) (D : DNF2 n)
    (h : ∀ x : Fin n → Bool, ParityDnf.dnfEval x D = ParityDnf.parity x) :
    2 ^ (n - 1) ≤ D.length := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hd : ∀ x : Fin (m + 1) → Bool, ParityDnf.dnfEval x D = true ↔ ParityDnf.psum x = 1 := by
    intro x; rw [h x, ParityDnf.parity]; exact beq_iff_eq
  have hinj : Function.Injective (fun y : Fin m → Bool =>
      (⟨Fin.cons (ParityDnf.psum y == 0) y, ParityDnf.psum_cons_special y⟩ :
        {x : Fin (m + 1) → Bool // ParityDnf.psum x = 1})) := by
    intro y y' hh
    have hv : (Fin.cons (ParityDnf.psum y == 0) y : Fin (m + 1) → Bool)
        = Fin.cons (ParityDnf.psum y' == 0) y' := congrArg Subtype.val hh
    funext i
    simpa [Fin.cons_succ] using congrFun hv i.succ
  have hcard_le : Fintype.card (Fin m → Bool)
      ≤ Fintype.card {x : Fin (m + 1) → Bool // ParityDnf.psum x = 1} :=
    Fintype.card_le_of_injective _ hinj
  have hcard_eq : Fintype.card {x : Fin (m + 1) → Bool // ParityDnf.psum x = 1}
      = (ParityDnf.trueSet (m + 1)).card := by rw [Fintype.card_subtype]; rfl
  have h2m : Fintype.card (Fin m → Bool) = 2 ^ m := by rw [Fintype.card_fun]; simp
  let S : Finset (ParityDnf.Term (m + 1)) := D.toFinset
  let Img : Finset (Option (Fin (m + 1) → Bool)) := S.image ParityDnf.termWitness
  have hsub : (ParityDnf.trueSet (m + 1)).image some ⊆ Img := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    have hdt : ParityDnf.dnfEval x D = true := (hd x).mpr (Finset.mem_filter.mp hx).2
    obtain ⟨T, hT, hTx⟩ := List.any_eq_true.mp hdt
    exact Finset.mem_image.mpr
      ⟨T, List.mem_toFinset.mpr hT, ParityDnf.termWitness_eq_some hd hT hTx⟩
  calc 2 ^ ((m + 1) - 1) = 2 ^ m := by simp
    _ = Fintype.card (Fin m → Bool) := h2m.symm
    _ ≤ Fintype.card {x : Fin (m + 1) → Bool // ParityDnf.psum x = 1} := hcard_le
    _ = (ParityDnf.trueSet (m + 1)).card := hcard_eq
    _ = ((ParityDnf.trueSet (m + 1)).image some).card := by
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
    _ ≤ Img.card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ D.length := List.toFinset_card_le D

/-! ## §5 主定理：条件性深度 3 下界 -/

/-- **主定理（条件性）**：ρ 的自由坐标恰是前 n' 个、所有 clause 残余 ≤ 1、且 `d` 在该自由
    子立方上算 PARITY_{n'} ⟹ 项数 ≥ 2^(n'-1)。条件 ④ 见 §7 诚实条款。 -/
theorem depth3_lower_cond {n n' : ℕ} (hn' : 0 < n') (hn : n' ≤ n) (d : DNF3 n)
    (ρ : Restr n) (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n')
    (hshort : ∀ T ∈ d, ∀ c ∈ T, residueLen ρ c ≤ 1)
    (hpar : ∀ y : Fin n' → Bool, dnf3Eval (pulls ρ y) d = ParityDnf.parity y) :
    2 ^ (n' - 1) ≤ clauseCount3 d := by
  classical
  let dflt : Fin n' := ⟨0, hn'⟩
  let C : DNF2 n := shortCollapse ρ d
  let C' : DNF2 n' := compressDNF2 hn dflt C
  have hC'ev : ∀ y : Fin n' → Bool, ParityDnf.dnfEval y C' = ParityDnf.parity y := by
    intro y
    have h1 : dnf3Eval (pulls ρ y) d = dnf2Eval (pulls ρ y) C :=
      short_implies_small d ρ hshort (pulls ρ y) (pulls_agree ρ y)
    have h2 : dnf2Eval (pulls ρ y) C
        = dnf2Eval (fun j => pulls ρ y (emb hn j)) C' :=
      dnf2Eval_compress hn dflt (pulls ρ y) C (shortCollapse_lits_free hn ρ d hfree)
    have h3 : (fun j => pulls ρ y (emb hn j)) = y := funext (pulls_free hn ρ y hfree)
    show dnf2Eval y C' = ParityDnf.parity y
    rw [← h3, ← h2, ← h1, h3]
    exact hpar y
  have hbound : 2 ^ (n' - 1) ≤ C'.length :=
    parity_dnf_terms_lower_bound_bool hn' C' hC'ev
  calc 2 ^ (n' - 1) ≤ C'.length := hbound
    _ = C.length := length_compressDNF2 hn dflt C
    _ ≤ d.length := length_shortCollapse_le ρ d
    _ = clauseCount3 d := rfl

/-- 第 2 条（对卡）：同一个界，用 `clauseCount3` 的读数写出（收缩只减不增，方向是安全的）。 -/
theorem depth3_clause_count_cond {n n' : ℕ} (hn' : 0 < n') (hn : n' ≤ n) (d : DNF3 n)
    (ρ : Restr n) (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n')
    (hshort : ∀ T ∈ d, ∀ c ∈ T, residueLen ρ c ≤ 1)
    (hpar : ∀ y : Fin n' → Bool, dnf3Eval (pulls ρ y) d = ParityDnf.parity y) :
    2 ^ (n' - 1) ≤ clauseCount3 d :=
  depth3_lower_cond hn' hn d ρ hfree hshort hpar

/-- 第 3 条：可读版结论（假设整体打包；「压不扁就别谈这条界」写在 §7）。 -/
theorem depth3_parity_needs_many_clauses {n n' : ℕ} (hn' : 0 < n') (hn : n' ≤ n) (d : DNF3 n)
    (ρ : Restr n) (hfree : ∀ i, ρ i = none ↔ (i : ℕ) < n')
    (hshort : ∀ T ∈ d, ∀ c ∈ T, residueLen ρ c ≤ 1)
    (hpar : ∀ y : Fin n' → Bool, dnf3Eval (pulls ρ y) d = ParityDnf.parity y) :
    ∃ k : ℕ, k = n' ∧ 2 ^ (k - 1) ≤ clauseCount3 d :=
  ⟨n', rfl, depth3_lower_cond hn' hn d ρ hfree hshort hpar⟩

/-! ## §6 n = 4 的实例（`#eval` 给真实数字） -/

/-- `k` 的二进制第 i 位（i < 3）。 -/
def bits3 (k : ℕ) : Fin 3 → Bool := fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)
/-- 3 个自由变量的奇偶性。 -/
def parityOf3 (k : ℕ) : Bool := (List.finRange 3).countP (fun i => bits3 k i) % 2 == 1
/-- 深度 3 语法下的 3 变量 minterm：三个单文字 clause 的 AND。 -/
def minterm3D (k : ℕ) : Term3 4 :=
  (List.finRange 3).map (fun i => [((⟨i.1, by omega⟩ : Fin 4), bits3 k i)])
/-- n = 4、n' = 3 的候选：4 个 minterm（尾部变量 3 不出现）。 -/
def parityDNF3on4 : DNF3 4 := ((List.range 8).filter parityOf3).map minterm3D
/-- 全 4 变量的 PARITY DNF（n' = 4 的情形）：8 个 minterm。 -/
def minterm4D (k : ℕ) : Term3 4 :=
  (List.finRange 4).map (fun i => [((i, decide (k / 2 ^ (i : ℕ) % 2 = 1)) : Lit 4)])
def parityDNF4 : DNF3 4 :=
  ((List.range 16).filter (fun k => (List.finRange 4).countP
    (fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)) % 2 == 1)).map minterm4D
/-- 子立方输入：前 3 位取 `k`，第 3 位固定 false。 -/
def xOn4 (k : ℕ) : Fin 4 → Bool := fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)
/-- 前 n' 个自由、其余固定 false 的 ρ。 -/
def rho4 (n' : ℕ) : Restr 4 := fun i => if (i : ℕ) < n' then none else some false
/-- 判定：`d` 在自由子立方 {前 3 位任意、第 3 位假} 上算 PARITY_3。 -/
def computesSub3 (d : DNF3 4) : Bool :=
  (List.range 8).all (fun k => dnf3Eval (xOn4 k) d == parityOf3 k)
/-- 判定：`d` 在所有 16 个输入上算 PARITY_4。 -/
def computesFull4 (d : DNF3 4) : Bool :=
  (List.range 16).all (fun k => dnf3Eval (xOn4 k) d
    == ((List.finRange 4).countP (fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)) % 2 == 1))
/-- 判定：`ρ` 的自由坐标恰是前 n' 个（条件 ③ 的可执行版）。 -/
def freeOK (n' : ℕ) : Bool :=
  (List.finRange 4).all (fun i => (rho4 n' i).isNone == decide (i.1 < n'))
/-- 判定：`ρ` 下所有 clause 残余长度 ≤ 1。 -/
def shortOK (ρ : Restr 4) (d : DNF3 4) : Bool :=
  d.all (fun T => T.all (fun c => decide (residueLen ρ c ≤ 1)))
/-- 3 变量 minterm 的全集（4 个）。 -/
def allMinterms3D : List (Term3 4) := ((List.range 8).filter parityOf3).map minterm3D

#eval parityDNF3on4.length                     -- 4（项数）
#eval (2 : ℕ) ^ (3 - 1)                        -- 4（n' = 3 的下界）
#eval computesSub3 parityDNF3on4                -- true（条件 ④ 成立）
#eval shortOK (rho4 3) parityDNF3on4            -- true（条件 ② 成立）
#eval freeOK 3                                  -- true（条件 ③ 成立：自由坐标 = 前 3 个）
#eval (allMinterms3D.sublists.filter computesSub3).map (fun d => d.length)  -- [4]：最小项数 = 4（紧）
#eval parityDNF4.length                         -- 8（n' = 4）
#eval (2 : ℕ) ^ (4 - 1)                         -- 8（n' = 4 的下界）
#eval computesFull4 parityDNF4                  -- true
-- 穷举 8 个 minterm 的全部子集（2^8 = 256）：算 PARITY_4 的最小项数 = 8（紧）
#eval ((List.range 16).filter (fun k => (List.finRange 4).countP
    (fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)) % 2 == 1)).map minterm4D
  |>.sublists |>.filter computesFull4 |>.map (fun d => d.length) |>.eraseDups

/-! ## §7 诚实条款（必须读） -/

/-
  (1) **方向核查（卡的第 2 条判死条件）**：`shortCollapse` **会丢 term** —— 某个 clause 被
      置假（`termNoFalse ρ = false`）的 term 整个被删；`clauseTerm` 也可能把 clause 变成 `[]`
      （恒真），使项变空。所以「收缩后项数 ≤ 原项数」（`length_shortCollapse_le`）。本卡的下界
      作用在**收缩后**的公式 `C` 上，再往**原公式**提升，方向安全（多的项只会更多）。反方向
      （原公式的项数界 → 收缩后的界）才会失效，本卡没有这样用。**方向没有反。**
  (2) **条件 ④ 不是「d 算 PARITY_n」本身**。全局 PARITY 限制到自由子立方后，等于
      PARITY_{n'} **或它的否定**，取决于固定部分中 true 的个数之奇偶（偏移）。本卡把
      「d 在该自由子立方上算 PARITY_{n'}」显式写成 `hpar`。缺的一步：psum 的尾部拆分
      （尾部全 false ⇒ `psum` 不变，`psum_tail_false`），**本卡未证**；由它才能把
      「d 算 PARITY_n」换成 `hpar`。
  (3) **条件 ②（所有 clause 残余长度 ≤ 1）是强假设**，一般电路不满足。经典路线正是用
      随机限制 + Håstad 开关引理去证「存在这样的 ρ 且只损失可控多个变量」——本卡完全
      没有做这一步（`ShortClause` 只有 n ≤ 4 穷举与两个端点）。
  (4) 因此本卡证明的是：**「若限制能把深度 3 电路压扁成短 clause 公式，则项数有 2^(n'-1)
      下界」**，**不是**深度 3 下界本身。缺的两步是：① 上面 (2) 的 psum 拆分；② 存在这样的
      ρ 且 n' 够大（Håstad 开关引理 + 计数）。`Target.NoPolySizeDepth3` 依然未证。
  (5) 非平凡性：§6 的 n = 4 例子中 ②③④ 同时成立（三行 `#eval` 均为 true），下界
      2^(3-1) = 4 被 4 个项取到（穷举 16 个 minterm 子集的最小项数 = 4，紧）。
-/

end PvsNP.Depth3Cond
