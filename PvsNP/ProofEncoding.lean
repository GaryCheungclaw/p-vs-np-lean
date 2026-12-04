/-
  PvsNP/ProofEncoding.lean
  ## 反驳的可数编码 —— 「穷举所有小反驳」的形式化前提
  「短反驳不存在」的枚举式论证都隐含两件事：(1) 反驳可**单射**编码成自然数；
  (2) 附加变量上界后，小规模反驳只有**有限多个**（`Fintype`）。本文件对
  `PvsNP.ProofAnalysis` 的现有类型（`Lit = ℕ × Bool`、`Clause = List Lit`、
  `ResStep`、`ResProof`、`proofSize`、`IsRefutation`）做这两件事，不另造一套。
  §1 编码+单射；§2 步/派生编码+单射（主定理）；§3 `proofSize ≤ derivationCode`；
  §4 变量 `< V` 时 `derivationCode ≤ clauseUB (stepUB V s) s`（递归显式界）；
  §5 `VarBounded` 版本的 `Fintype`（⚠️ 不带变量上界时集合不是有限的，见 §5）；
  §6 `#eval`。零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.ProofAnalysis
import PvsNP.PHP
import PvsNP.WidthSize
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic
namespace PvsNP.ProofEncoding
open PvsNP.ProofAnalysis
open PvsNP.PHP
/-! ## §0 两个自足的列表-求和引理 -/
theorem le_sum_of_mem_nat : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.sum
  | [], _, ha => by simp at ha
  | b :: t, a, ha => by
      rw [List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact Nat.le_add_right _ _
      · exact (le_sum_of_mem_nat ha').trans (Nat.le_add_left _ _)
theorem length_pos_of_mem' : ∀ {α : Type} {l : List α} {a : α}, a ∈ l → 0 < l.length
  | _, [], _, ha => by simp at ha
  | _, _ :: _, _, _ => by simp
/-! ## §1 字面量与子句的编码 -/
/-- 字面量编码：`(v,b) ↦ Nat.pair v b.toNat`（`b.toNat` 是 0/1，故单射）。 -/
def litCode (l : Lit) : ℕ := Nat.pair l.1 l.2.toNat
theorem litCode_injective : Function.Injective litCode := by
  rintro ⟨v, b⟩ ⟨v', b'⟩ h
  simp only [litCode] at h
  obtain ⟨hv, hb⟩ := Nat.pair_eq_pair.mp h
  have hbb : b = b' := by cases b <;> cases b' <;> simp_all
  exact Prod.ext hv hbb
/-- 子句编码：`[] ↦ 0`，`l :: ls ↦ pair (litCode l) (clauseCode ls) + 1`。 -/
def clauseCode : Clause → ℕ
  | [] => 0
  | l :: ls => Nat.pair (litCode l) (clauseCode ls) + 1
theorem clauseCode_injective : Function.Injective clauseCode := by
  intro c
  induction c with
  | nil =>
      intro c' h
      cases c' with
      | nil => rfl
      | cons l ls => simp only [clauseCode] at h; omega
  | cons l ls ih =>
      intro c' h
      cases c' with
      | nil => simp only [clauseCode] at h; omega
      | cons l' ls' =>
          simp only [clauseCode] at h
          have hp : Nat.pair (litCode l) (clauseCode ls) = Nat.pair (litCode l') (clauseCode ls') := by
            omega
          obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
          have e1 : l = l' := litCode_injective h1
          have e2 : ls = ls' := ih h2
          rw [e1, e2]
theorem clauseCode_length_le (c : Clause) : c.length ≤ clauseCode c := by
  induction c with
  | nil => simp [clauseCode]
  | cons l ls ih =>
      have h := Nat.right_le_pair (litCode l) (clauseCode ls)
      simp only [clauseCode, List.length_cons]
      omega
/-! ## §2 归结步与整条派生的编码 -/
def stepCode (st : ResStep) : ℕ :=
  Nat.pair st.pivot
    (Nat.pair (clauseCode st.left) (Nat.pair (clauseCode st.right) (clauseCode st.out)))
theorem stepCode_injective : Function.Injective stepCode := by
  rintro ⟨p, l, r, o⟩ ⟨p', l', r', o'⟩ h
  simp only [stepCode] at h
  obtain ⟨hp, h2⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨hl, h3⟩ := Nat.pair_eq_pair.mp h2
  obtain ⟨hr, ho⟩ := Nat.pair_eq_pair.mp h3
  have e1 : l = l' := clauseCode_injective hl
  have e2 : r = r' := clauseCode_injective hr
  have e3 : o = o' := clauseCode_injective ho
  rw [hp, e1, e2, e3]
/-- 派生的编码：与子句列表同一折叠方式。 -/
def derivationCode : ResProof → ℕ
  | [] => 0
  | st :: ss => Nat.pair (stepCode st) (derivationCode ss) + 1
/-- **主定理：`derivationCode` 单射。** -/
theorem derivationCode_injective : Function.Injective derivationCode := by
  intro π
  induction π with
  | nil =>
      intro π' h
      cases π' with
      | nil => rfl
      | cons st ss => simp only [derivationCode] at h; omega
  | cons st ss ih =>
      intro π' h
      cases π' with
      | nil => simp only [derivationCode] at h; omega
      | cons t ts =>
          simp only [derivationCode] at h
          have hp : Nat.pair (stepCode st) (derivationCode ss) = Nat.pair (stepCode t) (derivationCode ts) := by
            omega
          obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
          have e1 : st = t := stepCode_injective h1
          have e2 : ss = ts := ih h2
          rw [e1, e2]
/-! ## §3 规模 ≤ 代码（能证的那一边：`proofSize ≤ derivationCode`） -/
theorem stepCode_size_le (st : ResStep) : st.left.length + st.right.length + st.out.length ≤ stepCode st := by
  have h1 := clauseCode_length_le st.left
  have h2 := clauseCode_length_le st.right
  have h3 := clauseCode_length_le st.out
  have hX : clauseCode st.right + clauseCode st.out ≤
      Nat.pair (clauseCode st.right) (clauseCode st.out) := Nat.add_le_pair _ _
  have hY : clauseCode st.left + Nat.pair (clauseCode st.right) (clauseCode st.out) ≤
      Nat.pair (clauseCode st.left) (Nat.pair (clauseCode st.right) (clauseCode st.out)) :=
    Nat.add_le_pair _ _
  have hZ : Nat.pair (clauseCode st.left)
        (Nat.pair (clauseCode st.right) (clauseCode st.out)) ≤ stepCode st :=
    Nat.right_le_pair st.pivot _
  omega
theorem derivationCode_size_le (π : ResProof) :
    (π.map (fun s => s.left.length + s.right.length + s.out.length)).sum ≤ derivationCode π := by
  induction π with
  | nil => simp [derivationCode]
  | cons st ss ih =>
      have h1 := stepCode_size_le st
      have h2 : stepCode st + derivationCode ss ≤
          Nat.pair (stepCode st) (derivationCode ss) := Nat.add_le_pair _ _
      simp only [derivationCode, List.map_cons, List.sum_cons]
      omega
theorem proofSize_le_derivationCode (π : ResProof) : proofSize π ≤ derivationCode π := by
  simpa [proofSize] using derivationCode_size_le π
/-- `code_length_ge`：`proofSize π = n → n ≤ derivationCode π`。 -/
theorem code_length_ge {π : ResProof} {n : ℕ} (h : proofSize π = n) : n ≤ derivationCode π := by
  rw [← h]; exact proofSize_le_derivationCode π
/-! ## §4 反方向的显式上界（需变量上界 `V`）
`pair` 每层二次增长：`clauseUB B (k+1) = pair B (clauseUB B k) + 1`，故代码随子句
长度**平方迭代**（约 `B^(2^k)`，即指数塔）。给定长度 `s`、变量 `< V`，
`clauseUB (stepUB V s) s` 是一个具体递归数，可直接作 `Fintype` 的 `Fin (B+1)`。
写成 `(n+1)^k` 闭式幂需「迭代平方 ≥ 2^k 次幂」的位数估计，这里不做；只交递归显式界。 -/
theorem pair_le_pair_left {a₁ a₂ b : ℕ} (h : a₁ ≤ a₂) : Nat.pair a₁ b ≤ Nat.pair a₂ b := by
  rcases lt_or_eq_of_le h with hlt | he
  · exact le_of_lt (Nat.pair_lt_pair_left b hlt)
  · rw [he]
theorem pair_le_pair_right (a : ℕ) {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) : Nat.pair a b₁ ≤ Nat.pair a b₂ := by
  rcases lt_or_eq_of_le h with hlt | he
  · exact le_of_lt (Nat.pair_lt_pair_right a hlt)
  · rw [he]
/-- 长度 `k`、字面量代码 `≤ B` 的子句代码上界（递归定义）。 -/
def clauseUB (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.pair B (clauseUB B k) + 1
theorem clauseUB_succ (B k : ℕ) : clauseUB B k ≤ clauseUB B (k + 1) := by
  have h := Nat.right_le_pair B (clauseUB B k); simp only [clauseUB]; omega
theorem clauseUB_mono (B : ℕ) {k k' : ℕ} (h : k ≤ k') : clauseUB B k ≤ clauseUB B k' := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  subst hd; clear h
  induction d with
  | zero => simp
  | succ d ih => exact ih.trans (by simpa [Nat.add_assoc] using clauseUB_succ B (k + d))
theorem clauseCode_le_UB (B : ℕ) (c : Clause) (h : ∀ l ∈ c, litCode l ≤ B) :
    clauseCode c ≤ clauseUB B c.length := by
  induction c with
  | nil => simp [clauseCode, clauseUB]
  | cons l ls ih =>
      have hl : litCode l ≤ B := h l (by simp)
      have hls : ∀ x ∈ ls, litCode x ≤ B := fun x hx => h x (by simp [hx])
      have hrec := ih hls
      have step : Nat.pair (litCode l) (clauseCode ls) ≤ Nat.pair B (clauseUB B ls.length) :=
        (pair_le_pair_left (b := clauseCode ls) hl).trans (pair_le_pair_right B hrec)
      simp only [clauseCode, clauseUB, List.length_cons]; omega
theorem clauseCode_le_UB_of_length {B k : ℕ} {c : Clause}
    (hc : ∀ l ∈ c, litCode l ≤ B) (hk : c.length ≤ k) : clauseCode c ≤ clauseUB B k :=
  (clauseCode_le_UB B c hc).trans (clauseUB_mono B hk)
theorem litCode_le_of_lt {l : Lit} {V : ℕ} (h : l.1 < V) : litCode l ≤ Nat.pair V 1 := by
  obtain ⟨v, b⟩ := l
  have hv : v ≤ V - 1 := by omega
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  have h1 : Nat.pair v b.toNat ≤ Nat.pair (V - 1) 1 :=
    (pair_le_pair_left (b := b.toNat) hv).trans (pair_le_pair_right (V - 1) hb)
  have h2 : Nat.pair (V - 1) 1 ≤ Nat.pair V 1 := pair_le_pair_left (b := 1) (by omega)
  simpa only [litCode] using h1.trans h2
def stepUB (V s : ℕ) : ℕ :=
  Nat.pair V (Nat.pair (clauseUB (Nat.pair V 1) s)
    (Nat.pair (clauseUB (Nat.pair V 1) s) (clauseUB (Nat.pair V 1) s)))
theorem stepCode_le_UB {V s : ℕ} {st : ResStep} (hp : st.pivot < V)
    (hcl : ∀ l ∈ st.left, litCode l ≤ Nat.pair V 1) (hcr : ∀ l ∈ st.right, litCode l ≤ Nat.pair V 1)
    (hco : ∀ l ∈ st.out, litCode l ≤ Nat.pair V 1)
    (hll : st.left.length ≤ s) (hrl : st.right.length ≤ s) (hol : st.out.length ≤ s) :
    stepCode st ≤ stepUB V s := by
  have h1 := clauseCode_le_UB_of_length hcl hll
  have h2 := clauseCode_le_UB_of_length hcr hrl
  have h3 := clauseCode_le_UB_of_length hco hol
  have s1 : Nat.pair (clauseCode st.right) (clauseCode st.out)
      ≤ Nat.pair (clauseUB (Nat.pair V 1) s) (clauseUB (Nat.pair V 1) s) :=
    (pair_le_pair_left (b := clauseCode st.out) h2).trans (pair_le_pair_right _ h3)
  have s2 : Nat.pair (clauseCode st.left) (Nat.pair (clauseCode st.right) (clauseCode st.out))
      ≤ Nat.pair (clauseUB (Nat.pair V 1) s)
          (Nat.pair (clauseUB (Nat.pair V 1) s) (clauseUB (Nat.pair V 1) s)) :=
    (pair_le_pair_left (b := Nat.pair (clauseCode st.right) (clauseCode st.out)) h1).trans
      (pair_le_pair_right _ s1)
  have s3 : st.pivot ≤ V := by omega
  exact (pair_le_pair_left (b := Nat.pair (clauseCode st.left)
      (Nat.pair (clauseCode st.right) (clauseCode st.out))) s3).trans (pair_le_pair_right _ s2)
theorem derivationCode_le_UB (S : ℕ) (π : ResProof) (h : ∀ st ∈ π, stepCode st ≤ S) :
    derivationCode π ≤ clauseUB S π.length := by
  induction π with
  | nil => simp [derivationCode, clauseUB]
  | cons st ss ih =>
      have hst : stepCode st ≤ S := h st (by simp)
      have hss : ∀ t ∈ ss, stepCode t ≤ S := fun t ht => h t (by simp [ht])
      have hrec := ih hss
      have step : Nat.pair (stepCode st) (derivationCode ss) ≤ Nat.pair S (clauseUB S ss.length) :=
        (pair_le_pair_left (b := derivationCode ss) hst).trans (pair_le_pair_right S hrec)
      simp only [derivationCode, clauseUB, List.length_cons]; omega
theorem step_size_mem_le_proofSize {π : ResProof} {st : ResStep} (h : st ∈ π) :
    st.left.length + st.right.length + st.out.length ≤ proofSize π := by
  have hmem : (st.left.length + st.right.length + st.out.length) ∈
      π.map (fun s => s.left.length + s.right.length + s.out.length) :=
    List.mem_map.mpr ⟨st, h, rfl⟩
  simpa [proofSize] using le_sum_of_mem_nat hmem
/-- **§4 汇总**：变量 `< V`、规模 `≤ s`、步数 `≤ s` 的派生，代码有显式递归上界。 -/
theorem derivationCode_le_UB_bound {V s : ℕ} {π : ResProof} (hpiv : ∀ st ∈ π, st.pivot < V)
    (hlit : ∀ st ∈ π, ∀ l ∈ st.left ++ st.right ++ st.out, l.1 < V)
    (hsize : proofSize π ≤ s) (hlen : π.length ≤ s) : derivationCode π ≤ clauseUB (stepUB V s) s := by
  have hstep : ∀ st ∈ π, stepCode st ≤ stepUB V s := by
    intro st hst
    have hp : st.pivot < V := hpiv st hst
    have hl : ∀ l ∈ st.left ++ st.right ++ st.out, l.1 < V := hlit st hst
    have hcl : ∀ l ∈ st.left, litCode l ≤ Nat.pair V 1 :=
      fun l hl' => litCode_le_of_lt (hl l (by simp [hl']))
    have hcr : ∀ l ∈ st.right, litCode l ≤ Nat.pair V 1 :=
      fun l hl' => litCode_le_of_lt (hl l (by simp [hl']))
    have hco : ∀ l ∈ st.out, litCode l ≤ Nat.pair V 1 :=
      fun l hl' => litCode_le_of_lt (hl l (by simp [hl']))
    have hm := step_size_mem_le_proofSize hst
    exact stepCode_le_UB hp hcl hcr hco (by omega) (by omega) (by omega)
  exact (derivationCode_le_UB (stepUB V s) π hstep).trans (clauseUB_mono _ hlen)
/-! ## §5 有限性：给定变量上界后小反驳只有有限多个
⚠️ **范围（诚实边界）**：`Legal` 第 5 条允许 weakening（结论只需**包含**归结句），
故可往结论里塞任意大编号的新字面量 `(k,true)` 而不破坏合法性。因此
`{π // IsRefutation π (php n) ∧ proofSize π ≤ s}` **本身不是有限的**（含无限多个
只差 weakening 字面量的证明）。有限性必须附带**变量上界**：所有 pivot 与字面量
编号 `< V`。下面的实例正是这个版本。 -/
def VarBounded (V s : ℕ) (π : ResProof) : Prop := (∀ st ∈ π, st.pivot < V) ∧
  (∀ st ∈ π, ∀ l ∈ st.left ++ st.right ++ st.out, l.1 < V) ∧ proofSize π ≤ s
theorem validFrom_legal : ∀ (avail : CNF) (π : ResProof), ValidFrom avail π → ∀ s ∈ π, s.Legal := by
  intro avail π
  induction π generalizing avail with
  | nil => intro _ s hs; simp at hs
  | cons s ss ih =>
      intro hv t ht
      obtain ⟨hleg, _, _, hrest⟩ := hv
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hleg
      · exact ih _ hrest t ht'
theorem step_size_pos {st : ResStep} (h : st.Legal) :
    0 < st.left.length + st.right.length + st.out.length := by
  have := length_pos_of_mem' h.1; omega
theorem length_le_proofSize {π : ResProof} (h : ∀ s ∈ π, s.Legal) : π.length ≤ proofSize π := by
  induction π with
  | nil => simp [proofSize]
  | cons st ss ih =>
      have h1 : 0 < st.left.length + st.right.length + st.out.length :=
        step_size_pos (h st (by simp))
      have h2 : ss.length ≤ proofSize ss := ih (fun t ht => h t (by simp [ht]))
      have h3 : proofSize (st :: ss) =
          (st.left.length + st.right.length + st.out.length) + proofSize ss := by
        simp [proofSize, List.map_cons, List.sum_cons]
      simp only [List.length_cons]; omega
/-- **`finite_refutations`**：变量 `< V`、规模 `≤ s` 的 `php n` 反驳是有限类型
（载体 `Fin (clauseUB (stepUB V s) s + 1)`，靠 `derivationCode` 的单射拉回）。 -/
noncomputable instance finite_refutations (n s V : ℕ) :
    Fintype {π : ResProof // IsRefutation π (php n) ∧ VarBounded V s π} := by
  refine Fintype.ofInjective (β := Fin (clauseUB (stepUB V s) s + 1))
    (fun π : {π : ResProof // IsRefutation π (php n) ∧ VarBounded V s π} =>
      ⟨derivationCode π.val, ?_⟩) ?_
  · obtain ⟨hpiv, hlit, hsize⟩ := π.property.2
    have hlen : π.val.length ≤ s := by
      have hall : ∀ st ∈ π.val, st.Legal := validFrom_legal (php n) π.val π.property.1.1
      have h1 := length_le_proofSize hall
      omega
    have h2 := derivationCode_le_UB_bound hpiv hlit hsize hlen
    show derivationCode π.val < clauseUB (stepUB V s) s + 1
    omega
  · rintro ⟨π, hπ⟩ ⟨π', hπ'⟩ h
    exact Subtype.ext (derivationCode_injective (congrArg Fin.val h))
/-! ## §6 `#eval` 实测 -/
#eval clauseCode []
#eval clauseCode [(0, true)]
#eval clauseCode [(0, false), (2, false)]
#eval PvsNP.WidthSize.php2.map clauseCode
#eval derivationCode PvsNP.WidthSize.php2Refutation
#eval proofSize PvsNP.WidthSize.php2Refutation
#eval PvsNP.WidthSize.php2Refutation.length
end PvsNP.ProofEncoding
