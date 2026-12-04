import PvsNP.Composite

/-!
# `PvsNP/LayRunClosed.lean` — 布局趟 `layM` 的全称 `run` 等式

`Composite.lean` §5.6 只给了 `n = 3, 4` 的整机 `run` 等式（`by decide`）。本文件补全**全称**版本：

`(layM n st0 zero one d).run (laySteps n) (init x) = ⟨done, [], st st0, layoutWord zero one d x⟩`
（`2 ≤ n`，`x.length = n`）。

做法：带子用"脊 + 头位置"（`Tg`）表示，右行/左行化归成 `p` 的算术；写格用 `wr`
（带内 = 改写，越右端 = 接尾一格）。相位按机器设计拆成
垫步 → 装输入（右扫 + 回 0 + 插 `st`/`sep`）→ 逐轮摊格（`go`/`mk`/`sh`/`push`/`back`）→ 收尾回 0。

零 sorry / 零 admit / 零新增 axiom。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace PvsNP

/-! ## §1 脊式配置与写格 -/

/-- 脊式配置：`T` 是整条带，头在第 `p` 格（`p = |T|` 时读空白）。 -/
def Tg {Q Γ : Type} (blank : Γ) (T : List Γ) (p : ℕ) (q : Q) : Cfg Q Γ :=
  ⟨q, (T.take p).reverse, T.getD p blank, T.drop (p + 1)⟩

/-- 在位置 `p` 写 `w`（带内是改写；越右端是接尾）。 -/
def wr {Γ : Type} (T : List Γ) (p : ℕ) (w : Γ) : List Γ :=
  T.take p ++ w :: T.drop (p + 1)

@[simp] lemma wr_nil {Γ : Type} (p : ℕ) (w : Γ) : wr [] p w = [w] := by simp [wr]
@[simp] lemma wr_cons_zero {Γ : Type} (a : Γ) (as : List Γ) (w : Γ) :
    wr (a :: as) 0 w = w :: as := by simp [wr]
@[simp] lemma wr_cons_succ {Γ : Type} (a : Γ) (as : List Γ) (k : ℕ) (w : Γ) :
    wr (a :: as) (k + 1) w = a :: wr as k w := by simp [wr]

lemma take_wr {Γ : Type} (T : List Γ) (p : ℕ) (w : Γ) :
    (wr T p w).take (p + 1) = T.take p ++ [w] := by
  induction T generalizing p with
  | nil => simp
  | cons a as ih => cases p with
    | zero => simp
    | succ k => simpa using ih k

lemma take_wr_le {Γ : Type} (T : List Γ) {p i : ℕ} (w : Γ) (h : i ≤ p) (hp : p ≤ T.length) :
    (wr T p w).take i = T.take i := by
  induction T generalizing p i with
  | nil => cases i with
    | zero => simp
    | succ j => simp at hp; omega
  | cons a as ip => cases p with
    | zero =>
      have : i = 0 := by omega
      subst this; simp
    | succ k => cases i with
      | zero => simp
      | succ j => simpa using ip (p := k) (i := j) (by omega) (by simpa using hp)

lemma drop_wr {Γ : Type} (T : List Γ) (p : ℕ) (w : Γ) :
    (wr T p w).drop (p + 1) = T.drop (p + 1) := by
  induction T generalizing p with
  | nil => simp
  | cons a as ih => cases p with
    | zero => simp
    | succ k => simpa using ih k

lemma drop_wr_self {Γ : Type} (T : List Γ) {p : ℕ} (w : Γ) (hp : p ≤ T.length) :
    (wr T p w).drop p = w :: T.drop (p + 1) := by
  induction T generalizing p with
  | nil => cases p with
    | zero => simp
    | succ k => simp at hp
  | cons a as ih =>
    cases p with
    | zero => simp
    | succ k =>
      have hk : k ≤ as.length := by simpa using hp
      simpa using ih (p := k) hk

lemma getD_wr_succ {Γ : Type} (T : List Γ) (p : ℕ) (w x : Γ) :
    (wr T p w).getD (p + 1) x = T.getD (p + 1) x := by
  induction T generalizing p with
  | nil => cases p with
    | zero => simp
    | succ k => simp
  | cons a as ih => cases p with
    | zero => simp
    | succ k => simpa using ih k

lemma getD_wr_lt {Γ : Type} (T : List Γ) {p i : ℕ} (w x : Γ) (h : i < p) (hp : p ≤ T.length) :
    (wr T p w).getD i x = T.getD i x := by
  induction T generalizing p i with
  | nil => cases i with
    | zero => simp at hp; omega
    | succ j => simp at hp; omega
  | cons a as ip => cases p with
    | zero => omega
    | succ k =>
      cases i with
      | zero => simp
      | succ j => simpa using ip (p := k) (i := j) (by omega) (by simpa using hp)

lemma getD_eq_headD_drop {Γ : Type} (T : List Γ) (n : ℕ) (x : Γ) :
    T.getD n x = (T.drop n).headD x := by
  induction n generalizing T with
  | zero => cases T <;> simp
  | succ k => cases T with
    | nil => simp
    | cons a as => simpa using ih (T := as)

/-- 在带内 `p` 处写回原符号：带子不变。 -/
lemma wr_self {Γ : Type} (T : List Γ) {p : ℕ} (hp : p < T.length) :
    wr T p T[p] = T := by
  unfold wr
  rw [← List.singleton_append, ← List.append_assoc, List.take_append_getElem hp,
    List.take_append_drop]

lemma take_reverse_succ {Γ : Type} (T : List Γ) {p : ℕ} (hp : p < T.length) :
    (T.take (p + 1)).reverse = T[p] :: (T.take p).reverse := by
  have h : T.take (p + 1) = T.take p ++ [T[p]] := (List.take_append_getElem hp).symm
  rw [h, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-! ## §2 六种跨步引理（任意 `TM Q Γ`） -/

section Generic

variable {Q Γ : Type} [DecidableEq Q]

theorem stepR (M : TM Q Γ) (T : List Γ) {p : ℕ} {q q' : Q} {a : Γ} (hp : p < T.length)
    (hne : ¬ (q = M.accept ∨ q = M.reject)) (hδ : M.δ q T[p] = (q', a, Dir.right)) :
    M.step (Tg M.blank T p q) = Tg M.blank (wr T p a) (p + 1) q' := by
  have hh : ¬ M.halted (Tg M.blank T p q) := by
    simpa [TM.halted, Tg] using hne
  have hget : T.getD p M.blank = T[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
  have hδ' : M.δ q (T.getD p M.blank) = (q', a, Dir.right) := by rw [hget]; exact hδ
  unfold TM.step
  rw [if_neg hh]
  simp only [Tg, hδ', TM.move, take_wr, getD_wr_succ, drop_wr,
    List.reverse_append, List.reverse_singleton, List.singleton_append]
  cases hd : T.drop (p + 1) with
  | nil =>
    have hgd : T.getD (p + 1) M.blank = M.blank := by
      rw [getD_eq_headD_drop, hd]; rfl
    have hdr : (wr T p a).drop (p + 2) = [] := by
      rw [show p + 2 = p + 1 + 1 by omega, ← List.drop_drop (i := 1) (j := p + 1), drop_wr, hd]
      rfl
    simp only [hd, hgd, hdr]
  | cons b r' =>
    have hgd : T.getD (p + 1) M.blank = b := by
      rw [getD_eq_headD_drop, hd]; rfl
    have hdr : (wr T p a).drop (p + 2) = r' := by
      rw [show p + 2 = p + 1 + 1 by omega, ← List.drop_drop (i := 1) (j := p + 1), drop_wr, hd]
      rfl
    simp only [hd, hgd, hdr]

theorem stepL (M : TM Q Γ) (T : List Γ) {p : ℕ} {q q' : Q} {a : Γ}
    (hp0 : 0 < p) (hp : p < T.length)
    (hne : ¬ (q = M.accept ∨ q = M.reject)) (hδ : M.δ q T[p] = (q', a, Dir.left)) :
    M.step (Tg M.blank T p q) = Tg M.blank (wr T p a) (p - 1) q' := by
  have hh : ¬ M.halted (Tg M.blank T p q) := by
    simpa [TM.halted, Tg] using hne
  have hget : T.getD p M.blank = T[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
  have hδ' : M.δ q (T.getD p M.blank) = (q', a, Dir.left) := by rw [hget]; exact hδ
  have hpl : p - 1 < T.length := by omega
  have hrev : (T.take p).reverse = T[p - 1] :: (T.take (p - 1)).reverse := by
    simpa [show p - 1 + 1 = p by omega] using take_reverse_succ T (p := p - 1) hpl
  have hpr : p - 1 + 1 = p := by omega
  unfold TM.step
  rw [if_neg hh]
  simp only [Tg, hδ', TM.move, hrev, hpr, drop_wr_self T (p := p) a (by omega),
    take_wr_le T a (by omega : p - 1 ≤ p) (by omega : p ≤ T.length),
    getD_wr_lt T a M.blank (by omega : p - 1 < p) (by omega : p ≤ T.length)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpl]; rfl

theorem stepS (M : TM Q Γ) (T : List Γ) {p : ℕ} {q q' : Q} {a : Γ} (hp : p < T.length)
    (hne : ¬ (q = M.accept ∨ q = M.reject)) (hδ : M.δ q T[p] = (q', a, Dir.stay)) :
    M.step (Tg M.blank T p q) = Tg M.blank (wr T p a) p q' := by
  have hh : ¬ M.halted (Tg M.blank T p q) := by
    simpa [TM.halted, Tg] using hne
  have hget : T.getD p M.blank = T[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
  have hδ' : M.δ q (T.getD p M.blank) = (q', a, Dir.stay) := by rw [hget]; exact hδ
  have htan : (wr T p a).take p = T.take p := take_wr_le T a (le_refl p) (by omega)
  have hget' : (wr T p a).getD p M.blank = a := by
    rw [getD_eq_headD_drop, drop_wr_self T a (by omega)]
    rfl
  unfold TM.step
  rw [if_neg hh]
  simp only [Tg, hδ', TM.move, take_wr, getD_wr_succ, drop_wr,
    List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [htan, hget']

theorem stepRend (M : TM Q Γ) (T : List Γ) {q q' : Q} {a : Γ}
    (hne : ¬ (q = M.accept ∨ q = M.reject)) (hδ : M.δ q M.blank = (q', a, Dir.right)) :
    M.step (Tg M.blank T T.length q) = Tg M.blank (T ++ [a]) (T.length + 1) q' := by
  have hh : ¬ M.halted (Tg M.blank T T.length q) := by
    simpa [TM.halted, Tg] using hne
  have hgd : T.getD T.length M.blank = M.blank := by rw [getD_eq_headD_drop]; simp
  have h0 : T.drop (T.length + 1) = [] := by
    rw [← List.drop_drop (i := 1) (j := T.length), List.drop_length]; rfl
  have ht : (T ++ [a]).take (T.length + 1) = T ++ [a] := by simp
  have hd : (T ++ [a]).drop (T.length + 1 + 1) = [] := by simp
  have htake : T.take T.length = T := List.take_length
  have hgd3 : (T ++ [a]).getD (T.length + 1) M.blank = M.blank := by
    rw [getD_eq_headD_drop]; simp
  unfold TM.step
  rw [if_neg hh]
  simp only [Tg, hgd, hδ, TM.move, h0, ht, hd, htake, hgd3, List.reverse_append,
    List.reverse_singleton, List.singleton_append]

theorem stepSend (M : TM Q Γ) (T : List Γ) {q q' : Q} {a : Γ}
    (hne : ¬ (q = M.accept ∨ q = M.reject)) (hδ : M.δ q M.blank = (q', a, Dir.stay)) :
    M.step (Tg M.blank T T.length q) = Tg M.blank (T ++ [a]) T.length q' := by
  have hh : ¬ M.halted (Tg M.blank T T.length q) := by
    simpa [TM.halted, Tg] using hne
  have hgd : T.getD T.length M.blank = M.blank := by rw [getD_eq_headD_drop]; simp
  have h0 : T.drop (T.length + 1) = [] := by
    rw [← List.drop_drop (i := 1) (j := T.length), List.drop_length]; rfl
  have ht : (T ++ [a]).take T.length = T := by simp
  have hd : (T ++ [a]).drop (T.length + 1) = [] := by simp
  have hdl : (T ++ [a]).drop T.length = [a] := List.drop_left
  have hgd2 : (T ++ [a]).getD T.length M.blank = a := by
    rw [getD_eq_headD_drop, hdl]; rfl
  have htake : T.take T.length = T := List.take_length
  unfold TM.step
  rw [if_neg hh]
  simp only [Tg, hgd, hδ, TM.move, h0, ht, hd, hdl, hgd2, htake]

theorem stepLend (M : TM Q Γ) (A : List Γ) (b : Γ) {q q' : Q} {a : Γ}
    (hne : ¬ (q = M.accept ∨ q = M.reject)) (hδ : M.δ q M.blank = (q', a, Dir.left)) :
    M.step (Tg M.blank (A ++ [b]) (A ++ [b]).length q) =
      Tg M.blank (A ++ [b, a]) A.length q' := by
  have hh : ¬ M.halted (Tg M.blank (A ++ [b]) (A ++ [b]).length q) := by
    simpa [TM.halted, Tg] using hne
  have hgd : (A ++ [b]).getD (A.length + 1) M.blank = M.blank := by
    rw [getD_eq_headD_drop]; simp
  have ht : (A ++ [b, a]).take A.length = A := by simp
  have hTt : (A ++ [b]).take (A.length + 1) = A ++ [b] := by simp
  have hTr : (A ++ [b]).reverse = b :: A.reverse := by simp
  have hTd : (A ++ [b]).drop (A.length + 1 + 1) = [] := by simp
  have hd : (A ++ [b, a]).drop (A.length + 1) = [a] := by simp
  have hgd2 : (A ++ [b, a]).getD A.length M.blank = b := by
    rw [getD_eq_headD_drop]; simp
  have htake : (A ++ [b]).take (A ++ [b]).length = A ++ [b] := List.take_length
  unfold TM.step
  rw [if_neg hh]
  simp only [Tg, hgd, hδ, TM.move, List.length_append, List.length_singleton,
    List.drop_length, List.take_length, ht, hTt, hTr, hTd, hd, hgd2, htake,
    List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- 尾部空白位置的左移（带子非空时把写出的符号接在尾巴上）。 -/
theorem stepLend' (M : TM Q Γ) (T : List Γ) {q q' : Q} {a : Γ}
    (hT : T ≠ []) (hne : ¬ (q = M.accept ∨ q = M.reject))
    (hδ : M.δ q M.blank = (q', a, Dir.left)) :
    M.step (Tg M.blank T T.length q) = Tg M.blank (T ++ [a]) (T.length - 1) q' := by
  obtain ⟨A, b, hAb⟩ : ∃ A b, T = A ++ [b] := ⟨T.dropLast, T.getLast hT, (List.dropLast_append_getLast hT).symm⟩
  subst hAb
  simpa [List.append_assoc] using stepLend M A b hne hδ

end Generic

end PvsNP

/-! ## §3 `layM` 的具体跨步与相位行走 -/

namespace PvsNP

section Machine

variable {k m : ℕ}

/-- 记号的简写（`abbrev` 便于 `simp` 展开到 `layM`）。 -/
abbrev LM (n : ℕ) (st0 : Fin k) (zero one : Fin m) (d : Bool → Fin m) :
    TM (LayQ k m) (Cell k m) :=
  layM n st0 zero one d

variable (n : ℕ) (st0 : Fin k) (zero one : Fin m) (d : Bool → Fin m)

lemma LM_blank : (LM n st0 zero one d).blank = Cell.blank := rfl
lemma LM_accept : (LM n st0 zero one d).accept = LayQ.done := rfl
lemma LM_reject : (LM n st0 zero one d).reject = LayQ.stuck := rfl

lemma ne_done_stuck {q : LayQ k m} (h1 : q ≠ LayQ.done) (h2 : q ≠ LayQ.stuck) :
    ¬ (q = (LM n st0 zero one d).accept ∨ q = (LM n st0 zero one d).reject) := by
  rw [LM_accept, LM_reject]; exact not_or.mpr ⟨h1, h2⟩

lemma ne_pad (s : ℕ) (next : LayQ k m) : (LayQ.pad s next : LayQ k m) ≠ LayQ.done := by
  intro h; cases h
lemma ne_pad2 (s : ℕ) (next : LayQ k m) : (LayQ.pad s next : LayQ k m) ≠ LayQ.stuck := by
  intro h; cases h
lemma ne_insR (r tot : ℕ) : (LayQ.insR r tot : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_insR2 (r tot : ℕ) : (LayQ.insR r tot : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_insR2' (tot : ℕ) : (LayQ.insR2 tot : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_insR2'' (tot : ℕ) : (LayQ.insR2 tot : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_ret0 (r : ℕ) : (LayQ.ret0 r : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_ret02 (r : ℕ) : (LayQ.ret0 r : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_insSt : (LayQ.insSt : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_insSt2 : (LayQ.insSt : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_insSep : (LayQ.insSep : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_insSep2 : (LayQ.insSep : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_sepGo : (LayQ.sepGo : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_sepGo2 : (LayQ.sepGo : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_go (r j nn : ℕ) : (LayQ.go r j nn : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_go2 (r j nn : ℕ) : (LayQ.go r j nn : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_mk (j nn : ℕ) : (LayQ.mk j nn : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_mk2 (j nn : ℕ) : (LayQ.mk j nn : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_sh (c : Cell k m) (s : ℕ) (next : LayQ k m) : (LayQ.sh c s next : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_sh2 (c : Cell k m) (s : ℕ) (next : LayQ k m) : (LayQ.sh c s next : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_push (s : ℕ) (next : LayQ k m) : (LayQ.push s next : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_push2 (s : ℕ) (next : LayQ k m) : (LayQ.push s next : LayQ k m) ≠ LayQ.stuck := by intro h; cases h
lemma ne_back (s : ℕ) (next : LayQ k m) : (LayQ.back s next : LayQ k m) ≠ LayQ.done := by intro h; cases h
lemma ne_back2 (s : ℕ) (next : LayQ k m) : (LayQ.back s next : LayQ k m) ≠ LayQ.stuck := by intro h; cases h

/-! ### 3.1 垫步 -/

lemma LM_step_pad (s : ℕ) (next : LayQ k m) (T : List (Cell k m)) {p : ℕ}
    (hp : p < T.length) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.pad (s+1) next)) =
      Tg Cell.blank T p (LayQ.pad s next) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.pad (s+1) next) T[p] = (LayQ.pad s next, T[p], Dir.stay) := by
    simp [LM, layM, layDelta]
  have h := stepS (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d (ne_pad (s+1) next) (ne_pad2 (s+1) next)) hδ
  rwa [LM_blank, wr_self T hp] at h

lemma LM_step_pad0 (next : LayQ k m) (T : List (Cell k m)) {p : ℕ} (hp : p < T.length) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.pad 0 next)) =
      Tg Cell.blank T p next := by
  have hδ : (LM n st0 zero one d).δ (LayQ.pad 0 next) T[p] = (next, T[p], Dir.stay) := by
    simp [LM, layM, layDelta]
  have h := stepS (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d (ne_pad 0 next) (ne_pad2 0 next)) hδ
  rwa [LM_blank, wr_self T hp] at h

lemma LM_pad_run (s : ℕ) (next : LayQ k m) (T : List (Cell k m)) {p : ℕ}
    (hp : p < T.length) :
    (LM n st0 zero one d).run (s + 1) (Tg Cell.blank T p (LayQ.pad s next)) =
      Tg Cell.blank T p next := by
  induction s with
  | zero => simpa [TM.run] using LM_step_pad0 n st0 zero one d next T hp
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by omega]
    simp only [TM.run]
    rw [LM_step_pad n st0 zero one d k next T hp]
    exact ih

/-! ### 3.2 右扫（`insR` / `go`） -/

lemma LM_step_insR (r tot : ℕ) (T : List (Cell k m)) {p : ℕ} (hp : p < T.length) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.insR (r+1) tot)) =
      Tg Cell.blank T (p+1) (LayQ.insR r tot) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.insR (r+1) tot) T[p] = (LayQ.insR r tot, T[p], Dir.right) := by
    simp [LM, layM, layDelta]
  have h := stepR (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d (ne_insR _ _) (ne_insR2 _ _)) hδ
  rw [LM_blank] at h
  rw [h, wr_self T hp]

lemma LM_insR_run (r tot : ℕ) (T : List (Cell k m)) {p : ℕ} (hp : p + r ≤ T.length) :
    (LM n st0 zero one d).run r (Tg Cell.blank T p (LayQ.insR r tot)) =
      Tg Cell.blank T (p + r) (LayQ.insR 0 tot) := by
  induction r generalizing p with
  | zero => simp [TM.run]
  | succ k ih =>
    rw [TM.run, LM_step_insR n st0 zero one d k tot T (by omega)]
    have := ih (p := p+1) (by omega)
    rwa [show p + 1 + k = p + (k+1) by omega] at this

lemma LM_step_insR0 (a : Fin m) (tot : ℕ) (T : List (Cell k m)) {p : ℕ}
    (hp : p < T.length) (hcell : T[p] = Cell.sy a) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.insR 0 tot)) =
      Tg Cell.blank T (p+1) (LayQ.insR2 tot) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.insR 0 tot) T[p] = (LayQ.insR2 tot, T[p], Dir.right) := by
    rw [hcell]; simp [LM, layM, layDelta]
  have h := stepR (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d (ne_insR _ _) (ne_insR2 _ _)) hδ
  rw [LM_blank] at h
  rw [h, wr_self T hp]

lemma LM_step_insR2 (tot : ℕ) (T : List (Cell k m)) :
    (LM n st0 zero one d).step (Tg Cell.blank T T.length (LayQ.insR2 tot)) =
      Tg Cell.blank (T ++ [Cell.sep]) T.length (LayQ.ret0 tot) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.insR2 tot) Cell.blank = (LayQ.ret0 tot, Cell.sep, Dir.stay) := by
    simp [LM, layM, layDelta]
  simpa [LM_blank] using stepSend (LM n st0 zero one d) T
    (ne_done_stuck n st0 zero one d (ne_insR2' _) (ne_insR2'' _)) hδ

lemma LM_step_go (r j nn : ℕ) (T : List (Cell k m)) {p : ℕ} (hp : p < T.length) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.go (r+1) j nn)) =
      Tg Cell.blank T (p+1) (LayQ.go r j nn) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.go (r+1) j nn) T[p] = (LayQ.go r j nn, T[p], Dir.right) := by
    simp [LM, layM, layDelta]
  have h := stepR (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d (ne_go _ _ _) (ne_go2 _ _ _)) hδ
  rw [LM_blank] at h
  rw [h, wr_self T hp]

lemma LM_go_run (r j nn : ℕ) (T : List (Cell k m)) {p : ℕ} (hp : p + r ≤ T.length) :
    (LM n st0 zero one d).run r (Tg Cell.blank T p (LayQ.go r j nn)) =
      Tg Cell.blank T (p + r) (LayQ.go 0 j nn) := by
  induction r generalizing p with
  | zero => simp [TM.run]
  | succ k ih =>
    rw [TM.run, LM_step_go n st0 zero one d k j nn T (by omega)]
    have := ih (p := p+1) (by omega)
    rwa [show p + 1 + k = p + (k+1) by omega] at this

/-! ### 3.3 左扫 / 插格 / 搬格 -/

lemma LM_step_ret0_succ (r : ℕ) (T : List (Cell k m)) {p : ℕ}
    (hp0 : 0 < p) (hp : p < T.length) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.ret0 (r+2))) =
      Tg Cell.blank T (p-1) (LayQ.ret0 (r+1)) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.ret0 (r+2)) T[p] =
      (LayQ.ret0 (r+1), T[p], Dir.left) := by
    simp [LM, layM, layDelta]
  have h := stepL (LM n st0 zero one d) T hp0 hp
    (ne_done_stuck n st0 zero one d (ne_ret0 _) (ne_ret02 _)) hδ
  rw [LM_blank] at h
  rw [h, wr_self T hp]

lemma LM_step_ret0_one (T : List (Cell k m)) {p : ℕ}
    (hp0 : 0 < p) (hp : p < T.length) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.ret0 1)) =
      Tg Cell.blank T (p-1) LayQ.insSt := by
  have hδ : (LM n st0 zero one d).δ (LayQ.ret0 1) T[p] = (LayQ.insSt, T[p], Dir.left) := by
    simp [LM, layM, layDelta]
  have h := stepL (LM n st0 zero one d) T hp0 hp
    (ne_done_stuck n st0 zero one d (ne_ret0 _) (ne_ret02 _)) hδ
  rw [LM_blank] at h
  rw [h, wr_self T hp]

lemma LM_ret0_run (r : ℕ) (T : List (Cell k m)) {p : ℕ}
    (hr : 1 ≤ r) (hp : r ≤ p) (hlt : p < T.length) :
    (LM n st0 zero one d).run r (Tg Cell.blank T p (LayQ.ret0 r)) =
      Tg Cell.blank T (p - r) LayQ.insSt := by
  induction r generalizing p with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [TM.run] using LM_step_ret0_one n st0 zero one d T (by omega) hlt
    | succ j =>
      rw [show j + 1 + 1 = j + 2 by omega]
      rw [TM.run, LM_step_ret0_succ n st0 zero one d j T (by omega) hlt]
      have hpj : j + 2 ≤ p := by omega
      have h := ih (p := p - 1) (by omega) (by omega) (by omega)
      rw [h]
      have hidx : (p - 1) - (j + 1) = p - (j + 2) := by
        rw [Nat.sub_sub]; congr 1; omega
      rw [hidx]

lemma LM_step_insSt (a : Fin m) (T : List (Cell k m)) {p : ℕ}
    (hp : p < T.length) (hcell : T[p] = Cell.sy a) :
    (LM n st0 zero one d).step (Tg Cell.blank T p LayQ.insSt) =
      Tg Cell.blank (wr T p (Cell.st st0)) (p+1) (LayQ.sh (Cell.sy a) ((n-2)+2) LayQ.insSep) := by
  have hδ : (LM n st0 zero one d).δ LayQ.insSt T[p] =
      (LayQ.sh (Cell.sy a) ((n-2)+2) LayQ.insSep, Cell.st st0, Dir.right) := by
    rw [hcell]; simp [LM, layM, layDelta]
  have h := stepR (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d ne_insSt ne_insSt2) hδ
  rw [LM_blank] at h
  exact h

lemma LM_step_insSep (q : Fin k) (T : List (Cell k m)) {p : ℕ}
    (hp : p < T.length) (hcell : T[p] = Cell.st q) :
    (LM n st0 zero one d).step (Tg Cell.blank T p LayQ.insSep) =
      Tg Cell.blank (wr T p (Cell.st q)) (p+1) LayQ.sepGo := by
  have hδ : (LM n st0 zero one d).δ LayQ.insSep T[p] = (LayQ.sepGo, Cell.st q, Dir.right) := by
    rw [hcell]; simp [LM, layM, layDelta]
  have h := stepR (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d ne_insSep ne_insSep2) hδ
  rw [LM_blank] at h
  exact h

lemma LM_step_sepGo (a : Fin m) (T : List (Cell k m)) {p : ℕ}
    (hp : p < T.length) (hcell : T[p] = Cell.sy a) :
    (LM n st0 zero one d).step (Tg Cell.blank T p LayQ.sepGo) =
      Tg Cell.blank (wr T p Cell.sep) (p+1) (LayQ.sh (Cell.sy a) ((n-2)+3) (LayQ.go 2 0 n)) := by
  have hδ : (LM n st0 zero one d).δ LayQ.sepGo T[p] =
      (LayQ.sh (Cell.sy a) ((n-2)+3) (LayQ.go 2 0 n), Cell.sep, Dir.right) := by
    rw [hcell]; simp [LM, layM, layDelta]
  have h := stepR (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d ne_sepGo ne_sepGo2) hδ
  rw [LM_blank] at h
  exact h

lemma LM_step_mk (j nn : ℕ) (a : Fin m) (T : List (Cell k m)) {p : ℕ}
    (hp : p < T.length) (hcell : T[p] = Cell.sy a) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.mk j nn)) =
      Tg Cell.blank (wr T p (if j = 0 then Cell.sy one else Cell.sy zero)) (p+1)
        (LayQ.sh (Cell.sy a) (nn+j+2) (LayQ.go (2*j+4) (j+1) nn)) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.mk j nn) T[p] =
      (LayQ.sh (Cell.sy a) (nn+j+2) (LayQ.go (2*j+4) (j+1) nn),
        (if j = 0 then Cell.sy one else Cell.sy zero), Dir.right) := by
    rw [hcell]; simp [LM, layM, layDelta]
  have h := stepR (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d (ne_mk _ _) (ne_mk2 _ _)) hδ
  rw [LM_blank] at h
  exact h

lemma LM_step_go0_sy (j nn : ℕ) (a : Fin m) (T : List (Cell k m)) {p : ℕ}
    (hp : p < T.length) (hcell : T[p] = Cell.sy a) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.go 0 j nn)) =
      Tg Cell.blank T p (LayQ.mk j nn) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.go 0 j nn) T[p] = (LayQ.mk j nn, T[p], Dir.stay) := by
    rw [hcell]; simp [LM, layM, layDelta]
  have h := stepS (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d (ne_go _ _ _) (ne_go2 _ _ _)) hδ
  rw [LM_blank] at h
  rw [h, wr_self T hp]

lemma LM_step_go0_sep (j nn : ℕ) (T : List (Cell k m)) {p : ℕ}
    (hp0 : 0 < p) (hp : p < T.length) (hcell : T[p] = Cell.sep) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.go 0 j nn)) =
      Tg Cell.blank T (p-1) (LayQ.back (2*nn+1) LayQ.done) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.go 0 j nn) T[p] =
      (LayQ.back (2*nn+1) LayQ.done, T[p], Dir.left) := by
    rw [hcell]; simp [LM, layM, layDelta]
  have h := stepL (LM n st0 zero one d) T hp0 hp
    (ne_done_stuck n st0 zero one d (ne_go _ _ _) (ne_go2 _ _ _)) hδ
  rw [LM_blank] at h
  rw [h, wr_self T hp]

lemma LM_step_push (s : ℕ) (next : LayQ k m) (T : List (Cell k m)) (hT : T ≠ []) :
    (LM n st0 zero one d).step (Tg Cell.blank T T.length (LayQ.push s next)) =
      Tg Cell.blank (T ++ [Cell.sep]) (T.length - 1) (LayQ.back s next) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.push s next) Cell.blank =
      (LayQ.back s next, Cell.sep, Dir.left) := by
    simp [LM, layM, layDelta]
  have h := stepLend' (LM n st0 zero one d) T hT
    (ne_done_stuck n st0 zero one d (ne_push _ _) (ne_push2 _ _)) hδ
  rw [LM_blank] at h
  exact h

lemma LM_back_run (s : ℕ) (next : LayQ k m) (T : List (Cell k m)) {p : ℕ}
    (hp : s ≤ p) (hlt : p < T.length) :
    (LM n st0 zero one d).run (s+1) (Tg Cell.blank T p (LayQ.back s next)) =
      Tg Cell.blank T (p - s) next := by
  induction s generalizing p with
  | zero =>
    have hδ : (LM n st0 zero one d).δ (LayQ.back 0 next) T[p] = (next, T[p], Dir.stay) := by
      simp [LM, layM, layDelta]
    have h := stepS (LM n st0 zero one d) T hlt
      (ne_done_stuck n st0 zero one d (ne_back _ _) (ne_back2 _ _)) hδ
    rw [LM_blank] at h
    rw [show 0 + 1 = 1 by omega, TM.run, h, wr_self T hlt]
    rfl
  | succ k ih =>
    rw [TM.run]
    have hδ : (LM n st0 zero one d).δ (LayQ.back (k+1) next) T[p] =
        (LayQ.back k next, T[p], Dir.left) := by
      simp [LM, layM, layDelta]
    have h := stepL (LM n st0 zero one d) T (by omega) hlt
      (ne_done_stuck n st0 zero one d (ne_back _ _) (ne_back2 _ _)) hδ
    rw [LM_blank] at h
    rw [h, wr_self T hlt]
    have := ih (p := p - 1) (by omega) (by omega)
    rw [this]
    have hidx : (p - 1) - k = p - (k + 1) := by
      rw [Nat.sub_sub]; congr 1; omega
    rw [hidx]

/-! ### 3.4 搬格（`sh`） -/

lemma LM_step_sh_sy (c : Cell k m) (s : ℕ) (next : LayQ k m) (b : Fin m)
    (T : List (Cell k m)) {p : ℕ} (hp : p < T.length) (hcell : T[p] = Cell.sy b) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.sh c s next)) =
      Tg Cell.blank (wr T p c) (p+1) (LayQ.sh (Cell.sy b) s next) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.sh c s next) T[p] =
      (LayQ.sh (Cell.sy b) s next, c, Dir.right) := by
    rw [hcell]; simp [LM, layM, layDelta]
  have h := stepR (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d (ne_sh _ _ _) (ne_sh2 _ _ _)) hδ
  rw [LM_blank] at h
  exact h

lemma LM_step_sh_sep (c : Cell k m) (s : ℕ) (next : LayQ k m)
    (T : List (Cell k m)) {p : ℕ} (hp : p < T.length) (hcell : T[p] = Cell.sep) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.sh c s next)) =
      Tg Cell.blank (wr T p c) (p+1) (LayQ.push s next) := by
  have hδ : (LM n st0 zero one d).δ (LayQ.sh c s next) T[p] =
      (LayQ.push s next, c, Dir.right) := by
    rw [hcell]; simp [LM, layM, layDelta]
  have h := stepR (LM n st0 zero one d) T hp
    (ne_done_stuck n st0 zero one d (ne_sh _ _ _) (ne_sh2 _ _ _)) hδ
  rw [LM_blank] at h
  exact h

lemma LM_step_sh_sy' (c : Cell k m) (s : ℕ) (next : LayQ k m) (b : Fin m)
    (T : List (Cell k m)) {p : ℕ} (hp : p < T.length) (hcell : T[p] = Cell.sy b) :
    (LM n st0 zero one d).step (Tg Cell.blank T p (LayQ.sh c s next)) =
      Tg Cell.blank (wr T p c) (p+1) (LayQ.sh (Cell.sy b) s next) :=
  LM_step_sh_sy n st0 zero one d c s next b T hp hcell

lemma wr_append_left {Γ : Type} (P : List Γ) (x : Γ) (rest : List Γ) (c : Γ) :
    wr (P ++ x :: rest) P.length c = P ++ c :: rest := by
  unfold wr
  rw [List.take_left, ← List.drop_drop (i := 1) (j := P.length), List.drop_left]
  simp

/-- `sh` 把携带符号一路右搬：`P ++ U ++ [sep]` 的 `|U|` 格全 `sy` 时，
`|U|+1` 步后搬到 `sep`、写 `sep`、转 `push`。 -/
lemma LM_sh_run_list (P : List (Cell k m)) (c : Cell k m) (s : ℕ) (next : LayQ k m)
    (U : List (Cell k m)) (hU : ∀ x ∈ U, ∃ b : Fin m, x = Cell.sy b) :
    (LM n st0 zero one d).run (U.length + 1)
        (Tg Cell.blank (P ++ U ++ [Cell.sep]) P.length (LayQ.sh c s next)) =
      Tg Cell.blank (P ++ (c :: U)) (P.length + U.length + 1) (LayQ.push s next) := by
  induction U generalizing P c with
  | nil =>
    have hp : P.length < (P ++ [] ++ [Cell.sep]).length := by simp
    have hcell : (P ++ [] ++ [Cell.sep])[P.length] = Cell.sep := by simp
    have hstep := LM_step_sh_sep n st0 zero one d c s next (P ++ [] ++ [Cell.sep]) hp hcell
    rw [show [].length + 1 = 1 by simp, TM.run]
    rw [hstep]
    simp only [List.append_nil, List.length_nil, Nat.zero_add, Nat.add_zero]
    rw [wr_append_left P Cell.sep [] c]
    rfl
  | cons x U' ih =>
    obtain ⟨b, rfl⟩ := hU x (by simp)
    have hU' : ∀ y ∈ U', ∃ b : Fin m, y = Cell.sy b := fun y hy => hU y (by simp [hy])
    have hp : P.length < (P ++ Cell.sy b :: U' ++ [Cell.sep]).length := by simp
    have hcell : (P ++ Cell.sy b :: U' ++ [Cell.sep])[P.length] = Cell.sy b := by simp
    have hstep := LM_step_sh_sy n st0 zero one d c s next b
      (P ++ Cell.sy b :: U' ++ [Cell.sep]) hp hcell
    rw [show (Cell.sy b :: U').length + 1 = (U'.length + 1) + 1 by simp]
    rw [TM.run]
    rw [hstep]
    -- 目标：run (|U'|+1) (Tg (wr ...) (|P|+1) (sh (sy b) s next)) = ...
    have hwr : wr (P ++ Cell.sy b :: U' ++ [Cell.sep]) P.length c = P ++ c :: (U' ++ [Cell.sep]) := by
      rw [List.append_assoc, List.cons_append]
      exact wr_append_left P (Cell.sy b) (U' ++ [Cell.sep]) c
    rw [hwr]
    have h := ih (P := P ++ [c]) (c := Cell.sy b) hU'
    convert h using 2 <;> simp [List.append_assoc, List.singleton_append] <;> omega

lemma LM_step_done (T : List (Cell k m)) (p : ℕ) :
    (LM n st0 zero one d).step (Tg Cell.blank T p LayQ.done) = Tg Cell.blank T p LayQ.done := by
  have hh : (LM n st0 zero one d).halted (Tg Cell.blank T p LayQ.done) := by
    left; rfl
  unfold TM.step
  rw [if_pos hh]

end Machine

end PvsNP
