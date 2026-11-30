import PvsNP.UniversalEngineFrameFits

/-!
# L147 · 相 3b 的两条守卫（左/右）——无条件 `engineFrameGenFits_proof`

本文件只新增定理，不改任何已存在 `.lean`。

## 内容

对 `deltaEngineTM` 从
`⟨go1 0, l, some true, (bitsList w ⟨q,a,d0⟩).tail ++ Rp⟩` 出发、`7w` 步内的**窗口位置账**：

* `trace`（主引理，按相分段的位置不变量 `Inv`）：
  记 `B = bitsList w ⟨q,a,d0⟩`（长 `3w`），则每一步的配置都是
  `⟨st, Lr, B.getD p none, B.drop (p+1) ++ Rp⟩`，`|Lr| = p + |l|`，
  且 `(st, p)` 随相分段：
  `go1 i`（`i ≤ q+1`）/ `skip1 q`（`≤ w`）/ `go2 (i-w)`（`≤ w+a+1`）/
  `skip2 a`（`≤ 2w`）/ `back (4w+1-i)`（`≤ 4w+1`）/ `wr (i-4w-2)`（`≤ 7w`）。
  并且 `i ≤ 4w+1` 时左栈内容恰好是 `(B.take p).reverse ++ l`（`wr` 相会改写符号，
  故只保留长度；`back` 相需要内容来取回头符号）。
* `guard_left`：`i ≤ 7w`、左长回到 `|l|`（即 `p = 0`）⇒ 方向不是 `left`。
  （`δ = left` 只在 `back r` 且 `r ≠ 0`；那时 `p = r ≥ 1`。）
* `guard_right`：`i ≤ 7w` 右长等于帧长（即 `p = 3w-1`）**永不发生**（`p ≤ 3w-2`），故守卫为空真。
* `engineFrameGenFits_proof`：把两条守卫喂给 `engineFrameGenFits_of_guards`，
  得到**无条件**的 `EngineFrameGenFits`。

判据：零 `sorry` / 零 `admit` / 零 `native_decide` / 零假定理。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace UnivEngineGuards

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta

/-! ## §0 列表工具 -/

section ListTools
variable {α : Type}

theorem tail_eq_drop_one (B : List α) : B.tail = B.drop 1 := by
  cases B <;> rfl

theorem getD_eq_getElem' (B : List α) (d : α) {j : ℕ} (h : j < B.length) :
    B.getD j d = B[j]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- `(B.drop k ++ Rp).headD d = B.getD k d`（`k` 在 `B` 内）。 -/
theorem headD_drop_append {B Rp : List α} {d : α} {k : ℕ} (h : k < B.length) :
    (B.drop k ++ Rp).headD d = B.getD k d := by
  have hne : B.drop k ≠ [] := by
    intro hh
    have h0 : (B.drop k).length = 0 := by rw [hh]; rfl
    rw [List.length_drop] at h0
    omega
  rw [PvsNP.UnivEngineFrameFits.headD_append_ne _ _ _ hne, List.drop_eq_getElem_cons h,
    getD_eq_getElem' B d h]
  rfl

/-- `(B.drop k ++ Rp).tailD [] = B.drop (k+1) ++ Rp`（`k` 在 `B` 内）。 -/
theorem tailD_drop_append {B Rp : List α} {k : ℕ} (h : k < B.length) :
    (B.drop k ++ Rp).tailD [] = B.drop (k + 1) ++ Rp := by
  rw [List.drop_eq_getElem_cons h, List.cons_append]
  rfl

/-- `B.drop k = B.getD k d :: B.drop (k+1)`（`k` 在 `B` 内）。 -/
theorem drop_eq_cons_getD {B : List α} {d : α} {k : ℕ} (h : k < B.length) :
    B.drop k = B.getD k d :: B.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons h, getD_eq_getElem' B d h]

/-- `B.getD k d :: (B.drop (k+1) ++ Rp) = B.drop k ++ Rp`（`k` 在 `B` 内）。 -/
theorem cons_drop_append {B Rp : List α} {d : α} {k : ℕ} (h : k < B.length) :
    B.getD k d :: (B.drop (k + 1) ++ Rp) = B.drop k ++ Rp := by
  rw [← List.cons_append, drop_eq_cons_getD h]

/-- `(B.take (k+1)).reverse = B.getD k d :: (B.take k).reverse`。 -/
theorem take_succ_reverse {B : List α} {d : α} {k : ℕ} (h : k < B.length) :
    (B.take (k + 1)).reverse = B.getD k d :: (B.take k).reverse := by
  rw [List.take_succ, List.reverse_append, List.getElem?_eq_getElem h, getD_eq_getElem' B d h]
  simp

/-- `(B.take p).reverse = B.getD (p-1) d :: (B.take (p-1)).reverse`（`1 ≤ p ≤ |B|`）。 -/
theorem take_reverse_eq_cons {B : List α} {d : α} {p : ℕ} (hp : 1 ≤ p) (hpB : p ≤ B.length) :
    (B.take p).reverse = B.getD (p - 1) d :: (B.take (p - 1)).reverse := by
  conv_lhs => rw [show p = (p - 1) + 1 from by omega]
  exact take_succ_reverse (d := d) (by omega)

/-- `((B.take p).reverse ++ l).tailD [] = (B.take (p-1)).reverse ++ l`（`1 ≤ p ≤ |B|`）。 -/
theorem tailD_append_take_reverse {B l : List α} {d : α} {p : ℕ} (hp : 1 ≤ p) (hpB : p ≤ B.length) :
    ((B.take p).reverse ++ l).tailD [] = (B.take (p - 1)).reverse ++ l := by
  rw [take_reverse_eq_cons (d := d) hp hpB, List.cons_append]
  rfl

/-- `((B.take p).reverse ++ l).headD d = B.getD (p-1) d`（`1 ≤ p ≤ |B|`）。 -/
theorem headD_append_take_reverse {B l : List α} {d : α} {p : ℕ} (hp : 1 ≤ p) (hpB : p ≤ B.length) :
    ((B.take p).reverse ++ l).headD d = B.getD (p - 1) d := by
  have hne : (B.take p).reverse ≠ [] := by
    intro hh
    have h0 : ((B.take p).reverse).length = 0 := by rw [hh]; rfl
    rw [List.length_reverse, List.length_take, Nat.min_eq_left hpB] at h0
    omega
  rw [PvsNP.UnivEngineFrameFits.headD_append_ne _ _ _ hne,
    take_reverse_eq_cons (d := d) hp hpB]
  rfl

end ListTools

/-! ## §1 `B = bitsList w ⟨q,a,d0⟩` 的结构：六段定宽、按下标的符号（`getD` 版） -/

/-- 目标窗口（长 `3w`）。 -/
def Bof {k : ℕ} (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ) : List (Option Bool) :=
  bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)

theorem Bof_decomp {k : ℕ} (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ) :
    Bof w q a d0
      = List.replicate ((q:ℕ) + 1) (some true) ++ List.replicate (w - ((q:ℕ) + 1)) (some false)
        ++ List.replicate ((a:ℕ) + 1) (some true) ++ List.replicate (w - ((a:ℕ) + 1)) (some false)
        ++ List.replicate (d0 + 1) (some true) ++ List.replicate (w - (d0 + 1)) (some false) := by
  unfold Bof
  rw [bitsList_eq]
  simp only [padEnt, padU, List.map_append, List.map_replicate, List.append_assoc]

theorem Bof_len {k : ℕ} (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) :
    (Bof w q a d0).length = 3 * w := by
  unfold Bof
  rw [bitsList, List.length_map]
  exact padEnt_length w _ he

/-- `replicate` 前缀内的 `getD`。 -/
theorem getD_replicate_append_lt {α : Type} (x d : α) :
    ∀ (n : ℕ) (r : List α) (j : ℕ), j < n →
      ((List.replicate n x ++ r).getD j d) = x := by
  intro n
  induction n with
  | zero => intro r j hj; omega
  | succ n ih =>
    intro r j hj
    rw [List.replicate_succ, List.cons_append]
    match j with
    | 0 => rfl
    | k + 1 => exact ih r k (by omega)

/-- 跳过 `replicate` 前缀的 `getD`。 -/
theorem getD_replicate_append_ge {α : Type} (x d : α) :
    ∀ (n : ℕ) (r : List α) (j : ℕ),
      ((List.replicate n x ++ r).getD (n + j) d) = r.getD j d := by
  intro n
  induction n with
  | zero =>
    intro r j
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
  | succ n ih =>
    intro r j
    rw [List.replicate_succ, List.cons_append]
    rw [show n + 1 + j = (n + j) + 1 from by omega]
    exact ih r j

/-- 恰在 `replicate` 前缀之后的 `getD`。 -/
theorem getD_replicate_append_self {α : Type} (x d : α) (n : ℕ) (r : List α) :
    ((List.replicate n x ++ r).getD n d) = r.getD 0 d := by
  simpa using getD_replicate_append_ge x d n r 0

/-- 窗口第 `j` 格（`j ≤ q`）是 `true`（第一段）。 -/
theorem Bof_getD_q {k : ℕ} (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ) {j : ℕ}
    (hj : j ≤ (q:ℕ)) : (Bof w q a d0).getD j none = some true := by
  rw [Bof_decomp]
  simp only [List.append_assoc]
  exact getD_replicate_append_lt (some true) none ((q:ℕ) + 1) _ j (by omega)

/-- 窗口第 `j` 格（`q+1 ≤ j < w`）是 `false`（第一段尾部）。 -/
theorem Bof_getD_f1 {k : ℕ} (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ) {j : ℕ}
    (hq : (q:ℕ) + 2 < w) (h1 : (q:ℕ) + 1 ≤ j) (h2 : j < w) :
    (Bof w q a d0).getD j none = some false := by
  rw [Bof_decomp]
  simp only [List.append_assoc]
  rw [show j = ((q:ℕ) + 1) + (j - ((q:ℕ) + 1)) from by omega]
  rw [getD_replicate_append_ge (some true) none ((q:ℕ) + 1)]
  exact getD_replicate_append_lt (some false) none (w - ((q:ℕ) + 1)) _ (j - ((q:ℕ) + 1)) (by omega)

/-- 窗口第 `w` 格（第二段首）是 `true`。 -/
theorem Bof_getD_w {k : ℕ} (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (hq : (q:ℕ) + 2 < w) :
    (Bof w q a d0).getD w none = some true := by
  rw [Bof_decomp]
  simp only [List.append_assoc]
  conv_lhs => arg 2; rw [show w = ((q:ℕ) + 1) + (w - ((q:ℕ) + 1)) from by omega]
  rw [getD_replicate_append_ge (some true) none ((q:ℕ) + 1)]
  rw [getD_replicate_append_self (some false) none (w - ((q:ℕ) + 1))]
  exact getD_replicate_append_lt (some true) none ((a:ℕ) + 1) _ 0 (by omega)

/-- 窗口第 `j` 格（`w < j ≤ w+a`）是 `true`（第二段）。 -/
theorem Bof_getD_a {k : ℕ} (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ) {j : ℕ}
    (hq : (q:ℕ) + 2 < w) (h1 : w < j) (h2 : j ≤ w + (a:ℕ)) :
    (Bof w q a d0).getD j none = some true := by
  rw [Bof_decomp]
  simp only [List.append_assoc]
  rw [show j = ((q:ℕ) + 1) + (j - ((q:ℕ) + 1)) from by omega]
  rw [getD_replicate_append_ge (some true) none ((q:ℕ) + 1)]
  rw [show j - ((q:ℕ) + 1) = (w - ((q:ℕ) + 1)) + (j - w) from by omega]
  rw [getD_replicate_append_ge (some false) none (w - ((q:ℕ) + 1))]
  exact getD_replicate_append_lt (some true) none ((a:ℕ) + 1) _ (j - w) (by omega)

/-- 窗口第 `j` 格（`w+a+1 ≤ j < 2w`）是 `false`（第二段尾部）。 -/
theorem Bof_getD_f2 {k : ℕ} (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ) {j : ℕ}
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (h1 : w + ((a:ℕ) + 1) ≤ j) (h2 : j < 2 * w) :
    (Bof w q a d0).getD j none = some false := by
  rw [Bof_decomp]
  simp only [List.append_assoc]
  rw [show j = ((q:ℕ) + 1) + (j - ((q:ℕ) + 1)) from by omega]
  rw [getD_replicate_append_ge (some true) none ((q:ℕ) + 1)]
  rw [show j - ((q:ℕ) + 1) = (w - ((q:ℕ) + 1)) + (j - w) from by omega]
  rw [getD_replicate_append_ge (some false) none (w - ((q:ℕ) + 1))]
  rw [show j - w = ((a:ℕ) + 1) + (j - w - ((a:ℕ) + 1)) from by omega]
  rw [getD_replicate_append_ge (some true) none ((a:ℕ) + 1)]
  exact getD_replicate_append_lt (some false) none (w - ((a:ℕ) + 1)) _ (j - w - ((a:ℕ) + 1)) (by omega)

/-- 窗口第 `2w` 格（第三段首）是 `true`。 -/
theorem Bof_getD_2w {k : ℕ} (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w) (hd0 : d0 + 1 < w) :
    (Bof w q a d0).getD (2 * w) none = some true := by
  rw [Bof_decomp]
  simp only [List.append_assoc]
  conv_lhs => arg 2
  rw [show 2 * w = ((q:ℕ) + 1) + ((w - ((q:ℕ) + 1)) + (((a:ℕ) + 1) + (w - ((a:ℕ) + 1)))) from by omega]
  rw [getD_replicate_append_ge (some true) none ((q:ℕ) + 1)]
  rw [getD_replicate_append_ge (some false) none (w - ((q:ℕ) + 1))]
  rw [getD_replicate_append_ge (some true) none ((a:ℕ) + 1)]
  rw [getD_replicate_append_self (some false) none (w - ((a:ℕ) + 1))]
  exact getD_replicate_append_lt (some true) none (d0 + 1) _ 0 (by omega)

/-! ## §2 `run (n+1) = step (run n)` -/

theorem run_succ_step {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (M.step c)

/-! ## §3 轨迹不变量 -/

/-- 窗口位置不变量：`p` = 头左边（窗口内）的格数，`st` 随相分段。 -/
def Inv {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (l Rp : List (Option Bool)) (i : ℕ) : Prop :=
  ∃ (st : DSt k) (Lr : List (Option Bool)) (p : ℕ),
    (deltaEngineTM U w).run i ⟨DSt.go1 0, l, some true, (Bof w q a d0).tail ++ Rp⟩
      = ⟨st, Lr, (Bof w q a d0).getD p none, (Bof w q a d0).drop (p + 1) ++ Rp⟩
    ∧ Lr.length = p + l.length
    ∧ (i ≤ 4 * w + 1 → Lr = ((Bof w q a d0).take p).reverse ++ l)
    ∧ ((st = DSt.go1 i ∧ i ≤ (q:ℕ) + 1 ∧ p = i)
      ∨ (st = DSt.skip1 q ∧ (q:ℕ) + 1 < i ∧ i ≤ w ∧ p = i)
      ∨ (st = DSt.go2 q (i - w) ∧ w < i ∧ i ≤ w + ((a:ℕ) + 1) ∧ p = i)
      ∨ (st = DSt.skip2 q a ∧ w + ((a:ℕ) + 1) < i ∧ i ≤ 2 * w ∧ p = i)
      ∨ (st = DSt.back q a (4 * w + 1 - i) ∧ 2 * w < i ∧ i ≤ 4 * w + 1 ∧ p = 4 * w + 1 - i)
      ∨ (st = DSt.wr q a (i - (4 * w + 2)) ∧ 4 * w + 1 < i ∧ p = i - (4 * w + 2)))

/-! ## §4 主引理：`7w` 步内位置账 -/

theorem trace {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w) (hd0 : d0 + 1 < w)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent))
    (l Rp : List (Option Bool)) :
    ∀ i, i ≤ 7 * w → Inv U w q a d0 l Rp i := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨DSt.go1 0, l, 0, ?_, ?_, ?_, Or.inl ⟨rfl, by omega, rfl⟩⟩
    · rw [PvsNP.UnivEngineGuards.tail_eq_drop_one, Bof_getD_q w q a d0 (Nat.zero_le _)]
      rfl
    · omega
    · intro _
      rw [List.take_zero]
      rfl
  | succ n ih =>
    intro hn
    obtain ⟨st, Lr, p, hrun, hlen, hAtake, hdisj⟩ := ih (by omega)
    have hBlen : (Bof w q a d0).length = 3 * w := Bof_len w q a d0 he
    rcases hdisj with
      ⟨hst, hi1, hp⟩ | ⟨hst, hi1, hi2, hp⟩ | ⟨hst, hi1, hi2, hp⟩ |
      ⟨hst, hi1, hi2, hp⟩ | ⟨hst, hi1, hi2, hp⟩ | ⟨hst, hi1, hp⟩
    · -- go1 相
      subst hst; rw [hp] at hrun hlen hAtake
      rcases Nat.lt_or_ge n ((q:ℕ) + 1) with hlt | hge
      · -- n ≤ q：头 `true`，右移 → go1 (n+1)
        have hhd : (Bof w q a d0).getD n none = some true := Bof_getD_q w q a d0 (by omega)
        have hk : n + 1 < (Bof w q a d0).length := by omega
        refine ⟨DSt.go1 (n + 1), some true :: Lr, n + 1, ?_, ?_, ?_,
          Or.inl ⟨rfl, by omega, rfl⟩⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun, hhd]
          rw [step_go1_true U (by omega) Lr ((Bof w q a d0).drop (n + 1) ++ Rp)]
          rw [headD_drop_append (B := Bof w q a d0) (Rp := Rp) (d := none) (k := n + 1) hk,
            tailD_drop_append (B := Bof w q a d0) (Rp := Rp) (k := n + 1) hk]
        · rw [List.length_cons, hlen]; omega
        · intro _
          rw [hAtake (by omega),
            take_succ_reverse (B := Bof w q a d0) (d := none) (k := n) (by omega), hhd]
          simp only [List.cons_append]
      · -- n = q+1：头 `false`，右移 → skip1
        have hnq : n = (q:ℕ) + 1 := by omega
        have hhd : (Bof w q a d0).getD n none = some false := Bof_getD_f1 w q a d0 hq (by omega) (by omega)
        have hk : n + 1 < (Bof w q a d0).length := by omega
        refine ⟨DSt.skip1 q, some false :: Lr, n + 1, ?_, ?_, ?_,
          Or.inr (Or.inl ⟨rfl, by omega, by omega, rfl⟩)⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun, hhd]
          rw [show DSt.go1 n = DSt.go1 ((q:ℕ) + 1) from by rw [hnq]]
          rw [step_go1_false_q U q Lr ((Bof w q a d0).drop (n + 1) ++ Rp)]
          rw [headD_drop_append (B := Bof w q a d0) (Rp := Rp) (d := none) (k := n + 1) hk,
            tailD_drop_append (B := Bof w q a d0) (Rp := Rp) (k := n + 1) hk]
        · rw [List.length_cons, hlen]; omega
        · intro _
          rw [hAtake (by omega),
            take_succ_reverse (B := Bof w q a d0) (d := none) (k := n) (by omega), hhd]
          simp only [List.cons_append]
    · -- skip1 相
      subst hst; rw [hp] at hrun hlen hAtake
      rcases Nat.lt_or_ge n w with hlt | hge
      · -- n < w：头 `false`，右移 → skip1
        have hhd : (Bof w q a d0).getD n none = some false := Bof_getD_f1 w q a d0 hq (by omega) (by omega)
        have hk : n + 1 < (Bof w q a d0).length := by omega
        refine ⟨DSt.skip1 q, some false :: Lr, n + 1, ?_, ?_, ?_,
          Or.inr (Or.inl ⟨rfl, by omega, by omega, rfl⟩)⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun, hhd]
          rw [step_skip1_false U q Lr ((Bof w q a d0).drop (n + 1) ++ Rp)]
          rw [headD_drop_append (B := Bof w q a d0) (Rp := Rp) (d := none) (k := n + 1) hk,
            tailD_drop_append (B := Bof w q a d0) (Rp := Rp) (k := n + 1) hk]
        · rw [List.length_cons, hlen]; omega
        · intro _
          rw [hAtake (by omega),
            take_succ_reverse (B := Bof w q a d0) (d := none) (k := n) (by omega), hhd]
          simp only [List.cons_append]
      · -- n = w：头 `true`，右移 → go2 1
        have hnw : n = w := by omega
        have hhd : (Bof w q a d0).getD n none = some true := by
          rw [hnw]; exact Bof_getD_w w q a d0 hq
        have hk : n + 1 < (Bof w q a d0).length := by omega
        refine ⟨DSt.go2 q 1, some true :: Lr, n + 1, ?_, ?_, ?_,
          Or.inr (Or.inr (Or.inl ⟨by congr 1 <;> omega, by omega, by omega, rfl⟩))⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun, hhd]
          rw [step_skip1_true U q Lr ((Bof w q a d0).drop (n + 1) ++ Rp)]
          rw [headD_drop_append (B := Bof w q a d0) (Rp := Rp) (d := none) (k := n + 1) hk,
            tailD_drop_append (B := Bof w q a d0) (Rp := Rp) (k := n + 1) hk]
        · rw [List.length_cons, hlen]; omega
        · intro _
          rw [hAtake (by omega),
            take_succ_reverse (B := Bof w q a d0) (d := none) (k := n) (by omega), hhd]
          simp only [List.cons_append]
    · -- go2 相
      subst hst; rw [hp] at hrun hlen hAtake
      rcases Nat.lt_or_ge n (w + ((a:ℕ) + 1)) with hlt | hge
      · -- n ≤ w+a：头 `true`，右移 → go2 (c+1)
        have hhd : (Bof w q a d0).getD n none = some true := Bof_getD_a w q a d0 hq (by omega) (by omega)
        have hk : n + 1 < (Bof w q a d0).length := by omega
        refine ⟨DSt.go2 q (n - w + 1), some true :: Lr, n + 1, ?_, ?_, ?_,
          Or.inr (Or.inr (Or.inl ⟨by congr 1 <;> omega, by omega, by omega, rfl⟩))⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun, hhd]
          rw [step_go2_true U q (by omega) Lr ((Bof w q a d0).drop (n + 1) ++ Rp)]
          rw [headD_drop_append (B := Bof w q a d0) (Rp := Rp) (d := none) (k := n + 1) hk,
            tailD_drop_append (B := Bof w q a d0) (Rp := Rp) (k := n + 1) hk]
        · rw [List.length_cons, hlen]; omega
        · intro _
          rw [hAtake (by omega),
            take_succ_reverse (B := Bof w q a d0) (d := none) (k := n) (by omega), hhd]
          simp only [List.cons_append]
      · -- n = w+a+1：头 `false`，右移 → skip2
        have hn : n = w + ((a:ℕ) + 1) := by omega
        have hhd : (Bof w q a d0).getD n none = some false := by
          rw [hn]; exact Bof_getD_f2 w q a d0 hq ha (by omega) (by omega)
        have hk : n + 1 < (Bof w q a d0).length := by omega
        refine ⟨DSt.skip2 q a, some false :: Lr, n + 1, ?_, ?_, ?_,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, rfl⟩)))⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun, hhd]
          rw [step_go2_skip2 U q a (n - w) (by omega) (by omega) Lr ((Bof w q a d0).drop (n + 1) ++ Rp)]
          rw [headD_drop_append (B := Bof w q a d0) (Rp := Rp) (d := none) (k := n + 1) hk,
            tailD_drop_append (B := Bof w q a d0) (Rp := Rp) (k := n + 1) hk]
        · rw [List.length_cons, hlen]; omega
        · intro _
          rw [hAtake (by omega),
            take_succ_reverse (B := Bof w q a d0) (d := none) (k := n) (by omega), hhd]
          simp only [List.cons_append]
    · -- skip2 相
      subst hst; rw [hp] at hrun hlen hAtake
      rcases Nat.lt_or_ge n (2 * w) with hlt | hge
      · -- n < 2w：头 `false`，右移 → skip2
        have hhd : (Bof w q a d0).getD n none = some false := Bof_getD_f2 w q a d0 hq ha (by omega) (by omega)
        have hk : n + 1 < (Bof w q a d0).length := by omega
        refine ⟨DSt.skip2 q a, some false :: Lr, n + 1, ?_, ?_, ?_,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, rfl⟩)))⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun, hhd]
          rw [step_skip2_false U q a Lr ((Bof w q a d0).drop (n + 1) ++ Rp)]
          rw [headD_drop_append (B := Bof w q a d0) (Rp := Rp) (d := none) (k := n + 1) hk,
            tailD_drop_append (B := Bof w q a d0) (Rp := Rp) (k := n + 1) hk]
        · rw [List.length_cons, hlen]; omega
        · intro _
          rw [hAtake (by omega),
            take_succ_reverse (B := Bof w q a d0) (d := none) (k := n) (by omega), hhd]
          simp only [List.cons_append]
      · -- n = 2w：头 `true`，停 → back (2w)
        have hn : n = 2 * w := by omega
        have hhd : (Bof w q a d0).getD n none = some true := by
          rw [hn]; exact Bof_getD_2w w q a d0 hq ha hd0
        refine ⟨DSt.back q a (2 * w), Lr, n, ?_, ?_, ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by congr 1 <;> omega, by omega, by omega, by omega⟩))))⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun, hhd]
          rw [step_skip2_true U q a Lr ((Bof w q a d0).drop (n + 1) ++ Rp)]
        · omega
        · intro _
          exact hAtake (by omega)
    · -- back 相
      subst hst; rw [hp] at hrun hlen hAtake
      rcases Nat.lt_or_ge n (4 * w + 1) with hlt | hge
      · -- n < 4w+1：r ≠ 0，左移 → back (r-1)
        have hr : 4 * w + 1 - n ≠ 0 := by omega
        have hp1 : 1 ≤ 4 * w + 1 - n := by omega
        have hpB : 4 * w + 1 - n < (Bof w q a d0).length := by omega
        have hpB' : 4 * w + 1 - n - 1 < (Bof w q a d0).length := by omega
        have hAt : Lr = ((Bof w q a d0).take (4 * w + 1 - n)).reverse ++ l := hAtake (by omega)
        refine ⟨DSt.back q a (4 * w + 1 - n - 1), Lr.tailD [], 4 * w + 1 - n - 1, ?_, ?_, ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by congr 1 <;> omega, by omega, by omega, by omega⟩))))⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun]
          rw [step_back_pos U q a hr Lr ((Bof w q a d0).getD (4 * w + 1 - n) none)
            ((Bof w q a d0).drop (4 * w + 1 - n + 1) ++ Rp)]
          rw [show 4 * w + 1 - n - 1 + 1 = 4 * w + 1 - n from by omega]
          rw [cons_drop_append (B := Bof w q a d0) (Rp := Rp) (d := none) (k := 4 * w + 1 - n) hpB]
          rw [hAt, headD_append_take_reverse (B := Bof w q a d0) (l := l) (d := none) hp1 (by omega),
            tailD_append_take_reverse (B := Bof w q a d0) (l := l) (d := none) hp1 (by omega)]
        · rw [hAt, tailD_append_take_reverse (B := Bof w q a d0) (l := l) (d := none) hp1 (by omega),
            List.length_append, List.length_reverse, List.length_take, Nat.min_eq_left (by omega)]
        · intro _
          rw [hAt, tailD_append_take_reverse (B := Bof w q a d0) (l := l) (d := none) hp1 (by omega)]
      · -- n = 4w+1：r = 0，停 → wr 0
        have hn : n = 4 * w + 1 := by omega
        have hp0 : 4 * w + 1 - n = 0 := by omega
        refine ⟨DSt.wr q a 0, Lr, 0, ?_, ?_, ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by congr 1 <;> omega, by omega, by omega⟩))))⟩
        · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun, hp0]
          rw [step_back_zero U q a Lr ((Bof w q a d0).getD 0 none) ((Bof w q a d0).drop (0 + 1) ++ Rp)]
        · omega
        · intro h; omega
    · -- wr 相
      subst hst; rw [hp] at hrun hlen hAtake
      have ht : n - (4 * w + 2) ≠ 3 * w := by omega
      have hpB : n - (4 * w + 2) + 1 < (Bof w q a d0).length := by omega
      refine ⟨DSt.wr q a (n - (4 * w + 2) + 1), some (bitAt U w q a (n - (4 * w + 2))) :: Lr,
        n - (4 * w + 2) + 1, ?_, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by congr 1 <;> omega, by omega, by omega⟩))))⟩
      · rw [PvsNP.UnivEngineGuards.run_succ_step, hrun]
        rw [step_wr_go U q a ht Lr ((Bof w q a d0).getD (n - (4 * w + 2)) none)
          ((Bof w q a d0).drop (n - (4 * w + 2) + 1) ++ Rp)]
        rw [headD_drop_append (B := Bof w q a d0) (Rp := Rp) (d := none) (k := n - (4 * w + 2) + 1) hpB,
          tailD_drop_append (B := Bof w q a d0) (Rp := Rp) (k := n - (4 * w + 2) + 1) hpB]
      · rw [List.length_cons, hlen]; omega
      · intro h; omega

/-! ## §5 两条守卫 -/

/-- **左守卫**：`7w` 步内，若左栈长度回到帧长（窗口左端 `p = 0`），则方向不是 `left`。 -/
theorem guard_left {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w) (hd0 : d0 + 1 < w)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent))
    (l Rp : List (Option Bool)) (i : ℕ) (hi : i ≤ 7 * w)
    (hleft : ((deltaEngineTM U w).run i
      ⟨DSt.go1 0, l, some true, (Bof w q a d0).tail ++ Rp⟩).left.length = l.length) :
    ((deltaEngineTM U w).δ
      ((deltaEngineTM U w).run i
        ⟨DSt.go1 0, l, some true, (Bof w q a d0).tail ++ Rp⟩).state
      ((deltaEngineTM U w).run i
        ⟨DSt.go1 0, l, some true, (Bof w q a d0).tail ++ Rp⟩).head).2.2 ≠ Dir.left := by
  obtain ⟨st, Lr, p, hrun, hlen, hAtake, hdisj⟩ := trace U w q a d0 hq ha hd0 he l Rp i hi
  have hp0 : p = 0 := by
    have h1 : Lr.length = l.length := by rw [← hleft, hrun]
    omega
  rw [hrun]
  rcases hdisj with
    ⟨hst, hi1, hp⟩ | ⟨hst, hi1, hi2, hp⟩ | ⟨hst, hi1, hi2, hp⟩ |
    ⟨hst, hi1, hi2, hp⟩ | ⟨hst, hi1, hi2, hp⟩ | ⟨hst, hi1, hp⟩
  · -- go1 i，p = i = 0 → i = 0，δ = right
    have hi0 : i = 0 := by omega
    subst hst
    rw [hi0, hp0]
    rw [show (Bof w q a d0).getD 0 none = some true from Bof_getD_q w q a d0 (Nat.zero_le _)]
    rw [delta_go1_true (U := U) (c := 0) (by omega)]
    simp
  · exact absurd hp0 (by omega)
  · exact absurd hp0 (by omega)
  · exact absurd hp0 (by omega)
  · -- back r，p = r = 0 → δ = stay
    have hz : 4 * w + 1 - i = 0 := by omega
    subst hst
    rw [hz, hp0]
    rw [delta_back_zero U q a ((Bof w q a d0).getD 0 none)]
    simp
  · -- wr t，p = t = 0 → δ = right
    have hz : i - (4 * w + 2) = 0 := by omega
    subst hst
    rw [hz, hp0]
    rw [delta_wr_go (U := U) (q := q) (a := a) (t := 0) (by omega) _]
    simp

/-- **右守卫**：`7w` 步内，右栈长度永不等于帧长（窗口右端 `p = 3w-1` 不可达，`p ≤ 3w-2`）。 -/
theorem guard_right {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w) (hd0 : d0 + 1 < w)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent))
    (l Rp : List (Option Bool)) (i : ℕ) (hi : i ≤ 7 * w)
    (hright : ((deltaEngineTM U w).run i
      ⟨DSt.go1 0, l, some true, (Bof w q a d0).tail ++ Rp⟩).right.length = Rp.length) :
    ((deltaEngineTM U w).δ
      ((deltaEngineTM U w).run i
        ⟨DSt.go1 0, l, some true, (Bof w q a d0).tail ++ Rp⟩).state
      ((deltaEngineTM U w).run i
        ⟨DSt.go1 0, l, some true, (Bof w q a d0).tail ++ Rp⟩).head).2.2 ≠ Dir.right := by
  obtain ⟨st, Lr, p, hrun, hlen, hAtake, hdisj⟩ := trace U w q a d0 hq ha hd0 he l Rp i hi
  have hBlen : (Bof w q a d0).length = 3 * w := Bof_len w q a d0 he
  -- 右长 = (3w-(p+1)) + |Rp|，故 p = 3w-1
  have hplen : 3 * w - (p + 1) = 0 := by
    have h1 : ((Bof w q a d0).drop (p + 1) ++ Rp).length = Rp.length := by
      rw [← hright, hrun]
    rw [List.length_append, List.length_drop, hBlen] at h1
    omega
  rcases hdisj with
    ⟨hst, hi1, hp⟩ | ⟨hst, hi1, hi2, hp⟩ | ⟨hst, hi1, hi2, hp⟩ |
    ⟨hst, hi1, hi2, hp⟩ | ⟨hst, hi1, hi2, hp⟩ | ⟨hst, hi1, hp⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-! ## §6 无条件 `EngineFrameGenFits` -/

/-- **无条件**版：无需守卫假设，直接给出 `EngineFrameGenFits`。 -/
theorem engineFrameGenFits_proof {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) (q : Fin k)
    (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w) :
    PvsNP.UnivEngineFrameFits.EngineFrameGenFits k w U q a d0 := by
  have hd0 : d0 + 1 < w := PvsNP.UnivEngineFrameFits.entFits_d0_lt he
  refine PvsNP.UnivEngineFrameFits.engineFrameGenFits_of_guards U q a d0 he he' hq ha ?_ ?_
  · intro L g rest i hi hL
    exact guard_left U w q a d0 hq ha hd0 he (L.map dec6) ((g :: rest).map dec6) i hi
      (by rw [List.length_map]; exact hL)
  · intro L g rest i hi hR
    exact guard_right U w q a d0 hq ha hd0 he (L.map dec6) ((g :: rest).map dec6) i hi
      (by rw [List.length_map]; exact hR)

end UnivEngineGuards
end PvsNP

#print axioms PvsNP.UnivEngineGuards.trace
#print axioms PvsNP.UnivEngineGuards.guard_left
#print axioms PvsNP.UnivEngineGuards.guard_right
#print axioms PvsNP.UnivEngineGuards.engineFrameGenFits_proof
