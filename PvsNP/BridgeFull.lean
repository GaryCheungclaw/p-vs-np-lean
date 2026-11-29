import PvsNP.StepBridge

/-!
# E4 · `bridge` 本体：五段串成一台机

`NOTES_E3_BRIDGE.md` §3 的五段接法（本文件按它的物理位置逐格接）：
`rightBy (W+1)` ▸ `fillW` 写镜像格 ▸ `rightBy (W·|A|+W)` ▸ `rightBy W` ▸
`fillW` 写新格 ▸ 小写入器（`fillW (k'+3) (s :: o^(k'+1) :: z)`）▸ `leftBy` 回锚点。

入口 = `oneStepOut` 的带子（逐字），出口 = 下一趟 `oneStepIn` 的带子（逐字，`NOTES_E1_SIMLOOP.md` §4 的口径
`q' = m`、`m' = 新镜像格值`、`A' = A ++ [(a,false)]`、`a' = k`、`v' = k'`）。

**卡点（垫片算术）**：尾部残留段长度变了（`o^(k+1)` → `o^(k'+1)`），新格 `W` 格又写在残留段前面，
所以必须 `R6 = J ++ R6'` 且 `|J| + k = W + k'` —— 这是显式前提 `hJ`（来源：`PolyLayout` 没有对应引理，
布局的补齐段只是段长账，不是带形；这里按 E3 §3.4 写成参数，注明是垫片算术）。

判据：零 sorry、零 admit、公理只 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace BridgeFull

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepBridge
open PvsNP.StepB (oneStep oneStepIn oneStepOut oneStepSteps Qone oneStep_run oneStep_run_state)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2000

/-! ## 1. 列表手术小引理 -/

theorem take_cons_at (A : List ΓL) (b : ΓL) (r : List ΓL) :
    (A ++ b :: r).take (A.length + 1) = A ++ [b] := by
  induction A with
  | nil => simp
  | cons x A ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show A.length + 1 + 1 = (A.length + 1) + 1 from rfl, List.take_succ_cons, ih]

theorem drop_cons_at (A : List ΓL) (b : ΓL) (r : List ΓL) :
    (A ++ b :: r).drop (A.length + 1) = r := by
  induction A with
  | nil => simp
  | cons x A ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show A.length + 1 + 1 = (A.length + 1) + 1 from rfl, List.drop_succ_cons, ih]

theorem getD_app_cons0 (A : List ΓL) (b : ΓL) (r : List ΓL) :
    (A ++ b :: r).getD A.length z = b := by
  induction A with
  | nil => simp
  | cons x A ih =>
    simp only [List.length_cons, List.cons_append]
    rw [List.getD_cons_succ, ih]

theorem getD_app_self (X Y : List ΓL) (n : ℕ) : (X ++ Y).getD (X.length + n) z = Y.getD n z := by
  induction X generalizing n with
  | nil => simp
  | cons x X ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show X.length + 1 + n = (X.length + n) + 1 from by omega, List.getD_cons_succ, ih]

theorem take_app_app (A B r : List ΓL) :
    (A ++ B ++ r).take (A.length + B.length) = A ++ B := by
  rw [List.take_append_of_le_length (by rw [List.length_append]),
    List.take_of_length_le (by rw [List.length_append])]

theorem drop_app_app (A B r : List ΓL) :
    (A ++ B ++ r).drop (A.length + B.length) = r := by
  rw [List.drop_append_of_le_length (by rw [List.length_append]),
    List.drop_eq_nil_of_le (by rw [List.length_append]), List.nil_append]

theorem drop_app_append_self (X Y : List ΓL) : (X ++ Y).drop X.length = Y := by
  rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

theorem take_getD_drop (l : List ΓL) (n : ℕ) (hn : n < l.length) :
    l.take n ++ l.getD n z :: l.drop (n + 1) = l := by
  induction l generalizing n with
  | nil => simp at hn
  | cons x l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.getD_cons_succ, List.cons_append]
      rw [ih n (by simpa using hn)]

theorem encCellW_ne_nil (W v : ℕ) : encCellW W v ≠ [] := by
  simp [encCellW, List.replicate]

theorem encCellW_tail_cons (W v : ℕ) : encCellW W v = o :: (encCellW W v).tail := by
  have h : encCellW W v = o :: (List.replicate v o ++ (z :: List.replicate (W - (v + 2)) w)) := by
    simp only [encCellW, List.replicate_succ, List.cons_append]
  rw [h]
  congr 1

theorem encHeadW_tail_cons (W v : ℕ) : encHeadW W v = o :: (encHeadW W v).tail := by
  have h : encHeadW W v = o :: (List.replicate v o ++ (x :: List.replicate (W - (v + 2)) w)) := by
    simp only [encHeadW, List.replicate_succ, List.cons_append]
  rw [h]
  congr 1

theorem encCellW_cons_app (W v : ℕ) (r : List ΓL) :
    encCellW W v ++ r = o :: ((encCellW W v).tail ++ r) := by
  conv_lhs => rw [encCellW_tail_cons W v]
  rw [List.cons_append]

theorem encHeadW_cons_app (W v : ℕ) (r : List ΓL) :
    encHeadW W v ++ r = o :: ((encHeadW W v).tail ++ r) := by
  conv_lhs => rw [encHeadW_tail_cons W v]
  rw [List.cons_append]

/-- 格区串 + 一格，开头都是 `o`（`bridge` B 段「写完镜像格之后头落在哪儿」用）。 -/
theorem cells_cell_head (W a : ℕ) (A : List (ℕ × Bool)) (r : List ΓL) :
    ∃ t, encCellsW W A ++ (encCellW W a ++ r) = o :: t := by
  cases A with
  | nil =>
    exact ⟨(encCellW W a).tail ++ r, by
      simp [encCellsW, encCellW_cons_app]⟩
  | cons p A' =>
    obtain ⟨v, h⟩ := p
    cases h with
    | false =>
      exact ⟨(encCellW W v).tail ++ (encCellsW W A' ++ (encCellW W a ++ r)), by
        simp [encCellsW, encCellW_cons_app]⟩
    | true =>
      exact ⟨(encHeadW W v).tail ++ (encCellsW W A' ++ (encCellW W a ++ r)), by
        simp [encCellsW, encHeadW_cons_app]⟩

/-! ## 2. 三台机件的「块」版 run 引理

`rightBy` / `fillW` / `leftBy` 的 run 引理换成「跨过一整块 `pre`」的说法，
`bridge` 每一段都正好是「跨一块 / 写一块」，这样不用在每段里重算 `take`/`drop`。 -/

theorem rightBy_run_block (K : ℕ) (pre : List ΓL) (rest : List ΓL) (q : Fin (K + 2))
    (a b : ΓL) (L_A : List ΓL) (hq : q.val + (pre.length + 1) ≤ K) :
    (rightBy K).run (pre.length + 1) ⟨q, L_A, a, pre ++ (b :: rest)⟩
      = ⟨⟨q.val + (pre.length + 1), by omega⟩, (a :: pre).reverse ++ L_A, b, rest⟩ := by
  induction pre generalizing q a b L_A with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.nil_append]
    rw [run_one, rightBy_step K q (by simpa using hq) L_A a b rest]
    simp
  | cons y pre ih =>
    simp only [List.length_cons, List.cons_append] at hq ⊢
    have hq' : q.val + (pre.length + 1 + 1) ≤ K := hq
    have hq1 : q.val + 1 ≤ K := by omega
    have hstep1 : (rightBy K).run (pre.length + 1 + 1) ⟨q, L_A, a, y :: (pre ++ (b :: rest))⟩
        = (rightBy K).run (pre.length + 1)
            ((rightBy K).step ⟨q, L_A, a, y :: (pre ++ (b :: rest))⟩) :=
      run_succ_eq (rightBy K) (pre.length + 1) _
    rw [hstep1, rightBy_step K q hq1 L_A a y (pre ++ (b :: rest))]
    rw [ih (q := ⟨q.val + 1, by omega⟩) (a := y) (b := b) (L_A := a :: L_A) (by
      show q.val + 1 + (pre.length + 1) ≤ K; omega)]
    simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.nil_append]
    refine cfg_mk_eq ?_ ?_ rfl rfl
    · exact Fin.ext (by simp only [Fin.val_mk]; omega)
    · simp

theorem rightBy_run_block0 (K : ℕ) (i : ℕ) (pre : List ΓL) (rest : List ΓL)
    (a b : ΓL) (L_A : List ΓL) (hi : pre.length + 1 = i) (hq : i ≤ K) :
    (rightBy K).run i ⟨(0 : Fin (K + 2)), L_A, a, pre ++ (b :: rest)⟩
      = ⟨⟨i, by omega⟩, (a :: pre).reverse ++ L_A, b, rest⟩ := by
  subst i
  rw [rightBy_run_block K pre rest 0 a b L_A (by simpa using hq)]
  congr 1
  exact Fin.ext (by simp)

theorem fillW_run_block0 (W : ℕ) (hW : 0 < W) (c : List ΓL) (hc : c.length = W)
    (pre : List ΓL) (hpre : pre.length + 1 = W) (b : ΓL) (rest : List ΓL) (L_A : List ΓL)
    (a : ΓL) :
    (fillW W c).run W ⟨(0 : Fin (W + 2)), L_A, a, pre ++ (b :: rest)⟩
      = ⟨⟨W, by omega⟩, c.reverse ++ L_A, b, rest⟩ :=
  fillW_run W hW c hc pre hpre L_A a b rest

theorem leftBy_not_halted (K : ℕ) (q : Fin (K + 2)) (hq : (q : ℕ) < K)
    (L : List ΓL) (a : ΓL) (R : List ΓL) : ¬ (leftBy K).halted ⟨q, L, a, R⟩ := by
  intro h
  simp only [TM.halted, leftBy] at h
  rcases h with h | h
  · have h2 := congrArg Fin.val h; simp only at h2; omega
  · have h2 := congrArg Fin.val h; simp only at h2; omega

theorem leftBy_delta (K : ℕ) (q : Fin (K + 2)) (hq : (q : ℕ) < K) (a : ΓL) :
    (leftBy K).δ q a = (⟨q.val + 1, by omega⟩, a, Dir.left) := by
  simp only [leftBy, dif_pos hq]

theorem leftBy_step (K : ℕ) (q : Fin (K + 2)) (hq : (q : ℕ) < K)
    (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (leftBy K).step ⟨q, b :: L, a, R⟩ = ⟨⟨q.val + 1, by omega⟩, L, b, a :: R⟩ := by
  simp only [TM.step, if_neg (leftBy_not_halted K q hq (b :: L) a R), leftBy_delta K q hq a,
    TM.move]

theorem leftBy_run_succ (K : ℕ) (i : ℕ) (q : Fin (K + 2)) (Lg : List ΓL) (a : ΓL)
    (R : List ΓL) (hq : q.val + (i + 1) ≤ K) (hL : i + 1 ≤ Lg.length) :
    (leftBy K).run (i + 1) ⟨q, Lg, a, R⟩
      = ⟨⟨q.val + (i + 1), by omega⟩, Lg.drop (i + 1), Lg.getD i z,
          (Lg.take i).reverse ++ (a :: R)⟩ := by
  induction i generalizing q Lg a R with
  | zero =>
    cases Lg with
    | nil => simp at hL
    | cons b l' =>
      have h1 : (leftBy K).run (0 + 1) ⟨q, b :: l', a, R⟩
          = (leftBy K).step ⟨q, b :: l', a, R⟩ := run_one (leftBy K) _
      rw [h1, leftBy_step K q (by omega) l' a b R]
      simp
  | succ i ih =>
    cases Lg with
    | nil => simp at hL
    | cons b l' =>
      simp only [List.length_cons] at hL ⊢
      have hll : i + 1 ≤ l'.length := by omega
      have hstep : (leftBy K).step ⟨q, b :: l', a, R⟩
          = ⟨⟨q.val + 1, by omega⟩, l', b, a :: R⟩ := leftBy_step K q (by omega) l' a b R
      have hrun : (leftBy K).run (i + 1 + 1) ⟨q, b :: l', a, R⟩
          = (leftBy K).run (i + 1) ⟨⟨q.val + 1, by omega⟩, l', b, a :: R⟩ := by
        rw [show i + 1 + 1 = (i + 1) + 1 from rfl, run_succ_eq, hstep]
      rw [hrun, ih (q := ⟨q.val + 1, by omega⟩) (Lg := l') (a := b) (R := a :: R)
        (by show q.val + 1 + (i + 1) ≤ K; omega) hll]
      refine cfg_mk_eq ?_ ?_ ?_ ?_
      · exact Fin.ext (by simp only [Fin.val_mk]; omega)
      · simp only [Fin.val_mk, List.drop_succ_cons]
      · simp only [Fin.val_mk, List.getD_cons_succ]
      · simp only [Fin.val_mk, List.take_succ_cons, List.reverse_cons, List.cons_append,
          List.append_assoc, List.singleton_append, List.nil_append]

/-- **`leftBy` 块版**：左文 = `X'.reverse ++ (x :: Y)` 时，左走 `|X'|+1` 步回到 `x`，
左文正好剥到 `Y`，右文原样接回 `X'`。 -/
theorem leftBy_run_block (K : ℕ) (q : Fin (K + 2)) (x : ΓL) (X' Y : List ΓL) (a : ΓL)
    (R : List ΓL) (hq : q.val + (X'.length + 1) ≤ K) :
    (leftBy K).run (X'.length + 1) ⟨q, X'.reverse ++ (x :: Y), a, R⟩
      = ⟨⟨q.val + (X'.length + 1), by omega⟩, Y, x, X' ++ (a :: R)⟩ := by
  rw [leftBy_run_succ K X'.length q (X'.reverse ++ (x :: Y)) a R hq (by simp)]
  have hdrop : (X'.reverse ++ (x :: Y)).drop (X'.length + 1) = Y := by
    rw [show X'.length + 1 = X'.reverse.length + 1 from by rw [List.length_reverse], drop_cons_at]
  have hgetD : (X'.reverse ++ (x :: Y)).getD X'.length z = x := by
    rw [← List.length_reverse (as := X'), getD_app_cons0]
  have htake : (X'.reverse ++ (x :: Y)).take X'.length = X'.reverse := by
    rw [← List.length_reverse (as := X'), List.take_append_of_le_length (Nat.le_refl _),
      List.take_of_length_le (Nat.le_refl _)]
  rw [hdrop, hgetD, htake, List.reverse_reverse]



theorem leftBy_run_block0 (K : ℕ) (i : ℕ) (x : ΓL) (X' Y : List ΓL) (a : ΓL)
    (R : List ΓL) (hi : X'.length + 1 = i) (hq : i ≤ K) :
    (leftBy K).run i ⟨(0 : Fin (K + 2)), X'.reverse ++ (x :: Y), a, R⟩
      = ⟨⟨i, by omega⟩, Y, x, X' ++ (a :: R)⟩ := by
  subst i
  rw [leftBy_run_block K 0 x X' Y a R (by simpa using hq)]
  congr 1
  exact Fin.ext (by simp)

/-! ## 3. 带子形状（物理序）与机器 -/

/-- 尾部一元残留段 `s :: o^(k+1) :: z`。 -/
def tSeg (k : ℕ) : List ΓL := s :: (List.replicate (k + 1) o ++ [z])

/-- 桥入口右文（= `oneStepOut` 的右文，块形状）。 -/
def brInRight (W mb kb a : ℕ) (A : List (ℕ × Bool)) (J : List ΓL) (y : ΓL)
    (R6s : List ΓL) : List ΓL :=
  ((encCellW W mb).tail ++ [s]) ++ (o :: ((encCellW W mb).tail ++ (encCellsW W A ++
    (encCellW W a ++ (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))))))

/-- 桥出口右文（= 下一趟 `oneStepIn` 的右文；口径 `q'=mb, m'=mn, a'=kb, v'=kn`）。 -/
def brOutRight (W mb mn kb kn a : ℕ) (A : List (ℕ × Bool)) (y : ΓL)
    (R6s : List ΓL) : List ΓL :=
  (encCellW W mb).tail ++ (s :: (encCellW W mn ++ (encCellsW W A ++ (encCellW W a ++
    (encHeadW W kb ++ (encCellW W kn ++ (tSeg kn ++ (y :: R6s))))))))

/-- 回锚点要走的距离（= 前面五段的总步数）。 -/
def backLen (W nA kn : ℕ) : ℕ := W * nA + 5 * W + kn + 4

/-- 桥的总步数（逐段和 + 5 次 `seq` 交接）。 -/
def bridgeSteps (W nA kn : ℕ) : ℕ :=
  (W + 1) + 1 + (W + 1 + ((W * nA + W) + 1 + (W + 1 + (W + 1 + ((kn + 3) + 1 +
    backLen W nA kn)))))

abbrev Qbr (W kn nA : ℕ) : Type :=
  Fin (W + 1 + 2) ⊕ (Fin (W + 2) ⊕ (Fin (W * nA + W + 2) ⊕ (Fin (W + 2) ⊕
    (Fin (W + 2) ⊕ (Fin (kn + 3 + 2) ⊕ Fin (backLen W nA kn + 2))))))

/-- `bridge`：`rightBy (W+1)` ▸ 写镜像格 ▸ `rightBy (W·|A|+W)` ▸ `rightBy W` ▸
写新格 ▸ 小写入器 ▸ 回锚点。 -/
def bridgeTM (W mb mn kb kn nA : ℕ) : TM (Qbr W kn nA) ΓL :=
  (rightBy (W + 1)).seq ((fillW W (encCellW W mn)).seq ((rightBy (W * nA + W)).seq
    ((rightBy W).seq ((fillW W (encCellW W kn)).seq
      ((fillW (kn + 3) (tSeg kn)).seq (leftBy (backLen W nA kn)))))))

/-! ## 4. 六段（A..F）的整趟引理 -/

theorem cells_cell_cons (W a : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W A ++ encCellW W a = o :: (encCellsW W A ++ encCellW W a).tail := by
  obtain ⟨t, ht⟩ := cells_cell_head W a A []
  rw [List.append_nil] at ht
  rw [ht]
  rfl

theorem headW_tail_length (W kb : ℕ) (hkb : kb + 2 ≤ W) :
    (encHeadW W kb).tail.length + 1 = W := by
  have h1 : encHeadW W kb = o :: (encHeadW W kb).tail := encHeadW_tail_cons W kb
  have h2 : (encHeadW W kb).length = W := encHeadW_length W kb hkb
  rw [h1, List.length_cons] at h2
  omega

/-- **A**：跳过状态格 + `s`，落在镜像格头。 -/
theorem stageA (W mb kb a : ℕ) (A : List (ℕ × Bool)) (J : List ΓL) (y : ΓL)
    (R6s : List ΓL) (L : List ΓL) (hmb : mb + 2 ≤ W) :
    (rightBy (W + 1)).run (W + 1)
        ⟨(0 : Fin (W + 1 + 2)), s :: L, o, brInRight W mb kb a A J y R6s⟩
      = ⟨⟨W + 1, by omega⟩, ((encCellW W mb) ++ [s]).reverse ++ (s :: L), o,
          (encCellW W mb).tail ++ (encCellsW W A ++ (encCellW W a ++ (encHeadW W kb ++
            (tSeg kb ++ (J ++ (y :: R6s))))))⟩ := by
  have hlen : ((encCellW W mb).tail ++ [s]).length + 1 = W + 1 := by
    rw [List.length_append, List.length_singleton]
    have := encCellW_tail_length W mb hmb
    omega
  rw [show brInRight W mb kb a A J y R6s
      = ((encCellW W mb).tail ++ [s]) ++ (o :: ((encCellW W mb).tail ++ (encCellsW W A ++
          (encCellW W a ++ (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s)))))))) from rfl,
    rightBy_run_block0 (i := W + 1) (pre := (encCellW W mb).tail ++ [s])
      (rest := (encCellW W mb).tail ++ (encCellsW W A ++ (encCellW W a ++ (encHeadW W kb ++
        (tSeg kb ++ (J ++ (y :: R6s))))))) (a := o) (b := o) (L_A := s :: L)
      (hi := hlen) (hq := by omega)]
  refine cfg_mk_eq rfl ?_ rfl rfl
  rw [← List.cons_append, ← encCellW_tail_cons W mb]

/-- **B**：把镜像格原位写成 `encCellW W mn`。 -/
theorem stageB (W mb mn : ℕ) (hmb : mb + 2 ≤ W) (hmn : mn + 2 ≤ W)
    (L_A t : List ΓL) :
    (fillW W (encCellW W mn)).run W
        ⟨(0 : Fin (W + 2)), L_A, o, (encCellW W mb).tail ++ (o :: t)⟩
      = ⟨⟨W, by omega⟩, (encCellW W mn).reverse ++ L_A, o, t⟩ :=
  fillW_run_block0 W (by omega) _ (encCellW_length W mn hmn) _
    (encCellW_tail_length W mb hmb) o t L_A o

/-- **C**：跳过 `A` 的格与 `(a,false)` 格，落在头格 `(k,true)` 的第一格符号上。 -/
theorem stageC (W nA a : ℕ) (A : List (ℕ × Bool)) (b : ΓL) (rest : List ΓL)
    (L_C : List ΓL) (ha : a + 2 ≤ W) (hA : ∀ p ∈ A, p.1 + 2 ≤ W) (hAn : A.length = nA) :
    (rightBy (W * nA + W)).run (W * nA + W)
        ⟨(0 : Fin (W * nA + W + 2)), L_C, o,
          (encCellsW W A ++ encCellW W a).tail ++ (b :: rest)⟩
      = ⟨⟨W * nA + W, by omega⟩, (encCellsW W A ++ encCellW W a).reverse ++ L_C, b, rest⟩ := by
  have hlen : (encCellsW W A ++ encCellW W a).length = W * nA + W := by
    rw [List.length_append, encCellsW_length W A hA, encCellW_length W a ha, hAn]
  have hpre : (encCellsW W A ++ encCellW W a).tail.length + 1 = W * nA + W := by
    rw [List.length_tail]
    omega
  rw [rightBy_run_block0 (i := W * nA + W) (pre := (encCellsW W A ++ encCellW W a).tail)
    (rest := rest) (a := o) (b := b) (L_A := L_C) (hi := hpre) (hq := by omega)]
  refine cfg_mk_eq rfl ?_ rfl rfl
  rw [← cells_cell_cons]

/-- **D**：跳过 `(k,true)` 这一格，落在尾部残留段的 `s` 上。 -/
theorem stageD (W kb : ℕ) (hkb : kb + 2 ≤ W) (J : List ΓL) (y : ΓL) (R6s : List ΓL)
    (L_D : List ΓL) :
    (rightBy W).run W
        ⟨(0 : Fin (W + 2)), L_D, o,
          (encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))⟩
      = ⟨⟨W, by omega⟩, (encHeadW W kb).reverse ++ L_D, s,
          (tSeg kb).tail ++ (J ++ (y :: R6s))⟩ := by
  rw [rightBy_run_block0 (i := W) (pre := (encHeadW W kb).tail)
    (rest := (tSeg kb).tail ++ (J ++ (y :: R6s))) (a := o) (b := s) (L_A := L_D)
    (hi := headW_tail_length W kb hkb) (hq := by omega)]
  refine cfg_mk_eq rfl ?_ rfl rfl
  rw [← encHeadW_tail_cons W kb]

theorem tSeg_tail_app (k : ℕ) (X : List ΓL) : (tSeg k).tail ++ X = (tSeg k ++ X).tail := rfl

/-- **E1**：把新格 `encCellW W kn` 原位写在尾部残留段的位置上。 -/
theorem stageE1 (W kb kn : ℕ) (hW : 1 ≤ W) (J : List ΓL) (y : ΓL) (R6s : List ΓL)
    (L_E : List ΓL) (hkn : kn + 2 ≤ W) (hJ : J.length + kb = W + kn) :
    (fillW W (encCellW W kn)).run W
        ⟨(0 : Fin (W + 2)), L_E, s, (tSeg kb).tail ++ (J ++ (y :: R6s))⟩
      = ⟨⟨W, by omega⟩, (encCellW W kn).reverse ++ L_E,
          ((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z,
          ((tSeg kb ++ J).drop (W + 1)) ++ (y :: R6s)⟩ := by
  have htl : (tSeg kb).tail.length = kb + 2 := by
    simp only [tSeg, List.tail_cons, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil]
  have hRlen : ((tSeg kb).tail ++ (J ++ (y :: R6s))).length = W + kn + 3 + R6s.length := by
    rw [List.length_append, htl, List.length_append, List.length_cons]
    omega
  have h1 : ((tSeg kb).tail ++ (J ++ (y :: R6s))).length = kb + 2 + (J ++ (y :: R6s)).length := by
    rw [List.length_append, htl]
  have hlge : W - 1 ≤ ((tSeg kb).tail ++ (J ++ (y :: R6s))).length := by
    rw [h1]
    simp only [List.length_append, List.length_cons]
    omega
  have hpre : (((tSeg kb).tail ++ (J ++ (y :: R6s))).take (W - 1)).length + 1 = W := by
    rw [List.length_take, Nat.min_eq_left hlge]
    omega
  have hside : W ≤ ((tSeg kb ++ J).drop 1).length := by
    rw [List.length_drop]
    simp only [tSeg, List.cons_append, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil]
    omega
  have htape := take_getD_drop ((tSeg kb).tail ++ (J ++ (y :: R6s))) (W - 1)
    (by rw [hRlen]; omega)
  rw [show W - 1 + 1 = W from by omega] at htape
  refine Eq.trans (b := (⟨⟨W, by omega⟩, (encCellW W kn).reverse ++ L_E,
      ((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z,
      ((tSeg kb).tail ++ (J ++ (y :: R6s))).drop W⟩ : Cfg (Fin (W + 2)) ΓL)) ?_ ?_
  · have hc : (⟨(0 : Fin (W + 2)), L_E, s, (tSeg kb).tail ++ (J ++ (y :: R6s))⟩ :
        Cfg (Fin (W + 2)) ΓL)
        = ⟨(0 : Fin (W + 2)), L_E, s,
            (((tSeg kb).tail ++ (J ++ (y :: R6s))).take (W - 1)) ++
              (((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z) ::
              (((tSeg kb).tail ++ (J ++ (y :: R6s))).drop W)⟩ := by
      exact congrArg (fun r => (⟨(0 : Fin (W + 2)), L_E, s, r⟩ : Cfg (Fin (W + 2)) ΓL))
        htape.symm
    rw [hc]
    exact fillW_run_block0 W (by omega) (encCellW W kn) (encCellW_length W kn hkn) _
      hpre _ _ L_E s
  · refine cfg_mk_eq rfl rfl rfl ?_
    rw [tSeg_tail_app kb (J ++ (y :: R6s)),
      show (tSeg kb ++ (J ++ (y :: R6s))) = (tSeg kb ++ J) ++ (y :: R6s) from by
        simp only [List.append_assoc],
      List.tail_append_of_ne_nil (by simp [tSeg]),
      show (tSeg kb ++ J).tail = (tSeg kb ++ J).drop 1 from by
        cases h : tSeg kb ++ J with
        | nil => rfl
        | cons x xs => rfl,
      List.drop_append_of_le_length hside,
      List.drop_drop,
      show 1 + W = W + 1 from by omega]

/-- **E2**：小写入器 —— 写 `s :: o^(kn+1) :: z`，头落到 `y`、右文正好剩 `R6s`。 -/
theorem stageE2 (W kb kn : ℕ) (hW : 1 ≤ W) (J : List ΓL) (y : ΓL) (R6s : List ΓL)
    (L_E : List ΓL) (hJ : J.length + kb = W + kn) :
    (fillW (kn + 3) (tSeg kn)).run (kn + 3)
        ⟨(0 : Fin (kn + 3 + 2)), L_E, ((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z,
          ((tSeg kb ++ J).drop (W + 1)) ++ (y :: R6s)⟩
      = ⟨⟨kn + 3, by omega⟩, (tSeg kn).reverse ++ L_E, y, R6s⟩ := by
  have hZlen : ((tSeg kb ++ J).drop (W + 1)).length = kn + 2 := by
    rw [List.length_drop]
    simp only [tSeg, List.cons_append, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil]
    omega
  rw [fillW_run_block0 (kn + 3) (by omega) (tSeg kn) (by
      simp only [tSeg, List.length_cons, List.length_append, List.length_replicate,
        List.length_nil])
    ((tSeg kb ++ J).drop (W + 1)) (by rw [hZlen]) y R6s L_E _]

/-- **F**：左走回锚点（`backLen` 步），左文剥回 `s :: L`、头回到 `o`。 -/
theorem stageF (W nA kb kn : ℕ) (X' : List ΓL) (L : List ΓL) (a : ΓL) (R : List ΓL)
    (hX : X'.length + 1 = backLen W nA kn) :
    (leftBy (backLen W nA kn)).run (backLen W nA kn)
        ⟨(0 : Fin (backLen W nA kn + 2)), X'.reverse ++ (o :: (s :: L)), a, R⟩
      = ⟨⟨backLen W nA kn, by omega⟩, s :: L, o, X' ++ (a :: R)⟩ :=
  leftBy_run_block0 (backLen W nA kn) (backLen W nA kn) o X' (s :: L) a R hX (by omega)

/-- `leftBy` 前 `K` 步不停机（状态 = 已走步数）。 -/
theorem leftBy_run_state (K : ℕ) (i : ℕ) (hi : i < K) (L : List ΓL) (a : ΓL)
    (R : List ΓL) (hL : i ≤ L.length) :
    ((leftBy K).run i ⟨(0 : Fin (K + 2)), L, a, R⟩).state ≠ (leftBy K).accept ∧
    ((leftBy K).run i ⟨(0 : Fin (K + 2)), L, a, R⟩).state ≠ (leftBy K).reject := by
  have hst : ((leftBy K).run i ⟨(0 : Fin (K + 2)), L, a, R⟩).state.val = i := by
    cases i with
    | zero => rfl
    | succ j =>
      have h := leftBy_run_succ K j 0 L a R (by simp only [Fin.val_zero]; omega)
        (by simpa using hL)
      rw [h]
      simp only [Fin.val_mk, Fin.val_zero, Nat.zero_add]
  constructor
  · intro h
    have hc : (leftBy K).accept.val = K := rfl
    rw [h, hc] at hst; omega
  · intro h
    have hc : (leftBy K).reject.val = K + 1 := rfl
    rw [h, hc] at hst; omega

/-! ## 5. 串机：从最里层（E2 ▸ F）往上"

台阶口径：每层引理都带「累计左文」参数 `Xd`（第 F 段入口时头左侧、`o` 以左的那段），
总长度都是 `backLen`；出口右文逐层长出一段。最外层（`brP1`）不需要任何左文前提。 -/

/-- 格区串对一般拼接可加（`CfgCodec.encCellsW` 版本）。 -/
theorem encCellsW_appendB (W : ℕ) (A B : List (ℕ × Bool)) :
    encCellsW W (A ++ B) = encCellsW W A ++ encCellsW W B := by
  induction A with
  | nil => simp [encCellsW]
  | cons p t ih =>
    obtain ⟨v, h⟩ := p
    cases h with
    | false => simp [encCellsW, ih, List.append_assoc]
    | true => simp [encCellsW, ih, List.append_assoc]

/-- 通用：格区串后接一串以 `o` 打头的格子串（含头格），第一格搬到外面。 -/
theorem encCellsW_app_cons (W : ℕ) (A : List (ℕ × Bool)) (c : List ΓL) (r : List ΓL)
    (hc : c = o :: c.tail) :
    encCellsW W A ++ (c ++ r) = o :: ((encCellsW W A ++ c).tail ++ r) := by
  cases A with
  | nil =>
    show ([] : List ΓL) ++ (c ++ r) = o :: (([] ++ c).tail ++ r)
    rw [List.nil_append, hc]
    simp only [List.nil_append, List.tail_cons, List.cons_append]
  | cons p t =>
    obtain ⟨v, h⟩ := p
    cases h with
    | false =>
      show (encCellW W v ++ encCellsW W t) ++ (c ++ r)
        = o :: (((encCellW W v ++ encCellsW W t) ++ c).tail ++ r)
      rw [encCellW_tail_cons W v]
      simp only [List.cons_append, List.tail_cons, List.append_assoc]
    | true =>
      show (encHeadW W v ++ encCellsW W t) ++ (c ++ r)
        = o :: (((encHeadW W v ++ encCellsW W t) ++ c).tail ++ r)
      rw [encHeadW_tail_cons W v]
      simp only [List.cons_append, List.tail_cons, List.append_assoc]

/-- `encCellsW A ++ encCellW a ++ r` 的第一格是 `o`（`stageC` 入口形状）。 -/
theorem cells_cell_app (W a : ℕ) (A : List (ℕ × Bool)) (r : List ΓL) :
    encCellsW W A ++ (encCellW W a ++ r)
      = o :: ((encCellsW W A ++ encCellW W a).tail ++ r) :=
  encCellsW_app_cons W A (encCellW W a) r (encCellW_tail_cons W a)

/-- 头格版（`stageB` 入口形状）。 -/
theorem cells_head_app (W a : ℕ) (A : List (ℕ × Bool)) (r : List ΓL) :
    encCellsW W A ++ (encHeadW W a ++ r)
      = o :: ((encCellsW W A ++ encHeadW W a).tail ++ r) :=
  encCellsW_app_cons W A (encHeadW W a) r (encHeadW_tail_cons W a)

/-- 左文小工：两段反转合并。 -/
theorem rev_append_eq (X Y : List ΓL) : Y.reverse ++ X.reverse = (X ++ Y).reverse := by
  rw [List.reverse_append]

/-! ### 5.1 `brP6 = E2 ▸ F` -/

def brP6 (W kb kn nA : ℕ) : TM (Fin (kn + 3 + 2) ⊕ Fin (backLen W nA kn + 2)) ΓL :=
  (fillW (kn + 3) (tSeg kn)).seq (leftBy (backLen W nA kn))

theorem brP6_run (W kb kn nA : ℕ) (hW : 1 ≤ W) (hkn : kn + 2 ≤ W)
    (J : List ΓL) (y : ΓL) (R6s : List ΓL) (L_E : List ΓL)
    (hJ : J.length + kb = W + kn)
    (Xd : List ΓL) (L : List ΓL) (hLE : L_E = Xd.reverse ++ (o :: (s :: L)))
    (hXd : Xd.length + (kn + 3) + 1 = backLen W nA kn) :
    (brP6 W kb kn nA).run ((kn + 3) + 1 + backLen W nA kn)
        ⟨Sum.inl (0 : Fin (kn + 3 + 2)), L_E,
          ((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z,
          ((tSeg kb ++ J).drop (W + 1)) ++ (y :: R6s)⟩
      = ⟨Sum.inr ⟨backLen W nA kn, by omega⟩, s :: L, o, (Xd ++ tSeg kn) ++ (y :: R6s)⟩ ∧
    ∀ i < (kn + 3) + 1 + backLen W nA kn,
        ((brP6 W kb kn nA).run i ⟨Sum.inl (0 : Fin (kn + 3 + 2)), L_E,
          ((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z,
          ((tSeg kb ++ J).drop (W + 1)) ++ (y :: R6s)⟩).state
          ≠ Sum.inr (leftBy (backLen W nA kn)).accept
        ∧ ((brP6 W kb kn nA).run i ⟨Sum.inl (0 : Fin (kn + 3 + 2)), L_E,
          ((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z,
          ((tSeg kb ++ J).drop (W + 1)) ++ (y :: R6s)⟩).state
          ≠ Sum.inr (leftBy (backLen W nA kn)).reject := by
  have htSeg : (tSeg kn).length = kn + 3 := by
    simp only [tSeg, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil]
  have hFlen : (Xd ++ tSeg kn).length + 1 = backLen W nA kn := by
    rw [List.length_append, htSeg]
    omega
  have hleft : (tSeg kn).reverse ++ L_E = (Xd ++ tSeg kn).reverse ++ (o :: (s :: L)) := by
    rw [hLE, List.reverse_append, List.append_assoc]
  refine seq_round (fillW (kn + 3) (tSeg kn)) (leftBy (backLen W nA kn)) rfl
    ⟨(0 : Fin (kn + 3 + 2)), L_E,
      ((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z,
      ((tSeg kb ++ J).drop (W + 1)) ++ (y :: R6s)⟩
    (kn + 3)
    ⟨⟨kn + 3, by omega⟩, (tSeg kn).reverse ++ L_E, y, R6s⟩
    (stageE2 W kb kn hW J y R6s L_E hJ)
    (by intro i hi
        exact fillW_run_state (kn + 3) (tSeg kn) i hi L_E
          (((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z)
          (((tSeg kb ++ J).drop (W + 1)) ++ (y :: R6s)))
    rfl
    (backLen W nA kn)
    ⟨⟨backLen W nA kn, by omega⟩, s :: L, o, (Xd ++ tSeg kn) ++ (y :: R6s)⟩
    (by
      have h1 : (leftBy (backLen W nA kn)).run (backLen W nA kn)
          ⟨(0 : Fin (backLen W nA kn + 2)), (tSeg kn).reverse ++ L_E, y, R6s⟩
          = ⟨⟨backLen W nA kn, by omega⟩, s :: L, o, (Xd ++ tSeg kn) ++ (y :: R6s)⟩ := by
        rw [hleft]
        exact stageF W nA kb kn (Xd ++ tSeg kn) L y R6s hFlen
      exact h1)
    (by
      have h1 : ∀ i < backLen W nA kn,
          ((leftBy (backLen W nA kn)).run i
              ⟨(0 : Fin (backLen W nA kn + 2)), (tSeg kn).reverse ++ L_E, y, R6s⟩).state
            ≠ (leftBy (backLen W nA kn)).accept
          ∧ ((leftBy (backLen W nA kn)).run i
              ⟨(0 : Fin (backLen W nA kn + 2)), (tSeg kn).reverse ++ L_E, y, R6s⟩).state
            ≠ (leftBy (backLen W nA kn)).reject := by
        intro i hi
        refine leftBy_run_state (backLen W nA kn) i hi ((tSeg kn).reverse ++ L_E) y R6s ?_
        rw [hleft, List.length_append, List.length_reverse]
        simp only [List.length_cons]
        omega
      exact h1)


/-! ### 5.2 `brP5 = E1 ▸ brP6` -/

def brP5 (W kb kn nA : ℕ) :
    TM (Fin (W + 2) ⊕ (Fin (kn + 3 + 2) ⊕ Fin (backLen W nA kn + 2))) ΓL :=
  (fillW W (encCellW W kn)).seq (brP6 W kb kn nA)

theorem brP5_run (W kb kn nA : ℕ) (hW : 1 ≤ W) (hkn : kn + 2 ≤ W)
    (J : List ΓL) (y : ΓL) (R6s : List ΓL) (L_D : List ΓL)
    (hJ : J.length + kb = W + kn)
    (Xd : List ΓL) (L : List ΓL) (hLD : L_D = Xd.reverse ++ (o :: (s :: L)))
    (hXd : Xd.length + W + (kn + 3) + 1 = backLen W nA kn) :
    (brP5 W kb kn nA).run (W + 1 + ((kn + 3) + 1 + backLen W nA kn))
        ⟨Sum.inl (0 : Fin (W + 2)), L_D, s, (tSeg kb).tail ++ (J ++ (y :: R6s))⟩
      = ⟨Sum.inr (Sum.inr ⟨backLen W nA kn, by omega⟩), s :: L, o,
          ((Xd ++ encCellW W kn) ++ tSeg kn) ++ (y :: R6s)⟩ ∧
    ∀ i < W + 1 + ((kn + 3) + 1 + backLen W nA kn),
        ((brP5 W kb kn nA).run i
          ⟨Sum.inl (0 : Fin (W + 2)), L_D, s, (tSeg kb).tail ++ (J ++ (y :: R6s))⟩).state
          ≠ Sum.inr (Sum.inr (leftBy (backLen W nA kn)).accept)
        ∧ ((brP5 W kb kn nA).run i
          ⟨Sum.inl (0 : Fin (W + 2)), L_D, s, (tSeg kb).tail ++ (J ++ (y :: R6s))⟩).state
          ≠ Sum.inr (Sum.inr (leftBy (backLen W nA kn)).reject) := by
  have hcw : (encCellW W kn).length = W := encCellW_length W kn hkn
  have hLE' : (encCellW W kn).reverse ++ L_D
      = (Xd ++ encCellW W kn).reverse ++ (o :: (s :: L)) := by
    rw [hLD, List.reverse_append, List.append_assoc]
  have hXd' : (Xd ++ encCellW W kn).length + (kn + 3) + 1 = backLen W nA kn := by
    rw [List.length_append, hcw]
    omega
  exact seq_round (fillW W (encCellW W kn)) (brP6 W kb kn nA) rfl
    ⟨(0 : Fin (W + 2)), L_D, s, (tSeg kb).tail ++ (J ++ (y :: R6s))⟩
    W
    ⟨⟨W, by omega⟩, (encCellW W kn).reverse ++ L_D,
      ((tSeg kb).tail ++ (J ++ (y :: R6s))).getD (W - 1) z,
      ((tSeg kb ++ J).drop (W + 1)) ++ (y :: R6s)⟩
    (stageE1 W kb kn hW J y R6s L_D hkn hJ)
    (by intro i hi
        exact fillW_run_state W (encCellW W kn) i hi L_D s
          ((tSeg kb).tail ++ (J ++ (y :: R6s))))
    rfl
    ((kn + 3) + 1 + backLen W nA kn)
    ⟨Sum.inr ⟨backLen W nA kn, by omega⟩, s :: L, o,
      ((Xd ++ encCellW W kn) ++ tSeg kn) ++ (y :: R6s)⟩
    ((brP6_run W kb kn nA hW hkn J y R6s ((encCellW W kn).reverse ++ L_D) hJ
      (Xd ++ encCellW W kn) L hLE' hXd').1)
    ((brP6_run W kb kn nA hW hkn J y R6s ((encCellW W kn).reverse ++ L_D) hJ
      (Xd ++ encCellW W kn) L hLE' hXd').2)

/-! ### 5.3 `brP4 = D ▸ brP5` -/

def brP4 (W kb kn nA : ℕ) :
    TM (Fin (W + 2) ⊕ (Fin (W + 2) ⊕ (Fin (kn + 3 + 2) ⊕ Fin (backLen W nA kn + 2)))) ΓL :=
  (rightBy W).seq (brP5 W kb kn nA)

theorem brP4_run (W kb kn nA : ℕ) (hW : 1 ≤ W) (hkb : kb + 2 ≤ W) (hkn : kn + 2 ≤ W)
    (J : List ΓL) (y : ΓL) (R6s : List ΓL) (L_C : List ΓL)
    (hJ : J.length + kb = W + kn)
    (Xd : List ΓL) (L : List ΓL) (hLC : L_C = Xd.reverse ++ (o :: (s :: L)))
    (hXd : Xd.length + W + W + (kn + 3) + 1 = backLen W nA kn) :
    (brP4 W kb kn nA).run (W + 1 + (W + 1 + ((kn + 3) + 1 + backLen W nA kn)))
        ⟨Sum.inl (0 : Fin (W + 2)), L_C, o,
          (encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr ⟨backLen W nA kn, by omega⟩)), s :: L, o,
          ((Xd ++ encHeadW W kb) ++ encCellW W kn ++ tSeg kn) ++ (y :: R6s)⟩ ∧
    ∀ i < W + 1 + (W + 1 + ((kn + 3) + 1 + backLen W nA kn)),
        ((brP4 W kb kn nA).run i
          ⟨Sum.inl (0 : Fin (W + 2)), L_C, o,
            (encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))⟩).state
          ≠ Sum.inr (Sum.inr (Sum.inr (leftBy (backLen W nA kn)).accept))
        ∧ ((brP4 W kb kn nA).run i
          ⟨Sum.inl (0 : Fin (W + 2)), L_C, o,
            (encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))⟩).state
          ≠ Sum.inr (Sum.inr (Sum.inr (leftBy (backLen W nA kn)).reject)) := by
  have hhw : (encHeadW W kb).length = W := encHeadW_length W kb hkb
  have hLD' : (encHeadW W kb).reverse ++ L_C
      = (Xd ++ encHeadW W kb).reverse ++ (o :: (s :: L)) := by
    rw [hLC, List.reverse_append, List.append_assoc]
  have hXd' : (Xd ++ encHeadW W kb).length + W + (kn + 3) + 1 = backLen W nA kn := by
    rw [List.length_append, hhw]
    omega
  exact seq_round (rightBy W) (brP5 W kb kn nA) rfl
    ⟨(0 : Fin (W + 2)), L_C, o,
      (encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))⟩
    W
    ⟨⟨W, by omega⟩, (encHeadW W kb).reverse ++ L_C, s,
      (tSeg kb).tail ++ (J ++ (y :: R6s))⟩
    (stageD W kb hkb J y R6s L_C)
    (by intro i hi
        exact rightBy_run_state W i hi L_C o
          ((encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))))
    rfl
    (W + 1 + ((kn + 3) + 1 + backLen W nA kn))
    ⟨Sum.inr (Sum.inr ⟨backLen W nA kn, by omega⟩), s :: L, o,
      ((Xd ++ encHeadW W kb) ++ encCellW W kn ++ tSeg kn) ++ (y :: R6s)⟩
    ((brP5_run W kb kn nA hW hkn J y R6s ((encHeadW W kb).reverse ++ L_C) hJ
      (Xd ++ encHeadW W kb) L hLD' hXd').1)
    ((brP5_run W kb kn nA hW hkn J y R6s ((encHeadW W kb).reverse ++ L_C) hJ
      (Xd ++ encHeadW W kb) L hLD' hXd').2)

/-! ### 5.4 `brP3 = C ▸ brP4` -/

def brP3 (W kb kn nA a : ℕ) :
    TM (Fin (W * nA + W + 2) ⊕ (Fin (W + 2) ⊕ (Fin (W + 2) ⊕
      (Fin (kn + 3 + 2) ⊕ Fin (backLen W nA kn + 2))))) ΓL :=
  (rightBy (W * nA + W)).seq (brP4 W kb kn nA)

theorem brP3_run (W kb kn nA a : ℕ) (hW : 1 ≤ W) (hkb : kb + 2 ≤ W) (hkn : kn + 2 ≤ W)
    (A : List (ℕ × Bool)) (ha : a + 2 ≤ W) (hA : ∀ p ∈ A, p.1 + 2 ≤ W)
    (hAn : A.length = nA)
    (J : List ΓL) (y : ΓL) (R6s : List ΓL) (L_B : List ΓL)
    (hJ : J.length + kb = W + kn)
    (Xd : List ΓL) (L : List ΓL) (hLB : L_B = Xd.reverse ++ (o :: (s :: L)))
    (hXd : Xd.length + (W * nA + W) + W + W + (kn + 3) + 1 = backLen W nA kn) :
    (brP3 W kb kn nA a).run ((W * nA + W) + 1 + (W + 1 + (W + 1 + ((kn + 3) + 1 +
        backLen W nA kn))))
        ⟨Sum.inl (0 : Fin (W * nA + W + 2)), L_B, o,
          (encCellsW W A ++ encCellW W a).tail ++
            (o :: ((encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))))⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨backLen W nA kn, by omega⟩))), s :: L, o,
          (((Xd ++ (encCellsW W A ++ encCellW W a)) ++ encHeadW W kb) ++ encCellW W kn ++
            tSeg kn) ++ (y :: R6s)⟩ ∧
    ∀ i < (W * nA + W) + 1 + (W + 1 + (W + 1 + ((kn + 3) + 1 + backLen W nA kn))),
        ((brP3 W kb kn nA a).run i
          ⟨Sum.inl (0 : Fin (W * nA + W + 2)), L_B, o,
            (encCellsW W A ++ encCellW W a).tail ++
              (o :: ((encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))))⟩).state
          ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr (leftBy (backLen W nA kn)).accept)))
        ∧ ((brP3 W kb kn nA a).run i
          ⟨Sum.inl (0 : Fin (W * nA + W + 2)), L_B, o,
            (encCellsW W A ++ encCellW W a).tail ++
              (o :: ((encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))))⟩).state
          ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr (leftBy (backLen W nA kn)).reject))) := by
  have hXn : (encCellsW W A ++ encCellW W a).length = W * nA + W := by
    rw [List.length_append, encCellsW_length W A hA, encCellW_length W a ha, hAn]
  have hLC' : (encCellsW W A ++ encCellW W a).reverse ++ L_B
      = (Xd ++ (encCellsW W A ++ encCellW W a)).reverse ++ (o :: (s :: L)) := by
    simp only [hLB, List.reverse_append, List.append_assoc]
  have hXd' : (Xd ++ (encCellsW W A ++ encCellW W a)).length + W + W + (kn + 3) + 1
      = backLen W nA kn := by
    rw [List.length_append, hXn]
    omega
  exact seq_round (rightBy (W * nA + W)) (brP4 W kb kn nA) rfl
    ⟨(0 : Fin (W * nA + W + 2)), L_B, o,
      (encCellsW W A ++ encCellW W a).tail ++
        (o :: ((encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))))⟩
    (W * nA + W)
    ⟨⟨W * nA + W, by omega⟩, (encCellsW W A ++ encCellW W a).reverse ++ L_B, o,
      (encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s))))⟩
    (stageC W nA a A o ((encHeadW W kb).tail ++ (s :: ((tSeg kb).tail ++ (J ++ (y :: R6s)))))
      L_B ha hA hAn)
    (by intro i hi
        exact rightBy_run_state (W * nA + W) i hi L_B o _)
    rfl
    (W + 1 + (W + 1 + ((kn + 3) + 1 + backLen W nA kn)))
    ⟨Sum.inr (Sum.inr (Sum.inr ⟨backLen W nA kn, by omega⟩)), s :: L, o,
      ((Xd ++ (encCellsW W A ++ encCellW W a) ++ encHeadW W kb) ++ encCellW W kn ++
        tSeg kn) ++ (y :: R6s)⟩
    ((brP4_run W kb kn nA hW hkb hkn J y R6s
      ((encCellsW W A ++ encCellW W a).reverse ++ L_B) hJ
      (Xd ++ (encCellsW W A ++ encCellW W a)) L hLC' hXd').1)
    ((brP4_run W kb kn nA hW hkb hkn J y R6s
      ((encCellsW W A ++ encCellW W a).reverse ++ L_B) hJ
      (Xd ++ (encCellsW W A ++ encCellW W a)) L hLC' hXd').2)

/-! ### 5.5 `brP2 = B ▸ brP3` -/

def brP2 (W mb mn kb kn nA a : ℕ) :
    TM (Fin (W + 2) ⊕ (Fin (W * nA + W + 2) ⊕ (Fin (W + 2) ⊕ (Fin (W + 2) ⊕
      (Fin (kn + 3 + 2) ⊕ Fin (backLen W nA kn + 2)))))) ΓL :=
  (fillW W (encCellW W mn)).seq (brP3 W kb kn nA a)

/-- `brP3` 的停机态（展开用）。 -/
theorem brP3_accept (W kb kn nA a : ℕ) :
    (brP3 W kb kn nA a).accept
      = Sum.inr (Sum.inr (Sum.inr (Sum.inr (leftBy (backLen W nA kn)).accept))) := rfl

theorem brP3_reject (W kb kn nA a : ℕ) :
    (brP3 W kb kn nA a).reject
      = Sum.inr (Sum.inr (Sum.inr (Sum.inr (leftBy (backLen W nA kn)).reject))) := rfl

theorem brP2_accept (W mb mn kb kn nA a : ℕ) :
    (brP2 W mb mn kb kn nA a).accept
      = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (leftBy (backLen W nA kn)).accept)))) := rfl

theorem brP2_reject (W mb mn kb kn nA a : ℕ) :
    (brP2 W mb mn kb kn nA a).reject
      = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (leftBy (backLen W nA kn)).reject)))) := rfl

theorem brP2_run (W mb mn kb kn nA a : ℕ) (hW : 1 ≤ W) (hmb : mb + 2 ≤ W)
    (hmn : mn + 2 ≤ W) (hkb : kb + 2 ≤ W) (hkn : kn + 2 ≤ W)
    (A : List (ℕ × Bool)) (ha : a + 2 ≤ W) (hA : ∀ p ∈ A, p.1 + 2 ≤ W)
    (hAn : A.length = nA)
    (J : List ΓL) (y : ΓL) (R6s : List ΓL) (L_A : List ΓL)
    (hJ : J.length + kb = W + kn)
    (Xd : List ΓL) (L : List ΓL) (hLA : L_A = Xd.reverse ++ (o :: (s :: L)))
    (hXd : Xd.length + W + (W * nA + W) + W + W + (kn + 3) + 1 = backLen W nA kn) :
    (brP2 W mb mn kb kn nA a).run (W + 1 + ((W * nA + W) + 1 + (W + 1 + (W + 1 +
        ((kn + 3) + 1 + backLen W nA kn)))))
        ⟨Sum.inl (0 : Fin (W + 2)), L_A, o,
          (encCellW W mb).tail ++ (encCellsW W A ++ (encCellW W a ++
            (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))))⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨backLen W nA kn, by omega⟩)))),
          s :: L, o,
          (((Xd ++ encCellW W mn) ++ (encCellsW W A ++ encCellW W a) ++ encHeadW W kb) ++
            encCellW W kn ++ tSeg kn) ++ (y :: R6s)⟩ ∧
    ∀ i < W + 1 + ((W * nA + W) + 1 + (W + 1 + (W + 1 + ((kn + 3) + 1 +
        backLen W nA kn)))),
        ((brP2 W mb mn kb kn nA a).run i
          ⟨Sum.inl (0 : Fin (W + 2)), L_A, o,
            (encCellW W mb).tail ++ (encCellsW W A ++ (encCellW W a ++
              (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))))⟩).state
          ≠ Sum.inr (brP3 W kb kn nA a).accept
        ∧ ((brP2 W mb mn kb kn nA a).run i
          ⟨Sum.inl (0 : Fin (W + 2)), L_A, o,
            (encCellW W mb).tail ++ (encCellsW W A ++ (encCellW W a ++
              (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))))⟩).state
          ≠ Sum.inr (brP3 W kb kn nA a).reject := by
  have hcw : (encCellW W mn).length = W := encCellW_length W mn hmn
  have hLB' : (encCellW W mn).reverse ++ L_A
      = (Xd ++ encCellW W mn).reverse ++ (o :: (s :: L)) := by
    simp only [hLA, List.reverse_append, List.append_assoc]
  have hXd' : (Xd ++ encCellW W mn).length + (W * nA + W) + W + W + (kn + 3) + 1
      = backLen W nA kn := by
    rw [List.length_append, hcw]
    omega
  have hRA : encCellsW W A ++ (encCellW W a ++ (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s)))))
      = o :: ((encCellsW W A ++ encCellW W a).tail ++
          (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))) :=
    cells_cell_app W a A (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))
  have hmain := seq_round (fillW W (encCellW W mn)) (brP3 W kb kn nA a) rfl
    (⟨(0 : Fin (W + 2)), L_A, o,
      (encCellW W mb).tail ++ (o :: ((encCellsW W A ++ encCellW W a).tail ++
        (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))))⟩
      : Cfg (Fin (W + 2)) ΓL)
    W
    (⟨⟨W, by omega⟩, (encCellW W mn).reverse ++ L_A, o,
      (encCellsW W A ++ encCellW W a).tail ++
        (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))⟩
      : Cfg (Fin (W + 2)) ΓL)
    (stageB W mb mn hmb hmn L_A _)
    (by intro i hi
        exact fillW_run_state W (encCellW W mn) i hi L_A o _)
    rfl
    ((W * nA + W) + 1 + (W + 1 + (W + 1 + ((kn + 3) + 1 + backLen W nA kn))))
    (⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨backLen W nA kn, by omega⟩))), s :: L, o,
      (((Xd ++ encCellW W mn) ++ (encCellsW W A ++ encCellW W a) ++ encHeadW W kb) ++
        encCellW W kn ++ tSeg kn) ++ (y :: R6s)⟩
      : Cfg (Fin (W * nA + W + 2) ⊕ (Fin (W + 2) ⊕ (Fin (W + 2) ⊕
          (Fin (kn + 3 + 2) ⊕ Fin (backLen W nA kn + 2))))) ΓL)
    ((brP3_run W kb kn nA a hW hkb hkn A ha hA hAn J y R6s
      ((encCellW W mn).reverse ++ L_A) hJ (Xd ++ encCellW W mn) L hLB' hXd').1)
    ((brP3_run W kb kn nA a hW hkb hkn A ha hA hAn J y R6s
      ((encCellW W mn).reverse ++ L_A) hJ (Xd ++ encCellW W mn) L hLB' hXd').2)
  refine ⟨?_, ?_⟩
  · simpa only [hRA, brP2] using hmain.1
  · simpa only [hRA, brP2] using hmain.2

/-! ### 5.6 `brP1 = A ▸ brP2`（= `bridgeTM`） -/

def brP1 (W mb mn kb kn nA a : ℕ) : TM (Qbr W kn nA) ΓL :=
  (rightBy (W + 1)).seq (brP2 W mb mn kb kn nA a)

/-- `brP1` 的停机态（展开用）。 -/
theorem brP1_accept (W mb mn kb kn nA a : ℕ) :
    (brP1 W mb mn kb kn nA a).accept
      = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (leftBy (backLen W nA kn)).accept))))) := rfl

theorem brP1_reject (W mb mn kb kn nA a : ℕ) :
    (brP1 W mb mn kb kn nA a).reject
      = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (leftBy (backLen W nA kn)).reject))))) := rfl

/-- `brP1` 与 `bridgeTM` 定义相同（嵌套逐字一致）。 -/
theorem brP1_eq_bridgeTM (W mb mn kb kn nA a : ℕ) :
    brP1 W mb mn kb kn nA a = bridgeTM W mb mn kb kn nA := rfl

theorem brP1_run (W mb mn kb kn nA a : ℕ) (hW : 1 ≤ W) (hmb : mb + 2 ≤ W)
    (hmn : mn + 2 ≤ W) (hkb : kb + 2 ≤ W) (hkn : kn + 2 ≤ W)
    (A : List (ℕ × Bool)) (ha : a + 2 ≤ W) (hA : ∀ p ∈ A, p.1 + 2 ≤ W)
    (hAn : A.length = nA)
    (J : List ΓL) (y : ΓL) (R6s : List ΓL) (L : List ΓL)
    (hJ : J.length + kb = W + kn) :
    (brP1 W mb mn kb kn nA a).run (bridgeSteps W nA kn)
        ⟨Sum.inl (0 : Fin (W + 1 + 2)), s :: L, o, brInRight W mb kb a A J y R6s⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            ⟨backLen W nA kn, by omega⟩))))), s :: L, o,
          ((((((encCellW W mb).tail ++ [s]) ++ encCellW W mn) ++
              (encCellsW W A ++ encCellW W a) ++ encHeadW W kb) ++ encCellW W kn ++
            tSeg kn)) ++ (y :: R6s)⟩ ∧
    ∀ i < bridgeSteps W nA kn,
        ((brP1 W mb mn kb kn nA a).run i
          ⟨Sum.inl (0 : Fin (W + 1 + 2)), s :: L, o, brInRight W mb kb a A J y R6s⟩).state
          ≠ Sum.inr (brP2 W mb mn kb kn nA a).accept
        ∧ ((brP1 W mb mn kb kn nA a).run i
          ⟨Sum.inl (0 : Fin (W + 1 + 2)), s :: L, o, brInRight W mb kb a A J y R6s⟩).state
          ≠ Sum.inr (brP2 W mb mn kb kn nA a).reject := by
  have hLA1 : ((encCellW W mb) ++ [s]).reverse ++ (s :: L)
      = ((encCellW W mb).tail ++ [s]).reverse ++ (o :: (s :: L)) := by
    rw [encCellW_tail_cons W mb]
    simp only [List.cons_append, List.reverse_append, List.reverse_cons, List.singleton_append,
      List.nil_append, List.tail_cons, List.append_assoc]
  have hXd1 : ((encCellW W mb).tail ++ [s]).length + W + (W * nA + W) + W + W + (kn + 3) + 1
      = backLen W nA kn := by
    rw [List.length_append, List.length_singleton, encCellW_tail_length W mb hmb]
    simp only [backLen]
    omega
  have hmain := seq_round (rightBy (W + 1)) (brP2 W mb mn kb kn nA a) rfl
    (⟨(0 : Fin (W + 1 + 2)), s :: L, o, brInRight W mb kb a A J y R6s⟩
      : Cfg (Fin (W + 1 + 2)) ΓL)
    (W + 1)
    (⟨⟨W + 1, by omega⟩, ((encCellW W mb) ++ [s]).reverse ++ (s :: L), o,
      (encCellW W mb).tail ++ (encCellsW W A ++ (encCellW W a ++
        (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))))⟩
      : Cfg (Fin (W + 1 + 2)) ΓL)
    (stageA W mb kb a A J y R6s L hmb)
    (by intro i hi
        exact rightBy_run_state (W + 1) i hi (s :: L) o (brInRight W mb kb a A J y R6s))
    rfl
    (W + 1 + ((W * nA + W) + 1 + (W + 1 + (W + 1 + ((kn + 3) + 1 +
      backLen W nA kn)))))
    (⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨backLen W nA kn, by omega⟩)))),
        s :: L, o,
        ((((((encCellW W mb).tail ++ [s]) ++ encCellW W mn) ++
            (encCellsW W A ++ encCellW W a) ++ encHeadW W kb) ++ encCellW W kn ++
          tSeg kn)) ++ (y :: R6s)⟩
      : Cfg (Fin (W + 2) ⊕ (Fin (W * nA + W + 2) ⊕ (Fin (W + 2) ⊕ (Fin (W + 2) ⊕
          (Fin (kn + 3 + 2) ⊕ Fin (backLen W nA kn + 2)))))) ΓL)
    ((brP2_run W mb mn kb kn nA a hW hmb hmn hkb hkn A ha hA hAn J y R6s
      (((encCellW W mb) ++ [s]).reverse ++ (s :: L)) hJ
      ((encCellW W mb).tail ++ [s]) L hLA1 hXd1).1)
    ((brP2_run W mb mn kb kn nA a hW hmb hmn hkb hkn A ha hA hAn J y R6s
      (((encCellW W mb) ++ [s]).reverse ++ (s :: L)) hJ
      ((encCellW W mb).tail ++ [s]) L hLA1 hXd1).2)
  refine ⟨?_, ?_⟩
  · simpa only [bridgeSteps, brP1] using hmain.1
  · exact hmain.2

/-! ## 6. 与 `oneStep` 接口的逐字对账 -/

/-- 入口：`oneStepOut` 的带子逐字 = `brInRight`。 -/
theorem oneStepOut_right_eq_brIn (W mb kb a : ℕ) (A : List (ℕ × Bool)) (J : List ΓL)
    (y : ΓL) (R6s : List ΓL) :
    (encCfgW W mb ((mb, false) :: (A ++ [(a, false), (kb, true)]))).tail ++
        (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))
      = brInRight W mb kb a A J y R6s := by
  have hE : encCellsW W ((mb, false) :: (A ++ [(a, false), (kb, true)]))
      = encCellW W mb ++ (encCellsW W A ++ encCellW W a ++ encHeadW W kb) := by
    show encCellW W mb ++ encCellsW W (A ++ [(a, false), (kb, true)]) = _
    rw [encCellsW_appendB]
    simp [encCellsW]
  rw [brInRight, encCfgW, hE, encCellW_tail_cons W mb, tSeg]
  simp only [List.tail_append_of_ne_nil (encCellW_ne_nil W mb), List.cons_append,
    List.singleton_append, List.nil_append, List.tail_cons, List.append_assoc]

/-- 出口：`brP1` 的右文逐字 = `oneStepIn`（下一趟入口）的右文。 -/
theorem brOutRight_eq_oneStepIn (W mb mn kb kn a : ℕ) (A : List (ℕ × Bool))
    (y : ΓL) (R6s : List ΓL) :
    ((((((encCellW W mb).tail ++ [s]) ++ encCellW W mn) ++
        (encCellsW W A ++ encCellW W a) ++ encHeadW W kb) ++ encCellW W kn ++
      tSeg kn)) ++ (y :: R6s)
      = (encCfgW W mb (((mn, false) :: (A ++ [(a, false)])) ++ [(kb, true), (kn, false)])).tail ++
          (s :: List.replicate (kn + 1) o ++ z :: (y :: R6s)) := by
  have hE : encCellsW W ((mn, false) :: (A ++ [(a, false)]) ++ [(kb, true), (kn, false)])
      = encCellW W mn ++ (encCellsW W A ++ encCellW W a ++ encHeadW W kb ++ encCellW W kn) := by
    show encCellW W mn ++ encCellsW W ((A ++ [(a, false)]) ++ [(kb, true), (kn, false)]) = _
    rw [encCellsW_appendB, encCellsW_appendB]
    simp [encCellsW, List.append_assoc]
  rw [encCfgW, hE, List.tail_append_of_ne_nil (encCellW_ne_nil W mb), tSeg]
  simp only [List.cons_append, List.singleton_append, List.nil_append, List.tail_cons,
    List.append_assoc]

/-! ## 7. `bridge_run` / `bridge_noHalt`：`oneStep ▸ bridge` 一整趟（逐字口径） -/

/-- `bridgeTM` 的停机态（展开用）。 -/
theorem bridgeTM_accept (W mb mn kb kn nA : ℕ) :
    (bridgeTM W mb mn kb kn nA).accept
      = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (leftBy (backLen W nA kn)).accept))))) := rfl

theorem bridgeTM_reject (W mb mn kb kn nA : ℕ) :
    (bridgeTM W mb mn kb kn nA).reject
      = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (leftBy (backLen W nA kn)).reject))))) := rfl

/-- `oneStep ▸ bridge`：题面循环里的「一步仿真 + 补格」整机。 -/
def bridgeFull (W mb mn kb kn nA : ℕ) : TM (Qone ⊕ Qbr W kn nA) ΓL :=
  oneStep.seq (bridgeTM W mb mn kb kn nA)

/-- **`bridge_run`（逐字）**：从第 `r` 趟 `oneStepIn` 带子跑
`oneStepSteps + 1 + bridgeSteps` 步，落在第 `r+1` 趟 `oneStepIn` 带子（右文逐字相等）上，
且全程不撞 `bridgeFull` 的停机态。 -/
theorem bridge_run (W mb mn kb kn nA q a v : ℕ) (A : List (ℕ × Bool)) (L J : List ΓL)
    (y : ΓL) (R6s : List ΓL)
    (hW : 1 ≤ W) (hmb : mb + 2 ≤ W) (hmn : mn + 2 ≤ W) (hkb : kb + 2 ≤ W)
    (hkn : kn + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hq : q + 2 ≤ W)
    (hk : kb + 2 ≤ W - 1) (hm : mb + 2 ≤ W - 1)
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) (hAn : A.length = nA)
    (hJ : J.length + kb = W + kn) :
    (bridgeFull W mb mn kb kn nA).run
        (oneStepSteps W q mb kb a v A + 1 + bridgeSteps W nA kn)
        ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 4))), s :: L, o,
          (encCfgW W q (((mb, false) :: A) ++ [(a, true), (v, false)])).tail ++
            (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            ⟨backLen W nA kn, by omega⟩)))))), s :: L, o,
          (encCfgW W mb (((mn, false) :: (A ++ [(a, false)])) ++
              [(kb, true), (kn, false)])).tail ++
            (s :: List.replicate (kn + 1) o ++ z :: (y :: R6s))⟩ ∧
    ∀ i < oneStepSteps W q mb kb a v A + 1 + bridgeSteps W nA kn,
        ((bridgeFull W mb mn kb kn nA).run i
          ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 4))), s :: L, o,
            (encCfgW W q (((mb, false) :: A) ++ [(a, true), (v, false)])).tail ++
              (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))⟩).state
          ≠ Sum.inr (bridgeTM W mb mn kb kn nA).accept
        ∧ ((bridgeFull W mb mn kb kn nA).run i
          ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 4))), s :: L, o,
            (encCfgW W q (((mb, false) :: A) ++ [(a, true), (v, false)])).tail ++
              (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))⟩).state
          ≠ Sum.inr (bridgeTM W mb mn kb kn nA).reject := by
  have hA' : ∀ p ∈ A, p.1 + 2 ≤ W := fun p hp => (hA p hp).2
  have ha : a + 2 ≤ W := by omega
  have hbr := brP1_run W mb mn kb kn nA a hW hmb hmn hkb hkn A ha hA' hAn J y R6s L hJ
  rw [brP1_eq_bridgeTM] at hbr
  rw [← oneStepOut_right_eq_brIn] at hbr
  have hmain := seq_round oneStep (bridgeTM W mb mn kb kn nA) rfl
    (⟨Sum.inl (Sum.inl (0 : Fin 4)), s :: L, o,
      (encCfgW W q (((mb, false) :: A) ++ [(a, true), (v, false)])).tail ++
        (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))⟩
      : Cfg Qone ΓL)
    (oneStepSteps W q mb kb a v A)
    (oneStepOut W q mb kb a v A L (J ++ (y :: R6s)))
    (oneStep_run W q mb kb a v A L (J ++ (y :: R6s)) hq haW hv hk hm hA)
    (oneStep_run_state W q mb kb a v A L (J ++ (y :: R6s)) hq haW hv hk hm hA)
    rfl
    (bridgeSteps W nA kn)
    (⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        ⟨backLen W nA kn, by omega⟩))))), s :: L, o,
      ((((((encCellW W mb).tail ++ [s]) ++ encCellW W mn) ++
          (encCellsW W A ++ encCellW W a) ++ encHeadW W kb) ++ encCellW W kn ++
        tSeg kn)) ++ (y :: R6s)⟩
      : Cfg (Qbr W kn nA) ΓL)
    hbr.1 hbr.2
  refine ⟨?_, ?_⟩
  · simpa only [brOutRight_eq_oneStepIn, bridgeFull] using hmain.1
  · simpa only [oneStepOut_right_eq_brIn, bridgeFull] using hmain.2

/-- **`bridge_noHalt`**：整趟里一个停机态都不撞（直接取 `bridge_run` 的第二分量）。 -/
theorem bridge_noHalt (W mb mn kb kn nA q a v : ℕ) (A : List (ℕ × Bool)) (L J : List ΓL)
    (y : ΓL) (R6s : List ΓL)
    (hW : 1 ≤ W) (hmb : mb + 2 ≤ W) (hmn : mn + 2 ≤ W) (hkb : kb + 2 ≤ W)
    (hkn : kn + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hq : q + 2 ≤ W)
    (hk : kb + 2 ≤ W - 1) (hm : mb + 2 ≤ W - 1)
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) (hAn : A.length = nA)
    (hJ : J.length + kb = W + kn) :
    ∀ i < oneStepSteps W q mb kb a v A + 1 + bridgeSteps W nA kn,
        ((bridgeFull W mb mn kb kn nA).run i
          ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 4))), s :: L, o,
            (encCfgW W q (((mb, false) :: A) ++ [(a, true), (v, false)])).tail ++
              (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))⟩).state
          ≠ Sum.inr (bridgeTM W mb mn kb kn nA).accept
        ∧ ((bridgeFull W mb mn kb kn nA).run i
          ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 4))), s :: L, o,
            (encCfgW W q (((mb, false) :: A) ++ [(a, true), (v, false)])).tail ++
              (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))⟩).state
          ≠ Sum.inr (bridgeTM W mb mn kb kn nA).reject :=
  (bridge_run W mb mn kb kn nA q a v A L J y R6s hW hmb hmn hkb hkn haW hv hq hk hm
    hA hAn hJ).2

/-! ## 8. 接 E1 的 `LoopSpec`：`step_run` / `step_safe` 形状 + `decide` 小实例 -/

/-- **`bridge_hlink`**：写成 `LoopSpec.step_run` 的形状（一趟：入口带子 → 下一趟入口带子），
外加 `step_safe` 形状的全程不停机。

⚠ 口径说明（交接卡里也写了）：这里的 `bridgeFull` 是**按参数元组一族**的定机；
`LoopSpec.STEP` 要求**一台定机**，所以真循环里要用「查表机」把 `(mn, kn)` 从带子上解出来、
把 `oneStep ▸ bridge` 包成一台（参数由带子决定）的机——那一步是查表机那一棒的事，
本引理给的是「参数给定时这一趟确实逐字接上」。 -/
theorem bridge_hlink (W mb mn kb kn nA q a v : ℕ) (A : List (ℕ × Bool)) (L J : List ΓL)
    (y : ΓL) (R6s : List ΓL)
    (hW : 1 ≤ W) (hmb : mb + 2 ≤ W) (hmn : mn + 2 ≤ W) (hkb : kb + 2 ≤ W)
    (hkn : kn + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hq : q + 2 ≤ W)
    (hk : kb + 2 ≤ W - 1) (hm : mb + 2 ≤ W - 1)
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) (hAn : A.length = nA)
    (hJ : J.length + kb = W + kn) :
    (bridgeFull W mb mn kb kn nA).run
        (oneStepSteps W q mb kb a v A + 1 + bridgeSteps W nA kn)
        ⟨(bridgeFull W mb mn kb kn nA).start, s :: L, o,
          (encCfgW W q (((mb, false) :: A) ++ [(a, true), (v, false)])).tail ++
            (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))⟩
      = ⟨(bridgeFull W mb mn kb kn nA).accept, s :: L, o,
          (encCfgW W mb (((mn, false) :: (A ++ [(a, false)])) ++
              [(kb, true), (kn, false)])).tail ++
            (s :: List.replicate (kn + 1) o ++ z :: (y :: R6s))⟩ ∧
    ∀ i < oneStepSteps W q mb kb a v A + 1 + bridgeSteps W nA kn,
        ((bridgeFull W mb mn kb kn nA).run i
          ⟨(bridgeFull W mb mn kb kn nA).start, s :: L, o,
            (encCfgW W q (((mb, false) :: A) ++ [(a, true), (v, false)])).tail ++
              (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))⟩).state
          ≠ (bridgeFull W mb mn kb kn nA).accept
        ∧ ((bridgeFull W mb mn kb kn nA).run i
          ⟨(bridgeFull W mb mn kb kn nA).start, s :: L, o,
            (encCfgW W q (((mb, false) :: A) ++ [(a, true), (v, false)])).tail ++
              (s :: List.replicate (kb + 1) o ++ z :: (J ++ (y :: R6s)))⟩).state
          ≠ (bridgeFull W mb mn kb kn nA).reject := by
  have h := bridge_run W mb mn kb kn nA q a v A L J y R6s hW hmb hmn hkb hkn haW hv hq
    hk hm hA hAn hJ
  exact h

/-! ### 8.1 步数闭式数值 + `decide` 小实例 -/

example : backLen 4 0 0 = 24 := by decide

example : bridgeSteps 4 0 0 = 54 := by decide

/-- 小实例真跑：`W = 4`、状态 `0`、镜像 `1`、`k = 0`、`|A| = 0`、`a = 2`、`v = 0`；
入口带子 = `brInRight 4 0 0 2 [] [w,w,w,w] z []`，跑满 `bridgeSteps 4 0 0 = 54` 步落在接受态。 -/
example : ((bridgeTM 4 0 1 0 0 0).run (bridgeSteps 4 0 0)
    ⟨Sum.inl (0 : Fin (4 + 1 + 2)), [s], o, brInRight 4 0 0 2 [] [w, w, w, w] z []⟩).state
      = (bridgeTM 4 0 1 0 0 0).accept := by decide

end BridgeFull
end PvsNP
