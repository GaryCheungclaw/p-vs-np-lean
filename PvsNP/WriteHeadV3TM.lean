import PvsNP.TapeV3
import PvsNP.SeqTM

/-!
# L6w · V3 上的写头值机 `writeHeadV3TM`

交接卡：`CARD_L6w_V3写头值.md`。依赖 `PvsNP.TapeV3`（布局 v3）。

## 布局与位序（卡面第一问）

`cell k n = blk k n ++ [sep]`，`blk k n = (bits k n).map V3Sym.b`，
`bits k n = [n % 2, n / 2 % 2, …, n / 2^(k-1) % 2]`（**低位在前**）。
⇒ 头值格自左向右是 `b(b₀), b(b₁), …, b(b_{k-1}), sep`，`hd` 在它**紧左边**。

## 机器

状态 `Fin (k+3)`：`0` 扫描、`i+1`（`0 ≤ i < k`）写第 `i` 位、`k+1` accept、`k+2` reject。

* 相位 1（`0`）：右扫穿过 `start / b _ / sep`，撞 `hd` 后一步右移进头值格（`k = 0` 直接 accept）；
* 相位 2（`i+1`）：当前格必须是 `.b _`，写 `b (v / 2^i % 2)` 并右移；写满 `k` 位后状态值
  `k+1` 即 accept；
* 其余（非位格 / `none` / 扫描撞空白）⇒ reject（写区不足时已写前缀保留）。

只覆盖 k 个位格，`sep` / `hd` / 全长都不动。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteHeadV3TM

open PvsNP.TapeV3

abbrev Γ : Type := Option V3Sym

/-- 状态空间：`0` 扫描，`1..k` 写位（`i+1` 写第 `i` 位），`k+1` accept，`k+2` reject。 -/
abbrev Q (k : ℕ) := Fin (k + 3)

def scanS (k : ℕ) : Q k := ⟨0, by omega⟩
def acceptS (k : ℕ) : Q k := ⟨k + 1, by omega⟩
def rejectS (k : ℕ) : Q k := ⟨k + 2, by omega⟩
/-- 写态（`i ≤ k`）；`i = k` 时与 `acceptS k` 相等。 -/
def writeS (k i : ℕ) (h : i ≤ k) : Q k := ⟨i + 1, by omega⟩

@[simp] theorem scanS_val (k : ℕ) : (scanS k).val = 0 := rfl
@[simp] theorem acceptS_val (k : ℕ) : (acceptS k).val = k + 1 := rfl
@[simp] theorem rejectS_val (k : ℕ) : (rejectS k).val = k + 2 := rfl
@[simp] theorem writeS_val {k i : ℕ} (h : i ≤ k) : (writeS k i h).val = i + 1 := rfl

/-- 带符号写法。 -/
def bitSym (x : ℕ) : Γ := some (V3Sym.b x)

/-- 写态后继（`min` 夹住，定义时无需 `q.val ≤ k` 的证明）。 -/
def bump (k n : ℕ) : Q k :=
  ⟨min (n + 1) (k + 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩

theorem bump_succ (k i : ℕ) (h : i + 1 ≤ k) : bump k (i + 1) = ⟨i + 2, by omega⟩ := by
  unfold bump
  exact Fin.ext (Nat.min_eq_left (by omega))

/-- 第 `i` 位的符号（低位在前）。 -/
def bitAt (v i : ℕ) : Γ := bitSym (v / 2 ^ i % 2)

/-- 转移（见文件头）。 -/
def writeHeadδ (k v : ℕ) (q : Q k) (a : Γ) : Q k × Γ × Dir :=
  if q.val = 0 then
    if a = some V3Sym.hd then
      if k = 0 then (acceptS k, a, Dir.stay)
      else (writeS k 0 (Nat.zero_le k), a, Dir.right)
    else if a = none then (rejectS k, none, Dir.stay)
    else (q, a, Dir.right)
  else if q.val ≤ k then
    match a with
    | some (V3Sym.b _) => (bump k q.val, bitAt v (q.val - 1), Dir.right)
    | _ => (rejectS k, a, Dir.stay)
  else (q, a, Dir.stay)

/-- **写头值机**：把头值格 k 位覆盖成 `bits k v`（低位在前，`sep` 不动）。 -/
def writeHeadTM (k v : ℕ) : TM (Q k) Γ where
  start := scanS k
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := writeHeadδ k v

theorem writeHeadTM_δ (k v : ℕ) : (writeHeadTM k v).δ = writeHeadδ k v := rfl

/-! ## 1. `δ` 化简 -/

theorem δ_scan_pass {k v : ℕ} {q : Q k} (h0 : q.val = 0) {s : V3Sym}
    (hs : s ≠ V3Sym.hd) :
    writeHeadδ k v q (some s) = (q, some s, Dir.right) := by
  have hh : ¬ ((some s : Γ) = some V3Sym.hd) := by simpa using hs
  have hn : ¬ ((some s : Γ) = none) := by simp
  unfold writeHeadδ
  rw [ite_eq_left h0, ite_eq_right hh, ite_eq_right hn]

theorem δ_scan_hd {k v : ℕ} {q : Q k} (h0 : q.val = 0) (hk : k ≠ 0) :
    writeHeadδ k v q (some V3Sym.hd)
      = (writeS k 0 (Nat.zero_le k), some V3Sym.hd, Dir.right) := by
  unfold writeHeadδ
  rw [ite_eq_left h0, ite_eq_left rfl, ite_eq_right hk]

theorem δ_scan_hd_zero {k v : ℕ} {q : Q k} (h0 : q.val = 0) (hk : k = 0) :
    writeHeadδ k v q (some V3Sym.hd) = (acceptS k, some V3Sym.hd, Dir.stay) := by
  unfold writeHeadδ
  rw [ite_eq_left h0, ite_eq_left rfl, ite_eq_left hk]

theorem δ_scan_none {k v : ℕ} {q : Q k} (h0 : q.val = 0) :
    writeHeadδ k v q none = (rejectS k, none, Dir.stay) := by
  have hh : ¬ ((none : Γ) = some V3Sym.hd) := by simp
  unfold writeHeadδ
  rw [ite_eq_left h0, ite_eq_right hh, ite_eq_left rfl]

theorem δ_write {k v : ℕ} {i : ℕ} (hi : i < k) (x : ℕ) :
    writeHeadδ k v (writeS k i (le_of_lt hi)) (some (V3Sym.b x))
      = (⟨i + 2, by omega⟩, bitSym (v / 2 ^ i % 2), Dir.right) := by
  have h0 : ¬ (writeS k i (le_of_lt hi)).val = 0 := by rw [writeS_val]; omega
  have hw : (writeS k i (le_of_lt hi)).val ≤ k := by rw [writeS_val]; omega
  unfold writeHeadδ
  rw [ite_eq_right h0, ite_eq_left hw]
  rw [show (writeS k i (le_of_lt hi)).val = i + 1 from rfl,
    show i + 1 - 1 = i from by omega,
    show bump k (i + 1) = ⟨i + 2, by omega⟩ from bump_succ k i (by omega)]
  rfl

theorem δ_write_bad {k v : ℕ} {i : ℕ} (hi : i < k) {a : Γ}
    (ha : ∀ x, a ≠ some (V3Sym.b x)) :
    writeHeadδ k v (writeS k i (le_of_lt hi)) a = (rejectS k, a, Dir.stay) := by
  have h0 : ¬ (writeS k i (le_of_lt hi)).val = 0 := by rw [writeS_val]; omega
  have hw : (writeS k i (le_of_lt hi)).val ≤ k := by rw [writeS_val]; omega
  unfold writeHeadδ
  rw [ite_eq_right h0, ite_eq_left hw]
  cases a with
  | none => rfl
  | some s =>
      cases s with
      | b x => exact absurd rfl (ha x)
      | sep => rfl
      | hd => rfl
      | start => rfl
      | endCfg => rfl
      | endSt => rfl

theorem δ_halt_accept (k v : ℕ) (a : Γ) :
    writeHeadδ k v (acceptS k) a = (acceptS k, a, Dir.stay) := by
  have h0 : ¬ (acceptS k).val = 0 := by rw [acceptS_val]; omega
  have hw : ¬ (acceptS k).val ≤ k := by rw [acceptS_val]; omega
  unfold writeHeadδ
  rw [ite_eq_right h0, ite_eq_right hw]

theorem δ_halt_reject (k v : ℕ) (a : Γ) :
    writeHeadδ k v (rejectS k) a = (rejectS k, a, Dir.stay) := by
  have h0 : ¬ (rejectS k).val = 0 := by rw [rejectS_val]; omega
  have hw : ¬ (rejectS k).val ≤ k := by rw [rejectS_val]; omega
  unfold writeHeadδ
  rw [ite_eq_right h0, ite_eq_right hw]

/-! ## 2. 停机判定 -/

theorem not_halted_scan {k v : ℕ} {q : Q k} (h0 : q.val = 0) (l : List Γ) (a : Γ)
    (r : List Γ) : ¬ (writeHeadTM k v).halted ⟨q, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · rw [show (⟨q, l, a, r⟩ : Cfg (Q k) Γ).state = q from rfl,
        show (writeHeadTM k v).accept = acceptS k from rfl] at h
    have hv := congrArg Fin.val h
    rw [h0, acceptS_val] at hv; omega
  · rw [show (⟨q, l, a, r⟩ : Cfg (Q k) Γ).state = q from rfl,
        show (writeHeadTM k v).reject = rejectS k from rfl] at h
    have hv := congrArg Fin.val h
    rw [h0, rejectS_val] at hv; omega

theorem not_halted_write {k v : ℕ} {i : ℕ} (hi : i < k) (l : List Γ) (a : Γ)
    (r : List Γ) : ¬ (writeHeadTM k v).halted ⟨writeS k i (le_of_lt hi), l, a, r⟩ := by
  intro h
  rcases h with h | h
  · rw [show (⟨writeS k i (le_of_lt hi), l, a, r⟩ : Cfg (Q k) Γ).state = writeS k i (le_of_lt hi)
        from rfl,
        show (writeHeadTM k v).accept = acceptS k from rfl] at h
    have hv := congrArg Fin.val h
    rw [writeS_val, acceptS_val] at hv; omega
  · rw [show (⟨writeS k i (le_of_lt hi), l, a, r⟩ : Cfg (Q k) Γ).state = writeS k i (le_of_lt hi)
        from rfl,
        show (writeHeadTM k v).reject = rejectS k from rfl] at h
    have hv := congrArg Fin.val h
    rw [writeS_val, rejectS_val] at hv; omega

/-! ## 3. zipper、移动与单步 -/

def headOpt : List Γ → Γ
  | [] => none
  | a :: _ => a

/-- 「剩余带面在右」的配置：头在 `ys` 首格。 -/
def zc (k : ℕ) (q : Q k) (l ys : List Γ) : Cfg (Q k) Γ :=
  ⟨q, l, headOpt ys, ys.tail⟩

/-- `zc` 的展平。 -/
theorem flat_zc (k : ℕ) (q : Q k) (l ys : List Γ) (h : ys ≠ []) :
    (zc k q l ys).left.reverse ++ (zc k q l ys).head :: (zc k q l ys).right
      = l.reverse ++ ys := by
  cases ys with
  | nil => exact absurd rfl h
  | cons a ys' => rfl

theorem move_right {Q' : Type} (M : TM Q' Γ) (hb : M.blank = none) (s : Q')
    (l : List Γ) (a : Γ) (ys : List Γ) :
    M.move s l a ys Dir.right = ⟨s, a :: l, headOpt ys, ys.tail⟩ := by
  cases ys with
  | nil => simp [TM.move, hb, headOpt]
  | cons b ys' => rfl

theorem step_scan {k v : ℕ} {q : Q k} (h0 : q.val = 0) {s : V3Sym}
    (hs : s ≠ V3Sym.hd) (l ys : List Γ) :
    (writeHeadTM k v).step (zc k q l (some s :: ys)) = zc k q (some s :: l) ys := by
  show (writeHeadTM k v).step ⟨q, l, some s, ys⟩ = zc k q (some s :: l) ys
  have hnh : ¬ (writeHeadTM k v).halted ⟨q, l, some s, ys⟩ :=
    not_halted_scan h0 l (some s) ys
  have hδ : (writeHeadTM k v).δ q (some s) = (q, some s, Dir.right) := by
    rw [writeHeadTM_δ]
    exact δ_scan_pass (v := v) h0 hs
  rw [SeqTM.step_def, ite_eq_right hnh, hδ]
  exact move_right (writeHeadTM k v) rfl q l (some s) ys

theorem step_hd {k v : ℕ} (hk : 0 < k) {q : Q k} (h0 : q.val = 0) (l ys : List Γ) :
    (writeHeadTM k v).step (zc k q l (some V3Sym.hd :: ys))
      = zc k (writeS k 0 (Nat.zero_le k)) (some V3Sym.hd :: l) ys := by
  show (writeHeadTM k v).step ⟨q, l, some V3Sym.hd, ys⟩
    = zc k (writeS k 0 (Nat.zero_le k)) (some V3Sym.hd :: l) ys
  have hnh : ¬ (writeHeadTM k v).halted ⟨q, l, some V3Sym.hd, ys⟩ :=
    not_halted_scan h0 l (some V3Sym.hd) ys
  have hδ : (writeHeadTM k v).δ q (some V3Sym.hd) =
      (writeS k 0 (Nat.zero_le k), some V3Sym.hd, Dir.right) := by
    rw [writeHeadTM_δ]
    exact δ_scan_hd (v := v) h0 (by omega)
  rw [SeqTM.step_def, ite_eq_right hnh, hδ]
  exact move_right (writeHeadTM k v) rfl (writeS k 0 (Nat.zero_le k)) l
    (some V3Sym.hd) ys

theorem step_scan_none {k v : ℕ} {q : Q k} (h0 : q.val = 0) (l : List Γ) :
    (writeHeadTM k v).step (zc k q l []) = zc k (rejectS k) l [] := by
  show (writeHeadTM k v).step ⟨q, l, none, []⟩ = zc k (rejectS k) l []
  have hnh : ¬ (writeHeadTM k v).halted ⟨q, l, none, []⟩ := not_halted_scan h0 l none []
  have hδ : (writeHeadTM k v).δ q none = (rejectS k, none, Dir.stay) := by
    rw [writeHeadTM_δ]
    exact δ_scan_none (v := v) h0
  rw [SeqTM.step_def, ite_eq_right hnh, hδ]
  rfl

theorem step_write {k v : ℕ} {i : ℕ} (hi : i < k) (x : ℕ) (l ys : List Γ) :
    (writeHeadTM k v).step (zc k (writeS k i (le_of_lt hi)) l (some (V3Sym.b x) :: ys))
      = zc k ⟨i + 2, by omega⟩ (bitSym (v / 2 ^ i % 2) :: l) ys := by
  show (writeHeadTM k v).step ⟨writeS k i (le_of_lt hi), l, some (V3Sym.b x), ys⟩
    = zc k ⟨i + 2, by omega⟩ (bitSym (v / 2 ^ i % 2) :: l) ys
  have hnh : ¬ (writeHeadTM k v).halted
      ⟨writeS k i (le_of_lt hi), l, some (V3Sym.b x), ys⟩ :=
    not_halted_write hi l (some (V3Sym.b x)) ys
  have hδ : (writeHeadTM k v).δ (writeS k i (le_of_lt hi)) (some (V3Sym.b x)) =
      (⟨i + 2, by omega⟩, bitSym (v / 2 ^ i % 2), Dir.right) := by
    rw [writeHeadTM_δ]
    exact δ_write (v := v) hi x
  rw [SeqTM.step_def, ite_eq_right hnh, hδ]
  exact move_right (writeHeadTM k v) rfl ⟨i + 2, by omega⟩ l
    (bitSym (v / 2 ^ i % 2)) ys

theorem step_write_bad {k v : ℕ} {i : ℕ} (hi : i < k) {a : Γ}
    (ha : ∀ x, a ≠ some (V3Sym.b x)) (l ys : List Γ) :
    (writeHeadTM k v).step (zc k (writeS k i (le_of_lt hi)) l (a :: ys))
      = zc k (rejectS k) l (a :: ys) := by
  show (writeHeadTM k v).step ⟨writeS k i (le_of_lt hi), l, a, ys⟩
    = zc k (rejectS k) l (a :: ys)
  have hnh : ¬ (writeHeadTM k v).halted ⟨writeS k i (le_of_lt hi), l, a, ys⟩ :=
    not_halted_write hi l a ys
  have hδ : (writeHeadTM k v).δ (writeS k i (le_of_lt hi)) a = (rejectS k, a, Dir.stay) := by
    rw [writeHeadTM_δ]
    exact δ_write_bad (v := v) hi ha
  rw [SeqTM.step_def, ite_eq_right hnh, hδ]
  rfl

/-! ## 4. 扫描段整段（`hd` 之前） -/

theorem run_scan (k v : ℕ) (q : Q k) (h0 : q.val = 0) :
    ∀ (xs : List V3Sym) (l rest : List Γ), (∀ x ∈ xs, x ≠ V3Sym.hd) →
      (writeHeadTM k v).run xs.length (zc k q l (xs.map some ++ rest))
        = zc k q (xs.reverse.map some ++ l) rest
  | [], l, rest, _ => rfl
  | s :: xs, l, rest, h => by
      have hs : s ≠ V3Sym.hd := h s (by simp)
      have hxs : ∀ x ∈ xs, x ≠ V3Sym.hd := fun x hx => h x (by simp [hx])
      rw [List.length_cons]
      show (writeHeadTM k v).run xs.length
          ((writeHeadTM k v).step (zc k q l (some s :: (xs.map some ++ rest))))
        = zc k q ((s :: xs).reverse.map some ++ l) rest
      rw [step_scan h0 hs l (xs.map some ++ rest)]
      rw [run_scan k v q h0 xs (some s :: l) rest hxs]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-! ## 5. 写位段整段 -/

theorem bits_getElem (k n j : ℕ) (hj : j < k) :
    (bits k n)[j]'(by rw [bits_length]; exact hj) = n / 2 ^ j % 2 := by
  simp [bits, List.getElem_map, List.getElem_range]

theorem run_write (k v : ℕ) :
    ∀ (i : ℕ) (vs bs : List ℕ) (l rest : List Γ) (hik : i + vs.length ≤ k),
      (∀ j, (hj : j < vs.length) → (vs[j]'hj) = v / 2 ^ (i + j) % 2) →
      (hbs : bs.length = vs.length) →
      (writeHeadTM k v).run vs.length
          (zc k (writeS k i (by omega)) l (bs.map bitSym ++ rest))
        = zc k ⟨i + 1 + vs.length, by omega⟩
            (vs.reverse.map bitSym ++ l) rest
  | i, [], bs, l, rest, hik, _, hbs => by
      cases bs with
      | nil => rfl
      | cons b bs' => simp at hbs
  | i, b :: vs', bs, l, rest, hik, hbit, hbs => by
      cases bs with
      | nil => simp at hbs
      | cons b0 bs' =>
        have hbs' : bs'.length = vs'.length := by simpa using hbs
        have hik' : i < k := by simp only [List.length_cons] at hik; omega
        have hbit0 : b = v / 2 ^ i % 2 := by
          have h1 := hbit 0 (by simp)
          simpa using h1
        have hbits : ∀ j, (hj : j < vs'.length) →
            (vs'[j]'hj) = v / 2 ^ ((i + 1) + j) % 2 := by
          intro j hj
          have h1 := hbit (j + 1) (by simp [hj])
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
        have hik'' : (i + 1) + vs'.length ≤ k := by
          simp only [List.length_cons] at hik; omega
        simp only [List.length_cons]
        rw [TM.run]
        rw [show zc k (writeS k i (by omega)) l ((b0 :: bs').map bitSym ++ rest)
            = zc k (writeS k i (by omega)) l (some (V3Sym.b b0) :: (bs'.map bitSym ++ rest))
          from rfl]
        rw [step_write (v := v) hik' b0 l (bs'.map bitSym ++ rest)]
        rw [hbit0]
        rw [show (⟨i + 2, by omega⟩ : Q k) = writeS k (i + 1) (by omega) from rfl]
        rw [run_write k v (i + 1) vs' bs' (bitSym (v / 2 ^ i % 2) :: l) rest hik'' hbits hbs']
        simp [List.reverse_cons, List.map_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm]

/-! ## 6. 结构层：`hd` 之前的前缀、头值格之后的残余 -/

/-- `hd` 之前的前缀：`start · 左带格…`。 -/
def prehd (k : ℕ) (L : List ℕ) : List V3Sym := V3Sym.start :: cells k L.reverse

/-- 头值格之后的残余：`右带格… · endCfg · 状态格 · endSt`。 -/
def postRest (k : ℕ) (R : List ℕ) (s : ℕ) : List V3Sym :=
  cells k R ++ (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt]))

/-- `hd` 之后的整段：`hd · 头值格 · 残余`。 -/
def posthd (k : ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) : List V3Sym :=
  V3Sym.hd :: (cell k h ++ postRest k R s)

theorem encodeV3_eq (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) :
    encodeV3 k ⟨L, h, R, s⟩ = prehd k L ++ posthd k h R s := by
  simp [prehd, posthd, postRest, encodeV3]

theorem mem_cells {k : ℕ} {vs : List ℕ} {x : V3Sym} (hx : x ∈ cells k vs) :
    (∃ n, x = V3Sym.b n) ∨ x = V3Sym.sep := by
  simp only [cells, List.mem_flatMap] at hx
  obtain ⟨v, -, hx⟩ := hx
  rw [cell_eq] at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨n, rfl⟩
  · exact Or.inr (by simpa using h)

theorem prehd_scan (k : ℕ) (L : List ℕ) : ∀ x ∈ prehd k L, x ≠ V3Sym.hd := by
  intro x hx
  simp only [prehd, List.mem_cons] at hx
  rcases hx with rfl | hx
  · intro h; cases h
  · rcases mem_cells hx with ⟨n, rfl⟩ | rfl
    · exact TapeV3.b_ne_hd n
    · exact TapeV3.sep_ne_hd

theorem prehd_length (k : ℕ) (L : List ℕ) :
    (prehd k L).length = L.length * (k + 1) + 1 := by
  simp [prehd, cells_length]

/-- 标准入口：整条 `encodeV3` 带子、读头在 `start`。 -/
def initCfg (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) (tail : List Γ) : Cfg (Q k) Γ :=
  zc k (scanS k) [] ((encodeV3 k ⟨L, h, R, s⟩).map some ++ tail)

/-- `sep` 起头、头值格之后的残余符号串。 -/
def restAfter (k : ℕ) (R : List ℕ) (s : ℕ) (tail : List Γ) : List Γ :=
  (postRest k R s).map some ++ tail

theorem posthd_map (k : ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) (tail : List Γ) :
    (posthd k h R s).map some ++ tail
      = some V3Sym.hd :: ((bits k h).map bitSym ++
          (some V3Sym.sep :: restAfter k R s tail)) := by
  simp [posthd, postRest, restAfter, cell_eq, bitSym, List.map_append, List.append_assoc]

theorem restAfter_ne_nil (k : ℕ) (R : List ℕ) (s : ℕ) (tail : List Γ) :
    restAfter k R s tail ≠ [] := by
  simp [restAfter, postRest]

/-! ## 7. 主运行定理 -/

/-- `writeHeadV3TM` 跑完的配置（`d + 1 + k` 步）。 -/
def runW (k v : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) (tail : List Γ) : Cfg (Q k) Γ :=
  (writeHeadTM k v).run ((prehd k L).length + 1 + (bits k v).length)
    (initCfg k L h R s tail)

theorem writeHeadV3_run (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ) :
    (runW k v L h R s tail).state = acceptS k ∧
    (runW k v L h R s tail).left.reverse ++ (runW k v L h R s tail).head ::
        (runW k v L h R s tail).right
      = (encodeV3 k ⟨L, v, R, s⟩).map some ++ tail := by
  have hinit : initCfg k L h R s tail
      = zc k (scanS k) [] ((prehd k L).map some ++ ((posthd k h R s).map some ++ tail)) := by
    show zc k (scanS k) [] ((encodeV3 k ⟨L, h, R, s⟩).map some ++ tail) = _
    rw [encodeV3_eq k L h R s, List.map_append, List.append_assoc]
  unfold runW
  rw [hinit]
  have hscan := run_scan k v (scanS k) (by simp) (prehd k L) []
    ((posthd k h R s).map some ++ tail) (prehd_scan k L)
  rw [List.append_nil] at hscan
  rw [posthd_map k h R s tail] at hscan
  rw [show (prehd k L).length + 1 + (bits k v).length
      = (prehd k L).length + (1 + (bits k v).length) from by omega,
    TM.run_add (m := (prehd k L).length)]
  rw [posthd_map k h R s tail]
  rw [hscan]
  have hY : (bits k h).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail)
      = (bits k h).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail) := rfl
  have hstep1 : (writeHeadTM k v).run 1
      (zc k (scanS k) ((prehd k L).reverse.map some)
        (some V3Sym.hd :: ((bits k h).map bitSym ++
          (some V3Sym.sep :: restAfter k R s tail))))
      = zc k (writeS k 0 (Nat.zero_le k))
          (some V3Sym.hd :: (prehd k L).reverse.map some)
          ((bits k h).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail)) := by
    simp only [TM.run]
    rw [step_hd (v := v) hk (by simp) _ _]
  rw [TM.run_add (m := 1) (n := (bits k v).length), hstep1]
  have hbits : ∀ j, (hj : j < (bits k v).length) →
      (bits k v)[j]'hj = v / 2 ^ (0 + j) % 2 := by
    intro j hj
    rw [bits_getElem k v j (by simpa [bits_length] using hj)]
    simp
  have hrun := run_write k v 0 (bits k v) (bits k h)
      (some V3Sym.hd :: (prehd k L).reverse.map some)
      (some V3Sym.sep :: restAfter k R s tail) (by simp [bits_length])
      hbits (by simp [bits_length])
  rw [hrun]
  constructor
  · refine Fin.ext ?_
    show 0 + 1 + (bits k v).length = (acceptS k).val
    rw [acceptS_val, bits_length]
    omega
  · rw [flat_zc k _ _ _ (by simp)]
    simp [prehd, restAfter, postRest, bitSym, encodeV3, cell_eq, List.reverse_cons,
      List.reverse_append, List.map_reverse, List.map_append, List.map_map,
      List.append_assoc, List.reverse_reverse]

/-! ## 8. cells 不变 -/

theorem writeHeadV3_cells_eq (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ) :
    (runW k v L h R s tail).left.reverse ++ (runW k v L h R s tail).head ::
        (runW k v L h R s tail).right
      = (V3Sym.start :: (cells k L.reverse ++
          (V3Sym.hd :: ((bits k v).map V3Sym.b ++
            (V3Sym.sep :: (cells k R ++
              (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt])))))))).map some ++ tail := by
  rw [(writeHeadV3_run k v hk L h R s tail).2]
  simp [encodeV3, cell_eq]

/-! ## 9. 与读回端点的对接（`TapeV3.readCells` 层）

`ReadHeadV3TM` 本轮在别线仍在改动、其 olean 暂不可用，故这里用 `TapeV3` 自带的
单元格解码器 `readCells` 给出等价且有内容的「读回」：写出的头值格单独解码仍得 `v`。 -/

theorem writeHeadV3_readback (k v : ℕ) (hv : v < 2 ^ k) (R : List ℕ) (s : ℕ)
    (hR : ∀ u ∈ R, u < 2 ^ k) :
    readCells k [] [] (cell k v ++ postRest k R s)
      = some (v :: R, V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt])) := by
  rw [cell_eq, postRest, List.append_assoc, List.singleton_append]
  rw [readCells_cell k [] [] (bits k v)
      (cells k R ++ (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt]))) (by simp [bits_length])]
  rw [show ([] : List ℕ) ++ [bitsVal (([] : List ℕ) ++ bits k v)] = [v] by
    simp [bitsVal_bits k v hv]]
  rw [readCells_cells k R hR [v]]
  simp [readCells]

theorem writeHeadV3_align (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ)
    (hv : v < 2 ^ k) (hR : ∀ u ∈ R, u < 2 ^ k) :
    ((runW k v L h R s tail).left.reverse ++ (runW k v L h R s tail).head ::
        (runW k v L h R s tail).right
      = (encodeV3 k ⟨L, v, R, s⟩).map some ++ tail) ∧
    readCells k [] [] (cell k v ++ postRest k R s)
      = some (v :: R, V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt])) :=
  ⟨(writeHeadV3_run k v hk L h R s tail).2, writeHeadV3_readback k v hv R s hR⟩

/-! ## 10. `SeqTM.WF` -/

theorem writeHeadV3_wf (k v : ℕ) : SeqTM.WF (writeHeadTM k v) := by
  intro q a hq
  rcases hq with h | h
  · subst h
    exact δ_halt_accept k v a
  · subst h
    exact δ_halt_reject k v a

/-! ## 11. decide 小测：k = 2、v = 3（`bits 2 3 = [1,1]`） -/

/-- 入口带：`start hd b0 b0 sep endCfg b0 b0 sep endSt`，1 步到 `hd`，1 步进格，2 步写位。 -/
example :
    ((writeHeadTM 2 3).run 4 (initCfg 2 [] 0 [] 0 [])).state = acceptS 2 := by decide

example :
    ((writeHeadTM 2 3).run 4 (initCfg 2 [] 0 [] 0 [])).left.reverse ++
        ((writeHeadTM 2 3).run 4 (initCfg 2 [] 0 [] 0 [])).head ::
        ((writeHeadTM 2 3).run 4 (initCfg 2 [] 0 [] 0 [])).right
      = [some V3Sym.start, some V3Sym.hd, some (V3Sym.b 1), some (V3Sym.b 1),
          some V3Sym.sep, some V3Sym.endCfg, some (V3Sym.b 0), some (V3Sym.b 0),
          some V3Sym.sep, some V3Sym.endSt] := by decide

/-! ## 12. 公理表 -/

#print axioms PvsNP.WriteHeadV3TM.writeHeadV3_run
#print axioms PvsNP.WriteHeadV3TM.writeHeadV3_cells_eq
#print axioms PvsNP.WriteHeadV3TM.writeHeadV3_align
#print axioms PvsNP.WriteHeadV3TM.writeHeadV3_readback
#print axioms PvsNP.WriteHeadV3TM.writeHeadV3_wf

end WriteHeadV3TM
end PvsNP
