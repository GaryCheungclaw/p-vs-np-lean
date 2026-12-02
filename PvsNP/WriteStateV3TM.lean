import PvsNP.TapeV3
import PvsNP.SeqTM

/-!
# L7e · V3 上的写状态机 `writeStateV3TM`（低位在前，等宽覆盖）

交接卡：`CARD_L7e_V3写状态.md`。

布局（`TapeV3`）：

```
start · 左带格… · hd · cell k c.head · 右带格… · endCfg · cell k c.st · endSt
```

`cell k n = blk k n ++ [sep]`，`blk k n = (bits k n).map V3Sym.b`，
`bits k n = [n % 2, n / 2 % 2, …]`（**本机假定：低位在前**，L7a 定案）。

## 机器（`Fin (k+4)`，状态里没有 List）

* `0`：扫描态，右移穿过 `start / b _ / sep / hd`，撞 `endCfg` 后一步进入格首；
* `1 … k`：写态，在第 `i-1` 格写 `bitAt k s (i-1) = s / 2^(i-1) % 2`，右移；
  第 `k` 次写之后状态值 `k+1` 就是检查态 `checkS`；
* `k+1`：检查态，读到 `sep` ⇒ accept（stay），否则 reject（stay）；
* `k+2`：accept；`k+3`：reject（写区不足：格不是 `b _`，一步 reject，部分写保留前缀）。

`δ` 依赖 `s`（每台机器只写一个固定的 `s`，不是状态里的数据），故状态里不存值、
不存位索引、没有 List。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteStateV3TM

open PvsNP.TapeV3

abbrev Γ : Type := Option V3Sym

/-- 状态空间：`0` 扫描，`1..k` 写位，`k+1` 检查 `sep`，`k+2` accept，`k+3` reject。 -/
abbrev Q (k : ℕ) := Fin (k + 4)

def scanS (k : ℕ) : Q k := ⟨0, by have hk := k; omega⟩
def checkS (k : ℕ) : Q k := ⟨k + 1, by omega⟩
def acceptS (k : ℕ) : Q k := ⟨k + 2, by omega⟩
def rejectS (k : ℕ) : Q k := ⟨k + 3, by omega⟩
/-- 写态（`i ≤ k`）：`i` 是下一个要写的位下标。`i = k` 时等于 `checkS`。 -/
def writeS (k i : ℕ) (h : i ≤ k) : Q k := ⟨i + 1, Nat.succ_lt_succ (by omega)⟩

@[simp] theorem scanS_val (k : ℕ) : (scanS k).val = 0 := rfl
@[simp] theorem checkS_val (k : ℕ) : (checkS k).val = k + 1 := rfl
@[simp] theorem acceptS_val (k : ℕ) : (acceptS k).val = k + 2 := rfl
@[simp] theorem rejectS_val (k : ℕ) : (rejectS k).val = k + 3 := rfl
@[simp] theorem writeS_val {k i : ℕ} (h : i ≤ k) : (writeS k i h).val = i + 1 := rfl

/-- 位 `i`（低位在前）：`s / 2^i % 2`。 -/
def bitAt (_k s i : ℕ) : ℕ := s / 2 ^ i % 2

/-- 转移函数（见文件头）。 -/
def writeStateδ (k s : ℕ) (q : Q k) (a : Γ) : Q k × Γ × Dir :=
  if h0 : q.val = 0 then
    match a with
    | some V3Sym.endCfg => (writeS k 0 (Nat.zero_le k), a, Dir.right)
    | none => (rejectS k, none, Dir.stay)
    | some _ => (q, a, Dir.right)
  else if hc : q.val = k + 1 then
    match a with
    | some V3Sym.sep => (acceptS k, a, Dir.stay)
    | _ => (rejectS k, a, Dir.stay)
  else if hw : q.val ≤ k then
    match a with
    | some (V3Sym.b _) =>
        (⟨q.val + 1, by omega⟩, some (V3Sym.b (bitAt k s (q.val - 1))), Dir.right)
    | _ => (rejectS k, a, Dir.stay)
  else (q, a, Dir.stay)

/-- **写状态机**：把 `endCfg` 右侧 k 位等宽覆盖成低位在前的 `bits k s`，再检查 `sep`。 -/
def writeStateV3TM (k s : ℕ) : TM (Q k) Γ where
  start := scanS k
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := writeStateδ k s

/-! ## 1. `δ` 的化简 -/

theorem δ_scan_endCfg {k s : ℕ} :
    writeStateδ k s (scanS k) (some V3Sym.endCfg)
      = (writeS k 0 (Nat.zero_le k), some V3Sym.endCfg, Dir.right) := by
  simp [writeStateδ, scanS]

theorem δ_scan_none {k s : ℕ} :
    writeStateδ k s (scanS k) none = (rejectS k, none, Dir.stay) := by
  simp [writeStateδ, scanS]

/-- 扫描段可安全右移的符号类（`endCfg` 不在内：它是转弯点）。 -/
def ScanPass (x : V3Sym) : Prop :=
  x = V3Sym.start ∨ (∃ n, x = V3Sym.b n) ∨ x = V3Sym.sep ∨ x = V3Sym.hd

theorem δ_scan_some {k s : ℕ} {x : V3Sym} (hx : x ≠ V3Sym.endCfg) :
    writeStateδ k s (scanS k) (some x) = (scanS k, some x, Dir.right) := by
  cases x with
  | endCfg => exact absurd rfl hx
  | b n => simp [writeStateδ, scanS]
  | sep => simp [writeStateδ, scanS]
  | hd => simp [writeStateδ, scanS]
  | start => simp [writeStateδ, scanS]
  | endSt => simp [writeStateδ, scanS]

theorem δ_scan_pass {k s : ℕ} {x : V3Sym} (h : ScanPass x) :
    writeStateδ k s (scanS k) (some x) = (scanS k, some x, Dir.right) := by
  rcases h with rfl | ⟨n, rfl⟩ | rfl | rfl <;> simp [writeStateδ, scanS]

theorem δ_check_sep {k s : ℕ} :
    writeStateδ k s (checkS k) (some V3Sym.sep)
      = (acceptS k, some V3Sym.sep, Dir.stay) := by
  simp [writeStateδ, checkS]

theorem δ_check_bad {k s : ℕ} {a : Γ} (ha : a ≠ some V3Sym.sep) :
    writeStateδ k s (checkS k) a = (rejectS k, a, Dir.stay) := by
  cases a with
  | none => simp [writeStateδ, checkS]
  | some x =>
      cases x with
      | sep => exact absurd rfl ha
      | b n => simp [writeStateδ, checkS]
      | hd => simp [writeStateδ, checkS]
      | start => simp [writeStateδ, checkS]
      | endCfg => simp [writeStateδ, checkS]
      | endSt => simp [writeStateδ, checkS]

theorem δ_write {k s : ℕ} {i : ℕ} (hi : i < k) (b : ℕ) :
    writeStateδ k s (writeS k i (le_of_lt hi)) (some (V3Sym.b b))
      = (writeS k (i + 1) (Nat.succ_le_of_lt hi),
          some (V3Sym.b (bitAt k s i)), Dir.right) := by
  unfold writeStateδ
  have h0 : ¬ ((writeS k i (le_of_lt hi)).val = 0) := by simp
  have hc : ¬ ((writeS k i (le_of_lt hi)).val = k + 1) := by
    simp only [writeS_val]; omega
  have hw : (writeS k i (le_of_lt hi)).val ≤ k := Nat.succ_le_of_lt hi
  have hv : (writeS k i (le_of_lt hi)).val - 1 = i := by
    simp only [writeS_val]; omega
  rw [dite_eq_right h0, dite_eq_right hc, dite_eq_left hw]
  simp [writeS]

theorem δ_write_bad {k s : ℕ} {i : ℕ} (hi : i < k) {a : Γ}
    (ha : ∀ b, a ≠ some (V3Sym.b b)) :
    writeStateδ k s (writeS k i (le_of_lt hi)) a = (rejectS k, a, Dir.stay) := by
  unfold writeStateδ
  have h0 : ¬ ((writeS k i (le_of_lt hi)).val = 0) := by simp
  have hc : ¬ ((writeS k i (le_of_lt hi)).val = k + 1) := by
    simp only [writeS_val]; omega
  have hw : (writeS k i (le_of_lt hi)).val ≤ k := Nat.succ_le_of_lt hi
  rw [dite_eq_right h0, dite_eq_right hc, dite_eq_left hw]
  cases a with
  | none => rfl
  | some x =>
      cases x with
      | b n => exact absurd rfl (ha n)
      | sep => rfl
      | hd => rfl
      | start => rfl
      | endCfg => rfl
      | endSt => rfl

/-! ## 2. 停机判定 -/

theorem not_halted_scan {k s : ℕ} (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (writeStateV3TM k s).halted ⟨scanS k, l, a, r⟩ := by
  rintro (h | h) <;>
    exact absurd h (by simp [writeStateV3TM, scanS, acceptS, rejectS])

theorem not_halted_write {k s : ℕ} {i : ℕ} (hi : i < k) (l : List Γ) (a : Γ)
    (r : List Γ) : ¬ (writeStateV3TM k s).halted ⟨writeS k i (le_of_lt hi), l, a, r⟩ := by
  rintro (h | h) <;>
    exact absurd h (by simp [writeStateV3TM, writeS, acceptS, rejectS]; omega)

theorem not_halted_check {k s : ℕ} (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (writeStateV3TM k s).halted ⟨checkS k, l, a, r⟩ := by
  rintro (h | h) <;>
    exact absurd h (by simp [writeStateV3TM, checkS, acceptS, rejectS])

/-! ## 3. zipper、移动与单步 -/

def headOpt : List Γ → Γ
  | [] => none
  | a :: _ => a

/-- 「剩余带面在右」的配置。 -/
def zc (k : ℕ) (q : Q k) (l ys : List Γ) : Cfg (Q k) Γ :=
  ⟨q, l, headOpt ys, ys.tail⟩

@[simp] theorem zc_state (k q l ys) : (zc k q l ys).state = q := rfl
@[simp] theorem zc_left (k q l ys) : (zc k q l ys).left = l := rfl
@[simp] theorem zc_right (k q l ys) : (zc k q l ys).right = ys.tail := rfl
@[simp] theorem zc_head_cons (k q l a ys) : (zc k q l (a :: ys)).head = a := rfl
@[simp] theorem zc_head_nil (k q l) : (zc k q l []).head = none := rfl

theorem move_right (k s : ℕ) (q : Q k) (l : List Γ) (a : Γ) (ys : List Γ) :
    (writeStateV3TM k s).move q l a ys Dir.right
      = ⟨q, a :: l, headOpt ys, ys.tail⟩ := by
  cases ys with
  | nil => rfl
  | cons b ys' => rfl

theorem step_scan {k s : ℕ} {x : V3Sym} (hx : ScanPass x) (l ys : List Γ) :
    (writeStateV3TM k s).step ⟨scanS k, l, some x, ys⟩
      = zc k (scanS k) (some x :: l) ys := by
  have hnh : ¬ (writeStateV3TM k s).halted ⟨scanS k, l, some x, ys⟩ :=
    not_halted_scan (k := k) (s := s) l _ ys
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (writeStateV3TM k s).δ (scanS k) (some x) = (scanS k, some x, Dir.right) from
      δ_scan_pass (k := k) (s := s) hx]
  exact move_right k s (scanS k) l (some x) ys

theorem step_enter (k s : ℕ) (l ys : List Γ) :
    (writeStateV3TM k s).step ⟨scanS k, l, some V3Sym.endCfg, ys⟩
      = zc k (writeS k 0 (Nat.zero_le k)) (some V3Sym.endCfg :: l) ys := by
  have hnh : ¬ (writeStateV3TM k s).halted ⟨scanS k, l, some V3Sym.endCfg, ys⟩ :=
    not_halted_scan (k := k) (s := s) l _ ys
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (writeStateV3TM k s).δ (scanS k) (some V3Sym.endCfg) =
      (writeS k 0 (Nat.zero_le k), some V3Sym.endCfg, Dir.right) from δ_scan_endCfg (k := k) (s := s)]
  exact move_right k s (writeS k 0 (Nat.zero_le k)) l (some V3Sym.endCfg) ys

theorem step_scan_none (k s : ℕ) (l : List Γ) :
    (writeStateV3TM k s).step ⟨scanS k, l, none, []⟩
      = ⟨rejectS k, l, none, []⟩ := by
  have hnh : ¬ (writeStateV3TM k s).halted ⟨scanS k, l, none, []⟩ :=
    not_halted_scan (k := k) (s := s) l _ []
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (writeStateV3TM k s).δ (scanS k) none = (rejectS k, none, Dir.stay) from
      δ_scan_none (k := k) (s := s)]
  rfl

theorem step_enter_zc (k s : ℕ) (l ys : List Γ) :
    (writeStateV3TM k s).step (zc k (scanS k) l (some V3Sym.endCfg :: ys))
      = zc k (writeS k 0 (Nat.zero_le k)) (some V3Sym.endCfg :: l) ys := by
  show (writeStateV3TM k s).step ⟨scanS k, l, some V3Sym.endCfg, ys⟩ = _
  exact step_enter k s l ys

theorem step_write {k s : ℕ} {i : ℕ} (hi : i < k) (b : ℕ) (l ys : List Γ) :
    (writeStateV3TM k s).step
        ⟨writeS k i (le_of_lt hi), l, some (V3Sym.b b), ys⟩
      = zc k (writeS k (i + 1) (Nat.succ_le_of_lt hi))
          (some (V3Sym.b (bitAt k s i)) :: l) ys := by
  have hnh : ¬ (writeStateV3TM k s).halted
    ⟨writeS k i (le_of_lt hi), l, some (V3Sym.b b), ys⟩ :=
    not_halted_write (s := s) hi l _ ys
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (writeStateV3TM k s).δ (writeS k i (le_of_lt hi)) (some (V3Sym.b b))
      = (writeS k (i + 1) (Nat.succ_le_of_lt hi),
          some (V3Sym.b (bitAt k s i)), Dir.right) from δ_write (k := k) (s := s) hi b]
  exact move_right k s (writeS k (i + 1) (Nat.succ_le_of_lt hi)) l
    (some (V3Sym.b (bitAt k s i))) ys

theorem step_check_sep (k s : ℕ) (l ys : List Γ) :
    (writeStateV3TM k s).step ⟨checkS k, l, some V3Sym.sep, ys⟩
      = ⟨acceptS k, l, some V3Sym.sep, ys⟩ := by
  have hnh : ¬ (writeStateV3TM k s).halted ⟨checkS k, l, some V3Sym.sep, ys⟩ :=
    not_halted_check (k := k) (s := s) l _ ys
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (writeStateV3TM k s).δ (checkS k) (some V3Sym.sep) =
      (acceptS k, some V3Sym.sep, Dir.stay) from δ_check_sep (k := k) (s := s)]
  rfl

theorem step_check_zc (k s : ℕ) (l ys : List Γ) :
    (writeStateV3TM k s).step (zc k (checkS k) l (some V3Sym.sep :: ys))
      = zc k (acceptS k) l (some V3Sym.sep :: ys) := by
  show (writeStateV3TM k s).step ⟨checkS k, l, some V3Sym.sep, ys⟩
    = ⟨acceptS k, l, some V3Sym.sep, ys⟩
  rw [step_check_sep]

/-! ## 4. 扫描段整段 -/

theorem run_scan (k s : ℕ) :
    ∀ (xs : List V3Sym) (l rest : List Γ),
      (∀ x ∈ xs, ScanPass x) →
      (writeStateV3TM k s).run xs.length (zc k (scanS k) l (xs.map some ++ rest))
        = zc k (scanS k) (xs.reverse.map some ++ l) rest
  | [], l, rest, _ => rfl
  | x :: xs, l, rest, h => by
      have hx : ScanPass x := h x (by simp)
      have hxs : ∀ y ∈ xs, ScanPass y := fun y hy => h y (by simp [hy])
      rw [List.length_cons]
      simp only [TM.run, List.map_cons, List.cons_append]
      show (writeStateV3TM k s).run xs.length
          ((writeStateV3TM k s).step ⟨scanS k, l, some x, xs.map some ++ rest⟩)
        = zc k (scanS k) ((x :: xs).reverse.map some ++ l) rest
      rw [step_scan hx l (xs.map some ++ rest), run_scan k s xs (some x :: l) rest hxs]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-! ## 5. 位串与写段 -/

/-- `bits k s` 的第 `i` 位就是 `bitAt k s i`（同一公式）。 -/
theorem bits_getElem (k s i : ℕ) (hi : i < k) :
    (bits k s)[i]'(by simpa [bits_length] using hi) = bitAt k s i := by
  simp [bits, bitAt, List.getElem_map, List.getElem_range]

theorem bits_drop_succ (k s i : ℕ) (hi : i < k) :
    (bits k s).drop i = bitAt k s i :: (bits k s).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa [bits_length] using hi)]
  rw [bits_getElem k s i hi]

/-- 连写 `X.length` 位（从位下标 `i` 开始，低位在前），头始终只吃 `b _`。 -/
theorem run_write (k s : ℕ) :
    ∀ (i : ℕ) (hi : i ≤ k) (X : List ℕ) (l rest : List Γ),
      X.length = k - i →
      (writeStateV3TM k s).run X.length
          (zc k (writeS k i hi) l (X.map (fun x => some (V3Sym.b x)) ++ rest))
        = zc k ⟨k + 1, by omega⟩
            (((bits k s).drop i).reverse.map (fun b => some (V3Sym.b b)) ++ l) rest
  | i, hi, [], l, rest, hlen => by
      have hik : k = i := le_antisymm (Nat.sub_eq_zero_iff_le.mp (by simpa using hlen.symm)) hi
      subst hik
      have hdrop : (bits k s).drop k = [] :=
        List.drop_eq_nil_of_le (by simp [bits_length])
      simp [writeS, hdrop]
      rfl
  | i, hi, x :: X, l, rest, hlen => by
      have hlen0 : X.length + 1 = k - i := by simpa using hlen
      have hki : k - i = X.length + 1 := hlen0.symm
      have hik : i < k := by
        apply Nat.lt_of_sub_pos
        rw [hki]; omega
      have hlen' : X.length = k - (i + 1) := by
        rw [Nat.sub_succ, hki]; simp
      rw [List.length_cons, show X.length + 1 = 1 + X.length from by omega,
        TM.run_add (m := 1) (n := X.length)]
      rw [show (writeStateV3TM k s).run 1
            (zc k (writeS k i hi) l
              ((x :: X).map (fun y => some (V3Sym.b y)) ++ rest))
          = (writeStateV3TM k s).step
            (zc k (writeS k i hi) l
              ((x :: X).map (fun y => some (V3Sym.b y)) ++ rest)) from rfl]
      rw [show (x :: X).map (fun y => some (V3Sym.b y)) ++ rest
          = some (V3Sym.b x) :: (X.map (fun y => some (V3Sym.b y)) ++ rest) from rfl]
      show (writeStateV3TM k s).run X.length
          ((writeStateV3TM k s).step
            ⟨writeS k i hi, l, some (V3Sym.b x),
              X.map (fun y => some (V3Sym.b y)) ++ rest⟩)
        = zc k ⟨k + 1, by omega⟩
            (((bits k s).drop i).reverse.map (fun b => some (V3Sym.b b)) ++ l) rest
      rw [step_write hik x l (X.map (fun y => some (V3Sym.b y)) ++ rest)]
      rw [run_write k s (i + 1) (Nat.succ_le_of_lt hik) X
        (some (V3Sym.b (bitAt k s i)) :: l) rest hlen']
      rw [bits_drop_succ k s i hik]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- `run_write` 的 `i = 0` 专用版：跑 `k` 步写满一格。 -/
theorem run_write_k (k s : ℕ) (X : List ℕ) (l rest : List Γ) (hX : X.length = k) :
    (writeStateV3TM k s).run k
        (zc k (writeS k 0 (Nat.zero_le k)) l
          (X.map (fun x => some (V3Sym.b x)) ++ rest))
      = zc k (checkS k) ((bits k s).reverse.map (fun b => some (V3Sym.b b)) ++ l) rest := by
  simpa [hX, checkS] using run_write k s 0 (Nat.zero_le k) X l rest hX

/-! ## 6. 入口、整段 run、带子不变 -/

/-- 老内容 `old`（长度 k，值随意，反正会被覆盖）。 -/
def initCfg (k : ℕ) (pre : List V3Sym) (old : List ℕ) (rest : List Γ) : Cfg (Q k) Γ :=
  zc k (scanS k) [] (pre.map some ++
    (some V3Sym.endCfg ::
      (old.map (fun x => some (V3Sym.b x)) ++ (some V3Sym.sep :: rest))))

/-- **主定理**：扫描 `pre` + 进入 + 写 k 位 + 检查 `sep` = `pre.length + k + 2` 步，
终态 accept，`endCfg` 右侧恰为 `cell k s`。 -/
theorem writeStateV3_run (k s : ℕ) (pre : List V3Sym) (old : List ℕ)
    (rest : List Γ) (hpre : ∀ x ∈ pre, ScanPass x) (hold : old.length = k) :
    (writeStateV3TM k s).run (pre.length + k + 2) (initCfg k pre old rest)
      = zc k (acceptS k)
          ((bits k s).reverse.map (fun b => some (V3Sym.b b)) ++
            (some V3Sym.endCfg :: pre.reverse.map some))
          (some V3Sym.sep :: rest) := by
  have hrest : old.map (fun x => some (V3Sym.b x)) ++ (some V3Sym.sep :: rest)
      = old.map (fun x => some (V3Sym.b x)) ++ (some V3Sym.sep :: rest) := rfl
  rw [show pre.length + k + 2 = pre.length + (1 + (k + 1)) from by omega,
    TM.run_add (m := pre.length) (n := 1 + (k + 1))]
  rw [show initCfg k pre old rest
      = zc k (scanS k) [] (pre.map some ++
          (some V3Sym.endCfg ::
            (old.map (fun x => some (V3Sym.b x)) ++ (some V3Sym.sep :: rest)))) from rfl]
  rw [run_scan k s pre [] _ hpre, List.append_nil]
  rw [TM.run_add (m := 1) (n := k + 1)]
  rw [show (writeStateV3TM k s).run 1
        (zc k (scanS k) (pre.reverse.map some)
          (some V3Sym.endCfg ::
            (old.map (fun x => some (V3Sym.b x)) ++ (some V3Sym.sep :: rest))))
      = (writeStateV3TM k s).step
        (zc k (scanS k) (pre.reverse.map some)
          (some V3Sym.endCfg ::
            (old.map (fun x => some (V3Sym.b x)) ++ (some V3Sym.sep :: rest)))) from rfl]
  rw [step_enter_zc]
  rw [TM.run_add (m := k) (n := 1)]
  rw [run_write_k k s old (some V3Sym.endCfg :: pre.reverse.map some)
    (some V3Sym.sep :: rest) hold]
  rw [show (writeStateV3TM k s).run 1
        (zc k (checkS k)
          ((bits k s).reverse.map (fun b => some (V3Sym.b b)) ++
            (some V3Sym.endCfg :: pre.reverse.map some))
          (some V3Sym.sep :: rest))
      = (writeStateV3TM k s).step
        (zc k (checkS k)
          ((bits k s).reverse.map (fun b => some (V3Sym.b b)) ++
            (some V3Sym.endCfg :: pre.reverse.map some))
          (some V3Sym.sep :: rest)) from rfl]
  rw [step_check_zc]

/-- **带面不变**：只有 `endCfg` 右侧那格被换成 `cell k s`，其余逐字不动。 -/
theorem writeStateV3_cells_eq (k s : ℕ) (pre : List V3Sym) (old : List ℕ)
    (rest : List Γ) (hpre : ∀ x ∈ pre, ScanPass x) (hold : old.length = k) :
    let c := (writeStateV3TM k s).run (pre.length + k + 2) (initCfg k pre old rest)
    c.left.reverse ++ c.head :: c.right
      = pre.map some ++ (some V3Sym.endCfg :: ((cell k s).map some ++ rest)) := by
  rw [writeStateV3_run k s pre old rest hpre hold]
  show (((bits k s).reverse.map (fun b => some (V3Sym.b b)) ++
      (some V3Sym.endCfg :: pre.reverse.map some)).reverse ++
    (some V3Sym.sep :: rest))
    = pre.map some ++ (some V3Sym.endCfg :: ((cell k s).map some ++ rest))
  simp [cell_eq, List.reverse_append, List.map_append, List.append_assoc]

/-! ## 7. 往返对齐（`writeStateV3_align`）

交接卡要求「写 s 再读回 s」。但 `PvsNP/ReadStateV3TM.lean` 目前不存在
（`ls PvsNP/ | grep V3` 只有读头值机 `ReadHeadV3TM` 与写头机 `WriteHeadV3TM`），
故本卡按卡面「不存在就跳过并说明」处理：`writeStateV3_align` 本轮不立，
待 `ReadStateV3TM` 落地后另起一条线接它。 -/

/-! ## 8. `SeqTM.WF` -/

theorem writeState_wf (k s : ℕ) : SeqTM.WF (writeStateV3TM k s) := by
  intro q a hq
  rcases hq with h | h
  · subst h
    have h0 : (acceptS k).val ≠ 0 := by simp [acceptS]
    have hc : (acceptS k).val ≠ k + 1 := by simp [acceptS]
    have hw : ¬ (acceptS k).val ≤ k := by simp [acceptS]
    simp [writeStateV3TM, writeStateδ]
  · subst h
    have h0 : (rejectS k).val ≠ 0 := by simp [rejectS]
    have hc : (rejectS k).val ≠ k + 1 := by simp [rejectS]
    have hw : ¬ (rejectS k).val ≤ k := by simp [rejectS]
    simp [writeStateV3TM, writeStateδ]

/-! ## 9. decide 小测：k = 2、s = 1（位 `[1,0]`，非回文） -/

/-- `endCfg` 后老内容 `00`，扫描 1 步 + 写 2 位 + 检查 1 步 = 5 步后 accept。 -/
example :
    ((writeStateV3TM 2 1).run 5
      ⟨⟨0, by decide⟩, [], some V3Sym.start,
        [some V3Sym.endCfg, some (V3Sym.b 0), some (V3Sym.b 0),
          some V3Sym.sep, some V3Sym.endSt]⟩).state
      = acceptS 2 := by decide

/-- 写入的位：最近格在前 = `[b 0, b 1]`（低位在前 ⇒ 反向视角），前面是 `endCfg, start`。 -/
example :
    ((writeStateV3TM 2 1).run 5
      ⟨⟨0, by decide⟩, [], some V3Sym.start,
        [some V3Sym.endCfg, some (V3Sym.b 0), some (V3Sym.b 0),
          some V3Sym.sep, some V3Sym.endSt]⟩).left
      = [some (V3Sym.b 0), some (V3Sym.b 1), some V3Sym.endCfg, some V3Sym.start] := by
  decide

/-- 带子（展平）恰好变成 `start · endCfg · b0 b1 sep · endSt` = `start · endCfg · cell 2 1 · endSt`。 -/
example :
    let c := (writeStateV3TM 2 1).run 5
      ⟨⟨0, by decide⟩, [], some V3Sym.start,
        [some V3Sym.endCfg, some (V3Sym.b 0), some (V3Sym.b 0),
          some V3Sym.sep, some V3Sym.endSt]⟩
    c.left.reverse ++ c.head :: c.right
      = [some V3Sym.start, some V3Sym.endCfg, some (V3Sym.b 1), some (V3Sym.b 0),
          some V3Sym.sep, some V3Sym.endSt] := by
  decide

/-! ## 10. 公理表 -/

#print axioms PvsNP.WriteStateV3TM.writeStateV3_run
#print axioms PvsNP.WriteStateV3TM.writeStateV3_cells_eq
#print axioms PvsNP.WriteStateV3TM.run_write
#print axioms PvsNP.WriteStateV3TM.writeState_wf

end WriteStateV3TM
end PvsNP
