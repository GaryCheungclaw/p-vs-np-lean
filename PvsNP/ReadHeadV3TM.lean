import PvsNP.TapeV3
import PvsNP.ReadStateTM
import PvsNP.SeqTM

/-!
# L6u · V3 上的读头值机 `readHeadV3TM`

交接卡：`CARD_L6u_V3读头值.md`。依赖 `PvsNP.TapeV3`（布局 v3）。

## 布局（`TapeV3`）

```
start · 左带格… · hd · cell k c.head · 右带格… · endCfg · cell k c.st · endSt
```

`cell k n = blk k n ++ [sep]`，`blk k n = (bits k n).map V3Sym.b`，
`bits k n = [n % 2, n / 2 % 2, …]`（**低位在前**，与 `stateBlock` 逐位同形，
不是 `stateBlockR`）。⇒ 格内自左向右是 `b₀, b₁, …, b_{k-1}, sep`。

## 机器（`2^k` 位累加 + 3 枚特殊态）

* 相位 1（状态 `2^k`）：一路右扫（`start / b _ / sep / hd` 全原样右移），
  撞 `endCfg` 就左转一步、进入累加相位值 `0`；
* 相位 2（状态 `0 … 2^k-1`，向**左**走）：
  * `sep` ⇒ 值清零（每过一个格边界重置，故只有最靠近 `hd` 的那段位贡献）；
  * `b x` ⇒ `q ← 2q + x` 向左；溢出 / 坏位（`x ≥ 2`）⇒ reject；
  * `hd` ⇒ accept（stay），此时值恰为头符号编号；
* 空白 / `endSt` / 相位 1 的 `endSt` ⇒ reject。

关键点：向左走到 `hd` 的前一格之前先过掉了头格的 `sep`（清零），
于是读到的是 `bits k h` 的**高→低位**，正好是 Horner 需要的方向。

步数：`d = preList.length`（`start` 到 `endCfg` 之前），
`d` 步落 `endCfg`，`d+1` 步进累加相位，`d+1+|R|(k+1)+1+k` 步
时值 = `h` 且读头在 `hd` 上，再一步 accept。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ReadHeadV3TM

open PvsNP.TapeV3

/-! ## 1. 状态与转移 -/

/-- 状态空间：`0..2^k-1` 累加值，`2^k` 扫描，`2^k+1` accept，`2^k+2` reject。 -/
abbrev Q (k : ℕ) := Fin (2 ^ k + 3)

def scanS (k : ℕ) : Q k := ⟨2 ^ k, by omega⟩
def acceptS (k : ℕ) : Q k := ⟨2 ^ k + 1, by omega⟩
def rejectS (k : ℕ) : Q k := ⟨2 ^ k + 2, by omega⟩

@[simp] theorem scanS_val (k : ℕ) : (scanS k).val = 2 ^ k := rfl
@[simp] theorem acceptS_val (k : ℕ) : (acceptS k).val = 2 ^ k + 1 := rfl
@[simp] theorem rejectS_val (k : ℕ) : (rejectS k).val = 2 ^ k + 2 := rfl

/-- 转移函数（见文件头）。 -/
def readHeadδ (k : ℕ) (q : Q k) (a : Option V3Sym) : Q k × Option V3Sym × Dir :=
    if hq : q.val < 2 ^ k then
      match a with
      | some (V3Sym.b 0) =>
          if h2 : q.val * 2 < 2 ^ k then
            (⟨q.val * 2, by omega⟩, a, Dir.left)
          else (rejectS k, a, Dir.stay)
      | some (V3Sym.b 1) =>
          if h2 : q.val * 2 + 1 < 2 ^ k then
            (⟨q.val * 2 + 1, by omega⟩, a, Dir.left)
          else (rejectS k, a, Dir.stay)
      | some V3Sym.sep => (⟨0, by positivity⟩, a, Dir.left)
      | some V3Sym.hd => (acceptS k, a, Dir.stay)
      | none => (rejectS k, none, Dir.stay)
      | some (V3Sym.b _) => (rejectS k, a, Dir.stay)
      | _ => (rejectS k, a, Dir.stay)
    else if hq2 : q.val = 2 ^ k then
      match a with
      | some V3Sym.endCfg => (⟨0, by positivity⟩, a, Dir.left)
      | some V3Sym.endSt => (rejectS k, a, Dir.stay)
      | none => (rejectS k, none, Dir.stay)
      | _ => (q, a, Dir.right)
    else (q, a, Dir.stay)

/-- **读头值机**。 -/
def readHeadV3TM (k : ℕ) : TM (Q k) (Option V3Sym) where
  start := scanS k
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun _ => none
  δ := readHeadδ k

/-! ## 2. `δ` 的化简 -/

theorem δ_bit0 {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) (h2 : q.val * 2 < 2 ^ k) :
    readHeadδ k q (some (V3Sym.b 0)) =
      (⟨q.val * 2, by omega⟩, some (V3Sym.b 0), Dir.left) := by
  simp [readHeadδ, hq, h2]

theorem δ_bit1 {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) (h2 : q.val * 2 + 1 < 2 ^ k) :
    readHeadδ k q (some (V3Sym.b 1)) =
      (⟨q.val * 2 + 1, by omega⟩, some (V3Sym.b 1), Dir.left) := by
  simp [readHeadδ, hq, h2]

theorem δ_sep {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readHeadδ k q (some V3Sym.sep) = (⟨0, by positivity⟩, some V3Sym.sep, Dir.left) := by
  simp [readHeadδ, hq]

theorem δ_hd {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readHeadδ k q (some V3Sym.hd) = (acceptS k, some V3Sym.hd, Dir.stay) := by
  simp [readHeadδ, hq]

theorem δ_none {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readHeadδ k q none = (rejectS k, none, Dir.stay) := by
  simp [readHeadδ, hq]

theorem δ_bad {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) {n : ℕ} (h0 : n ≠ 0) (h1 : n ≠ 1) :
    readHeadδ k q (some (V3Sym.b n)) = (rejectS k, some (V3Sym.b n), Dir.stay) := by
  unfold readHeadδ
  split
  · rcases n with _ | _ | n
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl
  · rename_i h
    exact absurd hq h

theorem δ_acc_endCfg {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readHeadδ k q (some V3Sym.endCfg) = (rejectS k, some V3Sym.endCfg, Dir.stay) := by
  simp [readHeadδ, hq]

theorem δ_acc_start {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readHeadδ k q (some V3Sym.start) = (rejectS k, some V3Sym.start, Dir.stay) := by
  simp [readHeadδ, hq]

theorem δ_acc_endSt {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readHeadδ k q (some V3Sym.endSt) = (rejectS k, some V3Sym.endSt, Dir.stay) := by
  simp [readHeadδ, hq]

/-- 扫描段可安全右移的符号类（`endCfg` 不在内：它是转弯点）。 -/
def ScanPass (x : V3Sym) : Prop :=
  x = V3Sym.start ∨ (∃ n, x = V3Sym.b n) ∨ x = V3Sym.sep ∨ x = V3Sym.hd

theorem δ_scan_pass {k : ℕ} {s : V3Sym} (h : ScanPass s) :
    readHeadδ k (scanS k) (some s) = (scanS k, some s, Dir.right) := by
  rcases h with rfl | ⟨n, rfl⟩ | rfl | rfl <;> simp [readHeadδ, scanS]

theorem δ_scan_endCfg {k : ℕ} :
    readHeadδ k (scanS k) (some V3Sym.endCfg) =
      (⟨0, by positivity⟩, some V3Sym.endCfg, Dir.left) := by
  simp [readHeadδ, scanS]

theorem δ_scan_endSt {k : ℕ} :
    readHeadδ k (scanS k) (some V3Sym.endSt) = (rejectS k, some V3Sym.endSt, Dir.stay) := by
  simp [readHeadδ, scanS]

theorem δ_scan_none {k : ℕ} :
    readHeadδ k (scanS k) none = (rejectS k, none, Dir.stay) := by
  simp [readHeadδ, scanS]

/-! ## 3. zipper 配置与单步 -/

def headOpt : List (Option V3Sym) → Option V3Sym
  | [] => none
  | a :: _ => a

/-- 「剩余带面在右」的配置。 -/
def zc (k : ℕ) (q : Q k) (l ys : List (Option V3Sym)) : Cfg (Q k) (Option V3Sym) :=
  ⟨q, l, headOpt ys, ys.tail⟩

@[simp] theorem zc_state (k q l ys) : (zc k q l ys).state = q := rfl
@[simp] theorem zc_left (k q l ys) : (zc k q l ys).left = l := rfl
@[simp] theorem zc_head_cons (k q l a ys) : (zc k q l (a :: ys)).head = a := rfl
@[simp] theorem zc_head_nil (k q l) : (zc k q l []).head = none := rfl

theorem move_right (k : ℕ) (s : Q k) (l : List (Option V3Sym)) (a : Option V3Sym)
    (ys : List (Option V3Sym)) :
    (readHeadV3TM k).move s l a ys Dir.right = ⟨s, a :: l, headOpt ys, ys.tail⟩ := by
  cases ys with
  | nil => rfl
  | cons b ys' => rfl

theorem move_left (k : ℕ) (s : Q k) (l : List (Option V3Sym)) (a : Option V3Sym)
    (ys : List (Option V3Sym)) :
    (readHeadV3TM k).move s l a ys Dir.left = ⟨s, l.tail, headOpt l, a :: ys⟩ := by
  cases l with
  | nil => rfl
  | cons b l' => rfl

theorem not_halted {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k + 1)
    (l : List (Option V3Sym)) (a : Option V3Sym) (r : List (Option V3Sym)) :
    ¬ (readHeadV3TM k).halted ⟨q, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hq' : q = acceptS k := h
    rw [hq'] at hq; simp [acceptS] at hq
  · have hq' : q = rejectS k := h
    rw [hq'] at hq; simp [rejectS] at hq

theorem step_right {k : ℕ} {q q' : Q k} (hq : q.val < 2 ^ k + 1) {s : V3Sym}
    (hδ : readHeadδ k q (some s) = (q', some s, Dir.right))
    (l ys : List (Option V3Sym)) :
    (readHeadV3TM k).step (zc k q l (some s :: ys)) = zc k q' (some s :: l) ys := by
  have hnh : ¬ (readHeadV3TM k).halted ⟨q, l, some s, ys⟩ := not_halted hq l (some s) ys
  show (readHeadV3TM k).step ⟨q, l, some s, ys⟩
    = ⟨q', some s :: l, headOpt ys, ys.tail⟩
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readHeadV3TM k).δ q (some s) = (q', some s, Dir.right) from hδ]
  exact move_right k q' l (some s) ys

/-- 向**左**走时的配置：`W` 是「以当前读头为首、继续往左」的符号序。 -/
def wcf (k : ℕ) (q : Q k) (W : List V3Sym) (ys : List (Option V3Sym)) :
    Cfg (Q k) (Option V3Sym) :=
  ⟨q, W.tail.map some, headOpt (W.map some), ys⟩

theorem wcf_cons (k : ℕ) (q : Q k) (w : V3Sym) (W : List V3Sym)
    (ys : List (Option V3Sym)) :
    wcf k q (w :: W) ys = ⟨q, W.map some, some w, ys⟩ := rfl

theorem run_one (k : ℕ) (c : Cfg (Q k) (Option V3Sym)) :
    (readHeadV3TM k).run 1 c = (readHeadV3TM k).step c := rfl

theorem step_wcf_left {k : ℕ} {q q' : Q k} {w : V3Sym}
    (hδ : readHeadδ k q (some w) = (q', some w, Dir.left)) (hq : q.val < 2 ^ k + 1)
    (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readHeadV3TM k).step (wcf k q (w :: W) ys) = wcf k q' W (some w :: ys) := by
  have hnh : ¬ (readHeadV3TM k).halted ⟨q, W.map some, some w, ys⟩ :=
    not_halted hq _ _ _
  rw [wcf_cons]
  show (readHeadV3TM k).step ⟨q, W.map some, some w, ys⟩ = wcf k q' W (some w :: ys)
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readHeadV3TM k).δ q (some w) = (q', some w, Dir.left) from hδ]
  show (readHeadV3TM k).move q' (W.map some) (some w) ys Dir.left
    = wcf k q' W (some w :: ys)
  rw [move_left]
  cases W with
  | nil => rfl
  | cons w' W' => rfl

theorem step_wcf_stay {k : ℕ} {q q' : Q k} {w : V3Sym}
    (hδ : readHeadδ k q (some w) = (q', some w, Dir.stay)) (hq : q.val < 2 ^ k + 1)
    (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readHeadV3TM k).step (wcf k q (w :: W) ys) = wcf k q' (w :: W) ys := by
  have hnh : ¬ (readHeadV3TM k).halted ⟨q, W.map some, some w, ys⟩ :=
    not_halted hq _ _ _
  rw [wcf_cons]
  show (readHeadV3TM k).step ⟨q, W.map some, some w, ys⟩ = wcf k q' (w :: W) ys
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readHeadV3TM k).δ q (some w) = (q', some w, Dir.stay) from hδ]
  rw [wcf_cons]
  rfl

/-! ## 4. 扫描段 -/

def scanCfg (k : ℕ) (xs : List V3Sym) (q : Q k) (l rest : List (Option V3Sym)) :
    Cfg (Q k) (Option V3Sym) :=
  zc k q l (xs.map some ++ rest)

theorem step_scan {k : ℕ} {s : V3Sym} {xs : List V3Sym}
    (l rest : List (Option V3Sym)) (hs : ScanPass s) :
    (readHeadV3TM k).step (scanCfg k (s :: xs) (scanS k) l rest) =
      scanCfg k xs (scanS k) (some s :: l) rest := by
  show (readHeadV3TM k).step (zc k (scanS k) l (some s :: (xs.map some ++ rest)))
    = zc k (scanS k) (some s :: l) (xs.map some ++ rest)
  rw [step_right (by simp [scanS]) (δ_scan_pass hs)]

theorem run_scan (k : ℕ) :
    ∀ (xs : List V3Sym) (l rest : List (Option V3Sym)),
      (∀ x ∈ xs, ScanPass x) →
      (readHeadV3TM k).run xs.length (scanCfg k xs (scanS k) l rest)
        = zc k (scanS k) (xs.reverse.map some ++ l) rest
  | [], l, rest, _ => rfl
  | s :: xs, l, rest, h => by
      have hs : ScanPass s := h s (by simp)
      have hxs : ∀ x ∈ xs, ScanPass x := fun x hx => h x (by simp [hx])
      rw [List.length_cons]
      simp only [TM.run]
      rw [step_scan l rest hs, run_scan k xs (some s :: l) rest hxs]
      simp

/-! ## 5. 数值层（与 `ReadStateTM` 同形，低位在前） -/

abbrev blkNum := ReadStateTM.blkNum

def walkVal (q : ℕ) : List ℕ → ℕ
  | [] => q
  | b :: t => walkVal (q * 2 + b) t

def foldVal (l : List ℕ) : ℕ := l.foldl (fun q b => q * 2 + b) 0

theorem foldl_walkVal (q : ℕ) : ∀ l : List ℕ,
    l.foldl (fun q b => q * 2 + b) q = walkVal q l
  | [] => rfl
  | b :: t => foldl_walkVal (q * 2 + b) t

theorem foldVal_eq_walkVal (l : List ℕ) : foldVal l = walkVal 0 l :=
  foldl_walkVal 0 l

theorem foldVal_append_singleton (l : List ℕ) (x : ℕ) :
    foldVal (l ++ [x]) = foldVal l * 2 + x := by
  simp [foldVal, List.foldl_append]

theorem foldVal_reverse_eq_blkNum (l : List ℕ) : foldVal l.reverse = blkNum l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
      rw [List.reverse_cons, foldVal_append_singleton, ih]
      rfl

theorem le_walkVal (q : ℕ) : ∀ l : List ℕ, q ≤ walkVal q l
  | [] => le_rfl
  | b :: t => le_trans (by omega) (le_walkVal (q * 2 + b) t)

theorem walkVal_le (q : ℕ) : ∀ (l : List ℕ), (∀ b ∈ l, b ≤ 1) →
    walkVal q l ≤ (q + 1) * 2 ^ l.length - 1
  | [], _ => by simp [walkVal]
  | b :: t, h => by
      have hb : b ≤ 1 := h b (by simp)
      have ht : ∀ x ∈ t, x ≤ 1 := fun x hx => h x (by simp [hx])
      have ih := walkVal_le (q * 2 + b) t ht
      rw [List.length_cons, Nat.pow_succ]
      refine le_trans ih (Nat.sub_le_sub_right ?_ 1)
      calc (q * 2 + b + 1) * 2 ^ t.length
          ≤ ((q + 1) * 2) * 2 ^ t.length := Nat.mul_le_mul_right _ (by omega)
        _ = (q + 1) * (2 ^ t.length * 2) := by ring

/-- `bits` 的位都 ≤ 1。 -/
theorem bits_le (k n : ℕ) : ∀ b ∈ bits k n, b ≤ 1 := by
  intro b hb
  simp only [bits, List.mem_map, List.mem_range] at hb
  obtain ⟨i, -, rfl⟩ := hb
  have h2 : 0 < 2 := by decide
  have h3 := Nat.mod_lt (n / 2 ^ i) h2
  omega

theorem bits_eq_v2 (k n : ℕ) : bits k n = ReadStateTM.blkV2Bits k n := rfl

theorem blkNum_bits (k n : ℕ) (hn : n < 2 ^ k) : blkNum (bits k n) = n := by
  rw [bits_eq_v2]
  exact ReadStateTM.blkNum_blkV2Bits k n hn

/-- 头格位串（**反序** = 高→低）的 Horner 值 = 头符号编号。 -/
theorem walkVal_bits_reverse (k n : ℕ) (hn : n < 2 ^ k) :
    walkVal 0 (bits k n).reverse = n := by
  rw [← foldVal_eq_walkVal, foldVal_reverse_eq_blkNum, blkNum_bits k n hn]

/-! ## 6. 向左读位（Horner，高位在前） -/

theorem step_bit_left {k : ℕ} {q : ℕ} (hq : q < 2 ^ k) {b : ℕ} (hb : b ≤ 1)
    (h2 : q * 2 + b < 2 ^ k) (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readHeadV3TM k).step
        (wcf k ⟨q, by omega⟩ (V3Sym.b b :: W) ys)
      = wcf k ⟨q * 2 + b, by omega⟩ W (some (V3Sym.b b) :: ys) := by
  have hq' : q < 2 ^ k + 1 := by omega
  interval_cases b
  · have h2' : q * 2 < 2 ^ k := by omega
    exact step_wcf_left (δ_bit0 (q := ⟨q, by omega⟩) hq h2') hq' W ys
  · exact step_wcf_left (δ_bit1 (q := ⟨q, by omega⟩) hq h2) hq' W ys

/-- 读一串位（每个位符号原样左移、状态 Horner）。 -/
theorem run_bits_left (k : ℕ) :
    ∀ (W : List ℕ) (q : ℕ) (hq : q < 2 ^ k) (rest : List V3Sym)
      (ys : List (Option V3Sym)) (_hbits : ∀ b ∈ W, b ≤ 1)
      (hfin : walkVal q W < 2 ^ k),
      (readHeadV3TM k).run W.length
          (wcf k ⟨q, by omega⟩ (W.map V3Sym.b ++ rest) ys)
        = wcf k ⟨walkVal q W, by omega⟩ rest
            (W.reverse.map (fun b => some (V3Sym.b b)) ++ ys)
  | [], q, hq, rest, ys, _, _ => rfl
  | b :: t, q, hq, rest, ys, hbits, hfin => by
      have hb : b ≤ 1 := hbits b (by simp)
      have hbt : ∀ x ∈ t, x ≤ 1 := fun x hx => hbits x (by simp [hx])
      have hfin' : walkVal (q * 2 + b) t < 2 ^ k := hfin
      have hbnd : q * 2 + b < 2 ^ k :=
        lt_of_le_of_lt (le_walkVal (q * 2 + b) t) hfin'
      rw [List.length_cons]
      simp only [TM.run, List.map_cons, List.cons_append]
      rw [step_bit_left hq hb hbnd (t.map V3Sym.b ++ rest) ys,
        run_bits_left k t (q * 2 + b) hbnd rest (some (V3Sym.b b) :: ys) hbt hfin']
      simp [walkVal]

/-! ## 7. 向左过一整格（sep 清零 + k 位） -/

theorem step_sep_left {k : ℕ} {q : ℕ} (hq : q < 2 ^ k) (W : List V3Sym)
    (ys : List (Option V3Sym)) :
    (readHeadV3TM k).step (wcf k ⟨q, by omega⟩ (V3Sym.sep :: W) ys)
      = wcf k ⟨0, by positivity⟩ W (some V3Sym.sep :: ys) :=
  step_wcf_left (δ_sep (q := ⟨q, by omega⟩) hq) (by omega : q < 2 ^ k + 1) W ys

theorem cell_reverse (k v : ℕ) :
    (cell k v).reverse = V3Sym.sep :: (bits k v).reverse.map V3Sym.b := by
  simp [cell_eq]

/-- 过一格（左向）：`sep` 清零，再读 `k` 位（高→低序）。 -/
theorem run_cellrev_one (k v : ℕ) (hv : v < 2 ^ k) :
    ∀ (q : ℕ) (hq : q < 2 ^ k) (rest : List V3Sym) (ys : List (Option V3Sym)),
      (readHeadV3TM k).run ((cell k v).reverse).length
          (wcf k ⟨q, by omega⟩ ((cell k v).reverse ++ rest) ys)
        = wcf k ⟨v, by omega⟩ rest
            ((bits k v).map (fun b => some (V3Sym.b b)) ++ some V3Sym.sep :: ys) := by
  intro q hq rest ys
  rw [cell_reverse, List.length_cons]
  rw [show List.length (List.map V3Sym.b (bits k v).reverse) + 1
      = 1 + (bits k v).reverse.length from by simp [Nat.add_comm]]
  rw [TM.run_add (m := 1) (n := (bits k v).reverse.length)]
  erw [show (readHeadV3TM k).run 1
      (wcf k ⟨q, by omega⟩ (V3Sym.sep :: ((bits k v).reverse.map V3Sym.b ++ rest)) ys)
      = wcf k ⟨0, by positivity⟩ ((bits k v).reverse.map V3Sym.b ++ rest)
          (some V3Sym.sep :: ys) from step_sep_left hq _ ys]
  have hbits : ∀ b ∈ (bits k v).reverse, b ≤ 1 := by
    intro b hb
    rw [List.mem_reverse] at hb
    exact bits_le k v b hb
  have hval : walkVal 0 (bits k v).reverse = v := walkVal_bits_reverse k v hv
  have hfin : walkVal 0 (bits k v).reverse < 2 ^ k := by rw [hval]; exact hv
  rw [run_bits_left k (bits k v).reverse 0 (by positivity) rest (some V3Sym.sep :: ys)
    hbits hfin]
  simp only [List.reverse_reverse]
  exact congrArg (fun (x : Q k) => wcf k x rest
    (List.map (fun b => some (V3Sym.b b)) (bits k v) ++ some V3Sym.sep :: ys))
    (Fin.ext hval)

/-! ## 8. 向左过一串格（每格 `sep` 重置；最后值 = 首格值） -/

def outState : List ℕ → ℕ → ℕ
  | [], q => q
  | v :: _, _ => v

theorem run_cellrevs (k : ℕ) :
    ∀ (vs : List ℕ) (hvs : ∀ v ∈ vs, v < 2 ^ k)
      (q : ℕ) (hq : q < 2 ^ k) (rest : List V3Sym) (ys : List (Option V3Sym)),
      (readHeadV3TM k).run ((cells k vs).reverse).length
          (wcf k ⟨q, by omega⟩ ((cells k vs).reverse ++ rest) ys)
        = wcf k
            ⟨outState vs q, by
              cases vs with
              | nil => simp only [outState]; omega
              | cons v _ => simp only [outState]; have := hvs v (by simp); omega⟩
            rest ((cells k vs).map some ++ ys)
  | [], hvs, q, hq, rest, ys => rfl
  | v :: vs, hvs, q, hq, rest, ys => by
      have hv : v < 2 ^ k := hvs v (by simp)
      have hvs' : ∀ u ∈ vs, u < 2 ^ k := fun u hu => hvs u (by simp [hu])
      rw [cells_cons, List.reverse_append, List.append_assoc, List.length_append]
      rw [TM.run_add (m := (cells k vs).reverse.length) (n := (cell k v).reverse.length)]
      erw [run_cellrevs k vs hvs' q hq ((cell k v).reverse ++ rest) ys]
      erw [run_cellrev_one k v hv
        (outState vs q) (by
          cases vs with
          | nil => simp only [outState]; omega
          | cons u _ => simp only [outState]; have := hvs' u (by simp); omega)
        rest ((cells k vs).map some ++ ys)]
      simp [outState, cell_eq, Function.comp_def, List.append_assoc, List.map_append]

/-! ## 9. 主结构：`preList` / 入口配置 / 终态 -/

/-- `endCfg` 之前的整段。 -/
def preList (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) : List V3Sym :=
  V3Sym.start :: (cells k L.reverse ++
    (V3Sym.hd :: ((bits k h).map V3Sym.b ++ (V3Sym.sep :: cells k R))))

theorem cells_pass (k : ℕ) (vs : List ℕ) : ∀ x ∈ cells k vs, ScanPass x := by
  intro x hx
  simp only [cells, List.mem_flatMap, cell_eq, List.mem_append, List.mem_map,
    List.mem_singleton] at hx
  obtain ⟨v, -, hx⟩ := hx
  rcases hx with ⟨b, -, rfl⟩ | rfl
  · exact Or.inr (Or.inl ⟨b, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem bits_pass (k : ℕ) (n : ℕ) : ∀ x ∈ (bits k n).map V3Sym.b, ScanPass x := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨b, -, rfl⟩ := hx
  exact Or.inr (Or.inl ⟨b, rfl⟩)

theorem preList_pass (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) :
    ∀ x ∈ preList k L h R, ScanPass x := by
  intro x hx
  simp only [preList, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | rfl | hx | rfl | hx
  · exact Or.inl rfl
  · exact cells_pass k L.reverse x hx
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact bits_pass k h x hx
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact cells_pass k R x hx

theorem preList_reverse (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) :
    (preList k L h R).reverse
      = (cells k R).reverse ++ V3Sym.sep ::
          ((bits k h).reverse.map V3Sym.b ++
            (V3Sym.hd :: ((cells k L.reverse).reverse ++ [V3Sym.start]))) := by
  simp [preList, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- `hd` 左侧的残余（`hd` 到 `start`，含两端；永远不会被走到）。 -/
abbrev junk (k : ℕ) (L : List ℕ) : List V3Sym :=
  (cells k L.reverse).reverse ++ [V3Sym.start]

/-- 走到 `hd` 时已经「吞进」右面（`ys`）的符号串。 -/
abbrev seen (k : ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) (tail : List (Option V3Sym)) :
    List (Option V3Sym) :=
  (bits k h).map (fun b => some (V3Sym.b b)) ++
    (some V3Sym.sep ::
      ((cells k R).map some ++
        (some V3Sym.endCfg :: ((cell k s).map some ++ (some V3Sym.endSt :: tail)))))

/-- 标准入口：整条 `encodeV3` 带子、读头在 `start`。 -/
def initCfg (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) : Cfg (Q k) (Option V3Sym) :=
  zc k (scanS k) [] ((encodeV3 k ⟨L, h, R, s⟩).map some ++ tail)

/-- 扫描相位撞 `endCfg`：一步左转、值清零。 -/
theorem step_scan_endCfg (k : ℕ) (left : List (Option V3Sym))
    (ys : List (Option V3Sym)) :
    (readHeadV3TM k).step ⟨scanS k, left, some V3Sym.endCfg, ys⟩
      = ⟨⟨0, by positivity⟩, left.tail, headOpt left, some V3Sym.endCfg :: ys⟩ := by
  have hnh : ¬ (readHeadV3TM k).halted ⟨scanS k, left, some V3Sym.endCfg, ys⟩ :=
    not_halted (by simp) _ _ _
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readHeadV3TM k).δ (scanS k) (some V3Sym.endCfg) =
      (⟨0, by positivity⟩, some V3Sym.endCfg, Dir.left) from δ_scan_endCfg]
  show (readHeadV3TM k).move ⟨0, by positivity⟩ left (some V3Sym.endCfg) ys Dir.left
    = ⟨⟨0, by positivity⟩, left.tail, headOpt left, some V3Sym.endCfg :: ys⟩
  rw [move_left]

/-- 扫描相位撞空白：一步 reject。 -/
theorem step_scan_none (k : ℕ) (left : List (Option V3Sym)) :
    (readHeadV3TM k).step ⟨scanS k, left, none, []⟩
      = ⟨rejectS k, left, none, []⟩ := by
  have hnh : ¬ (readHeadV3TM k).halted ⟨scanS k, left, none, []⟩ :=
    not_halted (by simp) _ _ _
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readHeadV3TM k).δ (scanS k) none = (rejectS k, none, Dir.stay) from δ_scan_none]
  rfl

/-! ## 10. `readHeadV3_find` -/

theorem readHeadV3_find (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (rest : List (Option V3Sym)) :
    (readHeadV3TM k).run (preList k L h R).length
        (scanCfg k (preList k L h R) (scanS k) [] (some V3Sym.endCfg :: rest))
      = zc k (scanS k) ((preList k L h R).reverse.map some) (some V3Sym.endCfg :: rest) ∧
    (readHeadV3TM k).run ((preList k L h R).length + 1)
        (scanCfg k (preList k L h R) (scanS k) [] (some V3Sym.endCfg :: rest))
      = wcf k ⟨0, by positivity⟩ (preList k L h R).reverse (some V3Sym.endCfg :: rest) := by
  constructor
  · rw [run_scan k (preList k L h R) [] (some V3Sym.endCfg :: rest)
      (preList_pass k L h R), List.append_nil]
  · rw [TM.run_add (m := (preList k L h R).length) (n := 1),
      run_scan k (preList k L h R) [] (some V3Sym.endCfg :: rest) (preList_pass k L h R),
      List.append_nil]
    show (readHeadV3TM k).step
        ⟨scanS k, (preList k L h R).reverse.map some, some V3Sym.endCfg, rest⟩
      = wcf k ⟨0, by positivity⟩ (preList k L h R).reverse (some V3Sym.endCfg :: rest)
    rw [step_scan_endCfg]
    simp [wcf]

/-! ## 11. 走到 `hd` 时的精确配置（值 = 头符号） -/

theorem readHeadV3_valcfg (k : ℕ) (h : ℕ) (L : List ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hn : h < 2 ^ k) (hR : ∀ v ∈ R, v < 2 ^ k) :
    (readHeadV3TM k).run ((preList k L h R).length + R.length * (k + 1) + k + 2)
        (initCfg k L h R s tail)
      = wcf k ⟨h, by omega⟩ (V3Sym.hd :: junk k L) (seen k h R s tail) := by
  have hinit : initCfg k L h R s tail
      = scanCfg k (preList k L h R) (scanS k) []
          (some V3Sym.endCfg ::
            ((cell k s).map some ++ (some V3Sym.endSt :: tail))) := by
    simp [initCfg, scanCfg, preList, encodeV3, cell_eq, List.map_append, List.append_assoc]
  obtain ⟨-, hfind1⟩ := readHeadV3_find k L h R
    ((cell k s).map some ++ (some V3Sym.endSt :: tail))
  have hlenR : ((cells k R).reverse).length = R.length * (k + 1) := by
    simp [cells_length]
  have hOut : outState R 0 < 2 ^ k := by
    cases R with
    | nil => simp [outState]
    | cons v vs => simpa [outState] using hR v (by simp)
  have hbits : ∀ b ∈ (bits k h).reverse, b ≤ 1 := by
    intro b hb
    rw [List.mem_reverse] at hb
    exact bits_le k h b hb
  have hval : walkVal 0 (bits k h).reverse = h := walkVal_bits_reverse k h hn
  have hfin : walkVal 0 (bits k h).reverse < 2 ^ k := by rw [hval]; exact hn
  rw [hinit]
  have hT : (preList k L h R).length + R.length * (k + 1) + k + 2
      = ((preList k L h R).length + 1) + (((cells k R).reverse).length + (1 + k)) := by
    rw [hlenR]; omega
  rw [hT, TM.run_add (m := (preList k L h R).length + 1)
    (n := ((cells k R).reverse).length + (1 + k)), hfind1,
    preList_reverse k L h R,
    TM.run_add (m := ((cells k R).reverse).length) (n := 1 + k)]
  have hZR := run_cellrevs k R hR 0 (by positivity)
    (V3Sym.sep :: ((bits k h).reverse.map V3Sym.b ++ (V3Sym.hd :: junk k L)))
    (some V3Sym.endCfg ::
      ((cell k s).map some ++ (some V3Sym.endSt :: tail)))
  rw [hZR]
  have hSep : (readHeadV3TM k).step
      (wcf k ⟨outState R 0, by omega⟩
        (V3Sym.sep :: ((bits k h).reverse.map V3Sym.b ++ (V3Sym.hd :: junk k L)))
        ((cells k R).map some ++
          (some V3Sym.endCfg :: ((cell k s).map some ++ (some V3Sym.endSt :: tail)))))
      = wcf k ⟨0, by positivity⟩
        ((bits k h).reverse.map V3Sym.b ++ (V3Sym.hd :: junk k L))
        (some V3Sym.sep ::
          ((cells k R).map some ++
            (some V3Sym.endCfg :: ((cell k s).map some ++ (some V3Sym.endSt :: tail))))) :=
    step_sep_left hOut _ _
  erw [TM.run_add (m := 1) (n := k)]
  rw [run_one, hSep]
  have hBits := run_bits_left k (bits k h).reverse 0 (by positivity)
    (V3Sym.hd :: junk k L)
    (some V3Sym.sep ::
      ((cells k R).map some ++
        (some V3Sym.endCfg :: ((cell k s).map some ++ (some V3Sym.endSt :: tail)))))
    hbits hfin
  rw [show (bits k h).reverse.length = k from by simp [bits_length]] at hBits
  rw [hBits]
  simp only [List.reverse_reverse]
  rw [show (⟨walkVal 0 (bits k h).reverse, by omega⟩ : Q k) = ⟨h, by omega⟩
    from Fin.ext hval]

/-- 再一步 accept。 -/
theorem readHeadV3_acceptcfg (k : ℕ) (h : ℕ) (L : List ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hn : h < 2 ^ k) (hR : ∀ v ∈ R, v < 2 ^ k) :
    (readHeadV3TM k).run ((preList k L h R).length + R.length * (k + 1) + k + 3)
        (initCfg k L h R s tail)
      = wcf k (acceptS k) (V3Sym.hd :: junk k L) (seen k h R s tail) := by
  rw [show ((preList k L h R).length + R.length * (k + 1) + k + 3)
      = ((preList k L h R).length + R.length * (k + 1) + k + 2) + 1 from rfl,
    TM.run_add (m := (preList k L h R).length + R.length * (k + 1) + k + 2) (n := 1),
    readHeadV3_valcfg k h L R s tail hn hR]
  rw [run_one, step_wcf_stay (k := k) (q := ⟨h, by omega⟩) (q' := acceptS k)
    (δ_hd (k := k) (q := ⟨h, by omega⟩) (by omega))
    (by show h < 2 ^ k + 1; omega) _ _]

/-! ## 12. `readHeadV3_run` -/

theorem readHeadV3_run (k : ℕ) (h : ℕ) (L : List ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hn : h < 2 ^ k) (hR : ∀ v ∈ R, v < 2 ^ k) :
    ((readHeadV3TM k).run ((preList k L h R).length + R.length * (k + 1) + k + 2)
        (initCfg k L h R s tail)).state.val = h ∧
    ((readHeadV3TM k).run ((preList k L h R).length + R.length * (k + 1) + k + 3)
        (initCfg k L h R s tail)).state = acceptS k := by
  constructor
  · rw [readHeadV3_valcfg k h L R s tail hn hR]; rfl
  · rw [readHeadV3_acceptcfg k h L R s tail hn hR]; rfl

/-! ## 13. `readHeadV3_tape_eq`：带子逐字不变 -/

theorem flat_zc (k : ℕ) (q : Q k) (l ys : List (Option V3Sym)) (h : ys ≠ []) :
    (zc k q l ys).left.reverse ++ (zc k q l ys).head :: (zc k q l ys).right
      = l.reverse ++ ys := by
  cases ys with
  | nil => exact absurd rfl h
  | cons a ys' => rfl

theorem flat_wcf (k : ℕ) (q : Q k) (W : List V3Sym) (ys : List (Option V3Sym))
    (h : W ≠ []) :
    (wcf k q W ys).left.reverse ++ (wcf k q W ys).head :: (wcf k q W ys).right
      = (W.map some).reverse ++ ys := by
  cases W with
  | nil => exact absurd rfl h
  | cons w W' => simp [wcf, headOpt, List.append_assoc]

theorem readHeadV3_tape_eq (k : ℕ) (h : ℕ) (L : List ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hn : h < 2 ^ k) (hR : ∀ v ∈ R, v < 2 ^ k) :
    ((readHeadV3TM k).run ((preList k L h R).length + R.length * (k + 1) + k + 3)
        (initCfg k L h R s tail)).left.reverse ++
      ((readHeadV3TM k).run ((preList k L h R).length + R.length * (k + 1) + k + 3)
        (initCfg k L h R s tail)).head ::
      ((readHeadV3TM k).run ((preList k L h R).length + R.length * (k + 1) + k + 3)
        (initCfg k L h R s tail)).right
      = (initCfg k L h R s tail).left.reverse ++ (initCfg k L h R s tail).head ::
        (initCfg k L h R s tail).right := by
  rw [readHeadV3_acceptcfg k h L R s tail hn hR]
  rw [flat_wcf _ _ _ _ (by simp [junk])]
  rw [show initCfg k L h R s tail
      = zc k (scanS k) [] ((encodeV3 k ⟨L, h, R, s⟩).map some ++ tail) from rfl]
  rw [flat_zc _ _ _ _ (by
    cases tail with
    | nil => simp [encodeV3]
    | cons a t => simp)]
  simp [junk, seen, encodeV3, cell_eq, List.map_append, List.reverse_append,
    List.append_assoc]

/-! ## 14. `readHeadV3_reject` -/

/-- 扫描路上撞空白（没见到 `endCfg`）⇒ reject。 -/
theorem readHeadV3_reject_none (k : ℕ) (pre : List V3Sym)
    (hpre : ∀ x ∈ pre, ScanPass x) :
    (readHeadV3TM k).run (pre.length + 1) (scanCfg k pre (scanS k) [] [])
      = zc k (rejectS k) (pre.reverse.map some) [] := by
  rw [TM.run_add (m := pre.length) (n := 1), run_scan k pre [] [] hpre, List.append_nil]
  show (readHeadV3TM k).step
      ⟨scanS k, pre.reverse.map some, none, []⟩ = _
  rw [step_scan_none]
  rfl

/-- 累加相位读到值域外的位（`b n, n ≥ 2`）⇒ 一步 reject。 -/
theorem readHeadV3_reject_bad (k : ℕ) {q : ℕ} (hq : q < 2 ^ k) {n : ℕ}
    (h0 : n ≠ 0) (h1 : n ≠ 1) (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readHeadV3TM k).step (wcf k ⟨q, by omega⟩ (V3Sym.b n :: W) ys)
      = wcf k (rejectS k) (V3Sym.b n :: W) ys := by
  exact step_wcf_stay (δ_bad (q := ⟨q, by omega⟩) hq h0 h1)
    (by omega : q < 2 ^ k + 1) W ys

/-- 累加相位撞 `endCfg`（缺 `hd` 等畸形带）⇒ 一步 reject。 -/
theorem readHeadV3_reject_endCfg (k : ℕ) {q : ℕ} (hq : q < 2 ^ k)
    (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readHeadV3TM k).step (wcf k ⟨q, by omega⟩ (V3Sym.endCfg :: W) ys)
      = wcf k (rejectS k) (V3Sym.endCfg :: W) ys := by
  exact step_wcf_stay (δ_acc_endCfg (q := ⟨q, by omega⟩) hq)
    (by omega : q < 2 ^ k + 1) W ys

/-! ## 15. `readHeadV3_wf` 与 decide 小测 -/

theorem readHeadV3_wf (k : ℕ) : SeqTM.WF (readHeadV3TM k) := by
  intro q a hq
  have hval : ¬ q.val < 2 ^ k := by
    rcases hq with h | h
    · rw [h]; simp [readHeadV3TM]
    · rw [h]; simp [readHeadV3TM]
  have hval2 : ¬ q.val = 2 ^ k := by
    rcases hq with h | h
    · rw [h]; simp [readHeadV3TM]
    · rw [h]; simp [readHeadV3TM]
  simp [readHeadV3TM, readHeadδ, hval, hval2]

/-- `k = 2`，头值 `3 = 11₂`：9 步后值 = 3（读头正落在 `hd` 上）。 -/
example :
    ((readHeadV3TM 2).run 9
      ⟨⟨2 ^ 2, by decide⟩, [], some V3Sym.start,
        [some V3Sym.hd, some (V3Sym.b 1), some (V3Sym.b 1), some V3Sym.sep,
          some V3Sym.endCfg, some V3Sym.sep, some V3Sym.endSt]⟩).state
      = (⟨3, by decide⟩ : Q 2) := by decide

example :
    ((readHeadV3TM 2).run 10
      ⟨⟨2 ^ 2, by decide⟩, [], some V3Sym.start,
        [some V3Sym.hd, some (V3Sym.b 1), some (V3Sym.b 1), some V3Sym.sep,
          some V3Sym.endCfg, some V3Sym.sep, some V3Sym.endSt]⟩).state
      = acceptS 2 := by decide

/-! ## 16. 公理表 -/

#print axioms PvsNP.ReadHeadV3TM.readHeadV3_find
#print axioms PvsNP.ReadHeadV3TM.readHeadV3_run
#print axioms PvsNP.ReadHeadV3TM.readHeadV3_tape_eq
#print axioms PvsNP.ReadHeadV3TM.readHeadV3_reject_none
#print axioms PvsNP.ReadHeadV3TM.readHeadV3_reject_bad
#print axioms PvsNP.ReadHeadV3TM.readHeadV3_wf

end ReadHeadV3TM
end PvsNP
