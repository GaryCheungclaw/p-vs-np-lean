import PvsNP.TapeV3
import PvsNP.ReadHeadV3TM

/-!
# L7d · V3 上的读状态机 `readStateV3TM`

交接卡：`CARD_L7d_V3读状态.md`。依赖 `PvsNP.TapeV3`（布局 v3）与
`PvsNP.ReadHeadV3TM`（数值层 `walkVal` / `bits_le` / `walkVal_bits_reverse`）。

## 本机假定：**低位在前**（LSB-first）

`cell k n = blk k n ++ [sep]`，`blk k n = (bits k n).map V3Sym.b`，
`bits k n = [n % 2, n / 2 % 2, …]`（与 `stateBlock` 逐位同形）。
⇒ 格内自左向右是 `b₀, b₁, …, b_{k-1}, sep`；格尾就是那个 `sep`。

## 布局

```
start · 左带格… · hd · cell k head · 右带格… · endCfg · cell k st · endSt
```

## 机器（`2^k` 位累加 + 3 枚特殊态）

* 相位 1（状态 `2^k`）：一路右扫（`start / b _ / sep / hd / endCfg` 原样右移），
  撞 `endSt` 就左转一步、进入累加相位值 `0`（读头落在状态格的 `sep` 上）；
* 相位 2（状态 `0 … 2^k-1`，向**左**走）：
  * `sep` ⇒ 值清零、左移（每过格边界重置）；
  * `b x` ⇒ `q ← 2q + x` 左移；溢出 / 坏位（`x ≥ 2`）⇒ reject；
  * `endCfg` ⇒ accept（stay），此时值恰为状态编号 `s`；
* 空白 / 相位 2 的 `endSt` / `hd` / `start` ⇒ reject。

关键点：左走顺序是 `sep, b_{k-1}, …, b₀, endCfg`，
先过 `sep` 清零，再按**高→低位** Horner，正好凑出 `s`。

步数：`T = (preVal k L h R s).length`（`start` 到 `endSt` 的全部符号数），
`T` 步撞 `endSt`；`T+1` 步头在状态格 `sep`；`T+1+(k+1)` 步值 = `s`、头在 `endCfg`；
`T+2+(k+1)` 步 accept。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ReadStateV3TM

open PvsNP.TapeV3
open PvsNP.ReadHeadV3TM (walkVal le_walkVal bits_le walkVal_bits_reverse)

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
def readStateδ (k : ℕ) (q : Q k) (a : Option V3Sym) : Q k × Option V3Sym × Dir :=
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
      | some V3Sym.endCfg => (acceptS k, a, Dir.stay)
      | none => (rejectS k, none, Dir.stay)
      | some (V3Sym.b _) => (rejectS k, a, Dir.stay)
      | _ => (rejectS k, a, Dir.stay)
    else if hq2 : q.val = 2 ^ k then
      match a with
      | some V3Sym.endSt => (⟨0, by positivity⟩, a, Dir.left)
      | none => (rejectS k, none, Dir.stay)
      | _ => (q, a, Dir.right)
    else (q, a, Dir.stay)

/-- **读状态机**（低位在前，右扫到 `endSt` 后左走 Horner）。 -/
def readStateV3TM (k : ℕ) : TM (Q k) (Option V3Sym) where
  start := scanS k
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun _ => none
  δ := readStateδ k

/-! ## 2. `δ` 的化简 -/

theorem δ_bit0 {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) (h2 : q.val * 2 < 2 ^ k) :
    readStateδ k q (some (V3Sym.b 0)) =
      (⟨q.val * 2, by omega⟩, some (V3Sym.b 0), Dir.left) := by
  simp [readStateδ, hq, h2]

theorem δ_bit1 {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) (h2 : q.val * 2 + 1 < 2 ^ k) :
    readStateδ k q (some (V3Sym.b 1)) =
      (⟨q.val * 2 + 1, by omega⟩, some (V3Sym.b 1), Dir.left) := by
  simp [readStateδ, hq, h2]

theorem δ_sep {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readStateδ k q (some V3Sym.sep) = (⟨0, by positivity⟩, some V3Sym.sep, Dir.left) := by
  simp [readStateδ, hq]

theorem δ_endCfg {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readStateδ k q (some V3Sym.endCfg) = (acceptS k, some V3Sym.endCfg, Dir.stay) := by
  simp [readStateδ, hq]

theorem δ_none {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readStateδ k q none = (rejectS k, none, Dir.stay) := by
  simp [readStateδ, hq]

theorem δ_bad {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) {n : ℕ} (h0 : n ≠ 0) (h1 : n ≠ 1) :
    readStateδ k q (some (V3Sym.b n)) = (rejectS k, some (V3Sym.b n), Dir.stay) := by
  unfold readStateδ
  split
  · rcases n with _ | _ | n
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl
  · rename_i h
    exact absurd hq h

theorem δ_acc_hd {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readStateδ k q (some V3Sym.hd) = (rejectS k, some V3Sym.hd, Dir.stay) := by
  simp [readStateδ, hq]

theorem δ_acc_start {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readStateδ k q (some V3Sym.start) = (rejectS k, some V3Sym.start, Dir.stay) := by
  simp [readStateδ, hq]

theorem δ_acc_endSt {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readStateδ k q (some V3Sym.endSt) = (rejectS k, some V3Sym.endSt, Dir.stay) := by
  simp [readStateδ, hq]

/-- 扫描段可安全右移的符号类（`endSt` 不在内：它是转弯点）。 -/
def ScanPass (x : V3Sym) : Prop :=
  x = V3Sym.start ∨ (∃ n, x = V3Sym.b n) ∨ x = V3Sym.sep ∨ x = V3Sym.hd
    ∨ x = V3Sym.endCfg

theorem δ_scan_pass {k : ℕ} {s : V3Sym} (h : ScanPass s) :
    readStateδ k (scanS k) (some s) = (scanS k, some s, Dir.right) := by
  rcases h with rfl | ⟨n, rfl⟩ | rfl | rfl | rfl <;> simp [readStateδ, scanS]

theorem δ_scan_endSt {k : ℕ} :
    readStateδ k (scanS k) (some V3Sym.endSt) =
      (⟨0, by positivity⟩, some V3Sym.endSt, Dir.left) := by
  simp [readStateδ, scanS]

theorem δ_scan_none {k : ℕ} :
    readStateδ k (scanS k) none = (rejectS k, none, Dir.stay) := by
  simp [readStateδ, scanS]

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
    (readStateV3TM k).move s l a ys Dir.right = ⟨s, a :: l, headOpt ys, ys.tail⟩ := by
  cases ys with
  | nil => rfl
  | cons b ys' => rfl

theorem move_left (k : ℕ) (s : Q k) (l : List (Option V3Sym)) (a : Option V3Sym)
    (ys : List (Option V3Sym)) :
    (readStateV3TM k).move s l a ys Dir.left = ⟨s, l.tail, headOpt l, a :: ys⟩ := by
  cases l with
  | nil => rfl
  | cons b l' => rfl

theorem not_halted {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k + 1)
    (l : List (Option V3Sym)) (a : Option V3Sym) (r : List (Option V3Sym)) :
    ¬ (readStateV3TM k).halted ⟨q, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hq' : q = acceptS k := h
    rw [hq'] at hq; simp [acceptS] at hq
  · have hq' : q = rejectS k := h
    rw [hq'] at hq; simp [rejectS] at hq

theorem step_right {k : ℕ} {q q' : Q k} (hq : q.val < 2 ^ k + 1) {s : V3Sym}
    (hδ : readStateδ k q (some s) = (q', some s, Dir.right))
    (l ys : List (Option V3Sym)) :
    (readStateV3TM k).step (zc k q l (some s :: ys)) = zc k q' (some s :: l) ys := by
  have hnh : ¬ (readStateV3TM k).halted ⟨q, l, some s, ys⟩ := not_halted hq l (some s) ys
  show (readStateV3TM k).step ⟨q, l, some s, ys⟩
    = ⟨q', some s :: l, headOpt ys, ys.tail⟩
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readStateV3TM k).δ q (some s) = (q', some s, Dir.right) from hδ]
  exact move_right k q' l (some s) ys

/-- 向**左**走时的配置：`W` 是「以当前读头为首、继续往左」的符号序。 -/
def wcf (k : ℕ) (q : Q k) (W : List V3Sym) (ys : List (Option V3Sym)) :
    Cfg (Q k) (Option V3Sym) :=
  ⟨q, W.tail.map some, headOpt (W.map some), ys⟩

theorem wcf_cons (k : ℕ) (q : Q k) (w : V3Sym) (W : List V3Sym)
    (ys : List (Option V3Sym)) :
    wcf k q (w :: W) ys = ⟨q, W.map some, some w, ys⟩ := rfl

theorem run_one (k : ℕ) (c : Cfg (Q k) (Option V3Sym)) :
    (readStateV3TM k).run 1 c = (readStateV3TM k).step c := rfl

theorem step_wcf_left {k : ℕ} {q q' : Q k} {w : V3Sym}
    (hδ : readStateδ k q (some w) = (q', some w, Dir.left)) (hq : q.val < 2 ^ k + 1)
    (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readStateV3TM k).step (wcf k q (w :: W) ys) = wcf k q' W (some w :: ys) := by
  have hnh : ¬ (readStateV3TM k).halted ⟨q, W.map some, some w, ys⟩ :=
    not_halted hq _ _ _
  rw [wcf_cons]
  show (readStateV3TM k).step ⟨q, W.map some, some w, ys⟩ = wcf k q' W (some w :: ys)
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readStateV3TM k).δ q (some w) = (q', some w, Dir.left) from hδ]
  show (readStateV3TM k).move q' (W.map some) (some w) ys Dir.left
    = wcf k q' W (some w :: ys)
  rw [move_left]
  cases W with
  | nil => rfl
  | cons w' W' => rfl

theorem step_wcf_stay {k : ℕ} {q q' : Q k} {w : V3Sym}
    (hδ : readStateδ k q (some w) = (q', some w, Dir.stay)) (hq : q.val < 2 ^ k + 1)
    (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readStateV3TM k).step (wcf k q (w :: W) ys) = wcf k q' (w :: W) ys := by
  have hnh : ¬ (readStateV3TM k).halted ⟨q, W.map some, some w, ys⟩ :=
    not_halted hq _ _ _
  rw [wcf_cons]
  show (readStateV3TM k).step ⟨q, W.map some, some w, ys⟩ = wcf k q' (w :: W) ys
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readStateV3TM k).δ q (some w) = (q', some w, Dir.stay) from hδ]
  rw [wcf_cons]
  rfl

/-! ## 4. 扫描段 -/

def scanCfg (k : ℕ) (xs : List V3Sym) (q : Q k) (l rest : List (Option V3Sym)) :
    Cfg (Q k) (Option V3Sym) :=
  zc k q l (xs.map some ++ rest)

theorem step_scan {k : ℕ} {s : V3Sym} {xs : List V3Sym}
    (l rest : List (Option V3Sym)) (hs : ScanPass s) :
    (readStateV3TM k).step (scanCfg k (s :: xs) (scanS k) l rest) =
      scanCfg k xs (scanS k) (some s :: l) rest := by
  show (readStateV3TM k).step (zc k (scanS k) l (some s :: (xs.map some ++ rest)))
    = zc k (scanS k) (some s :: l) (xs.map some ++ rest)
  rw [step_right (by simp [scanS]) (δ_scan_pass hs)]

theorem run_scan (k : ℕ) :
    ∀ (xs : List V3Sym) (l rest : List (Option V3Sym)),
      (∀ x ∈ xs, ScanPass x) →
      (readStateV3TM k).run xs.length (scanCfg k xs (scanS k) l rest)
        = zc k (scanS k) (xs.reverse.map some ++ l) rest
  | [], l, rest, _ => rfl
  | s :: xs, l, rest, h => by
      have hs : ScanPass s := h s (by simp)
      have hxs : ∀ x ∈ xs, ScanPass x := fun x hx => h x (by simp [hx])
      rw [List.length_cons]
      simp only [TM.run]
      rw [step_scan l rest hs, run_scan k xs (some s :: l) rest hxs]
      simp

/-! ## 5. 数值层（`walkVal` 等取自 `ReadHeadV3TM`，低位在前） -/

theorem step_bit_left {k : ℕ} {q : ℕ} (hq : q < 2 ^ k) {b : ℕ} (hb : b ≤ 1)
    (h2 : q * 2 + b < 2 ^ k) (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readStateV3TM k).step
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
      (readStateV3TM k).run W.length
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

/-! ## 6. 向左过一整格（sep 清零 + k 位） -/

theorem step_sep_left {k : ℕ} {q : ℕ} (hq : q < 2 ^ k) (W : List V3Sym)
    (ys : List (Option V3Sym)) :
    (readStateV3TM k).step (wcf k ⟨q, by omega⟩ (V3Sym.sep :: W) ys)
      = wcf k ⟨0, by positivity⟩ W (some V3Sym.sep :: ys) :=
  step_wcf_left (δ_sep (q := ⟨q, by omega⟩) hq) (by omega : q < 2 ^ k + 1) W ys

theorem cell_reverse (k v : ℕ) :
    (cell k v).reverse = V3Sym.sep :: (bits k v).reverse.map V3Sym.b := by
  simp [cell_eq]

/-- 过一格（左向）：`sep` 清零，再读 `k` 位（高→低序）。 -/
theorem run_cellrev_one (k v : ℕ) (hv : v < 2 ^ k) :
    ∀ (q : ℕ) (hq : q < 2 ^ k) (rest : List V3Sym) (ys : List (Option V3Sym)),
      (readStateV3TM k).run ((cell k v).reverse).length
          (wcf k ⟨q, by omega⟩ ((cell k v).reverse ++ rest) ys)
        = wcf k ⟨v, by omega⟩ rest
            ((bits k v).map (fun b => some (V3Sym.b b)) ++ some V3Sym.sep :: ys) := by
  intro q hq rest ys
  rw [cell_reverse, List.length_cons]
  rw [show List.length (List.map V3Sym.b (bits k v).reverse) + 1
      = 1 + (bits k v).reverse.length from by simp [Nat.add_comm]]
  rw [TM.run_add (m := 1) (n := (bits k v).reverse.length)]
  erw [show (readStateV3TM k).run 1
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

/-! ## 7. `preList` / `preVal` / 入口配置 -/

/-- `endCfg` 之前的整段（`start` 到右带最后一格）。 -/
def preList (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) : List V3Sym :=
  V3Sym.start :: (cells k L.reverse ++
    (V3Sym.hd :: ((bits k h).map V3Sym.b ++ (V3Sym.sep :: cells k R))))

/-- 扫描要一直吃到 `endSt`：`preList ++ endCfg :: cell k s`。 -/
def preVal (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) : List V3Sym :=
  preList k L h R ++ (V3Sym.endCfg :: cell k s)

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
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact bits_pass k h x hx
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact cells_pass k R x hx

theorem cell_pass (k s : ℕ) : ∀ x ∈ cell k s, ScanPass x := by
  intro x hx
  rw [cell_eq] at hx
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨b, -, rfl⟩ | rfl
  · exact Or.inr (Or.inl ⟨b, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem preVal_pass (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) :
    ∀ x ∈ preVal k L h R s, ScanPass x := by
  intro x hx
  simp only [preVal, List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact preList_pass k L h R x hx
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact cell_pass k s x hx

theorem preVal_reverse (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) :
    (preVal k L h R s).reverse
      = (cell k s).reverse ++ V3Sym.endCfg :: (preList k L h R).reverse := by
  simp [preVal, List.reverse_append, List.append_assoc]

/-- 标准入口：整条 `encodeV3` 带子、读头在 `start`。 -/
def initCfg (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) : Cfg (Q k) (Option V3Sym) :=
  zc k (scanS k) [] ((encodeV3 k ⟨L, h, R, s⟩).map some ++ tail)

/-- 扫描相位撞 `endSt`：一步左转、值清零（读头落到状态格 `sep`）。 -/
theorem step_scan_endSt (k : ℕ) (left : List (Option V3Sym))
    (ys : List (Option V3Sym)) :
    (readStateV3TM k).step ⟨scanS k, left, some V3Sym.endSt, ys⟩
      = ⟨⟨0, by positivity⟩, left.tail, headOpt left, some V3Sym.endSt :: ys⟩ := by
  have hnh : ¬ (readStateV3TM k).halted ⟨scanS k, left, some V3Sym.endSt, ys⟩ :=
    not_halted (by simp) _ _ _
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readStateV3TM k).δ (scanS k) (some V3Sym.endSt) =
      (⟨0, by positivity⟩, some V3Sym.endSt, Dir.left) from δ_scan_endSt]
  show (readStateV3TM k).move ⟨0, by positivity⟩ left (some V3Sym.endSt) ys Dir.left
    = ⟨⟨0, by positivity⟩, left.tail, headOpt left, some V3Sym.endSt :: ys⟩
  rw [move_left]

/-- 扫描相位撞空白：一步 reject。 -/
theorem step_scan_none (k : ℕ) (left : List (Option V3Sym)) :
    (readStateV3TM k).step ⟨scanS k, left, none, []⟩
      = ⟨rejectS k, left, none, []⟩ := by
  have hnh : ¬ (readStateV3TM k).halted ⟨scanS k, left, none, []⟩ :=
    not_halted (by simp) _ _ _
  rw [SeqTM.step_def, ite_eq_right hnh,
    show (readStateV3TM k).δ (scanS k) none = (rejectS k, none, Dir.stay) from δ_scan_none]
  rfl

/-! ## 8. `readStateV3_find` -/

theorem readStateV3_find (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) :
    (readStateV3TM k).run (preVal k L h R s).length
        (scanCfg k (preVal k L h R s) (scanS k) [] (some V3Sym.endSt :: tail))
      = zc k (scanS k) ((preVal k L h R s).reverse.map some)
          (some V3Sym.endSt :: tail) ∧
    (readStateV3TM k).run ((preVal k L h R s).length + 1)
        (scanCfg k (preVal k L h R s) (scanS k) [] (some V3Sym.endSt :: tail))
      = wcf k ⟨0, by positivity⟩ (preVal k L h R s).reverse
          (some V3Sym.endSt :: tail) := by
  constructor
  · rw [run_scan k (preVal k L h R s) [] (some V3Sym.endSt :: tail)
      (preVal_pass k L h R s), List.append_nil]
  · rw [TM.run_add (m := (preVal k L h R s).length) (n := 1),
      run_scan k (preVal k L h R s) [] (some V3Sym.endSt :: tail)
        (preVal_pass k L h R s), List.append_nil]
    show (readStateV3TM k).step
        ⟨scanS k, (preVal k L h R s).reverse.map some, some V3Sym.endSt, tail⟩
      = wcf k ⟨0, by positivity⟩ (preVal k L h R s).reverse
          (some V3Sym.endSt :: tail)
    rw [step_scan_endSt]
    simp [wcf]

/-! ## 9. 走到 `endCfg` 时的精确配置（值 = 状态 `s`） -/

theorem readStateV3_valcfg (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hs : s < 2 ^ k) :
    (readStateV3TM k).run ((preVal k L h R s).length + 1 + (cell k s).length)
        (initCfg k L h R s tail)
      = wcf k ⟨s, by omega⟩ (V3Sym.endCfg :: (preList k L h R).reverse)
          ((bits k s).map (fun b => some (V3Sym.b b)) ++
            (some V3Sym.sep :: (some V3Sym.endSt :: tail))) := by
  have hinit : initCfg k L h R s tail
      = scanCfg k (preVal k L h R s) (scanS k) [] (some V3Sym.endSt :: tail) := by
    simp [initCfg, scanCfg, preVal, preList, encodeV3, cell_eq, List.map_append,
      List.append_assoc]
  obtain ⟨-, hfind1⟩ := readStateV3_find k L h R s tail
  rw [hinit, TM.run_add (m := (preVal k L h R s).length + 1)
    (n := (cell k s).length), hfind1, preVal_reverse]
  have hZ := run_cellrev_one k s hs 0 (by positivity)
    (V3Sym.endCfg :: (preList k L h R).reverse) (some V3Sym.endSt :: tail)
  rw [show (cell k s).length = (cell k s).reverse.length from by simp]
  rw [hZ]

/-- 再一步 accept。 -/
theorem readStateV3_acceptcfg (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hs : s < 2 ^ k) :
    (readStateV3TM k).run ((preVal k L h R s).length + 1 + (cell k s).length + 1)
        (initCfg k L h R s tail)
      = wcf k (acceptS k) (V3Sym.endCfg :: (preList k L h R).reverse)
          ((bits k s).map (fun b => some (V3Sym.b b)) ++
            (some V3Sym.sep :: (some V3Sym.endSt :: tail))) := by
  rw [show ((preVal k L h R s).length + 1 + (cell k s).length + 1)
      = ((preVal k L h R s).length + 1 + (cell k s).length) + 1 from rfl,
    TM.run_add (m := (preVal k L h R s).length + 1 + (cell k s).length) (n := 1),
    readStateV3_valcfg k L h R s tail hs]
  rw [run_one, step_wcf_stay (k := k) (q := ⟨s, by omega⟩) (q' := acceptS k)
    (δ_endCfg (k := k) (q := ⟨s, by omega⟩) (by omega))
    (by show s < 2 ^ k + 1; omega) _ _]

/-! ## 10. `readStateV3_run` -/

theorem readStateV3_run (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hs : s < 2 ^ k) :
    ((readStateV3TM k).run ((preVal k L h R s).length + 1 + (cell k s).length)
        (initCfg k L h R s tail)).state.val = s ∧
    ((readStateV3TM k).run ((preVal k L h R s).length + 1 + (cell k s).length + 1)
        (initCfg k L h R s tail)).state = acceptS k := by
  constructor
  · rw [readStateV3_valcfg k L h R s tail hs]; rfl
  · rw [readStateV3_acceptcfg k L h R s tail hs]; rfl

/-! ## 11. `readStateV3_tape_eq`：带子逐字不变 -/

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

theorem readStateV3_tape_eq (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hs : s < 2 ^ k) :
    ((readStateV3TM k).run ((preVal k L h R s).length + 1 + (cell k s).length + 1)
        (initCfg k L h R s tail)).left.reverse ++
      ((readStateV3TM k).run ((preVal k L h R s).length + 1 + (cell k s).length + 1)
        (initCfg k L h R s tail)).head ::
      ((readStateV3TM k).run ((preVal k L h R s).length + 1 + (cell k s).length + 1)
        (initCfg k L h R s tail)).right
      = (initCfg k L h R s tail).left.reverse ++ (initCfg k L h R s tail).head ::
        (initCfg k L h R s tail).right := by
  rw [readStateV3_acceptcfg k L h R s tail hs]
  rw [flat_wcf _ _ _ _ (by simp)]
  rw [show initCfg k L h R s tail
      = zc k (scanS k) [] ((encodeV3 k ⟨L, h, R, s⟩).map some ++ tail) from rfl]
  rw [flat_zc _ _ _ _ (by
    cases tail with
    | nil => simp [encodeV3]
    | cons a t => simp)]
  simp [preList, encodeV3, cell_eq, List.map_append, List.reverse_append,
    List.append_assoc]

/-! ## 12. `readStateV3_reject` -/

/-- 扫描路上撞空白（没见到 `endSt`）⇒ reject。 -/
theorem readStateV3_reject_none (k : ℕ) (pre : List V3Sym)
    (hpre : ∀ x ∈ pre, ScanPass x) :
    (readStateV3TM k).run (pre.length + 1) (scanCfg k pre (scanS k) [] [])
      = zc k (rejectS k) (pre.reverse.map some) [] := by
  rw [TM.run_add (m := pre.length) (n := 1), run_scan k pre [] [] hpre, List.append_nil]
  show (readStateV3TM k).step
      ⟨scanS k, pre.reverse.map some, none, []⟩ = _
  rw [step_scan_none]
  rfl

/-- 累加相位读到值域外的位（`b n, n ≥ 2`）⇒ 一步 reject。 -/
theorem readStateV3_reject_bad (k : ℕ) {q : ℕ} (hq : q < 2 ^ k) {n : ℕ}
    (h0 : n ≠ 0) (h1 : n ≠ 1) (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readStateV3TM k).step (wcf k ⟨q, by omega⟩ (V3Sym.b n :: W) ys)
      = wcf k (rejectS k) (V3Sym.b n :: W) ys := by
  exact step_wcf_stay (δ_bad (q := ⟨q, by omega⟩) hq h0 h1)
    (by omega : q < 2 ^ k + 1) W ys

/-- 累加相位撞 `endSt`（缺 `endCfg` 等畸形带）⇒ 一步 reject。 -/
theorem readStateV3_reject_endSt (k : ℕ) {q : ℕ} (hq : q < 2 ^ k)
    (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readStateV3TM k).step (wcf k ⟨q, by omega⟩ (V3Sym.endSt :: W) ys)
      = wcf k (rejectS k) (V3Sym.endSt :: W) ys := by
  exact step_wcf_stay (δ_acc_endSt (q := ⟨q, by omega⟩) hq)
    (by omega : q < 2 ^ k + 1) W ys

/-- 累加相位撞 `hd`（状态格缺 `endCfg`）⇒ 一步 reject。 -/
theorem readStateV3_reject_hd (k : ℕ) {q : ℕ} (hq : q < 2 ^ k)
    (W : List V3Sym) (ys : List (Option V3Sym)) :
    (readStateV3TM k).step (wcf k ⟨q, by omega⟩ (V3Sym.hd :: W) ys)
      = wcf k (rejectS k) (V3Sym.hd :: W) ys := by
  exact step_wcf_stay (δ_acc_hd (q := ⟨q, by omega⟩) hq)
    (by omega : q < 2 ^ k + 1) W ys

/-! ## 13. `readStateV3_wf` 与 decide 小测（k = 2, s = 1） -/

theorem readStateV3_wf (k : ℕ) : SeqTM.WF (readStateV3TM k) := by
  intro q a hq
  have hval : ¬ q.val < 2 ^ k := by
    rcases hq with h | h
    · rw [h]; simp [readStateV3TM]
    · rw [h]; simp [readStateV3TM]
  have hval2 : ¬ q.val = 2 ^ k := by
    rcases hq with h | h
    · rw [h]; simp [readStateV3TM]
    · rw [h]; simp [readStateV3TM]
  simp [readStateV3TM, readStateδ, hval, hval2]

/-- `k = 2`，状态 `1 = 01₂`（非回文，`s=0/3` 会骗人）：
13 步后值 = 1、读头正落在 `endCfg` 上。 -/
example :
    ((readStateV3TM 2).run 13
      ⟨⟨2 ^ 2, by decide⟩, [], some V3Sym.start,
        [some V3Sym.hd, some (V3Sym.b 0), some (V3Sym.b 0), some V3Sym.sep,
          some V3Sym.endCfg, some (V3Sym.b 1), some (V3Sym.b 0), some V3Sym.sep,
          some V3Sym.endSt]⟩).state
      = (⟨1, by decide⟩ : Q 2) := by decide

example :
    ((readStateV3TM 2).run 14
      ⟨⟨2 ^ 2, by decide⟩, [], some V3Sym.start,
        [some V3Sym.hd, some (V3Sym.b 0), some (V3Sym.b 0), some V3Sym.sep,
          some V3Sym.endCfg, some (V3Sym.b 1), some (V3Sym.b 0), some V3Sym.sep,
          some V3Sym.endSt]⟩).state
      = acceptS 2 := by decide

/-! ## 14. 公理表 -/

#print axioms PvsNP.ReadStateV3TM.readStateV3_find
#print axioms PvsNP.ReadStateV3TM.readStateV3_run
#print axioms PvsNP.ReadStateV3TM.readStateV3_tape_eq
#print axioms PvsNP.ReadStateV3TM.readStateV3_reject_none
#print axioms PvsNP.ReadStateV3TM.readStateV3_reject_bad
#print axioms PvsNP.ReadStateV3TM.readStateV3_reject_endSt
#print axioms PvsNP.ReadStateV3TM.readStateV3_wf

end ReadStateV3TM
end PvsNP
