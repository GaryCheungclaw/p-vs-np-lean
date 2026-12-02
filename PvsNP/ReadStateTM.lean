import PvsNP.TapeV2
import PvsNP.StateBlock
import PvsNP.SeqTM

/-!
# L6h · 读状态机 `readStateTM`（扫到 `endCfg` 后把 k 位状态块读进状态）

交接卡：`CARD_L6h_读状态机.md`。

布局（`TapeV2`）：
`start · 左带(d) · hd h · 右带(d) · endCfg · 状态块 · endSt`。
本机从最左（或任意扫描段起点）向右扫，跨过 `d / hd / start / endCfg`，
进入 `endCfg` 右侧的 k 位状态块，把值读进**有限状态**，撞 `endSt` 收尾。

## 状态（严格 `Fin (2^k + 2)`，状态里没有 `List`）

* `0 … 2^k-1`：累加器（已读位的值）；
* `2^k`：accept；`2^k+1`：reject。

「找 `endCfg`」不另设状态：扫描段与读块段**靠符号类区分**——
`start / endCfg / d _ / hd _` 一律原样右移；`st 0 / st 1` 是位，做 Horner；
`st n (n ≥ 2)` 是坏位，reject；`endSt` 收尾 accept；空白 `none` reject。
布局保证 `endCfg` 左侧只出现第一类符号，故两类互不干扰。

## 与卡的出入（关键，必须写清）

1. **块在带上必须「高位在前」**。卡面要求「低位在前累加 `acc ← acc + b·2^i`」，
   但 `2^k + 2` 个状态里 `2^k` 个已被累加值占满，还要 accept / reject，
   **放不下位索引 `i` 的计数器**（信息量：`(i, acc)` 对子远超 `2^k`）。
   Horner `q ← 2q + b` 不需要 `i`，但只能**高位先读**才得到 `n`。
   所以 `readState_run` 的前提写成带子
   `endCfg :: (stateBlock k n).reverse ++ [endSt]`（即 `stateBlock` 的反序）；
   若坚持 `stateBlock` 原序（低位在前），要么读出来的是位反转值，
   要么加一个相位状态倒着读（状态数变 `2^k + 3`）。
2. **没有计数器** ⇒ 块长由 `endSt` 终止：短块会被当前前缀值 accept；
   过长且高位非零会撞「累加溢出守卫」而 reject（`2q + b ≥ 2^k`）。
3. 因为扫描段与块段共用一个状态族，块内混进 `d / hd / start / endCfg`
   会被当成「还没到 endSt」而跳过（同一状态同一符号不能既右移又 reject）。
   `readState_reject_bad` 覆盖的是**值域外的位**（`st n, n ≥ 2`）。
4. 「accept 且状态 = n」无法同时成立（accept 必须独占一个状态，同 L6d 口径）：
   `d+1+k` 步后状态值 = `n`（读头停在 `endSt` 上），再 `+1` 步 accept。

## 步数

`d = pre.length`（起点到 `endCfg` 之前共 `d` 格）：

* `d` 步：读头落在 `endCfg` 上（`readState_find` 前半）；
* `d+1` 步：跨进块首格，进入读块相位；
* `d+1+k` 步：值 `n` 在状态里，读头停在 `endSt`；
* `d+1+k+1` 步：accept。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ReadStateTM

open PvsNP.TapeL5g PvsNP.StateBlock
open PvsNP.TapeV2

/-! ## 1. 状态与数值层 -/

/-- 状态空间：`0..2^k-1` 累加值，`2^k` accept，`2^k+1` reject。 -/
abbrev Q (k : ℕ) := Fin (2 ^ k + 2)

def acceptS (k : ℕ) : Q k := ⟨2 ^ k, by omega⟩
def rejectS (k : ℕ) : Q k := ⟨2 ^ k + 1, by omega⟩

@[simp] theorem acceptS_val (k : ℕ) : (acceptS k).val = 2 ^ k := rfl
@[simp] theorem rejectS_val (k : ℕ) : (rejectS k).val = 2 ^ k + 1 := rfl

/-- 位串数值（低位在前）：`blkNum [b₀,…,b_{k-1}] = Σ bᵢ·2ⁱ`。 -/
def blkNum : List ℕ → ℕ
  | [] => 0
  | b :: t => blkNum t * 2 + b

/-- 机器读向的 Horner（从左往右）。 -/
def walkVal (q : ℕ) : List ℕ → ℕ
  | [] => q
  | b :: t => walkVal (q * 2 + b) t

/-- `foldl` 版 Horner。 -/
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

/-- 反序后 Horner = 原序的低位在前数值。 -/
theorem foldVal_reverse_eq_blkNum (l : List ℕ) : foldVal l.reverse = blkNum l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
      rw [List.reverse_cons, foldVal_append_singleton, ih]
      rfl

theorem le_walkVal (q : ℕ) : ∀ l : List ℕ, q ≤ walkVal q l
  | [] => le_rfl
  | b :: t => le_trans (by omega) (le_walkVal (q * 2 + b) t)

/-- 位串 Horner 的上界：`walkVal q l ≤ (q+1)·2^|l| - 1`。 -/
theorem walkVal_le (q : ℕ) : ∀ (l : List ℕ), (∀ b ∈ l, b ≤ 1) →
    walkVal q l ≤ (q + 1) * 2 ^ l.length - 1
  | [], _ => by simp [walkVal]
  | b :: t, h => by
      have hb : b ≤ 1 := h b (by simp)
      have ht : ∀ x ∈ t, x ≤ 1 := fun x hx => h x (by simp [hx])
      have ih := walkVal_le (q * 2 + b) t ht
      rw [List.length_cons, Nat.pow_succ]
      show walkVal (q * 2 + b) t ≤ (q + 1) * (2 ^ t.length * 2) - 1
      have h1 : q * 2 + b + 1 ≤ (q + 1) * 2 := by omega
      have hm : (q * 2 + b + 1) * 2 ^ t.length ≤ ((q + 1) * 2) * 2 ^ t.length :=
        Nat.mul_le_mul_right _ h1
      rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ t.length)] at hm
      exact le_trans ih (Nat.sub_le_sub_right hm 1)

/-! ## 2. 状态块（带上高位在前） -/

/-- 块的第 `i` 位（低位在前）。 -/
def blkV2Bits (k n : ℕ) : List ℕ := (List.range k).map (fun i => n / 2 ^ i % 2)

theorem blkV2Bits_length (k n : ℕ) : (blkV2Bits k n).length = k := by
  simp [blkV2Bits]

theorem blkV2Bits_le (k n : ℕ) : ∀ b ∈ blkV2Bits k n, b ≤ 1 := by
  intro b hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
  have h2 := Nat.mod_lt (n / 2 ^ i) (by decide : 0 < 2)
  omega

theorem stateBlock_eq_blkV2Bits (k n : ℕ) :
    stateBlock k n = (blkV2Bits k n).map (fun b => LSym.st b) := by
  simp [stateBlock, blkV2Bits, List.map_map]

/-- `st` 壳与 `stateBlockVal` 的数值对齐。 -/
theorem stateBlockVal_map_st (L : List ℕ) (h : ∀ b ∈ L, b ≤ 1) :
    stateBlockVal (L.map (fun b => LSym.st b)) = some (blkNum L) := by
  induction L with
  | nil => rfl
  | cons b t ih =>
      have hb : b ≤ 1 := h b (by simp)
      have ht : ∀ x ∈ t, x ≤ 1 := fun x hx => h x (by simp [hx])
      have hst : stVal (LSym.st b) = some b := stVal_st_of_le_one hb
      simp only [List.map_cons, stateBlockVal, blkNum, hst, ih ht]
      rfl

/-- **块值**：`blkV2Bits k n` 的低位在前数值就是 `n`（界内）。 -/
theorem blkNum_blkV2Bits (k n : ℕ) (hn : n < 2 ^ k) : blkNum (blkV2Bits k n) = n := by
  have h1 := stateBlockVal_map_st (blkV2Bits k n) (blkV2Bits_le k n)
  rw [← stateBlock_eq_blkV2Bits] at h1
  rw [stateBlockVal_block k n hn] at h1
  exact (Option.some.inj h1).symm

/-! ## 3. 机器 -/

/-- 位符号。 -/
def bitSym (b : ℕ) : Option V2Sym := some (V2Sym.st b)

/-- 转移：
* 累加态 + `st 0`/`st 1` → Horner 累加、右移（溢出则 reject）；
* 累加态 + `endSt` → accept（不动）；
* 累加态 + `st n (n ≥ 2)` → reject（不动）；
* 累加态 + 空白 → reject（不动）；
* 累加态 + `start`/`endCfg`/`d`/`hd` → 原样右移（扫描段）；
* 停机态 → 自环。 -/
def readStateδ (k : ℕ) (q : Q k) (a : Option V2Sym) : Q k × Option V2Sym × Dir :=
  if h : q.val < 2 ^ k then
    match a with
    | some (V2Sym.st 0) =>
        if h2 : q.val * 2 < 2 ^ k then (⟨q.val * 2, by omega⟩, a, Dir.right)
        else (rejectS k, a, Dir.stay)
    | some (V2Sym.st 1) =>
        if h2 : q.val * 2 + 1 < 2 ^ k then (⟨q.val * 2 + 1, by omega⟩, a, Dir.right)
        else (rejectS k, a, Dir.stay)
    | some V2Sym.endSt => (acceptS k, a, Dir.stay)
    | none => (rejectS k, none, Dir.stay)
    | some (V2Sym.st _) => (rejectS k, a, Dir.stay)
    | _ => (q, a, Dir.right)
  else (q, a, Dir.stay)

/-- **读状态机**。 -/
def readStateTM (k : ℕ) : TM (Q k) (Option V2Sym) where
  start := ⟨0, by positivity⟩
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun b => some (V2Sym.st (if b then 1 else 0))
  δ := readStateδ k

/-! ## 4. `δ` 的化简 -/

theorem δ_bit0 {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) (h2 : q.val * 2 < 2 ^ k) :
    readStateδ k q (some (V2Sym.st 0)) =
      (⟨q.val * 2, by omega⟩, some (V2Sym.st 0), Dir.right) := by
  simp [readStateδ, hq, h2]

theorem δ_bit1 {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) (h2 : q.val * 2 + 1 < 2 ^ k) :
    readStateδ k q (some (V2Sym.st 1)) =
      (⟨q.val * 2 + 1, by omega⟩, some (V2Sym.st 1), Dir.right) := by
  simp [readStateδ, hq, h2]

theorem δ_endSt {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readStateδ k q (some V2Sym.endSt) = (acceptS k, some V2Sym.endSt, Dir.stay) := by
  simp [readStateδ, hq]

theorem δ_none {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readStateδ k q none = (rejectS k, none, Dir.stay) := by
  simp [readStateδ, hq]

theorem δ_st_bad {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) {n : ℕ}
    (h0 : n ≠ 0) (h1 : n ≠ 1) :
    readStateδ k q (some (V2Sym.st n)) =
      (rejectS k, some (V2Sym.st n), Dir.stay) := by
  unfold readStateδ
  split
  · rcases n with _ | _ | n
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl
  · rename_i h
    exact absurd hq h

/-- 扫描段可安全右移的符号类。 -/
def PassThru (x : V2Sym) : Prop :=
  x = V2Sym.start ∨ x = V2Sym.endCfg ∨ (∃ m, x = V2Sym.d m) ∨ (∃ m, x = V2Sym.hd m)

theorem δ_pass {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) {s : V2Sym}
    (h : PassThru s) :
    readStateδ k q (some s) = (q, some s, Dir.right) := by
  rcases h with rfl | rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp [readStateδ, hq]

/-! ## 5. zipper 配置与单步 -/

def headOpt : List (Option V2Sym) → Option V2Sym
  | [] => none
  | a :: _ => a

/-- 「剩余带面在右」的配置：`ys` 是还没读的格子（头在 `ys` 首格）。 -/
def zc (k : ℕ) (q : Q k) (l ys : List (Option V2Sym)) : Cfg (Q k) (Option V2Sym) :=
  ⟨q, l, headOpt ys, ys.tail⟩

@[simp] theorem zc_state (k q l ys) : (zc k q l ys).state = q := rfl
@[simp] theorem zc_left (k q l ys) : (zc k q l ys).left = l := rfl
@[simp] theorem zc_right (k q l ys) : (zc k q l ys).right = ys.tail := rfl
@[simp] theorem zc_head_cons (k q l a ys) : (zc k q l (a :: ys)).head = a := rfl
@[simp] theorem zc_head_nil (k q l) : (zc k q l []).head = none := rfl

/-- 右移一步的 zipper 形状（`blank = none`）。 -/
theorem move_right {Q : Type} [DecidableEq Q] (M : TM Q (Option V2Sym))
    (hb : M.blank = none) (s : Q) (l : List (Option V2Sym)) (a : Option V2Sym)
    (ys : List (Option V2Sym)) :
    M.move s l a ys Dir.right = ⟨s, a :: l, headOpt ys, ys.tail⟩ := by
  cases ys with
  | nil => simp [TM.move, hb, headOpt]
  | cons b ys' => rfl

/-- 累加态不停机。 -/
theorem not_halted {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k)
    (l : List (Option V2Sym)) (a : Option V2Sym) (r : List (Option V2Sym)) :
    ¬ (readStateTM k).halted ⟨q, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hq' : q = acceptS k := h
    rw [hq'] at hq
    simp at hq
  · have hq' : q = rejectS k := h
    rw [hq'] at hq
    simp at hq

/-- 扫描段/读位段共用的「原样右移」一步。 -/
theorem step_right {k : ℕ} {q q' : Q k} (hq : q.val < 2 ^ k) {s : V2Sym}
    (hδ : readStateδ k q (some s) = (q', some s, Dir.right))
    (l ys : List (Option V2Sym)) :
    (readStateTM k).step (zc k q l (some s :: ys)) = zc k q' (some s :: l) ys := by
  have hnh : ¬ (readStateTM k).halted ⟨q, l, some s, ys⟩ := not_halted hq l (some s) ys
  show (readStateTM k).step ⟨q, l, some s, ys⟩ = ⟨q', some s :: l, headOpt ys, ys.tail⟩
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (readStateTM k).δ q (some s) = (q', some s, Dir.right) from hδ]
  exact move_right (readStateTM k) rfl q' l (some s) ys

/-- 读到 `endSt`：一步 accept（stay），带子不动。 -/
theorem step_endSt {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k)
    (l ys : List (Option V2Sym)) :
    (readStateTM k).step (zc k q l (some V2Sym.endSt :: ys))
      = zc k (acceptS k) l (some V2Sym.endSt :: ys) := by
  have hnh : ¬ (readStateTM k).halted ⟨q, l, some V2Sym.endSt, ys⟩ :=
    not_halted hq l (some V2Sym.endSt) ys
  show (readStateTM k).step ⟨q, l, some V2Sym.endSt, ys⟩
    = ⟨acceptS k, l, some V2Sym.endSt, ys⟩
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (readStateTM k).δ q (some V2Sym.endSt) =
        (acceptS k, some V2Sym.endSt, Dir.stay) from δ_endSt hq]
  rfl

/-- 撞空白：一步 reject（stay）。 -/
theorem step_none {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k)
    (l : List (Option V2Sym)) :
    (readStateTM k).step (zc k q l []) = zc k (rejectS k) l [] := by
  have hnh : ¬ (readStateTM k).halted ⟨q, l, none, []⟩ := not_halted hq l none []
  show (readStateTM k).step ⟨q, l, none, []⟩ = ⟨rejectS k, l, none, []⟩
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (readStateTM k).δ q none = (rejectS k, none, Dir.stay) from δ_none hq]
  rfl

/-- 读到值域外的位（`st n, n ≥ 2`）：一步 reject（stay）。 -/
theorem step_st_bad {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) {n : ℕ}
    (h0 : n ≠ 0) (h1 : n ≠ 1) (l ys : List (Option V2Sym)) :
    (readStateTM k).step (zc k q l (some (V2Sym.st n) :: ys))
      = zc k (rejectS k) l (some (V2Sym.st n) :: ys) := by
  have hnh : ¬ (readStateTM k).halted ⟨q, l, some (V2Sym.st n), ys⟩ :=
    not_halted hq l (some (V2Sym.st n)) ys
  show (readStateTM k).step ⟨q, l, some (V2Sym.st n), ys⟩
    = ⟨rejectS k, l, some (V2Sym.st n), ys⟩
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (readStateTM k).δ q (some (V2Sym.st n)) =
        (rejectS k, some (V2Sym.st n), Dir.stay) from δ_st_bad hq h0 h1]
  rfl

/-! ## 6. 扫描段 -/

/-- 扫描配置：还没读 `xs`，再往右是 `rest`。 -/
def scanCfg (k : ℕ) (xs : List V2Sym) (q : Q k) (l rest : List (Option V2Sym)) :
    Cfg (Q k) (Option V2Sym) :=
  zc k q l (xs.map (fun x => some x) ++ rest)

theorem step_scan {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) {s : V2Sym} {xs : List V2Sym}
    (l rest : List (Option V2Sym)) (hs : PassThru s) :
    (readStateTM k).step (scanCfg k (s :: xs) q l rest) = scanCfg k xs q (some s :: l) rest := by
  show (readStateTM k).step (zc k q l (some s :: (xs.map (fun x => some x) ++ rest)))
    = zc k q (some s :: l) (xs.map (fun x => some x) ++ rest)
  rw [step_right hq (δ_pass hq hs)]

/-- 扫描段走完：状态不变，读头落在 `rest` 首格，带子只是「换了读头写法」。 -/
theorem run_scan (k : ℕ) (q : Q k) (hq : q.val < 2 ^ k) :
    ∀ (xs : List V2Sym) (l rest : List (Option V2Sym)),
      (∀ x ∈ xs, PassThru x) →
      (readStateTM k).run xs.length (scanCfg k xs q l rest)
        = zc k q (xs.reverse.map (fun x => some x) ++ l) rest
  | [], l, rest, _ => rfl
  | s :: xs, l, rest, h => by
      have hs : PassThru s := h s (by simp)
      have hxs : ∀ x ∈ xs, PassThru x := fun x hx => h x (by simp [hx])
      rw [List.length_cons]
      simp only [TM.run]
      rw [step_scan hq l rest hs, run_scan k q hq xs (some s :: l) rest hxs]
      simp

/-! ## 7. 读块段（Horner） -/

/-- 读一个位：累加并右移。 -/
theorem step_bit {k : ℕ} {q : ℕ} (hq : q < 2 ^ k) {b : ℕ} (hb : b ≤ 1)
    (h2 : q * 2 + b < 2 ^ k) (l ys : List (Option V2Sym)) :
    (readStateTM k).step (zc k ⟨q, by omega⟩ l (bitSym b :: ys))
      = zc k ⟨q * 2 + b, by omega⟩ (bitSym b :: l) ys := by
  interval_cases b
  · have h2' : q * 2 < 2 ^ k := by omega
    exact step_right hq (δ_bit0 (q := ⟨q, by omega⟩) hq h2') l ys
  · exact step_right hq (δ_bit1 (q := ⟨q, by omega⟩) hq h2) l ys

/-- 读满一串位：状态值 = `walkVal`，带子只是换了读头写法。 -/
theorem run_bits (k : ℕ) :
    ∀ (W : List ℕ) (q : ℕ) (hq : q < 2 ^ k) (l rest : List (Option V2Sym))
      (_hbits : ∀ b ∈ W, b ≤ 1) (hfin : walkVal q W < 2 ^ k),
      (readStateTM k).run W.length (zc k ⟨q, by omega⟩ l (W.map bitSym ++ rest))
        = zc k ⟨walkVal q W, by omega⟩ (W.reverse.map bitSym ++ l) rest
  | [], q, hq, l, rest, _, _ => rfl
  | b :: t, q, hq, l, rest, hbits, hfin => by
      have hb : b ≤ 1 := hbits b (by simp)
      have hbt : ∀ x ∈ t, x ≤ 1 := fun x hx => hbits x (by simp [hx])
      have hfin' : walkVal (q * 2 + b) t < 2 ^ k := hfin
      have hbnd : q * 2 + b < 2 ^ k :=
        lt_of_le_of_lt (le_walkVal (q * 2 + b) t) hfin'
      rw [List.length_cons]
      simp only [TM.run]
      rw [show (zc k ⟨q, by omega⟩ l ((b :: t).map bitSym ++ rest))
            = zc k ⟨q, by omega⟩ l (bitSym b :: (t.map bitSym ++ rest)) from rfl]
      rw [step_bit hq hb hbnd l (t.map bitSym ++ rest)]
      rw [run_bits k t (q * 2 + b) hbnd (bitSym b :: l) rest hbt hfin']
      simp [walkVal]

/-! ## 8. `readState_find`：右扫到 `endCfg`，再一步进读块相位 -/

theorem readState_find (k : ℕ) (q : Q k) (hq : q.val < 2 ^ k)
    (l : List (Option V2Sym)) (pre : List V2Sym) (rest : List (Option V2Sym))
    (hpre : ∀ x ∈ pre, PassThru x) :
    (readStateTM k).run pre.length (scanCfg k pre q l (some V2Sym.endCfg :: rest))
        = zc k q (pre.reverse.map (fun x => some x) ++ l) (some V2Sym.endCfg :: rest) ∧
    (readStateTM k).run (pre.length + 1) (scanCfg k pre q l (some V2Sym.endCfg :: rest))
        = zc k q (some V2Sym.endCfg :: (pre.reverse.map (fun x => some x) ++ l)) rest := by
  constructor
  · rw [run_scan k q hq pre l (some V2Sym.endCfg :: rest) hpre]
  · rw [TM.run_add (m := pre.length) (n := 1),
        run_scan k q hq pre l (some V2Sym.endCfg :: rest) hpre]
    show (readStateTM k).run 1
        (zc k q (pre.reverse.map (fun x => some x) ++ l) (some V2Sym.endCfg :: rest)) = _
    show (readStateTM k).step
        (zc k q (pre.reverse.map (fun x => some x) ++ l) (some V2Sym.endCfg :: rest)) = _
    rw [step_right hq (δ_pass hq (Or.inr (Or.inl rfl)))]

/-! ## 9. `readState_run`：完整带子上读满 k 位得 `n`，再一步 accept -/

/-- 起点到 `endCfg` 之前的那一段（V2 布局，左带反序）。 -/
def preOf (L : List ℕ) (h : ℕ) (R : List ℕ) : List V2Sym :=
  V2Sym.start :: (L.reverse.map V2Sym.d ++ V2Sym.hd h :: R.map V2Sym.d)

theorem preOf_length (L : List ℕ) (h : ℕ) (R : List ℕ) :
    (preOf L h R).length = L.length + R.length + 2 := by
  simp [preOf]
  omega

theorem preOf_pass (L : List ℕ) (h : ℕ) (R : List ℕ) :
    ∀ x ∈ preOf L h R, PassThru x := by
  intro x hx
  simp only [preOf, List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | (⟨m, -, rfl⟩ | rfl | ⟨m, -, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))

/-- 标准入口：读头在 `start`，带子是完整 V2 布局（状态块**高位在前**）。 -/
def initCfg (k : ℕ) (n : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (tail : List (Option V2Sym)) : Cfg (Q k) (Option V2Sym) :=
  scanCfg k (preOf L h R) ⟨0, by positivity⟩ []
    (some V2Sym.endCfg ::
      ((blkV2Bits k n).reverse.map bitSym ++ some V2Sym.endSt :: tail))

theorem readState_run (k n : ℕ) (hn : n < 2 ^ k) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (tail : List (Option V2Sym)) :
    let d := (preOf L h R).length
    ((readStateTM k).run ((d + 1) + k) (initCfg k n L h R tail)).state.val = n ∧
    ((readStateTM k).run ((d + 1) + k + 1) (initCfg k n L h R tail)).state = acceptS k := by
  intro d
  have hfind := readState_find k ⟨0, by positivity⟩ (by simp) [] (preOf L h R)
    ((blkV2Bits k n).reverse.map bitSym ++ some V2Sym.endSt :: tail) (preOf_pass L h R)
  obtain ⟨-, hfind1⟩ := hfind
  have hbits : ∀ b ∈ (blkV2Bits k n).reverse, b ≤ 1 := by
    intro b hb
    rw [List.mem_reverse] at hb
    exact blkV2Bits_le k n b hb
  have hval : walkVal 0 (blkV2Bits k n).reverse = n := by
    rw [← foldVal_eq_walkVal, foldVal_reverse_eq_blkNum, blkNum_blkV2Bits k n hn]
  have hfin : walkVal 0 (blkV2Bits k n).reverse < 2 ^ k := by rw [hval]; exact hn
  have hvalcfg : (readStateTM k).run ((d + 1) + k) (initCfg k n L h R tail)
      = zc k ⟨n, by omega⟩
          ((blkV2Bits k n).map bitSym ++ some V2Sym.endCfg ::
            (preOf L h R).reverse.map (fun x => some x))
          (some V2Sym.endSt :: tail) := by
    show (readStateTM k).run (((preOf L h R).length + 1) + k)
        (scanCfg k (preOf L h R) ⟨0, by positivity⟩ []
          (some V2Sym.endCfg ::
            ((blkV2Bits k n).reverse.map bitSym ++ some V2Sym.endSt :: tail))) = _
    rw [TM.run_add (m := (preOf L h R).length + 1) (n := k), hfind1]
    simp only [List.append_nil]
    have hlen : ((blkV2Bits k n).reverse).length = k := by simp [blkV2Bits_length]
    have hrun := run_bits k ((blkV2Bits k n).reverse) 0 (by positivity)
      (some V2Sym.endCfg :: (preOf L h R).reverse.map (fun x => some x))
      (some V2Sym.endSt :: tail) hbits hfin
    rw [hlen] at hrun
    rw [hrun, List.reverse_reverse]
    congr 1
    exact Fin.ext hval
  constructor
  · rw [hvalcfg]
    show (⟨n, by omega⟩ : Q k).val = n
    rfl
  · rw [show ((d + 1) + k + 1) = ((d + 1) + k) + 1 from rfl,
        TM.run_add (m := (d + 1) + k) (n := 1), hvalcfg]
    change ((readStateTM k).step
      (zc k ⟨n, by omega⟩
        ((blkV2Bits k n).map bitSym ++ some V2Sym.endCfg ::
          (preOf L h R).reverse.map (fun x => some x))
        (some V2Sym.endSt :: tail))).state = acceptS k
    rw [step_endSt (q := ⟨n, by omega⟩) hn]
    rfl

/-! ## 10. `readState_tape_eq`：带子逐字不变 -/

theorem flat_zc {k : ℕ} (q : Q k) (l : List (Option V2Sym)) (ys : List (Option V2Sym))
    (h : ys ≠ []) :
    (zc k q l ys).left.reverse ++ (zc k q l ys).head :: (zc k q l ys).right
      = l.reverse ++ ys := by
  cases ys with
  | nil => exact absurd rfl h
  | cons a ys' => rfl

theorem readState_tape_eq (k n : ℕ) (hn : n < 2 ^ k) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (tail : List (Option V2Sym)) :
    let d := (preOf L h R).length
    let c := (readStateTM k).run ((d + 1) + k + 1) (initCfg k n L h R tail)
    let c0 := initCfg k n L h R tail
    c.left.reverse ++ c.head :: c.right = c0.left.reverse ++ c0.head :: c0.right := by
  intro d
  dsimp only
  have hfind := readState_find k ⟨0, by positivity⟩ (by simp) [] (preOf L h R)
    ((blkV2Bits k n).reverse.map bitSym ++ some V2Sym.endSt :: tail) (preOf_pass L h R)
  obtain ⟨-, hfind1⟩ := hfind
  have hbits : ∀ b ∈ (blkV2Bits k n).reverse, b ≤ 1 := by
    intro b hb
    rw [List.mem_reverse] at hb
    exact blkV2Bits_le k n b hb
  have hval : walkVal 0 (blkV2Bits k n).reverse = n := by
    rw [← foldVal_eq_walkVal, foldVal_reverse_eq_blkNum, blkNum_blkV2Bits k n hn]
  have hfin : walkVal 0 (blkV2Bits k n).reverse < 2 ^ k := by rw [hval]; exact hn
  have hvalcfg : (readStateTM k).run ((d + 1) + k) (initCfg k n L h R tail)
      = zc k ⟨n, by omega⟩
          ((blkV2Bits k n).map bitSym ++ some V2Sym.endCfg ::
            (preOf L h R).reverse.map (fun x => some x))
          (some V2Sym.endSt :: tail) := by
    show (readStateTM k).run (((preOf L h R).length + 1) + k)
        (scanCfg k (preOf L h R) ⟨0, by positivity⟩ []
          (some V2Sym.endCfg ::
            ((blkV2Bits k n).reverse.map bitSym ++ some V2Sym.endSt :: tail))) = _
    rw [TM.run_add (m := (preOf L h R).length + 1) (n := k), hfind1]
    simp only [List.append_nil]
    have hlen : ((blkV2Bits k n).reverse).length = k := by simp [blkV2Bits_length]
    have hrun := run_bits k ((blkV2Bits k n).reverse) 0 (by positivity)
      (some V2Sym.endCfg :: (preOf L h R).reverse.map (fun x => some x))
      (some V2Sym.endSt :: tail) hbits hfin
    rw [hlen] at hrun
    rw [hrun, List.reverse_reverse]
    congr 1
    exact Fin.ext hval
  have hrun1 : (readStateTM k).run (((d + 1) + k) + 1) (initCfg k n L h R tail)
      = zc k (acceptS k)
          ((blkV2Bits k n).map bitSym ++ some V2Sym.endCfg ::
            (preOf L h R).reverse.map (fun x => some x))
          (some V2Sym.endSt :: tail) := by
    rw [TM.run_add (m := (d + 1) + k) (n := 1), hvalcfg]
    exact step_endSt (q := ⟨n, by omega⟩) hn _ _
  have hinit : initCfg k n L h R tail
      = zc k ⟨0, by positivity⟩ []
          ((preOf L h R).map (fun x => some x) ++
            some V2Sym.endCfg ::
              ((blkV2Bits k n).reverse.map bitSym ++ some V2Sym.endSt :: tail)) := rfl
  rw [show ((d + 1) + k + 1) = ((d + 1) + k) + 1 from rfl, hrun1, hinit]
  rw [flat_zc _ _ _ (by simp), flat_zc _ _ _ (by simp)]
  simp [List.reverse_append, List.map_reverse, List.append_assoc]
/-! ## 11. `readState_reject`：缺 `endCfg` / 块畸形 -/

theorem readState_reject_none (k : ℕ) (q : Q k) (hq : q.val < 2 ^ k)
    (l : List (Option V2Sym)) (pre : List V2Sym) (hpre : ∀ x ∈ pre, PassThru x) :
    (readStateTM k).run (pre.length + 1) (scanCfg k pre q l [])
      = zc k (rejectS k) (pre.reverse.map (fun x => some x) ++ l) [] := by
  rw [TM.run_add (m := pre.length) (n := 1), run_scan k q hq pre l [] hpre]
  show (readStateTM k).run 1
    (zc k q (pre.reverse.map (fun x => some x) ++ l) []) = _
  show (readStateTM k).step
    (zc k q (pre.reverse.map (fun x => some x) ++ l) []) = _
  exact step_none hq _

/-- 块里出现值域外的位（`st n, n ≥ 2`）⇒ 读到它那一步 reject。 -/
theorem readState_reject_bad (k : ℕ) (gs : List ℕ) (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1)
    (l : List (Option V2Sym)) (ts : List ℕ) (tail : List (Option V2Sym))
    (hgs : ∀ b ∈ gs, b ≤ 1) (hglen : gs.length < k) :
    (readStateTM k).run (gs.length + 1)
      (zc k ⟨0, by positivity⟩ l
        (gs.map bitSym ++ some (V2Sym.st n) :: (ts.map bitSym ++ some V2Sym.endSt :: tail)))
      = zc k (rejectS k)
          (gs.reverse.map bitSym ++ l)
          (some (V2Sym.st n) :: (ts.map bitSym ++ some V2Sym.endSt :: tail)) := by
  have hfin : walkVal 0 gs < 2 ^ k := by
    have hle := walkVal_le 0 gs hgs
    simp only [Nat.zero_add, Nat.one_mul] at hle
    have hlen : 2 ^ gs.length ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
    have hpow : 2 ^ (k - 1) * 2 = 2 ^ k := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    omega
  rw [TM.run_add (m := gs.length) (n := 1),
      run_bits k gs 0 (by positivity) l
        (some (V2Sym.st n) :: (ts.map bitSym ++ some V2Sym.endSt :: tail)) hgs hfin]
  show (readStateTM k).step
      (zc k ⟨walkVal 0 gs, by omega⟩ (gs.reverse.map bitSym ++ l)
        (some (V2Sym.st n) :: (ts.map bitSym ++ some V2Sym.endSt :: tail))) = _
  exact step_st_bad (q := ⟨walkVal 0 gs, by omega⟩) hfin h0 h1 _ _

/-! ## 12. `readState_wf` -/

theorem readState_wf (k : ℕ) : SeqTM.WF (readStateTM k) := by
  intro q a hq
  have hval : ¬ q.val < 2 ^ k := by
    rcases hq with h | h
    · rw [h]
      simp [readStateTM]
    · rw [h]
      simp [readStateTM]
  simp [readStateTM, readStateδ, hval]

/-! ## 13. decide 小测 -/

/-- `k=3`、状态 `5 = 101₂`（回文，正反序相同）：`d=1`，`d+1+k = 5` 步后状态值 = 5。 -/
example :
    ((readStateTM 3).run 5
      ⟨⟨0, by decide⟩, [], some V2Sym.start,
        [some V2Sym.endCfg, some (V2Sym.st 1), some (V2Sym.st 0), some (V2Sym.st 1),
          some V2Sym.endSt]⟩).state = (⟨5, by decide⟩ : Q 3) := by decide

/-- 同一条带子上再一步就是 accept。 -/
example :
    ((readStateTM 3).run 6
      ⟨⟨0, by decide⟩, [], some V2Sym.start,
        [some V2Sym.endCfg, some (V2Sym.st 1), some (V2Sym.st 0), some (V2Sym.st 1),
          some V2Sym.endSt]⟩).state = acceptS 3 := by decide

/-- `k=3`、状态 `3 = 011₂`：高位在前块是 `[0,1,1]`，5 步后状态值 = 3（位序敏感测试）。 -/
example :
    ((readStateTM 3).run 5
      ⟨⟨0, by decide⟩, [], some V2Sym.start,
        [some V2Sym.endCfg, some (V2Sym.st 0), some (V2Sym.st 1), some (V2Sym.st 1),
          some V2Sym.endSt]⟩).state = (⟨3, by decide⟩ : Q 3) := by decide

/-- 块内出现 `st 2`（值域外）⇒ 一步 reject。 -/
example :
    ((readStateTM 3).run 3
      ⟨⟨0, by decide⟩, [], some V2Sym.start,
        [some V2Sym.endCfg, some (V2Sym.st 2), some V2Sym.endSt]⟩).state = rejectS 3 := by decide

/-! ## 14. 公理表 -/

#print axioms PvsNP.ReadStateTM.readState_find
#print axioms PvsNP.ReadStateTM.readState_run
#print axioms PvsNP.ReadStateTM.readState_tape_eq
#print axioms PvsNP.ReadStateTM.readState_reject_none
#print axioms PvsNP.ReadStateTM.readState_reject_bad
#print axioms PvsNP.ReadStateTM.readState_wf

end ReadStateTM
end PvsNP
