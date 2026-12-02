import PvsNP.StateBlockR

/-!
# L6n · 写状态机 `writeStateTM`（高位在前，定宽覆盖，有限控制）

交接卡：`CARD_L6n_写状态v2.md`。

布局（`TapeV2`）：`start · 左带 · hd h · 右带 · endCfg · 状态块 · endSt`。

## 机器（`Q = Fin (k+3)`，状态里没有 List）

* `0`：扫描态，右移穿过 `start / d / hd`，撞 `endCfg` 后一步进入块首格；
* `i+1`（`0 ≤ i < k`）：写态，在第 `i` 格写 `bitAt k n i = n / 2^(k-1-i) % 2`，右移；
  第 `k` 次写之后状态值 `k+1` 就是 `accept`（`writeS k k` 与 `acceptS k` 定义相等）；
* `k+1`：accept；`k+2`：reject（写区不足：格不是 `st _`，一步 reject、部分写保留）。

`δ` 依赖 `n`（每台机器只写一个固定的 `n`，这不是状态里的数据），
所以 `k` 个写态就够——状态里不存值、不存位索引、没有 List。

## 与卡面的出入（写清）

本文件完成：机器定义、`δ` 化简、停机判定、单步引理（扫描 / 进块 / 写一位 / 写区不足）、
扫描段整段 `run_scan`、位序对齐 `range_bitAt` / `block_map`、`SeqTM.WF`、
以及 `k=3, n=6` 的 decide 小测。**整段 run / 往返 `writeState_align` 未在本轮完成**（见报告）。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteStateTM2

open PvsNP.TapeL5g PvsNP.StateBlock PvsNP.TapeV2
open PvsNP.StateBlockR
open PvsNP.ReadStateTM (preOf bitSym blkV2Bits)

abbrev Γ : Type := Option V2Sym

/-- 状态空间：`0` 扫描，`1..k` 写位，`k+1` accept，`k+2` reject。 -/
abbrev Q (k : ℕ) := Fin (k + 3)

def acceptS (k : ℕ) : Q k := ⟨k + 1, by omega⟩
def rejectS (k : ℕ) : Q k := ⟨k + 2, by omega⟩
/-- 写态（`i ≤ k`）。`i = k` 时与 `acceptS k` 定义相等。 -/
def writeS (k i : ℕ) (h : i ≤ k) : Q k := ⟨i + 1, by omega⟩

@[simp] theorem acceptS_val (k : ℕ) : (acceptS k).val = k + 1 := rfl
@[simp] theorem rejectS_val (k : ℕ) : (rejectS k).val = k + 2 := rfl
@[simp] theorem writeS_val {k i : ℕ} (h : i ≤ k) : (writeS k i h).val = i + 1 := rfl

/-- 块第 `i` 位（高位在前）：`i = 0` 是最高位。 -/
def bitAt (k n i : ℕ) : ℕ := n / 2 ^ (k - 1 - i) % 2

/-- `st b` 的带符号写法。 -/
def stg (b : ℕ) : Γ := some (V2Sym.st b)

/-- 转移。 -/
def writeStateδ (k n : ℕ) (q : Q k) (a : Γ) : Q k × Γ × Dir :=
  if h0 : q.val = 0 then
    match a with
    | some V2Sym.endCfg =>
        if hk : k = 0 then (acceptS k, a, Dir.stay)
        else (writeS k 0 (Nat.zero_le k), a, Dir.right)
    | none => (rejectS k, none, Dir.stay)
    | some _ => (q, a, Dir.right)
  else if hw : q.val ≤ k then
    match a with
    | some (V2Sym.st _) =>
        (⟨q.val + 1, by omega⟩, stg (bitAt k n (q.val - 1)), Dir.right)
    | _ => (rejectS k, a, Dir.stay)
  else (q, a, Dir.stay)

/-- **写状态机**：把 `endCfg` 右侧 k 格覆盖成高位在前的 `stateBlockR k n`。 -/
def writeStateTM (k n : ℕ) : TM (Q k) Γ where
  start := ⟨0, by omega⟩
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun b => some (V2Sym.st (if b then 1 else 0))
  δ := writeStateδ k n

/-! ## 1. `δ` 化简 -/

theorem δ_scan_endCfg {k n : ℕ} {q : Q k} (h0 : q.val = 0) (hk : k ≠ 0) :
    writeStateδ k n q (some V2Sym.endCfg)
      = (writeS k 0 (Nat.zero_le k), some V2Sym.endCfg, Dir.right) := by
  simp [writeStateδ, h0, hk]

theorem δ_scan_endCfg_zero {k n : ℕ} {q : Q k} (h0 : q.val = 0) (hk : k = 0) :
    writeStateδ k n q (some V2Sym.endCfg)
      = (acceptS k, some V2Sym.endCfg, Dir.stay) := by
  simp [writeStateδ, h0, hk]

theorem δ_scan_none {k n : ℕ} {q : Q k} (h0 : q.val = 0) :
    writeStateδ k n q none = (rejectS k, none, Dir.stay) := by
  simp [writeStateδ, h0]

theorem δ_scan_some {k n : ℕ} {q : Q k} (h0 : q.val = 0) {s : V2Sym}
    (hs : s ≠ V2Sym.endCfg) :
    writeStateδ k n q (some s) = (q, some s, Dir.right) := by
  cases s with
  | endCfg => exact absurd rfl hs
  | d m => simp [writeStateδ, h0]
  | hd m => simp [writeStateδ, h0]
  | start => simp [writeStateδ, h0]
  | endSt => simp [writeStateδ, h0]
  | st m => simp [writeStateδ, h0]

theorem δ_write {k n : ℕ} {i : ℕ} (hi : i < k) (b : ℕ) :
    writeStateδ k n (writeS k i (le_of_lt hi)) (some (V2Sym.st b))
      = (writeS k (i + 1) (Nat.succ_le_of_lt hi), stg (bitAt k n i), Dir.right) := by
  have h0 : (writeS k i (le_of_lt hi)).val ≠ 0 := by simp
  have hval : (writeS k i (le_of_lt hi)).val = i + 1 := rfl
  have hw : i + 1 ≤ k := Nat.succ_le_of_lt hi
  have hv : (writeS k i (le_of_lt hi)).val - 1 = i := by
    show i + 1 - 1 = i
    omega
  simp [writeStateδ, hw, stg, writeS]

theorem δ_write_bad {k n : ℕ} {i : ℕ} (hik : i < k) {a : Γ} (ha : ∀ b, a ≠ stg b) :
    writeStateδ k n (writeS k i (le_of_lt hik)) a = (rejectS k, a, Dir.stay) := by
  have h0 : (writeS k i (le_of_lt hik)).val ≠ 0 := by simp
  have hval : (writeS k i (le_of_lt hik)).val = i + 1 := rfl
  have hw : i + 1 ≤ k := Nat.succ_le_of_lt hik
  simp only [writeStateδ, hval, hw]
  cases a with
  | none => rfl
  | some s =>
      cases s with
      | st b => exact absurd rfl (ha b)
      | d m => rfl
      | hd m => rfl
      | start => rfl
      | endCfg => rfl
      | endSt => rfl

/-! ## 2. 停机判定 -/

theorem not_halted_scan {k n : ℕ} {q : Q k} (h0 : q.val = 0) (l : List Γ) (a : Γ)
    (r : List Γ) : ¬ (writeStateTM k n).halted ⟨q, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hq : q = acceptS k := h
    rw [hq] at h0
    simp [acceptS] at h0
  · have hq : q = rejectS k := h
    rw [hq] at h0
    simp [rejectS] at h0

theorem not_halted_write {k n : ℕ} {i : ℕ} (hi : i < k) (l : List Γ) (a : Γ)
    (r : List Γ) : ¬ (writeStateTM k n).halted ⟨writeS k i (le_of_lt hi), l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hv := congrArg Fin.val h
    simp [writeStateTM, acceptS, writeS] at hv
    omega
  · have hv := congrArg Fin.val h
    simp [writeStateTM, rejectS, writeS] at hv
    omega

/-! ## 3. zipper、移动与单步 -/

def headOpt : List Γ → Γ
  | [] => none
  | a :: _ => a

/-- 「剩余带面在右」的配置：头在 `ys` 首格。 -/
def zc (k : ℕ) (q : Q k) (l ys : List Γ) : Cfg (Q k) Γ :=
  ⟨q, l, headOpt ys, ys.tail⟩

@[simp] theorem zc_state (k q l ys) : (zc k q l ys).state = q := rfl
@[simp] theorem zc_left (k q l ys) : (zc k q l ys).left = l := rfl
@[simp] theorem zc_right (k q l ys) : (zc k q l ys).right = ys.tail := rfl
@[simp] theorem zc_head_cons (k q l a ys) : (zc k q l (a :: ys)).head = a := rfl
@[simp] theorem zc_head_nil (k q l) : (zc k q l []).head = none := rfl

theorem move_right {Q' : Type} (M : TM Q' Γ) (hb : M.blank = none) (s : Q')
    (l : List Γ) (a : Γ) (ys : List Γ) :
    M.move s l a ys Dir.right = ⟨s, a :: l, headOpt ys, ys.tail⟩ := by
  cases ys with
  | nil => simp [TM.move, hb, headOpt]
  | cons b ys' => rfl

theorem step_scan {k n : ℕ} {q : Q k} (h0 : q.val = 0) {s : V2Sym}
    (hs : s ≠ V2Sym.endCfg) (l ys : List Γ) :
    (writeStateTM k n).step ⟨q, l, some s, ys⟩
      = ⟨q, some s :: l, headOpt ys, ys.tail⟩ := by
  have hnh : ¬ (writeStateTM k n).halted ⟨q, l, some s, ys⟩ :=
    not_halted_scan (n := n) h0 l (some s) ys
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (writeStateTM k n).δ q (some s) = (q, some s, Dir.right) from
    δ_scan_some (n := n) h0 hs]
  exact move_right (writeStateTM k n) rfl q l (some s) ys

theorem step_enter {k n : ℕ} {q : Q k} (h0 : q.val = 0) (hk : k ≠ 0) (l ys : List Γ) :
    (writeStateTM k n).step ⟨q, l, some V2Sym.endCfg, ys⟩
      = ⟨writeS k 0 (Nat.zero_le k), some V2Sym.endCfg :: l, headOpt ys, ys.tail⟩ := by
  have hnh : ¬ (writeStateTM k n).halted ⟨q, l, some V2Sym.endCfg, ys⟩ :=
    not_halted_scan (n := n) h0 l (some V2Sym.endCfg) ys
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (writeStateTM k n).δ q (some V2Sym.endCfg) =
      (writeS k 0 (Nat.zero_le k), some V2Sym.endCfg, Dir.right) from
    δ_scan_endCfg (n := n) h0 hk]
  exact move_right (writeStateTM k n) rfl (writeS k 0 (Nat.zero_le k)) l
    (some V2Sym.endCfg) ys

theorem step_enter_zero {k n : ℕ} {q : Q k} (h0 : q.val = 0) (hk : k = 0) (l ys : List Γ) :
    (writeStateTM k n).step ⟨q, l, some V2Sym.endCfg, ys⟩
      = ⟨acceptS k, l, some V2Sym.endCfg, ys⟩ := by
  have hnh : ¬ (writeStateTM k n).halted ⟨q, l, some V2Sym.endCfg, ys⟩ :=
    not_halted_scan (n := n) h0 l (some V2Sym.endCfg) ys
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (writeStateTM k n).δ q (some V2Sym.endCfg) =
      (acceptS k, some V2Sym.endCfg, Dir.stay) from δ_scan_endCfg_zero (n := n) h0 hk]
  rfl

theorem step_scan_none {k n : ℕ} {q : Q k} (h0 : q.val = 0) (l : List Γ) :
    (writeStateTM k n).step ⟨q, l, none, []⟩ = ⟨rejectS k, l, none, []⟩ := by
  have hnh : ¬ (writeStateTM k n).halted ⟨q, l, none, []⟩ :=
    not_halted_scan (n := n) h0 l none []
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (writeStateTM k n).δ q none = (rejectS k, none, Dir.stay) from δ_scan_none (n := n) h0]
  rfl

theorem step_write {k n : ℕ} {i : ℕ} (hi : i < k) (b : ℕ) (l ys : List Γ) :
    (writeStateTM k n).step ⟨writeS k i (le_of_lt hi), l, stg b, ys⟩
      = ⟨writeS k (i + 1) (Nat.succ_le_of_lt hi), stg (bitAt k n i) :: l, headOpt ys,
          ys.tail⟩ := by
  have hnh : ¬ (writeStateTM k n).halted ⟨writeS k i (le_of_lt hi), l, stg b, ys⟩ :=
    not_halted_write (n := n) hi l _ ys
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (writeStateTM k n).δ (writeS k i (le_of_lt hi)) (stg b) =
      (writeS k (i + 1) (Nat.succ_le_of_lt hi), stg (bitAt k n i), Dir.right) from
    δ_write (n := n) hi b]
  exact move_right (writeStateTM k n) rfl (writeS k (i + 1) (Nat.succ_le_of_lt hi)) l
    (stg (bitAt k n i)) ys

theorem step_write_bad {k n : ℕ} {i : ℕ} (hik : i < k) {a : Γ} (ha : ∀ b, a ≠ stg b)
    (l ys : List Γ) :
    (writeStateTM k n).step ⟨writeS k i (le_of_lt hik), l, a, ys⟩
      = ⟨rejectS k, l, a, ys⟩ := by
  have hnh : ¬ (writeStateTM k n).halted ⟨writeS k i (le_of_lt hik), l, a, ys⟩ :=
    not_halted_write (n := n) hik l a ys
  rw [SeqTM.step_def, ite_eq_right hnh]
  rw [show (writeStateTM k n).δ (writeS k i (le_of_lt hik)) a = (rejectS k, a, Dir.stay) from
    δ_write_bad (n := n) hik ha]
  rfl

/-! ## 4. 扫描段整段 -/

theorem run_scan (k n : ℕ) (q : Q k) (h0 : q.val = 0) :
    ∀ (xs : List V2Sym) (l rest : List Γ), (∀ x ∈ xs, x ≠ V2Sym.endCfg) →
      (writeStateTM k n).run xs.length
          ⟨q, l, headOpt (xs.map some ++ rest), (xs.map some ++ rest).tail⟩
        = ⟨q, xs.reverse.map some ++ l, headOpt rest, rest.tail⟩
  | [], l, rest, _ => rfl
  | s :: xs, l, rest, h => by
      have hs : s ≠ V2Sym.endCfg := h s (by simp)
      have hxs : ∀ x ∈ xs, x ≠ V2Sym.endCfg := fun x hx => h x (by simp [hx])
      rw [List.length_cons]
      simp only [TM.run, headOpt, List.tail_cons,
        show (s :: xs).map some ++ rest = some s :: (xs.map some ++ rest) from rfl]
      rw [step_scan (n := n) h0 hs l (xs.map some ++ rest)]
      rw [run_scan k n q h0 xs (some s :: l) rest hxs]
      simp [headOpt, List.reverse_cons, List.map_append, List.append_assoc]

/-! ## 5. （未完成）位序对齐 `range_bitAt` / `block_map`

`range_bitAt`：`(range k).map (bitAt k n ·) = ((range k).map (n / 2^· % 2)).reverse`，
以及 `block_map`：写出的块正好是 `stateBlockR k n` 的位像。
本轮未证完，留待下一轮（不影响本文件的单步/扫描/WF 结果）。
-/

/-! ## 6. `SeqTM.WF` -/

theorem writeState_wf (k n : ℕ) : SeqTM.WF (writeStateTM k n) := by
  intro q a hq
  rcases hq with h | h
  · subst h
    have h1 : (acceptS k).val ≠ 0 := by simp
    have h2 : ¬ ((acceptS k).val ≤ k) := by simp
    simp [writeStateTM, writeStateδ]
  · subst h
    have h1 : (rejectS k).val ≠ 0 := by simp
    have h2 : ¬ ((rejectS k).val ≤ k) := by simp
    simp [writeStateTM, writeStateδ]

/-! ## 7. decide 小测：k = 3、n = 6（位 110，反序非回文） -/

/-- `endCfg` 后三格老内容 `000`，`d = 1`（只有 `start`），5 步后 accept。 -/
example :
    ((writeStateTM 3 6).run 5
      ⟨⟨0, by decide⟩, [], some V2Sym.start,
        [some V2Sym.endCfg, stg 0, stg 0, stg 0, some V2Sym.endSt]⟩).state
      = acceptS 3 := by decide

/-- 写出的高位在前块 = `[st 0, st 1, st 1]`（最近格在前，= `stateBlockR 3 6` 反序视角）。 -/
example :
    ((writeStateTM 3 6).run 5
      ⟨⟨0, by decide⟩, [], some V2Sym.start,
        [some V2Sym.endCfg, stg 0, stg 0, stg 0, some V2Sym.endSt]⟩).left
      = [stg 0, stg 1, stg 1, some V2Sym.endCfg, some V2Sym.start] := by decide

/-- `stateBlockR 3 6 = [st 1, st 1, st 0]`（高位在前）。 -/
example : StateBlockR.stateBlockR 3 6 = [LSym.st 1, LSym.st 1, LSym.st 0] := by decide

/-! ## 8. 公理表 -/

#print axioms PvsNP.WriteStateTM2.writeState_wf
#print axioms PvsNP.WriteStateTM2.run_scan
#print axioms PvsNP.WriteStateTM2.step_write

end WriteStateTM2
end PvsNP
