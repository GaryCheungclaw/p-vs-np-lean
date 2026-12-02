import PvsNP.StateBlock
import PvsNP.SeqTM

/-!
# L6d · 读块机 `readBlockTM`（Q 严格有限，值放状态）

交接卡：`CARD_L6d_读块机.md`。

把 `stateBlock k n` 的值**读进有限状态**：状态集 `Fin (2^k + 2)`，
`0 … 2^k-1` 载「已读位的值」，`2^k` = accept，`2^k+1` = reject。

## 读向与位序

`stateBlock k n = [b₀, b₁, …, b_{k-1}]`（低位在前）。机器读头从块的**末格**
`b_{k-1}` 起向左走，逐格做 Horner：`q ← 2q + b`，于是第 `i` 步后
`q = b_{k-1}·2^{i-1} + … + b_{k-i}`，走满 `k` 格恰得 `n`。

* 块的前一格必须是结构记号（本文件用 `markS`）：它是终止符；
* 块内出现 `st 2` / `data _` / 空白 ⇒ 立即 reject；
* 带子一字不改（只动读头），`k` 步后状态值 = `n`，`k+1` 步后进 accept。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ReadBlockTM

open PvsNP.TapeL5g PvsNP.StateBlock

/-! ## 1. 位值折叠（与 `Code.codeVal` 同向） -/

/-- 单枚记号的位值：只有 `st 0`/`st 1` 有意义，其余按 0（坏记号由机器拒绝）。 -/
def symBit : LSym → ℕ
  | LSym.st 0 => 0
  | LSym.st 1 => 1
  | _ => 0

/-- 从**尾部**往头部 Horner（与 `Code.codeVal` / `stateBlockVal` 同向）。 -/
def blkVal : List LSym → ℕ
  | [] => 0
  | s :: rest => blkVal rest * 2 + symBit s

/-- 从左往右的 Horner（机器读向）。 -/
def valList (l : List ℕ) : ℕ := l.foldl (fun q b => q * 2 + b) 0

/-- 带累加器的 Horner（机器第 `i` 步的状态值，递归形状定义得好用）。 -/
def walkVal (q : ℕ) : List ℕ → ℕ
  | [] => q
  | b :: t => walkVal (q * 2 + b) t

/-! ## 2. 数值层引理 -/

theorem valList_append_singleton (l : List ℕ) (c : ℕ) :
    valList (l ++ [c]) = valList l * 2 + c := by
  simp [valList, List.foldl_append]

theorem foldl_eq_walkVal (q : ℕ) :
    ∀ l : List ℕ, l.foldl (fun q b => q * 2 + b) q = walkVal q l
  | [] => rfl
  | b :: t => foldl_eq_walkVal (q * 2 + b) t

/-- `valList` 就是 `walkVal` 从 0 起跑。 -/
theorem walkVal_zero (l : List ℕ) : walkVal 0 l = valList l :=
  (foldl_eq_walkVal 0 l).symm

/-- 累加器单调（每步 `q ← 2q+b ≥ q`）。 -/
theorem le_walkVal (q : ℕ) : ∀ l : List ℕ, q ≤ walkVal q l
  | [] => le_rfl
  | b :: _ => le_trans (by omega) (le_walkVal (q * 2 + b) _)

/-- 反向 `valList` 就是 `blkVal`（位序对齐的核心）。 -/
theorem valList_reverse_map_symBit (l : List LSym) :
    valList ((l.map symBit).reverse) = blkVal l := by
  induction l with
  | nil => rfl
  | cons s t ih =>
      rw [List.map_cons, List.reverse_cons, valList_append_singleton, ih]
      rfl

/-- `st` 壳与 `data` 壳在 `{0,1}` 位上取值相同。 -/
theorem blkVal_map_st_eq_codeVal :
    ∀ (L : List ℕ), (∀ b ∈ L, b ≤ 1) →
      blkVal (L.map (fun b => LSym.st b)) = PvsNP.Code.codeVal (L.map (fun b => LSym.data b))
  | [], _ => rfl
  | b :: t, h => by
      have hb : b ≤ 1 := h b (by simp)
      have ht : ∀ x ∈ t, x ≤ 1 := fun x hx => h x (by simp [hx])
      have hb0 : symBit (LSym.st b) = b := by interval_cases b <;> rfl
      simp only [List.map_cons, blkVal, PvsNP.Code.codeVal, PvsNP.Code.symVal]
      rw [blkVal_map_st_eq_codeVal t ht, hb0]

/-- 状态块的值就是 `n % 2^k`（与 `Code.code` 位序一致）。 -/
theorem blkVal_stateBlock (k n : ℕ) : blkVal (stateBlock k n) = n % 2 ^ k := by
  have hbits : ∀ b ∈ (List.range k).map (fun i => n / 2 ^ i % 2), b ≤ 1 := by
    intro b hb
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hb
    subst hi
    have h2 : n / 2 ^ i % 2 < 2 := Nat.mod_lt (n / 2 ^ i) (by decide)
    omega
  have hstep : stateBlock k n =
      ((List.range k).map (fun i => n / 2 ^ i % 2)).map (fun b => LSym.st b) := by
    simp [stateBlock, List.map_map]
  have hcode : PvsNP.Code.code k n =
      ((List.range k).map (fun i => n / 2 ^ i % 2)).map (fun b => LSym.data b) := by
    simp [PvsNP.Code.code, List.map_map]
  rw [hstep, blkVal_map_st_eq_codeVal _ hbits, ← hcode, PvsNP.Code.code_eq_codeR]
  exact PvsNP.Code.codeVal_codeR k n

/-- 读序（块的反序）上的 `valList` 值。 -/
theorem valList_stateBlock_rev (k n : ℕ) :
    valList ((stateBlock k n).reverse.map symBit) = n % 2 ^ k := by
  rw [List.map_reverse, valList_reverse_map_symBit, blkVal_stateBlock]

/-! ## 3. 机器定义 -/

/-- 状态空间：`Fin (2^k + 2)`（`abbrev` 让 `#check` 直接显示 `Fin _`）。 -/
abbrev Q (k : ℕ) := Fin (2 ^ k + 2)

def startS (k : ℕ) : Q k := ⟨0, by positivity⟩
def acceptS (k : ℕ) : Q k := ⟨2 ^ k, by omega⟩
def rejectS (k : ℕ) : Q k := ⟨2 ^ k + 1, by omega⟩

@[simp] theorem startS_val (k : ℕ) : (startS k).val = 0 := rfl
@[simp] theorem acceptS_val (k : ℕ) : (acceptS k).val = 2 ^ k := rfl
@[simp] theorem rejectS_val (k : ℕ) : (rejectS k).val = 2 ^ k + 1 := rfl

/-- 位 `b` 的带符号。 -/
def bitSym (b : ℕ) : Option LSym := some (LSym.st b)

/-- 转移：
* 读态 `q < 2^k` + `st 0`/`st 1` → `q ← 2q+b`，左移；
* 读态 + `markS`/`markH`（终止符）→ accept（不动）；
* 读态 + 其它（`st n, n≥2` / `data _` / 空白）→ reject；
* 已停机（`2^k` / `2^k+1`）→ 自环 `stay`。 -/
def readBlockδ (k : ℕ) (q : Q k) (a : Option LSym) : Q k × Option LSym × Dir :=
  if h : q.val < 2 ^ k then
    match a with
    | some (LSym.st 0) =>
        if h2 : q.val * 2 < 2 ^ k then (⟨q.val * 2, by omega⟩, a, Dir.left)
        else (rejectS k, a, Dir.stay)
    | some (LSym.st 1) =>
        if h2 : q.val * 2 + 1 < 2 ^ k then (⟨q.val * 2 + 1, by omega⟩, a, Dir.left)
        else (rejectS k, a, Dir.stay)
    | some LSym.markS => (acceptS k, a, Dir.stay)
    | some LSym.markH => (acceptS k, a, Dir.stay)
    | _ => (rejectS k, a, Dir.stay)
  else (q, a, Dir.stay)

/-- 读块机。 -/
def readBlockTM (k : ℕ) : TM (Q k) (Option LSym) where
  start := startS k
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun b => some (LSym.st b.toNat)
  δ := readBlockδ k

/-! ## 4. `δ` 的化简引理 -/

@[simp] theorem δ_bit0 {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) (h2 : q.val * 2 < 2 ^ k) :
    readBlockδ k q (some (LSym.st 0)) = (⟨q.val * 2, by omega⟩, some (LSym.st 0), Dir.left) := by
  simp [readBlockδ, hq, h2]

@[simp] theorem δ_bit1 {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) (h2 : q.val * 2 + 1 < 2 ^ k) :
    readBlockδ k q (some (LSym.st 1)) = (⟨q.val * 2 + 1, by omega⟩, some (LSym.st 1), Dir.left) := by
  simp [readBlockδ, hq, h2]

@[simp] theorem δ_markS {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readBlockδ k q (some LSym.markS) = (acceptS k, some LSym.markS, Dir.stay) := by
  simp [readBlockδ, hq]

@[simp] theorem δ_markH {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readBlockδ k q (some LSym.markH) = (acceptS k, some LSym.markH, Dir.stay) := by
  simp [readBlockδ, hq]

@[simp] theorem δ_none {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) :
    readBlockδ k q none = (rejectS k, none, Dir.stay) := by
  simp [readBlockδ, hq]

@[simp] theorem δ_data {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) (m : ℕ) :
    readBlockδ k q (some (LSym.data m)) = (rejectS k, some (LSym.data m), Dir.stay) := by
  simp [readBlockδ, hq]

@[simp] theorem δ_st_bad {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) {n : ℕ}
    (h0 : n ≠ 0) (h1 : n ≠ 1) :
    readBlockδ k q (some (LSym.st n)) = (rejectS k, some (LSym.st n), Dir.stay) := by
  simp [readBlockδ, hq, h0, h1]

/-- 停机态（`2^k` / `2^k+1`）上 `δ` 是 `stay` 自环。 -/
theorem δ_stay {k : ℕ} {q : Q k} (hq : ¬ q.val < 2 ^ k) (a : Option LSym) :
    readBlockδ k q a = (q, a, Dir.stay) := by
  simp [readBlockδ, hq]

/-- 读态不停机。 -/
theorem not_halted {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k)
    (l : List (Option LSym)) (a : Option LSym) (r : List (Option LSym)) :
    ¬ (readBlockTM k).halted ⟨q, l, a, r⟩ := by
  simp [TM.halted, readBlockTM, acceptS, rejectS, Fin.ext_iff]
  omega

/-! ## 5. 扫描配置与单步 -/

/-- 表头取法（`[] ↦ none` = 空白）。 -/
def headOpt : List (Option LSym) → Option LSym
  | [] => none
  | a :: _ => a

/-- 「未读带面在左侧」的配置：`W` 是读序剩余位（最近的在头），`pre` 是块外左侧
（含终止符 `markS`），`acc` 是已读位（按带序）。 -/
def scanCfg (k : ℕ) (W : List ℕ) (q : ℕ) (hq : q < 2 ^ k)
    (pre acc : List (Option LSym)) : Cfg (Q k) (Option LSym) :=
  ⟨⟨q, by omega⟩, ((W.map bitSym) ++ pre).tail, headOpt ((W.map bitSym) ++ pre), acc⟩

@[simp] theorem scanCfg_left (k W q hq pre acc) :
    (scanCfg k W q hq pre acc).left = ((W.map bitSym) ++ pre).tail := rfl

@[simp] theorem scanCfg_head (k W q hq pre acc) :
    (scanCfg k W q hq pre acc).head = headOpt ((W.map bitSym) ++ pre) := rfl

@[simp] theorem scanCfg_right (k W q hq pre acc) :
    (scanCfg k W q hq pre acc).right = acc := rfl

@[simp] theorem scanCfg_state_val (k W q hq pre acc) :
    (scanCfg k W q hq pre acc).state.val = q := rfl

@[simp] theorem headOpt_cons (a : Option LSym) (l : List (Option LSym)) :
    headOpt (a :: l) = a := rfl

/-- 左移一步的 zipper 形状（`blank = none` 的带子）。 -/
theorem move_left_none {Q : Type} {M : TM Q (Option LSym)} (hb : M.blank = none)
    (s : Q) (l : List (Option LSym)) (a : Option LSym) (acc : List (Option LSym)) :
    M.move s l a acc Dir.left = ⟨s, l.tail, headOpt l, a :: acc⟩ := by
  cases l with
  | nil => simp [TM.move, hb, headOpt]
  | cons b l' => rfl

/-- 扫描走一步（读一个位）。 -/
theorem step_scan (k : ℕ) {b : ℕ} (hb : b ≤ 1) {t : List ℕ} {q : ℕ} (hq : q < 2 ^ k)
    (h2 : q * 2 + b < 2 ^ k) (pre acc : List (Option LSym)) :
    (readBlockTM k).step (scanCfg k (b :: t) q hq pre acc)
      = scanCfg k t (q * 2 + b) h2 pre (bitSym b :: acc) := by
  have hnh : ¬ (readBlockTM k).halted (scanCfg k (b :: t) q hq pre acc) :=
    not_halted (q := (⟨q, by omega⟩ : Q k)) hq _ _ _
  unfold TM.step
  split
  · rename_i h
    exact absurd h hnh
  · interval_cases b
    · have h20 : q * 2 < 2 ^ k := by omega
      simp only [scanCfg, readBlockTM, readBlockδ, headOpt, bitSym, List.map_cons,
        List.tail_cons, List.cons_append, hq, h20, ↓reduceDIte]
      simp only [move_left_none]
      rfl
    · have h21 : q * 2 + 1 < 2 ^ k := by omega
      simp only [scanCfg, readBlockTM, readBlockδ, headOpt, bitSym, List.map_cons,
        List.tail_cons, List.cons_append, hq, h21, ↓reduceDIte]
      simp only [move_left_none]
      rfl

/-! ## 6. 扫描主定理 -/

/-- 读序 `W`（最近读的位在头）从左到右走完，状态值 = `walkVal q W`，带子只动读头。 -/
theorem run_scan (k : ℕ) :
    ∀ (W : List ℕ) (q : ℕ) (hq : q < 2 ^ k) (pre acc : List (Option LSym)),
      (∀ b ∈ W, b ≤ 1) → (hfin : walkVal q W < 2 ^ k) →
      (readBlockTM k).run W.length (scanCfg k W q hq pre acc)
        = scanCfg k [] (walkVal q W) hfin pre ((W.map bitSym).reverse ++ acc)
  | [], q, _, pre, acc, _, _ => rfl
  | b :: t, q, hq, pre, acc, hbits, hfin => by
      have hb : b ≤ 1 := hbits b (by simp)
      have hbt : ∀ x ∈ t, x ≤ 1 := fun x hx => hbits x (by simp [hx])
      have hfin' : walkVal (q * 2 + b) t < 2 ^ k := hfin
      have hbnd : q * 2 + b < 2 ^ k := by
        have h1 : q * 2 + b ≤ walkVal (q * 2 + b) t := le_walkVal _ _
        omega
      have hacc : (t.map bitSym).reverse ++ bitSym b :: acc = ((b :: t).map bitSym).reverse ++ acc := by
        simp [List.map_cons, List.reverse_cons]
      rw [List.length_cons, show t.length + 1 = t.length + 1 from rfl]
      simp only [TM.run]
      rw [step_scan k hb hq hbnd pre acc]
      rw [run_scan k t (q * 2 + b) hbnd pre (bitSym b :: acc) hbt hfin']
      rw [hacc]
      rfl

end ReadBlockTM
end PvsNP
