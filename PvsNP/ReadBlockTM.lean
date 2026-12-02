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

/-- 全是位（`st 0`/`st 1`）的串，`blkVal` 不超过 `2^长度 - 1`。 -/
theorem blkVal_bits_le (l : List LSym)
    (h : ∀ s ∈ l, s = LSym.st 0 ∨ s = LSym.st 1) :
    blkVal l ≤ 2 ^ l.length - 1 := by
  induction l with
  | nil => simp [blkVal]
  | cons s t ih =>
      have hs := h s (by simp)
      have ht : ∀ x ∈ t, x = LSym.st 0 ∨ x = LSym.st 1 := fun x hx => h x (by simp [hx])
      have ih' := ih ht
      have hb : symBit s ≤ 1 := by rcases hs with rfl | rfl <;> decide
      have hpos : 1 ≤ 2 ^ t.length := Nat.one_le_two_pow
      have hp : 2 ^ (s :: t).length = 2 ^ t.length * 2 := by
        rw [List.length_cons, Nat.pow_succ]
      show blkVal t * 2 + symBit s ≤ 2 ^ (s :: t).length - 1
      omega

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

/-- 读态上遇到任何「非位、非终止符」的记号 ⇒ reject（stay）。 -/
theorem δ_reject {k : ℕ} {q : Q k} (hq : q.val < 2 ^ k) {a : Option LSym}
    (h0 : a ≠ some (LSym.st 0)) (h1 : a ≠ some (LSym.st 1))
    (h2 : a ≠ some LSym.markS) (h3 : a ≠ some LSym.markH) :
    readBlockδ k q a = (rejectS k, a, Dir.stay) := by
  unfold readBlockδ
  rw [dite_eq_left hq]
  cases a with
  | none => rfl
  | some s =>
      cases s with
      | st n =>
          rcases n with _ | _ | m
          · exact absurd rfl h0
          · exact absurd rfl h1
          · rfl
      | data m => rfl
      | markL => rfl
      | markR => rfl
      | markS => exact absurd rfl h2
      | markH => exact absurd rfl h3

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

/-! ## 7. 初始配置（带子 `markS :: blk ++ rest`，读头在 `blk` 末格） -/

/-- `st` 壳与 `data` 壳在 `{0,1}` 位上逐枚对齐（`some` 包装版）。 -/
theorem map_bitSym_symBit (l : List LSym)
    (h : ∀ s ∈ l, s = LSym.st 0 ∨ s = LSym.st 1) :
    (l.map symBit).map bitSym = l.map some := by
  induction l with
  | nil => rfl
  | cons s t ih =>
      have hs : s = LSym.st 0 ∨ s = LSym.st 1 := h s (by simp)
      have ht : ∀ x ∈ t, x = LSym.st 0 ∨ x = LSym.st 1 := fun x hx => h x (by simp [hx])
      rw [List.map_cons, List.map_cons, List.map_cons, ih ht]
      rcases hs with rfl | rfl <;> rfl

/-- `stateBlock` 的每一枚都是 `st 0`/`st 1`。 -/
theorem stateBlock_bits (k n : ℕ) :
    ∀ s ∈ stateBlock k n, s = LSym.st 0 ∨ s = LSym.st 1 := by
  intro s hs
  rw [stateBlock] at hs
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hs
  subst hi
  have h2 : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases n / 2 ^ i % 2 <;> simp

/-- 通用初始配置：带子 `t :: blk ++ rest`，读头在 `blk` 的末格（`blk` 空时读头就在 `t`）。 -/
def initCfgT (k : ℕ) (blk : List LSym) (t : Option LSym)
    (rest : List (Option LSym)) : Cfg (Q k) (Option LSym) :=
  ⟨startS k, ((blk.map some).reverse ++ [t]).tail,
    headOpt ((blk.map some).reverse ++ [t]), rest⟩

/-- 标准初始配置：终止符 `markS` 紧贴块左。 -/
def initCfg (k : ℕ) (blk : List LSym) (rest : List (Option LSym)) : Cfg (Q k) (Option LSym) :=
  initCfgT k blk (some LSym.markS) rest

/-- 块外左侧就是 `markS` 的标准配置 = 扫描配置（读序 = `blk` 反序）。 -/
theorem initCfg_scan (k : ℕ) (blk : List LSym) (rest : List (Option LSym))
    (hbits : ∀ s ∈ blk, s = LSym.st 0 ∨ s = LSym.st 1) :
    initCfg k blk rest
      = scanCfg k (blk.reverse.map symBit) 0 (by positivity) [some LSym.markS] rest := by
  have hmap : ∀ (l : List LSym), (∀ s ∈ l, s = LSym.st 0 ∨ s = LSym.st 1) →
      (l.map some).reverse = ((l.reverse.map symBit).map bitSym) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons s t ih =>
        intro h
        have hs := h s (by simp)
        have ht : ∀ x ∈ t, x = LSym.st 0 ∨ x = LSym.st 1 := fun x hx => h x (by simp [hx])
        simp only [List.map_cons, List.reverse_cons, List.map_append]
        rw [ih ht]
        rcases hs with rfl | rfl <;> rfl
  simp [initCfg, initCfgT, scanCfg, startS, hmap blk hbits]

/-! ## 8. `readBlock_run`：k 步读满、状态值 = n；k+1 步 accept -/

theorem readBlock_val (k n : ℕ) (hn : n < 2 ^ k) (rest : List (Option LSym)) :
    (readBlockTM k).run k (initCfg k (stateBlock k n) rest)
      = ⟨⟨n, by omega⟩, [], some LSym.markS, (stateBlock k n).map some ++ rest⟩ := by
  rw [initCfg_scan k _ rest (stateBlock_bits k n)]
  have hbits : ∀ b ∈ (stateBlock k n).reverse.map symBit, b ≤ 1 := by
    intro b hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_reverse] at hs
    rcases stateBlock_bits k n s hs with rfl | rfl <;> decide
  have hfin : walkVal 0 ((stateBlock k n).reverse.map symBit) < 2 ^ k := by
    rw [walkVal_zero, valList_stateBlock_rev, Nat.mod_eq_of_lt hn]
    exact hn
  have hlen : ((stateBlock k n).reverse.map symBit).length = k := by
    simp [stateBlock_length]
  rw [show (readBlockTM k).run k (scanCfg k ((stateBlock k n).reverse.map symBit) 0 (by positivity)
        [some LSym.markS] rest)
      = (readBlockTM k).run ((stateBlock k n).reverse.map symBit).length
        (scanCfg k ((stateBlock k n).reverse.map symBit) 0 (by positivity) [some LSym.markS] rest)
      from by rw [hlen]]
  rw [run_scan k _ 0 (by positivity) [some LSym.markS] rest hbits hfin]
  have hval : walkVal 0 ((stateBlock k n).reverse.map symBit) = n := by
    rw [walkVal_zero, valList_stateBlock_rev, Nat.mod_eq_of_lt hn]
  have hbitsB : ∀ s ∈ (stateBlock k n).reverse, s = LSym.st 0 ∨ s = LSym.st 1 := by
    intro s hs
    rw [List.mem_reverse] at hs
    exact stateBlock_bits k n s hs
  have hcomp : ((stateBlock k n).reverse.map symBit).map bitSym
      = ((stateBlock k n).reverse).map some :=
    map_bitSym_symBit _ hbitsB
  have hmap : (((stateBlock k n).reverse.map symBit).map bitSym).reverse
      = (stateBlock k n).map some := by
    rw [hcomp, List.map_reverse, List.reverse_reverse]
  have hfin_eq : (⟨walkVal 0 ((stateBlock k n).reverse.map symBit), by omega⟩ : Q k)
      = ⟨n, by omega⟩ := Fin.ext hval
  rw [hmap]
  show (⟨⟨walkVal 0 ((stateBlock k n).reverse.map symBit), by omega⟩, [],
      some LSym.markS, (stateBlock k n).map some ++ rest⟩ : Cfg (Q k) (Option LSym)) = _
  rw [hfin_eq]

/-- **`readBlock_run`**：k 步后状态值 = `n`（值在状态里）；k+1 步后 accept，带子不变。 -/
theorem readBlock_run (k n : ℕ) (hn : n < 2 ^ k) (rest : List (Option LSym)) :
    ((readBlockTM k).run k (initCfg k (stateBlock k n) rest)).state = ⟨n, by omega⟩ ∧
    (readBlockTM k).run (k + 1) (initCfg k (stateBlock k n) rest)
      = ⟨acceptS k, [], some LSym.markS, (stateBlock k n).map some ++ rest⟩ := by
  constructor
  · rw [readBlock_val k n hn rest]
  · rw [TM.run_add (M := readBlockTM k) k 1, readBlock_val k n hn rest]
    have hnh : ¬ (readBlockTM k).halted
        ⟨⟨n, by omega⟩, [], some LSym.markS, (stateBlock k n).map some ++ rest⟩ :=
      not_halted hn _ _ _
    show (readBlockTM k).step
        ⟨⟨n, by omega⟩, [], some LSym.markS, (stateBlock k n).map some ++ rest⟩
      = ⟨acceptS k, [], some LSym.markS, (stateBlock k n).map some ++ rest⟩
    unfold TM.step
    split
    · rename_i h; exact absurd h hnh
    · simp [readBlockTM, hn, acceptS]

/-! ## 9. `readBlock_tape_eq`：带子逐字不变 -/

/-- 初始配置摊平后就是 `markS :: blk ++ rest`。 -/
theorem initCfg_flat (k : ℕ) (blk : List LSym) (rest : List (Option LSym)) :
    (initCfg k blk rest).left.reverse ++ (initCfg k blk rest).head :: (initCfg k blk rest).right
      = [some LSym.markS] ++ blk.map some ++ rest := by
  have hgen : ∀ (x : List (Option LSym)), x ≠ [] →
      x.tail.reverse ++ headOpt x :: rest = x.reverse ++ rest := by
    intro x hx
    cases x with
    | nil => exact absurd rfl hx
    | cons a x' => simp [headOpt, List.reverse_cons]
  have hne : ((blk.map some).reverse ++ [some LSym.markS]) ≠ [] := by simp
  have hx : ((blk.map some).reverse ++ [some LSym.markS]).reverse
      = [some LSym.markS] ++ blk.map some := by
    rw [List.reverse_append, List.reverse_singleton, List.reverse_reverse]
  show (((blk.map some).reverse ++ [some LSym.markS]).tail).reverse
      ++ headOpt ((blk.map some).reverse ++ [some LSym.markS]) :: rest
    = [some LSym.markS] ++ blk.map some ++ rest
  rw [hgen _ hne, hx]

/-- **`readBlock_tape_eq`**：跑完 `k+1` 步后摊平的带子与初始配置逐字相同。 -/
theorem readBlock_tape_eq (k n : ℕ) (hn : n < 2 ^ k) (rest : List (Option LSym)) :
    let c := (readBlockTM k).run (k + 1) (initCfg k (stateBlock k n) rest)
    let c0 := initCfg k (stateBlock k n) rest
    c.left.reverse ++ c.head :: c.right = c0.left.reverse ++ c0.head :: c0.right := by
  obtain ⟨-, hrun⟩ := readBlock_run k n hn rest
  dsimp only
  rw [hrun, initCfg_flat]
  simp

/-! ## 10. `readBlock_bad`：块内坏符号 ⇒ reject -/

/-- 读完 `W`（全是位）后撞上坏符号 `a`：一步 reject，之后冻结。 -/
theorem run_scan_bad (k : ℕ) (W : List ℕ) (q : ℕ) (hq : q < 2 ^ k)
    (pre acc : List (Option LSym)) (a : Option LSym)
    (hbits : ∀ b ∈ W, b ≤ 1) (hfin : walkVal q W < 2 ^ k)
    (hbad : a ≠ some (LSym.st 0) ∧ a ≠ some (LSym.st 1) ∧
      a ≠ some LSym.markS ∧ a ≠ some LSym.markH) :
    (readBlockTM k).run (W.length + 1) (scanCfg k W q hq (a :: pre) acc)
      = ⟨rejectS k, pre, a, (W.map bitSym).reverse ++ acc⟩ := by
  rw [TM.run_add (M := readBlockTM k) W.length 1]
  rw [run_scan k W q hq (a :: pre) acc hbits hfin]
  -- 一步：状态值 < 2^k，读到坏符号 a ⇒ reject（stay）
  have hnh : ¬ (readBlockTM k).halted
      ⟨⟨walkVal q W, by omega⟩, pre, a, (W.map bitSym).reverse ++ acc⟩ :=
    not_halted hfin _ _ _
  show (readBlockTM k).step
      ⟨⟨walkVal q W, by omega⟩, pre, a, (W.map bitSym).reverse ++ acc⟩ = _
  unfold TM.step
  split
  · rename_i h; exact absurd h hnh
  · obtain ⟨h0, h1, h2, h3⟩ := hbad
    simp only [readBlockTM, δ_reject (k := k) (q := (⟨walkVal q W, by omega⟩ : Q k)) hfin h0 h1 h2 h3, TM.move]

/-- **`readBlock_bad`**（符号型）：块 = `gs ++ a :: ts`，坏符号 `a` 在块内
（其右侧 `ts` 是 `ts.length` 个好位、且 `ts.length + 1 ≤ k`）⇒ 跑 `k+1` 步后 reject。

`a = st 2` 或 `a = data m`（块内空白见 `decide` 小测，同理由 `none` 分支）。 -/
theorem readBlock_bad (k : ℕ) (gs : List LSym) (a : LSym) (ts : List LSym)
    (rest : List (Option LSym))
    (hts : ∀ s ∈ ts, s = LSym.st 0 ∨ s = LSym.st 1)
    (hlen : ts.length + 1 ≤ k)
    (hbad : a = LSym.st 2 ∨ (∃ m, a = LSym.data m)) :
    ((readBlockTM k).run (k + 1) (initCfg k (gs ++ a :: ts) rest)).state = rejectS k := by
  -- 读序 = ts 反序（好位）++ a ++ gs 反序
  have hkey : List.map bitSym (List.map symBit ts.reverse) = (List.map some ts).reverse := by
    rw [List.map_reverse (f := symBit), List.map_reverse (f := bitSym)]
    exact congrArg List.reverse (map_bitSym_symBit ts hts)
  have hx : ((gs ++ a :: ts).map some).reverse
      = ((ts.reverse.map symBit).map bitSym) ++ some a :: (gs.map some).reverse := by
    rw [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons]
    rw [hkey, List.append_assoc]
    rfl
  have hcfg : initCfg k (gs ++ a :: ts) rest
      = scanCfg k (ts.reverse.map symBit) 0 (by positivity)
          (some a :: ((gs.map some).reverse ++ [some LSym.markS])) rest := by
    show initCfgT k (gs ++ a :: ts) (some LSym.markS) rest = _
    simp [initCfgT, scanCfg, startS, map_bitSym_symBit ts hts]
  rw [hcfg]
  have hbitsW : ∀ b ∈ ts.reverse.map symBit, b ≤ 1 := by
    intro b hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    rcases hts s (List.mem_reverse.mp hs) with rfl | rfl <;> decide
  have hfin : walkVal 0 (ts.reverse.map symBit) < 2 ^ k := by
    have hle1 : ts.length ≤ k := by omega
    rw [walkVal_zero]
    calc valList (ts.reverse.map symBit) = valList ((ts.map symBit).reverse) := by rw [List.map_reverse]
      _ = blkVal ts := valList_reverse_map_symBit ts
      _ ≤ 2 ^ ts.length - 1 := blkVal_bits_le ts hts
      _ < 2 ^ k := by
          have hp : 2 ^ ts.length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hle1
          have hpos : 1 ≤ 2 ^ ts.length := Nat.one_le_two_pow
          omega
  have hbad' : some a ≠ some (LSym.st 0) ∧ some a ≠ some (LSym.st 1) ∧
      some a ≠ some LSym.markS ∧ some a ≠ some LSym.markH := by
    rcases hbad with rfl | ⟨m, rfl⟩
    · refine ⟨by simp, by simp, by simp, by simp⟩
    · refine ⟨by simp, by simp, by simp, by simp⟩
  have hstep := run_scan_bad k (ts.reverse.map symBit) 0 (by positivity)
    ((gs.map some).reverse ++ [some LSym.markS]) rest (some a) hbitsW hfin hbad'
  have hstep' : (readBlockTM k).run (ts.length + 1)
      (scanCfg k (ts.reverse.map symBit) 0 (by positivity)
        (some a :: ((gs.map some).reverse ++ [some LSym.markS])) rest)
      = ⟨rejectS k, (gs.map some).reverse ++ [some LSym.markS], some a,
          ((ts.reverse.map symBit).map bitSym).reverse ++ rest⟩ := by
    simpa [List.length_map] using hstep
  rw [show k + 1 = (ts.length + 1) + (k + 1 - (ts.length + 1)) by omega]
  rw [TM.run_add (M := readBlockTM k) (ts.length + 1) (k + 1 - (ts.length + 1)), hstep']
  rw [TM.run_of_halted (M := readBlockTM k) (Or.inr rfl) (k + 1 - (ts.length + 1))]

/-! ## 11. 有限性、WF、小测 -/

/-- 状态集有限（`Fin (2^k+2)`）。 -/
instance readBlock_fintype (k : ℕ) : Fintype (Q k) := inferInstance

/-- **`readBlock_wf`**：停机态上 `δ` 是 `stay` 自环（可安全组合）。 -/
theorem readBlock_wf (k : ℕ) : SeqTM.WF (readBlockTM k) := by
  intro q a hq
  have h : ¬ q.val < 2 ^ k := by
    rcases hq with h | h
    · subst h; simp [readBlockTM, acceptS]
    · subst h; simp [readBlockTM, rejectS]
  exact δ_stay h a
/-- **`readBlock_bad_blank`**：块只有 `ts.length < k` 格、随后就是空白 ⇒ 跑到空白处 reject。 -/
theorem readBlock_bad_blank (k : ℕ) (ts : List LSym) (rest : List (Option LSym))
    (hts : ∀ s ∈ ts, s = LSym.st 0 ∨ s = LSym.st 1)
    (hlen : ts.length + 1 ≤ k) :
    ((readBlockTM k).run (k + 1) (initCfgT k ts none rest)).state = rejectS k := by
  have hcfg : initCfgT k ts none rest
      = scanCfg k (ts.reverse.map symBit) 0 (by positivity) (none :: []) rest := by
    simp [initCfgT, scanCfg, startS, map_bitSym_symBit ts hts]
  rw [hcfg]
  have hbitsW : ∀ b ∈ ts.reverse.map symBit, b ≤ 1 := by
    intro b hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    rcases hts s (List.mem_reverse.mp hs) with rfl | rfl <;> decide
  have hfin : walkVal 0 (ts.reverse.map symBit) < 2 ^ k := by
    have hle1 : ts.length ≤ k := by omega
    rw [walkVal_zero]
    calc valList (ts.reverse.map symBit) = valList ((ts.map symBit).reverse) := by rw [List.map_reverse]
      _ = blkVal ts := valList_reverse_map_symBit ts
      _ ≤ 2 ^ ts.length - 1 := blkVal_bits_le ts hts
      _ < 2 ^ k := by
          have hp : 2 ^ ts.length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hle1
          have hpos : 1 ≤ 2 ^ ts.length := Nat.one_le_two_pow
          omega
  have hbad' : none ≠ some (LSym.st 0) ∧ none ≠ some (LSym.st 1) ∧
      none ≠ some LSym.markS ∧ none ≠ some LSym.markH := by
    refine ⟨by simp, by simp, by simp, by simp⟩
  have hstep := run_scan_bad k (ts.reverse.map symBit) 0 (by positivity)
    [] rest none hbitsW hfin hbad'
  have hstep' : (readBlockTM k).run (ts.length + 1)
      (scanCfg k (ts.reverse.map symBit) 0 (by positivity) (none :: []) rest)
      = ⟨rejectS k, [], none, ((ts.reverse.map symBit).map bitSym).reverse ++ rest⟩ := by
    simpa [List.length_map] using hstep
  rw [show k + 1 = (ts.length + 1) + (k + 1 - (ts.length + 1)) by omega]
  rw [TM.run_add (M := readBlockTM k) (ts.length + 1) (k + 1 - (ts.length + 1)), hstep']
  rw [TM.run_of_halted (M := readBlockTM k) (Or.inr rfl) (k + 1 - (ts.length + 1))]

/-! ## 12. `k = 3` 小测（`decide`，不用 `native_decide`） -/

-- `stateBlock 3 5 = [st 1, st 0, st 1]`（低位在前，5 = 101₂）
example : ((readBlockTM 3).run 3 (initCfg 3 (stateBlock 3 5) [])).state.val = 5 := by decide

-- k+1 = 4 步后进 accept（accept 状态值 = 2^3 = 8）
example : ((readBlockTM 3).run 4 (initCfg 3 (stateBlock 3 5) [])).state.val = 8 := by decide

example : ((readBlockTM 3).run 3 (initCfg 3 (stateBlock 3 0) [])).state.val = 0 := by decide
example : ((readBlockTM 3).run 3 (initCfg 3 (stateBlock 3 7) [])).state.val = 7 := by decide

-- 坏符号：块内 `st 2`
example : ((readBlockTM 3).run 4 (initCfg 3 [LSym.st 1, LSym.st 2, LSym.st 0] [])).state.val = 9 := by
  decide

-- 坏符号：块内 `data 7`
example : ((readBlockTM 3).run 4 (initCfg 3 [LSym.st 1, LSym.data 7, LSym.st 0] [])).state.val = 9 := by
  decide

-- 坏符号：块内空白（短块 `[st 1, st 0]` 后紧接空白）
example : ((readBlockTM 3).run 4 (initCfgT 3 [LSym.st 1, LSym.st 0] none [])).state.val = 9 := by
  decide

#check @readBlockTM
#check fun (k : ℕ) (c : Cfg (Fin (2 ^ k + 2)) (Option LSym)) => (readBlockTM k).run 0 c

-- 状态类型就是 `Fin (2^k+2)`（`Q` 是 abbrev，可定义性展开）
example (k : ℕ) : (readBlockTM k).start = (⟨0, by positivity⟩ : Fin (2 ^ k + 2)) := rfl

#print axioms readBlock_val
#print axioms readBlock_run
#print axioms readBlock_tape_eq
#print axioms readBlock_bad
#print axioms readBlock_wf


end ReadBlockTM
end PvsNP
