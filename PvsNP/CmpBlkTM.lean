import PvsNP.TapeL5g
import PvsNP.StateBlock
import PvsNP.SeqTM

/-!
# L6g · 块比对机 `cmpBlkTM`（逐格与常量 `stateBlock k n` 比）

交接卡：`CARD_L6g_块比对.md`。

状态集必须严格有限：`Q = Fin (k + 2)`，状态里不放 `List`，`n` 只是编译期参数。
逐格读块的第 `i` 格，与 `stateBlock k n` 的第 `i` 位（`n / 2^i % 2`）比：
相等 → 右移进下一状态；不等 → `reject`（读头不动）。全等 → `accept`。
**带子一个字都不改**（唯一动的是读头）。

## 状态布局（与卡面的出入，说明在此）

卡面写「`0` 起点、`i+1` 已比 `i` 位、`k+1` accept」。但 `Fin (k+2)` 只有
`0 … k+1` 共 `k+2` 个状态，而「已比 `i` 位」（`i = 0 … k`）共 `k+1` 种，
再加一个独立的 reject 就放不下了（与 L6e `writeBlkTM` 卡面同样的问题）。
唯一自洽的铺法（与 L6e 一致）：

* `0`：起点 = 已比 `0` 位；
* `s`（`1 ≤ s ≤ k-1`）：已比 `s` 位且全对；
* `k`：**accept** = 已比 `k` 位（最后一位比中即进）；
* `k+1`：**reject**（某位不等 / 提前撞空白）。

因此 accept 在**恰好 `k` 步**到达（第 `k+1` 步仍在 accept 的停机自环上）；
reject 在**恰好 `i+1` 步**到达（`i` = 第一个不同的位置，读头停在第 `i` 格）。

判据：零 `sorry` / 零 `admit` / 零新 axiom / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace CmpBlkTM

open PvsNP.TapeL5g
open PvsNP.StateBlock (stateBlock stateBlock_length)

/-! ## 1. 状态、字母表、机器 -/

/-- 带字母表：`none` = 带外空白。 -/
abbrev Γ : Type := Option LSym

/-- 自然数索引收进 `Fin (k+2)`（`k+1` 以上被 `min` 截断；界内等于自身）。 -/
def sbSt (k s : ℕ) : Fin (k + 2) :=
  ⟨min s (k + 1), Nat.lt_succ_of_le (Nat.min_le_right s (k + 1))⟩

theorem sbSt_val {k s : ℕ} (h : s ≤ k + 1) : (sbSt k s).val = s := by
  simp only [sbSt, Fin.val_mk]
  exact Nat.min_eq_left h

theorem sbSt_ne {k s t : ℕ} (hs : s ≤ k + 1) (ht : t ≤ k + 1) (h : s ≠ t) :
    sbSt k s ≠ sbSt k t := by
  intro hh
  exact h (by simpa [sbSt_val hs, sbSt_val ht] using congrArg Fin.val hh)

/-- 第 `s` 位的期望符号：`n / 2^s % 2` 套 `st`。 -/
def ebit (n s : ℕ) : LSym := LSym.st (n / 2 ^ s % 2)

/-- 按状态值分派的转移：`k` = accept、`k+1` = reject 是 `stay` 自环；
`s < k` 时读一格与第 `s` 位比，相等右移进 `s+1`（`s+1 = k` 即 accept），不等进 reject。 -/
def cδ (k n : ℕ) (s : ℕ) (g : Γ) : Fin (k + 2) × Γ × Dir :=
  if s = k + 1 then (sbSt k (k + 1), g, Dir.stay)
  else if s = k then (sbSt k k, g, Dir.stay)
  else if g = some (ebit n s) then (sbSt k (s + 1), g, Dir.right)
  else (sbSt k (k + 1), g, Dir.stay)

/-- **块比对机**：从块首格起逐格与常量 `stateBlock k n` 比，带子不改，只右移读头。 -/
def cmpBlkTM (k n : ℕ) : TM (Fin (k + 2)) Γ where
  start := sbSt k 0
  accept := sbSt k k
  reject := sbSt k (k + 1)
  blank := none
  inp := fun b => some (LSym.data (if b then 1 else 0))
  δ := fun q g => cδ k n q.val g

/-- 带（自左向右）：读头左边的格子反序、读头、读头右边的格子。 -/
def tape {k : ℕ} (c : Cfg (Fin (k + 2)) Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 通用配置构造：给定状态与整条带子（`T` 的第一格是读头）。 -/
def cfgAt (k : ℕ) (q : Fin (k + 2)) (l : List Γ) (T : List Γ) : Cfg (Fin (k + 2)) Γ :=
  match T with
  | [] => ⟨q, l, none, []⟩
  | a :: t => ⟨q, l, a, t⟩

/-- 入口配置：状态 `sbSt k s`，读头在块（`A` 的 `some` 包壳）的第一格，其后接 `Rg`。 -/
def entry (k s : ℕ) (l : List Γ) (A : List LSym) (Rg : List Γ) : Cfg (Fin (k + 2)) Γ :=
  cfgAt k (sbSt k s) l (A.map some ++ Rg)

@[simp] theorem entry_state (k s l A Rg) : (entry k s l A Rg).state = sbSt k s := by
  unfold entry cfgAt
  cases A <;> cases Rg <;> rfl

theorem entry_cons (k s l) (b : LSym) (B : List LSym) (Rg : List Γ) :
    entry k s l (b :: B) Rg = ⟨sbSt k s, l, some b, B.map some ++ Rg⟩ := rfl

/-- 块的拼接可以换成「剩余带尾前移」。 -/
theorem entry_append (k s l) (A B : List LSym) (Rg : List Γ) :
    entry k s l (A ++ B) Rg = entry k s l A (B.map some ++ Rg) := by
  unfold entry
  rw [List.map_append]
  cases A with
  | nil => rfl
  | cons a A' => simp [List.append_assoc]

/-! ## 2. 单步展开 -/

theorem not_halted {k n s : ℕ} (hs : s < k) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (cmpBlkTM k n).halted ⟨sbSt k s, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have h' : sbSt k s = sbSt k k := h
    have hh := congrArg Fin.val h'
    rw [sbSt_val (by omega), sbSt_val (by omega)] at hh
    omega
  · have h' : sbSt k s = sbSt k (k + 1) := h
    have hh := congrArg Fin.val h'
    rw [sbSt_val (by omega), sbSt_val (by omega)] at hh
    omega

theorem step_go {k n s : ℕ} (hs : s + 1 ≤ k) (l : List Γ) (B : List LSym)
    (Rg : List Γ) :
    (cmpBlkTM k n).step (entry k s l (ebit n s :: B) Rg)
      = entry k (s + 1) (some (ebit n s) :: l) B Rg := by
  have hlt : s < k := by omega
  have h1 : s ≠ k + 1 := by omega
  have h2 : s ≠ k := by omega
  have hv : (sbSt k s).val = s := sbSt_val (by omega)
  rw [entry_cons, SeqTM.step_def]
  have hh : ¬ (cmpBlkTM k n).halted
      ⟨sbSt k s, l, some (ebit n s), B.map some ++ Rg⟩ :=
    not_halted hlt l (some (ebit n s)) (B.map some ++ Rg)
  rw [ite_eq_right hh]
  have hδ : (cmpBlkTM k n).δ (sbSt k s) (some (ebit n s))
      = (sbSt k (s + 1), some (ebit n s), Dir.right) := by
    show cδ k n (sbSt k s).val (some (ebit n s)) = _
    rw [hv]
    simp [cδ, h1, h2]
  rw [hδ]
  cases B with
  | nil => cases Rg <;> rfl
  | cons b B' => rfl

theorem step_rej {k n s : ℕ} (hs : s < k) (l : List Γ) (c : Γ) (T : List Γ)
    (hc : c ≠ some (ebit n s)) :
    (cmpBlkTM k n).step ⟨sbSt k s, l, c, T⟩ = ⟨sbSt k (k + 1), l, c, T⟩ := by
  have h1 : s ≠ k + 1 := by omega
  have h2 : s ≠ k := by omega
  have hv : (sbSt k s).val = s := sbSt_val (by omega)
  rw [SeqTM.step_def]
  have hh : ¬ (cmpBlkTM k n).halted ⟨sbSt k s, l, c, T⟩ := not_halted hs l c T
  rw [ite_eq_right hh]
  show (cmpBlkTM k n).move (cδ k n (sbSt k s).val c).1 l
      (cδ k n (sbSt k s).val c).2.1 T (cδ k n (sbSt k s).val c).2.2
    = ⟨sbSt k (k + 1), l, c, T⟩
  rw [hv]
  simp [cδ, h1, h2, hc]

/-! ## 3. 状态区取值 -/

theorem stateBlock_getElem (k n j : ℕ) (hj : j < (stateBlock k n).length) :
    (stateBlock k n)[j] = LSym.st (n / 2 ^ j % 2) := by
  simp [stateBlock, List.getElem_map]

/-! ## 4. 步进器 -/

theorem run_succ (k n t : ℕ) (c : Cfg (Fin (k + 2)) Γ) :
    (cmpBlkTM k n).run (t + 1) c = (cmpBlkTM k n).run t ((cmpBlkTM k n).step c) := rfl

/-- **共同前缀消去**：若前 `|P|` 格恰好是第 `s … s+|P|-1` 位的期望位，
则走 `|P|` 步后剩下状态 `s+|P|`、读头落在剩余带子的第一格。 -/
theorem cmp_prefix_bits (k n : ℕ) :
    ∀ (s : ℕ) (P : List LSym) (l : List Γ) (Rg : List Γ),
      s + P.length ≤ k →
      (∀ (j : ℕ) (hj : j < P.length), P[j] = ebit n (s + j)) →
      (cmpBlkTM k n).run P.length (entry k s l P Rg)
        = entry k (s + P.length) ((P.map some).reverse ++ l) [] Rg := by
  intro s P
  induction P generalizing s with
  | nil =>
    intro l Rg _ _
    rfl
  | cons b B ih =>
    intro l Rg hlen hbits
    have hb : b = ebit n s := by
      have h0 := hbits 0 (by simp)
      simpa using h0
    have hlenB : s + (B.length + 1) ≤ k := by
      simpa [List.length_cons] using hlen
    have hs1 : s + 1 ≤ k := by omega
    have hlen2 : (s + 1) + B.length ≤ k := by omega
    have hbits' : ∀ (j : ℕ) (hj : j < B.length), B[j] = ebit n ((s + 1) + j) := by
      intro j hj
      have h := hbits (j + 1) (by simp only [List.length_cons]; omega)
      have he : s + (j + 1) = (s + 1) + j := by omega
      simpa [List.getElem_cons_succ, he] using h
    rw [show (b :: B).length = B.length + 1 from rfl, hb, run_succ, step_go hs1]
    rw [ih (s + 1) (some (ebit n s) :: l) Rg hlen2 hbits']
    rw [show s + (B.length + 1) = (s + 1) + B.length from by omega]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

/-! ## 5. 接受（全块相等） -/

theorem cmpBlk_run_accept (k n : ℕ) (_hk : 1 ≤ k) (l : List Γ) (Rg : List Γ) :
    (cmpBlkTM k n).run k (entry k 0 l (stateBlock k n) Rg)
      = entry k k (((stateBlock k n).map some).reverse ++ l) [] Rg := by
  have hlen : 0 + (stateBlock k n).length ≤ k := by
    rw [stateBlock_length]; omega
  have hbits : ∀ (j : ℕ) (hj : j < (stateBlock k n).length),
      (stateBlock k n)[j] = ebit n (0 + j) := by
    intro j hj
    rw [stateBlock_getElem k n j hj]
    simp [ebit]
  simpa [stateBlock_length] using cmp_prefix_bits k n 0 (stateBlock k n) l Rg hlen hbits

theorem acceptCfg_halted (k n : ℕ) (l : List Γ) (Rg : List Γ) :
    (cmpBlkTM k n).halted
      (entry k k (((stateBlock k n).map some).reverse ++ l) [] Rg) := by
  refine Or.inl ?_
  show (entry k k (((stateBlock k n).map some).reverse ++ l) [] Rg).state = sbSt k k
  rw [entry_state]

/-- **接受**（`k+1` 步后停在 accept；第 `k` 步已到、其后是停机自环）：
入口读头在块首格，块恰为 `stateBlock k n` ⇒ 整条带子逐格不变、读头右移 `k` 格。 -/
theorem cmpBlk_accept (k n : ℕ) (hk : 1 ≤ k) (l : List Γ) (Rg : List Γ) :
    (cmpBlkTM k n).run (k + 1) (entry k 0 l (stateBlock k n) Rg)
      = entry k k (((stateBlock k n).map some).reverse ++ l) [] Rg := by
  rw [TM.run_add (cmpBlkTM k n) k 1, cmpBlk_run_accept k n hk]
  exact TM.run_of_halted _ (acceptCfg_halted k n l Rg) 1

/-- 卡面对齐版：`k+1` 步后状态恰为 `accept`。 -/
theorem cmpBlk_accept_state (k n : ℕ) (hk : 1 ≤ k) (l : List Γ) (Rg : List Γ) :
    ((cmpBlkTM k n).run (k + 1) (entry k 0 l (stateBlock k n) Rg)).state =
      (cmpBlkTM k n).accept := by
  rw [cmpBlk_accept k n hk]
  exact entry_state k k _ _ _

/-! ## 6. 拒绝（第一个不同位置 `i`） -/

theorem cmpBlk_run_reject (k n i : ℕ) (_hk : 1 ≤ k) (hi : i < k)
    (l : List Γ) (Rg : List Γ) (c : LSym) (rest : List LSym) (hc : c ≠ ebit n i) :
    (cmpBlkTM k n).run (i + 1) (entry k 0 l ((stateBlock k n).take i ++ c :: rest) Rg)
      = ⟨sbSt k (k + 1), (((stateBlock k n).take i).map some).reverse ++ l,
          some c, rest.map some ++ Rg⟩ := by
  have hlenP : ((stateBlock k n).take i).length = i := by
    rw [List.length_take, stateBlock_length]
    exact Nat.min_eq_left (le_of_lt hi)
  have hlen : 0 + ((stateBlock k n).take i).length ≤ k := by
    rw [hlenP]
    omega
  have hbits : ∀ (j : ℕ) (hj : j < ((stateBlock k n).take i).length),
      ((stateBlock k n).take i)[j] = ebit n (0 + j) := by
    intro j hj
    rw [hlenP] at hj
    rw [List.getElem_take]
    rw [stateBlock_getElem k n j (by
      rw [stateBlock_length]; omega)]
    simp [ebit]
  have hpre := cmp_prefix_bits k n 0 ((stateBlock k n).take i) l
    ((c :: rest).map some ++ Rg) hlen hbits
  rw [hlenP] at hpre
  rw [entry_append, TM.run_add (cmpBlkTM k n) i 1, hpre, Nat.zero_add]
  have hcc : (some c : Γ) ≠ some (ebit n i) := by
    intro h
    exact hc (Option.some.inj h)
  change (cmpBlkTM k n).run 1
      ⟨sbSt k i, (((stateBlock k n).take i).map some).reverse ++ l,
        some c, rest.map some ++ Rg⟩
    = ⟨sbSt k (k + 1), (((stateBlock k n).take i).map some).reverse ++ l,
        some c, rest.map some ++ Rg⟩
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ]
  exact step_rej hi _ (some c) _ hcc

/-- **拒绝**（卡 §2.1）：前 `i` 格与 `stateBlock k n` 相同、第 `i` 格 `c` 不同
⇒ 恰 `i+1` 步后进 reject（读头停在第 `i` 格，带子不变）。 -/
theorem cmpBlk_reject (k n i : ℕ) (hk : 1 ≤ k) (hi : i < k)
    (l : List Γ) (Rg : List Γ) (c : LSym) (rest : List LSym) (hc : c ≠ ebit n i) :
    ((cmpBlkTM k n).run (i + 1)
      (entry k 0 l ((stateBlock k n).take i ++ c :: rest) Rg)).state =
      (cmpBlkTM k n).reject := by
  rw [cmpBlk_run_reject k n i hk hi l Rg c rest hc]
  rfl

/-! ## 7. 带子一字不改 -/

/-- 非空带子上 `entry` 的整条带子就是「左带反序 ++ 带子」。 -/
theorem tape_entry {k s : ℕ} {l : List Γ} {A : List LSym} {Rg : List Γ}
    (hT : A.map some ++ Rg ≠ []) :
    tape (entry k s l A Rg) = l.reverse ++ (A.map some ++ Rg) := by
  unfold tape entry cfgAt
  cases A with
  | nil =>
    cases Rg with
    | nil => exact absurd rfl hT
    | cons a t => rfl
  | cons b B =>
    cases Rg with
    | nil => rfl
    | cons a t => rfl

/-- **带子逐格不变**（接受；块后还有符号 `c :: cs`，故不会把隐式空白显式化）。 -/
theorem cmpBlk_tape_eq (k n : ℕ) (hk : 1 ≤ k) (l : List Γ)
    (c : LSym) (cs : List LSym) :
    tape ((cmpBlkTM k n).run (k + 1)
        (entry k 0 l (stateBlock k n) (some c :: cs.map some)))
      = tape (entry k 0 l (stateBlock k n) (some c :: cs.map some)) := by
  rw [cmpBlk_accept k n hk]
  rw [tape_entry (A := ([] : List LSym)) (by simp), tape_entry (by simp)]
  simp [List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- **带子逐格不变**（拒绝；第 `i` 格是 `c`，其右侧任意）。 -/
theorem cmpBlk_tape_eq_reject (k n i : ℕ) (hk : 1 ≤ k) (hi : i < k)
    (l : List Γ) (Rg : List Γ) (c : LSym) (rest : List LSym) (hc : c ≠ ebit n i) :
    tape ((cmpBlkTM k n).run (i + 1)
        (entry k 0 l ((stateBlock k n).take i ++ c :: rest) Rg))
      = tape (entry k 0 l ((stateBlock k n).take i ++ c :: rest) Rg) := by
  rw [cmpBlk_run_reject k n i hk hi l Rg c rest hc, tape_entry (by simp)]
  simp [tape, List.map_append, List.reverse_append, List.append_assoc]

/-! ## 8. `WF`（可作 `seqTM` 的第二台） -/

theorem cmpBlk_wf (k n : ℕ) : SeqTM.WF (cmpBlkTM k n) := by
  intro q g hq
  rcases hq with hq | hq
  · have hv : (sbSt k k).val = k := sbSt_val (by omega)
    subst hq
    show cδ k n (sbSt k k).val g = (sbSt k k, g, Dir.stay)
    rw [hv]
    simp [cδ]
  · have hv : (sbSt k (k + 1)).val = k + 1 := sbSt_val (by omega)
    subst hq
    show cδ k n (sbSt k (k + 1)).val g = (sbSt k (k + 1), g, Dir.stay)
    rw [hv]
    simp [cδ]

/-! ## 9. 小测（`decide`，不用 `native_decide`） -/

/-- k=3, n=5 的块是 `[st 1, st 0, st 1]`。 -/
example : stateBlock 3 5 = [LSym.st 1, LSym.st 0, LSym.st 1] := by decide

/-- k=3 比 5 与 `[1,0,1]`：3 步后进 accept。 -/
example : ((cmpBlkTM 3 5).run 3
    (entry 3 0 [] [LSym.st 1, LSym.st 0, LSym.st 1] [])).state = (cmpBlkTM 3 5).accept := by
  decide

/-- k=3 比 5 与 `[1,1,1]`：第 1 位不同，2 步后进 reject。 -/
example : ((cmpBlkTM 3 5).run 2
    (entry 3 0 [] [LSym.st 1, LSym.st 1, LSym.st 1] [])).state = (cmpBlkTM 3 5).reject := by
  decide

/-- 全等时带子逐格不变（小测，k=3, n=5）。 -/
example : tape ((cmpBlkTM 3 5).run 3
    (entry 3 0 [] [LSym.st 1, LSym.st 0, LSym.st 1] [some (LSym.data 7)]))
  = tape (entry 3 0 [] [LSym.st 1, LSym.st 0, LSym.st 1] [some (LSym.data 7)]) := by
  decide

#print axioms cmpBlk_accept
#print axioms cmpBlk_reject
#print axioms cmpBlk_tape_eq
#print axioms cmpBlk_tape_eq_reject
#print axioms cmpBlk_wf

end CmpBlkTM
end PvsNP
