import PvsNP.EmitTM

/-!
# L7ce · 段 B：`eBack`（3(k+1) 步左走到底）+ `eBackWrite`（写 `start` 右移）

入口带面（逐字）：`sep · cellm na · cellm nq' · cellm na' · cellm nd`，
头压在项尾 `sep`（第 4 个）；左带 = 该前缀的反序（恰 `3(k+1)` 格）。

段 B：
* `eBack_run`：`3(k+1)` 步左走 ⇒ `left = []`、头落首 `sep`、
  右带 = `cellm na ++ cellm nq' ++ cellm na' ++ cellm nd`，状态 `⟨eBackWrite,0,0⟩`。
* `eBackWrite_run`：再 1 步 ⇒ 写 `start`、`left = [start]`，状态 `⟨eFwd,0,0⟩`；
  带面 `flat` = `start :: cellm na ++ cellm nq' ++ cellm na' ++ cellm nd`（`eBackWrite_flat`）。

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitTM

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)

/-! ## 0. 带面工具 -/

/-- `cellm` 长度（自备，不引 `Read3EmitRun`）。 -/
theorem cellm_len (k n : ℕ) : (cellm k n).length = k + 1 := by
  simp [PvsNP.Read3Fixed.cellm, PvsNP.TapeV3.cell_length]

/-- `cellm` 拆成「块 + 尾 `sep`」。 -/
theorem cellm_eq_blk' (k n : ℕ) :
    cellm k n = (PvsNP.TapeV3.blk k n).map some ++ [some V3Sym.sep] := by
  simp [PvsNP.Read3Fixed.cellm, PvsNP.TapeV3.cell]

/-- 「块 + 尾 `sep`」并回 `cellm`。 -/
theorem blk_cons_cellm' (k n : ℕ) (t : List Γ) :
    (PvsNP.TapeV3.blk k n).map some ++ (some V3Sym.sep :: t) = cellm k n ++ t := by
  rw [cellm_eq_blk', List.append_assoc, List.singleton_append]

theorem cellm_ne_nil (k n : ℕ) : cellm k n ≠ [] := by
  intro h
  have := cellm_len k n
  rw [h] at this
  simp at this

/-- 非空表的 `headD :: tail` 还原。 -/
theorem cons_headD_tail {α : Type} (l : List α) (d : α) (h : l ≠ []) :
    l.headD d :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- 入口左带（最近格在前）：首 `sep` + 三块，项尾 `sep` 压在头下。 -/
def eBackLeft (k na nq' na' : ℕ) : List Γ :=
  (some V3Sym.sep :: (cellm k na ++ cellm k nq' ++ (PvsNP.TapeV3.blk k na').map some)).reverse

/-- 入口左带长度恰 `3(k+1)`。 -/
theorem eBackLeft_length (k na nq' na' : ℕ) :
    (eBackLeft k na nq' na').length = 3 * (k + 1) := by
  simp [eBackLeft, List.length_reverse, List.length_cons, List.length_append,
    cellm_len, PvsNP.TapeV3.blk_length]
  omega

/-- 入口左带 = 「三块反序」+ 尾 `sep`。 -/
theorem eBackLeft_eq (k na nq' na' : ℕ) :
    eBackLeft k na nq' na'
      = (cellm k na ++ cellm k nq' ++ (PvsNP.TapeV3.blk k na').map some).reverse
        ++ [some V3Sym.sep] := by
  simp [eBackLeft, List.reverse_cons, List.append_assoc]

/-- 入口配置：头压项尾 `sep`，右带是 `cellm nd`。 -/
def entryCfg (k na nq' na' nd : ℕ) : Cfg ES Γ :=
  ⟨⟨EPh.eBack, 0, 0⟩, eBackLeft k na nq' na', some V3Sym.sep, cellm k nd⟩

/-- 入口带面（逐字）。 -/
theorem entryCfg_flat (k na nq' na' nd : ℕ) :
    flat (entryCfg k na nq' na' nd)
      = some V3Sym.sep
        :: (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd) := by
  simp [flat, entryCfg, eBackLeft, List.reverse_cons, List.append_assoc, cellm_eq_blk']

/-! ## 1. 走带只动带子 -/

/-- `walkLeft` 保持状态。 -/
theorem walkLeft_state (k s m : ℕ) (c : Cfg ES Γ) :
    ((emitTM k s).walkLeft m c).state = c.state := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
      rw [TM.walkLeft_succ]
      cases h : c.left with
      | nil => simpa [TM.move] using ih ⟨c.state, [], (emitTM k s).blank, c.head :: c.right⟩
      | cons b l' => simpa [TM.move] using ih ⟨c.state, l', b, c.head :: c.right⟩

/-- 换状态、带子不变 ⇒ `walkLeft` 的三字段不变。 -/
theorem walkLeft_fields_congr (k s : ℕ) :
    ∀ (m : ℕ) (L : List Γ) (a : Γ) (R : List Γ) (q q' : ES),
      ((emitTM k s).walkLeft m ⟨q, L, a, R⟩).left
          = ((emitTM k s).walkLeft m ⟨q', L, a, R⟩).left
        ∧ ((emitTM k s).walkLeft m ⟨q, L, a, R⟩).head
          = ((emitTM k s).walkLeft m ⟨q', L, a, R⟩).head
        ∧ ((emitTM k s).walkLeft m ⟨q, L, a, R⟩).right
          = ((emitTM k s).walkLeft m ⟨q', L, a, R⟩).right := by
  intro m
  induction m with
  | zero => intro L a R q q'; exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
      intro L a R q q'
      rw [show (emitTM k s).walkLeft (m + 1) ⟨q, L, a, R⟩
            = (emitTM k s).walkLeft m ((emitTM k s).move q L a R Dir.left) from rfl,
          show (emitTM k s).walkLeft (m + 1) ⟨q', L, a, R⟩
            = (emitTM k s).walkLeft m ((emitTM k s).move q' L a R Dir.left) from rfl]
      cases L with
      | nil => exact ih [] none (a :: R) q q'
      | cons b L' => exact ih L' b (a :: R) q q'

/-- 走带可加：`a` 步后接 `b` 步 = `a+b` 步。 -/
theorem walkLeft_add (k s a b : ℕ) (c : Cfg ES Γ) :
    (emitTM k s).walkLeft (a + b) c
      = (emitTM k s).walkLeft b ((emitTM k s).walkLeft a c) := by
  induction a generalizing c with
  | zero => simp [TM.walkLeft]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega, TM.walkLeft_succ, ih]
      congr 1

/-! ## 2. 纯左走相位（`cnt + m + 1 ≤ 3(k+1)`） -/

theorem eBack_step_left (k s cnt : ℕ) (h : cnt + 1 < 3 * (k + 1)) (L : List Γ) (a : Γ)
    (R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eBack, cnt, 0⟩, L, a, R⟩
      = ⟨⟨EPh.eBack, cnt + 1, 0⟩,
          ((emitTM k s).move ⟨EPh.eBack, cnt + 1, 0⟩ L a R Dir.left).left,
          ((emitTM k s).move ⟨EPh.eBack, cnt + 1, 0⟩ L a R Dir.left).head,
          ((emitTM k s).move ⟨EPh.eBack, cnt + 1, 0⟩ L a R Dir.left).right⟩ := by
  cases L with
  | nil => simp [TM.step, TM.halted, emitTM, emitδ, h, TM.move]
  | cons b L' => simp [TM.step, TM.halted, emitTM, emitδ, h, TM.move]

/-- 纯左走 `m` 步：状态计数加 `m`，带子字段 = `walkLeft m`（输入态原样）。 -/
theorem eBack_run_aux (k s : ℕ) :
    ∀ (m cnt : ℕ) (L : List Γ) (a : Γ) (R : List Γ),
      cnt + m + 1 ≤ 3 * (k + 1) → m ≤ L.length →
      (emitTM k s).run m ⟨⟨EPh.eBack, cnt, 0⟩, L, a, R⟩
        = ⟨⟨EPh.eBack, cnt + m, 0⟩,
            ((emitTM k s).walkLeft m ⟨⟨EPh.eBack, cnt, 0⟩, L, a, R⟩).left,
            ((emitTM k s).walkLeft m ⟨⟨EPh.eBack, cnt, 0⟩, L, a, R⟩).head,
            ((emitTM k s).walkLeft m ⟨⟨EPh.eBack, cnt, 0⟩, L, a, R⟩).right⟩ := by
  intro m
  induction m with
  | zero =>
      intro cnt L a R hm hlen
      simp [TM.run, TM.walkLeft]
  | succ m ih =>
      intro cnt L a R hm hlen
      obtain ⟨b, L', rfl⟩ : ∃ b L', L = b :: L' := by
        cases L with
        | nil => simp at hlen
        | cons b L' => exact ⟨b, L', rfl⟩
      have hδ : cnt + 1 < 3 * (k + 1) := by omega
      have hstep : (emitTM k s).step ⟨⟨EPh.eBack, cnt, 0⟩, b :: L', a, R⟩
          = ⟨⟨EPh.eBack, cnt + 1, 0⟩, L', b, a :: R⟩ := by
        rw [eBack_step_left k s cnt hδ]
        rfl
      have hih := ih (cnt + 1) L' b (a :: R) (by omega) (by simpa using hlen)
      have hwl : (emitTM k s).walkLeft (m + 1) ⟨⟨EPh.eBack, cnt, 0⟩, b :: L', a, R⟩
          = (emitTM k s).walkLeft m ⟨⟨EPh.eBack, cnt, 0⟩, L', b, a :: R⟩ := by
        rw [TM.walkLeft_succ]
        rfl
      rw [show (emitTM k s).run (m + 1) ⟨⟨EPh.eBack, cnt, 0⟩, b :: L', a, R⟩
            = (emitTM k s).run m ((emitTM k s).step ⟨⟨EPh.eBack, cnt, 0⟩, b :: L', a, R⟩)
          from rfl, hstep, hih, hwl]
      obtain ⟨g1, g2, g3⟩ := walkLeft_fields_congr k s m L' b (a :: R)
        ⟨EPh.eBack, cnt + 1, 0⟩ ⟨EPh.eBack, cnt, 0⟩
      rw [g1, g2, g3]
      rw [show (⟨EPh.eBack, cnt + 1 + m, 0⟩ : ES) = ⟨EPh.eBack, cnt + (m + 1), 0⟩ from by
        congr 1
        omega]

/-! ## 3. 最后一格：仍左走，转 `eBackWrite` -/

theorem eBack_step_last (k s cnt : ℕ) (h : ¬ cnt + 1 < 3 * (k + 1)) (L : List Γ) (a : Γ)
    (R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eBack, cnt, 0⟩, L, a, R⟩
      = ⟨⟨EPh.eBackWrite, 0, 0⟩,
          ((emitTM k s).move ⟨EPh.eBackWrite, 0, 0⟩ L a R Dir.left).left,
          ((emitTM k s).move ⟨EPh.eBackWrite, 0, 0⟩ L a R Dir.left).head,
          ((emitTM k s).move ⟨EPh.eBackWrite, 0, 0⟩ L a R Dir.left).right⟩ := by
  cases L with
  | nil => simp [TM.step, TM.halted, emitTM, emitδ, h, TM.move]
  | cons b L' => simp [TM.step, TM.halted, emitTM, emitδ, h, TM.move]

/-! ## 4. 段 B 主定理 -/

theorem eBackLeft_drop (k na nq' na' : ℕ) :
    (eBackLeft k na nq' na').drop (3 * (k + 1) - 1) = [some V3Sym.sep] := by
  rw [eBackLeft_eq]
  have hlen : (cellm k na ++ cellm k nq' ++ (PvsNP.TapeV3.blk k na').map some).length
      = 3 * (k + 1) - 1 := by
    simp [List.length_append, cellm_len, PvsNP.TapeV3.blk_length]
    omega
  have hn : 3 * (k + 1) - 1
      = ((cellm k na ++ cellm k nq' ++ (PvsNP.TapeV3.blk k na').map some).reverse).length := by
    rw [List.length_reverse, hlen]
  rw [List.drop_append_of_le_length (by rw [hn]), hn, List.drop_length]
  simp

/-- 入口左带的 `take`（去掉尾 `sep` 后反序回三块）。 -/
theorem eBackLeft_take_rev (k na nq' na' : ℕ) :
    ((eBackLeft k na nq' na').take (3 * (k + 1) - 1)).reverse
      = cellm k na ++ cellm k nq' ++ (PvsNP.TapeV3.blk k na').map some := by
  have hlen : (cellm k na ++ cellm k nq' ++ (PvsNP.TapeV3.blk k na').map some).length
      = 3 * (k + 1) - 1 := by
    simp [List.length_append, cellm_len, PvsNP.TapeV3.blk_length]
    omega
  have hn : 3 * (k + 1) - 1
      = ((cellm k na ++ cellm k nq' ++ (PvsNP.TapeV3.blk k na').map some).reverse).length := by
    rw [List.length_reverse, hlen]
  rw [eBackLeft_eq, List.take_append_of_le_length (by rw [hn]), hn,
    List.take_length, List.reverse_reverse]

/-- **段 B①**：`eBack` 恰 `3(k+1)` 步左走到底（`left = []`，头落首 `sep`）。 -/
theorem eBack_run (k s na nq' na' nd : ℕ) :
    (emitTM k s).run (3 * (k + 1)) (entryCfg k na nq' na' nd)
      = ⟨⟨EPh.eBackWrite, 0, 0⟩, [], some V3Sym.sep,
          cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd⟩ := by
  have hsplit : 3 * (k + 1) - 1 + 1 = 3 * (k + 1) := by omega
  have hlen : 3 * (k + 1) - 1 ≤ (eBackLeft k na nq' na').length := by
    rw [eBackLeft_length]; omega
  rw [← hsplit, TM.run_add]
  simp only [entryCfg]
  rw [eBack_run_aux k s (3 * (k + 1) - 1) 0 (eBackLeft k na nq' na') (some V3Sym.sep)
      (cellm k nd) (by omega) hlen]
  simp only [Nat.zero_add]
  obtain ⟨-, hl, hhr⟩ :=
    (emitTM k s).walkLeft_spec (3 * (k + 1) - 1)
      ⟨⟨EPh.eBack, 0, 0⟩, eBackLeft k na nq' na', some V3Sym.sep, cellm k nd⟩ hlen
  show (emitTM k s).run 1 ⟨⟨EPh.eBack, 3 * (k + 1) - 1, 0⟩,
      ((emitTM k s).walkLeft (3 * (k + 1) - 1) ⟨⟨EPh.eBack, 0, 0⟩, eBackLeft k na nq' na', some V3Sym.sep, cellm k nd⟩).left,
      ((emitTM k s).walkLeft (3 * (k + 1) - 1) ⟨⟨EPh.eBack, 0, 0⟩, eBackLeft k na nq' na', some V3Sym.sep, cellm k nd⟩).head,
      ((emitTM k s).walkLeft (3 * (k + 1) - 1) ⟨⟨EPh.eBack, 0, 0⟩, eBackLeft k na nq' na', some V3Sym.sep, cellm k nd⟩).right⟩ = _
  rw [show (emitTM k s).run 1 _ = (emitTM k s).step _ from rfl]
  rw [eBack_step_last k s (3 * (k + 1) - 1) (by omega), hl, eBackLeft_drop]
  simp only [TM.move]
  have hhr' : ((emitTM k s).walkLeft (3 * (k + 1) - 1)
        ⟨⟨EPh.eBack, 0, 0⟩, eBackLeft k na nq' na', some V3Sym.sep, cellm k nd⟩).head
      :: ((emitTM k s).walkLeft (3 * (k + 1) - 1)
        ⟨⟨EPh.eBack, 0, 0⟩, eBackLeft k na nq' na', some V3Sym.sep, cellm k nd⟩).right
      = cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd := by
    rw [hhr, eBackLeft_take_rev]
    simp only [blk_cons_cellm', List.append_assoc]
  rw [hhr']

/-- **段 B②**：`eBackWrite` 再 1 步：写 `start`、右移，进 `eFwd`。 -/
theorem eBackWrite_run (k s na nq' na' nd : ℕ) :
    (emitTM k s).run (3 * (k + 1) + 1) (entryCfg k na nq' na' nd)
      = ⟨⟨EPh.eFwd, 0, 0⟩, [some V3Sym.start],
          (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).headD none,
          (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).tail⟩ := by
  have hne : cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd ≠ [] := by
    intro h0
    have hlen : (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).length
        = 4 * (k + 1) := by
      simp [List.length_append, cellm_len]
      omega
    rw [h0] at hlen
    simp at hlen
  have hB : cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd
      = (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).headD none
        :: (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).tail :=
    (cons_headD_tail _ none hne).symm
  rw [TM.run_add, eBack_run, hB]
  show (emitTM k s).step ⟨⟨EPh.eBackWrite, 0, 0⟩, [],
      some V3Sym.sep,
      (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).headD none
        :: (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).tail⟩ = _
  simp [TM.step, TM.halted, emitTM, emitδ, TM.move]

/-- **段 B②出口带面**：`start :: 四格全串`（逐字）。 -/
theorem eBackWrite_flat (k s na nq' na' nd : ℕ) :
    flat ((emitTM k s).run (3 * (k + 1) + 1) (entryCfg k na nq' na' nd))
      = some V3Sym.start
        :: (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd) := by
  have hne : cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd ≠ [] := by
    intro h0
    have hlen : (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).length
        = 4 * (k + 1) := by
      simp [List.length_append, cellm_len]
      omega
    rw [h0] at hlen
    simp at hlen
  rw [eBackWrite_run]
  simp only [flat, List.reverse_singleton, List.singleton_append]
  rw [cons_headD_tail _ none hne]

#print axioms cellm_len
#print axioms walkLeft_fields_congr
#print axioms walkLeft_add
#print axioms eBack_run_aux
#print axioms eBack_run
#print axioms eBackWrite_run
#print axioms eBackWrite_flat

end EmitTM
end PvsNP
