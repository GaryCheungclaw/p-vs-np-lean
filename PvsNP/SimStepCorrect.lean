import PvsNP.SimStep

/-!
# L5d · 表驱动模拟机 ③：`simStep` 对真 `TM` 一步的语义桥

交接卡：`CARD_L5d_语义桥.md`。本文件把 `PvsNP/SimStep.lean` 的表驱动执行器接到
`PvsNP/TuringMachine.lean` 的真单带机语义上：给出固定编号的编码 `encTM` / `encCfg`，
并证明

* `simStep_encodes`：`simStep (encTM M) (encCfg c) = some (encCfg (M.step c))`；
* `simStep_encodes_halted`：停机态查表落空（`simStep = none`）；
* `simRun_encodes`：`t` 步的版本。

## 0. 真 `TM` 的字段（已 grep 核实，`PvsNP/TuringMachine.lean:33`）

```lean
structure TM (Q Γ : Type) where
  start : Q
  accept : Q
  reject : Q
  blank : Γ
  inp : Bool → Γ
  δ : Q → Γ → Q × Γ × Dir
```
`Cfg` 是拉链：`state : Q`、`left : List Γ`（**近→远**）、`head : Γ`、`right : List Γ`（近→远）。
`M.step c` 在 `halted c` 时是恒等，否则 `M.move s c.left a c.right d`，其中 `(s, a, d) = δ c.state c.head`。

## 1. 编码方案（全部固定枚举，不用 `Classical.choice` 现场挑顺序）

* 状态 / 符号编号：`encState q := (Fintype.equivFin Q q).val`、`encSym a := (Fintype.equivFin Γ a).val`
  —— 同一个 `Equiv` 既用于编码又用于解码（`decState`），因此两者互逆、可证单射；
* 表项：对每个**非停机**状态 `q` 与每个符号 `a` 列一条
  `(encState q, encSym a, encState s', encSym a', dirCode d)`，其中 `(s', a', d) = δ q a`；
* 方向码与 `SimStep.stepWith` 一致：`left ↦ 0`、`right ↦ 2`、`stay ↦ 1`；
* 配置编码：`encCfg c = ⟨c.left.reverse.map encSym ++ encSym c.head :: c.right.map encSym,
  c.left.length, encState c.state, false⟩`（左带反转成「远→近」放在左边，读头下标 = 左带长）。

## 2. `hwf` 到底要求什么（`Safe M c`）

`SimStep.SimCfg` 是「单向右无限」的带，读头在 0 位左移只会置 `bump` 而不再造格；
而真 `TM` 的拉链在左带为空时左移会**插入一格 blank**。两者在这一支上语义真的不同，
所以本卡不硬凑前提，而是显式要求（并在 §7 给出停机侧对照）：

```
Safe M c := ¬ M.halted c
          ∧ (δ c.state c.head).2.2 = left  → c.left ≠ []     -- 不在左墙左移
          ∧ (δ c.state c.head).2.2 = right → c.right ≠ []    -- 不在右端右移
```

右端那条的实质是「不跨过编码显式写出的最后一格」：`SimCfg` 越界读按 0 补、写才扩带，
而真 `TM` 会显式保留一格 blank，列表形状因此差一格；要求 `c.right ≠ []` 后两边逐字对上。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace SimStepCorrect

open PvsNP.TableLookup
open PvsNP.SimStep

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ]

noncomputable section

/-! ## 1. 固定编号：编码 / 解码 / 方向码 -/

/-- 状态编号：`Fintype.equivFin` 给出的固定枚举（同一个 `Equiv` 也用于解码）。 -/
def encState (q : Q) : ℕ := (Fintype.equivFin Q q).val

/-- 符号编号：同上的固定枚举。 -/
def encSym (a : Γ) : ℕ := (Fintype.equivFin Γ a).val

/-- 状态解码：编号在范围内就反查，越界回落到起始状态（只为给出 `ℕ → Q` 的完整函数）。 -/
def decState (M : TM Q Γ) (n : ℕ) : Q :=
  if h : n < Fintype.card Q then (Fintype.equivFin Q).symm ⟨n, h⟩ else M.start

/-- 方向码：与 `SimStep.stepWith` 的约定一致（`0` 左、`2` 右、其它原地）。 -/
def dirCode : Dir → ℕ
  | .left => 0
  | .right => 2
  | .stay => 1

theorem encState_injective : Function.Injective (encState (Q := Q)) := by
  intro a b h
  apply (Fintype.equivFin Q).injective
  exact Fin.ext h

theorem encSym_injective : Function.Injective (encSym (Γ := Γ)) := by
  intro a b h
  apply (Fintype.equivFin Γ).injective
  exact Fin.ext h

/-- 解码与编码互逆：编号方案自洽。 -/
theorem decState_encState (M : TM Q Γ) (q : Q) : decState M (encState q) = q := by
  unfold decState encState
  split
  · exact (Fintype.equivFin Q).symm_apply_apply q
  · exact absurd (Fintype.equivFin Q q).isLt ‹¬ _ < Fintype.card Q›

/-! ## 2. 转移表编码 -/

/-- 一条表项：键 `(状态, 符号)`、目标 `(状态, 符号, 方向码)`，与 `TableLookup.TableEntry` 同型。 -/
def entry (M : TM Q Γ) (q : Q) (a : Γ) : TableEntry :=
  (encState q, encSym a, encState (M.δ q a).1, encSym (M.δ q a).2.1, dirCode (M.δ q a).2.2)

/-- 所有 `(状态, 符号)` 对的固定枚举。 -/
def allPairs : List (Q × Γ) := (Finset.univ : Finset (Q × Γ)).toList

/-- 只留下**非停机**状态的那些对（停机态没有转移，查表应落空）。 -/
def livePairs (M : TM Q Γ) : List (Q × Γ) :=
  allPairs.filter (fun p => decide (p.1 ≠ M.accept ∧ p.1 ≠ M.reject))

/-- **转移表**：逐条列出非停机态的 `(q, a, δ q a)`。 -/
def encTM (M : TM Q Γ) : List TableEntry :=
  (livePairs M).map (fun p => entry M p.1 p.2)

/-- 表项的目标就是 `δ` 的三段输出编码。 -/
theorem target_entry (M : TM Q Γ) (q : Q) (a : Γ) :
    target (entry M q a) =
      (encState (M.δ q a).1, encSym (M.δ q a).2.1, dirCode (M.δ q a).2.2) := rfl

theorem entry_key_inj {M : TM Q Γ} {p p' : Q × Γ}
    (h1 : (entry M p.1 p.2).1 = (entry M p'.1 p'.2).1)
    (h2 : (entry M p.1 p.2).2.1 = (entry M p'.1 p'.2).2.1) : p = p' := by
  have hq : p.1 = p'.1 := encState_injective h1
  have ha : p.2 = p'.2 := encSym_injective h2
  exact Prod.ext hq ha

/-- 枚举本身无重复，`entry` 在键上单射 ⇒ 表内无重复键。 -/
theorem noDupKeys_map_entry (M : TM Q Γ) {l : List (Q × Γ)} (hl : l.Nodup) :
    NoDupKeys (l.map (fun p => entry M p.1 p.2)) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p rest ih =>
    rw [List.map_cons, noDupKeys_cons]
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hl
    refine ⟨?_, ih hnd⟩
    intro e he hkey
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp he
    have hp_eq : p = p' := entry_key_inj hkey.1 hkey.2
    exact hnot (by rw [hp_eq]; exact hp')

theorem livePairs_nodup (M : TM Q Γ) : (livePairs M).Nodup := by
  unfold livePairs allPairs
  exact (Finset.nodup_toList (Finset.univ : Finset (Q × Γ))).filter _

/-- **表内无重复键**（`lookup_det` 的前提）。 -/
theorem noDupKeys_encTM (M : TM Q Γ) : NoDupKeys (encTM M) := by
  unfold encTM
  exact noDupKeys_map_entry M (livePairs_nodup M)

/-- 非停机态的每个 `(q, a)` 都在表里。 -/
theorem entry_mem (M : TM Q Γ) {q : Q} {a : Γ}
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject) : entry M q a ∈ encTM M := by
  unfold encTM livePairs allPairs
  rw [List.mem_map]
  refine ⟨(q, a), ?_, rfl⟩
  rw [List.mem_filter]
  refine ⟨Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  simp [hacc, hrej]

/-! ## 3. 查表命中：唯一性与结果 -/

/-- **查表给出 `δ` 的编码**：非停机态查到的就是它那条表项的目标（与表项顺序无关）。 -/
theorem lookup_encTM (M : TM Q Γ) (c : Cfg Q Γ)
    (hacc : c.state ≠ M.accept) (hrej : c.state ≠ M.reject) :
    lookup (encTM M) (encState c.state) (encSym c.head) =
      some (target (entry M c.state c.head)) := by
  have hnd := noDupKeys_encTM M
  have he := entry_mem M (a := c.head) hacc hrej
  have hm : hit (entry M c.state c.head) (encState c.state) (encSym c.head) := ⟨rfl, rfl⟩
  have his : (lookup (encTM M) (encState c.state) (encSym c.head)).isSome :=
    (lookup_isSome_iff _ _ _).mpr ⟨_, he, hm⟩
  cases hl : lookup (encTM M) (encState c.state) (encSym c.head) with
  | none => rw [hl] at his; exact absurd his (by simp)
  | some r =>
    have htr : target (entry M c.state c.head) = r :=
      lookup_det_result hnd hl _ he hm
    rw [← htr]

/-! ## 4. 列表代数：读中点、写中点 -/

/-- 拼接列表的「中间那一格」：下标 `l₁.length` 处正是 `x`。 -/
theorem getD_mid (l₁ : List ℕ) (x d : ℕ) (l₂ : List ℕ) :
    (l₁ ++ x :: l₂).getD l₁.length d = x := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact ih

/-- `writeAt` 的方程（`SimStep.writeAt` 的四个分支，显式列出便于 `simp`）。 -/
theorem writeAt_nil_zero (v : ℕ) : writeAt ([] : List ℕ) 0 v = [v] := rfl

theorem writeAt_nil_succ (n v : ℕ) :
    writeAt ([] : List ℕ) (n + 1) v = 0 :: writeAt [] n v := rfl

theorem writeAt_cons_zero (a : ℕ) (l : List ℕ) (v : ℕ) :
    writeAt (a :: l) 0 v = v :: l := rfl

theorem writeAt_cons_succ (a : ℕ) (l : List ℕ) (n v : ℕ) :
    writeAt (a :: l) (n + 1) v = a :: writeAt l n v := rfl

/-- **写中点**：在 `l₁.length` 处写入 `v`，只替换中间那一格。 -/
theorem writeAt_mid (l₁ : List ℕ) (x v : ℕ) (l₂ : List ℕ) :
    writeAt (l₁ ++ x :: l₂) l₁.length v = l₁ ++ v :: l₂ := by
  induction l₁ with
  | nil => simp [writeAt_cons_zero]
  | cons a l ih =>
    simp only [List.cons_append, List.length_cons, writeAt_cons_succ, ih, List.cons_append]

/-! ## 5. 配置编码 -/

/-- 配置编码：左带反转成「远→近」，读头下标 = 左带长度，`bump` 为假。 -/
def encCfg (c : Cfg Q Γ) : SimCfg :=
  { tape := c.left.reverse.map encSym ++ encSym c.head :: c.right.map encSym
    head := c.left.length
    st := encState c.state
    bump := false }

/-- 编码后读头一定在带内，读到的就是编码后的 `head` 符号。 -/
theorem readSym_encCfg (c : Cfg Q Γ) : readSym (encCfg c) = encSym c.head := by
  simp [SimStep.readSym, encCfg, getD_mid]

/-- 编码配置的带片段（供后续重写用）。 -/
theorem encCfg_tape (c : Cfg Q Γ) :
    (encCfg c).tape = c.left.reverse.map encSym ++ encSym c.head :: c.right.map encSym := rfl

theorem encCfg_head (c : Cfg Q Γ) : (encCfg c).head = c.left.length := rfl

theorem encCfg_st (c : Cfg Q Γ) : (encCfg c).st = encState c.state := rfl

theorem encCfg_bump (c : Cfg Q Γ) : (encCfg c).bump = false := rfl

/-! ## 6. 一步的桥：`stepWith` 对 `M.move` -/

/-- `TM.move` 的五个分支（`rfl`，显式列出）。 -/
theorem move_stay (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    M.move s l a r .stay = ⟨s, l, a, r⟩ := rfl

theorem move_left_cons (M : TM Q Γ) (s : Q) (b : Γ) (l' : List Γ) (a : Γ) (r : List Γ) :
    M.move s (b :: l') a r .left = ⟨s, l', b, a :: r⟩ := rfl

theorem move_left_nil (M : TM Q Γ) (s : Q) (a : Γ) (r : List Γ) :
    M.move s [] a r .left = ⟨s, [], M.blank, a :: r⟩ := rfl

theorem move_right_cons (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (b : Γ) (r' : List Γ) :
    M.move s l a (b :: r') .right = ⟨s, a :: l, b, r'⟩ := rfl

theorem move_right_nil (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) :
    M.move s l a [] .right = ⟨s, a :: l, M.blank, []⟩ := rfl

/-- `stepWith` 在方向码 `0`（左）上的显式形状。 -/
theorem stepWith_left_zero (c : SimCfg) (st' sym' : ℕ) :
    stepWith c st' sym' 0 =
      { tape := writeAt c.tape c.head sym', head := c.head - 1, st := st',
        bump := c.bump || (c.head == 0) } := by
  simp [SimStep.stepWith]

/-- `stepWith` 在方向码 `2`（右）上的显式形状。 -/
theorem stepWith_right_two (c : SimCfg) (st' sym' : ℕ) :
    stepWith c st' sym' 2 =
      { tape := writeAt c.tape c.head sym', head := c.head + 1, st := st',
        bump := c.bump } := by
  simp [SimStep.stepWith]

/-- `stepWith` 在方向码 `1`（停）上的显式形状。 -/
theorem stepWith_stay_one (c : SimCfg) (st' sym' : ℕ) :
    stepWith c st' sym' 1 =
      { tape := writeAt c.tape c.head sym', head := c.head, st := st',
        bump := c.bump } := by
  simp [SimStep.stepWith]

/-- 在 `A ++ eb :: x :: rest` 的第 `A.length + 1` 位写入 `v`（左移后用）。 -/
theorem writeAt_shift_one (A : List ℕ) (eb x v : ℕ) (rest : List ℕ) :
    writeAt (A ++ eb :: x :: rest) (A.length + 1) v = A ++ eb :: v :: rest := by
  induction A with
  | nil => simp [writeAt_cons_succ, writeAt_cons_zero]
  | cons a A ih =>
    simp only [List.cons_append, List.length_cons, writeAt_cons_succ]
    rw [ih]

/-- **单步桥（核心）**：`stepWith` 在编码配置上执行 `M.move`，前提是不撞两侧的墙。 -/
theorem stepWith_encCfg (M : TM Q Γ) (c : Cfg Q Γ) (st' : Q) (a' : Γ) (d : Dir)
    (hl : d = Dir.left → c.left ≠ []) (hr : d = Dir.right → c.right ≠ []) :
    stepWith (encCfg c) (encState st') (encSym a') (dirCode d) =
      encCfg (M.move st' c.left a' c.right d) := by
  obtain ⟨q, l, hd, r⟩ := c
  cases d with
  | stay =>
    rw [move_stay]
    simp only [dirCode, stepWith_stay_one, encCfg]
    rw [SimCfg.mk.injEq]
    refine ⟨?_, rfl, rfl, rfl⟩
    simpa using writeAt_mid (List.map encSym l.reverse) (encSym hd) (encSym a')
      (List.map encSym r)
  | left =>
    cases l with
    | nil => exact absurd rfl (hl rfl)
    | cons b l' =>
      rw [move_left_cons]
      simp only [dirCode, stepWith_left_zero, encCfg]
      rw [SimCfg.mk.injEq]
      refine ⟨?_, ?_, rfl, ?_⟩
      · simpa using writeAt_shift_one (List.map encSym l'.reverse) (encSym b) (encSym hd)
          (encSym a') (List.map encSym r)
      · simp
      · simp
  | right =>
    cases r with
    | nil => exact absurd rfl (hr rfl)
    | cons b r' =>
      rw [move_right_cons]
      simp only [dirCode, stepWith_right_two, encCfg]
      rw [SimCfg.mk.injEq]
      refine ⟨?_, rfl, rfl, rfl⟩
      simpa using writeAt_mid (List.map encSym l.reverse) (encSym hd) (encSym a')
        (List.map encSym (b :: r'))

/-! ## 7. 主定理 -/

/-- 单步安全前提：不停机，且本步不撞左墙 / 不在右端右移（见文件头 §2 的说明）。 -/
def Safe (M : TM Q Γ) (c : Cfg Q Γ) : Prop :=
  ¬ M.halted c ∧
    ((M.δ c.state c.head).2.2 = Dir.left → c.left ≠ []) ∧
    ((M.δ c.state c.head).2.2 = Dir.right → c.right ≠ [])

/-- `M.step` 在未停机时就是按 `δ` 落一步。 -/
theorem step_eq_move (M : TM Q Γ) (c : Cfg Q Γ) (h : ¬ M.halted c) :
    M.step c =
      M.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
        (M.δ c.state c.head).2.2 := by
  simp [PvsNP.TM.step, h]

/-- **主定理**：`simStep` 在编码上就是真 `TM` 的一步。 -/
theorem simStep_encodes (M : TM Q Γ) (c : Cfg Q Γ) (hwf : Safe M c) :
    simStep (encTM M) (encCfg c) = some (encCfg (M.step c)) := by
  obtain ⟨hnot, hlft, hrgt⟩ := hwf
  have hacc : c.state ≠ M.accept := fun h => hnot (Or.inl h)
  have hrej : c.state ≠ M.reject := fun h => hnot (Or.inr h)
  have hlook := lookup_encTM M c hacc hrej
  have hstep := step_eq_move M c hnot
  unfold SimStep.simStep
  rw [readSym_encCfg, encCfg_st, hlook, Option.map_some]
  exact (congrArg some (stepWith_encCfg M c _ _ _ hlft hrgt)).trans
    (congrArg some (congrArg encCfg hstep.symm))

/-- **停机侧对照**：停机态没有表项，`simStep` 落空。 -/
theorem simStep_encodes_halted (M : TM Q Γ) (c : Cfg Q Γ) (h : M.halted c) :
    simStep (encTM M) (encCfg c) = none := by
  rw [simStep_none_iff, readSym_encCfg, lookup_none_iff]
  intro e he hhit
  unfold encTM at he
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp he
  subst hpe
  have hl : p.1 ≠ M.accept ∧ p.1 ≠ M.reject := by
    unfold livePairs allPairs at hp
    rw [List.mem_filter] at hp
    exact of_decide_eq_true hp.2
  have hq : p.1 = c.state := encState_injective hhit.1
  rcases h with hc | hc
  · exact hl.1 (by rw [hq, hc])
  · exact hl.2 (by rw [hq, hc])

/-! ## 8. 推论：`t` 步 -/

/-- **多步桥**：只要沿途每一步都 `Safe`，`simRun` `t` 步等于真 `TM` `t` 步的编码。 -/
theorem simRun_encodes (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ)
    (hwf : ∀ i < t, Safe M (M.run i c)) :
    simRun (encTM M) t (encCfg c) = some (encCfg (M.run t c)) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have h0 : Safe M c := hwf 0 (Nat.zero_lt_succ t)
    rw [SimStep.simRun_succ, simStep_encodes M c h0, Option.bind_some]
    rw [ih (M.step c) (fun i hi => hwf (i + 1) (Nat.succ_lt_succ hi))]
    rfl

/-! ## 9. 小检：编码 / 解码互逆 -/

example (M : TM Q Γ) (q : Q) : decState M (encState q) = q := decState_encState M q

end

end SimStepCorrect
end PvsNP

#print axioms PvsNP.SimStepCorrect.encState_injective
#print axioms PvsNP.SimStepCorrect.decState_encState
#print axioms PvsNP.SimStepCorrect.noDupKeys_encTM
#print axioms PvsNP.SimStepCorrect.lookup_encTM
#print axioms PvsNP.SimStepCorrect.stepWith_encCfg
#print axioms PvsNP.SimStepCorrect.simStep_encodes
#print axioms PvsNP.SimStepCorrect.simStep_encodes_halted
#print axioms PvsNP.SimStepCorrect.simRun_encodes
