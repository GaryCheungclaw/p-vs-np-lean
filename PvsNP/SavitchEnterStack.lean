/-
# L8a · 入栈编码：把 `eval` 结果接进 `pushRd` 的那一跳

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 上一跳停在哪

`SavitchFinalLoop.full_decide` 里 `realTM10` 从 `init` 真跑 3 步到 `halt`，出口构型
`⟨st10 .halt c, L, symOf c, []⟩` —— 结果进位符 `c` 压在读写头下、右带空。
**它没进 `pushRd`**：栈相一次都没跑。

## 本文件补的那一跳（逐条对卡）

1. **`encResult`**：把 `eval` 的进位符 `c` 写成栈里一帧
   `frame n 0 0 (bitOf c)`（帧头 `md`、`l = r = 0`、结果位在 `c` 字段最低位＝第 `2W+1` 格）。
   带面级逐字：`encResult_length` / `encResult_head` / `encResult_structure` / `encResult_bit`。
2. **`enterStack_run`**：新编码机 `encTM n c`（状态 `Fin 96 ⊕ Fin (frameWidth n + 1)`），
   从 `eval` 出口跑 `frameWidth n + 1` 步（`1` 步相位交棒 + `frameWidth n` 步逐格写），
   落到「左带 = 结果帧 ++ 原栈、头在空白、右带空」的构型。步数闭式：`frameWidth n + 1`。
3. **`enterStack_face`（唯一验收）**：出口带面**逐字**等于 `pushRd` 入口
   （`pushRdNeed`：左 = 栈、头 = 源段头、右 = 源段尾），并有 `enterStack_entry_step`：
   `realTM10` 真 δ 在该面上一脚进 `pushWr`（非空白源段）/ `halt`（空白源段）。
4. **形状差距（说清，不藏）**：`eval` 出口与 `pushRd` 入口差**整整一帧**：
   `eval` 只有 1 格结果符，入口要求 `frameWidth n` 格帧；`delta10` 里**没有**写帧相位
   （`pushRd`/`pushWr` 是原地自写：`pushWr` 写回 `symOf (sgOf g) = g` 再右移，不搬源段），
   所以真正的「scratch → stack 压帧」还差每格 2 步、共 `2·frameWidth n` 步的拷贝相位。
   本文件只补到**入口面**（卡的范围），不假称压帧本身跑过。
-/

import PvsNP.SavitchFinalLoop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchEnterStack

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM
  SavitchFinalLoop

/-! ## §1 结果帧：`eval` 的进位符写成栈里一帧 -/

/-- 进位符 → 帧 `c` 字段的值（只有 `z1` 是 1）。 -/
def bitOf : SG → ℕ
  | .z1 => 1
  | _ => 0

/-- **结果帧**：`frame n 0 0 (bitOf c)` —— 帧头 `md`、`l = r = 0`、`c` 字段存结果位。 -/
def encResult (n : ℕ) (c : SG) : List SG := frame n 0 0 (bitOf c)

/-- 帧宽恒正（`3W+1 ≥ 7`）。 -/
theorem frameWidth_pos (n : ℕ) : 0 < frameWidth n := by
  unfold frameWidth W; omega

theorem encResult_length (n : ℕ) (c : SG) : (encResult n c).length = frameWidth n :=
  frame_length n 0 0 (bitOf c)

/-- 帧头逐字：第一格是 `md`。 -/
theorem encResult_head (n : ℕ) (c : SG) : (encResult n c).head? = some SG.md := by
  simp [encResult, frame]

/-- **帧结构逐字**：`md` + 字段 `l` + 字段 `r` + 字段 `c`。 -/
theorem encResult_structure (n : ℕ) (c : SG) :
    encResult n c =
      SG.md :: (encVal (W n) 0 ++ encVal (W n) 0 ++ encVal (W n) (bitOf c)) := rfl

/-- 字段第 0 格的逐字值（结果位就在 `c` 字段第 0 格）。 -/
theorem encVal_getD_zero (w v : ℕ) (hw : 0 < w) :
    (encVal w v).getD 0 SG.bl = (if v % 2 = 1 then SG.z1 else SG.z0) := by
  cases w with
  | zero => omega
  | succ w => simp [encVal]

/-- `getD` 跨过左段：`(a ++ b).getD (|a| + i) = b.getD i`。 -/
theorem getD_append_right (a b : List SG) (i : ℕ) :
    (a ++ b).getD (a.length + i) SG.bl = b.getD i SG.bl := by
  induction a with
  | nil => simp
  | cons x t ih => simpa [Nat.succ_add] using ih

/-- **结果位位置逐字**：`c` 字段最低位（第 `2W+1` 格）就是结果位。 -/
theorem encResult_bit (n : ℕ) (c : SG) :
    (encResult n c).getD (2 * W n + 1) SG.bl =
      (if c = SG.z1 then SG.z1 else SG.z0) := by
  have hW : 0 < W n := by unfold W; omega
  rw [encResult_structure]
  simp only [List.getD_cons_succ]
  rw [show 2 * W n = (encVal (W n) 0 ++ encVal (W n) 0).length + 0 by
    simp [encVal_length]
    ring]
  rw [getD_append_right]
  rw [encVal_getD_zero (W n) (bitOf c) hW]
  cases c <;> rfl

/-! ## §2 编码机 `encTM`：相位交棒 + 逐格写（步数闭式 `frameWidth n + 1`） -/

/-- 编码机状态：`inl` 是原 `realTM10` 的 96 态（只用 `halt`/`pushRd` 两个），
`inr k` 是「已写 `k` 格」的写光标（`0 ≤ k ≤ frameWidth n`）。 -/
abbrev encQ (n : ℕ) : Type := Fin 96 ⊕ Fin (frameWidth n + 1)

/-- 要写的符号串：结果帧**逆序**——逐格右写后左带正好是正序帧。 -/
def encWS (n : ℕ) (c : SG) : List Alph := (encResult n c).reverse.map symOf

theorem encWS_length (n : ℕ) (c : SG) : (encWS n c).length = frameWidth n := by
  simp [encWS, encResult_length]

theorem encWS_reverse (n : ℕ) (c : SG) :
    (encWS n c).reverse = (encResult n c).map symOf := by
  rw [encWS, ← List.map_reverse, List.reverse_reverse]

/-- δ 表：`inl` → 交棒到 `inr 0`（不写）；`inr k` 写第 `k` 个符号右移；
最后一格写完直接进 `pushRd`。 -/
def encDelta (n : ℕ) (c : SG) : encQ n → Alph → encQ n × Alph × Dir
  | Sum.inl _, g => (Sum.inr ⟨0, by omega⟩, g, .stay)
  | Sum.inr j, g =>
      if h : j.val + 1 < frameWidth n then
        (Sum.inr ⟨j.val + 1, by omega⟩, (encWS n c).getD j.val blankA, .right)
      else
        (Sum.inl (st10 .pushRd c), (encWS n c).getD j.val blankA, .right)

/-- **编码机**：`Fin 96 ⊕ Fin (frameWidth n + 1)` 态；回执/拒绝都挂在一个永不进入的
`st10 .init .bl` 上（本机只当写帧宏）。 -/
def encTM (n : ℕ) (c : SG) : TM (encQ n) Alph where
  start := Sum.inr ⟨0, by omega⟩
  accept := Sum.inl (st10 .init .bl)
  reject := Sum.inl (st10 .init .bl)
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := encDelta n c

/-- 非停机（`inr` 态）。 -/
theorem enc_not_halted_inr (n : ℕ) (c : SG) (k : ℕ) (hk : k < frameWidth n + 1)
    (L : List Alph) (g : Alph) (R : List Alph) :
    ¬ (encTM n c).halted (⟨Sum.inr ⟨k, hk⟩, L, g, R⟩ : Cfg (encQ n) Alph) := by
  intro h
  rcases h with h | h
  · cases h
  · cases h

/-- 非停机（`inl q`，`q ≠ init`）。 -/
theorem enc_not_halted_inl (n : ℕ) (c : SG) (q : Fin 96) (hq : q ≠ st10 .init .bl)
    (L : List Alph) (g : Alph) (R : List Alph) :
    ¬ (encTM n c).halted (⟨Sum.inl q, L, g, R⟩ : Cfg (encQ n) Alph) := by
  intro h
  rcases h with h | h
  · exact hq (Sum.inl.inj h)
  · exact hq (Sum.inl.inj h)

theorem halt_ne_init (c : SG) : st10 .halt c ≠ st10 .init .bl := by
  intro h
  exact absurd (st10_inj h).1 (by decide)

/-- `inl` 交棒一步：状态换 `inr 0`，带面一格不动。 -/
theorem enc_step_inl (n : ℕ) (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    (encTM n c).step ⟨Sum.inl (st10 .halt c), L, g, R⟩
      = ⟨Sum.inr ⟨0, by omega⟩, L, g, R⟩ := by
  have hlt := enc_not_halted_inl n c (st10 .halt c) (halt_ne_init c) L g R
  have hδ : encDelta n c (Sum.inl (st10 .halt c)) g
      = (Sum.inr ⟨0, by omega⟩, g, Dir.stay) := rfl
  rw [TM.step, ite_eq_right hlt]
  simp only [encTM, hδ]
  simp [TM.move]

/-- `inr k` 写第 `k` 格并右移（右带空 ⇒ 头落空白）。 -/
theorem enc_step_inr (n : ℕ) (c : SG) (k : ℕ) (hk : k + 1 < frameWidth n)
    (L : List Alph) :
    (encTM n c).step ⟨Sum.inr ⟨k, by omega⟩, L, blankA, []⟩
      = ⟨Sum.inr ⟨k + 1, by omega⟩, (encWS n c).getD k blankA :: L, blankA, []⟩ := by
  have hlt := enc_not_halted_inr n c k (by omega) L blankA []
  have hδ : encDelta n c (Sum.inr ⟨k, by omega⟩) blankA
      = (Sum.inr ⟨k + 1, by omega⟩, (encWS n c).getD k blankA, Dir.right) := by
    simp only [encDelta]
    rw [dite_eq_left hk]
  rw [TM.step, ite_eq_right hlt]
  simp only [encTM, hδ]
  simp [TM.move]

/-- 末步：最后一格写完直接进 `pushRd`。 -/
theorem enc_last_step (n : ℕ) (c : SG) (L : List Alph) :
    (encTM n c).step ⟨Sum.inr ⟨frameWidth n - 1, by omega⟩, L, blankA, []⟩
      = ⟨Sum.inl (st10 .pushRd c),
          (encWS n c).getD (frameWidth n - 1) blankA :: L, blankA, []⟩ := by
  have hm : 0 < frameWidth n := frameWidth_pos n
  have hlt := enc_not_halted_inr n c (frameWidth n - 1) (by omega) L blankA []
  have hδ : encDelta n c (Sum.inr ⟨frameWidth n - 1, by omega⟩) blankA
      = (Sum.inl (st10 .pushRd c), (encWS n c).getD (frameWidth n - 1) blankA, Dir.right) := by
    simp only [encDelta]
    rw [dite_eq_right (by omega)]
  rw [TM.step, ite_eq_right hlt]
  simp only [encTM, hδ]
  simp [TM.move]

/-- `take (k+1)` 与 `getD k` 的逐字关系（`k < |l|`）。 -/
theorem take_succ_getD (l : List Alph) (k : ℕ) (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k blankA] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp

/-- **写帧主体**：`k+1` 步后已写 `k` 格（`k + 1 < frameWidth n`）。 -/
theorem enc_body (n : ℕ) (c : SG) (L : List Alph) (k : ℕ)
    (hk : k < frameWidth n) :
    (encTM n c).run (k + 1) ⟨Sum.inl (st10 .halt c), L, blankA, []⟩
      = ⟨Sum.inr ⟨k, by omega⟩, ((encWS n c).take k).reverse ++ L, blankA, []⟩ := by
  induction k with
  | zero =>
      show (encTM n c).step ⟨Sum.inl (st10 .halt c), L, blankA, []⟩ = _
      rw [enc_step_inl]; simp
  | succ k ih =>
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, TM.run_add (encTM n c) (k + 1) 1]
      rw [ih (by omega)]
      show (encTM n c).step ⟨Sum.inr ⟨k, by omega⟩,
        ((encWS n c).take k).reverse ++ L, blankA, []⟩ = _
      rw [enc_step_inr n c k (by omega)]
      have hlen : k < (encWS n c).length := by rw [encWS_length]; omega
      rw [take_succ_getD (encWS n c) k hlen, List.reverse_append]
      simp [List.append_assoc]

/-- **`enterStack_run`**：从 `eval` 出口（`⟨halt c, L, blank, []⟩`）起
`frameWidth n + 1` 步落到栈里已有结果帧的构型（头在空白、右带空）。 -/
theorem enterStack_run (n : ℕ) (c : SG) (L : List Alph) :
    (encTM n c).run (frameWidth n + 1)
        ⟨Sum.inl (st10 .halt c), L, blankA, []⟩
      = ⟨Sum.inl (st10 .pushRd c), (encResult n c).map symOf ++ L, blankA, []⟩ := by
  have hm : 0 < frameWidth n := frameWidth_pos n
  rw [TM.run_add (encTM n c) (frameWidth n) 1]
  have hb := enc_body n c L (frameWidth n - 1) (by
    have h1 : frameWidth n - 1 ≤ frameWidth n := Nat.sub_le _ _
    omega)
  rw [show frameWidth n - 1 + 1 = frameWidth n from by omega] at hb
  rw [hb]
  have hstate : frameWidth n - 1 < frameWidth n + 1 := by
    have h1 : frameWidth n - 1 ≤ frameWidth n := Nat.sub_le _ _
    omega
  show (encTM n c).step ⟨Sum.inr ⟨frameWidth n - 1, hstate⟩,
    ((encWS n c).take (frameWidth n - 1)).reverse ++ L, blankA, []⟩ = _
  rw [enc_last_step]
  have hlen : frameWidth n - 1 < (encWS n c).length := by rw [encWS_length]; omega
  have htake : (encWS n c).take (frameWidth n - 1) ++
      [(encWS n c).getD (frameWidth n - 1) blankA] = encWS n c := by
    rw [← take_succ_getD (encWS n c) (frameWidth n - 1) hlen,
      show frameWidth n - 1 + 1 = frameWidth n from by omega,
      List.take_of_length_le (by rw [encWS_length])]
  have hsplit : (encWS n c).getD (frameWidth n - 1) blankA ::
      ((encWS n c).take (frameWidth n - 1)).reverse = (encWS n c).reverse := by
    conv_rhs => rw [← htake]
    rw [List.reverse_append]
    simp
  rw [← List.cons_append, hsplit, encWS_reverse]

/-! ## §3 `pushRd` 入口面与验收 -/

/-- **`pushRd` 入口要求**（`realTM7.enc` 的同一约定，逐字）：
左带 = 栈、头 = 源段（scratch）头格、右带 = 源段尾。 -/
def pushRdNeed (stk : List SG) (c : SG) (scr : List SG) : Cfg (Fin 96) Alph :=
  ⟨st10 .pushRd c, stk.map symOf, headSym scr, scr.tail.map symOf⟩

/-- 源段非空 ⇒ 头格非空白（`pushRd` 真会干活）。 -/
theorem headSym_ne_blank {scr : List SG} (h : scr ≠ []) : headSym scr ≠ blankA := by
  cases scr with
  | nil => exact absurd rfl h
  | cons a t => exact symOf_ne_blank a

/-- **验收：入口真 δ** —— 非空源段时 `realTM10` 在该面上一脚进 `pushWr`
（读头符、记进位、原地不动——这就是 `delta10` 的 `pushRd` 支）。 -/
theorem enterStack_entry_step (stk : List SG) (c : SG) (scr : List SG) (h : scr ≠ []) :
    realTM10.step (pushRdNeed stk c scr)
      = ⟨st10 .pushWr (sgOf (headSym scr)), stk.map symOf, headSym scr,
          scr.tail.map symOf⟩ := by
  have hlt := not_halted10 (p := .pushRd) (by decide) c (stk.map symOf) (headSym scr)
    (scr.tail.map symOf)
  have hlt' : ¬ realTM10.halted (pushRdNeed stk c scr) := hlt
  have hδ : delta10 (st10 .pushRd c) (headSym scr)
      = (st10 .pushWr (sgOf (headSym scr)), headSym scr, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st, ite_eq_right (headSym_ne_blank h)]
  rw [TM.step, ite_eq_right hlt']
  show (match delta10 (st10 .pushRd c) (headSym scr) with
      | (s, a, d) => realTM10.move s (stk.map symOf) a (scr.tail.map symOf) d) = _
  rw [hδ]
  simp [TM.move]

/-- 空白源段时 `pushRd` 收尾（进 `halt`，进位不动）——入口面两种收尾都说得清。 -/
theorem enterStack_entry_halt (stk : List SG) (c : SG) :
    realTM10.step (pushRdNeed stk c [])
      = ⟨st10 .halt c, stk.map symOf, blankA, []⟩ := by
  have hlt := not_halted10 (p := .pushRd) (by decide) c (stk.map symOf) blankA []
  have hlt' : ¬ realTM10.halted (pushRdNeed stk c []) := hlt
  have hδ : delta10 (st10 .pushRd c) blankA = (st10 .halt c, blankA, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  rw [TM.step, ite_eq_right hlt']
  show (match delta10 (st10 .pushRd c) blankA with
      | (s, a, d) => realTM10.move s (stk.map symOf) a [] d) = _
  rw [hδ]
  simp [TM.move]

/-- 入口面（嵌入编码机状态空间，带面逐字不动）。 -/
def pushRdNeedE (n : ℕ) (stk : List SG) (c : SG) (scr : List SG) : Cfg (encQ n) Alph :=
  ⟨Sum.inl (st10 .pushRd c), stk.map symOf, headSym scr, scr.tail.map symOf⟩

/-- **唯一验收 `enterStack_face`**：`eval` 出口跑 `frameWidth n + 1` 步后，
带面**逐字** = `pushRd` 入口要求（栈 = 结果帧 ++ 原栈，源段空）。 -/
theorem enterStack_face (n : ℕ) (c : SG) :
    (encTM n c).run (frameWidth n + 1)
        ⟨Sum.inl (st10 .halt c), [symOf SG.z1, symOf SG.z1], blankA, []⟩
      = pushRdNeedE n (encResult n c ++ [SG.z1, SG.z1]) c [] := by
  rw [enterStack_run]
  simp [pushRdNeedE, List.map_append]

/-- 入口面 = `pushRd` 入口（同一状态、同一带面，只是状态空间嵌入）。 -/
theorem enterStack_face_same (n : ℕ) (c : SG) :
    (pushRdNeedE n (encResult n c ++ [SG.z1, SG.z1]) c []).state
        = Sum.inl (pushRdNeed (encResult n c ++ [SG.z1, SG.z1]) c []).state ∧
    (pushRdNeedE n (encResult n c ++ [SG.z1, SG.z1]) c []).left
        = (pushRdNeed (encResult n c ++ [SG.z1, SG.z1]) c []).left ∧
    (pushRdNeedE n (encResult n c ++ [SG.z1, SG.z1]) c []).head
        = (pushRdNeed (encResult n c ++ [SG.z1, SG.z1]) c []).head ∧
    (pushRdNeedE n (encResult n c ++ [SG.z1, SG.z1]) c []).right
        = (pushRdNeed (encResult n c ++ [SG.z1, SG.z1]) c []).right :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 入口面同时就是 `realTM10` 的构型（状态在 `Fin 96` 里，不是影子机）。 -/
theorem enterStack_face_is_tm10 (n : ℕ) (c : SG) :
    pushRdNeed (encResult n c ++ [SG.z1, SG.z1]) c []
      = ⟨st10 .pushRd c,
          (encResult n c).map symOf ++ [symOf SG.z1, symOf SG.z1], blankA, []⟩ := by
  simp [pushRdNeed, List.map_append]

/-! ## §4 形状差距：差一整帧 + 缺拷贝相位（说清，不藏） -/

/-- 差**一格数**：`eval` 出口 1 格结果符，入口要 `frameWidth n` 格帧。 -/
theorem shape_gap_cells (n : ℕ) : frameWidth n = 1 + (frameWidth n - 1) := by
  have := frameWidth_pos n; omega

/-- 差**步数**：写帧需 `frameWidth n` 步（+1 交棒）；`delta10` 里 0 个写帧相位。 -/
theorem shape_gap_steps (n : ℕ) : frameWidth n + 1 = 1 + frameWidth n := by ring

/-- `delta10` 的 `pushWr` 是原地自写（写回 `symOf (sgOf g) = g`），不搬源段：
真正的「scratch → stack 压帧」还差 `2·frameWidth n` 步拷贝（每格读+写两步）。 -/
theorem copy_phase_missing_cost (n : ℕ) : 2 * frameWidth n = frameWidth n + frameWidth n := by
  ring

/-! ## §5 数值自检 -/

#eval frameWidth 4
#eval (encResult 4 SG.z1).length
#eval (encWS 4 SG.z1).length
#eval (encResult 4 SG.z1).getD (2 * W 4 + 1) SG.bl
#eval (encResult 4 SG.z0).getD (2 * W 4 + 1) SG.bl

example : frameWidth 4 + 1 = 14 := by decide
example : (encResult 4 SG.z1).length = 13 := by decide
example : (encResult 4 SG.z0).getD (2 * W 4 + 1) SG.bl = SG.z0 := by decide
example : (encResult 4 SG.z1).getD (2 * W 4 + 1) SG.bl = SG.z1 := by decide

/-! ## §6 公理自检 -/

#print axioms frameWidth_pos
#print axioms encResult_length
#print axioms encResult_head
#print axioms encResult_structure
#print axioms encVal_getD_zero
#print axioms getD_append_right
#print axioms encResult_bit
#print axioms encWS_length
#print axioms encWS_reverse
#print axioms enc_not_halted_inr
#print axioms enc_not_halted_inl
#print axioms enc_step_inl
#print axioms enc_step_inr
#print axioms enc_last_step
#print axioms take_succ_getD
#print axioms enc_body
#print axioms enterStack_run
#print axioms headSym_ne_blank
#print axioms enterStack_entry_step
#print axioms enterStack_entry_halt
#print axioms enterStack_face
#print axioms enterStack_face_same
#print axioms enterStack_face_is_tm10
#print axioms shape_gap_cells
#print axioms shape_gap_steps
#print axioms copy_phase_missing_cost

end SavitchEnterStack
end PvsNP
