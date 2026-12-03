/-
# L15af · 5 位块那条线的**带长前提**（BandOK）+ 任意带长整圈/多圈

本卡只补 `CapstoneW5`（5 位块，机器复用 `realTM18b`，圈起点 `startKw 5 k`）那条线上
一直缺的一件事：**写回前提 `BandOK` 的带长从哪来、对哪些带长成立**。

## 0. 为什么 5 位线不能直接复用 4 位线的 `sW`
* `sW`（`BandAnyWidth.sW`）的类型是 `Cfg Q24 Alph`——那是 4 位/24 状态那条线；5 位线的
  配置是 `Cfg Q18 Alph`（`startKw` / `realTM18b`）。**类型就不同**。
* 就算按带面内容比：`sW w` 的带面 = `blankA :: rightW w`，`rightW` 是从真机 `C 0` 的
  **17 格带面**截/补出来的（4 位块住在偏移 `6`）。5 位块的字段是 `scratchW 5 k`（住在偏移 `1`），
  真机那条 17 格带子在 5 位线上根本不存在。`sW_field_ne_scratch` 给出具体反例。
* 而且 5 位块的**自带带面只有 6 格**（`blankA :: scratchW 5 k`），`6 < 11`，`BandOK` 的
  第一条就过不去（`raw_tape_w5_not_ok`）。所以 5 位线必须有**自己的构造函数** `padW5`：
  在字段后面补 `0`（不是空白），带长参数化为 `W`。

## 1. 这张卡的内容
* §1 `padW5`：5 位线自己的构造函数。
* §2 `BandOK18`（Q18 层，与 `SavitchBandPrecondition.BandOK` 同款三条）+ `padW5` 满足它
  （任意 `11 ≤ W`；实测带长 `18 / 20 / 40`）。
* §3 带子局部性：头只在带面前 `N` 格内活动时，前缀相同的两条带子跑出的状态/头/前缀一致
  （`step_agree` / `run_agree`）——这就是「带长无关」的真正来源。
* §4 `lap_any_width_w5` / `lap_chain_any_width_w5`：任意带长 `11 ≤ W`，一圈后 `127`/`some 1`，
  `k ≤ 30` 圈后 `127`/`some k`。
* §5 `#eval` 实测 `W = 18 / 20 / 40` 一圈，全 `true`；`18 ≠ 20`。

零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.CapstoneW5
import PvsNP.BandAnyWidth
import PvsNP.BandPrecondition

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace BandW5

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW SavitchParamWidth
  SavitchRewind SavitchLapGeneral SavitchWField CapstoneW5

/-- 带面（本文件统一写 `tp`，避免和仓库里其它同名 `tp` 混淆）。 -/
abbrev tp (c : Cfg Q18 Alph) : List Alph := SavitchCombined.tapeOf c

theorem tp_eq (c : Cfg Q18 Alph) : tp c = c.left.reverse ++ c.head :: c.right := rfl

theorem tp_mk (s : Q18) (l r : List Alph) (a : Alph) :
    tp (⟨s, l, a, r⟩ : Cfg Q18 Alph) = l.reverse ++ a :: r := rfl


/-! ## §1 5 位线自己的构造函数 `padW5` -/

/-- **5 位块的带长参数化圈起点**：状态 `127`、头在左端空白、右带 = 5 位字段 `scratchW 5 k`
    后面补 `W - 6` 个 `0`（**不是空白**——走廊 `1..10` 要靠它们非空白）。
    带长恰为 `W`（`6 ≤ W`）。`W = 6` 时就是 `startKw 5 k` 的带（无补）。 -/
def padW5 (W k : ℕ) : Cfg Q18 Alph :=
  ⟨z127, [], blankA, scratchW 5 k ++ List.replicate (W - 6) (0 : Alph)⟩

theorem tapeOf_padW5 (W k : ℕ) :
    tp (padW5 W k) = blankA :: (scratchW 5 k ++ List.replicate (W - 6) (0 : Alph)) := rfl

/-- `padW5` 的带长恰为 `W`。 -/
theorem padW5_len (W k : ℕ) (hW : 6 ≤ W) : (tp (padW5 W k)).length = W := by
  rw [tapeOf_padW5, List.length_cons, List.length_append, scratchW_len, List.length_replicate]
  omega

/-- 5 位块**自带**的那条带（`startKw 5 k`，无补）只有 `6` 格。 -/
theorem scratchW_tape_len (k : ℕ) : (tp (startKw 5 k)).length = 6 := by
  rw [tp_eq]
  simp [startKw, scratchW_len]

/-! ## §2 Q18 层的 `BandOK`（与 `SavitchBandPrecondition.BandOK` 同款三条） -/

/-- Q18 层带面（绝对顺序）。和 `SavitchSimRel24.band24` 逐字同一定义，只是类型不同。 -/
def bandOf18 (c : Cfg Q18 Alph) : List Alph := c.left.reverse ++ c.head :: c.right

/-- 带面偏移 `i` 的格；越界按空白算。 -/
def cellAt18 (b : List Alph) (i : ℕ) : Alph := (b[i]?).getD blankA

/-- Q18 层带长。 -/
def bandWidth18 (c : Cfg Q18 Alph) : ℕ := (bandOf18 c).length

/-- Q18 层回扫走廊：偏移 `1..10` 全非空白。 -/
def corridorOK18 (c : Cfg Q18 Alph) : Bool :=
  (List.range 10).all (fun i => decide (cellAt18 (bandOf18 c) (1 + i) ≠ blankA))

/-- **Q18 层 `BandOK`**：与 `SavitchBandPrecondition.BandOK` 三条逐字相同
    （带长 `≥ 11`、偏移 `0` 空白、走廊 `1..10` 非空白），只是配置类型是 `Q18`。 -/
def BandOK18 (c : Cfg Q18 Alph) : Prop :=
  11 ≤ bandWidth18 c ∧ cellAt18 (bandOf18 c) 0 = blankA ∧ corridorOK18 c = true

instance (c : Cfg Q18 Alph) : Decidable (BandOK18 c) := by
  unfold BandOK18 bandWidth18 bandOf18 corridorOK18 cellAt18
  infer_instance

theorem bandOf18_eq_tapeOf (c : Cfg Q18 Alph) : bandOf18 c = tp c := rfl

theorem bandWidth18_eq (c : Cfg Q18 Alph) : bandWidth18 c = (tp c).length := rfl

/-- `padW5` 的带长：任意 `W ≥ 11`，恰为 `W`。 -/
theorem bandWidth18_padW5 (W k : ℕ) (hW : 11 ≤ W) : bandWidth18 (padW5 W k) = W := by
  rw [bandWidth18_eq, padW5_len W k (by omega)]

/-- 自带带面（`startKw w k`）的带长 = `w + 1`。 -/
theorem bandWidth18_startKw (w k : ℕ) : bandWidth18 (startKw w k) = w + 1 := by
  rw [bandWidth18_eq, tp_eq]
  simp [startKw, scratchW_len]

/-- **自带带面过不了 `BandOK`**：`6 < 11`。（这就是为什么必须补到 `11` 格以上。） -/
theorem raw_tape_w5_not_ok (k : ℕ) : ¬ BandOK18 (startKw 5 k) := by
  intro h
  have hw : bandWidth18 (startKw 5 k) = 6 := by
    rw [bandWidth18_startKw]
  have h1 : 11 ≤ bandWidth18 (startKw 5 k) := h.1
  rw [hw] at h1
  omega

/-- `padW5` 的偏移 `0` 是头格，空白。 -/
theorem cellAt18_padW5_zero (W k : ℕ) : cellAt18 (bandOf18 (padW5 W k)) 0 = blankA := by
  simp [cellAt18, bandOf18, padW5]

/-- `padW5` 的偏移 `1+i` 落在「字段 ++ 零补」上。 -/
theorem cellAt18_padW5_succ (W k i : ℕ) :
    cellAt18 (bandOf18 (padW5 W k)) (1 + i)
      = (scratchW 5 k ++ List.replicate (W - 6) (0 : Alph))[i]?.getD blankA := by
  rw [show 1 + i = i + 1 from by omega]
  simp [cellAt18, bandOf18, padW5, List.getElem?_cons_succ]

/-- 字段格的符号 ≠ 空白。 -/
theorem scratchW_getElem? (w k i : ℕ) :
    (scratchW w k)[i]? = Option.map symOf ((wField w k)[i]?) := by
  unfold scratchW
  rw [List.getElem?_map]

theorem scratchW_cell_ne_blank (k i : ℕ) (hi : i < 5) :
    (scratchW 5 k)[i]?.getD blankA ≠ blankA := by
  rw [scratchW_getElem?]
  have hlen : i < (wField 5 k).length := by rw [wField_len]; exact hi
  rw [List.getElem?_eq_getElem hlen]
  simp [symOf_ne_blank]

/-- `padW5` 的走廊 `1..10` 非空白：`1..5` 是字段符号，`6..10` 是零补。 -/
theorem corridorOK18_padW5 (W k : ℕ) (hW : 11 ≤ W) : corridorOK18 (padW5 W k) = true := by
  unfold corridorOK18
  refine List.all_eq_true.mpr (fun i hi => ?_)
  have hi10 : i < 10 := List.mem_range.mp hi
  rw [decide_eq_true_iff, cellAt18_padW5_succ]
  by_cases h5 : i < 5
  · rw [List.getElem?_append_left (by rw [scratchW_len]; exact h5)]
    exact scratchW_cell_ne_blank k i h5
  · rw [List.getElem?_append_right (by rw [scratchW_len]; omega)]
    have h5len : (scratchW 5 k).length = 5 := scratchW_len 5 k
    simp only [h5len]
    have hidx : (List.replicate (W - 6) (0 : Alph))[i - 5]? = some 0 := by
      rw [List.getElem?_replicate, if_pos (by omega : i - 5 < W - 6)]
    rw [hidx]
    decide

/-- **`band_ok_all_widths_w5`（卡面 2）**：任意带长 `11 ≤ W`，`padW5 W k` 满足 `BandOK18`。
    复用关系：三条判据与 L15w 的 `sW_band_ok` 同款；`sW` 那条的走廊来自真机 `C 0` 的 17 格带面，
    这里的走廊来自「字段符号非空白 + 零补非空白」。 -/
theorem band_ok_all_widths_w5 (W k : ℕ) (hW : 11 ≤ W) : BandOK18 (padW5 W k) :=
  ⟨by rw [bandWidth18_padW5 W k hW]; exact hW,
   cellAt18_padW5_zero W k,
   corridorOK18_padW5 W k hW⟩

/-- **`bandOK_w5`（卡面 1）**：5 位块那条带在实测带长上满足 `BandOK`，带长给出具体数
    （`18 / 20 / 40`），并记一个具体不等 `18 ≠ 20`。 -/
theorem bandOK_w5 (k : ℕ) :
    BandOK18 (padW5 18 k) ∧ bandWidth18 (padW5 18 k) = 18
      ∧ BandOK18 (padW5 20 k) ∧ bandWidth18 (padW5 20 k) = 20
      ∧ BandOK18 (padW5 40 k) ∧ bandWidth18 (padW5 40 k) = 40
      ∧ (18 : ℕ) ≠ 20 :=
  ⟨band_ok_all_widths_w5 18 k (by norm_num), bandWidth18_padW5 18 k (by norm_num),
   band_ok_all_widths_w5 20 k (by norm_num), bandWidth18_padW5 20 k (by norm_num),
   band_ok_all_widths_w5 40 k (by norm_num), bandWidth18_padW5 40 k (by norm_num),
   by norm_num⟩

/-- **5 位线复用不了 `sW` 的具体证据**：`sW 11` 头后 5 格是 `z0,z0,z0,z0,z0`
    （4 位线真机带面的偏移 `1..5`），不等于 5 位线跑完一圈后的字段 `scratchW 5 1`
    （`z0,z0,z0,z0,z1`）。类型也不同：`sW : Cfg Q24 Alph`，这里是 `Cfg Q18 Alph`。 -/
theorem sW_field_ne_scratch :
    ((SavitchBandPrecondition.bandOf (BandAnyWidth.sW 11)).drop 1).take 5 ≠ scratchW 5 1 := by
  decide

/-! ## §3 带子局部性：前缀相同 + 头不出窗 ⇒ 一步/多步一致 -/

/-- 头格就在带面偏移 `|left|` 处。 -/
theorem tapeOf_head_idx (l r : List Alph) (a : Alph) :
    (l.reverse ++ a :: r)[l.length]? = some a := by
  induction l with
  | nil => simp
  | cons b l' ih =>
      rw [List.reverse_cons, List.length_cons]
      rw [List.getElem?_append_right (by simp)]
      simp

/-- `take` 与 `getElem?`：窗内不受截断影响。 -/
theorem getElem?_take_of_lt (t : List Alph) (N i : ℕ) (hi : i < N) :
    (t.take N)[i]? = t[i]? := by
  rw [List.getElem?_take, if_pos hi]

/-- 前缀相同的两条带面，头符号相同（头位置在窗内）。 -/
theorem head_eq_of_take {c₁ c₂ : Cfg Q18 Alph} {N : ℕ}
    (htake : (tp c₁).take N = (tp c₂).take N)
    (hp : c₁.left.length = c₂.left.length) (hN : c₁.left.length < N) :
    c₁.head = c₂.head := by
  have h1 : (tp c₁)[c₁.left.length]? = some c₁.head := by
    rw [tp_eq]; exact tapeOf_head_idx c₁.left c₁.right c₁.head
  have h2 : (tp c₂)[c₂.left.length]? = some c₂.head := by
    rw [tp_eq]; exact tapeOf_head_idx c₂.left c₂.right c₂.head
  have e1 : ((tp c₁).take N)[c₁.left.length]? = some c₁.head := by
    rw [getElem?_take_of_lt _ _ _ hN]; exact h1
  have e2 : ((tp c₂).take N)[c₁.left.length]? = some c₂.head := by
    rw [getElem?_take_of_lt _ _ _ (by omega)]
    rw [hp]; exact h2
  rw [htake] at e1
  exact Option.some.inj (e1.symm.trans e2)

/-- 公共前缀的 append 消去。 -/
theorem append_cancel_left : ∀ (l a b : List Alph), l ++ a = l ++ b → a = b
  | [], _, _, h => h
  | _ :: l', a, b, h => append_cancel_left l' a b (List.cons.inj h).2

/-- 拆 `take`：公共前缀 `L` 之后，头符号与剩余 `take` 都相等。 -/
theorem take_cons_split {L : List Alph} {a₁ a₂ : Alph} {r₁ r₂ : List Alph} {N : ℕ}
    (hN : L.length < N)
    (h : (L ++ a₁ :: r₁).take N = (L ++ a₂ :: r₂).take N) :
    a₁ = a₂ ∧ r₁.take (N - L.length - 1) = r₂.take (N - L.length - 1) := by
  have h1 : (L ++ a₁ :: r₁).take N = L ++ (a₁ :: r₁).take (N - L.length) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
  have h2 : (L ++ a₂ :: r₂).take N = L ++ (a₂ :: r₂).take (N - L.length) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
  rw [h1, h2] at h
  have hmid := List.append_cancel_left h
  have hk : N - L.length = (N - L.length - 1) + 1 := by omega
  rw [hk, List.take_succ_cons] at hmid
  exact ⟨(List.cons.inj hmid).1, (List.cons.inj hmid).2⟩

/-- 拼 `take`：剩余 `take` 相等 ⇒ 换上同一个新符号后整段 `take` 相等。 -/
theorem take_append_cons_of_take {L r₁ r₂ : List Alph} {a : Alph} {N : ℕ}
    (hN : L.length < N) (h : r₁.take (N - L.length - 1) = r₂.take (N - L.length - 1)) :
    (L ++ a :: r₁).take N = (L ++ a :: r₂).take N := by
  rw [List.take_append, List.take_append, List.take_of_length_le (by omega)]
  rw [show N - L.length = (N - L.length - 1) + 1 from by omega]
  rw [List.take_succ_cons, List.take_succ_cons, h]

/-- 一步的带面写法（非边界）：带子只在头格写一个新符号。 -/
theorem tapeOf_step_eq (M : TM Q18 Alph) (c : Cfg Q18 Alph)
    (h : ¬ M.halted c) (s : Q18) (a : Alph) (d : Dir) (hd : M.δ c.state c.head = (s, a, d))
    (hright : c.right ≠ [])
    (hleft : c.left = [] → d ≠ Dir.left) :
    tp (M.step c) = c.left.reverse ++ a :: c.right := by
  rw [TM.step, if_neg h, hd]
  cases d with
  | stay => rfl
  | left =>
      cases hl : c.left with
      | nil => exact absurd rfl (hleft hl)
      | cons b l' =>
          show tp (⟨s, l', b, a :: c.right⟩ : Cfg Q18 Alph)
            = (b :: l').reverse ++ a :: c.right
          rw [List.reverse_cons, List.append_assoc]
          rfl
  | right =>
      cases hr : c.right with
      | nil => exact absurd hr hright
      | cons b r' =>
          show (a :: c.left).reverse ++ b :: r' = c.left.reverse ++ a :: (b :: r')
          rw [List.reverse_cons, List.append_assoc]
          rfl

/-- 一步一致：状态/左带/**头位置**相同、带面前缀 `N` 格相同、头在窗内（`|left|+2 ≤ N`）、
    且不在左边界左移 ⇒ 一步后状态/左带/前缀/带长仍一致。 -/
theorem step_agree (M : TM Q18 Alph) (c₁ c₂ : Cfg Q18 Alph) (N : ℕ)
    (hst : c₁.state = c₂.state) (hl : c₁.left = c₂.left)
    (htake : (tp c₁).take N = (tp c₂).take N)
    (hpos : c₁.left.length + 2 ≤ N)
    (hlen1 : N ≤ (tp c₁).length) (hlen2 : N ≤ (tp c₂).length)
    (hnoL : c₂.left = [] → (M.δ c₂.state c₂.head).2.2 ≠ Dir.left) :
    (M.step c₁).state = (M.step c₂).state
      ∧ (M.step c₁).left = (M.step c₂).left
      ∧ (tp (M.step c₁)).take N = (tp (M.step c₂)).take N
      ∧ N ≤ (tp (M.step c₁)).length ∧ N ≤ (tp (M.step c₂)).length := by
  by_cases hhalt : M.halted c₁
  · have hhalt2 : M.halted c₂ := by simpa [TM.halted, hst] using hhalt
    rw [TM.step_of_halted M hhalt, TM.step_of_halted M hhalt2]
    exact ⟨hst, hl, htake, hlen1, hlen2⟩
  · have hhalt2 : ¬ M.halted c₂ := fun h2 => hhalt (by simpa [TM.halted, hst] using h2)
    have hhead : c₁.head = c₂.head := head_eq_of_take htake (by rw [hl]) (by omega)
    have htake' : (c₁.left.reverse ++ c₁.head :: c₁.right).take N
        = (c₁.left.reverse ++ c₂.head :: c₂.right).take N := by
      have e2 : tp c₂ = c₁.left.reverse ++ c₂.head :: c₂.right := by
        rw [tp_eq, hl]
      rw [tp_eq, e2] at htake
      exact htake
    have hposL : (c₁.left.reverse).length < N := by simp; omega
    obtain ⟨-, hrest⟩ := take_cons_split hposL htake'
    have hlenT : (tp c₁).length = c₁.left.length + 1 + c₁.right.length := by
      rw [tp_eq, List.length_append, List.length_cons, List.length_reverse]
      omega
    have hright : c₁.right ≠ [] := by
      intro h0; rw [h0] at hlenT; simp at hlenT; omega
    have hright2 : c₂.right ≠ [] := by
      intro h0
      have : (tp c₂).length = c₁.left.length + 1 := by
        rw [tp_eq, hl, h0, List.length_append, List.length_cons,
          List.length_reverse]
        simp
      omega
    rcases hd : M.δ c₁.state c₁.head with ⟨s', a', d⟩
    have hd2 : M.δ c₂.state c₂.head = (s', a', d) := by
      rw [← hst, ← hhead]; exact hd
    have hne2 : c₂.left = [] → d ≠ Dir.left := fun h0 => by
      have := hnoL h0; rwa [hd2] at this
    have hne1 : c₁.left = [] → d ≠ Dir.left := fun h0 => hne2 (by rw [← hl]; exact h0)
    have ht1 : tp (M.step c₁) = c₁.left.reverse ++ a' :: c₁.right :=
      tapeOf_step_eq M c₁ hhalt s' a' d hd hright hne1
    have ht2 : tp (M.step c₂) = c₁.left.reverse ++ a' :: c₂.right := by
      rw [tapeOf_step_eq M c₂ hhalt2 s' a' d hd2 hright2 hne2, hl]
    have hstep1 : M.step c₁ = M.move s' c₁.left a' c₁.right d := by
      rw [TM.step, if_neg hhalt, hd]
    have hstep2 : M.step c₂ = M.move s' c₂.left a' c₂.right d := by
      rw [TM.step, if_neg hhalt2, hd2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep1, hstep2, ← hl]
      cases d with
      | stay => rfl
      | left => cases c₁.left <;> rfl
      | right => cases c₁.right <;> cases c₂.right <;> rfl
    · rw [hstep1, hstep2, ← hl]
      cases d with
      | stay => rfl
      | left => cases c₁.left <;> rfl
      | right => cases c₁.right <;> cases c₂.right <;> rfl
    · rw [ht1, ht2]
      exact take_append_cons_of_take (L := c₁.left.reverse)
        (by simp; omega) hrest
    · rw [ht1, List.length_append, List.length_cons, List.length_reverse]
      have h1 : N ≤ c₁.left.length + 1 + c₁.right.length := by
        have := hlen1
        rw [tp_eq, List.length_append, List.length_cons, List.length_reverse] at this
        omega
      omega
    · rw [ht2, List.length_append, List.length_cons, List.length_reverse]
      have h2 : N ≤ c₁.left.length + 1 + c₂.right.length := by
        have := hlen2
        rw [tp_eq, List.length_append, List.length_cons, List.length_reverse, ← hl] at this
        omega
      omega

/-- 多步一致：头在窗前缀里活动（`|left|+2 ≤ N`，由参考跑法给出）时，
    两条前缀相同的带子跑 `n` 步后状态/左带/前缀/带长全一致。 -/
theorem run_agree (M : TM Q18 Alph) (c₁ c₂ : Cfg Q18 Alph) (N n : ℕ)
    (hst : c₁.state = c₂.state) (hl : c₁.left = c₂.left)
    (htake : (tp c₁).take N = (tp c₂).take N)
    (hlen1 : N ≤ (tp c₁).length) (hlen2 : N ≤ (tp c₂).length)
    (hpos : ∀ t, t < n → (M.run t c₂).left.length + 2 ≤ N)
    (hnoL : ∀ t, t < n → (M.run t c₂).left = []
      → (M.δ (M.run t c₂).state (M.run t c₂).head).2.2 ≠ Dir.left) :
    (M.run n c₁).state = (M.run n c₂).state
      ∧ (M.run n c₁).left = (M.run n c₂).left
      ∧ (tp (M.run n c₁)).take N = (tp (M.run n c₂)).take N
      ∧ N ≤ (tp (M.run n c₁)).length ∧ N ≤ (tp (M.run n c₂)).length := by
  induction n generalizing c₁ c₂ with
  | zero => exact ⟨hst, hl, htake, hlen1, hlen2⟩
  | succ n ih =>
      have hpos1 : c₁.left.length + 2 ≤ N := by
        rw [hl]; exact hpos 0 (by omega)
      have hnoL0 : c₂.left = [] → (M.δ c₂.state c₂.head).2.2 ≠ Dir.left :=
        hnoL 0 (by omega)
      obtain ⟨hs, hll, htk, hl1, hl2⟩ :=
        step_agree M c₁ c₂ N hst hl htake hpos1 hlen1 hlen2 hnoL0
      exact ih (M.step c₁) (M.step c₂) hs hll htk hl1 hl2
        (fun t ht => hpos (t + 1) (by omega))
        (fun t ht => hnoL (t + 1) (by omega))

/-- `blk5` 只依赖带面前 `11` 格（`W ≥ 11`）。 -/
theorem drop1_take5 (t : List Alph) : (t.drop 1).take 5 = (t.take 6).drop 1 := by
  cases t with
  | nil => rfl
  | cons a t => simp

theorem blk5_eq_of_take {c₁ c₂ : Cfg Q18 Alph}
    (h : (tp c₁).take 11 = (tp c₂).take 11)
    (h1 : 11 ≤ (tp c₁).length) (h2 : 11 ≤ (tp c₂).length) :
    blk5 c₁ = blk5 c₂ := by
  unfold blk5 readScratchW
  have hlen1 : ¬ ((tp c₁).drop 1).length < 5 := by simp; omega
  have hlen2 : ¬ ((tp c₂).drop 1).length < 5 := by simp; omega
  rw [if_neg hlen1, if_neg hlen2]
  congr 1
  rw [drop1_take5, drop1_take5]
  have h6 : (tp c₁).take 6 = (tp c₂).take 6 := by
    have e1 : (tp c₁).take 6 = ((tp c₁).take 11).take 6 := by
      simp [List.take_take]
    have e2 : (tp c₂).take 6 = ((tp c₂).take 11).take 6 := by
      simp [List.take_take]
    rw [e1, e2, h]
  rw [h6]

/-! ## §4 任意带长的一圈 / `k` 圈 -/

/-- `padW5 W k` 的带面前 `11` 格（`W ≥ 11`）：`blankA :: scratchW 5 k ++ 五个零`。 -/
theorem take11_padW5 (W k : ℕ) (hW : 11 ≤ W) :
    (tp (padW5 W k)).take 11 = blankA :: (scratchW 5 k ++ List.replicate 5 (0 : Alph)) := by
  rw [tapeOf_padW5]
  have hlen : (scratchW 5 k).length = 5 := scratchW_len 5 k
  rw [show (11 : ℕ) = 10 + 1 from rfl, List.take_succ_cons]
  congr 1
  rw [List.take_append, List.take_of_length_le (by omega : (scratchW 5 k).length ≤ 10)]
  congr 1
  rw [List.take_replicate]
  congr 1
  omega

/-- 参考跑法（带长 11）：`k ≤ 30` 一圈回 `127`、块 `some (k+1)`。 -/
theorem ref_one_lap : ∀ k : Fin 31,
    (realTM18b.run (lapCostW 5 k.val) (padW5 11 k.val)).state.val = 127
      ∧ blk5 (realTM18b.run (lapCostW 5 k.val) (padW5 11 k.val)) = some (k.val + 1) := by
  decide

/-- 参考跑法窗内（一圈内 `|left| ≤ 9`）。 -/
theorem ref_bound : ∀ (k : Fin 31) (t : Fin 21), t.val < lapCostW 5 k.val →
    (realTM18b.run t.val (padW5 11 k.val)).left.length + 2 ≤ 11 := by
  decide

/-- 参考跑法不在左边界左移（一圈内）。 -/
theorem ref_noL : ∀ (k : Fin 31) (t : Fin 21), t.val < lapCostW 5 k.val →
    (realTM18b.run t.val (padW5 11 k.val)).left = []
      → (realTM18b.δ (realTM18b.run t.val (padW5 11 k.val)).state
          (realTM18b.run t.val (padW5 11 k.val)).head).2.2 ≠ Dir.left := by
  decide

/-- `totalW5` 单调。 -/
theorem totalW5_mono {k m : ℕ} (h : k ≤ m) : totalW5 k ≤ totalW5 m := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      rw [totalW5_succ]
      exact le_trans ih (Nat.le_add_right _ _)

/-- **一圈的一般版（任意 `k ≤ 30`）**：任意带长 `11 ≤ W`，状态回 `127`、块 `some (k+1)`。 -/
theorem lap_any_width_gen (W k : ℕ) (hW : 11 ≤ W) (hk : k ≤ 30) :
    (realTM18b.run (lapCostW 5 k) (padW5 W k)).state = z127
      ∧ blk5 (realTM18b.run (lapCostW 5 k) (padW5 W k)) = some (k + 1) := by
  have hk31 : k < 31 := by omega
  have hL := lapCostW5_le k
  have htake : (tp (padW5 W k)).take 11 = (tp (padW5 11 k)).take 11 := by
    rw [take11_padW5 W k hW, take11_padW5 11 k (by norm_num)]
  obtain ⟨hs, -, htk, hl1, hl2⟩ :=
    run_agree realTM18b (padW5 W k) (padW5 11 k) 11 (lapCostW 5 k)
      rfl rfl htake (by rw [padW5_len W k (by omega)]; exact hW)
      (by rw [padW5_len 11 k (by norm_num)])
      (fun t ht => ref_bound ⟨k, hk31⟩ ⟨t, by omega⟩ ht)
      (fun t ht => ref_noL ⟨k, hk31⟩ ⟨t, by omega⟩ ht)
  have href := ref_one_lap ⟨k, hk31⟩
  refine ⟨?_, ?_⟩
  · have hstate : (realTM18b.run (lapCostW 5 k) (padW5 W k)).state.val = 127 := by
      rw [hs]; exact href.1
    exact Fin.ext (by rw [hstate]; rfl)
  · rw [blk5_eq_of_take (c₁ := realTM18b.run (lapCostW 5 k) (padW5 W k))
      (c₂ := realTM18b.run (lapCostW 5 k) (padW5 11 k)) htk hl1 hl2]
    exact href.2

/-- **`lap_any_width_w5`（卡面 3）**：任意带长 `11 ≤ W`，5 位块跑一圈后
    状态 `127`、块 `some 1`（`k = 0` 起跑）。 -/
theorem lap_any_width_w5 (W : ℕ) (hW : 11 ≤ W) :
    (realTM18b.run (lapCostW 5 0) (padW5 W 0)).state = z127
      ∧ blk5 (realTM18b.run (lapCostW 5 0) (padW5 W 0)) = some 1 :=
  lap_any_width_gen W 0 hW (by norm_num)

/-- 参考整链（带长 11）：`k ≤ 30` 圈后状态 `127`、块 `some k`。 -/
theorem ref_chain : ∀ k : Fin 31,
    (realTM18b.run (totalW5 k.val) (padW5 11 0)).state.val = 127
      ∧ blk5 (realTM18b.run (totalW5 k.val) (padW5 11 0)) = some k.val := by
  decide

/-- 参考整链窗内（`totalW5 30 = 404`，取到 `404` 步）。 -/
theorem ref_bound_chain : ∀ t : Fin 405,
    (realTM18b.run t.val (padW5 11 0)).left.length + 2 ≤ 11 := by
  decide

/-- 参考整链不在左边界左移。 -/
theorem ref_noL_chain : ∀ t : Fin 405,
    (realTM18b.run t.val (padW5 11 0)).left = []
      → (realTM18b.δ (realTM18b.run t.val (padW5 11 0)).state
          (realTM18b.run t.val (padW5 11 0)).head).2.2 ≠ Dir.left := by
  decide

/-- **`lap_chain_any_width_w5`（卡面 4）**：任意带长 `11 ≤ W`、`k ≤ 30` 圈后
    状态 `127`、块 `some k`。 -/
theorem lap_chain_any_width_w5 (W k : ℕ) (hW : 11 ≤ W) (hk : k ≤ 30) :
    (realTM18b.run (totalW5 k) (padW5 W 0)).state = z127
      ∧ blk5 (realTM18b.run (totalW5 k) (padW5 W 0)) = some k := by
  have hk31 : k < 31 := by omega
  have htake : (tp (padW5 W 0)).take 11 = (tp (padW5 11 0)).take 11 := by
    rw [take11_padW5 W 0 hW, take11_padW5 11 0 (by norm_num)]
  have hb : totalW5 k ≤ 404 := by
    have hm := totalW5_mono hk
    rw [totalW5_thirty] at hm
    exact hm
  obtain ⟨hs, -, htk, hl1, hl2⟩ :=
    run_agree realTM18b (padW5 W 0) (padW5 11 0) 11 (totalW5 k)
      rfl rfl htake (by rw [padW5_len W 0 (by omega)]; exact hW)
      (by rw [padW5_len 11 0 (by norm_num)])
      (fun t ht => ref_bound_chain ⟨t, by omega⟩)
      (fun t ht => ref_noL_chain ⟨t, by omega⟩)
  have href := ref_chain ⟨k, hk31⟩
  refine ⟨?_, ?_⟩
  · have hstate : (realTM18b.run (totalW5 k) (padW5 W 0)).state.val = 127 := by
      rw [hs]; exact href.1
    exact Fin.ext (by rw [hstate]; rfl)
  · rw [blk5_eq_of_take (c₁ := realTM18b.run (totalW5 k) (padW5 W 0))
      (c₂ := realTM18b.run (totalW5 k) (padW5 11 0)) htk hl1 hl2]
    exact href.2

/-! ## §5 `#eval` 实测（带长 18 / 20 / 40） -/

/-- 一圈实测：状态 `127` 且块 `some 1`。 -/
def checkW (W : ℕ) : Bool :=
  (realTM18b.run (lapCostW 5 0) (padW5 W 0)).state.val == 127
    && blk5 (realTM18b.run (lapCostW 5 0) (padW5 W 0)) == some 1

/-- 三个实测带长一圈全 `true`。 -/
theorem checkW_true : checkW 18 = true ∧ checkW 20 = true ∧ checkW 40 = true := by decide

#eval (List.map (fun W => (W, (realTM18b.run (lapCostW 5 0) (padW5 W 0)).state.val,
    blk5 (realTM18b.run (lapCostW 5 0) (padW5 W 0)), checkW W)) [18, 20, 40])

/-- 具体不等：`18 ≠ 20`（带长不是同一个数）。 -/
theorem eighteen_ne_twenty : (18 : ℕ) ≠ 20 := by norm_num

/-- 带长 18 / 20 / 40 各自带面长度。 -/
theorem widths_concrete :
    bandWidth18 (padW5 18 0) = 18 ∧ bandWidth18 (padW5 20 0) = 20
      ∧ bandWidth18 (padW5 40 0) = 40 :=
  ⟨bandWidth18_padW5 18 0 (by norm_num), bandWidth18_padW5 20 0 (by norm_num),
   bandWidth18_padW5 40 0 (by norm_num)⟩

end BandW5
end PvsNP
