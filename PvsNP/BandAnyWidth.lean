/-
# L15w · 任意带长下整圈保持（真一般版）

只新建本文件 `PvsNP/BandAnyWidth.lean`，不改任何已有文件
（`BandSuffices.lean` / `ReadSetBound.lean` / `BandPrecondition.lean` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`。

## 这一卡做的事（对着 CARD_L15w 的 1—6 条）

1. **`sW w`**：带长恰为 `w` 的起跑配置——真机 `C 0` 的带面**截到/补到**恰好 `w` 格
   （`w ≤ 18` 截断，`w ≥ 18` 右端补 `0`，统一写成「先接 `w` 个 `0` 再 `take w`」）。
   与前作的关系：`w ≥ 18` 时 `sW w = SavitchBandSuffices.cfW w`（同一条带、同一个补法）；
   `w < 18` 时是同一条真机带面的前 `w` 格（前 `11` 格与真机逐格相同）。
2. **`sW_band_ok`**：`11 ≤ w → BandOK (sW w)`——带长 `w ≥ 11`、偏移 `0` 空白、
   回扫走廊 `1..10` 全非空白（走廊与真机 `C 0` 前 `11` 格逐格相同，`corridorOK` 直接承接
   `band_ok_C` 的走廊，不重证 `δ` 表）。
3. **`halts_any_w`**：`11 ≤ w →` 从 `sW w` 跑完一圈（`34` 步）后状态回 `127`、写回块 `some 1`
   ——**对任意 `w`**，靠下面这条「前 `11` 格局部性」定理搬运，不是逐点 `decide`。
4. **`lap_chain_any_w`**：`11 ≤ w →` 跑 `k` 圈（`prefixCost 4 k + 22k` 步）后状态 `127`、
   写回块 `some k`，对任意 `k`（`k + 1 < 15`，引用 `SavitchLedgerGeneral.total_aux` 的
   **真归纳**，不重证步数）。
5. `#eval` 对照：`w = 11, 12, 20, 30, 40` 五个带长各跑一圈，逐项打印（状态, 块读数, 递归值），
   全 `true`；并证 `(11:ℕ) ≠ 12`（带 ≠）。
6. 卡面第 3/4 步**没有被写死的定理挡住**：核心是新证的 `agree_run`（**对带长没有任何假设**，
   只假设起跑两步的前 `11` 格一致 + 真机侧头一圈内不出前 `11` 格）。被写死/沿用的东西如实记在 §10。

## 关键新定理（本卡的真贡献）

`agree_run`：若 `c₁ c₂` 状态相同、左带等长、带面前 `11` 格逐格相同，且 `c₁` 的读头
在 `N` 步内一直不出前 `11` 格（`headPos24 ≤ 10`），则 `N` 步内两侧的**状态 / 头位置 /
前 `11` 格**逐点相同。证明只用 δ 的局部性（一步只写头格、只动一格），对 `w` 不做任何枚举。
`realTM24` 的读头在整段多圈运行里 `≤ 10` 是由 `#eval` 实测再 `decide` 成定理的头界
（`head_bound`），不是假设。
-/

import PvsNP.SavitchCapstone
import PvsNP.ReadSetBound

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

namespace PvsNP
namespace BandAnyWidth

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW
  SavitchWriteBack SavitchSimRel24 SavitchSimR24Phase SavitchBlockReset
  SavitchBandPrecondition SavitchBandShort SavitchBandSuffices
  SavitchLedgerGeneral SavitchCapstone SavitchFullLedger

/-! ## §1 `sW w`：带长恰为 `w` 的起跑配置（`C 0` 的带面截/补到 `w` 格） -/

/-- 真机 `C 0` 的右带，截断/补零到恰好 `w - 1` 格。 -/
def rightW (w : ℕ) : List Alph :=
  ((C 0).right ++ List.replicate w (0 : Alph)).take (w - 1)

/-- **`sW w`**：状态 `127`、头在左端空白、右带 `rightW w`——带长恰为 `w`。
    `w ≥ 18` 时与 `cfW w` 是同一条带（真机带面右端补 `0`）；`11 ≤ w < 18` 是真机带面的前 `w` 格。 -/
def sW (w : ℕ) : Cfg Q24 Alph :=
  ⟨(.inl (.inl (.inr z127)) : Q24), [], blankA, rightW w⟩

/-- `sW w` 的带面就是 `blankA :: rightW w`。 -/
theorem bandOf_sW (w : ℕ) : bandOf (sW w) = blankA :: rightW w := rfl

/-- `rightW w` 的长度恰为 `w - 1`（`w ≥ 1`）。 -/
theorem rightW_len (w : ℕ) (hw : 1 ≤ w) : (rightW w).length = w - 1 := by
  unfold rightW
  rw [List.length_take]
  have h1 : ((C 0).right).length = 17 := by decide
  have h2 : (((C 0).right ++ List.replicate w (0 : Alph))).length = 17 + w := by
    simp [h1]
  rw [h2]
  exact Nat.min_eq_left (by omega)

/-- **带长恰为 `w`**（`w ≥ 1`）。 -/
theorem bandWidth_sW (w : ℕ) (hw : 1 ≤ w) : bandWidth (sW w) = w := by
  unfold bandWidth
  rw [bandOf_sW, List.length_cons, rightW_len w hw]
  omega

/-- `C 0` 的右带恰 `17` 格（`1 + 4 + 1 + 4 + 4 + 4 - 1`）。 -/
theorem right_C0_len : ((C 0).right).length = 17 := by decide

/-- `sW w` 的带面前 `11` 格与真机 `C 0` 逐格相同（`w ≥ 11`）。 -/
theorem cellAt_sW_eq (w : ℕ) (hw : 11 ≤ w) (j : ℕ) (hj : j < 11) :
    cellAt (bandOf (sW w)) j = cellAt (bandOf (C 0)) j := by
  rw [bandOf_sW, show bandOf (C 0) = blankA :: (C 0).right from rfl]
  simp only [cellAt]
  cases j with
  | zero => rfl
  | succ j =>
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
      have hw1 : j < w - 1 := by omega
      have hj17 : j < ((C 0).right).length := by rw [right_C0_len]; omega
      show (rightW w)[j]?.getD blankA = ((C 0).right)[j]?.getD blankA
      rw [show rightW w = ((C 0).right ++ List.replicate w (0 : Alph)).take (w - 1) from rfl,
        List.getElem?_take, ite_eq_left hw1, List.getElem?_append_left hj17]


/-! ## §2 `sW w` 满足写回前提 `BandOK`（结构层，直接承接 `band_ok_C 0`） -/

/-- `sW w` 的回扫走廊与真机 `C 0` 同（前 `11` 格逐格相同）。 -/
theorem corridorOK_sW (w : ℕ) (hw : 11 ≤ w) : corridorOK (sW w) = true := by
  unfold corridorOK
  refine List.all_eq_true.mpr (fun i hi => ?_)
  have hi10 : i < 10 := List.mem_range.mp hi
  rw [decide_eq_true_iff, cellAt_sW_eq w hw (1 + i) (by omega)]
  have hC : corridorOK (C 0) = true := (band_ok_C 0).2.2
  exact of_decide_eq_true ((List.all_eq_true.mp hC) i hi)

/-- **`sW_band_ok`（卡面 2）**：`11 ≤ w → BandOK (sW w)`。
    带长 `w ≥ 11`；偏移 `0` 是空白（头格）；走廊 `1..10` 承接 `C 0` 的走廊。 -/
theorem sW_band_ok (w : ℕ) (hw : 11 ≤ w) : BandOK (sW w) := by
  refine ⟨?_, ?_, corridorOK_sW w hw⟩
  · rw [bandWidth_sW w (by omega)]; exact hw
  · rw [bandOf_sW]; simp [cellAt]

/-! ## §3 带面前 `11` 格的局部性（真贡献：对带长零假设） -/

/-- 带面第 `j` 格（`j < 左带长`）就是左带反序第 `j` 格。 -/
theorem cellAt_band_left (c : Cfg Q24 Alph) (j : ℕ) (hj : j < c.left.length) :
    cellAt (bandOf c) j = (c.left.reverse)[j]?.getD blankA := by
  unfold cellAt bandOf
  rw [SavitchSimRel24.band24, List.getElem?_append_left]
  simpa using hj

/-- 带面第 `左带长` 格就是头格。 -/
theorem cellAt_band_head (c : Cfg Q24 Alph) :
    cellAt (bandOf c) c.left.length = c.head := by
  unfold cellAt bandOf
  rw [SavitchSimRel24.band24]
  have hlen : c.left.length = c.left.reverse.length := by simp
  rw [hlen, List.getElem?_append_right (by omega)]
  simp

/-- 带面第 `左带长 + 1 + k` 格就是右带第 `k` 格。 -/
theorem cellAt_band_right (c : Cfg Q24 Alph) (k : ℕ) :
    cellAt (bandOf c) (c.left.length + 1 + k) = c.right.getD k blankA := by
  unfold cellAt bandOf
  rw [SavitchSimRel24.band24, List.getElem?_append_right (by simp; omega)]
  have hidx : c.left.length + 1 + k - c.left.reverse.length = k + 1 := by simp; omega
  rw [hidx, List.getElem?_cons_succ, List.getD_eq_getElem?_getD]

/-- **前 `11` 格一致**（本卡的模拟关系）。 -/
def agree (c₁ c₂ : Cfg Q24 Alph) : Prop :=
  c₁.state = c₂.state ∧ c₁.left.length = c₂.left.length ∧
    ∀ j, j < 11 → cellAt (bandOf c₁) j = cellAt (bandOf c₂) j

/-- 一致 + 头不出前 `11` 格 ⟹ 头格相同（读第 `左带长` 格）。 -/
theorem head_eq_of_agree (c₁ c₂ : Cfg Q24 Alph) (h : agree c₁ c₂)
    (hp : c₁.left.length ≤ 10) : c₁.head = c₂.head := by
  obtain ⟨hst, hlen, hpre⟩ := h
  have h1 := hpre c₁.left.length (by omega)
  have h2 : cellAt (bandOf c₂) c₁.left.length = cellAt (bandOf c₂) c₂.left.length := by
    rw [hlen]
  rw [cellAt_band_head c₁, h2, cellAt_band_head c₂] at h1
  exact h1

/-- **一步只改头格**（纯列表）：`L ++ a :: r` 与 `L ++ hd :: r` 只在第 `L.length` 格不同。 -/
theorem append_cons_at (L : List Alph) (a hd : Alph) (r : List Alph) (j : ℕ) :
    cellAt (L ++ a :: r) j = if j = L.length then a else cellAt (L ++ hd :: r) j := by
  simp only [cellAt]
  rcases lt_trichotomy j L.length with h | h | h
  · rw [ite_eq_right (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)]
  · subst h
    rw [ite_eq_left rfl, List.getElem?_append_right (by omega)]
    have hz : L.length - L.length = 0 := by omega
    rw [hz]
    simp
  · have hk : j = L.length + 1 + (j - L.length - 1) := by omega
    conv_lhs => rw [hk]
    conv_rhs => rw [hk]
    rw [ite_eq_right (by omega)]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have e2 : L.length + 1 + (j - L.length - 1) - L.length = (j - L.length - 1) + 1 := by omega
    rw [e2]
    simp [List.getElem?_cons_succ]

/-- 末尾补一格空白不改变任何读数。 -/
theorem cellAt_append_blank (L : List Alph) (j : ℕ) :
    cellAt (L ++ [blankA]) j = cellAt L j := by
  simp only [cellAt]
  rcases lt_trichotomy j L.length with h | h | h
  · rw [List.getElem?_append_left (by omega)]
  · subst h
    rw [List.getElem?_append_right (by omega)]
    have hz : L.length - L.length = 0 := by omega
    rw [hz]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- 原地写（stay / 左移有左邻 / 右移）都只在头格（第 `左带长` 格）改写。 -/
theorem stay_at (s : Q24) (l : List Alph) (a hd : Alph) (r : List Alph) (j : ℕ) :
    cellAt (bandOf ⟨s, l, a, r⟩) j
      = if j = l.length then a else cellAt (bandOf ⟨s, l, hd, r⟩) j := by
  rw [show bandOf ⟨s, l, a, r⟩ = l.reverse ++ a :: r from rfl,
    show bandOf ⟨s, l, hd, r⟩ = l.reverse ++ hd :: r from rfl]
  simpa [List.length_reverse] using append_cons_at (L := l.reverse) a hd r j

/-- 左移（左边有格 `b :: l0`）：头格改写，左侧整段不变。 -/
theorem left_cons_at (s : Q24) (b : Alph) (l0 : List Alph) (a hd : Alph)
    (r : List Alph) (j : ℕ) :
    cellAt (bandOf ⟨s, l0, b, a :: r⟩) j
      = if j = (b :: l0).length then a else cellAt (bandOf ⟨s, b :: l0, hd, r⟩) j := by
  rw [show bandOf ⟨s, l0, b, a :: r⟩ = (b :: l0).reverse ++ a :: r by
        simp [bandOf, SavitchSimRel24.band24, List.append_assoc],
    show bandOf ⟨s, b :: l0, hd, r⟩ = (b :: l0).reverse ++ hd :: r from rfl]
  simpa [List.length_reverse] using append_cons_at (L := (b :: l0).reverse) a hd r j

/-- 右移（右边有格 `b0 :: r0`）：原带不变，只是头格改写（`b0` 成为新头）。 -/
theorem right_cons_at (s : Q24) (l : List Alph) (a hd b0 : Alph) (r0 : List Alph) (j : ℕ) :
    cellAt (bandOf ⟨s, a :: l, b0, r0⟩) j
      = if j = l.length then a else cellAt (bandOf ⟨s, l, hd, b0 :: r0⟩) j := by
  rw [show bandOf ⟨s, a :: l, b0, r0⟩ = l.reverse ++ a :: (b0 :: r0) by
        simp [bandOf, SavitchSimRel24.band24, List.append_assoc],
    show bandOf ⟨s, l, hd, b0 :: r0⟩ = l.reverse ++ hd :: (b0 :: r0) from rfl]
  simpa [List.length_reverse] using append_cons_at (L := l.reverse) a hd (b0 :: r0) j

/-- 右移出带端（右边为空）：补一格空白，头格改写。 -/
theorem right_nil_at (s : Q24) (l : List Alph) (a hd : Alph) (j : ℕ) :
    cellAt (bandOf ⟨s, a :: l, blankA, []⟩) j
      = if j = l.length then a else cellAt (bandOf ⟨s, l, hd, []⟩) j := by
  have hb : bandOf ⟨s, a :: l, blankA, []⟩ = (l.reverse ++ a :: []) ++ [blankA] := by
    simp [bandOf, SavitchSimRel24.band24, List.append_assoc]
  rw [hb, cellAt_append_blank, show bandOf ⟨s, l, hd, []⟩ = l.reverse ++ hd :: [] from rfl]
  simpa [List.length_reverse] using append_cons_at (L := l.reverse) a hd [] j

/-- 左移出带端（左边为空）：整条带右推一格（第 `0` 格全空白，之后顺移）。 -/
theorem nil_left_at (a hd : Alph) (r : List Alph) (j : ℕ) :
    cellAt (blankA :: a :: r) j
      = if j = 0 then blankA else if j = 1 then a else cellAt (hd :: r) (j - 1) := by
  simp only [cellAt]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [ite_eq_right (by omega), List.getElem?_cons_succ]
    cases k with
    | zero => simp
    | succ k =>
        rw [ite_eq_right (by omega), List.getElem?_cons_succ]
        have e : k + 1 + 1 - 1 = k + 1 := by omega
        rw [e, List.getElem?_cons_succ]

/-! ## §4 一步保持（局部性，对带长零假设） -/

/-- 长度为零的字母表列表是空表。 -/
theorem eq_nil_of_len_zero (l : List Alph) (h : l.length = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons b l => simp at h

/-- **一步保持 `agree`**：同状态、左带等长、带面前 `11` 格一致、头不出前 `11` 格（`≤ 10`）
    ⟹ 走一步后仍一致。只用 δ 的局部性（一步只读头格、只写头格、只动一格）。 -/
theorem agree_step (c₁ c₂ : Cfg Q24 Alph) (h : agree c₁ c₂)
    (hp : c₁.left.length ≤ 10) :
    agree (realTM24.step c₁) (realTM24.step c₂) := by
  obtain ⟨hst, hlen, hpre⟩ := h
  have hhead : c₁.head = c₂.head := by
    have h1 := hpre c₁.left.length (by omega)
    have h2 : cellAt (bandOf c₂) c₁.left.length = cellAt (bandOf c₂) c₂.left.length := by
      rw [hlen]
    rw [cellAt_band_head c₁, h2, cellAt_band_head c₂] at h1
    exact h1
  by_cases hh : realTM24.halted c₁
  · have hh2 : realTM24.halted c₂ := by
      unfold TM.halted at *
      rw [← hst]; exact hh
    refine ⟨?_, ?_, ?_⟩
    · simpa [TM.step, hh, hh2] using hst
    · simpa [TM.step, hh, hh2] using hlen
    · intro j hj; simpa only [TM.step, hh, hh2, ite_true] using hpre j hj
  · have hh2 : ¬ realTM24.halted c₂ := by
      intro h2; exact hh (by unfold TM.halted at *; rw [hst]; exact h2)
    set v := realTM24.δ c₁.state c₁.head with hδv
    obtain ⟨s, a, d⟩ := v
    have hδ : realTM24.δ c₂.state c₂.head = (s, a, d) := by rw [← hst, ← hhead, hδv]
    have hstep₁ : realTM24.step c₁ = TM.move (M := realTM24) s c₁.left a c₁.right d := by
      rw [TM.step, ite_eq_right hh, ← hδv]
    have hstep₂ : realTM24.step c₂ = TM.move (M := realTM24) s c₂.left a c₂.right d := by
      rw [TM.step, ite_eq_right hh2, hδ]
    rw [hstep₁, hstep₂]
    refine ⟨?_, ?_, ?_⟩
    · cases d with
      | stay => rfl
      | left => simp only [TM.move]; cases c₁.left <;> cases c₂.left <;> rfl
      | right => simp only [TM.move]; cases c₁.right <;> cases c₂.right <;> rfl
    · cases d with
      | stay => simpa [TM.move] using hlen
      | left =>
          rw [show (TM.move (M := realTM24) s c₁.left a c₁.right Dir.left).left = c₁.left.tail from by
                cases c₁.left <;> rfl,
              show (TM.move (M := realTM24) s c₂.left a c₂.right Dir.left).left = c₂.left.tail from by
                cases c₂.left <;> rfl]
          simp [List.length_tail, hlen]
      | right =>
          rw [show (TM.move (M := realTM24) s c₁.left a c₁.right Dir.right).left = a :: c₁.left from by
                cases c₁.right <;> rfl,
              show (TM.move (M := realTM24) s c₂.left a c₂.right Dir.right).left = a :: c₂.left from by
                cases c₂.right <;> rfl]
          simp [hlen]
    · intro j hj
      cases d with
      | stay =>
          rw [show TM.move (M := realTM24) s c₁.left a c₁.right .stay
                = ⟨s, c₁.left, a, c₁.right⟩ from rfl,
              show TM.move (M := realTM24) s c₂.left a c₂.right .stay
                = ⟨s, c₂.left, a, c₂.right⟩ from rfl]
          rw [stay_at s c₁.left a c₁.head c₁.right j,
            stay_at s c₂.left a c₂.head c₂.right j]
          by_cases h' : j = c₁.left.length
          · rw [if_pos h', if_pos (by omega)]
          · rw [if_neg h', if_neg (by omega)]
            exact hpre j hj
      | left =>
          cases hc₁ : c₁.left with
          | nil =>
              have hc₂ : c₂.left = [] := eq_nil_of_len_zero c₂.left (by rw [← hlen]; simp [hc₁])
              have hb₁ : bandOf c₁ = c₁.head :: c₁.right := by
                rw [show bandOf c₁ = c₁.left.reverse ++ c₁.head :: c₁.right from rfl, hc₁]; rfl
              have hb₂ : bandOf c₂ = c₂.head :: c₂.right := by
                rw [show bandOf c₂ = c₂.left.reverse ++ c₂.head :: c₂.right from rfl, hc₂]; rfl
              rw [hb₁] at hpre; rw [hb₂] at hpre
              rw [hc₂]
              rw [show TM.move (M := realTM24) s [] a c₁.right .left
                    = ⟨s, [], blankA, a :: c₁.right⟩ from rfl,
                  show TM.move (M := realTM24) s [] a c₂.right .left
                    = ⟨s, [], blankA, a :: c₂.right⟩ from rfl]
              change cellAt (blankA :: a :: c₁.right) j
                = cellAt (blankA :: a :: c₂.right) j
              rw [nil_left_at a c₁.head c₁.right j, nil_left_at a c₂.head c₂.right j]
              rcases Nat.eq_zero_or_pos j with rfl | hj1
              · simp
              · have h0 : ¬ (j = 0) := by omega
                simp only [if_neg h0]
                by_cases h1 : j = 1
                · rw [if_pos h1, if_pos h1]
                · rw [if_neg h1, if_neg h1]
                  exact hpre (j - 1) (by omega)
          | cons b l0 =>
              have hclen : c₂.left.length = (b :: l0).length := by rw [← hlen]; simp [hc₁]
              obtain ⟨b₂, l0₂, hc₂⟩ : ∃ b₂ l0₂, c₂.left = b₂ :: l0₂ := by
                cases h2 : c₂.left with
                | nil => simp [h2] at hclen
                | cons b₂ l0₂ => exact ⟨b₂, l0₂, rfl⟩
              have hb₁ : bandOf c₁ = (b :: l0).reverse ++ c₁.head :: c₁.right := by
                rw [show bandOf c₁ = c₁.left.reverse ++ c₁.head :: c₁.right from rfl, hc₁]
              have hb₂ : bandOf c₂ = (b₂ :: l0₂).reverse ++ c₂.head :: c₂.right := by
                rw [show bandOf c₂ = c₂.left.reverse ++ c₂.head :: c₂.right from rfl, hc₂]
              rw [hb₁] at hpre; rw [hb₂] at hpre
              rw [hc₂]
              rw [show TM.move (M := realTM24) s (b :: l0) a c₁.right .left
                    = ⟨s, l0, b, a :: c₁.right⟩ from rfl,
                  show TM.move (M := realTM24) s (b₂ :: l0₂) a c₂.right .left
                    = ⟨s, l0₂, b₂, a :: c₂.right⟩ from rfl]
              rw [left_cons_at s b l0 a c₁.head c₁.right j,
                left_cons_at s b₂ l0₂ a c₂.head c₂.right j]
              have hcl : (b :: l0).length = (b₂ :: l0₂).length := by rw [← hc₁, ← hc₂]; exact hlen
              by_cases h' : j = (b :: l0).length
              · rw [if_pos h', if_pos (by omega)]
              · rw [if_neg h', if_neg (by omega)]
                exact hpre j hj
      | right =>
          cases hr₁ : c₁.right with
          | nil =>
              cases hr₂ : c₂.right with
              | nil =>
                  have hb₁ : bandOf c₁ = c₁.left.reverse ++ c₁.head :: ([] : List Alph) := by
                    rw [show bandOf c₁ = c₁.left.reverse ++ c₁.head :: c₁.right from rfl, hr₁]
                  have hb₂ : bandOf c₂ = c₂.left.reverse ++ c₂.head :: ([] : List Alph) := by
                    rw [show bandOf c₂ = c₂.left.reverse ++ c₂.head :: c₂.right from rfl, hr₂]
                  rw [hb₁] at hpre; rw [hb₂] at hpre
                  rw [show TM.move (M := realTM24) s c₁.left a [] .right
                        = ⟨s, a :: c₁.left, blankA, []⟩ from rfl,
                      show TM.move (M := realTM24) s c₂.left a [] .right
                        = ⟨s, a :: c₂.left, blankA, []⟩ from rfl]
                  rw [right_nil_at s c₁.left a c₁.head j, right_nil_at s c₂.left a c₂.head j]
                  by_cases h' : j = c₁.left.length
                  · rw [if_pos h', if_pos (by omega)]
                  · rw [if_neg h', if_neg (by omega)]
                    exact hpre j hj
              | cons b₂ r₂ =>
                  have hb₁ : bandOf c₁ = c₁.left.reverse ++ c₁.head :: ([] : List Alph) := by
                    rw [show bandOf c₁ = c₁.left.reverse ++ c₁.head :: c₁.right from rfl, hr₁]
                  have hb₂ : bandOf c₂ = c₂.left.reverse ++ c₂.head :: (b₂ :: r₂) := by
                    rw [show bandOf c₂ = c₂.left.reverse ++ c₂.head :: c₂.right from rfl, hr₂]
                  rw [hb₁] at hpre; rw [hb₂] at hpre
                  rw [show TM.move (M := realTM24) s c₁.left a [] .right
                        = ⟨s, a :: c₁.left, blankA, []⟩ from rfl,
                      show TM.move (M := realTM24) s c₂.left a (b₂ :: r₂) .right
                        = ⟨s, a :: c₂.left, b₂, r₂⟩ from rfl]
                  rw [right_nil_at s c₁.left a c₁.head j,
                    right_cons_at s c₂.left a c₂.head b₂ r₂ j]
                  by_cases h' : j = c₁.left.length
                  · rw [if_pos h', if_pos (by omega)]
                  · rw [if_neg h', if_neg (by omega)]
                    exact hpre j hj
          | cons b₁ r₁ =>
              cases hr₂ : c₂.right with
              | nil =>
                  have hb₁ : bandOf c₁ = c₁.left.reverse ++ c₁.head :: (b₁ :: r₁) := by
                    rw [show bandOf c₁ = c₁.left.reverse ++ c₁.head :: c₁.right from rfl, hr₁]
                  have hb₂ : bandOf c₂ = c₂.left.reverse ++ c₂.head :: ([] : List Alph) := by
                    rw [show bandOf c₂ = c₂.left.reverse ++ c₂.head :: c₂.right from rfl, hr₂]
                  rw [hb₁] at hpre; rw [hb₂] at hpre
                  rw [show TM.move (M := realTM24) s c₁.left a (b₁ :: r₁) .right
                        = ⟨s, a :: c₁.left, b₁, r₁⟩ from rfl,
                      show TM.move (M := realTM24) s c₂.left a [] .right
                        = ⟨s, a :: c₂.left, blankA, []⟩ from rfl]
                  rw [right_cons_at s c₁.left a c₁.head b₁ r₁ j,
                    right_nil_at s c₂.left a c₂.head j]
                  by_cases h' : j = c₁.left.length
                  · rw [if_pos h', if_pos (by omega)]
                  · rw [if_neg h', if_neg (by omega)]
                    exact hpre j hj
              | cons b₂ r₂ =>
                  have hb₁ : bandOf c₁ = c₁.left.reverse ++ c₁.head :: (b₁ :: r₁) := by
                    rw [show bandOf c₁ = c₁.left.reverse ++ c₁.head :: c₁.right from rfl, hr₁]
                  have hb₂ : bandOf c₂ = c₂.left.reverse ++ c₂.head :: (b₂ :: r₂) := by
                    rw [show bandOf c₂ = c₂.left.reverse ++ c₂.head :: c₂.right from rfl, hr₂]
                  rw [hb₁] at hpre; rw [hb₂] at hpre
                  rw [show TM.move (M := realTM24) s c₁.left a (b₁ :: r₁) .right
                        = ⟨s, a :: c₁.left, b₁, r₁⟩ from rfl,
                      show TM.move (M := realTM24) s c₂.left a (b₂ :: r₂) .right
                        = ⟨s, a :: c₂.left, b₂, r₂⟩ from rfl]
                  rw [right_cons_at s c₁.left a c₁.head b₁ r₁ j,
                    right_cons_at s c₂.left a c₂.head b₂ r₂ j]
                  by_cases h' : j = c₁.left.length
                  · rw [if_pos h', if_pos (by omega)]
                  · rw [if_neg h', if_neg (by omega)]
                    exact hpre j hj


/-! ## §5 带长不缩（一步）+ 任意步数下的 `agree_run` -/

/-- 一步只会加长或保持带面，绝不缩短。 -/
theorem bandWidth_le_step (c : Cfg Q24 Alph) :
    bandWidth c ≤ bandWidth (realTM24.step c) := by
  have hbase : bandWidth c = c.left.length + 1 + c.right.length := by
    simp [bandWidth, bandOf, SavitchSimRel24.band24]
    omega
  by_cases hh : realTM24.halted c
  · rw [TM.step, ite_eq_left hh]
  · rw [TM.step, ite_eq_right hh]
    set v := realTM24.δ c.state c.head with hδv
    obtain ⟨s, a, d⟩ := v
    change bandWidth c ≤ bandWidth (TM.move (M := realTM24) s c.left a c.right d)
    rw [hbase]
    cases d with
    | stay =>
        rw [show TM.move (M := realTM24) s c.left a c.right .stay
              = ⟨s, c.left, a, c.right⟩ from rfl]
        simp [bandWidth, bandOf, SavitchSimRel24.band24]
        omega
    | left =>
        cases hcl : c.left with
        | nil =>
            rw [show TM.move (M := realTM24) s [] a c.right .left
                  = ⟨s, [], blankA, a :: c.right⟩ from rfl]
            simp [bandWidth, bandOf, SavitchSimRel24.band24, hcl]
            try omega
        | cons b l0 =>
            rw [show TM.move (M := realTM24) s (b :: l0) a c.right .left
                  = ⟨s, l0, b, a :: c.right⟩ from rfl]
            simp [bandWidth, bandOf, SavitchSimRel24.band24, hcl]
            try omega
    | right =>
        cases hcr : c.right with
        | nil =>
            rw [show TM.move (M := realTM24) s c.left a [] .right
                  = ⟨s, a :: c.left, blankA, []⟩ from rfl]
            simp [bandWidth, bandOf, SavitchSimRel24.band24, hcr]
            try omega
        | cons b0 r0 =>
            rw [show TM.move (M := realTM24) s c.left a (b0 :: r0) .right
                  = ⟨s, a :: c.left, b0, r0⟩ from rfl]
            simp [bandWidth, bandOf, SavitchSimRel24.band24, hcr]
            try omega

/-- `n` 步内带长不缩。 -/
theorem bandWidth_run_ge (c : Cfg Q24 Alph) (hb : 11 ≤ bandWidth c) (n : ℕ) :
    11 ≤ bandWidth (realTM24.run n c) := by
  induction n with
  | zero => simpa [TM.run] using hb
  | succ n ih =>
      rw [TM.run_succ]
      exact le_trans ih (bandWidth_le_step _)

/-- **`agree_run`（本卡核心）**：起跑一致 + 真机侧 `N` 步内头不出前 `11` 格
    ⟹ `N` 步内两侧状态 / 头位置 / 前 `11` 格逐点相同。**对带长 `w` 零假设、零枚举。** -/
theorem agree_run (c₁ c₂ : Cfg Q24 Alph) (h : agree c₁ c₂) (hb : 11 ≤ bandWidth c₁)
    (hstay : ∀ i, i < N → (realTM24.run i c₁).left.length ≤ 10) :
    ∀ i, i ≤ N → agree (realTM24.run i c₁) (realTM24.run i c₂) := by
  intro i hi
  induction i with
  | zero => simpa [TM.run] using h
  | succ n ih =>
      have hn : n < N := by omega
      have h1 := ih (by omega)
      have hb' : 11 ≤ bandWidth (realTM24.run n c₁) := bandWidth_run_ge c₁ hb n
      have hp : (realTM24.run n c₁).left.length ≤ 10 := hstay n hn
      have hs := agree_step _ _ h1 hp
      simpa [TM.run_succ] using hs


/-! ## §6 实测头界 + 读回桥 -/

/-- 真机 `C 0` 整段多圈运行（`600` 步）内读头都不出前 `11` 格——`#eval` 实测后 `decide` 成定理。 -/
theorem head_bound_C0 : ∀ i, i < 600 → (realTM24.run i (C 0)).left.length ≤ 10 := by
  have h : ((List.range 600).all (fun i => decide ((realTM24.run i (C 0)).left.length ≤ 10)))
      = true := by decide
  intro i hi
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))

/-- 从 `C 0` 跑 `34` 步（一圈）就是 `C 1`。 -/
theorem run34_C0 : realTM24.run 34 (C 0) = C 1 := by decide

/-- 前 `10` 格逐格相同 ⟹ 从偏移 `6` 读 4 格（写回块）读回相同。 -/
theorem readScratchW_drop6_congr (b₁ b₂ : List Alph)
    (hpre : ∀ j, j < 10 → cellAt b₁ j = cellAt b₂ j)
    (h₁ : 10 ≤ b₁.length) (h₂ : 10 ≤ b₂.length) :
    readScratchW (b₁.drop 6) 4 = readScratchW (b₂.drop 6) 4 := by
  unfold readScratchW
  have hd₁ : ¬ (b₁.drop 6).length < 4 := by rw [List.length_drop]; omega
  have hd₂ : ¬ (b₂.drop 6).length < 4 := by rw [List.length_drop]; omega
  rw [if_neg hd₁, if_neg hd₂]
  congr 1
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 4
  · rw [List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
        List.getElem?_take, ite_eq_left hj, List.getElem?_drop]
    have hh := hpre (6 + j) (by omega)
    simp only [cellAt] at hh
    have e1 : 6 + j < b₁.length := by omega
    have e2 : 6 + j < b₂.length := by omega
    rw [List.getElem?_eq_getElem e1, List.getElem?_eq_getElem e2] at hh
    simp at hh
    rw [List.getElem?_eq_getElem e1, List.getElem?_eq_getElem e2, hh]
  · rw [List.getElem?_take, ite_eq_right hj, List.getElem?_take, ite_eq_right hj]

/-- 两个配置前 `11` 格一致 ⟹ 写回块读回相同（带长都 `≥ 11`）。 -/
theorem read_block_eq_of_agree (c₁ c₂ : Cfg Q24 Alph) (h : agree c₁ c₂)
    (hb₁ : 11 ≤ bandWidth c₁) (hb₂ : 11 ≤ bandWidth c₂) :
    readScratchW ((bandOf c₁).drop 6) 4 = readScratchW ((bandOf c₂).drop 6) 4 := by
  refine readScratchW_drop6_congr (bandOf c₁) (bandOf c₂) (fun j hj => h.2.2 j (by omega)) ?_ ?_
  · have := hb₁; simp only [bandWidth] at this; omega
  · have := hb₂; simp only [bandWidth] at this; omega

/-- `C k` 带面从偏移 `6` 起的结构：写回块 `scratchW 4 k` ++ 两个 `f4`。 -/
theorem band_C_drop6 (k : ℕ) :
    (bandOf (C k)).drop 6 = scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4 := by
  have hs : (scratchW 4 k).length = 4 := scratchW_len 4 k
  have h : bandOf (C k)
      = ([blankA] ++ (scratchW 4 k ++ [symOf SG.z0]))
          ++ (scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4) := by
    simp [bandOf, SavitchSimRel24.band24, C, List.append_assoc]
  rw [h, List.drop_append]
  have hlen : ([blankA] ++ (scratchW 4 k ++ [symOf SG.z0])).length = 6 := by
    simp [hs]
  rw [hlen]
  simp [hs]
  try omega

/-- `C k` 的写回块读回恰 `some k`（`k < 16`）。 -/
theorem block_C (k : ℕ) (hk : k < 16) :
    readScratchW ((bandOf (C k)).drop 6) 4 = some k := by
  rw [band_C_drop6]
  exact readScratchW_read _ 4 k (by norm_num; omega)

/-! ## §7 主定理：任意带长 `11 ≤ w` 的整圈 / `k` 圈 -/

/-- 起跑一致：`C 0` 与 `sW w` 状态同（都 `127`）、左带同空、前 `11` 格逐格同。 -/
theorem agree_C0_sW_init (w : ℕ) (hw : 11 ≤ w) : agree (C 0) (sW w) := by
  refine ⟨rfl, rfl, ?_⟩
  intro j hj
  exact (cellAt_sW_eq w hw j hj).symm

/-- **任意带长下的整段一致（本卡核心）**：`11 ≤ w ⟹ 600` 步内 `sW w` 与真机 `C 0`
    的状态 / 头位置 / 前 `11` 格逐点相同。 -/
theorem agree_run_C0_sW (w : ℕ) (hw : 11 ≤ w) :
    ∀ i, i ≤ 600 → agree (realTM24.run i (C 0)) (realTM24.run i (sW w)) := by
  refine agree_run (C 0) (sW w) (agree_C0_sW_init w hw) ?_ head_bound_C0
  rw [bandWidth_C]; norm_num

/-- `k` 圈步数不超过 `600`（`k ≤ 13`）。 -/
theorem t_le_600 (k : ℕ) (hk : k + 1 < 15) : prefixCost 4 k + 22 * k ≤ 600 := by
  have h1 : prefixCost 4 k ≤ k * 20 := by
    have := prefixCost_le 4 k
    norm_num at this ⊢
    exact this
  omega

/-- **`halts_any_w`（卡面 3）**：`11 ≤ w ⟹` 跑完一圈（`34` 步）状态回 `127`、写回块 `some 1`。 -/
theorem halts_any_w (w : ℕ) (hw : 11 ≤ w) :
    (realTM24.run 34 (sW w)).state = (.inl (.inl (.inr z127)) : Q24) ∧
    readScratchW ((bandOf (realTM24.run 34 (sW w))).drop 6) 4 = some 1 := by
  have hagree := agree_run_C0_sW w hw 34 (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← hagree.1, run34_C0]; rfl
  · rw [← read_block_eq_of_agree _ _ hagree
      (bandWidth_run_ge (C 0) (by rw [bandWidth_C 0]; norm_num) 34)
      (bandWidth_run_ge (sW w) (by rw [bandWidth_sW w (by omega)]; exact hw) 34), run34_C0]
    exact block_C 1 (by norm_num)

/-- **`lap_chain_any_w`（卡面 4）**：`11 ≤ w ⟹` 跑 `k` 圈后状态 `127`、写回块 `some k`，
    对任意 `k`（`k + 1 < 15`）；步数引 `total_aux` 的真归纳。 -/
theorem lap_chain_any_w (w k : ℕ) (hw : 11 ≤ w) (hk : k + 1 < 15) :
    (realTM24.run (prefixCost 4 k + 22 * k) (sW w)).state
        = (.inl (.inl (.inr z127)) : Q24) ∧
      readScratchW
        ((bandOf (realTM24.run (prefixCost 4 k + 22 * k) (sW w))).drop 6) 4 = some k := by
  have hagree := agree_run_C0_sW w hw _ (t_le_600 k hk)
  have hrun : realTM24.run (prefixCost 4 k + 22 * k) (C 0) = C k := total_aux k hk
  refine ⟨?_, ?_⟩
  · rw [← hagree.1, hrun]; rfl
  · rw [← read_block_eq_of_agree _ _ hagree
      (bandWidth_run_ge (C 0) (by rw [bandWidth_C 0]; norm_num) _)
      (bandWidth_run_ge (sW w) (by rw [bandWidth_sW w (by omega)]; exact hw) _), hrun]
    exact block_C k (by omega)

/-! ## §8 实测：`w = 11, 12, 20, 30, 40` 五个带长各跑一圈 -/

#eval [11, 12, 20, 30, 40].map (fun w =>
  let c := realTM24.run 34 (sW w)
  (w,
   decide (c.state = (.inl (.inl (.inr z127)) : Q24)),
   readScratchW ((bandOf c).drop 6) 4,
   readScratchW ((bandOf (C 1)).drop 6) 4))

#eval ([11, 12, 20, 30, 40].all (fun w =>
  decide ((realTM24.run 34 (sW w)).state = (.inl (.inl (.inr z127)) : Q24)) &&
  decide (readScratchW ((bandOf (realTM24.run 34 (sW w))).drop 6) 4 = some 1)))

#eval (bandWidth (sW 11), bandWidth (sW 12), bandWidth (sW 20), bandWidth (sW 30), bandWidth (sW 40))

/-- **带 ≠**：`11 ≠ 12`（两个不同带长确实不同）。 -/
theorem num_eleven_ne_twelve : (11 : ℕ) ≠ 12 := by decide

/-- 五个带长各自一圈后写回块读数都是 `some 1`（`#eval` 的 `decide` 版）。 -/
theorem five_widths_one_lap :
    [11, 12, 20, 30, 40].all (fun w =>
      decide (readScratchW ((bandOf (realTM24.run 34 (sW w))).drop 6) 4 = some 1)) = true := by
  decide

/-! ## §9 公理表 -/

#print axioms sW_band_ok
#print axioms agree_step
#print axioms agree_run
#print axioms bandWidth_le_step
#print axioms bandWidth_run_ge
#print axioms head_bound_C0
#print axioms halts_any_w
#print axioms lap_chain_any_w
#print axioms num_eleven_ne_twelve
#print axioms five_widths_one_lap

/-! ## §10 沿用了什么、哪些是「写死」的（如实账）

**本卡没有改任何已有定理**，只引用：

- `band_ok_C` / `bandWidth_C` / `corridorOK`（`SavitchCapstone`）：`C k` 的带长 `18`、
  走廊真；`sW_band_ok` 只用它的走廊（`corridorOK_sW`），不重证 δ 表。
- `total_aux`（`SavitchLedgerGeneral`）：`k` 圈步数的**真归纳**（`k + 1 < 15`）。
- `prefixCost_le`（`SavitchCapstone`）：`k` 圈步数 `≤ k·20`，用来把 `t` 压进 `600`。

**唯一「写死」的数字**是 `head_bound_C0`：真机 `C 0` 前 `600` 步读头 `≤ 10`
（`#eval` 实测后 `decide` 成定理）。它是对一条具体轨道的一次性计算，**不是对带长 `w` 的枚举**；
带长方向由 `agree_run` 完全一般地处理，无任何 `w` 上的 `decide`/`interval_cases`。

**没有用**的旧写死定理（列出来以便核对，本卡绕开了它们）：

- `band_ok_lap_holds_param`（`BandSuffices`）：`18 ≤ w ≤ 22` 五个点的整圈保持——**未引用**。
- `round24_all`（`SavitchLedgerGeneral`）：`Fin 14` 上对 `k` 的 `decide`——**未引用**。
-/

end BandAnyWidth
end PvsNP
