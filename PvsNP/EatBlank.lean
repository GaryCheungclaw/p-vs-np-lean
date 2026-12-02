import PvsNP.RoundFullMissA
import PvsNP.StepTMV2Run

/-!
# L7bm · 「吃掉左带首格空白」桥的判定与替代（带等价）

交接卡：`CARD_L7bm_吃空白桥.md`。前情见 `34c94a7`（`RoundFullMissA.lean` 文件头）：
`roundFull_miss_q` 出口左带 `[]`，`roundFull_miss_a` 出口左带 `[none]`，
差恰好一格**显式存下的空白**。

## 判定：不造机（理由）

`TM.move` 只**搬运**格子（`left` 模、`right` 模互推），从不丢弃；配置里
`none` 是显式存下的空白格，`TM.step` 没有任何分支能在不动读头、不动状态的前提下
把 `none :: l` 变成 `l`。而 `haltS` 是 accept（也是 reject），停机配置是
`step` 的不动点（`halt_fixed`）。所以：**不存在 1–2 步（乃至任意步）的
「吃空白」机**；目标应是**带等价**——把「显式空白格」与「隐式空白」视为同一带面。

## 替代：远端口径的带等价 `TapeBlankEq`

`Cfg.left` 是 nearest-first。带语义上「列表尽头之外全是空白」，故两侧带栈
**远端连续的空白**可以任意增删而不改变带面。`trimFar` 正是去掉这层冗余；
`TapeBlankEq` = 状态、读头逐字同 + 两栈 `trimFar` 后相等。
于是 `[none]` 与 `[]` 等价（`trimFar_none_nil`），两路出口归入同一判据
`IsRoundExit`（状态 `haltS`、读头项首 `sep`、左带空白规范形 `[]`）。

与既有 `StepTMV2.SameTape`（逐字带面）的关系：`SameTape` + 同状态 ⇒ `TapeBlankEq`
（`sameTape_to_tapeBlankEq`），即旧的逐字段机器照样能消费新判据。

判据：零 `sorry` / `admit` / 新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace RoundFull

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.ScanMatchV3 PvsNP.SeqTM
open PvsNP.RewindNormalize

/-- 本文件的带字母 `Option V3Sym`（`MatchScanTM.Γ` 与它同名，故消歧）。 -/
abbrev RG : Type := PvsNP.RewindNormalize.Γ

/-! ## 1. 带面等价（远端空白冗余可去） -/

/-- 空白判定：`RG = Option V3Sym` 里 `none` 就是空白。 -/
def isBlank (g : RG) : Bool := g.isNone

@[simp] theorem isBlank_none : isBlank (none : RG) = true := rfl

/-- 去掉带栈「远端」（列表尾 = 远离读头一侧）连续的空白。 -/
def trimFar (l : List RG) : List RG := (l.reverse.dropWhile isBlank).reverse

@[simp] theorem trimFar_nil : trimFar ([] : List RG) = [] := by
  simp [trimFar]

@[simp] theorem trimFar_none_nil : trimFar ([(none : RG)]) = [] := by
  decide

/-! ## 2. 停机不动点：吃空白机不可能 -/

/-- `haltS` 处 `rewindNormTM` 一步不动（accept 即 halt）。 -/
@[simp] theorem halt_fixed (c : Cfg NSt RG) (h : c.state = haltS) :
    rewindNormTM.step c = c := by
  obtain ⟨s, l, a, r⟩ := c
  simp only at h
  subst h
  simp [TM.step, TM.halted, rewindNormTM]

/-! ## 3. 结构 + 等价关系 -/

/-- 带等价：状态、读头逐字同；两侧带栈去远端空白后逐字同。 -/
structure TapeBlankEq {Q : Type} (c c' : Cfg Q RG) : Prop where
  state_eq : c.state = c'.state
  head_eq : c.head = c'.head
  left_eq : trimFar c.left = trimFar c'.left
  right_eq : trimFar c.right = trimFar c'.right

theorem tapeBlankEq_refl {Q} (c : Cfg Q RG) : TapeBlankEq c c :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem tapeBlankEq_symm {Q} {c c' : Cfg Q RG} (h : TapeBlankEq c c') : TapeBlankEq c' c :=
  ⟨h.state_eq.symm, h.head_eq.symm, h.left_eq.symm, h.right_eq.symm⟩

theorem tapeBlankEq_trans {Q} {c c' c'' : Cfg Q RG}
    (h₁ : TapeBlankEq c c') (h₂ : TapeBlankEq c' c'') : TapeBlankEq c c'' :=
  ⟨h₁.state_eq.trans h₂.state_eq, h₁.head_eq.trans h₂.head_eq,
    h₁.left_eq.trans h₂.left_eq, h₁.right_eq.trans h₂.right_eq⟩

/-- 旧的逐字带面桥 + 同状态 ⇒ 带等价（旧机器可直接消费新判据）。 -/
theorem sameTape_to_tapeBlankEq {Q} {c c' : Cfg Q RG}
    (hs : c.state = c'.state) (h : StepTMV2.SameTape c c') : TapeBlankEq c c' :=
  ⟨hs, h.head_eq, by rw [h.left_eq], by rw [h.right_eq]⟩

/-- 规范形：两栈都取 `trimFar`（带面表示唯一化）。 -/
def canonCfg {Q} (c : Cfg Q RG) : Cfg Q RG :=
  ⟨c.state, trimFar c.left, c.head, trimFar c.right⟩

theorem canonCfg_eq_of_tapeBlankEq {Q} {c c' : Cfg Q RG}
    (h : TapeBlankEq c c') : canonCfg c = canonCfg c' := by
  obtain ⟨s, l, a, r⟩ := c
  obtain ⟨s', l', a', r'⟩ := c'
  obtain ⟨hs, hh, hl, hr⟩ := h
  simp only at hs hh hl hr
  subst hs
  simp only [canonCfg, hl, hr, hh]

/-! ## 4. 「吃空白」= 0 步 + 带等价（不是机器） -/

/-- **`eatBlank_run`**：吃空白不做机器步（0 步）——`miss_a` 出口的 `[none]` 与
`miss_q` 出口的 `[]` 带面等价，直接由 `TapeBlankEq` 给出。
（一般 `l ≠ []` 时 `none :: l ≠ l`，见 `trimFar_none_cons`；这里只吃「单独一格」。） -/
theorem eatBlank_run (r : List RG) :
    TapeBlankEq (⟨haltS, [(none : RG)], some V3Sym.sep, r⟩ : Cfg NSt RG)
      (⟨haltS, [], some V3Sym.sep, r⟩ : Cfg NSt RG) := by
  exact ⟨rfl, rfl, trimFar_none_nil, rfl⟩

/-! ## 5. 两路出口统一 -/

/-- 本轮出口的统一判据：状态 `haltS`、读头停在项首 `sep`、左带空白规范形 `[]`。 -/
def IsRoundExit (c : Cfg NSt RG) : Prop :=
  c.state = haltS ∧ c.head = some V3Sym.sep ∧ trimFar c.left = []

/-- 两路出口**都**落在这个判据里（左带 `[]` 与 `[none]` 的差别被吃掉）。 -/
theorem roundFull_exit_unified :
    (∀ r : List RG, IsRoundExit (⟨haltS, [], some V3Sym.sep, r⟩ : Cfg NSt RG)) ∧
    (∀ r : List RG, IsRoundExit (⟨haltS, (none : RG) :: [], some V3Sym.sep, r⟩ : Cfg NSt RG)) := by
  refine ⟨?_, ?_⟩
  · intro r; exact ⟨rfl, rfl, trimFar_nil⟩
  · intro r; exact ⟨rfl, rfl, trimFar_none_nil⟩

/-- **`exit_q_isRoundExit`**：`roundFull_miss_q` 的出口满足统一判据。 -/
theorem exit_q_isRoundExit (k : ℕ) (q q' a : ℕ) (hq : q < 2 ^ k) (hq' : q' < 2 ^ k)
    (ha : a < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : q' ≠ q)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k q' a).tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) (hk : 1 ≤ k) :
    IsRoundExit
      ((rewindNormTM).run (k + 1)
        (enterNorm ((roundTM k q a hkey).run (wN k + 1 + (k + 2))
          (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))))) := by
  rw [roundFull_miss_q k q q' a hq hq' ha hkey hne l a0 r hlen hgood hleft hhead hright hk]
  exact ⟨rfl, rfl, trimFar_nil⟩

/-- **`exit_a_isRoundExit`**：`roundFull_miss_a` 的出口满足统一判据。 -/
theorem exit_a_isRoundExit (k : ℕ) (q a a' : ℕ) (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : a' ≠ a)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k q a').tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) :
    IsRoundExit
      ((rewindNormTM).run 2
        (enterNorm ((roundTM k q a hkey).run (wN k + 1 + (2 * k + 3))
          (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))))) := by
  rw [roundFull_miss_a k q a a' hq ha ha' hkey hne l a0 r hlen hgood hleft hhead hright]
  exact ⟨rfl, rfl, trimFar_none_nil⟩

end RoundFull
end PvsNP

/-! ## 公理体检 -/

#print axioms PvsNP.RoundFull.roundFull_exit_unified
#print axioms PvsNP.RoundFull.canonCfg_eq_of_tapeBlankEq
#print axioms PvsNP.RoundFull.eatBlank_run
