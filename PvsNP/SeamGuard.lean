import PvsNP.T9Total
import PvsNP.T9Loop5

/-!
# 接缝守卫（Seam Guard）

## 为什么要这个文件

`TM.seq` / `TM.run` **只要求上一段进接受态**，从不检查出口带子的**形状**。于是
「看起来能接、其实接不上」的组合不会报错，只会**静默算错**。

本文件把这个现象变成**定理**，并给已发现的破接缝（`T9Total` 的 `oneStep ▸ phase12` 轮次接缝）
加一道机器可查的守卫。

三块内容：

* §0 通用：`TapeEq`（带子逐字相等）、`TM.seq` 的交接步**是带子瞎子**（不看形状、无拒绝路径）、
  以及「接错的接缝不会被拦下」；
* §1 T9 具体：出口带子**不是任何**轮入口的带子（任意参数都不行），所以把出口硬注入成
  下一轮入口之后，机器虽然站在合法入口状态上，带子已经不是任何「轮」；
* §2 把上面两条接到真跑上（`joinTM ▸ joinTM`，第 `roundSteps + 1` 步 = 交接点）；
* §3 实测（`#eval` 量形状）；
* §4 对照 `T9Loop5` 的安全接缝（`t9loop5_seam_tape`）。

判据：零 sorry、零 admit、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace SeamGuard

open PvsNP
open PvsNP.Lookup (ΓL z o s x w)
open PvsNP.ChainJoin (Qjoin joinTM inject)

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000

/-! ## 0. 通用：`seq` 没有形状检查

接缝的两半各自可能都对，但**接口**是一个等式，`TM.seq` 不去查它。下面三条把这个说清楚：

* `seq_bridge_blind`：交接转移的像只依赖读头符号，**与带子无关** —— 机器层面没有「形状不对就
  拒绝」这个可能；
* `seq_bridge_tape`：交接步只换状态，带子三样**逐字不动**（所以接错的带子会原封不动进下一段）；
* `seq_handoff_not_entry`：若这条带子不属于任何合法入口，则交接之后仍不属于 —— 复合机照样跑。
-/

/-- 接缝形状：两个格局的**带子**逐字相等（状态不管；接缝只谈带子）。 -/
structure TapeEq {Q Q' Γ : Type} (c : Cfg Q Γ) (d : Cfg Q' Γ) : Prop where
  left_eq : c.left = d.left
  head_eq : c.head = d.head
  right_eq : c.right = d.right

theorem tapeEq_iff {Q Q' Γ : Type} (c : Cfg Q Γ) (d : Cfg Q' Γ) :
    TapeEq c d ↔ c.left = d.left ∧ c.head = d.head ∧ c.right = d.right :=
  ⟨fun h => ⟨h.left_eq, h.head_eq, h.right_eq⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem tapeEq_refl {Q Γ : Type} (c : Cfg Q Γ) : TapeEq c c := ⟨rfl, rfl, rfl⟩

theorem TapeEq.symm {Q Q' Γ : Type} {a : Cfg Q Γ} {b : Cfg Q' Γ}
    (h : TapeEq a b) : TapeEq b a :=
  ⟨h.left_eq.symm, h.head_eq.symm, h.right_eq.symm⟩

theorem TapeEq.trans {Q Q' Q'' Γ : Type} {a : Cfg Q Γ} {b : Cfg Q' Γ} {c : Cfg Q'' Γ}
    (h1 : TapeEq a b) (h2 : TapeEq b c) : TapeEq a c :=
  ⟨h1.left_eq.trans h2.left_eq, h1.head_eq.trans h2.head_eq,
    h1.right_eq.trans h2.right_eq⟩

/-- **`seq` 的交接转移是「带子瞎子」**：接受态上的 `δ` 只返回 `(N.start, a, stay)`，
    完全不含带子信息 —— 所以机器**不可能**因为形状不对而拒绝。 -/
theorem seq_bridge_blind {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ Γ) (N : TM Q₂ Γ) (a : Γ) :
    (M.seq N).δ (Sum.inl M.accept) a = (Sum.inr N.start, a, Dir.stay) :=
  TM.seq_delta_accept M N a

/-- **交接步只换状态**：带子三样逐字不动（`stay`）。 -/
theorem seq_bridge_tape {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ Γ) (N : TM Q₂ Γ) (l : List Γ) (a : Γ) (r : List Γ) :
    TapeEq ((M.seq N).step ⟨Sum.inl M.accept, l, a, r⟩)
      ⟨(Sum.inr N.start : Q₁ ⊕ Q₂), l, a, r⟩ := by
  rw [TM.seq_step_accept]
  exact tapeEq_refl _

/-- **接错的接缝不会被拦下**：若一条带子不属于任何合法入口（`E` 里没有同带子的格局），
    那么交接之后复合机也不在 `E` 里 —— 它会带着这条带子一路跑下去，中间没有任何报错。 -/
theorem seq_handoff_not_entry {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ Γ) (N : TM Q₂ Γ) (l : List Γ) (a : Γ) (r : List Γ)
    (E : Set (Cfg (Q₁ ⊕ Q₂) Γ))
    (h : ∀ e ∈ E, ¬ TapeEq (⟨(Sum.inr N.start : Q₁ ⊕ Q₂), l, a, r⟩ : Cfg (Q₁ ⊕ Q₂) Γ) e) :
    (M.seq N).step ⟨Sum.inl M.accept, l, a, r⟩ ∉ E := by
  rw [TM.seq_step_accept]
  intro hmem
  exact h _ hmem (tapeEq_refl _)

/-! ## 1. T9 接缝：出口带子不是任何轮入口的带子

`T9Total.roundOut_right_no_sep` 已证：轮入口右文里第一个 `s` 之前**正好一个** `z`，
轮出口右文里第一个 `s` 之前**至少两个** `z`。下面把它抬成两条守卫：

* `roundOut_right_ne_anyRoundIn_right`：右文层 —— 任意参数都不等；
* `roundOut_tape_ne_roundIn`：整条带子 —— 不等。
-/

open PvsNP.T9Total (roundIn roundOut roundTM roundSteps round_run_state preS
  roundOut_right_no_sep)

/-- **守卫（右文）**：T9 一轮的出口右文 ≠ **任何**参数下的轮入口右文。 -/
theorem roundOut_right_ne_anyRoundIn_right
    (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    (roundOut W q m k a v A L R6).right ≠ (roundIn W' q' m' k' a' v' A' L' R6').right := by
  intro h
  obtain ⟨h1, h2⟩ :=
    roundOut_right_no_sep W q m k a v A L R6 W' q' m' k' a' v' A' L' R6'
  have hc : (preS (roundOut W q m k a v A L R6).right).count (z : ΓL)
      = (preS (roundIn W' q' m' k' a' v' A' L' R6').right).count (z : ΓL) := by rw [h]
  have h2' : 2 ≤ (preS (roundIn W' q' m' k' a' v' A' L' R6').right).count (z : ΓL) :=
    hc ▸ h2
  omega

/-- **守卫（带子层）**：T9 一轮的出口带子 ≠ **任何**参数下的轮入口带子。 -/
theorem roundOut_tape_ne_roundIn
    (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    ¬ TapeEq (roundOut W q m k a v A L R6) (roundIn W' q' m' k' a' v' A' L' R6') :=
  fun h => roundOut_right_ne_anyRoundIn_right W q m k a v A L R6 W' q' m' k' a' v' A' L' R6'
    h.right_eq

/-! ## 2. 接到真跑上：`joinTM ▸ joinTM` 的交接点不在任何「轮」上

`twoRound = joinTM.seq joinTM` 是「把一轮的出口硬注入成下一轮入口」的机器版。
它在第 `roundSteps + 1` 步完成交接：状态进 `roundTM.start`（**合法入口状态**），
带子却是上一轮的出口带子（**不是**任何轮的入口带子）。所以从这一刻起，机器在跑一台
不存在的轮 —— 而且到死都不会报错。
-/

/-- 两轮机在一般参数下的入口（`joinTM ▸ joinTM`）。 -/
def twoRoundInG (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (Qjoin ⊕ Qjoin) ΓL :=
  ⟨Sum.inl (roundIn W q m k a v A L R6).state, (roundIn W q m k a v A L R6).left,
    (roundIn W q m k a v A L R6).head, (roundIn W q m k a v A L R6).right⟩

/-- `roundTM.accept` 逐字（`TM.seq` 判交接用）。 -/
theorem roundTM_accept_eq : roundTM.accept = Sum.inr (Sum.inr (Sum.inr (1 : Fin 3))) := rfl

/-- `roundTM.reject` 逐字。 -/
theorem roundTM_reject_eq : roundTM.reject = Sum.inr (Sum.inr (Sum.inr (2 : Fin 3))) := rfl

/-- **入口状态就是 `roundTM.start`**：轮入口唯一的「状态」合法，错的只有带子。 -/
theorem roundIn_state_eq_start (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundIn W q m k a v A L R6).state = roundTM.start := rfl

/-- 第一段（`roundSteps` 步）里，两轮机与 `roundTM` 完全同步。 -/
theorem twoRound_run_first (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    T9Total.twoRound.run (roundSteps W q m k a v A) (twoRoundInG W q m k a v A L R6)
      = ⟨Sum.inl (roundOut W q m k a v A L R6).state,
          (roundOut W q m k a v A L R6).left, (roundOut W q m k a v A L R6).head,
          (roundOut W q m k a v A L R6).right⟩ := by
  have h := TM.seq_run_inl_from (M := roundTM) (N := roundTM)
    (roundIn W q m k a v A L R6) (roundSteps W q m k a v A) ?_
  · rw [show roundTM.seq roundTM = T9Total.twoRound from rfl] at h
    simp only [twoRoundInG]
    rw [h, T9Total.round_run W q m k a v A L R6 hq haW hv hk hm hA]
  · intro i hi
    have hs := round_run_state W q m k a v A L R6 hq haW hv hk hm hA i hi
    exact ⟨fun he => hs.1 (he.trans roundTM_accept_eq),
           fun he => hs.2 (he.trans roundTM_reject_eq)⟩

/-- **交接点**：第 `roundSteps + 1` 步，状态换成 `roundTM.start`，带子 = 上一轮出口。 -/
theorem twoRound_run_handoff (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    T9Total.twoRound.run (roundSteps W q m k a v A + 1) (twoRoundInG W q m k a v A L R6)
      = ⟨(Sum.inr roundTM.start : Qjoin ⊕ Qjoin),
          (roundOut W q m k a v A L R6).left, (roundOut W q m k a v A L R6).head,
          (roundOut W q m k a v A L R6).right⟩ := by
  rw [TM.run_succ (M := T9Total.twoRound) (roundSteps W q m k a v A),
    twoRound_run_first W q m k a v A L R6 hq haW hv hk hm hA]
  exact TM.seq_step_accept roundTM roundTM _ _ _

/-- **守卫（T9 接缝 · 机器版）**：硬注入之后，两轮机**不站在任何「轮入口」上**。

状态是合法的（`roundTM.start`），但带子不是任何参数下的轮入口带子，
所以此后 `run` 的每一步都不属于任何轮 —— 静默算错，机器不报错。 -/
theorem twoRound_handoff_not_any_entry (W q m k a v : ℕ) (A : List (ℕ × Bool))
    (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W)
    (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    T9Total.twoRound.run (roundSteps W q m k a v A + 1) (twoRoundInG W q m k a v A L R6)
      ≠ ⟨Sum.inr (roundIn W' q' m' k' a' v' A' L' R6').state,
          (roundIn W' q' m' k' a' v' A' L' R6').left,
          (roundIn W' q' m' k' a' v' A' L' R6').head,
          (roundIn W' q' m' k' a' v' A' L' R6').right⟩ := by
  rw [twoRound_run_handoff W q m k a v A L R6 hq haW hv hk hm hA]
  intro h
  exact roundOut_right_ne_anyRoundIn_right W q m k a v A L R6 W' q' m' k' a' v' A' L' R6'
    (congrArg (fun c : Cfg (Qjoin ⊕ Qjoin) ΓL => c.right) h)

/-! ## 3. 实测（先量形状，再写定理）

`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`（和 `T9Total` §4 同一组）：入口右文第一个 `s` 前 **1** 个 `z`，
出口 **2** 个；交接点状态确实是 `roundTM.start`，带子却原样是出口带子。
-/

/-- 符号名（`z=0 o=1 s=2 x=3 w=4`）。 -/
def sn (c : ΓL) : String :=
  match c with
  | 0 => "z" | 1 => "o" | 2 => "s" | 3 => "x" | 4 => "w" | 5 => "y" | _ => "t"

def tp (l : List ΓL) : String := String.intercalate " " (l.map sn)

#eval s!"入口 preS 的 z 个数 = {(preS (roundIn 5 1 2 1 3 2 [] [] []).right).count (z : ΓL)}"
#eval s!"出口 preS 的 z 个数 = {(preS (roundOut 5 1 2 1 3 2 [] [] []).right).count (z : ΓL)}"
#eval s!"交接点 (t=264) state = roundTM.start ? {(decide (((T9Total.twoRound.run (roundSteps 5 1 2 1 3 2 [] + 1) (twoRoundInG 5 1 2 1 3 2 [] [] [])).state == (Sum.inr roundTM.start : Qjoin ⊕ Qjoin))))}"
#eval s!"交接点 (t=264) tape = {tp ((T9Total.twoRound.run (roundSteps 5 1 2 1 3 2 [] + 1) (twoRoundInG 5 1 2 1 3 2 [] [] [])).left.reverse)} <{tp [(T9Total.twoRound.run (roundSteps 5 1 2 1 3 2 [] + 1) (twoRoundInG 5 1 2 1 3 2 [] [] [])).head]}> {tp ((T9Total.twoRound.run (roundSteps 5 1 2 1 3 2 [] + 1) (twoRoundInG 5 1 2 1 3 2 [] [] [])).right)}"
#eval s!"再跑 20 步（垃圾还会被继续写）= {tp ((T9Total.twoRound.run (roundSteps 5 1 2 1 3 2 [] + 1 + 20) (twoRoundInG 5 1 2 1 3 2 [] [] [])).left.reverse)} <{tp [(T9Total.twoRound.run (roundSteps 5 1 2 1 3 2 [] + 1 + 20) (twoRoundInG 5 1 2 1 3 2 [] [] [])).head]}> {tp ((T9Total.twoRound.run (roundSteps 5 1 2 1 3 2 [] + 1 + 20) (twoRoundInG 5 1 2 1 3 2 [] [] [])).right)}"
#eval s!"出口带子里的 z 总数 = {((roundOut 5 1 2 1 3 2 [] [] []).right).count (z : ΓL)}"

/-- **接缝契约（正面）**：若出口带子逐字等于 `N` 的入口带子，则交接点**就是** `N` 的入口
    （只差状态包装）。这是能往下接的形状 —— 与上面的 `seq_handoff_not_entry` 互为对照。 -/
theorem seq_handoff_tape_eq_entry {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ Γ) (N : TM Q₂ Γ) (c : Cfg Q₁ Γ) (d : Cfg Q₂ Γ)
    (hacc : c.state = M.accept) (h : TapeEq c d) :
    ((M.seq N).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩).left = d.left
      ∧ ((M.seq N).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩).head = d.head
      ∧ ((M.seq N).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩).right = d.right := by
  rw [hacc, TM.seq_step_accept]
  exact ⟨h.left_eq, h.head_eq, h.right_eq⟩

/-! ## 4. 对照：安全的接缝长什么样（`T9Loop5` 的 `cg_seam`）

审计说「`T9Loop5` 那条线是安全的」，这里把它变成本文件里可查的一条：`T9Loop5` 的
轮出口带子（`dg1`）**逐字等于**下一轮入口带子（`cg1 W q src src`）。 -/

/-- **安全对照**：`T9Loop5` 的出口带子 = 下一轮入口带子（引用 `T9D.cg_seam`）。 -/
theorem t9loop5_seam_tape (W q mir src : ℕ) (L R : List ΓL) :
    TapeEq (T9D.dg1 W q mir src L R) (T9D.cg1 W q src src L R) := by
  have h := T9D.cg_seam W q mir src L R
  exact ⟨congrArg (fun c => c.left) h, congrArg (fun c => c.head) h,
    congrArg (fun c => c.right) h⟩

end SeamGuard
end PvsNP

#print axioms PvsNP.SeamGuard.seq_bridge_blind
#print axioms PvsNP.SeamGuard.seq_bridge_tape
#print axioms PvsNP.SeamGuard.seq_handoff_not_entry
#print axioms PvsNP.SeamGuard.roundOut_right_ne_anyRoundIn_right
#print axioms PvsNP.SeamGuard.roundOut_tape_ne_roundIn
#print axioms PvsNP.SeamGuard.twoRound_run_first
#print axioms PvsNP.SeamGuard.twoRound_run_handoff
#print axioms PvsNP.SeamGuard.twoRound_handoff_not_any_entry
#print axioms PvsNP.SeamGuard.seq_handoff_tape_eq_entry
#print axioms PvsNP.SeamGuard.t9loop5_seam_tape
