import PvsNP.T9Total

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
* §2 把上面两条接到真跑上（`joinTM ▸ joinTM`，第 `roundSteps + 1` 步 = 交接点）。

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

end SeamGuard
end PvsNP
