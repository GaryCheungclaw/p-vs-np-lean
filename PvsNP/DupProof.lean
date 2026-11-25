import PvsNP.DupTM

/-!
# 一元加倍机：可达性证明

用可达闭包 `Reaches` 陈述，避免先算步数（步数上界另证）。
⚠️ **主定理 `dupTM_reaches_two_a`（从 `1^a` 的空白左端出发必到接受态）还没证**，本文件目前只有
停机/单步引理。原计划证的东西是：从 `1^a` 的空白左端出发，必然到达接受态，
且带上 `1` 与 `X` 的总个数是 `2a`。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Relation

/-- 单步关系。 -/
def DupStep (c c' : Cfg (Fin 6) Γ₄) : Prop := dupTM.step c = c'

/-- 单步可达闭包。 -/
def Reaches (c c' : Cfg (Fin 6) Γ₄) : Prop := ReflTransGen DupStep c c'

namespace DupProof

theorem halted_0 (l : List Γ₄) (g : Γ₄) (r : List Γ₄) :
    ¬ dupTM.halted ⟨⟨0, by decide⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [dupTM])

theorem halted_1 (l : List Γ₄) (g : Γ₄) (r : List Γ₄) :
    ¬ dupTM.halted ⟨⟨1, by decide⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [dupTM])

theorem halted_2 (l : List Γ₄) (g : Γ₄) (r : List Γ₄) :
    ¬ dupTM.halted ⟨⟨2, by decide⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [dupTM])

theorem halted_3 (l : List Γ₄) (g : Γ₄) (r : List Γ₄) :
    ¬ dupTM.halted ⟨⟨3, by decide⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [dupTM])

/-- 状态 0、非空符号：右移，符号不变。 -/
theorem step0_right {g : Γ₄} (hg : g ≠ 0) (l r : List Γ₄) :
    dupTM.step (Cfg.mk ⟨0, by decide⟩ l g r) =
      Cfg.mk ⟨0, by decide⟩ (g :: l) (r.headD 0) r.tail := by
  have hnh := halted_0 l g r
  simp only [TM.step, if_neg hnh, dupTM, hg, if_false, TM.move]
  cases r <;> rfl

end DupProof

end PvsNP
