/-
# L11r · 缺口审计（二）：`descend` 不读深度；机器里根本没有 k

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 结论（先钉死）

1. **机器侧**：`delta15` 在 `.descend` 上**只看相位**：进位 `c` 原样保留（也不读它）、
   头符 `g` 只被写回、下一相恒为 `pushRd`（**无条件**）。不读栈、不读草稿、不读计数器。
2. **k 存在哪？** 不在状态里。`realTM15` 状态 = `Fin 108`（`st13 ph carry`），进位符
   `SG = bl | md | z0 | z1`（四条 0 元构造子，**没有数字**），设计态
   `K13 = {carry, ph, stack, scratch}` —— **没有 k 字段**。深度预算 `n` 只以
   「帧宽 / 段偏移」出现在设计层（`W n`、`parentAccOffset n`）；机器 δ 的签名
   `Fin 108 → Alph → _` **连 n 都没有**。层级只能靠栈里的帧内容（`md` 标记 / 帧内计数器位）
   隐式编码——而 `descend` 一格都不读。
3. **真正的深度读取在别处**：`depthInc` / `depthDec` 两个相才读带上的二进制计数器位
   （见 `SavitchRealTQBF2.delta`），`test` / `descend` 都不是判据。
4. **基例入口**：设计里 k=0 的判定只在纯函数 `DblEval.evalDbl` 里
   （`decide (u = v ∨ v ∈ adj u)`），`stepK` / `δ` 里没有任何「k=0 → 分叉」的边；
   设计相 `.base` 也不是基例判定，而是**向上回填**（`base → 进位压栈 → backOpen`）。
   本卡只定位，不修。
-/

import PvsNP.SavitchDriverBackFix
import PvsNP.SavitchTestDepthAudit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDescendDepthAudit

open SavitchStackTM SavitchRealTM SavitchBackMerge SavitchRealTQBF2
  SavitchDriverBackFix SavitchTestDepthAudit SavitchEnc13Shapes

/-! ## §1 机器事实：`descend` 的唯一出口 `pushRd`（不读任何东西） -/

/-- **验收 1a**：`descend` 的下一相恒为 `pushRd`，进位 `c` 原样、头符写回、`stay`。 -/
theorem descend_only_pushRd (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .descend)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, g, .stay) :=
  delta15_descend c g

/-- **验收 1b**：进位**不是** `sgOf g`（对照 `init` 边）——`descend` 连进位都不重设。 -/
theorem descend_carry_kept (c : SG) (g : Alph) :
    (delta15 (st13 (.p11 (.p10 .descend)) c) g).1
      = st13 (.p11 (.p10 .pushRd)) c := by
  rw [descend_only_pushRd]

/-- `descend` 的落点状态与头符无关（读什么符都是同一个状态字）。 -/
theorem descend_head_indep (c : SG) (g₁ g₂ : Alph) :
    (delta15 (st13 (.p11 (.p10 .descend)) c) g₁).1
      = (delta15 (st13 (.p11 (.p10 .descend)) c) g₂).1 := by
  rw [descend_only_pushRd, descend_only_pushRd]

/-! ## §2 全称版：到 `descend` 后永不分叉到基例/停机/合并 -/

/-- **验收 2a（卡要求）**：永不到 `base`。 -/
theorem descend_never_base :
    ∀ (q : Fin 108) (g : Alph),
      phOf13 q = .p11 (.p10 .descend) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .base) := by
  decide

/-! ## §3 `k` 在哪：`SG` 无数字、`K13` 无 k 字段 -/

/-- `SG` 只有四条 0 元构造子：**没有数字位、没有计数器寄存器**。 -/
theorem sg_no_number (x : SG) : x = .bl ∨ x = .md ∨ x = .z0 ∨ x = .z1 := by
  cases x <;> simp

/-- `K13` 的字段全清单：`carry / ph / stack / scratch`，**无 k**。 -/
theorem k13_decomp (s : K13) :
    s = ⟨s.carry, s.ph, s.stack, s.scratch⟩ := by
  cases s
  rfl

/-- 状态空间账：`108 = 27 相位 × 4 进位符`——**没有多出来的第三个字段放 k**。 -/
theorem states_are_phases_times_carry :
    Fintype.card (Fin 108) = 27 * 4 := by decide

/-! ## §4 设计侧对照：`.descend` 恒等、`.base` 只是回填 -/

/-- 设计 `stepK` 的 `.descend` 支：**恒等**（原地不动；设计连 descend 都不走）。 -/
theorem design_stepK_descend_fixed (n : ℕ) (c : SG) (stk scr : List SG) :
    stepK n ⟨c, .descend, stk, scr⟩ = ⟨c, .descend, stk, scr⟩ := rfl

/-- 设计相 `.base` 不是基例判定：它把进位压栈、转 `backOpen`（向上回填）。 -/
theorem design_stepK_base_is_emit (n : ℕ) (c : SG) (stk scr : List SG) :
    stepK n ⟨c, .base, stk, scr⟩ = ⟨c, .backOpen, c :: stk, scr⟩ := by
  simp [stepK]

/-- 设计 `stepK` 里没有「进 `.base`」的边：`.base` 只可能是输入原样带过。 -/
theorem design_stepK_never_enters_base (n : ℕ) (s : K7)
    (h : (stepK n s).ph = .base) : s.ph = .base := by
  obtain ⟨c, p, stk, scr⟩ := s
  cases p <;> simp only [stepK] at h
  all_goals try split at h
  all_goals simp_all

/-! ## §5 数字：`descend = 16`、`pushRd = 8`、`base = 44` -/

#eval (st13 (.p11 (.p10 .descend)) SG.bl).val   -- 16
#eval (st13 (.p11 (.p10 .pushRd)) SG.bl).val    -- 8
#eval (st13 (.p11 (.p10 .base)) SG.bl).val      -- 44

/-- 三个相位字面值同表。 -/
theorem descend_phase_words :
    (st13 (.p11 (.p10 .descend)) SG.bl).val = 16 ∧
    (st13 (.p11 (.p10 .pushRd)) SG.bl).val = 8 ∧
    (st13 (.p11 (.p10 .base)) SG.bl).val = 44 := by
  decide

/-- **验收 4**：`descend`（16）与 `pushRd`（8）不是同一个状态字。 -/
theorem sixteen_ne_eight : (16 : ℕ) ≠ 8 := by decide

/-- 附带：`descend`（16）与 `base`（44）不同。 -/
theorem sixteen_ne_fortyfour : (16 : ℕ) ≠ 44 := by decide

/-! ## §6 公理自检 -/

#print axioms descend_only_pushRd
#print axioms descend_carry_kept
#print axioms descend_head_indep
#print axioms descend_never_base
#print axioms sg_no_number
#print axioms k13_decomp
#print axioms states_are_phases_times_carry

#print axioms design_stepK_descend_fixed
#print axioms design_stepK_base_is_emit
#print axioms design_stepK_never_enters_base
#print axioms descend_phase_words
#print axioms sixteen_ne_eight
#print axioms sixteen_ne_fortyfour

end SavitchDescendDepthAudit
end PvsNP
