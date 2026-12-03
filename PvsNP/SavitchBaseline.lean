/-
# L12n · 基线机器定稿（一页纸）：`realTM15p` 的「已证 / 未证」

本文件**只新建**，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
作用：把散在 20 个文件里的东西钉成一页——基线是哪台、证了什么、还差什么。
全部 `#check` 只读，不重证；凡未证的一律写进文末「未证清单」，**不冒充已证**。

来源模块：
- `SavitchPopAlignFix`（`realTM15p`）· `SavitchEntryAligned`（入口）
- `SavitchClearStackRun` / `SavitchLoopBodyRun` / `SavitchAscendRun`（段 run，机器为 `realTM15`，
  与 `realTM15p` 只差 `postPush` 一臂，见 `delta15p_eq_delta15_elsewhere`）
- `SavitchZipper`（`Zip` / `pushWr_zip`）· `SavitchSpecGeneral`（规格层）· `SavitchSpecBridge`（`evalDbl` 桥）
- `SavitchHaltReach`（halt 面）· `SavitchSpaceEntry15`（入口空间精确）· `SavitchEnc13b`（编码对齐）
- `SavitchSpecCost`（calls 上界）
-/

import PvsNP.SavitchPopAlignFix
import PvsNP.SavitchEntryAligned
import PvsNP.SavitchClearStackRun
import PvsNP.SavitchLoopBodyRun
import PvsNP.SavitchAscendRun
import PvsNP.SavitchZipper
import PvsNP.SavitchSpecGeneral
import PvsNP.SavitchSpecBridge
import PvsNP.SavitchHaltReach
import PvsNP.SavitchSpaceEntry15
import PvsNP.SavitchEnc13b
import PvsNP.SavitchSpecCost

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchBaseline

/-! ## §1 基线定义（一台机器） -/

/-- **基线机器**：`realTM15p`（27 相 × 4 进位 = `Fin 108` 状态，`Alph` 二元带）。 -/
def baseline : TM (Fin 108) SavitchRealTM.Alph := SavitchPopAlignFix.realTM15p

#check SavitchPopAlignFix.realTM15p
#check baseline

/-! ## §2 已证清单 · 块一：入口（`init` → `push` 完，带面 `|x|+1`） -/

#check SavitchEntryAligned.entry_popRd
#check SavitchEntryAligned.entry_empty_base
#check SavitchSpaceEntry15.space_entry15_exact

/-! ## §3 已证清单 · 块二：段 run（逐步合成的 `run n` 等式） -/

#check SavitchClearStackRun.clear_stack_run
#check SavitchLoopBodyRun.loop_body_run
#check SavitchAscendRun.ascend_run

/-! ## §4 已证清单 · 块三：编码（`Zip` 拉链 / `enc13b` 与外段相容） -/

#check SavitchZipper.pushWr_zip
#check SavitchZipper.ofCfg_toCfg
#check SavitchEnc13b.enc13b_eq_enc13_elsewhere

/-! ## §5 已证清单 · 块四：规格层（`reachZ` ⟺ 路径；`evalDbl` 桥；calls 代价） -/

#check reachZ_iff_path
#check evalDbl_iff_reachZ0
#check calls_le_pow

/-! ## §6 已证清单 · 块五：停机面（永不从 `init` 停；`halt` 从 `eval2` 进） -/

#check SavitchHaltReach.run15_never_halt
#check SavitchHaltReach.halt_has_entry

/-! ## §7 数字（状态 / 相位 / 一个具体值），带 `≠` -/

#eval (Fintype.card (Fin 108))          -- 108：状态数
#eval (Fintype.card (Fin 108) / 4)      -- 27 ：相位数（27 × 4 进位）
#eval (2 * 1 + 6)                       -- 8  ：一个具体步数/带面值

/-- `108`（状态）不是 `27`（相位）：两个数不是一回事。 -/
theorem states_ne_phases : (108 : ℕ) ≠ 27 := by decide

/-- `8` 不是 `7`：具体值不能糊成相邻整数。 -/
theorem eight_ne_seven : (8 : ℕ) ≠ 7 := by decide

/-- 账本自洽：`108 = 27 × 4`（字面）。 -/
theorem states_eq_phases_times_carry :
    Fintype.card (Fin 108) = 27 * 4 := by decide

/-! ## §8 公理表（只允许 `propext / Classical.choice / Quot.sound`） -/

#print axioms SavitchEntryAligned.entry_popRd
#print axioms SavitchClearStackRun.clear_stack_run
#print axioms SavitchZipper.pushWr_zip
#print axioms reachZ_iff_path
#print axioms SavitchHaltReach.run15_never_halt
#print axioms states_ne_phases

end SavitchBaseline
end PvsNP

/-
## §9 未证清单（缺口 → 现状 → 下一步）

1. **深度语义（test / descend 无 `k` 判据）**
   缺口：`test` / `descend` 的 δ 只看相位与进位，状态空间里**没有第三个字段存 `k`**
   （`Fintype.card (Fin 108) = 27 × 4`，见 §7），故「递归深度 ≤ k」在机器上无判据。
   现状：`SavitchDecFixed` 的 `decFixed` 已有深度上界，但**尚未接进 δ / 整机 run**。
   下一步：把 `decFixed` 的界与 `descend` 计数段对齐，证明「机器实际深度 ≤ k」。

2. **接受面（halt 只从 eval2 进，eval1 无入边）**
   缺口：`SavitchHaltReach` 已证 `halt` 的入边只来自 `eval2`，`eval1` 没有入边
   （`delta15_no_eval1`）；即「拒绝分支」在当前 δ 下不可达。
   现状：接受面偏一侧，只有 `eval2` 能到 `halt`。
   下一步：补 `eval1 → halt`（或明确的拒绝出口），再证「接受 ⟺ 规格真」。

3. **编码对齐（`Zip` 严格版只验了 `pushWr`；其余边未在 `Zip` 下重跑）**
   缺口：`SavitchZipper` 的 `Zip`（左/头/右显式）只在 `pushWr_zip` / `pushWr_zip_step`
   上做过严格对齐；`popRd` / `back` / `bkShift` 等边仍在 `enc13` 表述下证。
   现状：段 run 与拉链编码是**两套表述**，交叉只覆盖 `pushWr` 一条边。
   下一步：把段 run 的每条边在 `Zip` 下重述一遍并对齐（`ofCfg_toCfg` 作往返）。

4. **整机 run 级闭环（单圈拼起来了，但「整机 = 规格判定器」没证）**
   缺口：入口（§2）、清栈/圈体/上升段（§3）都是**分段** `run` 等式；
   尚无一条 `realTM15p.run (T x) (init x) = ⟨halt, …⟩ ⟺ evalDbl … = true` 的总定理。
   现状：分段齐了，总线未接。
   下一步：按 L12l 的 `calls` 上界（§5）给 `T`，把各段首尾相接，证整机判定 ⟺ 规格
   （这一步若真做出来才改写本清单，当前记为未证）。

5. **`realTM15` 与 `realTM15p` 的段定理搬运**
   缺口：§3 三条段定理的机器是 `realTM15`（`postPush` 旧臂），基线 `realTM15p` 只差该臂。
   现状：有 `delta15p_eq_delta15_elsewhere`，但段定理**尚未逐条搬运**成 `realTM15p` 版本。
   下一步：在段前提里加「不经过 `.p11 .postPush`」，用 `elsewhere` 逐条改写。
-/
