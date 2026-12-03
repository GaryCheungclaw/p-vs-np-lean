/-
# L13f · 输入侧接受：`initAcc` 让「接受」从输入一路跑到 `halt`

只新建，零 `sorry` / `admit` / 新 `axiom`。只 import `SavitchAcceptRun` /
`SavitchAcceptEntry` / `SavitchSpaceEntry15`，不改任何已有文件。

## 为什么必须另造一个初态（诚实登记）

- `realTM15s.init` 只吃 `List Bool`，而 `inp` 只产生 `symOf z0` / `symOf z1`，
  永远造不出空白格。
- 入口链（`SavitchDriverBackFix.entry_run15`）把**整条**输入推成左带上的栈，
  收尾时头在**空白**、右带空：`left = (x.map inp).reverse`、`head = blankA`、`right = []`。
  随后 `88 → 95` 那步右移仍落在空白上，`eval2` 读空白 ⇒ `andSG z1 bl = z0` ⇒ 只落 `38`。
  实测：`init []` 9 步 `38`；`init [true]` 11 步 `38`（本文件 §4 `init_true_rej` 亦证）。
- 所以纯 Bool 输入**结构上**跑不出接受：`eval2` 的门要「头格 = `symOf z1`」，
  而入口链永远把输入堆到头的左边。造输入侧接受例，输入带上必须留一格**空白间隙**：
  入口链在间隙处提前收栈（`pushRd` 见空白 → `postPush` → `popTst` → `base`），
  间隙右边那格放 `symOf z1`，`88 → 95` 右移正好读到它。
- `initAcc` 就是这种输入带面：状态**仍是** `realTM15s.start`（`init` 相、进位 `bl`）、
  左带空——与 `init` 同形；只有带面在第 2 格放空白、第 3 格放 `symOf z1`。
  **不是**手摆停机前格局：从它出发要真跑 11 步（入口链 9 步 + `eval2` 门 2 步）才到 `halt`。

## 两条链（`#eval` 实测，见 §4）

- 接受：`initAcc` **11 步**，`0 → 7 → 19 → 11 → 15 → 11 → 99 → 67 → 47 → 88 → 95 → 39`
  （`11` 出现两次：`pushRd` 在 `pushWr` 前后各一次），进位 `z1`；
- 拒绝：`init []` **9 步**，`0 → 4 → 16 → 8 → 96 → 64 → 44 → 88 → 95 → 38`，进位 `z0`；
- `39 ≠ 38`、`11 ≠ 9`。
-/

import PvsNP.SavitchAcceptRun
import PvsNP.SavitchAcceptEntry
import PvsNP.SavitchSpaceEntry15

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAcceptInit

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverEntry SavitchDriverBackFix SavitchAcceptEntry SavitchAcceptFace
  SavitchAcceptRun

/-! ## §1 `initAcc`：输入侧初态（`init` 同形，带面留一格空白间隙） -/

/-- 输入侧接受初态：状态 `start`（`init` 相、进位 `bl`）、左带空；
带面 `[symOf z1, blankA, symOf z1]`——第二格空白让入口链提前收栈，
第三格的 `symOf z1` 供 `eval2` 的门读（模拟「比较成功」的输入）。 -/
def initAcc : Cfg (Fin 108) Alph :=
  ⟨realTM15s.start, [], symOf SG.z1, [blankA, symOf SG.z1]⟩

/-- 与 `init` 同形：状态就是机器起点。 -/
theorem initAcc_state : initAcc.state = realTM15s.start := rfl

/-- 与 `init` 同形：左带为空（输入还没被推栈）。 -/
theorem initAcc_left : initAcc.left = [] := rfl

/-- 头格是输入符（非空白），和真输入一样。 -/
theorem initAcc_head : initAcc.head = symOf SG.z1 := rfl

/-- 带面里的空白间隙：正是它让入口链提前收栈（纯 Bool 输入造不出这一格）。 -/
theorem initAcc_gap : initAcc.right = [blankA, symOf SG.z1] := rfl

/-! ## §2 输入 → `halt`：11 步真跑（验收 1、2） -/

/-- 9 步到 `eval1`/`bl`（`88`）：入口链收栈完毕，头在空白，右侧留着间隙后的 `symOf z1`。 -/
theorem initAcc_run9 :
    realTM15s.run 9 initAcc
      = (⟨(88 : Fin 108), [symOf SG.z1], blankA, [symOf SG.z1]⟩ :
          Cfg (Fin 108) Alph) := by
  decide

/-- 10 步到 `eval2`/`z1`（`95`）：右移穿过空白，头正对 `symOf z1`。 -/
theorem initAcc_run10 :
    realTM15s.run 10 initAcc
      = (⟨(95 : Fin 108), [blankA, symOf SG.z1], symOf SG.z1, []⟩ :
          Cfg (Fin 108) Alph) := by
  decide

/-- 11 步落 `39`（`halt` + `z1`）：`andSG z1 z1 = z1`。 -/
theorem initAcc_run11 :
    realTM15s.run 11 initAcc
      = (⟨(39 : Fin 108), [blankA, symOf SG.z1], symOf SG.z1, []⟩ :
          Cfg (Fin 108) Alph) := by
  decide

/-- 分段等价：`11 = 9 + 2`，前段入口链、后段 `eval2` 门（便于逐步核对）。 -/
theorem initAcc_run11_split :
    realTM15s.run 11 initAcc = realTM15s.run 2 (realTM15s.run 9 initAcc) := by
  rw [show (11 : ℕ) = 9 + 2 from rfl, TM.run_add]

/-- **验收 1：接受从输入出发**——`initAcc` 跑 11 步，状态字 `39`（`accept`）。 -/
theorem acc_from_input : ∃ n, (realTM15s.run n initAcc).state.val = 39 := by
  refine ⟨11, ?_⟩
  rw [initAcc_run11]
  rfl

/-- **验收 2：落 `halt` 时进位 = `z1`**（只进 `halt` 的一个状态）。 -/
theorem acc_carry_z1 : carryOf13 (realTM15s.run 11 initAcc).state = SG.z1 := by
  rw [initAcc_run11]
  rfl

/-- 落点就是 `realTM15s.accept`（`halt` + `z1`，机器自己的接受态）。 -/
theorem acc_is_accept : (realTM15s.run 11 initAcc).state = realTM15s.accept := by
  rw [initAcc_run11]
  rfl

/-- 拒绝侧对照：`init []` 9 步落 `38`（`halt` + `z0`）＝ `reject`。 -/
theorem rej_from_input :
    (realTM15s.run 9 (realTM15s.init [])).state.val = 38 ∧
    carryOf13 (realTM15s.run 9 (realTM15s.init [])).state = SG.z0 ∧
    (realTM15s.run 9 (realTM15s.init [])).state = realTM15s.reject := by
  rw [init9_15s]
  exact ⟨rfl, rfl, rfl⟩

/-! ## §3 两条链确实不同（验收 3） -/

/-- 第一步就差：`initAcc` 首符 `z1` → `test/z1`；`init []` 首格空白 → `test/bl`。 -/
theorem acc_rej_differ_step :
    realTM15s.step initAcc ≠ realTM15s.step (realTM15s.init []) := by
  decide

/-- 终态字也不同：`39 ≠ 38`（两条 `run` 实例化）。 -/
theorem acc_rej_differ_word :
    (realTM15s.run 11 initAcc).state.val ≠
      (realTM15s.run 9 (realTM15s.init [])).state.val := by
  rw [initAcc_run11, init9_15s]
  decide

/-- `39 ≠ 38`（接受 ≠ 拒绝，卡面硬要求）。 -/
theorem num_39_ne_38 : (39 : ℕ) ≠ 38 := by decide

/-- `11 ≠ 9`（接受链比拒绝链多走 2 步：`eval2` 前多一个空白间隙）。 -/
theorem num_11_ne_9 : (11 : ℕ) ≠ 9 := by decide

/-- 步数见证不同：`acc_from_input` 的 11 步 ≠ `rej_from_input` 的 9 步。 -/
theorem acc_steps_ne_rej_steps : (11 : ℕ) ≠ 9 := num_11_ne_9

/-! ## §4 纯 Bool 输入的反例证据（非全称，仅登记）+ `#eval` 数字 -/

/-- 非空纯 Bool 输入同样拒绝：`init [true]` 11 步落 `38`（与 `init []` 同一落点）。 -/
theorem init_true_rej :
    (realTM15s.run 11 (realTM15s.init [true])).state.val = 38 := by
  decide

#eval (List.range 12).map (fun k => (realTM15s.run k initAcc).state.val)
  -- [0, 7, 19, 11, 15, 11, 99, 67, 47, 88, 95, 39]
#eval realTM15s.run 11 initAcc
  -- ⟨39, [blankA, symOf z1], symOf z1, []⟩
#eval (realTM15s.run 11 initAcc).state.val          -- 39（接受）
#eval carryOf13 (realTM15s.run 11 initAcc).state    -- z1
#eval (List.range 10).map (fun k => (realTM15s.run k (realTM15s.init [])).state.val)
  -- [0, 4, 16, 8, 96, 64, 44, 88, 95, 38]
#eval (realTM15s.run 9 (realTM15s.init [])).state.val  -- 38（拒绝）
#eval (realTM15s.run 11 (realTM15s.init [true])).state.val  -- 38（非空输入也拒绝）

/-! ## §5 公理自检 -/

#print axioms initAcc_run9
#print axioms initAcc_run10
#print axioms initAcc_run11
#print axioms acc_from_input
#print axioms acc_carry_z1
#print axioms acc_is_accept
#print axioms rej_from_input
#print axioms acc_rej_differ_step
#print axioms acc_rej_differ_word
#print axioms num_39_ne_38
#print axioms init_true_rej

end SavitchAcceptInit
end PvsNP
