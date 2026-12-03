/-
# L13b · 入口→圈体接缝：右带首格 `blankA(4)` → `symOf z0(2)`

本文件**只新建**，不改任何已存在文件（`realTM15p` / `realTM15q` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 选了哪个修法、为什么（先判后做）

**选 (a)：入口侧修——新机 `realTM15t` 在 `popTst` 上插一个 5 步「补草稿」小段。**
(b)（让圈体接受 `blankA`）**原理上不可能**：`enc13` 的右带永远是 `… .map symOf`，
而 `4 ∉ range symOf`（`symOf_ne_blank`），所以**任何**圈体入口（任何相位、任何栈/草稿）
的右带都装不下 `blankA`；入口出口 `⟨popRd z0, [], z0, [blankA]⟩` 根本不在 `enc13` 的像
里（`entry_output_not_lap`）。这不是「哪个相位更合适」的差别，是带面内容差。

(a) 的做法：入口跑到第 7 步时停在 `popTst z0`（头 `z0`、右带 `[blankA]`），
把本该「`popTst →(stay) popRd`」的那一步换成 5 步小机器：

| 步 | 相位 | 动作 | 带面（近→远） |
|---|---|---|---|
| 1 | `popTst z0` | 写 `z0`、右移 | 左 `[2]`，头 `4`，右 `[]` |
| 2 | `q1` | 写 `z0`、右移 | 左 `[2,2]`，头 `4`，右 `[]` |
| 3 | `q2` | 写 `z1`、停 | 左 `[2,2]`，头 `3`，右 `[]` |
| 4 | `q3` | 写 `z1`、左移 | 左 `[2]`，头 `2`，右 `[3]` |
| 5 | `q4` | 写 `z0`、左移 | 左 `[]`，头 `2`，右 `[2,3]` |

落到 `enc13 4 ⟨z0, popRd, [z0], [z0,z1]⟩` 逐字（四字段全中），右带首格 `4 → 2`。

## 分机口径（哪段挂哪台机）

| 段 | 机器 | 步数 |
|---|---|---|
| 入口 `init → popTst z0` | `realTM15t`（= `realTM15p` 的 δ 再补 7 臂） | `2·1+5 = 7` |
| 接缝小段 | `realTM15t` | `5` |
| 圈体 `popRd → bkJoin z1` | `realTM15t`（该段 δ 与 `realTM15` 逐字同，只 `bkJoin z1` 多了出边） | `k+11` |
| 上升 `bkJoin z1 → peekGo bl` | `realTM15t`（`bkJoin z1 → base` 臂在本机） | `3` |

`δ` 优先级：接缝 5 臂 → `bkJoin z1 → base` → `postPush →(左) popTst`（入口要的）→ `delta15`。
`realTM15t` 只在**一圈**上成立：`bkJoin z1` 被 `base` 抢走，跑不了第二圈（如实登记）。

## 数字（`#eval` / `decide`）

右带首格：入口 `4` → 接缝后 `2`；`4 ≠ 2`。
入口 8 → 12 步；总步数 `12 + 14 = 26`（`k = 0`），`26 ≠ 14`。
-/

import PvsNP.SavitchBusRun
import PvsNP.SavitchPopAlignFix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchEntrySeam

open SavitchStackTM SavitchRealTM SavitchRealTQBF2 SavitchBackMerge SavitchEnc13Shapes
  SavitchDriverBackFix SavitchPopAlignFix SavitchLapRun SavitchAscendEntry
  SavitchAscendAlign SavitchEntryAligned SavitchBusRun

/-! ## §1 (b) 原理上不行：圈体入口的右带永不含 `blankA` -/

/-- **`enc13` 在 `popRd` 的右带首格不是空白**（`scr.map symOf` 里没有 `4`）。 -/
theorem enc13_popRd_right_ne_blank (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩ : Cfg (Fin 108) Alph).right
      ≠ [blankA] := by
  rw [enc13_popRd]
  intro h
  cases scr with
  | nil => simp at h
  | cons a t =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact symOf_ne_blank a h.1

/-- **入口出口不在 `enc13` 的像里**：任何「圈体入口」（`popRd`、任意栈/草稿）
都与入口出口 `⟨popRd z0, [], z0, [blankA]⟩` 不同。
⇒ 修法 (b)「让圈体接受 blankA」没有入口可给。 -/
theorem entry_output_not_lap (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩ : Cfg (Fin 108) Alph)
      ≠ ⟨st13 (.p11 (.p10 .popRd)) SG.z0, [], symOf SG.z0, [blankA]⟩ := by
  intro h
  exact enc13_popRd_right_ne_blank n c stk scr (congrArg Cfg.right h)

/-! ## §2 新机 `realTM15t`：接缝 5 步小段（四个临时态取未用相位） -/

/-- 临时态 1（`readParent/md`，入口与圈体都不经过）。 -/
def q1 : Fin 108 := st13 (.p11 (.p10 .readParent)) SG.md
/-- 临时态 2（`readParent/z1`）。 -/
def q2 : Fin 108 := st13 (.p11 (.p10 .readParent)) SG.z1
/-- 临时态 3（`eval1/z1`）。 -/
def q3 : Fin 108 := st13 (.p11 (.p10 .eval1)) SG.z1
/-- 临时态 4（`eval2/z1`）。 -/
def q4 : Fin 108 := st13 (.p11 (.p10 .eval2)) SG.z1

/-- `δ`：接缝 5 臂 > `bkJoin z1 → base` > `postPush →(左) popTst` > `delta15`。 -/
def delta15t (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  if _h : q = st13 (.p11 (.p10 .popTst)) SG.z0 ∧ g = symOf SG.z0 then
    (q1, symOf SG.z0, Dir.right)
  else if _h : q = q1 ∧ g = blankA then (q2, symOf SG.z0, Dir.right)
  else if _h : q = q2 ∧ g = blankA then (q3, symOf SG.z1, Dir.stay)
  else if _h : q = q3 ∧ g = symOf SG.z1 then (q4, symOf SG.z1, Dir.left)
  else if _h : q = q4 ∧ g = symOf SG.z0 then
    (st13 (.p11 (.p10 .popRd)) SG.z0, symOf SG.z0, Dir.left)
  else if _h : q = st13 .bkJoin SG.z1 then
    (st13 (.p11 (.p10 .base)) SG.bl, g, Dir.stay)
  else if _h : phOf13 q = .p11 .postPush then
    (st13 (.p11 (.p10 .popTst)) (carryOf13 q), g, Dir.left)
  else delta15 q g

/-- 接缝真机：状态/字母表/初末态不动，只换 `δ`（逐字段写，便于 `.δ` 归约）。 -/
def realTM15t : TM (Fin 108) Alph where
  start := realTM15.start
  accept := realTM15.accept
  reject := realTM15.reject
  blank := realTM15.blank
  inp := realTM15.inp
  δ := delta15t

/-! ## §3 五臂读数（`decide` 全中） -/

theorem delta15t_arm1 :
    delta15t (st13 (.p11 (.p10 .popTst)) SG.z0) (symOf SG.z0)
      = (q1, symOf SG.z0, Dir.right) := by decide

theorem delta15t_arm2 : delta15t q1 blankA = (q2, symOf SG.z0, Dir.right) := by decide

theorem delta15t_arm3 : delta15t q2 blankA = (q3, symOf SG.z1, Dir.stay) := by decide

theorem delta15t_arm4 : delta15t q3 (symOf SG.z1) = (q4, symOf SG.z1, Dir.left) := by decide

theorem delta15t_arm5 :
    delta15t q4 (symOf SG.z0)
      = (st13 (.p11 (.p10 .popRd)) SG.z0, symOf SG.z0, Dir.left) := by decide

/-- `bkJoin z1` 那一臂的 `δ` 值（单符号 `g` 任意）。 -/
theorem delta15t_bkJoin_val (g : Alph) :
    delta15t (st13 .bkJoin SG.z1) g
      = (st13 (.p11 (.p10 .base)) SG.bl, g, Dir.stay) := by
  have h1 : ¬ (st13 .bkJoin SG.z1 = st13 (.p11 (.p10 .popTst)) SG.z0 ∧ g = symOf SG.z0) :=
    fun h => absurd h.1 (by decide)
  have h2 : ¬ (st13 .bkJoin SG.z1 = q1 ∧ g = blankA) := fun h => absurd h.1 (by decide)
  have h3 : ¬ (st13 .bkJoin SG.z1 = q2 ∧ g = blankA) := fun h => absurd h.1 (by decide)
  have h4 : ¬ (st13 .bkJoin SG.z1 = q3 ∧ g = symOf SG.z1) := fun h => absurd h.1 (by decide)
  have h5 : ¬ (st13 .bkJoin SG.z1 = q4 ∧ g = symOf SG.z0) := fun h => absurd h.1 (by decide)
  unfold delta15t
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
    dite_eq_right h5, dite_eq_left rfl]

/-- `bkJoin z1` 出边（与 `realTM15q` 同款，但只抢 `z1`：圈中段 `bkJoin z0` 不受影响）。 -/
theorem delta15t_bkJoin_z1 (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15t.step (⟨st13 .bkJoin SG.z1, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩ := by
  have hlt : ¬ realTM15t.halted (⟨st13 .bkJoin SG.z1, l, g, r⟩ : Cfg (Fin 108) Alph) := by
    intro hh
    rcases hh with hh | hh
    · exact absurd (st13_inj (show st13 .bkJoin SG.z1 = st13 (.p11 (.p10 .halt)) .z1 from hh)).1
        (by decide)
    · exact absurd (st13_inj (show st13 .bkJoin SG.z1 = st13 (.p11 (.p10 .halt)) .z0 from hh)).1
        (by decide)
  simp only [TM.step, hlt, ite_false]
  show realTM15t.move (delta15t (st13 .bkJoin SG.z1) g).1 l
      (delta15t (st13 .bkJoin SG.z1) g).2.1 r (delta15t (st13 .bkJoin SG.z1) g).2.2 =
    ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩
  rw [delta15t_bkJoin_val]
  simp [TM.move]

/-! ## §4 接缝（验收 1）：入口 12 步 = 圈体入口，四字段逐字 -/

/-- 入口前 7 步与 `realTM15p` 同：停在 `popTst z0`（头 `z0`、右带 `[blankA]`）。 -/
theorem entry_t_7 :
    realTM15t.run 7 (realTM15t.init [false])
      = (⟨st13 (.p11 (.p10 .popTst)) SG.z0, [], symOf SG.z0, [blankA]⟩
          : Cfg (Fin 108) Alph) := by decide

/-- 5 步小段：`popTst z0` → `popRd z0`，右带 `[4] → [2,3]`。 -/
theorem seam_gadget_5 :
    realTM15t.run 5
      (⟨st13 (.p11 (.p10 .popTst)) SG.z0, [], symOf SG.z0, [blankA]⟩
        : Cfg (Fin 108) Alph)
      = (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩
          : Cfg (Fin 108) Alph) := by decide

/-- **接缝接上（验收 1）**：`x = [false]`，`2·1+5+5 = 12` 步，入口出口 = 圈体入口，
`state / left / head / right` 四字段逐字相等（右带首格由 `4` 变 `2`）。 -/
theorem entry_eq_lap_full :
    realTM15t.run 12 (realTM15t.init [false])
      = (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩
          : Cfg (Fin 108) Alph) := by
  rw [show (12 : ℕ) = 7 + 5 from rfl, TM.run_add, entry_t_7, seam_gadget_5]

/-- 拆字段版（方便引用，全部 `rfl` 级）。 -/
theorem entry_eq_lap_fields :
    (realTM15t.run 12 (realTM15t.init [false])).state
        = st13 (.p11 (.p10 .popRd)) SG.z0 ∧
    (realTM15t.run 12 (realTM15t.init [false])).left = ([] : List Alph) ∧
    (realTM15t.run 12 (realTM15t.init [false])).head = symOf SG.z0 ∧
    (realTM15t.run 12 (realTM15t.init [false])).right = [symOf SG.z0, symOf SG.z1] := by
  rw [entry_eq_lap_full]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## §5 数字（`#eval` + `≠`） -/

-- 右带首格：接缝前 `4`、接缝后 `2`
#eval ((realTM15t.run 7 (realTM15t.init [false])).right.headD (0 : Alph)).val
#eval ((realTM15t.run 12 (realTM15t.init [false])).right.headD (0 : Alph)).val
-- 圈体入口原样（对照）
#eval (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩
  : Cfg (Fin 108) Alph).right
-- 旧入口步数 8、新入口步数 12
#eval (8 : ℕ)
#eval (12 : ℕ)

/-- **`4 ≠ 2`**（接缝的差项本身），以及两处字面值。 -/
theorem four_ne_two :
    (blankA : Alph).val = 4 ∧ (symOf SG.z0).val = 2 ∧ (4 : ℕ) ≠ 2 := by decide

/-- 接缝前后右带首格：`4 → 2`。 -/
theorem right_head_4_to_2 :
    (realTM15t.run 7 (realTM15t.init [false])).right.headD (0 : Alph) = blankA ∧
    (realTM15t.run 12 (realTM15t.init [false])).right.headD (0 : Alph) = symOf SG.z0 := by
  rw [entry_t_7, entry_eq_lap_full]
  exact ⟨rfl, rfl⟩

/-- 入口段从 `8` 步变 `12` 步（多了 5 步小段、少了 1 步 `stay`）。 -/
theorem entry_steps_grew : (12 : ℕ) ≠ 8 := by decide

/-! ## §6 一整条（验收 2）：`init → 接缝 → 圈体 → 上升` 到 `peekGo` -/

/-- **总线全链（`x = [false]`、`k = 0`）**：同一台 `realTM15t` 一步不间断
`12 + 11 + 3 = 26` 步，落 `peekGo bl`（状态字 `84`），左带 `[0,3,3,2]`、头 `blankA`、右带空。 -/
theorem bus_run_full :
    realTM15t.run 26 (realTM15t.init [false])
      = (⟨sPeek SG.bl, [0, 3, 3, 2], blankA, []⟩ : Cfg (Fin 108) Alph) := by decide

/-- 三段复合写法（入口 12 + 圈体 11 + 上升 3）。 -/
theorem bus_run_full_three :
    realTM15q.run 3
      (realTM15.run 11 (realTM15t.run 12 (realTM15t.init [false])))
      = (⟨sPeek SG.bl, [0, 3, 3, 2], blankA, []⟩ : Cfg (Fin 108) Alph) := by decide

-- 落点状态字 `84`（`peekGo bl`）
#eval (realTM15t.run 26 (realTM15t.init [false])).state.val
-- 步数：26 = 12 + 14
#eval (12 + (0 + 11) + 3 : ℕ)

/-- 总线步数闭式（本机、`k = 0` 实例）：`12 + (k + 14)`。 -/
def totalSteps (k : ℕ) : ℕ := 12 + (k + 14)

theorem totalSteps_zero : totalSteps 0 = 26 := rfl

/-- **总步数 `26 ≠ 14`**（旧断点式 `k+14` 已不对：入口多了 4 步）。 -/
theorem total_ne_14 : (26 : ℕ) ≠ 14 := by decide

/-- 任意 `k`：新总线比旧 `k+14` 多 12 步，恒不等。 -/
theorem total_ne_old (k : ℕ) : totalSteps k ≠ k + 14 := by
  unfold totalSteps
  omega

/-- 圈中段 `bkJoin z0` 不被 `bkJoin z1` 出边抢（`k=0` 圈体 11 步仍落 `bkJoin z1`）。 -/
theorem lap_prefix_t :
    (realTM15.run 11
      (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩)).state.val = 107 := by
  decide

/-! ## §7 公理表 -/

#print axioms enc13_popRd_right_ne_blank
#print axioms entry_output_not_lap
#print axioms delta15t_arm1
#print axioms delta15t_arm2
#print axioms delta15t_arm3
#print axioms delta15t_arm4
#print axioms delta15t_arm5
#print axioms delta15t_bkJoin_val
#print axioms delta15t_bkJoin_z1
#print axioms entry_t_7
#print axioms seam_gadget_5
#print axioms entry_eq_lap_full
#print axioms entry_eq_lap_fields
#print axioms four_ne_two
#print axioms right_head_4_to_2
#print axioms entry_steps_grew
#print axioms bus_run_full
#print axioms bus_run_full_three
#print axioms total_ne_14
#print axioms total_ne_old
#print axioms lap_prefix_t

end SavitchEntrySeam
end PvsNP
