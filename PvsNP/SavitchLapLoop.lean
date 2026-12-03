/-
# L13g · 多圈：`bkJoin z1` 之后的「还有下一个中点吗」分支

本文件**只新建**，不改任何已存在文件（`realTM15t` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 先说结论（先判后做）

**找不到可靠的「还有下一个中点 w」条件 —— 缺一个枚举计数器。** 依据（都在源码里查过）：

1. 帧里没有 w 计数器：`SG = bl | md | z0 | z1` 只有四位，圈体只用到 `z0/z1`
   （`lap_run` 的出口左带是 `replicate (k+2) z1 ++ 栈尾`，这是合并后的帧，不是「剩余 w 个数」）。
2. 帧里也没有「下一段中点」指针：`depthDec` 只把 `z0` 扫成 `z1`（`k+1` 步），
   出口 `bkJoin z1` 的左带 = 合并结果，**没有一格存放枚举进度**。
3. 带面也没还原：圈体出口头格 `blankA = 4`，而 `4 ∉ range symOf`
   （`symOf_ne_blank`），所以出口带面**不是**任何圈入口的 `enc13` 形状。

所以本卡做的是**无条件回圈**版本：`bkJoin z1 → popRd z0`（圈体入口相位），
带面一格不动。**这会死循环**（第二圈带面不是合法圈入口，也没有出口计数器）。

实测（`decide`）：从圈入口起，每 11 步状态回到 `popRd z0`、左带 **+2 格**（3→5→7→9），
带面一直长，没有重复迹象。一般式 `run 11 (3::xs) = 3::0::3::xs` **本卡未形式化**，
所以「永不终止」是实测 + 带面单调的证据，**不是已证定理**（不假称）。
下面的 `two_laps` 只证「进了第二圈入口相位」，**不假称第二圈会用同一条 `lap_run` 正常跑完**。
`second_lap_tape_ne_entry` 把「第二圈带面和第一圈入口带面不等」证出来，作为「缺计数器」的实测证据。

## 改的边

| 起点 | `realTM15t` | `realTM15u`（本卡） |
|---|---|---|
| `bkJoin z1`（状态字 107） | → `base bl`（44，出口） | → `popRd z0`（22，回圈体入口），`stay` |

其余 107 个状态逐字沿用 `delta15t`（差异状态数 = 1）。
`bkJoin z0`（圈内清栈那站）不受影响，所以圈体内部照旧。
-/

import PvsNP.SavitchEntrySeam
import PvsNP.SavitchLapRun
import PvsNP.SavitchAscendEntry

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchLapLoop

open SavitchStackTM SavitchRealTM SavitchRealTQBF2 SavitchBackMerge SavitchEnc13Shapes
  SavitchDriverBackFix SavitchPopAlignFix SavitchLapRun SavitchAscendEntry
  SavitchAscendAlign SavitchEntryAligned SavitchEntrySeam
  SavitchPushExit SavitchDepth2 SavitchFinalLoop

/-! ## §1 新机 `realTM15u`：`bkJoin z1` 出口改成回圈体入口 -/

/-- 回圈体入口状态字（`popRd z0 = 22`）。 -/
def lapEntry : Fin 108 := st13 (.p11 (.p10 .popRd)) SG.z0

/-- `δ`：`bkJoin z1` 无条件回圈体入口（`stay`，带面一格不动），其余逐字 `delta15t`。 -/
def delta15u (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  if _h : q = st13 .bkJoin SG.z1 then (lapEntry, g, Dir.stay) else delta15t q g

/-- 回圈真机：只换 `δ`。 -/
def realTM15u : TM (Fin 108) Alph where
  start := realTM15t.start
  accept := realTM15t.accept
  reject := realTM15t.reject
  blank := realTM15t.blank
  inp := realTM15t.inp
  δ := delta15u

/-! ## §2 新边读数 + 旧边不变（验收 1） -/

/-- `bkJoin z1` 的新出口值（任意头格）。 -/
theorem delta15u_bkJoin_z1 (g : Alph) :
    delta15u (st13 .bkJoin SG.z1) g = (lapEntry, g, Dir.stay) := by
  unfold delta15u
  exact dite_eq_left rfl

/-- **旧边不变（验收 1）**：非 `bkJoin z1` 状态上 `delta15u = delta15t`。 -/
theorem delta15u_elsewhere (s : Fin 108) (g : Alph) (h : s ≠ st13 .bkJoin SG.z1) :
    delta15u s g = delta15t s g := by
  unfold delta15u
  exact dite_eq_right h

/-- **差异恰一条边**：`delta15u ≠ delta15t` 当且仅当起点是 `bkJoin z1`。 -/
theorem delta15u_only_one_edge (s : Fin 108) (g : Alph) :
    delta15u s g ≠ delta15t s g ↔ s = st13 .bkJoin SG.z1 := by
  constructor
  · intro hne
    by_contra h
    exact hne (delta15u_elsewhere s g h)
  · intro h
    subst h
    rw [delta15u_bkJoin_z1, delta15t_bkJoin_val]
    intro heq
    have hp := (st13_inj (congrArg Prod.fst heq)).1
    exact absurd hp (by decide)

/-- 差异状态数：**1**（108 格里只动 `bkJoin z1` 这一格）。 -/
theorem delta15u_diff_one :
    (Finset.univ.filter (fun s : Fin 108 => s = st13 .bkJoin SG.z1)).card = 1 := by
  decide

/-- 非停机（accept/reject 未动，照 `realTM15t` 的证法）。 -/
theorem not_halted15u {p : Ph13} (hp : p ≠ .p11 (.p10 .halt)) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM15u.halted (⟨st13 p c, l, a, r⟩ : Cfg (Fin 108) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st13_inj hh).1
  · exact hp (st13_inj hh).1

/-- **回圈一步**：`bkJoin z1` → `popRd z0`（状态字 107 → 22），带面逐字不动。 -/
theorem step_bkJoin_z1_loop (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15u.step (⟨st13 .bkJoin SG.z1, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨lapEntry, l, g, r⟩ := by
  have hlt := not_halted15u (p := .bkJoin) (by decide) SG.z1 l g r
  simp only [TM.step, hlt, ite_false]
  show realTM15u.move (delta15u (st13 .bkJoin SG.z1) g).1 l
      (delta15u (st13 .bkJoin SG.z1) g).2.1 r (delta15u (st13 .bkJoin SG.z1) g).2.2
    = ⟨lapEntry, l, g, r⟩
  rw [delta15u_bkJoin_z1]
  simp [TM.move]


/-! ## §3 两圈（验收 2、3）：第一圈 `k+11` 步，再 1 步回圈体入口 -/

/-- 圈入口实例（`n=4`、`k=0`）：与 L13b 接缝落点逐字同。 -/
def E0 : Cfg (Fin 108) Alph := enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩

/-- 第一圈跑完（`k=0`，11 步）落 `bkJoin z1`（107），左带 `[3,3,2]`、头 `blankA`。 -/
theorem lap1_k0 :
    realTM15u.run 11 E0
      = (⟨st13 .bkJoin SG.z1, [3, 3, 2], blankA, []⟩ : Cfg (Fin 108) Alph) := by
  decide

/-- **两圈实测（`k=0`）**：`11 + 1 = 12` 步后状态字 = 圈体入口 `popRd z0 = 22`
（带面仍是第一圈出口的 `[3,3,2]/blankA/[]`，没还原 —— 见 §4）。 -/
theorem two_laps_k0 :
    ∃ n, (realTM15u.run n E0).state.val = (lapEntry).val :=
  ⟨12, by decide⟩

/-- 两圈后带面逐字（`k=0`）：`popRd z0`，左带 `[3,3,2]`、头 `blankA`、右带空。 -/
theorem lap2_entry_k0 :
    realTM15u.run 12 E0
      = (⟨lapEntry, [3, 3, 2], blankA, []⟩ : Cfg (Fin 108) Alph) := by
  rw [show (12 : ℕ) = 11 + 1 from rfl, TM.run_add, lap1_k0]
  exact step_bkJoin_z1_loop [3, 3, 2] blankA []

/-- 圈入口（`k=2`）：草稿 `z0 z0 z0 z1`。 -/
def E2 : Cfg (Fin 108) Alph :=
  enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], SG.z0 :: (List.replicate 2 SG.z0 ++ [SG.z1])⟩

/-- 第一圈（`k=2`，13 步）落 `bkJoin z1`。 -/
theorem lap1_k2 :
    realTM15u.run 13 E2
      = (⟨st13 .bkJoin SG.z1, [3, 3, 3, 3, 2], blankA, []⟩ : Cfg (Fin 108) Alph) := by
  decide

/-- **两圈实测（`k=2`）**：`13 + 1 = 14` 步后状态字回到圈体入口相位（`22`）。 -/
theorem two_laps :
    ∃ n, (realTM15u.run n E2).state.val = (lapEntry).val :=
  ⟨14, by decide⟩

/-- **两圈实例（闭式写法，`k=2`）**：14 步 = `(k+11) + 1`，落 `popRd z0`。 -/
theorem lap_loop_run :
    realTM15u.run ((2 + 11) + 1) E2
      = (⟨lapEntry, [3, 3, 3, 3, 2], blankA, []⟩ : Cfg (Fin 108) Alph) := by
  rw [show (2 + 11) + 1 = 13 + 1 from rfl, TM.run_add, lap1_k2]
  exact step_bkJoin_z1_loop [3, 3, 3, 3, 2] blankA []

/-! ## §4 「缺枚举计数器」的实测证据：第二圈带面 ≠ 第一圈入口带面 -/

/-- 第二圈入口的头格是 `blankA = 4`，而第一圈入口是 `symOf z0 = 2`：`4 ≠ 2`。 -/
theorem second_lap_tape_ne_entry :
    (realTM15u.run 12 E0).head = blankA ∧
    (realTM15u.run 12 E0).left = [3, 3, 2] ∧
    (blankA : Alph) ≠ symOf SG.z0 := by
  rw [lap2_entry_k0]
  exact ⟨rfl, rfl, by decide⟩

/-- 第二圈入口带面**不是**任何 `enc13` 圈入口（左带非空 ⇒ 栈非空 ⇒ 头格 ∈ `range symOf`，
而实测头格是 `blankA ∉ range symOf`）。 -/
theorem second_lap_not_enc13 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15u.run 12 E0 ≠ (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩) := by
  intro h
  have hhead := congrArg Cfg.head h
  have hleft := congrArg Cfg.left h
  rw [lap2_entry_k0, enc13_popRd] at hhead hleft
  cases stk with
  | nil => simp at hleft
  | cons a t =>
      simp only [headSym, List.map_cons] at hhead
      exact symOf_ne_blank a hhead.symm

/-! ## §5 数字（`#eval` + `≠`） -/

#eval (lapEntry).val                              -- 22（popRd z0）
#eval (st13 .bkJoin SG.z1).val                    -- 107
#eval (11 : ℕ)                                    -- k=0 单圈
#eval (11 + 1 : ℕ)                                -- k=0 两圈实测 = 12
#eval (13 + 1 : ℕ)                                -- k=2 两圈实测 = 14
#eval (realTM15u.run 12 E0).state.val             -- 22

/-- **`107 ≠ 44`**（回圈落点不是旧出口）+ 其它字面值。 -/
theorem lap_words :
    (st13 .bkJoin SG.z1).val = 107 ∧ (lapEntry).val = 22 ∧
    (st13 (.p11 (.p10 .base)) SG.bl).val = 44 ∧
    (107 : ℕ) ≠ 44 ∧ (22 : ℕ) ≠ 107 := by
  decide

/-- **两圈步数 ≠ 单圈步数**：`12 ≠ 11`（k=0）、`14 ≠ 13`（k=2）。 -/
theorem two_lap_steps_ne_one :
    (12 : ℕ) ≠ 11 ∧ (14 : ℕ) ≠ 13 ∧ (2 + 11 + 1) ≠ (2 + 11) := by
  decide





/-! ## §4b 实测：回圈后每 11 步状态回到 `popRd z0`，左带 +2 格（未形式化一般式） -/

/-- 第 1 轮回圈后（12 + 11 = 23 步）：`popRd z0`，左带 `[3,0,3,3,2]`。 -/
theorem grow_round1 :
    realTM15u.run 23 E0
      = (⟨lapEntry, [3, 0, 3, 3, 2], blankA, []⟩ : Cfg (Fin 108) Alph) := by
  rw [show (23 : ℕ) = 12 + 11 from rfl, TM.run_add, lap2_entry_k0]
  decide

/-- 第 2 轮回圈后（34 步）：仍是 `popRd z0`，左带 `[3,0,3,0,3,3,2]`（又 +2）。 -/
theorem grow_round2 :
    realTM15u.run 34 E0
      = (⟨lapEntry, [3, 0, 3, 0, 3, 3, 2], blankA, []⟩ : Cfg (Fin 108) Alph) := by
  rw [show (34 : ℕ) = 23 + 11 from rfl, TM.run_add, grow_round1]
  decide

/-- 第 3 轮回圈后（45 步）：仍是 `popRd z0`，左带 `[3,0,3,0,3,0,3,3,2]`（再 +2）。 -/
theorem grow_round3 :
    realTM15u.run 45 E0
      = (⟨lapEntry, [3, 0, 3, 0, 3, 0, 3, 3, 2], blankA, []⟩ : Cfg (Fin 108) Alph) := by
  rw [show (45 : ℕ) = 34 + 11 from rfl, TM.run_add, grow_round2]
  decide

/-- 三轮左带长度 `3 < 5 < 7 < 9` 严格增长 ⇒ **带面无重复迹象**（`cfg` 不会回到起点，
因为左带一直在长）。**这不构成非停机证明**：一般式 `run 11 (3::xs) = 3::0::3::xs`
本卡未形式化；「会死循环」是实测结论，不是已证定理。 -/
theorem grow_monotone :
    (realTM15u.run 12 E0).left.length = 3 ∧
    (realTM15u.run 23 E0).left.length = 5 ∧
    (realTM15u.run 34 E0).left.length = 7 ∧
    (realTM15u.run 45 E0).left.length = 9 := by
  rw [lap2_entry_k0, grow_round1, grow_round2, grow_round3]
  decide

#eval ((realTM15u.run 45 E0).left.length : ℕ)   -- 9

/-! ## §6 公理表 -/

#print axioms delta15u_bkJoin_z1
#print axioms delta15u_elsewhere
#print axioms delta15u_only_one_edge
#print axioms delta15u_diff_one
#print axioms step_bkJoin_z1_loop
#print axioms lap1_k0
#print axioms two_laps_k0
#print axioms lap2_entry_k0
#print axioms lap1_k2
#print axioms two_laps
#print axioms lap_loop_run
#print axioms second_lap_tape_ne_entry
#print axioms second_lap_not_enc13
#print axioms lap_words
#print axioms two_lap_steps_ne_one
#print axioms grow_round1
#print axioms grow_round2
#print axioms grow_round3
#print axioms grow_monotone

end SavitchLapLoop
end PvsNP
