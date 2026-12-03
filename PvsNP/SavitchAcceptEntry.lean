/-
# L12z · 接受面补边（候选）：`base`（读空白）多一条出口 → `eval1`

只新建，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。

## 补的是哪条边

`halt` 的唯一入边是 `eval2 → halt`，而 `eval1` 无入边（`SavitchHaltReach`：
`delta15_no_eval1` / `run15_never_halt`）。本文件新机 `realTM15s` 只加一条控制边：
**`base` 相、头格为空白 `blankA` 时**，出口从「写回进位符、右移、转 `backOpen`」
改成「原地 `stay`、转状态字 `88`（`eval1` 相 + 进位 `bl`）」。

选 `blankA` 的理由：`base` 只从 `popTst` 见空白进来（空栈），此格就是 `blankA`；
该格上旧边写 `symOf c` 再右移，是带面动作，本卡只要控制边，故 `stay` 不动带面。

## 诚实登记

- 接受语义未变：`eval2` 的 δ、`accept = halt z1` / `reject = halt z0` 一字未动；本卡只补入口。
- 卡面写的 `88 → 92 → 36` 与实机不符（如实反转）：`eval1` 支是
  `eval1 → eval2 (orSG c (sgOf g))`，`orSG` 只出 `z0/z1`，故从 `88` 出来是
  **`95`**（`92 + carryIdx z1`）；`eval2` 支 `andSG` 同理只出 `z0/z1`，
  落 `halt` 的进位必是 `z0` 或 `z1`，状态字只能是 **`38` / `39`**，**不是 `36`**。
  实测链（`init []`）：`0 → 4 → 16 → 8 → 96 → 64 → 44 → 88 → 95 → 38`（9 步停机）。
- `realTM15p`（L11i）原封不动；本卡按 import 限制只引三模块，基线用 `delta15`。
  `delta15p` 与 `delta15` 只在 `postPush` 一格方向不同，与 `base` 相不相交，
  故新边对两台基线是逐字同一条。

## 数字

`eval1 bl = 88`、`eval2 bl = 92`、`halt bl = 36`；`88 ≠ 92`、`36 ≠ 92`；
实链 `88 ≠ 95`、`38 ≠ 36`；差异格数 `4`（`base` 四进位 × 空白），`4 ≠ 108`。
-/

import PvsNP.SavitchHaltReach
import PvsNP.SavitchBaseAlign
import PvsNP.SavitchAcceptFace

set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAcceptEntry

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverEntry SavitchDriverBackFix SavitchBaseAlign SavitchAcceptFace

/-! ## §1 新机 `realTM15s`：只加 `base`(空白) → `eval1` 一条边 -/

/-- 相判定：状态是否在 `base` 相。 -/
def baseAt (s : Fin 108) : Prop := phOf13 s = .p11 (.p10 .base)

instance baseAt_dec (s : Fin 108) : Decidable (baseAt s) := by
  unfold baseAt
  infer_instance

/-- 补边：`base` 相读 `blankA` 时原地 `stay` 转 `88`（`eval1`/`bl`）；其余逐字 `delta15`。 -/
def delta15s (s : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  if _h : baseAt s ∧ g = blankA then ((88 : Fin 108), g, Dir.stay) else delta15 s g

/-- 补边真机器：状态/字母表/初末态不动，只换 `δ`。 -/
def realTM15s : TM (Fin 108) Alph := { realTM15 with δ := delta15s }

/-- 非停机（`accept`/`reject` 未动，与 `not_halted15` 同证明）。 -/
theorem not_halted15s {p : Ph13} (hp : p ≠ .p11 (.p10 .halt)) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM15s.halted (⟨st13 p c, l, a, r⟩ : Cfg (Fin 108) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z1 from hh)).1
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z0 from hh)).1

/-! ## §2 新边一支 + 旧边逐字不变（验收 1） -/

theorem baseAt_st13 (c : SG) : baseAt (st13 (.p11 (.p10 .base)) c) := by
  unfold baseAt
  rw [phOf13_st]

/-- 新边：`base` 读空白 → `(88, blankA, stay)`。 -/
theorem delta15s_base_blank (c : SG) :
    delta15s (st13 (.p11 (.p10 .base)) c) blankA = ((88 : Fin 108), blankA, Dir.stay) := by
  unfold delta15s
  exact dite_eq_left ⟨baseAt_st13 c, rfl⟩

/-- **旧边逐字不变**：非（`base` 相 ∧ 读空白）格上 `delta15s = delta15`。 -/
theorem delta15s_elsewhere (s : Fin 108) (g : Alph)
    (h : ¬ (baseAt s ∧ g = blankA)) : delta15s s g = delta15 s g := by
  unfold delta15s
  exact dite_eq_right h

/-- 状态字重构：`s` 就是它自己相位 + 进位的那台机器状态（108 个状态逐一验）。 -/
theorem st13_phOf13_carry (s : Fin 108) : st13 (phOf13 s) (carryOf13 s) = s := by
  revert s
  decide

theorem word88_eq : ((88 : Fin 108)) = st13 (.p11 (.p10 .eval1)) SG.bl := by decide
theorem word95_eq : ((95 : Fin 108)) = st13 (.p11 (.p10 .eval2)) SG.z1 := by decide
theorem word38_eq : ((38 : Fin 108)) = st13 (.p11 (.p10 .halt)) SG.z0 := by decide

/-- **差异恰是那一条边（相 `base` × 空白）**： -/
theorem delta15s_only_one_cell (s : Fin 108) (g : Alph) :
    delta15s s g ≠ delta15 s g ↔ baseAt s ∧ g = blankA := by
  constructor
  · intro hne
    by_contra h
    exact hne (delta15s_elsewhere s g h)
  · rintro ⟨hb, hg⟩
    have hs : s = st13 (.p11 (.p10 .base)) (carryOf13 s) := by
      have h1 := st13_phOf13_carry s
      rw [hb] at h1
      exact h1.symm
    rw [hs, hg, delta15s_base_blank, delta15_base]
    intro heq
    have hv : (88 : ℕ) = 32 + carryIdx (carryOf13 s) := by
      have h1 := congrArg (fun p : Fin 108 × Alph × Dir => p.1.val) heq
      simpa [backOpen_st_val] using h1
    have h2 := carryIdx_lt (carryOf13 s)
    omega

/-- 差异格数：恰 `4`（`base` 四进位 × 空白），540 格全枚举。 -/
theorem delta15s_diff_four :
    (Finset.univ.filter (fun p : Fin 108 × Alph => delta15s p.1 p.2 ≠ delta15 p.1 p.2)).card
      = 4 := by
  decide

/-! ## §3 新边落点与后继两步（控制链 `88 → 95 → 38`） -/

theorem delta15s_88 : delta15s (88 : Fin 108) blankA
    = ((95 : Fin 108), blankA, Dir.right) := by decide

theorem delta15s_95_blank : delta15s (95 : Fin 108) blankA
    = ((38 : Fin 108), blankA, Dir.stay) := by decide

theorem not_halted15s_88 (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM15s.halted (⟨(88 : Fin 108), l, a, r⟩ : Cfg (Fin 108) Alph) := by
  rw [word88_eq]
  exact not_halted15s (p := .p11 (.p10 .eval1)) (by decide) SG.bl l a r

theorem not_halted15s_95 (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM15s.halted (⟨(95 : Fin 108), l, a, r⟩ : Cfg (Fin 108) Alph) := by
  rw [word95_eq]
  exact not_halted15s (p := .p11 (.p10 .eval2)) (by decide) SG.z1 l a r

/-- `base`(空白) 一步：原地 `stay` 进 `88`，带面一格不动。 -/
theorem step_base_blank_15s (c : SG) (l : List Alph) (r : List Alph) :
    realTM15s.step (⟨st13 (.p11 (.p10 .base)) c, l, blankA, r⟩ : Cfg (Fin 108) Alph)
      = ⟨(88 : Fin 108), l, blankA, r⟩ := by
  have hlt := not_halted15s (p := .p11 (.p10 .base)) (by decide) c l blankA r
  have hδ := delta15s_base_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15s, realTM15]

/-- `88` 一步：读空白，右移进 `95`（`eval2`/`z1`）。 -/
theorem step_88_15s (l : List Alph) (r : List Alph) :
    realTM15s.step (⟨(88 : Fin 108), l, blankA, r⟩ : Cfg (Fin 108) Alph)
      = ⟨(95 : Fin 108), blankA :: l, r.headD blankA, r.tail⟩ := by
  have hlt := not_halted15s_88 l blankA r
  have hδ := delta15s_88
  simp only [TM.step, hlt, ite_false]
  cases r with
  | nil => simp [TM.move, hδ, realTM15s, realTM15]
  | cons b t => simp [TM.move, hδ, realTM15s, realTM15]

/-- `95` 一步：读空白，`andSG z1 bl = z0`，进 `38`（`halt`/`z0`）。 -/
theorem step_95_blank_15s (l : List Alph) (r : List Alph) :
    realTM15s.step (⟨(95 : Fin 108), l, blankA, r⟩ : Cfg (Fin 108) Alph)
      = ⟨(38 : Fin 108), l, blankA, r⟩ := by
  have hlt := not_halted15s_95 l blankA r
  have hδ := delta15s_95_blank
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15s]

/-! ## §4 从入口可达（验收 2、3，`init []` 真跑） -/

/-- 前 6 步：`init []` 走完入口链，落到 `base`（空栈、读空白）。 -/
theorem init6_15s :
    realTM15s.run 6 (realTM15s.init []) =
      ⟨st13 (.p11 (.p10 .base)) SG.bl, [], blankA, []⟩ := by
  decide

/-- `run 1 = step`（定义展开）。 -/
theorem run1_eq (c : Cfg (Fin 108) Alph) : realTM15s.run 1 c = realTM15s.step c := rfl

/-- 7 步到 `88`（`eval1`）。 -/
theorem init7_15s : realTM15s.run 7 (realTM15s.init []) = ⟨(88 : Fin 108), [], blankA, []⟩ := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, TM.run_add, init6_15s, run1_eq, step_base_blank_15s]

/-- 9 步停机：`88 → 95 → 38`。 -/
theorem init9_15s :
    realTM15s.run 9 (realTM15s.init []) = ⟨(38 : Fin 108), [blankA], blankA, []⟩ := by
  rw [show (9 : ℕ) = 7 + 2 from rfl, TM.run_add, init7_15s]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, run1_eq, run1_eq, step_88_15s]
  simp [step_95_blank_15s]

/-- **`eval1` 可达（验收 2）**：`init []` 第 7 步状态字 = `88`（`eval1`/`bl`）。 -/
theorem eval1_reachable_15s :
    ∃ n, (realTM15s.run n (realTM15s.init [])).state.val = 88 := by
  refine ⟨7, ?_⟩
  rw [init7_15s]
  rfl

/-- **`halt` 变可达（验收 3）**：`init []` 第 9 步停在 `halt` 相（旧机 `run15_never_halt` 说永不）。 -/
theorem halt_reachable_15s :
    ∃ n, phOf13 (realTM15s.run n (realTM15s.init [])).state = .p11 (.p10 .halt) := by
  refine ⟨9, ?_⟩
  rw [init9_15s]
  show phOf13 (38 : Fin 108) = .p11 (.p10 .halt)
  decide

/-- 停机后不动（`halt` 是固定点，第 9 步之后一直 `38`）。 -/
theorem halt_stable_15s (k : ℕ) :
    phOf13 (realTM15s.run (9 + k) (realTM15s.init [])).state = .p11 (.p10 .halt) := by
  rw [TM.run_add, init9_15s]
  have h : realTM15s.halted (⟨(38 : Fin 108), [blankA], blankA, []⟩ : Cfg (Fin 108) Alph) := by
    rw [word38_eq]
    exact Or.inr rfl
  rw [TM.run_of_halted realTM15s h k]
  show phOf13 (38 : Fin 108) = .p11 (.p10 .halt)
  decide

/-! ## §5 与 L11y 的对照（验收 4）

`SavitchHaltReach.run15_never_halt` 在 **15（= 15p 的基）** 上仍然为真——本卡没改 15，
只新建 `realTM15s`。差别就是本文件 §2 那一条边：`base`(空白) → `88`。
旧机上 `delta15` 在 `base` 恒落 `backOpen`（`SavitchBaseAlign.delta15_base`，
`backOpen = 32 + c`）；新机上这一格被截到 `88`，于是 `eval1`（本无入边）有了入口，
`eval2 → halt` 才接得上：`88 → 95 → 38`。 -/

/-! ## §6 数字（`#eval` 实链 + 定理，全带 `≠`） -/

#eval (st13 (.p11 (.p10 .halt)) SG.bl).val          -- 36
#eval (st13 (.p11 (.p10 .eval1)) SG.bl).val         -- 88
#eval (st13 (.p11 (.p10 .eval2)) SG.bl).val         -- 92
#eval (List.range 10).map (fun k => (realTM15s.run k (realTM15s.init [])).state.val)
#eval delta15s (st13 (.p11 (.p10 .base)) SG.bl) blankA
#eval delta15s (88 : Fin 108) blankA
#eval delta15s (95 : Fin 108) blankA

/-- 三个词：`36` / `88` / `92`。 -/
theorem words_36_88_92 :
    (st13 (.p11 (.p10 .halt)) SG.bl).val = 36 ∧
    (st13 (.p11 (.p10 .eval1)) SG.bl).val = 88 ∧
    (st13 (.p11 (.p10 .eval2)) SG.bl).val = 92 :=
  ⟨rfl, rfl, rfl⟩

/-- `36 ≠ 92`（卡面要求）。 -/
theorem num_36_ne_92 : (36 : ℕ) ≠ 92 := by decide

/-- `88 ≠ 92`（卡面要求）。 -/
theorem num_88_ne_92 : (88 : ℕ) ≠ 92 := by decide

/-- 实链 `88 ≠ 95`（`orSG` 把进位顶成 `z1`，不是卡面的 `92`）。 -/
theorem num_88_ne_95 : (88 : ℕ) ≠ 95 := by decide

/-- 落点 `38 ≠ 36`（`andSG` 出 `z0`，不是卡面的 `36`）。 -/
theorem num_38_ne_36 : (38 : ℕ) ≠ 36 := by decide

/-- 差异格数 `4 ≠ 108`（只动一条边）。 -/
theorem num_4_ne_108 : (4 : ℕ) ≠ 108 := by decide

/-! ## §7 公理自检 -/

#print axioms delta15s_base_blank
#print axioms delta15s_elsewhere
#print axioms delta15s_only_one_cell
#print axioms delta15s_diff_four
#print axioms step_base_blank_15s
#print axioms init6_15s
#print axioms init7_15s
#print axioms init9_15s
#print axioms eval1_reachable_15s
#print axioms halt_reachable_15s
#print axioms halt_stable_15s
#print axioms words_36_88_92
#print axioms num_36_ne_92
#print axioms num_88_ne_95

end SavitchAcceptEntry
end PvsNP
