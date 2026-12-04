/-
# E41 — 新非确定机 API → 旧非确定机 API 的桥

仓库里有两套互不相通的非确定单带图灵机：

* **旧** (`PvsNP/NondetTMReal.lean`, `namespace PvsNP.NondetTMReal`)：
  状态 `Fin (nQ+1)`、字母表 `Fin (nΓ+1)`，`stepN : Q → Γ → List (Q × Γ × Dir)`，
  一步 `step M c`、`t` 步 `run M t c`（List，含重数）、`AcceptsWithin M acc x t`
  （要求终点 **Halted** 且 `acc state = true`）。
* **新** (`PvsNP/NondetTMFresh.lean`, `namespace PvsNP.NondetTM`)：
  `structure NondetTM (Q Γ)`，`δ : Q → Γ → Finset (Γ × Dir × Q)`，
  `stepN : Cfg → Finset Cfg`、`reach : ℕ → Cfg → Finset Cfg`、
  `AcceptsWithin M x n`（只要求终点状态 = `M.accept`，**不**要求无出边）。

本文件把新机转成旧机：`toOld`。状态/符号用 `Fintype.equivFin` 编号，
多出来的那个 `Fin (card+1)` 槽位用一个哑值（`M.start` / `M.blank`）填。

## 交付（零 sorry / 零 admit / 零新 axiom）

* `toOld : NondetTM Q Γ → NondetTMReal.NondetTM`
* `step_subset`：新机一步 ⊆ 旧机一步（经 `cfgToOld` 编码）
* `run_subset`：新机 `reach n` ⊆ 旧机 `run n`
* `accepts_toOld`：新机 `AcceptsWithin` ⇒ 旧机 `AcceptsWithin`

## 降级（明确写出，不算证明）

1. **只做单向**：新 → 旧。反方向需要对任意旧格局解码（旧 `run` 里会出现
   编码像之外的 `Fin` 槽位），本文件不做。
2. **接受性需要 `hHalt : ∀ a, M.δ M.accept a = ∅`**：旧 `AcceptsWithin` 要求
   停机（`stepN ... = []`），新 API 不要求；没有它只能得到「到达接受态但可能还有出边」。
3. **多步只是子集**：旧 `run` 是带重数的 `List`，新 `reach` 是 `Finset`。
4. 小实例里 `decide` 只能跑在新 API 上：`Fintype.equivFin` 是 noncomputable
   （内部走 `Classical.choice`），`decide` 无法归约 `toOld` 的转移表。
-/

import PvsNP.NondetTMFresh
import PvsNP.NondetTMReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PvsNP.NondetTMBridge

noncomputable section

open PvsNP

variable {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ]

/-! ## §1 编码：状态、符号、方向 -/

/-- 新 API 的 `Dir` → 旧 API 的 `Dir`。 -/
def dirToOld : Dir → NondetTMReal.Dir
  | .left => .left
  | .stay => .stay
  | .right => .right

/-- 状态编号：`Q ≃ Fin (card Q)` 再嵌入 `Fin (card Q + 1)`。 -/
def stateToOld (q : Q) : Fin (Fintype.card Q + 1) :=
  Fin.castLE (Nat.le_succ _) (Fintype.equivFin Q q)

/-- 符号编号：`Γ ≃ Fin (card Γ)` 再嵌入 `Fin (card Γ + 1)`。 -/
def symToOld (a : Γ) : Fin (Fintype.card Γ + 1) :=
  Fin.castLE (Nat.le_succ _) (Fintype.equivFin Γ a)

/-- 解码状态；最后一个槽位（编号 `card Q`）落到哑状态 `M.start`。 -/
def stateFromOld (M : NondetTM Q Γ) (i : Fin (Fintype.card Q + 1)) : Q :=
  if h : i.val < Fintype.card Q then (Fintype.equivFin Q).symm ⟨i.val, h⟩ else M.start

/-- 解码符号；最后一个槽位（编号 `card Γ`）落到哑符号 `M.blank`。 -/
def symFromOld (M : NondetTM Q Γ) (i : Fin (Fintype.card Γ + 1)) : Γ :=
  if h : i.val < Fintype.card Γ then (Fintype.equivFin Γ).symm ⟨i.val, h⟩ else M.blank

theorem stateFromOld_toOld (M : NondetTM Q Γ) (q : Q) :
    stateFromOld M (stateToOld q) = q := by
  have hlt : (stateToOld q).val < Fintype.card Q := (Fintype.equivFin Q q).isLt
  unfold stateFromOld
  rw [dif_pos hlt]
  have hfin : (⟨(stateToOld q).val, hlt⟩ : Fin (Fintype.card Q)) = Fintype.equivFin Q q :=
    Fin.ext rfl
  rw [hfin]
  exact (Fintype.equivFin Q).symm_apply_apply q

theorem symFromOld_toOld (M : NondetTM Q Γ) (a : Γ) :
    symFromOld M (symToOld a) = a := by
  have hlt : (symToOld a).val < Fintype.card Γ := (Fintype.equivFin Γ a).isLt
  unfold symFromOld
  rw [dif_pos hlt]
  have hfin : (⟨(symToOld a).val, hlt⟩ : Fin (Fintype.card Γ)) = Fintype.equivFin Γ a :=
    Fin.ext rfl
  rw [hfin]
  exact (Fintype.equivFin Γ).symm_apply_apply a

/-! ## §2 机器转换 -/

/-- 新 API 的非确定机 → 旧 API 的非确定机。

* `nQ := card Q`，`nΓ := card Γ`；
* 旧转移表在解码后的 `(状态, 符号)` 上取新机的 `δ`，逐条编号搬运；
* 编码像之外的旧状态/符号解到 `M.start` / `M.blank`（哑值，不影响编码子机）。 -/
def toOld (M : NondetTM Q Γ) : NondetTMReal.NondetTM where
  nQ := Fintype.card Q
  nΓ := Fintype.card Γ
  start := stateToOld M.start
  blank := symToOld M.blank
  inp := fun b => symToOld (M.inp b)
  stepN := fun q a =>
    (M.δ (stateFromOld M q) (symFromOld M a)).toList.map
      (fun t => (stateToOld t.2.2, symToOld t.1, dirToOld t.2.1))

/-- 新格局 → 旧格局（逐字段编号）。 -/
def cfgToOld (M : NondetTM Q Γ) (c : Cfg Q Γ) : NondetTMReal.C (toOld M) where
  state := stateToOld c.state
  left := c.left.map symToOld
  head := symToOld c.head
  right := c.right.map symToOld

/-! ## §3 单步对应 -/

/-- 编码与「移动头」交换：先编码再走旧机 = 先走新机再编码。 -/
theorem move_comm (M : NondetTM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) :
    NondetTMReal.move (toOld M) (stateToOld s) (l.map symToOld) (symToOld a)
        (r.map symToOld) (dirToOld d)
      = cfgToOld M (M.moveN s l a r d) := by
  cases d <;> cases l <;> cases r <;> rfl

/-- **单步对应**：新机一步的每个后继，编码后都是旧机一步的后继。 -/
theorem step_subset (M : NondetTM Q Γ) (c : Cfg Q Γ) :
    ∀ c' ∈ M.stepN c, cfgToOld M c' ∈ NondetTMReal.step (toOld M) (cfgToOld M c) := by
  intro c' hc'
  simp only [NondetTM.stepN, Finset.mem_image] at hc'
  obtain ⟨t, ht, rfl⟩ := hc'
  have hs : stateFromOld M (stateToOld c.state) = c.state := stateFromOld_toOld M c.state
  have hh : symFromOld M (symToOld c.head) = c.head := symFromOld_toOld M c.head
  have hstep : NondetTMReal.step (toOld M) (cfgToOld M c)
      = (M.δ c.state c.head).toList.map
          (fun u => NondetTMReal.move (toOld M) (stateToOld u.2.2)
            (c.left.map symToOld) (symToOld u.1) (c.right.map symToOld)
            (dirToOld u.2.1)) := by
    simp [NondetTMReal.step, toOld, cfgToOld, hs, hh, List.map_map]
  rw [hstep]
  refine List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht, ?_⟩
  rw [move_comm]
  rfl

/-! ## §4 多步对应 -/

/-- **多步对应**：新机 `reach n` 里的每个格局，编码后都在旧机 `run n` 里。

旧 `run` 是带重数的 `List`，新 `reach` 是 `Finset`，因此按集合只能是 `⊆`。 -/
theorem run_subset (M : NondetTM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    ∀ c' ∈ M.reach n c,
      cfgToOld M c' ∈ NondetTMReal.run (toOld M) n (cfgToOld M c) := by
  induction n generalizing c with
  | zero =>
    intro c' hc'
    have h : c' = c := by simpa [NondetTM.reach] using hc'
    subst h
    simp [NondetTMReal.run]
  | succ n ih =>
    intro c' hc'
    obtain ⟨mid, hmid, hstep⟩ : ∃ mid ∈ M.reach n c, c' ∈ M.stepN mid := by
      simpa [NondetTM.reach, Finset.mem_biUnion] using hc'
    rw [NondetTMReal.run_succ]
    exact List.mem_flatMap.mpr
      ⟨cfgToOld M mid, ih c mid hmid, step_subset M mid c' hstep⟩

/-! ## §5 接受性对应 -/

/-- 旧 API 的接受集：恰好在编码后的 `M.accept` 上为 `true`。 -/
def accOf (M : NondetTM Q Γ) : Fin (Fintype.card Q + 1) → Bool :=
  fun i => decide (stateFromOld M i = M.accept)

theorem init_toOld (M : NondetTM Q Γ) (x : List Bool) :
    cfgToOld M (M.init x) = NondetTMReal.init (toOld M) x := by
  cases x with
  | nil => rfl
  | cons b bs =>
    simp [NondetTM.init, NondetTMReal.init, cfgToOld, toOld, List.map_map]

/-- 接受态若无出边，则编码后的格局在旧 API 意义下停机。 -/
theorem halted_toOld (M : NondetTM Q Γ) (c : Cfg Q Γ)
    (hacc : c.state = M.accept) (hHalt : ∀ a, M.δ M.accept a = ∅) :
    NondetTMReal.Halted (toOld M) (cfgToOld M c) := by
  unfold NondetTMReal.Halted
  simp [toOld, cfgToOld, stateFromOld_toOld, symFromOld_toOld, hacc, hHalt]

/-- **接受性对应**：新 API 接受 ⇒ 旧 API 接受（同一 `n`，同一输入）。

`hHalt` 是必需的：旧 API 的 `AcceptsWithin` 要求终点 `Halted`，
新 API 只要求状态是 `accept`。 -/
theorem accepts_toOld (M : NondetTM Q Γ) (hHalt : ∀ a, M.δ M.accept a = ∅)
    (x : List Bool) (n : ℕ) (h : M.AcceptsWithin x n) :
    NondetTMReal.AcceptsWithin (toOld M) (accOf M) x n := by
  obtain ⟨k, hk, c, hc, hst⟩ := h
  refine ⟨k, hk, cfgToOld M c, ?_, halted_toOld M c hst hHalt, ?_⟩
  · rw [← init_toOld]
    exact run_subset M k (M.init x) c hc
  · show decide (stateFromOld M (stateToOld c.state) = M.accept) = true
    rw [stateFromOld_toOld, hst]
    simp

/-! ## §6 小实例：把新 API 的玩具机 `toy` 转过桥 -/

section Toy

/-- 玩具机的 `Fintype` 实例（只在本地 section 生效）。 -/
local instance : Fintype ToyQ :=
  ⟨{ToyQ.q0, ToyQ.q1, ToyQ.qA}, by intro x; cases x <;> simp⟩

/-- 桥上的一步：`toy` 从初始格局走选择位 `false`，编码后落在旧机的一步里。 -/
example : cfgToOld toy (toyStepCfg toyInit false)
    ∈ NondetTMReal.step (toOld toy) (cfgToOld toy toyInit) :=
  step_subset toy toyInit _ (toyStepCfg_mem toyInit false)

/-- 源机器上 `decide` 验一个输入：3 步后恰有一条接受路径。 -/
example : (toy.acceptsAt [] 3).card = 1 := by decide

/-- 桥上三步：`toy` 唯一那条接受路径 `[false,true,true]` 的终点，编码后在旧机
`run 3` 里。 -/
example : cfgToOld toy (toyRun [false, true, true])
    ∈ NondetTMReal.run (toOld toy) 3 (cfgToOld toy toyInit) := by
  have h := toyRunFrom_runs toyInit [false, true, true]
  exact run_subset toy 3 toyInit _ (by simpa [toyRun] using h)

end Toy

/-! ## §7 axiom 检查 -/

#print axioms stateFromOld_toOld
#print axioms symFromOld_toOld
#print axioms move_comm
#print axioms step_subset
#print axioms run_subset
#print axioms init_toOld
#print axioms halted_toOld
#print axioms accepts_toOld

end

end PvsNP.NondetTMBridge
