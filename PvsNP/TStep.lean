/-
# L7cn · T 步解释器骨架（一轮 = `stepDirDecide` + `stepDirView`）

交接卡：`CARD_L7cn_T步骨架.md`。只新增，不改已有文件。

## 本轮做了什么

1. `TStep`：一轮的四元组 `(d, v, s', 步数, 出口视图)`，`tstep d v s'` 是构造；
2. `TStepRun`：`n` 轮用 `List.replicate` 折叠（不走递归，避开 `Nat.rec` 的展开成本）；
3. `TStepSpec`：一轮的契约（`Prop` 值，只定义、不展开证明成完整 T 步）；
4. `tstep_one`：一轮出口视图逐字等于 `stepDirView d v s'`（`rfl`）；
5. **核心产出：`ExitView` 回不到入口**，见第 4 节的 `no_dir_recovery` 与
   `viewOfCfg_forgets_state`——两条都是**已证**定理，不是注释里的猜测。

## 下一轮要接什么（缺口清单）

`ExitView` 是「带面 + 停机标签 + 读头位置」，它**丢掉了两样进 `stepDir` 必需的东西**：

* **(a) 方向 `d` 丢了**：`d = 0` 与 `d = 2` 在 `(v, s') = (1, 1)` 上出口视图逐字相等
  （`view0_eq_view2`），所以不存在 `g : ExitView → Fin 3` 能反推方向
  （`no_dir_recovery`）。想接第二轮，必须在 `TStep` 外层**另存 `d`**（本文件的
  `TStep.dir` 就是干这个的），不能指望从视图读。
* **(b) 状态 `Q` 丢了**：`ExitView.haltLabel` 是常量 `.settled`，而三条腿的入口
  `entryV2 / entryE / entryL` 的状态分别是 `runSt Ph.rew1 RewindV3TM.St.go` 等
  **相位系统构型**（`St (…)`，三方向互不相同，`411e6b9`）。`viewOfCfg` 对所有
  `q : Q` 给出同一个视图（`viewOfCfg_forgets_state`），所以视图无法区分「停在哪个
  相位系统的哪个状态」。回入口时状态只能**由 `d` 重建**，不能从视图恢复。

⇒ 结论：**`ExitView` 不能单独回到 `stepDir` 入口**；能回到入口的载体是
`TStep`（`d, v, s'` 在场），`ExitView` 只负责「带面相同性」这一层比较。
下一轮（真 T 步）要证的是：`tstep` 的 `exit` 与「按 `d` 选入口、跑
`stepDirDecide d` 步、再 `toView*`」逐字一致——即把
`StepDirDecide.stepDirDecide_run_*` 三条与本文件的 `tstep_one` 焊起来。

只新增 `PvsNP/TStep.lean`。零 sorry，公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/
import PvsNP.ExitView
import PvsNP.StepDirDecide

namespace PvsNP

open PvsNP (Cfg TM Dir)
open PvsNP.TapeV3 (V3Sym)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

abbrev G : Type := Option V3Sym

/-! ## 1. 一轮：`TStep`（方向 + 参数 + 步数 + 出口视图） -/

/-- 一轮 T 步的完整记录：**方向 `d` 与参数 `v s'` 必须在场**（它们回不到
`ExitView` 里，见第 4 节）。`steps` 是该方向 `stepDirDecide` 的步数，
`exit` 是 `stepDirView` 给出的出口视图。 -/
structure TStep where
  dir : Fin 3
  v : ℕ
  s' : ℕ
  steps : ℕ
  exit : ExitView
  deriving DecidableEq, Repr

/-- 构造一轮：`stepDirDecide d` 步 + `stepDirView d v s'` 出口。 -/
def tstep (d : Fin 3) (v s' : ℕ) : TStep :=
  ⟨d, v, s', StepDirDecide.stepDirDecide d, stepDirView d v s'⟩

/-- 一轮的步数就是分派表的值。 -/
theorem tstep_steps (d : Fin 3) (v s' : ℕ) :
    (tstep d v s').steps = StepDirDecide.stepDirDecide d := rfl

/-- 一轮的方向、参数原样在场（这正是 `ExitView` 缺的那部分）。 -/
theorem tstep_dir (d : Fin 3) (v s' : ℕ) : (tstep d v s').dir = d := rfl

theorem tstep_v (d : Fin 3) (v s' : ℕ) : (tstep d v s').v = v := rfl

theorem tstep_s' (d : Fin 3) (v s' : ℕ) : (tstep d v s').s' = s' := rfl

/-! ## 2. `n` 轮：`List` 折叠（`TStepRun`）

本轮的 `TStep` 每轮参数相同（骨架阶段不引入「带面喂给下一轮」的递推），
所以 `n` 轮就是 `tstep d v s'` 的 `n` 次重复。真 T 步那一轮要把它换成
`List.scanl`/显式 `Nat.rec`，把上一轮的 `ExitView` 当下一轮的入口。 -/

/-- `n` 轮的记录表。 -/
def TStepRun (n : ℕ) (d : Fin 3) (v s' : ℕ) : List TStep :=
  List.replicate n (tstep d v s')

theorem TStepRun_length (n : ℕ) (d : Fin 3) (v s' : ℕ) :
    (TStepRun n d v s').length = n := by
  simp [TStepRun]

/-- `n` 轮里每一条记录的出口视图都相同（骨架阶段的必然结果）。 -/
theorem TStepRun_forall_exit (n : ℕ) (d : Fin 3) (v s' : ℕ) :
    ∀ t ∈ TStepRun n d v s', t.exit = stepDirView d v s' := by
  intro t ht
  have h : t = tstep d v s' := List.eq_of_mem_replicate ht
  rw [h]
  rfl

/-- `n` 轮里每一条记录的方向都相同。 -/
theorem TStepRun_forall_dir (n : ℕ) (d : Fin 3) (v s' : ℕ) :
    ∀ t ∈ TStepRun n d v s', t.dir = d := by
  intro t ht
  have h : t = tstep d v s' := List.eq_of_mem_replicate ht
  rw [h]
  rfl

/-! ## 3. 一轮的 `Prop` 陈述（`TStepSpec`）

只定义、本轮不展开成完整证明：把三条腿的真停机事实（`stepDirDecide_run_*` 的
第二分量）与出口视图一致性并在一句里。第二、三、四分量用 `d = k →` 守卫，
避免把三种**互不相同的状态类型**塞进同一个谓词（`411e6b9` 的结论）。 -/

/-- 一轮的契约：按 `d` 选择的那条腿真停机（引用上游三条并列定理的停机分量），
且出口视图等于 `stepDirView d v s'`。 -/
def TStepSpec (d : Fin 3) (v s' : ℕ) : Prop :=
  (d = 0 → ∀ _hv : v < 2, ∀ _hs : s' < 2,
      (PvsNP.StepV2DecideWire.phaseTMW v s').halted
        ((PvsNP.StepV2DecideWire.phaseTMW v s').run 49
          (PvsNP.StepV2DecideEmbed.embCfg v s'
            (PvsNP.StepV2Compose.entryV2 v s')))) ∧
  (d = 1 → ∀ _hv : v < 2, ∀ _hs : s' < 2,
      (PvsNP.StepV2DecideShift.phaseTME v s').halted
        ((PvsNP.StepV2DecideShift.phaseTME v s').run 58
          (PvsNP.StepV2DecideShift.entryE v s'))) ∧
  (d = 2 → ∀ _hv : v < 2, ∀ _hs : s' < 2,
      (PvsNP.StepV2DecideLeft.phaseTML v s').halted
        ((PvsNP.StepV2DecideLeft.phaseTML v s').run 75
          (PvsNP.StepV2DecideLeft.entryL v s'))) ∧
  (tstep d v s').exit = stepDirView d v s'

/-- `TStepSpec` 成立（三个停机分量直接引 `stepDirDecide_run_*`，第四分量是 `rfl`）。
这不是完整 T 步：完整版本要把「视图 → 下一轮入口」也接上，而本文件第 4 节
证明那条路在不额外携带 `d` 的情况下走不通。 -/
theorem tstep_spec (d : Fin 3) (v s' : ℕ) : TStepSpec d v s' := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro _ hv hs
    exact (StepDirDecide.stepDirDecide_run_zero v s' hv hs).2.1
  · intro _ hv hs
    exact (StepDirDecide.stepDirDecide_run_one v s' hv hs).2.1
  · intro _ hv hs
    exact (StepDirDecide.stepDirDecide_run_two v s' hv hs).2.1

/-! ## 4. 一条闭环：`tstep_one` + 「`ExitView` 回不到入口」的两条硬定理 -/

/-- **`tstep_one`**：一轮的出口视图逐字等于 `stepDirView` 对应分支（`rfl`）。 -/
theorem tstep_one (d : Fin 3) (v s' : ℕ) :
    (tstep d v s').exit = stepDirView d v s' := rfl

theorem tstep_one_zero (v s' : ℕ) : (tstep 0 v s').exit = toView0 v s' := rfl

theorem tstep_one_one (v s' : ℕ) : (tstep 1 v s').exit = toView1 v s' := rfl

theorem tstep_one_two (v s' : ℕ) : (tstep 2 v s').exit = toView2 v s' := rfl

/-- 视图统一口径：`Cfg` 的整条带面（含读头格）+ 「已停机」标签 + 读头左侧格数。
与 `toView0/1/2` 同一套信息，但接受任意状态类型 `Q`，用来陈述「状态丢失」。 -/
def tapeFlat {Q : Type} (c : Cfg Q G) : List G :=
  c.left.reverse ++ c.head :: c.right

def viewOfCfg {Q : Type} (c : Cfg Q G) : ExitView :=
  ⟨tapeFlat c, .settled, c.left.length⟩

/-- **缺口 (b) 的硬形式**：换掉构型的状态，视图一点不变。
入口 `entryV2 / entryE / entryL` 的状态是相位系统的 `St (…)` 构型，
视图里没有任何字段记录它 ⇒ 从视图回不到入口状态。 -/
theorem viewOfCfg_forgets_state {Q : Type} (c : Cfg Q G) (q : Q) :
    viewOfCfg ⟨q, c.left, c.head, c.right⟩ = viewOfCfg c := rfl

/-- 推论：视图在 `Cfg` 上**不是单射**（`Q = Bool`，状态真假不同、带面相同）。 -/
theorem viewOfCfg_not_injective :
    ∃ c₁ c₂ : Cfg Bool G, c₁ ≠ c₂ ∧ viewOfCfg c₁ = viewOfCfg c₂ := by
  refine ⟨⟨true, [], none, []⟩, ⟨false, [], none, []⟩, ?_, rfl⟩
  intro h
  exact absurd (congrArg Cfg.state h) (by decide)

/-- 视图**保留**的部分：左带可还原（`tape.take headPos = left.reverse`）。
所以 `ExitView` 不是全丢，只丢「状态 + 方向」两样。 -/
theorem viewOfCfg_left_recover {Q : Type} (c : Cfg Q G) :
    (viewOfCfg c).tape.take (viewOfCfg c).headPos = c.left.reverse := by
  simp only [viewOfCfg, tapeFlat]
  rw [List.take_append_of_le_length (by simp)]
  simp

/-- **缺口 (a) 的硬形式（本轮最有价值的产出）**：不存在函数能从 `ExitView`
反推方向。证据：`d = 0` 与 `d = 2` 在 `(1, 1)` 上产生逐字相同的视图
（`view0_eq_view2`），而 `0 ≠ 2`。⇒ 接第二轮只能靠外层携带的 `TStep.dir`。 -/
theorem no_dir_recovery :
    ¬ ∃ g : ExitView → Fin 3,
        g (stepDirView 0 1 1) = 0 ∧ g (stepDirView 2 1 1) = 2 := by
  rintro ⟨g, h0, h2⟩
  have hv : (1 : ℕ) < 2 := by decide
  have hs : (1 : ℕ) < 2 := by decide
  have heq : stepDirView 0 1 1 = stepDirView 2 1 1 :=
    (stepDirView_cases 1 1 hv hs).1
  rw [heq] at h0
  rw [h0] at h2
  exact absurd h2 (by decide)

/-- 同一缺口的对照：`TStep` 里 `dir` 与 `exit` 是**并列存着**的两份信息，
`dir` 不是从 `exit` 读出来的。 -/
theorem dir_read_off_tstep (d : Fin 3) (v s' : ℕ) :
    (tstep d v s').dir = d ∧ (tstep d v s').exit = stepDirView d v s' :=
  ⟨rfl, rfl⟩

/-! ## 5. `decide` 小测 -/

example : (tstep 0 1 1).steps = 49 := by decide

example : (tstep 1 1 1).steps = 58 := by decide

example : (tstep 2 1 1).steps = 75 := by decide

example : (tstep 0 1 1).exit = (tstep 2 1 1).exit := by
  rw [tstep_one, tstep_one]
  exact view0_eq_view2 1 1 (by decide) (by decide)

example : (TStepRun 3 1 1 1).length = 3 := TStepRun_length 3 1 1 1

/-! ## 6. 公理表 -/

#print axioms tstep_one
#print axioms tstep_spec
#print axioms TStepRun_forall_exit
#print axioms viewOfCfg_forgets_state
#print axioms viewOfCfg_left_recover
#print axioms no_dir_recovery

end PvsNP
