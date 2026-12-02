/-
# L7dh · 完整构型跑 n 轮：`TStepFull` 与真机的对应

卡：`CARD_L7dh_完整构型跑n轮.md`。只新增本文件，不改任何已有文件，只 import。

`90094e4` 给了三条腿的**出口完整构型** `exitFullCfg d v s'`
（带面 = `exitTape`，读头 = `exitHeadPos`，状态 = `exitSt d`）以及回灌
`entryFromFull`（方向从状态读、`v` 从带面读、`s'` 从带面读）。

本文件把它**迭代起来**，并且把「不动 ≠ 退化」证清：

1. `step2Full`：回灌出一轮的入口 → 按方向取**该腿出口**完整构型（就是 `exitFullCfg`）；
2. `TStepFull n`：`Nat.rec` 迭代 `n` 轮；
3. `TStepFull_dir`：方向在 n 轮里守恒（每条腿各自不变）；
4. `TStepFull_one_cfg` / `TStepFull_one_v`：d=1 的带面计数 `v` 每轮 `+2`，n 轮后 `v + 2n`
   —— 这是落在**带面数据格**上的真计数，不是编的常数；
5. `TStepFull_zero_two_stable`（本卡核心）：d=0 / d=2 n 轮后 `v`、带面、读头**都不变**，
   但两条腿的完整构型**逐轮仍然不等**（状态 `exitSt 0 ≠ exitSt 2` = `phAcc` vs `PhL.base phAcc`）。
   所以「不动」= 每条腿各自稳定，**不是**两条腿塌成一条：`dirOfFull` 每轮都还读得出 0 / 2。

## 诚实边界（第 5 条：n 轮焊真机）

焊上的是**单轮**（第 6 节）：三条腿的起始出口构型带面逐字等于 `run 49 / 58 / 75` 的停机带面
（`stepDirDecide_run_*` 的出口）。**n 轮复合焊不上**，缺两样（都没有，不编）：
(a) 停机配置属于 `St (stepV2Wire …)`，入口属于 `St (stepV2 …)` / `St (stepV2DecideShift …)` 等
    不同类型的机器，库里没有「停机配置 → 同参数入口配置」的嵌入/回灌引理，
    所以第二次运行不是「同一台机器接着跑」而是「换一台新机器从入口重跑」；
(b) d=1 每轮参数 `v ↦ v + 2`，第二轮要 `run 58` 的入口是 `v+2`（`v < 2` 下不可满足），
    所以 n 轮是 `run 58` 在参数 `v, v+2, v+4, …` 上的复合，库里只有单参数版。
`TStepFull` 恰好把 (a) 的「换机器重跑」写成了 `step2Full` 的语义（回灌 → 重新构造出口），
但要和 `TM.run` 的 n 次复合对齐，还需要那条缺失的嵌入引理。
-/
import PvsNP.TStepFullCfg

namespace PvsNP

open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepV2DecideWire (phaseTMW)
open PvsNP.StepV2DecideShift (phaseTME entryE)
open PvsNP.StepV2DecideLeft (phaseTML entryL)
open PvsNP.StepV2DecideEmbed (embCfg)
open PvsNP.StepV2Compose (entryV2)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 一轮：回灌 → 取该腿出口完整构型 -/

/-- **真一轮**：从完整构型回灌出入 `(dir, v, s')`，按 `dir` 取该腿的**出口完整构型**。
`stepDirDecide` 已证三轮分别 49 / 58 / 75 步真停机，出口形态与 `exitFullCfg` 焊死（§6）。 -/
def step2Full (c : FullCfg) : FullCfg :=
  exitFullCfg (entryFromFull c).dir (entryFromFull c).v (entryFromFull c).s'

/-- 一轮用到的入口就是 `entryFromFull c`（定义性）。 -/
theorem step2Full_entry (c : FullCfg) :
    entryFromFull c = ⟨(entryFromFull c).dir, (entryFromFull c).v, (entryFromFull c).s'⟩ := rfl

/-- **一轮的出口形态**：从某腿出口构型出发，下一轮出口的 `v` 加上该腿的读头位移。
（`exitFullCfg d v s'` 回灌出 `⟨d, v + exitHeadPos, s'⟩`，再作出口。） -/
theorem step2Full_exit (d : Fin 3) (v s' : ℕ) :
    step2Full (exitFullCfg d v s') = exitFullCfg d (v + exitHeadPos d v s') s' := by
  unfold step2Full
  rw [fullCfg_roundtrip]

/-- d=0：读头位移 0 ⇒ `step2Full` 在该腿上**恒等**（这就是「不动」的来源）。 -/
theorem step2Full_zero (v s' : ℕ) :
    step2Full (exitFullCfg 0 v s') = exitFullCfg 0 v s' := by
  rw [step2Full_exit]
  simp [exitHeadPos_zero]

/-- d=1：读头位移 2 ⇒ 每轮 `v ↦ v + 2`（真前进两格）。 -/
theorem step2Full_one (v s' : ℕ) :
    step2Full (exitFullCfg 1 v s') = exitFullCfg 1 (v + 2) s' := by
  rw [step2Full_exit, exitHeadPos_one]

/-- d=2：读头位移 0 ⇒ 该腿上也**恒等**。 -/
theorem step2Full_two (v s' : ℕ) :
    step2Full (exitFullCfg 2 v s') = exitFullCfg 2 v s' := by
  rw [step2Full_exit]
  simp [exitHeadPos_two]

/-- 方向在**一步**里守恒：下一轮的腿就是这一轮的腿。 -/
theorem step2Full_dir (c : FullCfg) : dirOfFull (step2Full c) = dirOfFull c := by
  unfold step2Full
  rw [dirOfFull_exitFullCfg]
  rfl

/-! ## 2. `n` 轮迭代（`Nat.rec`） -/

/-- `n` 轮：每轮 `step2Full`。 -/
def TStepFull : ℕ → FullCfg → FullCfg
  | 0, c => c
  | n + 1, c => TStepFull n (step2Full c)

theorem TStepFull_zero (c : FullCfg) : TStepFull 0 c = c := rfl

theorem TStepFull_succ (n : ℕ) (c : FullCfg) :
    TStepFull (n + 1) c = TStepFull n (step2Full c) := rfl

/-! ## 3. 方向在 n 轮里守恒（第 2 条，三条腿各自不变） -/

theorem TStepFull_dir (n : ℕ) (c : FullCfg) :
    dirOfFull (TStepFull n c) = dirOfFull c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show dirOfFull (TStepFull n (step2Full c)) = dirOfFull c
    rw [ih, step2Full_dir]

/-- d=0 的腿 n 轮后仍是 0。 -/
theorem TStepFull_dir_zero (n v s' : ℕ) :
    dirOfFull (TStepFull n (exitFullCfg 0 v s')) = 0 := by
  rw [TStepFull_dir, dirOf_full_zero]

/-- d=1 的腿 n 轮后仍是 1。 -/
theorem TStepFull_dir_one (n v s' : ℕ) :
    dirOfFull (TStepFull n (exitFullCfg 1 v s')) = 1 := by
  rw [TStepFull_dir, dirOf_full_one]

/-- d=2 的腿 n 轮后仍是 2（带面版会读成 0，见 `entryFromFull_two_dir`）。 -/
theorem TStepFull_dir_two (n v s' : ℕ) :
    dirOfFull (TStepFull n (exitFullCfg 2 v s')) = 2 := by
  rw [TStepFull_dir, dirOf_full_two]

/-! ## 4. 逐腿形态：n 轮之后每条腿长什么样 -/

/-- d=0：n 轮后**逐字还是出发的出口构型**（恒等迭代）。 -/
theorem TStepFull_zero_cfg (n v s' : ℕ) :
    TStepFull n (exitFullCfg 0 v s') = exitFullCfg 0 v s' := by
  induction n generalizing v s' with
  | zero => rfl
  | succ n ih =>
    show TStepFull n (step2Full (exitFullCfg 0 v s')) = exitFullCfg 0 v s'
    rw [step2Full_zero]
    exact ih v s'

/-- d=2：同 d=0，n 轮后**逐字不变**。 -/
theorem TStepFull_two_cfg (n v s' : ℕ) :
    TStepFull n (exitFullCfg 2 v s') = exitFullCfg 2 v s' := by
  induction n generalizing v s' with
  | zero => rfl
  | succ n ih =>
    show TStepFull n (step2Full (exitFullCfg 2 v s')) = exitFullCfg 2 v s'
    rw [step2Full_two]
    exact ih v s'

/-- d=1：n 轮后带面参数是 `v + 2n`（每轮真前进 2 格）。 -/
theorem TStepFull_one_cfg (n v s' : ℕ) :
    TStepFull n (exitFullCfg 1 v s') = exitFullCfg 1 (v + 2 * n) s' := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    show TStepFull n (step2Full (exitFullCfg 1 v s')) = exitFullCfg 1 (v + 2 * (n + 1)) s'
    rw [step2Full_one, ih]
    congr 1
    omega

/-! ## 5. d=1 的真计数（第 3 条） -/

/-- **n 轮后带面数据格 `v` 是 `v + 2n`**（真计数，落在 `b _` 上）。 -/
theorem TStepFull_one_v (n v s' : ℕ) :
    readV ((TStepFull n (exitFullCfg 1 v s')).tape) = v + 2 * n := by
  rw [TStepFull_one_cfg]
  simp [readV_exit]

/-- 交叉验证：n 轮之后的**下一轮入口** `v` 是 `v + 2n + 2`（= `+2n` 再越过读头 2 格），
与 `TStepReal_one_v` 的 `v + 2n` 对同一条腿一致（那里 `n` 从入口起算，这里从出口起算差一轮）。 -/
theorem TStepFull_one_next (n v s' : ℕ) :
    entryFromFull (TStepFull n (exitFullCfg 1 v s')) = ⟨1, v + 2 * n + 2, s'⟩ := by
  rw [TStepFull_one_cfg, fullCfg_roundtrip]
  simp [exitHeadPos_one]

/-! ## 6. 单轮焊真机（第 5 条能做到的部分） -/

/-- d=0 起始出口构型的带面 = 49 步真停机的带面（`exitFullCfg_tape_zero_is_run` 转写）。 -/
theorem TStepFull_zero_weld (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (TStepFull 0 (exitFullCfg 0 v s')).tape
      = ShiftRightV3TM.tapeΓ
          ((phaseTMW v s').run 49
            (StepV2DecideEmbed.embCfg v s' (StepV2Compose.entryV2 v s'))) := by
  rw [TStepFull_zero]
  exact exitFullCfg_tape_zero_is_run v s' hv hs

/-- d=1 起始出口构型的带面 = 58 步真停机的带面。 -/
theorem TStepFull_one_weld (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (TStepFull 0 (exitFullCfg 1 v s')).tape
      = ShiftRightV3TM.tapeΓ ((phaseTME v s').run 58 (entryE v s')) := by
  rw [TStepFull_zero, exitFullCfg_tape]
  exact exitTape_eq_run_one v s' hv hs

/-- d=2 起始出口构型的带面 = 75 步真停机的带面。 -/
theorem TStepFull_two_weld (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (TStepFull 0 (exitFullCfg 2 v s')).tape
      = ShiftLeftV3TM.tapeΓ ((phaseTML v s').run 75 (entryL v s')) := by
  rw [TStepFull_zero, exitFullCfg_tape]
  exact exitTape_eq_run_two v s' hv hs

/-! ## 7. **核心（第 4 条）**：`v` 不变，但靠状态逐轮仍可分 -/

/-- 两条静止腿 n 轮后的状态分量：各自还是自己的相位。 -/
theorem TStepFull_zero_two_st (n v s' : ℕ) :
    (TStepFull n (exitFullCfg 0 v s')).st = exitSt 0 ∧
    (TStepFull n (exitFullCfg 2 v s')).st = exitSt 2 := by
  rw [TStepFull_zero_cfg, TStepFull_two_cfg]
  exact ⟨rfl, rfl⟩

/-- **本卡核心**：d=0 与 d=2 跑 n 轮后
* 带面逐字相等（`exitTape_zero_eq_two`）；
* 读头位置同为 0；
* 两边的带面计数 `v` 都**没变**（不退化、不漂移）；
* 但两条腿的完整构型**仍不相等** —— 分开它们的是状态 `exitSt 0 ≠ exitSt 2`。

所以「n 轮不动」是**两条腿各自稳定**，不是塌成一条：只要还看状态，方向就还分得开
（下一条 `TStepFull_zero_two_dir` 把这句写实）。 -/
theorem TStepFull_zero_two_stable (n v s' : ℕ) :
    (TStepFull n (exitFullCfg 0 v s')).tape = (TStepFull n (exitFullCfg 2 v s')).tape ∧
    (TStepFull n (exitFullCfg 0 v s')).headPos
      = (TStepFull n (exitFullCfg 2 v s')).headPos ∧
    readV ((TStepFull n (exitFullCfg 0 v s')).tape) = v ∧
    readV ((TStepFull n (exitFullCfg 2 v s')).tape) = v ∧
    TStepFull n (exitFullCfg 0 v s') ≠ TStepFull n (exitFullCfg 2 v s') := by
  rw [TStepFull_zero_cfg, TStepFull_two_cfg]
  refine ⟨?_, ?_, ?_, ?_, fullCfg_separates v s'⟩
  · simp [exitTape_zero_eq_two]
  · simp [exitHeadPos_zero, exitHeadPos_two]
  · simp [readV_exit]
  · simp [readV_exit]

/-- **「不动 ≠ 退化」的定理形态**：n 轮后两条腿的**方向仍各自读得回 0 和 2**，
虽然 `v` 都没动、带面逐字相同。（方向来自状态，正是 `fullCfg_separates` 的那一件。） -/
theorem TStepFull_zero_two_dir (n v s' : ℕ) :
    (TStepFull n (exitFullCfg 0 v s')).st = exitSt 0 ∧
    (TStepFull n (exitFullCfg 2 v s')).st = exitSt 2 ∧
    dirOfFull (TStepFull n (exitFullCfg 0 v s')) = 0 ∧
    dirOfFull (TStepFull n (exitFullCfg 2 v s')) = 2 :=
  ⟨(TStepFull_zero_two_st n v s').1, (TStepFull_zero_two_st n v s').2,
   TStepFull_dir_zero n v s', TStepFull_dir_two n v s'⟩

/-- 逐轮（对每个 `k ≤ n`）都可分：跑 `k` 轮后两条腿仍不等。 -/
theorem TStepFull_zero_two_stable_all (n v s' : ℕ) :
    ∀ k ≤ n, TStepFull k (exitFullCfg 0 v s') ≠ TStepFull k (exitFullCfg 2 v s') := by
  intro k _
  exact (TStepFull_zero_two_stable k v s').2.2.2.2

/-! ## 8. `decide` 小测 -/

example : TStepFull 5 (exitFullCfg 0 1 1) = exitFullCfg 0 1 1 := TStepFull_zero_cfg 5 1 1

example : TStepFull 5 (exitFullCfg 2 1 1) = exitFullCfg 2 1 1 := TStepFull_two_cfg 5 1 1

example : readV ((TStepFull 4 (exitFullCfg 1 1 1)).tape) = 9 := by
  rw [TStepFull_one_v]

example : TStepFull 3 (exitFullCfg 0 1 1) ≠ TStepFull 3 (exitFullCfg 2 1 1) :=
  (TStepFull_zero_two_stable 3 1 1).2.2.2.2

example : dirOfFull (TStepFull 7 (exitFullCfg 2 0 0)) = 2 := TStepFull_dir_two 7 0 0

/-! ## 9. 公理表 -/

#print axioms step2Full_exit
#print axioms step2Full_zero
#print axioms step2Full_one
#print axioms step2Full_two
#print axioms step2Full_dir
#print axioms TStepFull_dir
#print axioms TStepFull_dir_zero
#print axioms TStepFull_dir_one
#print axioms TStepFull_dir_two
#print axioms TStepFull_zero_cfg
#print axioms TStepFull_two_cfg
#print axioms TStepFull_one_cfg
#print axioms TStepFull_one_v
#print axioms TStepFull_one_next
#print axioms TStepFull_zero_weld
#print axioms TStepFull_one_weld
#print axioms TStepFull_two_weld
#print axioms TStepFull_zero_two_st
#print axioms TStepFull_zero_two_stable
#print axioms TStepFull_zero_two_dir
#print axioms TStepFull_zero_two_stable_all

end PvsNP
