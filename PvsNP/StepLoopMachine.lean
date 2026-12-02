/-
# L7dk · 回环机：第二轮是「接着跑」，不是「换台机器重跑」

卡：`CARD_L7dk_回环机.md`。只新增本文件，不改任何已有文件，只 import。

`ddbec46` / `TStepFullRun.lean` 把 n 轮写成 `TStepFull`（回灌 → 重新构造出口），
文件头诚实点名两处缺口：
(a) 停机配置属于 `St (stepV2Wire …)`，入口属于另一台机器，库里缺「停机 → 入口」嵌入引理，
    所以第二次运行是「换机器重跑」；
(b) d=1 每轮 `v ↦ v+2`，`run 58` 只有单参数版。

本文件补 (a)：不再抽象地回灌，而是把回环做成**一台真的 `TM`**。
`PvsNP.LoopWrap.loopWrap`（`S6` 已建）正是这东西：状态空间 `Q ⊕ CQ`，回合机 `R`
停在 `accept` 时一步跳到步钟起点、**带面逐字不动**；步钟 `accept` 时一步跳回 `R.start`。
本文件只补上「步钟」这一件，并把「回环一轮」写成定理：

1. `feedClock β`：三态步钟（起点 `0`，一步进 `accept = 1`，再停），带面**从不改**；
2. `feedBack β R := loopWrap R (feedClock β)`：**回环机**。它没有可达的停机态
   （`reject = 2` 永不到），语义就是「一圈一圈接着跑」；
3. **`feedBack_round`（本卡核心，(a) 的定理形态）**：`R` 从 `c` 跑 `m` 步停在自己
   `accept` 时，回环机 `m + 3` 步后落在 `upL ⟨R.start, 同一带面⟩` ——
   **接受态就是下一轮的入口**（带面/读头逐字不变，只把状态标签换回起点）；
4. `feedBack_iterate`：`T` 轮 = `T * (m+3)` 步，`TM.run_add` 级别的真复合；
5. 回灌层对齐：d=0 / d=2 的 `entryFromFull (step2Full …) = entryFromFull …`
   —— 下一轮的**机器参数逐字相同**，这就是「同一台机器接着跑」；
6. d=1：(b) 那条在库里其实是 `∀ v` 的（`stepDirDecide_run_one`），
   第 k 轮的机器参数是 `v + 2k`，用 `TStepFull_one_next` 写实。

## 诚实边界

`feedBack_round` 带 `hsafeR : ∀ j < m, ¬ R.halted (R.run j c)`（「m 是**首**停」）：
库里只有 `*_halted`（第 m 步停机），**没有**「之前不停机」的定理，故它作为假设保留，
不编、不靠 `decide` 蒙（真机 `m = 49 / 58 / 75`，`decide` 跑不动）。
-/
import PvsNP.LoopWrap
import PvsNP.TStepFullRun

namespace PvsNP
namespace StepLoopMachine

open PvsNP (TM Cfg Dir)
open PvsNP.LoopWrap (loopWrap upL upR run_one run_succ' stepSum stepSum_succ
  run_round_continue run_iterate)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-! ## 1. 步钟：一步进 `accept`，带面从不改 -/

/-- **三态步钟**：`start = 0`、`accept = 1`、`reject = 2`；从 `0` 一步进 `1`，
其后 **`stay` 且不动带面**。`accept ≠ reject`，故 `loopWrap` 的「继续」分支可达。 -/
def feedClock (β : Γ) : TM (Fin 3) Γ where
  start := 0
  accept := 1
  reject := 2
  blank := β
  inp := fun _ => β
  δ := fun q g => if q = 0 then (1, g, Dir.stay) else (q, g, Dir.stay)

@[simp] theorem feedClock_start (β : Γ) : (feedClock β).start = 0 := rfl

@[simp] theorem feedClock_accept (β : Γ) : (feedClock β).accept = 1 := rfl

@[simp] theorem feedClock_reject (β : Γ) : (feedClock β).reject = 2 := rfl

theorem feedClock_accept_ne_reject (β : Γ) : (feedClock β).accept ≠ (feedClock β).reject := by
  show (1 : Fin 3) ≠ 2
  decide

/-- 起点不停机（`0 ≠ 1`、`0 ≠ 2`）。 -/
theorem feedClock_not_halted_start (β : Γ) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (feedClock β).halted (⟨0, l, a, r⟩ : Cfg (Fin 3) Γ) := by
  show ¬ ((0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2)
  rintro (h | h) <;> exact absurd h (by decide)

/-- **起点一步**：状态 `0 → 1`，带面/读头逐字不动。 -/
theorem feedClock_step_start (β : Γ) (l : List Γ) (a : Γ) (r : List Γ) :
    (feedClock β).step ⟨0, l, a, r⟩ = ⟨1, l, a, r⟩ := by
  simp [TM.step, TM.move, TM.halted, feedClock]

/-- **一步之后就是 `accept`**，且带面不动（`run 1 = step`）。 -/
theorem feedClock_run_one (β : Γ) (l : List Γ) (a : Γ) (r : List Γ) :
    (feedClock β).run 1 ⟨0, l, a, r⟩ = ⟨1, l, a, r⟩ := by
  rw [run_one]
  exact feedClock_step_start β l a r

/-! ## 2. 回环机：`feedBack` -/

/-- **回环机**：回合机 `R` + 步钟 `feedClock β`。
语义：`R` 跑到 `accept` → 带面不动、状态跳回 `R.start`（下一轮）；
步钟 `accept` → 跳回 `R.start`。停机态 `inr reject` 不可达 ⇒ 永远一圈圈接着跑。 -/
def feedBack (β : Γ) (R : TM Q Γ) : TM (Q ⊕ Fin 3) Γ :=
  loopWrap R (feedClock β)

/-- 回环机的起点就是 `R` 的起点（抬升）。 -/
theorem feedBack_start (β : Γ) (R : TM Q Γ) :
    (feedBack β R).start = Sum.inl R.start := rfl

/-- 卡里那个名字：`stepV2Loop` = 回环机（把回合机 `R` 接上步钟，接受即回起点）。 -/
abbrev stepV2Loop (β : Γ) (R : TM Q Γ) : TM (Q ⊕ Fin 3) Γ := feedBack β R

/-! ## 3. 核心（卡第 1 条）：接受态 = 下一轮入口 -/

/-- **`feedBack_round`（(a) 的定理形态）**：
`R` 从 `c` 跑 `m` 步**首次**停在自己的 `accept`，则回环机 `m + 3` 步后落在
`upL ⟨R.start, 同一带面⟩`：
* 带面（`left` / `head` / `right`）**逐字不变**；
* 唯一变化是状态标签 `accept → R.start`。

这就是「第二轮接着跑」——机器是同一台 `feedBack β R`，不是新机器。 -/
theorem feedBack_round (β : Γ) (R : TM Q Γ) (hbl : R.blank = β)
    (c : Cfg Q Γ) (m : ℕ)
    (hsafeR : ∀ j < m, ¬ R.halted (R.run j c))
    (haccR : (R.run m c).state = R.accept) :
    (feedBack β R).run (m + 3) (upL (CQ := Fin 3) c)
      = upL (CQ := Fin 3) ⟨R.start, (R.run m c).left, (R.run m c).head,
          (R.run m c).right⟩ := by
  have hc' : (⟨(feedClock β).start, (R.run m c).left, (R.run m c).head,
      (R.run m c).right⟩ : Cfg (Fin 3) Γ)
      = ⟨0, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩ := rfl
  have hsafeC : ∀ j < 1, ¬ (feedClock β).halted
      ((feedClock β).run j ⟨(feedClock β).start, (R.run m c).left,
        (R.run m c).head, (R.run m c).right⟩) := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    show ¬ (feedClock β).halted ⟨0, _, _, _⟩
    exact feedClock_not_halted_start β _ _ _
  have haccC : ((feedClock β).run 1 ⟨(feedClock β).start, (R.run m c).left,
      (R.run m c).head, (R.run m c).right⟩).state = (feedClock β).accept := by
    rw [show ((feedClock β).start) = 0 from rfl]
    rw [feedClock_run_one]
    rfl
  have hmain := run_round_continue R (feedClock β) hbl c m 1
    ⟨(feedClock β).start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩
    hsafeR haccR rfl (feedClock_accept_ne_reject β) hsafeC haccC
  -- 把步钟那一步的带面展开（`run 1` 不动带面）
  have hcfg : (feedClock β).run 1
      ⟨(feedClock β).start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩
      = ⟨1, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩ := by
    rw [show ((feedClock β).start) = 0 from rfl]
    exact feedClock_run_one β _ _ _
  rw [hcfg] at hmain
  simpa [feedBack, show m + 1 + 1 + 1 = m + 3 by omega] using hmain

/-! ## 4. 多轮：真 `TM.run` 复合（不是 `Nat.rec` 语义重写） -/

/-- `stepSum` 取常数：`T` 轮每轮 `k` 步，总步数 `T * k`。 -/
theorem stepSum_const (k : ℕ) : ∀ T : ℕ, stepSum (fun _ => k) T = T * k
  | 0 => by simp
  | T + 1 => by
    rw [stepSum_succ, stepSum_const k T]
    ring

/-- **`feedBack_iterate`**：若每轮都是「`R` 跑 `m` 步停下、交回起点」，
则 `T` 轮 = `T * (m+3)` 步，端点配置由 `c` 序列给出。
（复合来自 `TM.run_add`，不是把 `Nat.rec` 当机器。） -/
theorem feedBack_iterate (β : Γ) (R : TM Q Γ) (T m : ℕ) (c : ℕ → Cfg Q Γ)
    (hround : ∀ i < T, (feedBack β R).run (m + 3) (upL (CQ := Fin 3) (c i))
      = upL (CQ := Fin 3) (c (i + 1))) :
    (feedBack β R).run (T * (m + 3)) (upL (CQ := Fin 3) (c 0))
      = upL (CQ := Fin 3) (c T) := by
  have h := run_iterate R (feedClock β) T c (fun _ => m + 3) hround
  rwa [stepSum_const] at h

/-! ## 5. 回灌层对齐：同一台机器 vs 参数前进 -/

/-- **d=0：下一轮的入口 = 这一轮的入口**（逐字）。
⇒ 第二轮的机器参数（`v`、`s'`、方向）与第一轮**完全相同**，这就是「同一台机器接着跑」。 -/
theorem loop_same_machine_zero (v s' : ℕ) :
    entryFromFull (step2Full (exitFullCfg 0 v s')) = entryFromFull (exitFullCfg 0 v s') := by
  rw [step2Full_zero]

/-- **d=2：同上**（`v`、`s'`、方向 2 全部逐字保留）。 -/
theorem loop_same_machine_two (v s' : ℕ) :
    entryFromFull (step2Full (exitFullCfg 2 v s')) = entryFromFull (exitFullCfg 2 v s') := by
  rw [step2Full_two]

/-- **d=1（(b) 的参数化）**：第 `k` 轮之后的入口是 `⟨1, v + 2k + 2, s'⟩`，
即第 `k+1` 轮的机器参数是 `v + 2(k+1)` —— 参数在变，但**变化是定理**（不是「只有单参数版」）。
`stepDirDecide_run_one` 本身对 `∀ v s'` 成立，故每轮都能实例化。 -/
theorem loop_one_param (k v s' : ℕ) :
    (entryFromFull (TStepFull k (exitFullCfg 1 v s'))).v = v + 2 * k + 2 := by
  rw [TStepFull_one_next]

/-- 三条腿 n 轮后仍是同一方向（回环不换腿）。 -/
theorem loop_dir_stable (n : ℕ) (c : FullCfg) : dirOfFull (TStepFull n c) = dirOfFull c :=
  TStepFull_dir n c

/-- d=0 / d=2 跑 n 轮后逐字回到出发构型（带面、读头、状态都不动）：
配合 `feedBack_round` 即「同一台机器跑了 n 圈，每圈都回到同一入口」。 -/
theorem loop_zero_cfg (n v s' : ℕ) :
    TStepFull n (exitFullCfg 0 v s') = exitFullCfg 0 v s' :=
  TStepFull_zero_cfg n v s'

theorem loop_two_cfg (n v s' : ℕ) :
    TStepFull n (exitFullCfg 2 v s') = exitFullCfg 2 v s' :=
  TStepFull_two_cfg n v s'

/-! ## 6. `decide` 小测 -/

example : (feedClock (some PvsNP.TapeV3.V3Sym.hd)).accept
    ≠ (feedClock (some PvsNP.TapeV3.V3Sym.hd)).reject :=
  feedClock_accept_ne_reject _

example : stepSum (fun _ => 5) 4 = 20 := by decide

example : (2 : Fin 3) ≠ 1 := by decide

example (v s' : ℕ) :
    (entryFromFull (TStepFull 3 (exitFullCfg 1 v s'))).v = v + 8 := by
  rw [loop_one_param]

/-! ## 7. 公理表 -/

#print axioms feedClock_accept_ne_reject
#print axioms feedClock_not_halted_start
#print axioms feedClock_step_start
#print axioms feedClock_run_one
#print axioms feedBack_round
#print axioms stepSum_const
#print axioms feedBack_iterate
#print axioms loop_same_machine_zero
#print axioms loop_same_machine_two
#print axioms loop_one_param
#print axioms loop_dir_stable
#print axioms loop_zero_cfg
#print axioms loop_two_cfg

end StepLoopMachine
end PvsNP
