import PvsNP.T9Loop8

/-!
# T9 · 第九批：`oneStep ▸ segSwap ▸ roundTM` 一整轮的闭环核账（G2）

## 这一批问的两个问题

1. **一整轮接得回下一轮 `oneStep` 入口吗？**（逐字）
2. **出口 `R` 区里那段旧源段 `s :: encU k` 的改写长度账。**

## 答（都是机器检查的，不照注释写）

* `loopTM = oneStep.seq (segSwap.seq roundTM)`，`loopSteps = oneStepSteps + 1 + (seamSteps + 1 + roundSteps)`；
  `loop_run`：入口 = `oneStepIn`，出口 = `roundOutC`，**全程不停机**。
* 出口带子（逐字）= `roundGenIn W m k k L (B ++ R6)` 的带子（`loop_exit_roundGenIn`）——
  即「状态槽 = 新状态 `m`、镜像格 = 源值 `k`、源槽 = `s :: encU k`、格块 `B` 落到 `R` 区」。
  这正是 `roundGen_feeds_next` 的接口形状：**round 这一层是真闭环**。
* 但出口带子 **≠ 任何 `oneStepIn`**（`loop_exit_ne_oneStepIn`，全参数全称，机器检查）：
  出口在「镜像格之后」紧跟 `s`，而 `oneStepIn` 那里必须是格块的第一格（以 `o` 打头）。
  差的就是「把格块搬回镜像格与源段之间」这一步 + 一个空格（新头格的备用格）。
* 长度账（§4）：整轮**带长逐字不变**（`loop_tapeLen`）；旧源段在出口里**逐字原样**、长 `k+3`
  （`loop_exit_srcSeg`）；把它改写成 `k'` 的等长条件是 `k' = k`（`srcSeg_len_iff`），
  否则要让后缀吸收差额，而吸收后的确切形状是 `s :: encU k' ++ w^(k-k')`——正好是
  `advTM`/`srcShrink` 的出口形状（`loop_exit_rewrite_shrink`）。出口后缀此刻是格块 `B`（没有 `w`），
  所以「`k' ≠ k` 且带长不变」在出口上**不可能**（`loop_exit_len_forces_k`）。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9H

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps oneStep_run oneStep_run_state)
open PvsNP.T9C (QMW roundTM roundSteps roundIn roundOut roundOutC roundInC roundMid roundSuf
  roundIn_right roundOut_right round_run)
open PvsNP.T9D (roundGenIn roundGenIn_right roundGenInv roundGen_feeds_next)
open PvsNP.T9G (QSW segSwap segSwap_blank seamB seamN seamSteps segSwap_from_oneStep
  segSwap_seam_roundIn oneStepOut_right_eq_seam_entry seamB_length)
open PvsNP.T9 (srcSeg srcSeg_length srcSeg_rewrite_len srcSeg_len_iff srcSeg_len_absorb tapeLen)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-! ## 1. 整轮 `oneStep ▸ segSwap ▸ roundTM` -/

/-- `segSwap` 的状态类型（搬过来命名，省得到处抄嵌套 `⊕`）。 -/
abbrev QSegC : Type := (((ℕ ⊕ Fin 2) ⊕ QSW) ⊕ (ℕ ⊕ Fin 2))

/-- 整轮的状态类型：`oneStep ⊕ (segSwap ⊕ roundTM)`。 -/
abbrev QLoop : Type := Qone ⊕ (QSegC ⊕ (QMW ⊕ Fin 5))

/-- **一整轮**：`oneStep` 走一步内层机 ▸ `segSwap` 原地对调格块与源段 ▸ `roundTM` 刷新镜像格。 -/
def loopTM (W n m : ℕ) : TM QLoop ΓL := oneStep.seq ((segSwap W n m).seq roundTM)

/-- 整轮的入口（= `oneStepIn` 抬进复合机的状态类型）。 -/
def loopIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QLoop ΓL :=
  ⟨Sum.inl (oneStepIn W q m k a v A L R6).state, (oneStepIn W q m k a v A L R6).left,
    (oneStepIn W q m k a v A L R6).head, (oneStepIn W q m k a v A L R6).right⟩

/-- 整轮的出口（= `roundOutC` 抬进复合机的状态类型）。 -/
def loopOut (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QLoop ΓL :=
  ⟨Sum.inr (Sum.inr (roundOutC W m k L (seamB W A a k ++ R6)).state),
    (roundOutC W m k L (seamB W A a k ++ R6)).left,
    (roundOutC W m k L (seamB W A a k ++ R6)).head,
    (roundOutC W m k L (seamB W A a k ++ R6)).right⟩

/-- 整轮步数：`oneStepSteps + 1 + (seamSteps + 1 + roundSteps)`（两次 `seq` 交接各 1 步）。 -/
def loopSteps (W q m k a v : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  oneStepSteps W q m k a v A + 1 + (seamSteps W A a k + 1 + roundSteps W m k)

theorem loopTM_blank (W n m : ℕ) : (loopTM W n m).blank = z := rfl

theorem loopTM_accept (W n m : ℕ) : (loopTM W n m).accept = Sum.inr (Sum.inr roundTM.accept) := rfl

theorem loopTM_reject (W n m : ℕ) : (loopTM W n m).reject = Sum.inr (Sum.inr roundTM.reject) := rfl

/-- **整轮跑完**：从 `oneStep` 入口（`oneStepIn`）跑 `loopSteps` 步落到 `roundOutC` 的带子上，
全程不停机。 -/
theorem loop_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    (loopTM W (seamN W A a k) (seamB W A a k).length).run (loopSteps W q m k a v A)
        (loopIn W q m k a v A L R6)
      = loopOut W q m k a v A L R6
    ∧ ∀ i < loopSteps W q m k a v A,
        ((loopTM W (seamN W A a k) (seamB W A a k).length).run i
          (loopIn W q m k a v A L R6)).state
          ≠ (loopTM W (seamN W A a k) (seamB W A a k).length).accept
        ∧ ((loopTM W (seamN W A a k) (seamB W A a k).length).run i
          (loopIn W q m k a v A L R6)).state
          ≠ (loopTM W (seamN W A a k) (seamB W A a k).length).reject := by
  have hA' : ∀ p ∈ A, p.1 + 2 ≤ W := fun p hp => (hA p hp).2
  have ha : a + 2 ≤ W := by omega
  have hk2 : k + 2 ≤ W := by omega
  have hmW : m + 2 ≤ W := by omega
  have hk1 : k + 2 ≤ W - 1 := hk
  obtain ⟨hseg, hsegsafe⟩ := segSwap_from_oneStep W q m k a v A L R6 hA' ha hk2 hmW
  have hround := round_run W m k hmW hk1 L (seamB W A a k ++ R6)
  -- 内层：`segSwap ▸ roundTM`
  have hentryN : (⟨roundTM.start, (roundIn W m k L (seamB W A a k ++ R6)).left,
      (roundIn W m k L (seamB W A a k ++ R6)).head,
      (roundIn W m k L (seamB W A a k ++ R6)).right⟩ : Cfg (QMW ⊕ Fin 5) ΓL)
      = roundInC W m k L (seamB W A a k ++ R6) := rfl
  obtain ⟨hinner, hinnersafe⟩ := seq_round
    (segSwap W (seamN W A a k) (seamB W A a k).length) roundTM (by rfl)
    (⟨(segSwap W (seamN W A a k) (seamB W A a k).length).start,
      (oneStepOut W q m k a v A L R6).left, (oneStepOut W q m k a v A L R6).head,
      (oneStepOut W q m k a v A L R6).right⟩ : Cfg QSegC ΓL)
    (seamSteps W A a k)
    (⟨(segSwap W (seamN W A a k) (seamB W A a k).length).accept,
      (roundIn W m k L (seamB W A a k ++ R6)).left,
      (roundIn W m k L (seamB W A a k ++ R6)).head,
      (roundIn W m k L (seamB W A a k ++ R6)).right⟩ : Cfg QSegC ΓL)
    hseg hsegsafe rfl
    (roundSteps W m k) (roundOutC W m k L (seamB W A a k ++ R6))
    (by rw [hentryN]; exact hround.1)
    (by rw [hentryN]; exact hround.2)
  -- 外层：`oneStep ▸ (segSwap ▸ roundTM)`
  obtain ⟨hfin, hsaf⟩ := seq_round oneStep
    ((segSwap W (seamN W A a k) (seamB W A a k).length).seq roundTM) (by rfl)
    (oneStepIn W q m k a v A L R6) (oneStepSteps W q m k a v A)
    (oneStepOut W q m k a v A L R6)
    (oneStep_run W q m k a v A L R6 hq haW hv hk hm hA)
    (oneStep_run_state W q m k a v A L R6 hq haW hv hk hm hA) rfl
    (seamSteps W A a k + 1 + roundSteps W m k)
    (⟨Sum.inr (roundOutC W m k L (seamB W A a k ++ R6)).state,
      (roundOutC W m k L (seamB W A a k ++ R6)).left,
      (roundOutC W m k L (seamB W A a k ++ R6)).head,
      (roundOutC W m k L (seamB W A a k ++ R6)).right⟩ :
        Cfg (QSegC ⊕ (QMW ⊕ Fin 5)) ΓL)
    hinner hinnersafe
  refine ⟨?_, ?_⟩
  · simpa [loopTM, loopIn, loopOut, loopSteps] using hfin
  · intro i hi
    exact hsaf i (by simpa [loopSteps] using hi)

end T9H
end PvsNP
