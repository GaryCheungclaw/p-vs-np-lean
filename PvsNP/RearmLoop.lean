import PvsNP.RoundMachine

/-!
# 闭环重排机（`RearmLoop`）：单门自复位、一台机连跑 `k` 程

起点 `f4eab14`（`RoundMachine` 全绿）。本文件只**新增**，不动任何已绿件。

## 缺口从哪来

`RoundMachine.rearmStepTM w = (rearmTM w).seq haltResetTM` 已经做到「一程 + 1 步回 `arm`」，
但它的出口是 `Sum.inr RS.arm`：**右门**。再往下串第二程时，得把 `Sum.inr RS.arm` 记成
`Sum.inl RS.arm` 的**同名换门**（`chainCfgStep` 的记账），也就是「多程不是一次连续
`TM.run`」。本文件把这个记账消掉：**同一个状态空间 `RS`、同一扇门（`RS.arm` 就是它自己）**。

## 做法：只改一个 δ 格

`rearmerTM w`：`rearmTM w` 原样，只把 `δ RS.halt _`（原来是原地不动）改成
**`halt ↦ arm`（原地、零移动）**。于是

* 一程结束落在 `RS.halt`，**紧接着的下一步就是回臂**（`RS.arm`，带子/读头逐字不动）；
* 状态空间还是 `RS` ⇒ 没有 `Sum`、没有换门 ⇒ 第 `k+1` 程的入口和第 `1` 程完全同一形，
  可以直接 `TM.run_add` 串，归纳 `k`。

停机态取 `bad`（`accept = reject = RS.bad`）：闭环体在正常带上**永不停机**，
`rearmerTM_nh` 给出沿途 `NoHaltG`。

## 交付

* `rearmer_pass_run`（①）：一步循环体（一程 + 回臂）逐字 + 步数 `2j + 2q' + 10`；
* `rearmer_k_run`（②）：`k` 程归纳，`rearmTape j q' c ↦ rearmTape (j+k) q' (c-k)`，
  出口 `state = RS.arm`、入口/出口同一形 ⇒ 可无限续跑；
* `rearmer_full_run`：`stateOut n q q'` 跑 `q''` 程 + 一次 `hz` 程 ⇒ `stateIn (n+q-q'') q' q''`
  （与 `RearmCount.rearmMany_stateOut` 同一结论，但前 `q''` 程是**一台机一口气**跑的）。

## 还差什么（真计数环的最后一块）

`k = q''` 里的 `q''` 还是**参数**，不是机器自己数出来的。剩下的活就是
`RearmCount` §7 那条配方里「扫参数区」的那一趟：

1. `markTM` 先把参数区 `hw^q''` 原地标成 `hj^q''`（长度不变，`q''` 步）；
2. 每跑一程后，机器从 `RS.arm`（读头在 `hs`）**右行**穿过 `cells`、找 `hm`、再找
   `hj`/`hw` 块，把一个 `hj` 写回 `hw`，**左行**回 `hs` —— 这一步的往返机（对**任意**
   `cells` 的左行/右行）是本轮没做的：走任意符号需要「认 `hm` 墙 + 认块符号」两相，
   和 `RearmCount.markTM` 是同一套走法，但要加一趟回头；
3. 块里没有 `hj` = 计数用完 ⇒ 转去跑 `hz` 尾程。

这趟往返机的**拓扑/步数配方**在 `RearmCount` §7 已写清；本轮把它与「续跑 `k` 程」
解耦了：`rearmer_k_run` 对**任意** `k ≤ c` 成立，所以往返机只要在每程之间把 `k` 推进一步，
归纳直接接上。零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace RearmLoop

open PvsNP.HeadTM3
open PvsNP.RearmH
open PvsNP.RearmCount
open PvsNP.RoundMachine
open PvsNP.PrepSeqH
open PvsNP.RoundDrv

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- 单步推进（本文件自用，不依赖 `TimeBridge`）：`run (k+1) = step ∘ run k`。 -/
theorem runSucc {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (k : ℕ) (c : Cfg Q ΓH) :
    M.run (k + 1) c = M.step (M.run k c) := by
  rw [TM.run_add]; rfl

/-! ## 1. 单门闭环体 -/

/-- **闭环重排机**：`rearmTM w` 原样，只把 `halt` 那一格的 δ 改成 `halt ↦ arm`（原地、零移动）。
状态空间仍是 `RS`（单门），一程结束的下一步就是回臂。 -/
def rearmerTM (w : ΓH) : TM RS ΓH where
  start := RS.arm
  accept := RS.bad
  reject := RS.bad
  blank := hz
  inp := inpB
  δ := fun q g => if q = RS.halt then (RS.arm, g, Dir.stay) else rδ w q g

/-! ## 2. 转移表逐条 -/

theorem rearmerTM_δ_halt (w : ΓH) (g : ΓH) :
    (rearmerTM w).δ RS.halt g = (RS.arm, g, Dir.stay) := by
  simp [rearmerTM]

theorem rearmerTM_δ_other (w : ΓH) {q : RS} (hq : q ≠ RS.halt) (g : ΓH) :
    (rearmerTM w).δ q g = rδ w q g := by
  simp [rearmerTM, hq]

/-- **回臂一步**：`halt` 格上的那一步，带子/读头逐字不动，只把状态改成 `arm`。 -/
theorem rearmerTM_step_halt (w : ΓH) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (rearmerTM w).step ⟨RS.halt, L, g, R⟩ = ⟨RS.arm, L, g, R⟩ := by
  have hh : ¬ (rearmerTM w).halted ⟨RS.halt, L, g, R⟩ := by
    intro h
    rcases h with h | h
    · exact (by decide : RS.halt ≠ RS.bad) h
    · exact (by decide : RS.halt ≠ RS.bad) h
  unfold TM.step
  rw [if_neg hh]
  simp only [rearmerTM]
  rfl

/-- **一步同步**：状态不在 `halt`/`bad` 时，闭环体与 `rearmTM` 的 `step` 逐字相同。 -/
theorem rearmerTM_step_eq (w : ΓH) (c : Cfg RS ΓH)
    (h1 : c.state ≠ RS.halt) (h2 : c.state ≠ RS.bad) :
    (rearmerTM w).step c = (rearmTM w).step c := by
  have hh1 : ¬ (rearmerTM w).halted c := by
    intro h
    rcases h with h | h
    · exact h2 h
    · exact h2 h
  have hh2 : ¬ (rearmTM w).halted c := by
    intro h
    rcases h with h | h
    · exact h1 h
    · exact h2 h
  unfold TM.step
  rw [if_neg hh1, if_neg hh2]
  have hd : (rearmerTM w).δ c.state c.head = (rearmTM w).δ c.state c.head := by
    rw [rearmerTM_δ_other w h1]
    rfl
  rw [hd]
  rfl

/-! ## 3. 与 `rearmTM` 的轨迹一致（前 `n` 步） -/

/-- **轨迹同步**：一程的全部 `2j+2q'+9` 步里，闭环体的轨迹与 `rearmTM` 逐字相同
（`rearmTM_nh` 保证沿途不落 `halt`/`bad`，正是 δ 唯一改动的两格）。 -/
theorem rearmerTM_run_eq (w : ΓH) (hwz : w = hw ∨ w = hz) (j q' : ℕ) (Z R : List ΓH) :
    ∀ i ≤ 2*j + 2*q' + 9,
      (rearmerTM w).run i
          ⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩
        = (rearmTM w).run i
          ⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩ := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hi' : i ≤ 2*j + 2*q' + 9 := by omega
    have hn := PvsNP.RoundMachine.rearmTM_nh w hwz j q' Z R
    rw [runSucc, runSucc, ih hi']
    exact rearmerTM_step_eq w _
      (fun h => hn i (by omega) (Or.inl h))
      (fun h => hn i (by omega) (Or.inr h))

/-- 闭环体沿途不停机（`k` 程 + 回臂，`2j+2q'+10` 步）。 -/
theorem rearmerTM_nh (w : ΓH) (hwz : w = hw ∨ w = hz) (j q' : ℕ) (Z R : List ΓH) :
    NoHaltG (rearmerTM w)
      ⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩
      (2*j + 2*q' + 9 + 1) := by
  refine noHaltG_of_ne _ _ _ ?_
  intro i hi
  have hi' : i ≤ 2*j + 2*q' + 9 := by omega
  rcases lt_or_eq_of_le hi' with hlt | heq
  · have h := rearmerTM_run_eq w hwz j q' Z R i (le_of_lt hlt)
    have hn := PvsNP.RoundMachine.rearmTM_nh w hwz j q' Z R i hlt
    rw [h]
    exact ⟨fun hh => hn (Or.inr hh), fun hh => hn (Or.inr hh)⟩
  · subst heq
    rw [rearmerTM_run_eq w hwz j q' Z R (2*j + 2*q' + 9) le_rfl,
      PvsNP.RearmH.rearmTM_run w hwz j q' Z R]
    exact ⟨by simp [rearmerTM], by simp [rearmerTM]⟩

/-! ## 4. ① 一步循环体：一程 + 回臂 -/

/-- **一步循环体**：入口 `rearmTape j q' c`（读头在 `hs`、状态 `arm`），
`2j + 2q' + 10` 步（`2j+2q'+9` 一程 + `1` 步回臂）后出口 `rearmTape (j+1) q' (c-1)`、
状态**还是 `arm`** —— 同一扇门、同一形，可直接续跑。 -/
theorem rearmer_pass_run (w : ΓH) (hwz : w = hw ∨ w = hz) (j q' : ℕ) (Z R : List ΓH) :
    (rearmerTM w).run (2*j + 2*q' + 9 + 1)
        ⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩
      = ⟨RS.arm, hz :: (List.replicate j hw ++ w :: List.replicate (q'+1) ho ++ Z), hs, R⟩ := by
  rw [show 2*j + 2*q' + 9 + 1 = (2*j + 2*q' + 9) + 1 from rfl, runSucc,
    rearmerTM_run_eq w hwz j q' Z R (2*j + 2*q' + 9) le_rfl,
    PvsNP.RearmH.rearmTM_run w hwz j q' Z R]
  exact rearmerTM_step_halt w _ hs R

/-- ① 的带形版（`hw` 程）：`rearmTape j q' c ↦ rearmTape (j+1) q' (c-1)`（`1 ≤ c`），
回臂那一步不算时与 `RearmCount.rearm_pass_hw` 逐字对齐。 -/
theorem rearmer_pass_tape (j q' c : ℕ) (hc : 1 ≤ c) (R : List ΓH) :
    (rearmerTM hw).run (2*j + 2*q' + 9 + 1) ⟨RS.arm, rearmTape j q' c, hs, R⟩
      = ⟨RS.arm, rearmTape (j+1) q' (c-1), hs, R⟩ := by
  rw [rearmTape_eq j q' c]
  rw [rearmer_pass_run hw (Or.inl rfl) j q' (List.replicate c hz) R]
  have hleft :
      hz :: (List.replicate j hw ++ hw :: List.replicate (q'+1) ho ++ List.replicate c hz)
        = rearmTape (j+1) q' (c-1) := by
    rw [rearmTape, show c - 1 + 1 = c from by omega, List.replicate_succ]
    simp only [List.append_assoc, List.cons_append]
    rw [replicate_cons_swap, List.replicate_succ]
    simp only [List.cons_append]
  rw [hleft]

/-! ## 5. ② `k` 程归纳（一台机、一口气） -/

/-- `k` 程的步数账（`Σ_{i<k} (2*(j+i) + 2q' + 10)`）。 -/
def loopSteps (j q' : ℕ) : ℕ → ℕ
  | 0 => 0
  | (k+1) => loopSteps j q' k + (2*(j+k) + 2*q' + 9 + 1)

/-- **② 连程主定理**：对任意 `k ≤ c`，闭环体一口气跑 `k` 程，
`rearmTape j q' c ↦ rearmTape (j+k) q' (c-k)`，状态始终是 `arm`（同一扇门）。
归纳 `k`，没换门、没外部复位。 -/
theorem rearmer_k_run (j q' : ℕ) (R : List ΓH) :
    ∀ (k c : ℕ), k ≤ c →
      (rearmerTM hw).run (loopSteps j q' k) ⟨RS.arm, rearmTape j q' c, hs, R⟩
        = ⟨RS.arm, rearmTape (j+k) q' (c-k), hs, R⟩ := by
  intro k
  induction k with
  | zero => intro c _; rfl
  | succ k ih =>
    intro c hk
    have h1 : k ≤ c := by omega
    have hk' : k < c := by omega
    have h2 : 1 ≤ c - k := by omega
    rw [loopSteps, TM.run_add, ih c h1]
    have hpass := rearmer_pass_tape (j+k) q' (c-k) h2 R
    rw [hpass]
    congr 1

/-- ② 的 `stateOut` 版：从真几何 `stateOut n q q'` 起跑 `q'' ≤ n+q` 程，
左带 `stateOut n q q' ↦ rearmTape q'' q' (n+q-q'')`，右带（模拟区 + 参数区）逐字不动。 -/
theorem rearmer_stateOut (q'' q' n q : ℕ) (hq'' : q'' ≤ n + q) (W : List ΓH) :
    (rearmerTM hw).run (loopSteps 0 q' q'') ⟨RS.arm, stateOut n q q', hs, W⟩
      = ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs, W⟩ := by
  rw [stateOut_eq_rearmTape]
  rw [rearmer_k_run 0 q' W q'' (n + q) hq'', Nat.zero_add]

/-! ## 6. 收尾 `hz` 程 ⇒ `stateIn` -/

/-- 尾程的接口：从 `rearmTape q'' q' (n+q-q'')` 起，`rearmMany_stateOut` 的入口形一致。 -/
theorem rearmer_close_pass (q'' q' n q : ℕ) (_hq'' : 1 ≤ q'') (_hc : q'' ≤ n + q)
    (W : List ΓH) :
    (rearmTM hz).run (2*q'' + 2*q' + 9)
        ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs, W⟩
      = ⟨RS.halt, stateIn (n + q - q'') q' q'', hs, W⟩ := by
  rw [rearmTape_eq]
  rw [PvsNP.RearmH.rearmTM_run hz (Or.inr rfl) q'' q' (List.replicate (n + q - q'') hz) W]
  rw [stateIn_nf]
  simp [List.append_assoc]

/-- **整段**：`q''` 程（一台机一口气）+ 一次 `hz` 尾程 ⇒ `stateIn (n+q-q'') q' q''`。
两步之间只在 `halt`/`arm` 这一格上换表（闭环体的 `halt ↦ arm` 那格正是尾程不需要的格）。 -/
theorem rearmer_full_run (q'' q' n q : ℕ) (hq'' : 1 ≤ q'') (hc : q'' ≤ n + q)
    (W : List ΓH) :
    (rearmTM hz).run (2*q'' + 2*q' + 9)
        ((rearmerTM hw).run (loopSteps 0 q' q'') ⟨RS.arm, stateOut n q q', hs, W⟩)
      = ⟨RS.halt, stateIn (n + q - q'') q' q'', hs, W⟩ := by
  rw [rearmer_stateOut q'' q' n q hc W]
  exact rearmer_close_pass q'' q' n q hq'' hc W

end RearmLoop
end PvsNP
