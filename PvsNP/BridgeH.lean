import PvsNP.CntRefill3H
import PvsNP.SkipMulTM
import PvsNP.NoHaltExtra

/-!
# P18 第四棒 `BridgeH`：`wallTM`（把左带末端的 `hz` 改成 `hm` 左墙）

## 为什么需要它（`NOTES_P18_PREPSEQ_BRIDGE.md` 第一步的结论）

* `CntRefill3H.cntRefill3` 的出口把计数器摆在**右带**（`hw^N ++ hz :: …`）；
* 而下游 `SkipMul.skipMulTM`（`skipMulTM_run` / `countAux`）与回合入口 `cfgIn`
  （`NOTES_P14_PLAN.md`）都要求计数器在**左带**：`cntRev q m g ++ (hctr :: L0)`，
  读头压 `hz`，且计数器块**末端必须有 `hm` 墙**（计数相只在撞 `hm` 时转身，
  `hz` 会被当分隔符一直数下去）。
* `CntRefill3H.lwTM` 正好把块从**左**搬去**右** ⇒ 与下游要求相反。

所以本文件走 NOTES_P16_CNTREFILL3.md §2.2 的**方向 ①**：停在 `moveBlk` 出口
（`c3MbOut = ⟨0, hw^N ++ [hz], hz, hz^(q+m+2) ho :: T⟩`，计数器已经在左带、头已在
`hz`），只补一台「把末端那格 `hz` 写成 `hm`、并把读头送回原位」的小机
`wallTM`。`hw^N` 本来就是计数相吃的形（`countAux` 对任意 `hw/hz` 串成立）。

## 主定理

```lean
theorem wall_run (n) (L0 R) :
  wallTM.run (2*n+3) ⟨1, hw^n ++ (hz :: L0), hz, R⟩
    = ⟨0, hw^n ++ (hm :: L0), hz, R⟩
```

步数 `2n+3`，带长**一点不长**（`wall_space`），沿途不停机（`wall_noHalt` —— 四段全靠
`NoHaltExtra` 的 `run_state_walkL/R`，`seq` 串接的前置条件已备）；
出口逐字是 `countAux` 的入口形 ⇒ `wall_countRun` 直接给出计数相的结果。
零 `sorry`、零 `admit`。
-/

set_option autoImplicit false

namespace PvsNP
namespace BridgeH

open PvsNP.HeadTM3
open PvsNP.SkipDyn (hctr)

set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

/-- 状态 `1` 起步（左移一格离开 `hz`）；
状态 `2` 在 `hw` 块内左移（读非 `hw` 即到末端：写 `hm`、转 `3`、右移）；
状态 `3` 在 `hw` 块内右移（读非 `hw` 即回到原位，停机）；`0` = 停机（= `accept` = `reject`，
照 `skipMulTM` 的惯例，两台机都是「只有 `0` 是停机态」⇒ `halted ↔ state = 0`）。 -/
def wallδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 1 then (2, g, Dir.left)
  else if s = 2 then (if g = hw then (2, hw, Dir.left) else (3, hm, Dir.right))
  else if s = 3 then (if g = hw then (3, hw, Dir.right) else (0, g, Dir.stay))
  else (0, g, Dir.stay)

/-- 左墙重写机：把左带 `hw^n ++ (hz :: L0)` 的末端 `hz` 改成 `hm`，读头回到原位。 -/
def wallTM : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := wallδ

theorem wallTM_blank : wallTM.blank = hz := rfl

theorem wallTM_accept : wallTM.accept = 0 := rfl

theorem wallTM_reject : wallTM.reject = 0 := rfl

/-! ## 2. 四类单步 -/

/-- 起步左移（吃掉左带第一格进右带）。 -/
theorem wall_kick (p : ΓH) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    wallTM.step (⟨1, p :: L, a, R⟩ : Cfg ℕ ΓH) = ⟨2, L, p, a :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, wallTM, wallδ]

/-- 块内左移一格（读 `hw`，原样写回）。 -/
theorem wall_lstep (p : ΓH) (L : List ΓH) (R : List ΓH) :
    wallTM.step (⟨2, p :: L, hw, R⟩ : Cfg ℕ ΓH) = ⟨2, L, p, hw :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, wallTM, wallδ]

/-- 到末端：写 `hm`、转右走。 -/
theorem wall_write (L : List ΓH) (b : ΓH) (R : List ΓH) :
    wallTM.step (⟨2, L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨3, hm :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, wallTM, wallδ]

/-- 块内右移一格（读 `hw`，原样写回）。 -/
theorem wall_rstep (L : List ΓH) (b : ΓH) (R : List ΓH) :
    wallTM.step (⟨3, L, hw, b :: R⟩ : Cfg ℕ ΓH) = ⟨3, hw :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, wallTM, wallδ]

/-- 回到原位（读 `hz`）：停机。 -/
theorem wall_halt (L : List ΓH) (R : List ΓH) :
    wallTM.step (⟨3, L, hz, R⟩ : Cfg ℕ ΓH) = ⟨0, L, hz, R⟩ := by
  simp [TM.step, TM.halted, TM.move, wallTM, wallδ]

/-! ## 3. 两个走段 -/

/-- **左走段**：从「右端 `hw`」走 `j+1` 步落到末端 `hz`，右带多 `j+1` 格 `hw`。 -/
theorem wall_lwalk (j : ℕ) (L0 R : List ΓH) :
    wallTM.run (j + 1) (⟨2, List.replicate j hw ++ (hz :: L0), hw, R⟩ : Cfg ℕ ΓH)
      = ⟨2, L0, hz, List.replicate (j + 1) hw ++ R⟩ := by
  induction j generalizing R with
  | zero =>
    show wallTM.run 1 (⟨2, hz :: L0, hw, R⟩ : Cfg ℕ ΓH) = ⟨2, L0, hz, hw :: R⟩
    exact wall_lstep hz L0 R
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [show wallTM.run 1 (⟨2, List.replicate (k + 1) hw ++ (hz :: L0), hw, R⟩ : Cfg ℕ ΓH)
          = ⟨2, List.replicate k hw ++ (hz :: L0), hw, hw :: R⟩ from by
      rw [List.replicate_succ (n := k) (a := hw)]
      exact wall_lstep hw (List.replicate k hw ++ (hz :: L0)) R]
    rw [ih (hw :: R), PvsNP.MulOnTapeH.rep_cons_rep, show k + 1 + 1 = 1 + (k + 1) from by omega]

/-- **右走段**：从「写 `hm` 后落在 `hw` 上」走 `j+1` 步回到原位 `hz`。 -/
theorem wall_rwalk (j : ℕ) (L R : List ΓH) :
    wallTM.run (j + 1) (⟨3, L, hw, List.replicate j hw ++ (hz :: R)⟩ : Cfg ℕ ΓH)
      = ⟨3, List.replicate (j + 1) hw ++ L, hz, R⟩ := by
  induction j generalizing L with
  | zero =>
    show wallTM.run 1 (⟨3, L, hw, hz :: R⟩ : Cfg ℕ ΓH) = ⟨3, hw :: L, hz, R⟩
    exact wall_rstep L hz R
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [show wallTM.run 1 (⟨3, L, hw, List.replicate (k + 1) hw ++ (hz :: R)⟩ : Cfg ℕ ΓH)
          = ⟨3, hw :: L, hw, List.replicate k hw ++ (hz :: R)⟩ from by
      rw [List.replicate_succ (n := k) (a := hw)]
      exact wall_rstep L hw (List.replicate k hw ++ (hz :: R))]
    rw [ih (hw :: L), PvsNP.MulOnTapeH.rep_cons_rep,
      show k + 1 + 1 = 1 + (k + 1) from by omega]

/-! ## 4. 主定理 -/

/-- **主定理 `wall_run`**：入口「左带 `hw^n ++ (hz :: L0)`、头在 `hz`」，
出口「左带 `hw^n ++ (hm :: L0)`、头仍在 `hz`」。步数 `2n+3`。 -/
theorem wall_run (n : ℕ) (L0 R : List ΓH) :
    wallTM.run (2 * n + 3) (⟨1, List.replicate n hw ++ (hz :: L0), hz, R⟩ : Cfg ℕ ΓH)
      = ⟨0, List.replicate n hw ++ (hm :: L0), hz, R⟩ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [show 2 * 0 + 3 = 1 + (1 + 1) from rfl, TM.run_add, TM.run_add]
    rw [show wallTM.run 1 (⟨1, List.replicate 0 hw ++ (hz :: L0), hz, R⟩ : Cfg ℕ ΓH)
          = ⟨2, L0, hz, hz :: R⟩ from wall_kick hz L0 hz R]
    rw [show wallTM.run 1 (⟨2, L0, hz, hz :: R⟩ : Cfg ℕ ΓH) = ⟨3, hm :: L0, hz, R⟩ from
      wall_write L0 hz R]
    rw [show wallTM.run 1 (⟨3, hm :: L0, hz, R⟩ : Cfg ℕ ΓH) = ⟨0, hm :: L0, hz, R⟩ from
      wall_halt (hm :: L0) R]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (k + 1) + 3 = 1 + ((k + 1) + (1 + ((k + 1) + 1))) from by omega,
      TM.run_add]
    rw [show List.replicate (k + 1) hw ++ (hz :: L0)
          = hw :: (List.replicate k hw ++ (hz :: L0)) from by
      rw [List.replicate_succ (n := k) (a := hw)]; rfl]
    rw [show wallTM.run 1 (⟨1, hw :: (List.replicate k hw ++ (hz :: L0)), hz, R⟩ : Cfg ℕ ΓH)
          = ⟨2, List.replicate k hw ++ (hz :: L0), hw, hz :: R⟩ from
      wall_kick hw (List.replicate k hw ++ (hz :: L0)) hz R]
    rw [TM.run_add]
    rw [wall_lwalk k L0 (hz :: R)]
    rw [show List.replicate (k + 1) hw ++ (hz :: R)
          = hw :: (List.replicate k hw ++ (hz :: R)) from by
      rw [List.replicate_succ (n := k) (a := hw)]; rfl]
    rw [TM.run_add]
    rw [show wallTM.run 1 (⟨2, L0, hz, hw :: (List.replicate k hw ++ (hz :: R))⟩ : Cfg ℕ ΓH)
          = ⟨3, hm :: L0, hw, List.replicate k hw ++ (hz :: R)⟩ from
      wall_write L0 hw (List.replicate k hw ++ (hz :: R))]
    rw [TM.run_add]
    rw [wall_rwalk k (hm :: L0) R]
    exact wall_halt (List.replicate (k + 1) hw ++ (hm :: L0)) R

/-- 步数闭式：`2n+3`。 -/
def wallSteps (n : ℕ) : ℕ := 2 * n + 3

theorem wallSteps_eq (n : ℕ) : wallSteps n = 2 * n + 3 := rfl

/-- **中间格局**：`n+2` 步后（kick + 左走 + 写 `hm`），状态 `3`、头在 `hw` 上准备右走。 -/
theorem wall_mid (n : ℕ) (hn : 1 ≤ n) (L0 R : List ΓH) :
    wallTM.run (n + 2) (⟨1, List.replicate n hw ++ (hz :: L0), hz, R⟩ : Cfg ℕ ΓH)
      = ⟨3, hm :: L0, hw, List.replicate (n - 1) hw ++ (hz :: R)⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show k + 1 + 2 = 1 + ((k + 1) + 1) from by omega, TM.run_add]
  rw [show List.replicate (k + 1) hw ++ (hz :: L0)
        = hw :: (List.replicate k hw ++ (hz :: L0)) from by
    rw [List.replicate_succ (n := k) (a := hw)]; rfl]
  rw [show wallTM.run 1 (⟨1, hw :: (List.replicate k hw ++ (hz :: L0)), hz, R⟩ : Cfg ℕ ΓH)
        = ⟨2, List.replicate k hw ++ (hz :: L0), hw, hz :: R⟩ from
    wall_kick hw (List.replicate k hw ++ (hz :: L0)) hz R]
  rw [TM.run_add]
  rw [wall_lwalk k L0 (hz :: R)]
  rw [show List.replicate (k + 1) hw ++ (hz :: R)
        = hw :: (List.replicate k hw ++ (hz :: R)) from by
    rw [List.replicate_succ (n := k) (a := hw)]; rfl]
  rw [show wallTM.run 1 (⟨2, L0, hz, hw :: (List.replicate k hw ++ (hz :: R))⟩ : Cfg ℕ ΓH)
        = ⟨3, hm :: L0, hw, List.replicate k hw ++ (hz :: R)⟩ from
    wall_write L0 hw (List.replicate k hw ++ (hz :: R))]
  rw [show k + 1 - 1 = k from by omega]

/-- **不停机**：`2n+3` 步之内一步不进停机态（`seq` 串接的前置条件）。
四段：kick（状态 1）/ 左走（`run_state_walkL`，状态 2）/ 写 `hm`（状态 2）/ 右走
（`run_state_walkR`，状态 3）；最后那一步（停机）不在 `NoHalt` 区间里。 -/
theorem wall_noHalt (n : ℕ) (L0 R : List ΓH) :
    NoHalt wallTM (⟨1, List.replicate n hw ++ (hz :: L0), hz, R⟩ : Cfg ℕ ΓH) (2 * n + 3) := by
  intro j hj
  rw [TM.halted_iff_state_zero wallTM_accept wallTM_reject]
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    rcases Nat.lt_or_ge j 1 with h | h
    · have hj0 : j = 0 := by omega
      subst hj0
      show (1 : ℕ) ≠ 0
      omega
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · have hj1 : j = 1 := by omega
      subst hj1
      rw [show wallTM.run 1 (⟨1, List.replicate 0 hw ++ (hz :: L0), hz, R⟩ : Cfg ℕ ΓH)
            = ⟨2, L0, hz, hz :: R⟩ from wall_kick hz L0 hz R]
      show (2 : ℕ) ≠ 0
      omega
    · have hj2 : j = 2 := by omega
      subst hj2
      rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
      rw [show wallTM.run 1 (⟨1, List.replicate 0 hw ++ (hz :: L0), hz, R⟩ : Cfg ℕ ΓH)
            = ⟨2, L0, hz, hz :: R⟩ from wall_kick hz L0 hz R]
      rw [show wallTM.run 1 (⟨2, L0, hz, hz :: R⟩ : Cfg ℕ ΓH) = ⟨3, hm :: L0, hz, R⟩ from
        wall_write L0 hz R]
      show (3 : ℕ) ≠ 0
      omega
  · have hkick : wallTM.run 1 (⟨1, List.replicate n hw ++ (hz :: L0), hz, R⟩ : Cfg ℕ ΓH)
        = ⟨2, List.replicate (n - 1) hw ++ (hz :: L0), hw, hz :: R⟩ := by
      rw [show n = (n - 1) + 1 from by omega, List.replicate_succ (n := n - 1) (a := hw)]
      exact wall_kick hw (List.replicate (n - 1) hw ++ (hz :: L0)) hz R
    rcases Nat.lt_or_ge j 1 with h | h
    · have hj0 : j = 0 := by omega
      subst hj0
      show (1 : ℕ) ≠ 0
      omega
    rcases Nat.lt_or_ge j (n + 2) with h2 | h2
    · rw [show j = 1 + (j - 1) from by omega, TM.run_add, hkick]
      have hst : (wallTM.run (j - 1)
          (⟨2, List.replicate (n - 1) hw ++ (hz :: L0), hw, hz :: R⟩ : Cfg ℕ ΓH)).state = 2 :=
        run_state_walkL (M := wallTM) wallTM_accept wallTM_reject 2 (by decide) hz
          (List.replicate (n - 1) hw) L0 (fun x => x)
          (by
            intro x hx
            rw [List.eq_of_mem_replicate hx]
            show wallδ 2 hw = (2, (fun y => y) hw, Dir.left)
            simp [wallδ])
          hw (hz :: R)
          (by
            show wallδ 2 hw = (2, (fun y => y) hw, Dir.left)
            simp [wallδ]) (j - 1) (by simp only [List.length_replicate]; omega)
      rw [hst]
      show (2 : ℕ) ≠ 0
      omega
    · rw [show j = (n + 2) + (j - (n + 2)) from by omega, TM.run_add, wall_mid n hn L0 R]
      have hst : (wallTM.run (j - (n + 2))
          (⟨3, hm :: L0, hw, List.replicate (n - 1) hw ++ (hz :: R)⟩ : Cfg ℕ ΓH)).state = 3 :=
        run_state_walkR (M := wallTM) wallTM_accept wallTM_reject 3 (by decide) hw
          (List.replicate (n - 1) hw) hz R
          (by
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · show wallδ 3 hw = (3, hw, Dir.right)
              simp [wallδ]
            · rw [List.eq_of_mem_replicate hx]
              show wallδ 3 hw = (3, hw, Dir.right)
              simp [wallδ])
          (hm :: L0) (j - (n + 2)) (by simp only [List.length_replicate]; omega)
      rw [hst]
      show (3 : ℕ) ≠ 0
      omega

/-- **空间**：带长一点不长（左带走一格、右带补一格，净 `+0`）。 -/
theorem wall_space (n : ℕ) (L0 R : List ΓH) :
    PvsNP.ChkStateH.cellCount
        (wallTM.run (2 * n + 3) (⟨1, List.replicate n hw ++ (hz :: L0), hz, R⟩ : Cfg ℕ ΓH))
      = PvsNP.ChkStateH.cellCount
          (⟨1, List.replicate n hw ++ (hz :: L0), hz, R⟩ : Cfg ℕ ΓH) := by
  rw [wall_run]
  simp [PvsNP.ChkStateH.cellCount, List.length_append, List.length_replicate]

/-! ## 5. 对下一步：`moveBlk` 出口 → 计数相入口（逐字） -/

/-- `wallTM` 入口的命名格局（带子 = `CntRefill3H.c3MbOut`）。 -/
def wallIn (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, (CntRefill3H.c3MbOut q m g T).left, (CntRefill3H.c3MbOut q m g T).head,
    (CntRefill3H.c3MbOut q m g T).right⟩

/-- 出口命名格局：左带 `hw^N ++ [hm]`、头在 `hz`（`countAux` 的入口形）。 -/
def wallOut (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, List.replicate (q * m + g) hw ++ [hctr], hz,
    List.replicate (q + m + 2) hz ++ (ho :: T)⟩

/-- 缝：`cntRefill3` 的 `moveBlk` 出口带子 = `wallTM` 入口带子（逐字）。 -/
theorem wall_tape (q m g : ℕ) (T : List ΓH) :
    CntRefill3H.TapeEq (CntRefill3H.c3MbOut q m g T) (wallIn q m g T) :=
  ⟨rfl, rfl, rfl⟩

/-- **对接定理**：从 `moveBlk` 出口（`c3MbOut`，计数器已在左带）跑 `2N+3` 步到
`wallOut`（`N = q*m+g`；左墙是 `hm`，头在 `hz`，右带原样）。 -/
theorem wall_from_mbOut (q m g : ℕ) (T : List ΓH) :
    wallTM.run (2 * (q * m + g) + 3) (wallIn q m g T) = wallOut q m g T := by
  unfold wallIn wallOut CntRefill3H.c3MbOut
  exact wall_run (q * m + g) [] (List.replicate (q + m + 2) hz ++ (ho :: T))

/-! ## 6. 下游：直接接计数相 -/

/-- **计数相入口**：左带 `hw^n ++ (hctr :: L0)`、头在 `hz` ⇒ `n+1` 步后计数器整段擦成
`hx`、状态 `2*(3n)+1`、头停在左墙。这是 `SkipMul.countAux` 在「计数器是平铺 `hw^n`」时的
特化（`cntRefill3` 的产物正是平铺形，不需要 `cntRev` 的块结构）。 -/
theorem wall_countRun (n : ℕ) (L0 R : List ΓH) :
    SkipMul.skipMulTM.run (n + 1)
        (⟨1, List.replicate n hw ++ (hctr :: L0), hz, R⟩ : Cfg ℕ ΓH)
      = ⟨2 * (3 * n) + 1, L0, hctr, List.replicate (n + 1) hx ++ R⟩ := by
  have h := SkipMul.countAux 0 (List.replicate n hw)
    (fun g hg => Or.inl (List.eq_of_mem_replicate hg)) hz (Or.inr rfl) L0 R
  rw [SkipMul.nH_cons_hz, SkipMul.nH_rep] at h
  simpa [List.length_replicate] using h

/-- `wallTM` 出口 → 计数相走完（状态级接续，`wallTM` 的 `0` 是 `skipMulTM` 的 `1` 之前）。 -/
theorem wall_then_count (q m g : ℕ) (T : List ΓH) :
    SkipMul.skipMulTM.run (q * m + g + 1)
        (⟨1, (wallOut q m g T).left, (wallOut q m g T).head, (wallOut q m g T).right⟩ :
          Cfg ℕ ΓH)
      = ⟨2 * (3 * (q * m + g)) + 1, [], hctr,
          List.replicate (q * m + g + 1) hx ++ (List.replicate (q + m + 2) hz ++ (ho :: T))⟩ := by
  unfold wallOut
  exact wall_countRun (q * m + g) [] (List.replicate (q + m + 2) hz ++ (ho :: T))

/-! ## 7. 小规模真跑（`decide`） -/

/-- `n = 2`：`hw hw hz | head` → `hw hw hm | head`，`2*2+3 = 7` 步。 -/
theorem demo_run :
    wallTM.run 7 (⟨1, [hw, hw, hz], hz, [ho]⟩ : Cfg ℕ ΓH)
      = ⟨0, [hw, hw, hm], hz, [ho]⟩ := by decide

/-- `n = 0`：左带只有末端 `hz`，`3` 步。 -/
theorem demo_run_zero :
    wallTM.run 3 (⟨1, [hz], hz, []⟩ : Cfg ℕ ΓH) = ⟨0, [hm], hz, []⟩ := by decide

end BridgeH
end PvsNP
