import PvsNP.MulUTail
import PvsNP.StreamEnd

/-!
# D20 · `roundInT` 入口收口(`cycleKTM` 的 T 入口版 + `streamEnd` 接上 + 退化边)

D19 把 `mulU` 的 T 尾通式证掉了(`mulU_runT` / `iterStepT_run_free` / `runKT_run_free`),
D18 的 `cycleKT_run` 还只吃 `roundIn a n L`(单空白)。本文件补三件:

* `cycleKTM_runT`:`K+2` 拍闭环从 `roundInT a n L`(双空白)出发,**字面**落到
  `roundInT (accK (K+2) a) n (hzPrefixK (K+2) a ++ L)`(前提只有 `1 ≤ a`、`1 ≤ n`);
* `streamEnd_accepts_after_cycleT`:`K+2` 拍 T 入口跑完的出口右带就是 `streamEnd`
  的入口形(`roundInT` = 双空白结尾),再扫 `A+n+3` 步自动判 accept;
* 退化边:`a = 0`(或 `n = 0`)时出口是 `mulOut` 的右带**多一格 `hz`**
  (`mulU_runT_zeroA_mulOut` / `mulU_runT_zeroB_mulOut`),字面通式不成立
  (`mulU_runT_zeroA_ne`),所以 spec 必须写「正形 + 退化边」两半;
  另给 `accK_pos`:入口 `1 ≤ a`、`1 ≤ n` 时链上 acc 永不退化成 0。

零 sorry、零 admit;未改任何已有 `.lean`。
-/

namespace PvsNP
namespace TEntryD20

open PvsNP.HeadTM3
open PvsNP.CoeffStream (hread)

set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

/-! ## 1. `cycleKTM` 的 T 入口版(`K+2` 拍,从 `roundInT` 起) -/

/-- **`cycleKTM_runT`**:整条 `cycleKTM` 从 `roundInT a n L`(双空白入口)出发 `K+2` 拍,
**字面**落到 `roundInT (accK (K+2) a) n (hzPrefixK (K+2) a ++ L)`(不收尾、不走 `TailEq`)。
首拍由 `iterStepT_run_free` 吸收双空白,其余与 `cycleKT_run` 同拼。 -/
theorem cycleKTM_runT (n c K a : ℕ) (L : List ΓH) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    Unflat.cycleKTM n c (K + 2) a (LiteralD16.roundInT a n L)
      = LiteralD16.roundInT (HornerIter.accK n c (K + 2) a) n
          (HornerIter.hzPrefixK n c (K + 2) a ++ L) := by
  have hK : K + 2 = (K + 1) + 1 := rfl
  rw [hK]
  rw [Unflat.cycleKTM, Unflat.repackK,
    MulUTail.runKT_run_free n c (K + 1) a L hn ha,
    IterRepack.repack_run, InitBridge.readAll_run]
  rw [show InitBridge.wsOf [HornerIter.accK n c ((K + 1) + 1) a, n]
        (HornerIter.hzPrefixK n c ((K + 1) + 1) a ++ L)
      = (hread :: List.replicate n hw)
        ++ ((hread :: List.replicate (HornerIter.accK n c ((K + 1) + 1) a) hw)
            ++ (HornerIter.hzPrefixK n c ((K + 1) + 1) a ++ L)) from by
    simp [InitBridge.wsOf]]
  rw [show Unflat.unflatSteps (HornerIter.accK n c ((K + 1) + 1) a) n
      = HornerIter.accK n c ((K + 1) + 1) a + n + 5 from rfl]
  rw [Unflat.unflat_run (HornerIter.accK n c ((K + 1) + 1) a) n _
      (List.replicate (HornerIter.accK n c (K + 1) a + n + 1) hz
        ++ (HornerIter.hzPrefixK n c (K + 1) a ++ L))
      (by simp [HornerIter.hzPrefixK, List.cons_append])]
  rw [LiteralD16.roundInT]
  simp only [List.cons_append, List.append_assoc]

/-! ## 2. `streamEnd` 接上:`K+2` 拍跑完自动判 accept -/

/-- **`streamEnd_accepts_after_cycleT`**:`K+2` 拍 T 入口的出口就是 `roundInT`
(右带以双空白 `[hz, hz]` 收尾 ⇒ 正是 `streamEnd` 的入口形),
`streamEnd` 再扫 `accK (K+2) a + n + 3` 步后 `halted`(状态 `9` = accept)。
这就是「K 拍跑完、读到流末双空白 → 自动判 accept」。 -/
theorem streamEnd_accepts_after_cycleT (n c K a : ℕ) (L : List ΓH)
    (hn : 1 ≤ n) (ha : 1 ≤ a) :
    StreamEnd.streamEnd.halted
      (StreamEnd.streamEnd.run (HornerIter.accK n c (K + 2) a + n + 3)
        (Unflat.cycleKTM n c (K + 2) a (LiteralD16.roundInT a n L))) := by
  rw [cycleKTM_runT n c K a L hn ha]
  exact StreamEnd.streamEnd_accepts_roundInT
    (HornerIter.accK n c (K + 2) a) n (HornerIter.hzPrefixK n c (K + 2) a ++ L)

/-! ## 3. 退化边：`a = 0` / `n = 0` 的**精确**出口（`mulOut` 右带多一格 `hz`） -/

/-- `mulOut` 在 `a = 0` 处的字面拆形（右带只剩 `[hz]`）。 -/
theorem mulOut_zeroA_eq (b : ℕ) (L : List ΓH) :
    HornerPoly.mulOut 0 b L
      = cfH 9 (List.replicate (b + 1) hz ++ L) [hz] := by
  rw [HornerPoly.mulOut]
  simp

/-- `mulOut` 在 `n = 0` 处的字面拆形（右带只剩 `[hz]`）。 -/
theorem mulOut_zeroB_eq (a : ℕ) (L : List ΓH) :
    HornerPoly.mulOut a 0 L
      = cfH 9 (List.replicate (a + 1) hz ++ L) [hz] := by
  rw [HornerPoly.mulOut]
  simp

/-- `a = 0` 的真跑出口 = `mulOut 0 b L`，但读头之后**多一格 `hz`**
（左带/状态/读头都对；`mulOut` 的右带尾是 `[]`，这里是 `[hz]`）。 -/
theorem mulU_runT_zeroA_mulOut (b : ℕ) (L : List ΓH) :
    MulU.mulU.run (MulU.mulSteps 0 b) (LiteralD16.roundInT 0 b L)
      = cfH (HornerPoly.mulOut 0 b L).state (HornerPoly.mulOut 0 b L).left
          (hz :: hz :: (HornerPoly.mulOut 0 b L).right) := by
  rw [MulUTail.mulU_runT_zeroA, mulOut_zeroA_eq]
  simp [cfH_cons]

/-- `n = 0`（`b = 0`）同样：读头之后多一格 `hz`（`1 ≤ a`）。 -/
theorem mulU_runT_zeroB_mulOut (a : ℕ) (L : List ΓH) (ha : 1 ≤ a) :
    MulU.mulU.run (MulU.mulSteps a 0) (LiteralD16.roundInT a 0 L)
      = cfH (HornerPoly.mulOut a 0 L).state (HornerPoly.mulOut a 0 L).left
          (hz :: hz :: (HornerPoly.mulOut a 0 L).right) := by
  rw [MulUTail.mulU_runT_zeroB a L ha, mulOut_zeroB_eq]
  simp [cfH_cons]

/-- 因此通式**字面**在 `a = 0` 上不成立（任何 `b`）：右带尾 `[hz] ≠ []`。 -/
theorem mulU_runT_zeroA_ne (b : ℕ) (L : List ΓH) :
    MulU.mulU.run (MulU.mulSteps 0 b) (LiteralD16.roundInT 0 b L)
      ≠ HornerPoly.mulOut 0 b L := by
  intro h
  rw [MulUTail.mulU_runT_zeroA, mulOut_zeroA_eq] at h
  have hr := congrArg (fun c : Cfg ℕ ΓH => c.right) h
  rw [cfH_cons, cfH_cons] at hr
  have hlen := congrArg List.length hr
  simp at hlen

/-- 链上 acc 不会退化:入口 `1 ≤ a`、`1 ≤ n` ⇒ 每一轮 `accK` 都 `≥ 1`。 -/
theorem accK_pos (n c : ℕ) (k a : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    1 ≤ HornerIter.accK n c k a := by
  induction k generalizing a with
  | zero => simpa [HornerIter.accK] using ha
  | succ k ih =>
    rw [HornerIter.accK]
    apply ih
    have hmul : 1 ≤ a * n := by simpa using Nat.mul_le_mul ha hn
    omega

/-- **`tentry_spec`**:D20 的完整规格(正形 + 退化边),一处分叉都不假装。 -/
theorem tentry_spec :
    -- 正形:`a, n ≥ 1` 时 `K+2` 拍 T 入口字面闭环
    (∀ (n c K a : ℕ) (L : List ΓH), 1 ≤ n → 1 ≤ a →
      Unflat.cycleKTM n c (K + 2) a (LiteralD16.roundInT a n L)
        = LiteralD16.roundInT (HornerIter.accK n c (K + 2) a) n
            (HornerIter.hzPrefixK n c (K + 2) a ++ L))
    -- 正形下游:跑完自动 accept
    ∧ (∀ (n c K a : ℕ) (L : List ΓH), 1 ≤ n → 1 ≤ a →
        StreamEnd.streamEnd.halted
          (StreamEnd.streamEnd.run (HornerIter.accK n c (K + 2) a + n + 3)
            (Unflat.cycleKTM n c (K + 2) a (LiteralD16.roundInT a n L))))
    -- 退化边 `a = 0`：出口 = mulOut 读头之后多一格 hz
    ∧ (∀ (b : ℕ) (L : List ΓH),
        MulU.mulU.run (MulU.mulSteps 0 b) (LiteralD16.roundInT 0 b L)
          = cfH (HornerPoly.mulOut 0 b L).state (HornerPoly.mulOut 0 b L).left
              (hz :: hz :: (HornerPoly.mulOut 0 b L).right))
    -- 退化边 `n = 0`：出口 = mulOut 读头之后多一格 hz
    ∧ (∀ (a : ℕ) (L : List ΓH), 1 ≤ a →
        MulU.mulU.run (MulU.mulSteps a 0) (LiteralD16.roundInT a 0 L)
          = cfH (HornerPoly.mulOut a 0 L).state (HornerPoly.mulOut a 0 L).left
              (hz :: hz :: (HornerPoly.mulOut a 0 L).right)) := 
  ⟨cycleKTM_runT, streamEnd_accepts_after_cycleT, mulU_runT_zeroA_mulOut,
    mulU_runT_zeroB_mulOut⟩

/-! ## 4. `decide` 小例(真跑落地) -/

/-- `a = 0, b = 1` 的真跑：出口左带确实是两格 `hz`。 -/
example : (MulU.mulU.run (MulU.mulSteps 0 1) (LiteralD16.roundInT 0 1 [])).left
    = [hz, hz] := by decide

/-- `accK` 小例：`n = 2, c = 1`，从 `a = 1` 起两轮 = `7`（`1 → 3 → 7`）。 -/
example : HornerIter.accK 2 1 2 1 = 7 := by decide

#print axioms cycleKTM_runT
#print axioms streamEnd_accepts_after_cycleT
#print axioms mulU_runT_zeroA_mulOut
#print axioms mulU_runT_zeroB_mulOut
#print axioms mulU_runT_zeroA_ne
#print axioms accK_pos
#print axioms tentry_spec

end TEntryD20
end PvsNP
