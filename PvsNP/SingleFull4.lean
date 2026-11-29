/-
# D39：相五改道 `crossR`（右带版）+ 整趟 `singleTM4_run`

## 决策（§0）

D38 §3.1 的三处逐字不符（读头 `hw` vs 要求非 `{hk1,hz,hw}`；`hw^(a*b+c)` 在右带；
`K` 必须全 `hz`）只用**一条**改动解决：把相五块的 `crossTM` 换成现成的
`CrossR.crossR`（右带走带机）。

理由（机器核对）：
* `crossR_run` 的入口逐字是 `⟨0, hz :: P', hw, hw^(an-1) ++ hx :: (hw^c ++ [hz])⟩`，
  而 D38 的出口是 `⟨65+c+n, hz :: hz :: (hz^(a+b) ++ L), hw, hw^(a*b+c) ++ hx :: (hw^n ++ [hz])⟩`
  ⇒ 取 `P' := hz :: (hz^(a+b) ++ L)`、`an := a*b+c+1`、`c' := n`，**逐字命中**，零改动上游。
* `crossR` 的 `{0,4}` 从不误停（`crossR_noHalt`），撞 `hz` 进 `4`，正中我方 `69+c+n` 槽位。
* (a) 重排相序要重证相二/三/四全链；(c) 桥机要新造 + 新证——都远贵于 (b)。

于是 `singleδ4` = `singleδ3`，只把块 `[65+c+n, 70+c+n)` 里两处改掉：
* `65+c+n`（= `crossR` 的 `0`）：读 `hz` → `69+c+n`（= 块内 `4`，即撞 `hz` 停）；
  否则原符号右移一格、状态不动；
* `69+c+n`（= 块内 `4`）：→ `70+c+n`（停机）。

零 sorry / 零 admit；未改任何已存在 `.lean`。
-/
import PvsNP.SingleFull3
import PvsNP.CrossR

namespace PvsNP
namespace SingleFull4

open PvsNP.HeadTM3
open PvsNP.SingleFix
open PvsNP.SingleChain
open PvsNP.SingleFull
open PvsNP.SingleFull2
open PvsNP.SingleFull3
open PvsNP.MulUHsafe

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

/-! ## 1. `singleδ4` / `singleTM4` -/

/-- **相五改道**：`singleδ3`，但块 `[65+c+n, 70+c+n)` 换成 `crossR` 的两条转移。 -/
def singleδ4 (n c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q < 65 + c + n then singleδ3 n c q g
  else if q = 65 + c + n then
    (if g = hz then (69 + c + n, hz, Dir.stay) else (65 + c + n, g, Dir.right))
  else if q = 69 + c + n then (70 + c + n, g, Dir.stay)
  else singleδ3 n c q g

/-- **一台机（D39 版）**：五相共表，相五用 `crossR`。 -/
def singleTM4 (n c : ℕ) : TM ℕ ΓH := { singleTM3 n c with δ := singleδ4 n c }

theorem singleδ4_of_lt (n c q : ℕ) (g : ΓH) (h : q < 65 + c + n) :
    singleδ4 n c q g = singleδ3 n c q g := by
  unfold singleδ4
  rw [if_pos h]

/-- 块首 `65+c+n`（`crossR` 的 `0`）：`hz` → 块内 `4`；否则右移、状态不动。 -/
theorem singleδ4_65 (n c : ℕ) (g : ΓH) :
    singleδ4 n c (65 + c + n) g
      = (if g = hz then (69 + c + n, hz, Dir.stay)
         else (65 + c + n, g, Dir.right)) := by
  unfold singleδ4
  rw [if_neg (by omega), if_pos rfl]

/-- 块内 `4`（全局 `69+c+n`）：停机。 -/
theorem singleδ4_69 (n c : ℕ) (g : ΓH) :
    singleδ4 n c (69 + c + n) g = (70 + c + n, g, Dir.stay) := by
  unfold singleδ4
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem halted4_iff (n c : ℕ) (cfg : Cfg ℕ ΓH) :
    (singleTM4 n c).halted cfg ↔ cfg.state = 70 + c + n := by
  rw [show (singleTM4 n c).halted cfg = (singleTM3 n c).halted cfg from rfl]
  have ha : (singleTM3 n c).accept = 70 + c + n := rfl
  have hb : (singleTM3 n c).reject = 70 + c + n := rfl
  simp only [TM.halted, ha, hb]
  rcases cfg with ⟨q, l, a, r⟩
  constructor
  · rintro (h | h) <;> omega
  · intro h; left; exact h

theorem run_one4 (n c : ℕ) (x : Cfg ℕ ΓH) :
    (singleTM4 n c).run 1 x = (singleTM4 n c).step x := rfl

/-! ## 2. 相一~四在两机上同步（`singleTM4` vs `singleTM3`/`singleTM2`，块外逐条相同） -/

/-- 状态 `< 65+c+n` 时 `singleTM4` 与 `singleTM2` 一步相同（`δ4 = δ3 = δ2`）。 -/
theorem step_agree42 (n c : ℕ) (cfg : Cfg ℕ ΓH) (h1 : cfg.state ≠ 31)
    (h2 : cfg.state ≠ 53 + c) (h3 : cfg.state < 65 + c + n) :
    (singleTM4 n c).step cfg = (singleTM2 n c).step cfg := by
  rcases cfg with ⟨q, L, a, R⟩
  have h1' : q ≠ 31 := h1
  have h2' : q ≠ 53 + c := h2
  have h3' : q < 65 + c + n := h3
  have he : singleδ4 n c q a = singleδ2 n c q a :=
    (singleδ4_of_lt n c q a h3').trans (singleδ3_eq n c q a h1' h2')
  have hh : (singleTM4 n c).halted ⟨q, L, a, R⟩
      = (singleTM2 n c).halted ⟨q, L, a, R⟩ := rfl
  simp only [TM.step, hh]
  split_ifs with hlt
  · rfl
  · change (singleTM4 n c).move (singleδ4 n c q a).1 L (singleδ4 n c q a).2.1 R
        (singleδ4 n c q a).2.2
      = (singleTM2 n c).move (singleδ2 n c q a).1 L (singleδ2 n c q a).2.1 R
        (singleδ2 n c q a).2.2
    rw [he]
    rfl

/-- 状态 `< 65+c+n` 时 `singleTM4` 与 `singleTM3` 一步相同。 -/
theorem step_agree43 (n c : ℕ) (cfg : Cfg ℕ ΓH) (h3 : cfg.state < 65 + c + n) :
    (singleTM4 n c).step cfg = (singleTM3 n c).step cfg := by
  rcases cfg with ⟨q, L, a, R⟩
  have h3' : q < 65 + c + n := h3
  have he : singleδ4 n c q a = singleδ3 n c q a := singleδ4_of_lt n c q a h3'
  have hh : (singleTM4 n c).halted ⟨q, L, a, R⟩
      = (singleTM3 n c).halted ⟨q, L, a, R⟩ := rfl
  simp only [TM.step, hh]
  split_ifs with hlt
  · rfl
  · change (singleTM4 n c).move (singleδ4 n c q a).1 L (singleδ4 n c q a).2.1 R
        (singleδ4 n c q a).2.2
      = (singleTM3 n c).move (singleδ3 n c q a).1 L (singleδ3 n c q a).2.1 R
        (singleδ3 n c q a).2.2
    rw [he]
    rfl

/-- **`run_agree42`**：只要 `singleTM2` 沿途不碰 `31`、`53+c` 且状态 `< 65+c+n`，
两机跑同样步数逐字相同。 -/
theorem run_agree42 (n c : ℕ) :
    ∀ (j : ℕ) (cfg : Cfg ℕ ΓH),
      (∀ i, i < j → ((singleTM2 n c).run i cfg).state ≠ 31) →
      (∀ i, i < j → ((singleTM2 n c).run i cfg).state ≠ 53 + c) →
      (∀ i, i < j → ((singleTM2 n c).run i cfg).state < 65 + c + n) →
      (singleTM4 n c).run j cfg = (singleTM2 n c).run j cfg
  | 0, _, _, _, _ => rfl
  | j + 1, cfg, h1, h2, h3 => by
    have h0a := h1 0 (by omega)
    have h0b := h2 0 (by omega)
    have h0c := h3 0 (by omega)
    have hs : ∀ i, (singleTM2 n c).run (i + 1) cfg
        = (singleTM2 n c).run i ((singleTM2 n c).step cfg) := by
      intro i
      rw [show i + 1 = 1 + i from by omega, TM.run_add (m := 1)]
      rfl
    calc (singleTM4 n c).run (j + 1) cfg
        = (singleTM4 n c).run j ((singleTM4 n c).step cfg) := by
          rw [show j + 1 = 1 + j from by omega, TM.run_add (m := 1)]
          rfl
      _ = (singleTM4 n c).run j ((singleTM2 n c).step cfg) := by
          rw [step_agree42 n c cfg h0a h0b h0c]
      _ = (singleTM2 n c).run j ((singleTM2 n c).step cfg) :=
          run_agree42 n c j ((singleTM2 n c).step cfg)
            (fun i hi => by rw [← hs i]; exact h1 (i + 1) (by omega))
            (fun i hi => by rw [← hs i]; exact h2 (i + 1) (by omega))
            (fun i hi => by rw [← hs i]; exact h3 (i + 1) (by omega))
      _ = (singleTM2 n c).run (j + 1) cfg := (hs j).symm

/-- `run 1` 版的 `step_agree43`（换相步用）。 -/
theorem run1_agree43 (n c : ℕ) (cfg : Cfg ℕ ΓH) (h : cfg.state < 65 + c + n) :
    (singleTM4 n c).run 1 cfg = (singleTM3 n c).run 1 cfg := by
  rw [show (singleTM4 n c).run 1 cfg = (singleTM4 n c).step cfg from rfl,
    show (singleTM3 n c).run 1 cfg = (singleTM3 n c).step cfg from rfl,
    step_agree43 n c cfg h]

/-! ## 3. 相一~四的 `singleTM4` 版 -/

theorem phase1_run4 (n c a b : ℕ) (L : List ΓH) :
    (singleTM4 n c).run (MulU.mulSteps a b) (entry a b L)
      = (singleTM2 n c).run (MulU.mulSteps a b) (entry a b L) := by
  apply run_agree42 n c (MulU.mulSteps a b) (entry a b L)
  · intro i hi
    have h := phase1_lt n c a b i (by omega) L
    omega
  · intro i hi
    have h := phase1_lt n c a b i (by omega) L
    omega
  · intro i hi
    have h := phase1_lt n c a b i (by omega) L
    omega

theorem phase1_exit4 (n c a b : ℕ) (L : List ΓH) :
    (singleTM4 n c).run (MulU.mulSteps a b) (entry a b L)
      = cfH 9 (List.replicate (a+b+1) hz ++ L) (List.replicate (a*b) hw ++ [hz]) :=
  (phase1_run4 n c a b L).trans (phase1_exit n c a b L)

/-- 相接一步（D39 版）：`9 → 40`。 -/
theorem switch9_4 (n c : ℕ) (L R : List ΓH) :
    (singleTM4 n c).run 1 (cfH 9 L R) = cfH 40 L R := by
  have h : (cfH 9 L R).state < 65 + c + n := by
    rw [PvsNP.RoundMove.cfH_state]; omega
  rw [run1_agree43 n c (cfH 9 L R) h, switch9_3 n c L R]

/-- 整趟到相二入口 `40`（D39 版）。 -/
theorem singleTM4_upto_40 (n c a b : ℕ) (L : List ΓH) :
    (singleTM4 n c).run (MulU.mulSteps a b + 1) (entry a b L)
      = cfH 40 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ [hz]) := by
  rw [TM.run_add (m := MulU.mulSteps a b), phase1_exit4 n c a b L]
  rw [show List.replicate (a+b+1) hz ++ L = hz :: (List.replicate (a+b) hz ++ L) from by
        rw [show a+b+1 = (a+b)+1 from by omega, List.replicate_succ, List.cons_append]]
  exact switch9_4 n c (hz :: (List.replicate (a+b) hz ++ L))
    (List.replicate (a*b) hw ++ [hz])

/-- **相二（D39 版）**：`singleTM4` 跑 `roundMoveSteps + 1` 步离开 `rm1`，进 `43+c`。 -/
theorem phase2_run4 (n c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : List ΓH) :
    (singleTM4 n c).run (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1)
        (cfH 40 (hz :: (List.replicate (a+b) hz ++ L)) (List.replicate (a*b) hw ++ [hz]))
      = cfH 32 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ hx :: (List.replicate c hw ++ [hz])) := by
  have hagree : (singleTM4 n c).run (PvsNP.RoundMove.roundMoveSteps (a*b) c)
        (cfH 40 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ [hz]))
      = (singleTM2 n c).run (PvsNP.RoundMove.roundMoveSteps (a*b) c)
        (cfH 40 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ [hz])) := by
    apply run_agree42 n c (PvsNP.RoundMove.roundMoveSteps (a*b) c) _
    · intro i hi
      rw [phase2_shift n c a b i ha hb L (by omega)]
      show 31 + ((PvsNP.RoundMove.roundMove c).run i
        (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ [hz]))).state ≠ 31
      have h1 := rm_exit_avoid c (a*b) (List.replicate (a+b) hz ++ L) i hi
      omega
    · intro i hi
      rw [phase2_shift n c a b i ha hb L (by omega)]
      show 31 + ((PvsNP.RoundMove.roundMove c).run i
        (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ [hz]))).state ≠ 53 + c
      have h1 := rm_state_le11 c (a*b) (List.replicate (a+b) hz ++ L) i
      omega
    · intro i hi
      rw [phase2_shift n c a b i ha hb L (by omega)]
      show 31 + ((PvsNP.RoundMove.roundMove c).run i
        (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ [hz]))).state < 65 + c + n
      have h1 := rm_state_le11 c (a*b) (List.replicate (a+b) hz ++ L) i
      omega
  rw [TM.run_add (m := PvsNP.RoundMove.roundMoveSteps (a*b) c), hagree,
    PvsNP.SingleFull.phase2_run n c a b ha hb L]
  rw [show (singleTM4 n c).run 1
        (⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ :
            Cfg ℕ ΓH)
      = (singleTM4 n c).step
        ⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ from rfl]
  rw [show (singleTM4 n c).step
        ⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩
      = (singleTM3 n c).step
        ⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ from
      step_agree43 n c _ (by rw [show (⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ :
            Cfg ℕ ΓH).state = 31 from rfl]; omega)]
  rw [singleTM3_step_31]
  rw [show (⟨32, hz :: (List.replicate (a+b) hz ++ L), hw,
        List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ : Cfg ℕ ΓH)
      = cfH 32 (hz :: (List.replicate (a+b) hz ++ L))
          (hw :: (List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])))
      from rfl,
    rep_succ' (a*b) (Nat.mul_pos (by omega) (by omega)), List.cons_append]

/-- 相接一步（D39 版）：`32 → 43+c`。 -/
theorem switch32_4 (n c : ℕ) (L R : List ΓH) :
    (singleTM4 n c).run 1 (cfH 32 L R) = cfH (43 + c) L R := by
  have h : (cfH 32 L R).state < 65 + c + n := by
    rw [PvsNP.RoundMove.cfH_state]; omega
  rw [run1_agree43 n c (cfH 32 L R) h, switch32_3 n c L R]

/-- **相三（D39 版）**：`singleTM4` 跑 `addU` 段。 -/
theorem phase3_run4 (n c p q : ℕ) (L : List ΓH) :
    (singleTM4 n c).run (AddU.addSteps p q)
        (cfH (43 + c) L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      = cfH (52 + c) (hz :: L) (List.replicate (p+q) hw ++ [hz]) := by
  refine (run_agree42 n c (AddU.addSteps p q) _ ?_ ?_ ?_).trans
    (phase3_exit2 n c p q L)
  · intro i hi
    rw [phase3_shift n c p q i (by omega) L]
    show 43 + c + (AddU.addU.run i _).state ≠ 31
    have hlt := run_state_lt AddU.addU 10
      (fun q' g hq => PvsNP.SingleFix.addUδ_lt q' g hq) i
      (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      (by
        have h0 := PvsNP.RoundMove.cfH_state 0 L
          (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))
        omega)
    omega
  · intro i hi
    rw [phase3_shift n c p q i (by omega) L]
    show 43 + c + (AddU.addU.run i _).state ≠ 53 + c
    have hlt := run_state_lt AddU.addU 10
      (fun q' g hq => PvsNP.SingleFix.addUδ_lt q' g hq) i
      (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      (by
        have h0 := PvsNP.RoundMove.cfH_state 0 L
          (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))
        omega)
    omega
  · intro i hi
    rw [phase3_shift n c p q i (by omega) L]
    show 43 + c + (AddU.addU.run i _).state < 65 + c + n
    have hlt := run_state_lt AddU.addU 10
      (fun q' g hq => PvsNP.SingleFix.addUδ_lt q' g hq) i
      (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      (by
        have h0 := PvsNP.RoundMove.cfH_state 0 L
          (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))
        omega)
    omega

/-- 相接一步（D39 版）：`52+c → 62+c`。 -/
theorem switch52_4 (n c : ℕ) (L R : List ΓH) :
    (singleTM4 n c).run 1 (cfH (52 + c) L R) = cfH (62 + c) L R := by
  have h : (cfH (52 + c) L R).state < 65 + c + n := by
    rw [PvsNP.RoundMove.cfH_state]; omega
  rw [run1_agree43 n c (cfH (52 + c) L R) h, switch52_3 n c L R]

/-- 相接一步（D39 版）：`53+c → 54+c`。 -/
theorem switch53_4 (n c : ℕ) (L R : List ΓH) :
    (singleTM4 n c).run 1 (cfH (53 + c) L R) = cfH (54 + c) L R := by
  have h : (cfH (53 + c) L R).state < 65 + c + n := by
    rw [PvsNP.RoundMove.cfH_state]; omega
  rw [run1_agree43 n c (cfH (53 + c) L R) h, switch53_3 n c L R]

/-- 相接一步（D39 版）：`54+c → 65+c+n`。 -/
theorem step54_4 (n c : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (L R : List ΓH) :
    (singleTM4 n c).run 1 (cfH (54 + c) L R) = cfH (65 + c + n) L R := by
  have h : (cfH (54 + c) L R).state < 65 + c + n := by
    rw [PvsNP.RoundMove.cfH_state]; omega
  rw [run1_agree43 n c (cfH (54 + c) L R) h, step54_3 n c hc hn L R]

/-- **相四 + 相接（D39 版）**：`62+c` 起 `roundMoveSteps + 2` 步到相五块首 `65+c+n`。 -/
theorem phase4_run4 (n c p : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (P'' : List ΓH) :
    (singleTM4 n c).run (PvsNP.RoundMove.roundMoveSteps p n + 2)
        (cfH (62 + c) (hz :: P'') (List.replicate p hw ++ [hz]))
      = cfH (65 + c + n) (hz :: P'')
          (List.replicate p hw ++ (hx :: (List.replicate n hw ++ [hz]))) := by
  rw [TM.run_add (m := PvsNP.RoundMove.roundMoveSteps p n)]
  have hagree : (singleTM4 n c).run (PvsNP.RoundMove.roundMoveSteps p n)
        (cfH (62 + c) (hz :: P'') (List.replicate p hw ++ [hz]))
      = (singleTM2 n c).run (PvsNP.RoundMove.roundMoveSteps p n)
        (cfH (62 + c) (hz :: P'') (List.replicate p hw ++ [hz])) := by
    refine run_agree42 n c (PvsNP.RoundMove.roundMoveSteps p n) _ ?_ ?_ ?_
    · intro i hi
      rw [show (62 : ℕ) + c = 53 + c + 9 from by omega,
        phase4_shift n c p i (by omega) P'']
      show 53 + c + ((PvsNP.RoundMove.roundMove n).run i
        (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state ≠ 31
      have hlt : ((PvsNP.RoundMove.roundMove n).run i
          (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state < 12 + n :=
        run_state_lt (PvsNP.RoundMove.roundMove n) (12 + n)
          (fun q' g _ => by
            have h := PvsNP.SingleFix.rmδ_lt n q' g
            show (PvsNP.RoundMove.rmδ n q' g).1 < 12 + n
            omega)
          i (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))
          (by
            have h0 := PvsNP.RoundMove.cfH_state 9 (hz :: P'')
              (List.replicate p hw ++ [hz])
            omega)
      omega
    · intro i hi
      rw [show (62 : ℕ) + c = 53 + c + 9 from by omega,
        phase4_shift n c p i (by omega) P'']
      show 53 + c + ((PvsNP.RoundMove.roundMove n).run i
        (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state ≠ 53 + c
      have h1 := rm_state_le11 n p P'' i
      have h0 := rm_exit_avoid n p P'' i hi
      omega
    · intro i hi
      rw [show (62 : ℕ) + c = 53 + c + 9 from by omega,
        phase4_shift n c p i (by omega) P'']
      show 53 + c + ((PvsNP.RoundMove.roundMove n).run i
        (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state < 65 + c + n
      have h1 := rm_state_le11 n p P'' i
      omega
  rw [hagree, phase4_exit2 n c p P'']
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (m := 1),
    show (singleTM4 n c).run 1 (cfH (53 + c) (hz :: P'')
        (List.replicate p hw ++ (hx :: (List.replicate n hw ++ [hz]))))
      = cfH (54 + c) (hz :: P'')
        (List.replicate p hw ++ (hx :: (List.replicate n hw ++ [hz]))) from
      switch53_4 n c _ _,
    step54_4 n c hc hn _ _]

/-! ## 4. 相五：`crossR` 的走带段搬到 `singleTM4` 上 -/

/-- `65+c+n` 上读非 `hz`：一步右移一格（走带）。 -/
theorem step4_right (n c : ℕ) (L : List ΓH) (a b : ΓH) (S : List ΓH) (ha : a ≠ hz) :
    (singleTM4 n c).step ⟨65 + c + n, L, a, b :: S⟩ = ⟨65 + c + n, a :: L, b, S⟩ := by
  have hh : ¬ (singleTM4 n c).halted ⟨65 + c + n, L, a, b :: S⟩ := by
    rw [halted4_iff]
    show ¬ ((65 + c + n : ℕ) = 70 + c + n)
    omega
  have hd : singleδ4 n c (65 + c + n) a = (65 + c + n, a, Dir.right) := by
    rw [singleδ4_65, if_neg ha]
  rw [TM.step, if_neg hh]
  show (singleTM4 n c).move (singleδ4 n c (65 + c + n) a).1 L
      (singleδ4 n c (65 + c + n) a).2.1 (b :: S) (singleδ4 n c (65 + c + n) a).2.2
    = ⟨65 + c + n, a :: L, b, S⟩
  rw [hd]
  rfl

/-- **走带段**：从 `⟨65+c+n, L, a, R1 ++ b :: S⟩` 走 `|R1| + 1` 步到 `b`。 -/
theorem walk4_run : ∀ (R1 : List ΓH), (∀ x ∈ R1, x ≠ hz) →
    ∀ (n c : ℕ) (L : List ΓH) (a : ΓH) (ha : a ≠ hz) (b : ΓH) (S : List ΓH),
      (singleTM4 n c).run (R1.length + 1) ⟨65 + c + n, L, a, R1 ++ b :: S⟩
        = ⟨65 + c + n, R1.reverse ++ a :: L, b, S⟩
  | [], _, n, c, L, a, ha, b, S => by
    show (singleTM4 n c).step ⟨65 + c + n, L, a, b :: S⟩
      = ⟨65 + c + n, [] ++ a :: L, b, S⟩
    exact step4_right n c L a b S ha
  | x :: R1', hR, n, c, L, a, ha, b, S => by
    have hx : x ≠ hz := hR x (by simp)
    rw [show (x :: R1').length + 1 = 1 + (R1'.length + 1) from by
          simp only [List.length_cons]; omega, TM.run_add]
    rw [List.cons_append,
      show (singleTM4 n c).run 1 ⟨65 + c + n, L, a, x :: (R1' ++ b :: S)⟩
        = (singleTM4 n c).step ⟨65 + c + n, L, a, x :: (R1' ++ b :: S)⟩ from rfl,
      step4_right n c L a x (R1' ++ b :: S) ha]
    rw [walk4_run R1' (fun y hy => hR y (by simp [hy])) n c (a :: L) x hx b S]
    simp [List.reverse_cons, List.append_assoc]

/-- `65+c+n` 上读 `hz`：一步到块内 `4`（全局 `69+c+n`）。 -/
theorem step4_hz (n c : ℕ) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    (singleTM4 n c).step ⟨65 + c + n, L, hz, R⟩ = ⟨69 + c + n, L, hz, R⟩ := by
  have hh : ¬ (singleTM4 n c).halted ⟨65 + c + n, L, hz, R⟩ := by
    rw [halted4_iff]
    show ¬ ((65 + c + n : ℕ) = 70 + c + n)
    omega
  rw [TM.step, if_neg hh]
  show (singleTM4 n c).move (singleδ4 n c (65 + c + n) hz).1 L
      (singleδ4 n c (65 + c + n) hz).2.1 R (singleδ4 n c (65 + c + n) hz).2.2
    = ⟨69 + c + n, L, hz, R⟩
  rw [singleδ4_65, if_pos rfl]
  rfl

/-- **相五（D39 版）：`crossR_run` 在 `singleTM4` 上的逐字版本。**
入口 = `singleTM4_upto_65` 的出口（`P' := hz :: hz^(a+b) ++ L`、`an := a*b+c+1`、`c := n`），
`an + c + 2` 步（每步都不停机，`{0,4}` 安全）。 -/
theorem cross4_run (n c an k : ℕ) (han : 1 ≤ an) (hk : 1 ≤ k) (P' : List ΓH) :
    (singleTM4 n c).run (an + k + 2)
        ⟨65 + c + n, hz :: P', hw,
          List.replicate (an - 1) hw ++ hx :: (List.replicate k hw ++ [hz])⟩
      = ⟨69 + c + n, hw :: (List.replicate (k - 1) hw
            ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')), hz, []⟩ := by
  have han' : an - 1 + 1 = an := by omega
  have hk' : k - 1 + 1 = k := by omega
  have hrep : List.replicate k hw = List.replicate (k - 1) hw ++ [hw] := by
    conv_lhs => rw [show k = (k - 1) + 1 from by omega]
    rw [List.replicate_add, List.replicate_one]
  have hA := walk4_run (List.replicate (an - 1) hw)
    (PvsNP.CrossR.mem_rep_hw_ne_hz (an - 1)) n c (hz :: P') hw hw_ne_hz hx
    (List.replicate k hw ++ [hz])
  rw [List.length_replicate, han', List.reverse_replicate] at hA
  have hB := walk4_run (List.replicate (k - 1) hw)
    (PvsNP.CrossR.mem_rep_hw_ne_hz (k - 1)) n c
    (List.replicate (an - 1) hw ++ hw :: hz :: P') hx (PvsNP.CrossR.hx_ne_hz) hw [hz]
  rw [List.length_replicate, hk', List.reverse_replicate] at hB
  have hstepC : (singleTM4 n c).step ⟨65 + c + n, (List.replicate (k - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')), hw, [hz]⟩
      = ⟨65 + c + n, hw :: (List.replicate (k - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')), hz, []⟩ := by
    simpa [List.append_assoc] using
      step4_right n c (List.replicate (k - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')) hw hz [] hw_ne_hz
  have hstepD : (singleTM4 n c).step ⟨65 + c + n, hw :: (List.replicate (k - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')), hz, []⟩
      = ⟨69 + c + n, hw :: (List.replicate (k - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')), hz, []⟩ :=
    step4_hz n c _ hz []
  rw [show an + k + 2 = an + (k + 2) from by omega, TM.run_add, hA]
  rw [show List.replicate k hw ++ [hz]
      = List.replicate (k - 1) hw ++ hw :: [hz] from by rw [hrep]; simp]
  rw [TM.run_add (m := k) (n := 2), hB]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, run_one4, run_one4, hstepC, hstepD]

/-- 块内 `4`（`69+c+n`）→ 停机 `70+c+n`。 -/
theorem step69_4 (n c : ℕ) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    (singleTM4 n c).step ⟨69 + c + n, L, a, R⟩ = ⟨70 + c + n, L, a, R⟩ := by
  have hh : ¬ (singleTM4 n c).halted ⟨69 + c + n, L, a, R⟩ := by
    rw [halted4_iff]
    show ¬ ((69 + c + n : ℕ) = 70 + c + n)
    omega
  rw [TM.step, if_neg hh]
  show (singleTM4 n c).move (singleδ4 n c (69 + c + n) a).1 L
      (singleδ4 n c (69 + c + n) a).2.1 R (singleδ4 n c (69 + c + n) a).2.2
    = ⟨70 + c + n, L, a, R⟩
  rw [singleδ4_69]
  rfl

/-! ## 5. 整趟：`singleTM4_upto_65` + `singleTM4_run` -/

/-- **整趟（D39 版）**：`mulU → rm1 → addU → rm2`，到相五块首 `65+c+n`。 -/
theorem singleTM4_upto_65 (n c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hn : 1 ≤ n) (L : List ΓH) :
    (singleTM4 n c).run
        (MulU.mulSteps a b + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1) + 1
          + AddU.addSteps (a*b) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2))
        (entry a b L)
      = cfH (65 + c + n) (hz :: hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b + c) hw ++ hx :: (List.replicate n hw ++ [hz])) := by
  rw [show MulU.mulSteps a b + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1) + 1
        + AddU.addSteps (a*b) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2)
      = (MulU.mulSteps a b + 1)
        + ((PvsNP.RoundMove.roundMoveSteps (a*b) c + 1)
          + (1 + (AddU.addSteps (a*b) c
            + (1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2))))) from by omega]
  rw [TM.run_add (m := MulU.mulSteps a b + 1), singleTM4_upto_40 n c a b L]
  rw [TM.run_add (m := PvsNP.RoundMove.roundMoveSteps (a*b) c + 1),
    phase2_run4 n c a b ha hb L]
  rw [TM.run_add (m := 1), switch32_4]
  rw [TM.run_add (m := AddU.addSteps (a*b) c),
    phase3_run4 n c (a*b) c (hz :: (List.replicate (a+b) hz ++ L))]
  rw [TM.run_add (m := 1), switch52_4]
  rw [phase4_run4 n c (a*b + c) hc hn (hz :: (List.replicate (a+b) hz ++ L))]

/-- **整趟（D39 版，到停机）**：`entry a b L` 跑
`k + (a*b+c) + n + 2 + 1` 步到 `70+c+n`，其中
`k = (mulSteps a b + 1) + (roundMoveSteps (a*b) c + 1) + 1 + addSteps (a*b) c + 1
      + (roundMoveSteps (a*b+c) n + 2)`（= D38 的四相步数）。 -/
theorem singleTM4_run (n c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hn : 1 ≤ n) (L : List ΓH) :
    (singleTM4 n c).run
        (MulU.mulSteps a b + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1) + 1
          + AddU.addSteps (a*b) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2)
          + ((a*b + c) + n + 2) + 1)
        (entry a b L)
      = ⟨70 + c + n,
          hw :: (List.replicate (n - 1) hw
            ++ hx :: (List.replicate (a*b + c - 1) hw
              ++ hw :: hz :: hz :: (List.replicate (a+b) hz ++ L))),
          hz, []⟩ := by
  rw [show MulU.mulSteps a b + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1) + 1
        + AddU.addSteps (a*b) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2)
        + ((a*b + c) + n + 2) + 1
      = (MulU.mulSteps a b + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1) + 1
          + AddU.addSteps (a*b) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2))
        + (((a*b + c) + n + 2) + 1) from by omega]
  rw [TM.run_add (m := MulU.mulSteps a b + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1)
      + 1 + AddU.addSteps (a*b) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2)),
    singleTM4_upto_65 n c a b ha hb hc hn L]
  rw [show (((a*b + c) + n + 2) + 1) = ((a*b + c) + n + 2) + 1 from rfl,
    TM.run_add (m := (a*b + c) + n + 2)]
  conv_lhs =>
    rw [rep_succ' (a*b + c) (by omega), List.cons_append, cfH_cons]
  rw [cross4_run n c (a*b + c) n (by omega) hn
    (hz :: (List.replicate (a+b) hz ++ L))]
  rw [run_one4, step69_4]

/-- **停机**：整趟出口确实停机（`accept = reject = 70+c+n`）。 -/
theorem singleTM4_run_halted (n c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hn : 1 ≤ n) (L : List ΓH) :
    (singleTM4 n c).halted
      (⟨70 + c + n,
          hw :: (List.replicate (n - 1) hw
            ++ hx :: (List.replicate (a*b + c - 1) hw
              ++ hw :: hz :: hz :: (List.replicate (a+b) hz ++ L))),
          hz, []⟩ : Cfg ℕ ΓH) := by
  rw [halted4_iff]

/-! ## 6. `decide` 小例（`n = c = 1`：`65+c+n = 67`、`69+c+n = 71`、停机 `72`） -/

theorem decide_67_two :
    (singleTM4 1 1).run 2 ⟨67, [hz], hw, [hz]⟩ = ⟨71, [hw, hz], hz, []⟩ := by
  decide

theorem decide_67_halt :
    (singleTM4 1 1).run 3 ⟨67, [hz], hw, [hz]⟩ = ⟨72, [hw, hz], hz, []⟩ := by
  decide

theorem decide_67_halted :
    (singleTM4 1 1).halted (⟨72, [hw, hz], hz, []⟩ : Cfg ℕ ΓH) := by
  rw [halted4_iff]

/-- 相一~四不受影响：`singleTM4 1 1` 在 `31` 上仍是过路换相（不停机时一步到 `32`）。 -/
theorem decide_31_32 :
    (singleTM4 1 1).step (⟨31, [hz], hw, [hw, hx, hw, hz]⟩ : Cfg ℕ ΓH)
      = ⟨32, [hz], hw, [hw, hx, hw, hz]⟩ := by
  decide

end SingleFull4
end PvsNP
