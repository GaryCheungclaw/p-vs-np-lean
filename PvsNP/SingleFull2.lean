/-
# D37：`singleδ3`（补两条「过路换相」）＋ 相一移植

D36（`NOTES_D36_SINGLE.md` §2）机器证死：`roundMove_run` 的出口状态是 `0`，
而 `singleδ2` 只在 `32 = 31 + 1`（rm1 的 accept）上换相 ⇒ 全局 `31` 是 `singleTM2` 的
**不动点**（`singleTM2_stuck`），整趟卡死在第 2 相末尾。

## 关键设计（与 D36 §3 的两条建议都不同，更省）

D36 建议「在 `31 → 43+c` 补一条换相」。那样做 `run_shift2_lt` 的 `hδ`
（`∀ q, o+q < bnd → singleδ(…)=…)` 在 `q = 0` 处**不可证**（`31+q` 就是块首，
被换掉了 ⟹ 与「移位的 `rmδ`」不等），于是必须额外证「`roundMove` 途中不提前落到
状态 `0`」——那是对 `roundMove` 内部 tape 的重新分析，很贵。

本轮的补法是**过路换相（pass-through）**：

* `singleδ3 n c 31 g = (32, g, stay)`（不是 `43+c`！）
* `singleδ3 n c (53+c) g = (54+c, g, stay)`

理由：`roundMove` 的 `δ` 在 `0` 上是恒等（`rmδ_zero`），所以块尾落在 `31` 后需要
「再走一步」才到 accept `32`；把这一步直接写进 `singleδ3` 即可。
这样 `hδ` 的 `q = 0` 分支要求 `singleδ3 n c 31 g = (31 + (δ_子 (0)).1, …)`，
只要子机在 `0` 上输出 `1`（即 `rmR`，见 `NOTES_D37_S3.md` §3 的剩余清单）就**自然成立**，
不需要任何「提前出口」的回避引理。

本文件做到（零 sorry）：

1. `singleδ3` / `singleTM3`；与 `singleδ2`「除 `31`、`53+c` 两点外逐条相等」（`singleδ3_eq`）。
2. `step_agree` / `run_agree`：状态不出 `{31, 53+c}` 时两机逐步、逐段完全相同。
3. **相一移植完成**：`phase1_run3` / `phase1_exit3`（`mulU` 段全在 `[0,31)`，回避免费）。
4. 相接一步 `switch9_3`（`9 → 40`）。
5. `decide` 小例：两条过路换相（含 `31` 不死点 → 反证 D36 缺陷已修）。

相二/三相：`phase2` 需要子机 `rmR`（`rmδ` 但在 `0` 上输出 `1`）的 run 与
`roundMove_run` 的逐字出口对齐 —— 见 `NOTES_D37_S3.md` §3（精确剩余）。

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/
import PvsNP.SingleFull

namespace PvsNP
namespace SingleFull2

open PvsNP.HeadTM3
open PvsNP.SingleFix
open PvsNP.SingleChain
open PvsNP.SingleFull
open PvsNP.MulUHsafe

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

/-! ## 1. `singleδ3`：`singleδ2` + 两条过路换相 -/

/-- **`singleδ3`**：`singleδ2`，但在 rm1 块尾 `31` 上走一步到 accept `32`，
在 rm2 块尾 `53+c` 上走一步到 accept `54+c`（都复用 `singleδ2` 现成的换相点）。 -/
def singleδ3 (n c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 31 then (32, g, Dir.stay)
  else if q = 53 + c then (54 + c, g, Dir.stay)
  else singleδ2 n c q g

/-- **一台机（D37 版）**：只把 `δ` 换掉，其余（accept/reject/blank/inp）与 `singleTM2` 同。 -/
def singleTM3 (n c : ℕ) : TM ℕ ΓH := { singleTM2 n c with δ := singleδ3 n c }

/-- **逐条相等**：除 `31` 与 `53+c` 两点外，`singleδ3` = `singleδ2`。 -/
theorem singleδ3_eq (n c q : ℕ) (g : ΓH) (h1 : q ≠ 31) (h2 : q ≠ 53 + c) :
    singleδ3 n c q g = singleδ2 n c q g := by
  unfold singleδ3
  rw [if_neg h1, if_neg h2]

/-- 过路换相 1：`31 → 32`（= rm1 的 accept `31+1`；`singleδ2` 在 `32` 上已有 `→43+c`）。 -/
theorem switch_31_3 (n c : ℕ) (g : ΓH) : singleδ3 n c 31 g = (32, g, Dir.stay) := by
  unfold singleδ3
  rw [if_pos rfl]

/-- 过路换相 2：`53+c → 54+c`（= rm2 的 accept `53+c+1`；`singleδ2` 已有 `→65+c+n`）。 -/
theorem switch_53_3 (n c : ℕ) (g : ΓH) :
    singleδ3 n c (53 + c) g = (54 + c, g, Dir.stay) := by
  unfold singleδ3
  rw [if_neg (by omega), if_pos rfl]

/-! ## 2. 两机同步：`step_agree` / `run_agree` -/

/-- 状态不是 `31` / `53+c` 时，两机一步完全相同。 -/
theorem step_agree (n c : ℕ) (cfg : Cfg ℕ ΓH) (h1 : cfg.state ≠ 31)
    (h2 : cfg.state ≠ 53 + c) :
    (singleTM3 n c).step cfg = (singleTM2 n c).step cfg := by
  rcases cfg with ⟨q, L, a, R⟩
  have he := singleδ3_eq n c q a h1 h2
  have hh : (singleTM3 n c).halted ⟨q, L, a, R⟩ = (singleTM2 n c).halted ⟨q, L, a, R⟩ := rfl
  simp only [TM.step, hh]
  split_ifs with h
  · rfl
  · change (singleTM3 n c).move (singleδ3 n c q a).1 L (singleδ3 n c q a).2.1 R
          (singleδ3 n c q a).2.2
        = (singleTM2 n c).move (singleδ2 n c q a).1 L (singleδ2 n c q a).2.1 R
          (singleδ2 n c q a).2.2
    rw [he]
    rfl

/-- **`run_agree`**：只要 `singleTM2` 沿途 `j` 步的状态都不碰 `31` / `53+c`，
两机跑同样步数结果逐字相同。 -/
theorem run_agree (n c : ℕ) :
    ∀ (j : ℕ) (cfg : Cfg ℕ ΓH),
      (∀ i, i < j → ((singleTM2 n c).run i cfg).state ≠ 31) →
      (∀ i, i < j → ((singleTM2 n c).run i cfg).state ≠ 53 + c) →
      (singleTM3 n c).run j cfg = (singleTM2 n c).run j cfg
  | 0, _, _, _ => rfl
  | j + 1, cfg, h1, h2 => by
    have h0a := h1 0 (by omega)
    have h0b := h2 0 (by omega)
    have hs : ∀ i, (singleTM2 n c).run (i + 1) cfg
        = (singleTM2 n c).run i ((singleTM2 n c).step cfg) := by
      intro i
      rw [show i + 1 = 1 + i from by omega, TM.run_add (m := 1)]
      rfl
    calc (singleTM3 n c).run (j + 1) cfg
        = (singleTM3 n c).run j ((singleTM3 n c).step cfg) := by
          rw [show j + 1 = 1 + j from by omega, TM.run_add (m := 1)]
          rfl
      _ = (singleTM3 n c).run j ((singleTM2 n c).step cfg) := by
          rw [step_agree n c cfg h0a h0b]
      _ = (singleTM2 n c).run j ((singleTM2 n c).step cfg) :=
          run_agree n c j ((singleTM2 n c).step cfg)
            (fun i hi => by rw [← hs i]; exact h1 (i + 1) (by omega))
            (fun i hi => by rw [← hs i]; exact h2 (i + 1) (by omega))
      _ = (singleTM2 n c).run (j + 1) cfg := (hs j).symm

/-! ## 3. 相一（`mulU`）移植：整段在 `[0,31)` 里，回避免费 -/

/-- 相一沿途的状态就是 `mulU` 自己的状态（任意 `j ≤ mulSteps` 的移位版，D36 `phase1_run` 的开区间推广）。 -/
theorem phase1_shift (n c a b j : ℕ) (hj : j ≤ MulU.mulSteps a b) (L : List ΓH) :
    (singleTM2 n c).run j (entry a b L)
      = ⟨(MulU.mulU.run j (entry a b L)).state,
         (MulU.mulU.run j (entry a b L)).left,
         (MulU.mulU.run j (entry a b L)).head,
         (MulU.mulU.run j (entry a b L)).right⟩ := by
  have hentry : entry a b L
      = cfH (0 + 0) L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))) := rfl
  rw [hentry]
  have h := run_shift2_lt_cfH MulU.mulU rfl n c 0 31 (by omega)
    (fun q g hb hr h1 h2 => by
      have hs := step_mulU2 n c q (by omega) h1 g (by omega)
      simpa using hs)
    (fun q g hb h1 h2 => by
      have := mulUδ_lt q g (by omega)
      omega)
    j 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))
    (by
      have h0 := RoundMove.cfH_state 0 L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))
      omega)
    (fun i hi => by
      have hH : ¬ MulU.mulU.halted (MulU.mulU.run i
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))) :=
        mulU_hsafe a b L i (by omega)
      obtain ⟨h1, h2⟩ := not_halted_ne MulU.mulU _ hH
      have hlt : (MulU.mulU.run i
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state < 31 :=
        run_state_lt MulU.mulU 31 (fun q g hq => mulUδ_lt q g hq) i
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
          (by
            have h0 := RoundMove.cfH_state 0 L
              (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))
            omega)
      exact ⟨by omega, h1, h2⟩)
  rw [h]
  simp

/-- 相一沿途 `singleTM2` 的状态 `< 31`（`j ≤ mulSteps`）。 -/
theorem phase1_lt (n c a b j : ℕ) (hj : j ≤ MulU.mulSteps a b) (L : List ΓH) :
    ((singleTM2 n c).run j (entry a b L)).state < 31 := by
  rw [phase1_shift n c a b j hj L]
  exact run_state_lt MulU.mulU 31 (fun q g hq => mulUδ_lt q g hq) j (entry a b L)
    (by
      show (entry a b L).state < 31
      have h0 := RoundMove.cfH_state 0 L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))
      exact h0 ▸ (by omega))

/-- **相一（D37 版）**：`singleTM3` 跑 `mulSteps a b` 步 = `singleTM2` 同段（`mulU` 段不碰 `31`/`53+c`）。 -/
theorem phase1_run3 (n c a b : ℕ) (L : List ΓH) :
    (singleTM3 n c).run (MulU.mulSteps a b) (entry a b L)
      = (singleTM2 n c).run (MulU.mulSteps a b) (entry a b L) := by
  apply run_agree n c (MulU.mulSteps a b) (entry a b L)
  · intro i hi
    have h := phase1_lt n c a b i (by omega) L
    omega
  · intro i hi
    have h := phase1_lt n c a b i (by omega) L
    omega

/-- **相一出口（D37 版逐字）**：`cfH 9 (hz^(a+b+1) ++ L) (hw^(a*b) ++ [hz])`。 -/
theorem phase1_exit3 (n c a b : ℕ) (L : List ΓH) :
    (singleTM3 n c).run (MulU.mulSteps a b) (entry a b L)
      = cfH 9 (List.replicate (a+b+1) hz ++ L) (List.replicate (a*b) hw ++ [hz]) :=
  (phase1_run3 n c a b L).trans (phase1_exit n c a b L)

/-- 相接一步（D37 版）：`9 → 40`。 -/
theorem switch9_3 (n c : ℕ) (L R : List ΓH) :
    (singleTM3 n c).run 1 (cfH 9 L R) = cfH 40 L R := by
  have h9a : (cfH 9 L R).state ≠ 31 := by
    rw [RoundMove.cfH_state]; omega
  have h9b : (cfH 9 L R).state ≠ 53 + c := by
    rw [RoundMove.cfH_state]; omega
  rw [show (singleTM3 n c).run 1 (cfH 9 L R) = (singleTM3 n c).step (cfH 9 L R) from rfl,
    step_agree n c (cfH 9 L R) h9a h9b,
    show (singleTM2 n c).step (cfH 9 L R) = (singleTM2 n c).run 1 (cfH 9 L R) from rfl,
    switch_cfH n c L R]

/-- 整趟到相二入口：`mulSteps + 1` 步后落在 rm1 的块首 `40`。 -/
theorem singleTM3_upto_40 (n c a b : ℕ) (L : List ΓH) :
    (singleTM3 n c).run (MulU.mulSteps a b + 1) (entry a b L)
      = cfH 40 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ [hz]) := by
  rw [TM.run_add (m := MulU.mulSteps a b), phase1_exit3 n c a b L]
  rw [show List.replicate (a+b+1) hz ++ L = hz :: (List.replicate (a+b) hz ++ L) from by
        rw [show a+b+1 = (a+b)+1 from by omega, List.replicate_succ, List.cons_append]]
  exact switch9_3 n c (hz :: (List.replicate (a+b) hz ++ L))
    (List.replicate (a*b) hw ++ [hz])

/-! ## 4. D36 缺陷已修：`31` 不再是 `singleTM3` 的不动点 -/

theorem decide_pass31 :
    (singleTM3 1 1).step ⟨31, [hz], hw, [hw, hx, hw, hz]⟩
      = ⟨32, [hz], hw, [hw, hx, hw, hz]⟩ := by decide

theorem decide_pass53 :
    (singleTM3 1 1).step ⟨54, [hz], hw, [hw, hx, hw, hz]⟩
      = ⟨55, [hz], hw, [hw, hx, hw, hz]⟩ := by decide

/-- `31` 走一步就到 `32`（对比 D36 `singleTM2_step_31`：原地不动）。 -/
theorem not_stuck_31 (n c : ℕ) (g : ΓH) : (singleδ3 n c 31 g).1 ≠ 31 := by
  rw [switch_31_3]
  omega

/-! ## 5. `decide` 整趟小例 -/

/-- 块尾接续：从 `31` 走两步（`31 → 32 → 43+c`，`c = 1`）——D36 的「卡死在 31」已修。 -/
theorem decide_31_to_44 :
    (singleTM3 1 1).run 2 ⟨31, [hz], hw, [hw, hx, hw, hz]⟩
      = ⟨44, [hz], hw, [hw, hx, hw, hz]⟩ := by decide

end SingleFull2
end PvsNP
