import PvsNP.SetupTMRun
import PvsNP.DecPad

/-!
# E7b `setupTM` 的空输入（`m = 0`）整条链

E3 的 `SetupTMRun.setupTM_run` 只覆盖非空输入（`phaseA` 的前提是 `h₀ :: A`，
`margin_run` 的 `margin_one` 要求被搬段 `s :: ss` 非空，步数闭式 `setupSteps` 按
`C.length = W * (m + 2) = 2W` 记账）。空输入 `x = []` 时 `m = 0`，机器走的是**另一条几何**：

```
goL → mkWall → lk(2k+3) → wr preP → rk 1 → mkTrail → lk 1
    → mg 2（内墙与尾墙相邻，被搬段是 []）→ … → exH 0 → wr headcell → hmw → home → lk → fin
```

两处与非空版不同：

* `mg 2` 时被搬段是**空表** `[]`（内墙与尾墙贴在一起），`margin_one` 不吃 `[]`；
  本文件补 `margin_nil`（同一个 `Cf` 谓词，形状与 `margin_one_cons` 对齐）。
* `TOut` 的格区是 `cellP · cellP · headcell`（**`3W`** 长），而非空版的账按 `W*(m+2) = 2W`
  记；所以空输入必须用**自己的**步数闭式 `setupStepsNil`。

## 实测（`k = K = 1, W = 5, m = 0, dflt = false`，见证机 `M1b`）

`#eval` 在真表上扫第一个到达交棒态的步数：**N = 183**，
`decide (run 183 … = ⟨inr (inl entry), [], hs, TOut M W M.blank.val []⟩) = true`、
`decide (run 182 … = …) = false`（182 步时还没到）；终点带子逐字
`[hz, ho, hz, hz, hz, hs, hz, ho, hz, hz, hz, hz, ho, hz, hz, hz, hhd, ho, hz, hz, hz, hm]`
= `TOut M1b 5 0 []`。闭式 `setupStepsNil` 代入同参数得 183（`setupStepsNil_eq_eval`），
旧闭式 `setupSteps M 0 5 0 = 173`，**差 10 步**（`3W` vs `2W` 的账 + 空段 margin）。

零 sorry、零 admit。
-/

namespace PvsNP
namespace SetupTM

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.ShiftTM
open PvsNP.RoundDyn
open PvsNP.StepAcc

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {k K : ℕ}

/-! ## 1. 往「右边全空」写一串（`wr` 一路右移、边写边补空白） -/

/-- 物理写法：右一步（右边走完，补空白）。 -/
theorem cfRnil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' : ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.right)) (P : List ΓH) :
    (setupTM M dflt W m).run 1 (Cf q P a []) = Cf q' (P ++ [a']) hz [] := by
  have h1 : (setupTM M dflt W m).run 1 (⟨q, P.reverse, a, []⟩ : Cfg (StS k K) ΓH)
      = ⟨q', a' :: P.reverse, hz, []⟩ :=
    stepRnil M dflt W m hq hr h P.reverse
  rw [show Cf q P a [] = (⟨q, P.reverse, a, []⟩ : Cfg (StS k K) ΓH) from rfl, h1]
  simp [Cf]

/-- 往右边全空写 `pat`（`pat ≠ []`）：`|pat|` 步后左边多出 `pat`，读头停在新的空白上。 -/
theorem wr_run_blank (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (hn : next ≠ StCtx.dead) :
    ∀ (pat : List ΓH), pat ≠ [] → ∀ (P : List ΓH) (x : ΓH),
      (setupTM M dflt W m).run pat.length (Cf (Sum.inl (.wr pat next)) P x [])
        = Cf (Sum.inl next) (P ++ pat) hz []
  | [], hne, P, x => by exact absurd rfl hne
  | [y], hne, P, x => by
    rw [show ([y] : List ΓH).length = 1 from rfl]
    exact cfRnil M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dWrOne M dflt W m y next x) P
  | y :: z :: zs, hne, P, x => by
    have hlen : (y :: z :: zs : List ΓH).length = 1 + (z :: zs).length := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add,
      cfRnil M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
        (dWrCons M dflt W m y z zs next x) P,
      wr_run_blank M dflt W m next hn (z :: zs) (by simp) (P ++ [y]) hz]
    simp only [List.cons_append, List.append_assoc, List.nil_append]

/-! ## 2. 空段 margin：被搬段是 `[]` 的 `mg` 一步 -/

/-- **`margin_nil`**：`mg (j+1)` 一步（被搬段 `[]`，内墙与尾墙相邻）。
与非空版 `margin_one_cons` 同一个步数公式 `shiftSteps W S + (2W+5)`、同一个 `Cf` 谓词，
只是 `S = []`：先 `sh` 从墙里插 `W` 格空白、`bR` 右一步落进第一个 `hz`、
再 `W` 步写一格 `cellP`、最后左行 `W+1` 步回内墙。 -/
theorem margin_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (j : ℕ) (P : List ΓH) :
    (setupTM M dflt W m).run (shiftSteps W ([] : List ΓH) + (2 * W + 5))
      (Cf (Sum.inl (.mg (j + 1))) P hs [hs])
      = Cf (Sum.inl (.mg j)) P hs (cellP M W ++ [hs]) := by
  have hcell : (cellP M W).length = W := cellP_length M hK
  have hne : (cellP M W) ≠ [] := by simp [cellP, cell]
  have hw1 : 1 ≤ W := by omega
  -- ① `mg` 展开一步
  have s1 : (setupTM M dflt W m).run 1 (Cf (Sum.inl (.mg (j + 1))) P hs [hs])
      = Cf (Sum.inl (.sh W .go (.bR (cellP M W) (.lk (W + 1) (.mg j))))) P hs [hs] :=
    cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dMg M dflt W m j hs) P
  -- ② 贴墙插 `W` 格（被搬段空，`sh_phase_cf` 全参数）
  have s2 : (setupTM M dflt W m).run (shiftSteps W ([] : List ΓH) + 1)
      (Cf (Sum.inl (.sh W .go (.bR (cellP M W) (.lk (W + 1) (.mg j))))) P hs [hs])
      = Cf (Sum.inl (.bR (cellP M W) (.lk (W + 1) (.mg j)))) P hs
          (List.replicate W hz ++ [hs]) := by
    have h := sh_phase_cf M dflt W m W hw1
      (.bR (cellP M W) (.lk (W + 1) (.mg j))) (by simp) P ([] : List ΓH) (by simp)
    simpa only [List.nil_append, List.append_nil] using h
  -- ③ 右一步，落进第一个 `hz`
  have s3 : (setupTM M dflt W m).run 1
      (Cf (Sum.inl (.bR (cellP M W) (.lk (W + 1) (.mg j)))) P hs
        (List.replicate W hz ++ [hs]))
      = Cf (Sum.inl (.wr (cellP M W) (.lk (W + 1) (.mg j)))) (P ++ [hs]) hz
          (List.replicate (W - 1) hz ++ [hs]) := by
    rw [show List.replicate W hz ++ [hs] = hz :: (List.replicate (W - 1) hz ++ [hs]) from by
      simp only [repW hw1, List.cons_append]]
    exact cfR M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dB M dflt W m (cellP M W) (.lk (W + 1) (.mg j)) hs) P
  -- ④ 写一格 `cellP`（正好写到 `hs` 上）
  have s4 : (setupTM M dflt W m).run (cellP M W).length
      (Cf (Sum.inl (.wr (cellP M W) (.lk (W + 1) (.mg j)))) (P ++ [hs]) hz
        (List.replicate (W - 1) hz ++ [hs]))
      = Cf (Sum.inl (.lk (W + 1) (.mg j))) ((P ++ [hs]) ++ cellP M W) hs [] := by
    have h := wr_run M dflt W m (.lk (W + 1) (.mg j)) (by simp) (cellP M W)
      (List.replicate (W - 1) hz) hne hs []
      (by rw [List.length_replicate, hcell]; omega) (P ++ [hs]) hz
    simpa only [List.append_nil] using h
  -- ⑤ 左行 `W+1` 回内墙
  have s5 : (setupTM M dflt W m).run ((W + 1) + 1)
      (Cf (Sum.inl (.lk (W + 1) (.mg j))) ((P ++ [hs]) ++ cellP M W) hs [])
      = Cf (Sum.inl (.mg j)) P hs (cellP M W ++ [hs]) := by
    have h := lk_run_cf M dflt W m (.mg j) (by simp) (W + 1) (by omega)
      (cellP M W).reverse (by rw [List.length_reverse, hcell]; omega) hs P.reverse hs []
    rw [show ((cellP M W).reverse ++ hs :: P.reverse).reverse = (P ++ [hs]) ++ cellP M W from by
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]] at h
    simpa only [List.reverse_reverse, List.reverse_nil, List.nil_append,
      List.singleton_append] using h
  have hT : shiftSteps W ([] : List ΓH) + (2 * W + 5)
      = 1 + ((shiftSteps W ([] : List ΓH) + 1) + (1 + ((cellP M W).length + ((W + 1) + 1)))) := by
    rw [hcell]
    simp only [shiftSteps, List.length_nil]
    ring
  rw [hT, TM.run_add, s1, TM.run_add, s2, TM.run_add, s3, TM.run_add, s4]
  exact s5

/-! ## 3. 空输入的前缀（到「左行回外壁」之前）与步数 -/

/-- 空输入路径前半段的步数（`goL … hmw … home_walk`，不含最后的 `lk`+`fin`）。 -/
def setupNilPrefixSteps (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ) : ℕ :=
  4 * k + 16 +
    ((shiftSteps W ([] : List ΓH) + (2 * W + 5)) +
      ((shiftSteps W (cellP M W) + (2 * W + 5)) +
        (1 + (2 * W + 2 + (1 + (W + (1 + (3 * W + 2))))))))

/-- **空输入的前缀**：从 `init []` 的形态 `Cf goL [] hz []` 出发，`setupNilPrefixSteps` 步后
停在 `lk (2k+4) (fin blank)`、右边是 `格 格 头格 hm`（格区 `3W` 长）。 -/
theorem setupNil_prefix (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) :
    (setupTM M dflt W 0).run (setupNilPrefixSteps M dflt W)
      (Cf (Sum.inl .goL) [] hz [])
      = Cf (Sum.inl (.lk (2 * k + 4) (StCtx.fin M.blank.val))) (preP M) hs
          ((cellP M W ++ (cellP M W ++ headcell W M.blank.val)) ++ [hm]) := by
  have hpre : (preP M).length = 2 * k + 4 := preP_length M
  have hcell : (cellP M W).length = W := cellP_length M hK
  have hhd : (headcell W M.blank.val).length = W :=
    headcellLen (by have := M.blank.isLt; omega)
  have hbl2 : M.blank.val + 2 ≤ W := by have := M.blank.isLt; omega
  have hneP : preP M ≠ [] := by simp [preP]
  have hneC : (cellP M W) ≠ [] := by simp [cellP, cell]
  have hQ : hs ∉ cellP M W := cellP_notMem M W
  have hQC : hs ∉ cellP M W ++ (cellP M W ++ headcell W M.blank.val) := by
    simp only [List.mem_append, not_or]
    exact ⟨hQ, hQ, hs_notMem_headcell W _⟩
  -- ① 向左挪一格
  have s1 : (setupTM M dflt W 0).run 1 (Cf (Sum.inl .goL) [] hz [])
      = Cf (Sum.inl .mkWall) [] hz (hz :: []) :=
    cfLnil M dflt W 0 (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dGoL M dflt W 0 hz)
  -- ② 写内墙
  have s2 : (setupTM M dflt W 0).run 1 (Cf (Sum.inl .mkWall) [] hz (hz :: []))
      = Cf (Sum.inl (.lk (2 * k + 4) (.wr (preP M) (.rk (0 + 1) .mkTrail)))) [] hs
          (hz :: []) :=
    cfS M dflt W 0 (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dMkWall M dflt W 0 hz) []
  -- ③ 左行 `2k+3`（左边全空，补空白）
  have s3 : (setupTM M dflt W 0).run ((2 * k + 3) + 2)
      (Cf (Sum.inl (.lk (2 * k + 4) (.wr (preP M) (.rk 1 .mkTrail)))) [] hs (hz :: []))
      = Cf (Sum.inl (.wr (preP M) (.rk 1 .mkTrail))) [] hz
          (List.replicate (2 * k + 3) hz ++ (hs :: (hz :: []))) :=
    lk_blank M dflt W 0 (.wr (preP M) (.rk 1 .mkTrail)) (by simp) (2 * k + 3) hs (hz :: [])
  -- ④ 写状态段前缀 `preP`
  have s4 : (setupTM M dflt W 0).run (preP M).length
      (Cf (Sum.inl (.wr (preP M) (.rk 1 .mkTrail))) [] hz
        (List.replicate (2 * k + 3) hz ++ (hs :: (hz :: []))))
      = Cf (Sum.inl (.rk 1 .mkTrail)) (preP M) hs (hz :: []) := by
    have h := wr_run M dflt W 0 (.rk 1 .mkTrail) (by simp) (preP M)
      (List.replicate (2 * k + 3) hz) hneP hs (hz :: [])
      (by rw [List.length_replicate, hpre]) [] hz
    simpa only [List.nil_append] using h
  -- ⑤ 右行一格到「尾墙」
  have s5 : (setupTM M dflt W 0).run (1 + 1) (Cf (Sum.inl (.rk 1 .mkTrail)) (preP M) hs (hz :: []))
      = Cf (Sum.inl .mkTrail) (preP M ++ [hs]) hz [] :=
    rk_mid M dflt W 0 .mkTrail (by simp) 1 (by omega) [] (by simp) hz [] (preP M) hs
  -- ⑥ 写尾墙
  have s6 : (setupTM M dflt W 0).run 1 (Cf (Sum.inl .mkTrail) (preP M ++ [hs]) hz [])
      = Cf (Sum.inl (.lk (0 + 1) (.mg 2))) (preP M ++ [hs]) hs [] :=
    cfS M dflt W 0 (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dMkTrail M dflt W 0 hz) _
  -- ⑦ 左行一格回内墙（内墙、尾墙相邻）
  have s7 : (setupTM M dflt W 0).run (1 + 1)
      (Cf (Sum.inl (.lk 1 (.mg 2))) (preP M ++ [hs]) hs [])
      = Cf (Sum.inl (.mg 2)) (preP M) hs [hs] := by
    have h := lk_run_cf M dflt W 0 (.mg 2) (by simp) 1 (by omega)
      ([] : List ΓH) (by simp) hs (preP M).reverse hs []
    rw [show (([] : List ΓH) ++ hs :: (preP M).reverse).reverse = preP M ++ [hs] from by
      simp [List.reverse_cons]] at h
    simpa only [List.reverse_reverse, List.reverse_nil, List.nil_append,
      List.singleton_append] using h
  -- ⑧ 空段 margin：`mg 2 → mg 1`
  have s8 : (setupTM M dflt W 0).run (shiftSteps W ([] : List ΓH) + (2 * W + 5))
      (Cf (Sum.inl (.mg (1 + 1))) (preP M) hs [hs])
      = Cf (Sum.inl (.mg 1)) (preP M) hs (cellP M W ++ [hs]) :=
    margin_nil M dflt W 0 hW hK 1 (preP M)
  -- ⑨ 正常 margin：`mg 1 → mg 0`（被搬段 `cellP`）
  have s9 : (setupTM M dflt W 0).run (shiftSteps W (cellP M W) + (2 * W + 5))
      (Cf (Sum.inl (.mg (0 + 1))) (preP M) hs (cellP M W ++ [hs]))
      = Cf (Sum.inl (.mg 0)) (preP M) hs ((cellP M W ++ cellP M W) ++ [hs]) :=
    margin_one M dflt W 0 hW hK 0 (preP M) (cellP M W) (cellP_notMem M W) hneC
  -- ⑩ 进 `rk`
  have s10 : (setupTM M dflt W 0).run 1
      (Cf (Sum.inl (.mg 0)) (preP M) hs ((cellP M W ++ cellP M W) ++ [hs]))
      = Cf (Sum.inl (.rk (2 * W + 1) (.exH 0))) (preP M) hs
          ((cellP M W ++ cellP M W) ++ [hs]) :=
    cfS M dflt W 0 (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dMgZero M dflt W 0 hs) _
  -- ⑪ 右行 `2W+1` 到「尾墙」上（尾墙当第一个输入格）
  have s11 : (setupTM M dflt W 0).run (2 * W + 2)
      (Cf (Sum.inl (.rk (2 * W + 1) (.exH 0))) (preP M) hs
        ((cellP M W ++ cellP M W) ++ [hs]))
      = Cf (Sum.inl (.exH 0)) (preP M ++ hs :: (cellP M W ++ cellP M W)) hs [] := by
    have h := phaseC M dflt W 0 hW hK (preP M) hs []
    simpa only [List.cons_append, List.append_assoc, List.nil_append] using h
  -- ⑫ `exH 0`：写头格（值取 `blank.val`）
  have s12 : (setupTM M dflt W 0).run 1
      (Cf (Sum.inl (.exH 0)) (preP M ++ hs :: (cellP M W ++ cellP M W)) hs [])
      = Cf (Sum.inl (.wr (headcell W M.blank.val) (.hmw M.blank.val)))
          (preP M ++ hs :: (cellP M W ++ cellP M W)) hs [] :=
    cfS M dflt W 0 (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dExHZero M dflt W 0 hs) _
  -- ⑬ 往空右带写头格
  have s13 : (setupTM M dflt W 0).run (headcell W M.blank.val).length
      (Cf (Sum.inl (.wr (headcell W M.blank.val) (.hmw M.blank.val)))
        (preP M ++ hs :: (cellP M W ++ cellP M W)) hs [])
      = Cf (Sum.inl (.hmw M.blank.val))
          ((preP M ++ hs :: (cellP M W ++ cellP M W)) ++ headcell W M.blank.val) hz [] :=
    wr_run_blank M dflt W 0 (.hmw M.blank.val) (by simp) (headcell W M.blank.val)
      (by simp [headcell]) (preP M ++ hs :: (cellP M W ++ cellP M W)) hs
  -- ⑭ 写哨兵 `hm`
  have s14 : (setupTM M dflt W 0).run 1
      (Cf (Sum.inl (.hmw M.blank.val))
        ((preP M ++ hs :: (cellP M W ++ cellP M W)) ++ headcell W M.blank.val) hz [])
      = Cf (Sum.inl (.home M.blank.val))
          ((preP M ++ hs :: (cellP M W ++ cellP M W)) ++ headcell W M.blank.val) hm [] :=
    cfS M dflt W 0 (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dHmw M dflt W 0 M.blank.val hm) _
  -- ⑮ 左行找内墙
  have s15 : (setupTM M dflt W 0).run
      ((cellP M W ++ (cellP M W ++ headcell W M.blank.val)).length + 2)
      (Cf (Sum.inl (.home M.blank.val))
        ((preP M ++ hs :: (cellP M W ++ cellP M W)) ++ headcell W M.blank.val) hm [])
      = Cf (Sum.inl (.lk (2 * k + 4) (StCtx.fin M.blank.val))) (preP M) hs
          ((cellP M W ++ (cellP M W ++ headcell W M.blank.val)) ++ [hm]) := by
    have h := home_walk M dflt W 0 M.blank.val
      (cellP M W ++ (cellP M W ++ headcell W M.blank.val)) hQC hm (by decide) []
    simpa only [List.cons_append, List.append_assoc] using h
  have htot : setupNilPrefixSteps M dflt W
      = 1 + (1 + ((2 * k + 3) + 2 + ((preP M).length + ((1 + 1) + (1 + ((1 + 1) +
          ((shiftSteps W ([] : List ΓH) + (2 * W + 5)) +
            ((shiftSteps W (cellP M W) + (2 * W + 5)) +
              (1 + ((2 * W + 2) + (1 + ((headcell W M.blank.val).length +
                (1 + (((cellP M W ++ (cellP M W ++ headcell W M.blank.val)).length) + 2)))))))))))))) := by
    simp only [setupNilPrefixSteps, List.length_append, hpre, hcell, hhd]
    ring
  rw [htot, TM.run_add, s1, TM.run_add, s2, TM.run_add, s3, TM.run_add, s4, TM.run_add, s5,
    TM.run_add, s6, TM.run_add, s7, TM.run_add, s8, TM.run_add, s9, TM.run_add, s10,
    TM.run_add, s11, TM.run_add, s12, TM.run_add, s13, TM.run_add, s14]
  exact s15

/-! ## 4. `lk` 相的前 `2k+4` 步（停在 `fin`，还没进右半） -/

/-- `lk (2k+4)` 左行到外壁，停在 `Sum.inl (.fin v₀)`（`phaseF` 的第一段，步数少一步）。 -/
theorem phaseF_lk_fin (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (v₀ : ℕ)
    (S : List ΓH) :
    (setupTM M dflt W m).run ((2 * k + 4) + 1)
      (Cf (Sum.inl (.lk (2 * k + 4) (StCtx.fin v₀))) (preP M) hs S)
      = Cf (Sum.inl (.fin v₀)) [] hs (preCell M ++ (hs :: S)) := by
  have h := lk_run_cf M dflt W m (.fin v₀) (by simp) (2 * k + 4) (by omega)
    (preCell M).reverse (by rw [List.length_reverse, preCell_length]; omega) hs [] hs S
  rw [show ((preCell M).reverse ++ [hs]).reverse = preP M from by
      rw [preP_eq]; simp [List.reverse_append]] at h
  simpa only [List.reverse_reverse, List.reverse_nil] using h

/-! ## 5. 步数闭式 + 主定理 -/

/-- **空输入的整机步数闭式**：前缀 + `lk` 与 `fin` 两段。 -/
def setupStepsNil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ) : ℕ :=
  setupNilPrefixSteps M dflt W + (2 * k + 6)

theorem setupStepsNil_pos (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ) :
    0 < setupStepsNil M dflt W := by
  rw [setupStepsNil]
  have : 0 < setupNilPrefixSteps M dflt W := by
    simp only [setupNilPrefixSteps]; omega
  omega

/-- 「差一步」的配置：`setupStepsNil − 1` 步后停在 `Sum.inl (.fin blank)`、带子已是 `TOut`。 -/
theorem setupTM_run_pre_fin_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) :
    (setupTM M dflt W 0).run (setupStepsNil M dflt W - 1) ((setupTM M dflt W 0).init [])
      = Cf (Sum.inl (.fin M.blank.val)) [] hs (TOut M W M.blank.val []) := by
  have hN : setupStepsNil M dflt W - 1
      = setupNilPrefixSteps M dflt W + ((2 * k + 4) + 1) := by
    rw [setupStepsNil]; omega
  rw [show (setupTM M dflt W 0).init [] = Cf (Sum.inl .goL) [] hz [] from rfl,
    hN, TM.run_add, setupNil_prefix M dflt W hW hK,
    phaseF_lk_fin M dflt W 0 M.blank.val
      ((cellP M W ++ (cellP M W ++ headcell W M.blank.val)) ++ [hm])]
  rw [TOut_eq]
  simp only [cellsOf, List.flatMap_nil, List.nil_append, List.append_assoc]

/-- **摊开机（空输入）主定理**：`m = 0` 时 `setupStepsNil` 步后交棒 `StA`，
带子是 `TOut M W M.blank.val []`（头格值 = `M.blank.val`）。 -/
theorem setupTM_run_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) :
    (setupTM M dflt W 0).run (setupStepsNil M dflt W) ((setupTM M dflt W 0).init [])
      = ⟨Sum.inr (Sum.inl (StR.entry M.start (finOf dflt M.blank.val))), [], hs,
          TOut M W M.blank.val []⟩ := by
  rw [show (setupTM M dflt W 0).init [] = Cf (Sum.inl .goL) [] hz [] from rfl,
    setupStepsNil, TM.run_add, setupNil_prefix M dflt W hW hK,
    phaseF M dflt W 0 M.blank.val
      ((cellP M W ++ (cellP M W ++ headcell W M.blank.val)) ++ [hm])]
  rw [TOut_eq]
  simp only [cellsOf, List.flatMap_nil, List.nil_append, List.append_assoc]
  rfl

/-- **实测对账**：闭式代入 `k = K = 1, W = 5`（见证机 `M1b`、`dflt = 0`）等于
`#eval` 扫出的实际步数 **183**。 -/
theorem setupStepsNil_eq_eval : setupStepsNil M1b (0 : Fin 1) 5 = 183 := by decide

end SetupTM
end PvsNP
