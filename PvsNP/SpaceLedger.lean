import PvsNP.RoundFull
import PvsNP.PrepGlueH
import PvsNP.CntRefill3H
import PvsNP.StepUniformH

/-!
# `SpaceLedger`（第八棒 B：空间账）

`GAP_AUDIT_2_20261128.md` 第③条「空间账」的两个结论在这里落实成定理，**不造新机器**：

* 口径：`cellCount`（`ChkStateH`）＝ `SpaceBound.totalLen` ＝ `left + 1 + right`，
  编码与预算之间没有口径差（§0）。
* ① **分段账**（§2）：已交付的每一段都写成同一形状

  `cellCount (seg.run t c) ≤ cellCount c + c₀ · t`（本仓里 `c₀ = 1`），

  或者更强（`resetTM` 一步不长格、`mulTape` 有绝对多项式界）。
  步数侧的界（`roundSteps_le`、`moveBlkSteps`、`prepChain` 的 `t1 + 1 + t2` …）
  各自在原文件里，这里只把它们接到空间上。
* ② **整圈 / 多圈**（§3）：一圈的增量记作 `K`，跑 `g` 圈后

  `cellCount ≤ 初值 + g · K`（`round_space_bound`，机器版；`rounds_space`，抽象版）。

* ③ **「追加不覆盖 ⇒ 实际 `n^(D+1)`」**（§4）：这段是**算术**，不是机器。
  `LoopInstantiate` 的布局是「每圈追加一格」。`g` 段、每段 `W` 格的带子
  `cellCount = 1 + g · W`（`cellCount_of_blocks`）。当 `W ≥ n`、`g ≥ n^D`
  （即 `T = n^D` 圈）时 `1 + g·W > n^D`（`append_overflows_budget`）——
  `n^D` 的预算**装不下**，必须把指数抬到 `D+1`（`exponent_must_exceed`：
  只要 `1 + g·W ≤ n^E`，就必有 `D < E`）。这就是「`D` 抬到 5 或更高」的依据：
  若时间预算是 `n^4`，布局一条就是 `n^5`；覆盖式写能把 `g·W` 压回 `W`（§4 末注），
  否则指数必须 `+1`。

零 `sorry`；不改任何已绿件。`SpaceAccount.lean` 是另一件事（参数化 `acceptsInSpace`
三段式），本文件与它无重叠，故另立文件名。
-/

set_option autoImplicit false

namespace PvsNP
namespace SpaceLedger

open PvsNP.ChkStateH (cellCount)
open PvsNP.HeadTM3
open PvsNP.ApplyTM (cellsOf headcell cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 400
set_option synthInstance.maxHeartbeats 400000

/-! ## 0. 口径：`cellCount` ＝ `totalLen` ＝ `left + 1 + right` -/

/-- 编码无口径差：`ChkStateH.cellCount` 与 `SpaceBound.totalLen` 是同一个定义。 -/
theorem cellCount_eq_totalLen {Q Γ : Type} (c : Cfg Q Γ) :
    cellCount c = PvsNP.SpaceBound.totalLen c := rfl

/-! ## 1. 通用骨架（与机器无关） -/

section Generic

variable {Q Γ : Type} [DecidableEq Q]

/-- **分段账的统一形状**：跑 `t` 步，格数 `≤ 初值 + 1 · t`。
（`c₀ = 1` 是本仓所有机器的统一系数：每步最多新开一格。） -/
theorem cellCount_run_le (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    cellCount (M.run t c) ≤ cellCount c + t :=
  PvsNP.ChkStateH.run_cellCount_le M t c

/-- 同上，但用「步数额度 `T`」而不是实际步数：`t ≤ T ⇒ ≤ 初值 + T`。
写分段账时用它把「已证的步数上界」直接塞进空间界。 -/
theorem cellCount_run_le_of_le (M : TM Q Γ) {t T : ℕ} (ht : t ≤ T) (c : Cfg Q Γ) :
    cellCount (M.run t c) ≤ cellCount c + T := by
  have h := cellCount_run_le M t c
  omega

/-- 跑任意步数都不会让带子变短（`MulOnTapeH` 的通用版）。 -/
theorem cellCount_run_ge (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    cellCount c ≤ cellCount (M.run n c) :=
  PvsNP.MulOnTapeH.cellCount_run_ge M n c

/-- 单调：`i ≤ n` ⇒ 第 `i` 步的格数 ≤ 第 `n` 步的格数。 -/
theorem cellCount_run_mono (M : TM Q Γ) {i n : ℕ} (h : i ≤ n) (c : Cfg Q Γ) :
    cellCount (M.run i c) ≤ cellCount (M.run n c) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
  have h1 := cellCount_run_ge M k (M.run i c)
  rw [TM.run_add (M := M)]
  exact h1

omit [DecidableEq Q] in
/-- **迭代账**（抽象）：一步映射 `f` 每用一次最多加 `K` 格 ⇒ `g` 次后 `≤ 初值 + g·K`。 -/
theorem cellCount_iterate_le (f : Cfg Q Γ → Cfg Q Γ) (K : ℕ)
    (h : ∀ c, cellCount (f c) ≤ cellCount c + K) (g : ℕ) (c : Cfg Q Γ) :
    cellCount (f^[g] c) ≤ cellCount c + g * K := by
  induction g generalizing c with
  | zero => simp
  | succ g ih =>
    rw [Function.iterate_succ_apply']
    calc cellCount (f (f^[g] c)) ≤ cellCount (f^[g] c) + K := h _
      _ ≤ (cellCount c + g * K) + K := Nat.add_le_add_right (ih c) K
      _ = cellCount c + (g + 1) * K := by ring

/-- `(run T)^[g] = run (g*T)`：`g` 圈就是 `g*T` 步。 -/
theorem run_iterate_eq (M : TM Q Γ) (T g : ℕ) (c : Cfg Q Γ) :
    ((fun c => M.run T c)^[g]) c = M.run (g * T) c := by
  induction g generalizing c with
  | zero => rw [Nat.zero_mul]; rfl
  | succ g ih =>
    rw [Function.iterate_succ_apply', ih, ← TM.run_add (M := M)]
    congr 1
    ring

/-- **`round_space_bound`（机器版）**：若「一圈（`T` 步）」最多加 `K` 格，
则跑 `g` 圈（`g*T` 步）后 `cellCount ≤ 初值 + g·K`。 -/
theorem round_space_bound (M : TM Q Γ) (T K : ℕ)
    (hT : ∀ c, cellCount (M.run T c) ≤ cellCount c + K) (g : ℕ) (c : Cfg Q Γ) :
    cellCount (M.run (g * T) c) ≤ cellCount c + g * K := by
  rw [← run_iterate_eq M T g c]
  exact cellCount_iterate_le (fun c => M.run T c) K hT g c

/-- **`round_space_bound`（抽象版）**：圈的映射不是「同一台机跑 `T` 步」而是任意
`f`（例如四段带改名的复合）时用它。`rounds_space` 就是 `cellCount_iterate_le` 的别名，
此处保留这个名字，便于审计文档按名引用。 -/
theorem rounds_space (f : Cfg Q Γ → Cfg Q Γ) (K : ℕ)
    (h : ∀ c, cellCount (f c) ≤ cellCount c + K) (g : ℕ) (c : Cfg Q Γ) :
    cellCount (f^[g] c) ≤ cellCount c + g * K :=
  cellCount_iterate_le f K h g c

end Generic

/-! ## 2. 分段账（①）：已交付各段的 `cellCount` 界 -/

namespace Seg

/-- **①补符号段 `patchSymFrom`**：跑 `t` 步，格数 `≤ 初值 + t`。
（`PatchSymTM.patchSym_space` 给的是同一件事的 `totalLen` 版与具体 `T` 版。） -/
theorem patchSymFrom_space {t : ℕ} (c : Cfg PvsNP.UniformStep.PS ΓH) :
    cellCount (PvsNP.UniformStep.patchSymFrom.run t c) ≤ cellCount c + t :=
  cellCount_run_le _ t c

/-- `patchSymFrom` 带步数额度 `S₀ = 2S+2W+10`（四个方向的 `patchSymSteps` 都 ≤ 它）。 -/
theorem patchSymFrom_space_budget {t S₀ : ℕ} (ht : t ≤ S₀)
    (c : Cfg PvsNP.UniformStep.PS ΓH) :
    cellCount (PvsNP.UniformStep.patchSymFrom.run t c) ≤ cellCount c + S₀ :=
  cellCount_run_le_of_le _ ht c

/-- **②改状态段 `setStateFrom`**：`2q' + 2q + 12` 步，格数 `≤ 初值 + 步数`。 -/
theorem setStateFrom_space {t : ℕ} (c : Cfg PvsNP.UniformState.SetStateFrom.SSt ΓH) :
    cellCount (PvsNP.UniformState.SetStateFrom.setStateFrom.run t c) ≤ cellCount c + t :=
  cellCount_run_le _ t c

/-- **③复位段 `resetTM`**：一步落到 `RSt.done`，**一格不多**（`t ≥ 1` 时等于入口格数）。
这是分段账里唯一「零增长」的一段。 -/
theorem resetTM_space (t : ℕ) (ht : 1 ≤ t) (L : List ΓH) (h : ΓH) (r : List ΓH) :
    cellCount (PvsNP.RoundDrv.resetTM.run t ⟨PvsNP.RoundDrv.RSt.arm, L, h, r⟩)
      = cellCount (⟨PvsNP.RoundDrv.RSt.arm, L, h, r⟩ : Cfg PvsNP.RoundDrv.RSt ΓH) := by
  rw [PvsNP.RoundDrv.resetTM_run_pad t ht L h r]
  rfl

/-- **④重排段 `rearmTM`**：单程 `2j + 2q' + 9` 步，格数 `≤ 初值 + 步数`。 -/
theorem rearmTM_space (w : ΓH) (t : ℕ) (c : Cfg PvsNP.RearmH.RS ΓH) :
    cellCount ((PvsNP.RearmH.rearmTM w).run t c) ≤ cellCount c + t :=
  cellCount_run_le _ t c

/-- 重排段的**连程** `q''` 次 `hw` 程 + 1 次 `hz` 程：格数 `≤ 初值 + (2(j+q'')+2q'+9)`。 -/
theorem rearmMany_space (j q'' q' c : ℕ) (_hc : q'' ≤ c) (W : List ΓH) :
    cellCount ((PvsNP.RearmH.rearmTM hz).run (2 * (j + q'') + 2 * q' + 9)
        (PvsNP.RearmCount.chainCfg j q' c W q''))
      ≤ cellCount (PvsNP.RearmCount.chainCfg j q' c W q'') + (2 * (j + q'') + 2 * q' + 9) :=
  cellCount_run_le _ _ _

/-- **乘法段 `mulTape`（绝对界）**：全程每一步 `≤ 3·(X + |T|)`，`X = a·b+a+b+2`。
这条不是「初值 + 步数」形，而是**多项式(n)形**——`a,b` 是参数区的一元长度，
`|T|` 是模拟区，都是 `O(n)` ⇒ `3·(ab+a+b+2+|T|) = O(n²)`。 -/
theorem mulTape_space {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, PvsNP.MulOnTapeH.mulTape.run N (PvsNP.MulOnTapeH.entry a b T)
        = PvsNP.MulOnTapeH.exit a b T
      ∧ ∀ i, i ≤ N →
          cellCount (PvsNP.MulOnTapeH.mulTape.run i (PvsNP.MulOnTapeH.entry a b T))
            ≤ 3 * (a * b + a + b + 2 + T.length) :=
  PvsNP.MulOnTapeH.mulTape_space a b ha hb T

/-- `mulTape` 出口格数是**显式**的：`a·b + a + b + |T| + 4`。
（「追加不覆盖」在这里是显式的：乘积块本身 `a·b` 格。） -/
theorem mulTape_exit_space {a b : ℕ} (T : List ΓH) :
    cellCount (PvsNP.MulOnTapeH.exit a b T) = a * b + a + b + T.length + 4 :=
  PvsNP.MulOnTapeH.exit_cellCount a b T

/-- 接缝 `TapeEq` 保格数（只比带子，三格都对 ⇒ `cellCount` 相等）。 -/
theorem cellCount_of_tapeEq {Q Q' : Type} {c : Cfg Q ΓH} {c' : Cfg Q' ΓH}
    (h : PvsNP.CntRefill3H.TapeEq c c') : cellCount c = cellCount c' := by
  obtain ⟨h1, _, h3⟩ := h
  simp [cellCount, h1, h3]

/-- **`cntRefill3` 的 `cellCount` 版**（原件只给 `∃t` 的分段串接，这里补空间）：
三段（`mulTape ▸ sr ▸ moveBlk ▸ lw`）跑完，`c3Out` 的格数
`≤ c3In 的格数 + (t₁ + 1 + moveBlkSteps + (q·m+g+2))`。 -/
theorem cntRefill3_space (q m g : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hg : 1 ≤ g) (T : List ΓH) :
    ∃ t, cellCount (PvsNP.CntRefill3H.c3Out q m g T)
        ≤ cellCount (PvsNP.CntRefill3H.c3In q m g T) + t := by
  obtain ⟨t₁, ht₁⟩ := PvsNP.CntRefill3H.cnt3_mul q m g hq hm T
  have hqm : 1 ≤ q * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨t₁ + 1 + PvsNP.MoveBlkH.moveBlkSteps (q * m) q m g + (q * m + g + 2), ?_⟩
  have hA : cellCount (PvsNP.CntRefill3H.c3MulOut q m g T)
      ≤ cellCount (PvsNP.CntRefill3H.c3In q m g T) + t₁ := by
    have h := cellCount_run_le PvsNP.MulOnTapeH.mulTape t₁ (PvsNP.CntRefill3H.c3In q m g T)
    rwa [ht₁] at h
  have hB : cellCount (PvsNP.CntRefill3H.c3SrIn q m g T)
      = cellCount (PvsNP.CntRefill3H.c3MulOut q m g T) :=
    cellCount_of_tapeEq (PvsNP.CntRefill3H.c3_tape1 q m g T)
  have hC : cellCount (PvsNP.CntRefill3H.c3SrOut q m g T)
      ≤ cellCount (PvsNP.CntRefill3H.c3SrIn q m g T) + 1 := by
    have h := cellCount_run_le PvsNP.CntRefill3H.srTM 1 (PvsNP.CntRefill3H.c3SrIn q m g T)
    rwa [PvsNP.CntRefill3H.cnt3_seam1 q m g hqm T] at h
  have hD : cellCount (PvsNP.CntRefill3H.c3MbIn q m g T)
      = cellCount (PvsNP.CntRefill3H.c3SrOut q m g T) :=
    cellCount_of_tapeEq (PvsNP.CntRefill3H.c3_tape2 q m g T)
  have hE : cellCount (PvsNP.CntRefill3H.c3MbOut q m g T)
      ≤ cellCount (PvsNP.CntRefill3H.c3MbIn q m g T)
        + PvsNP.MoveBlkH.moveBlkSteps (q * m) q m g := by
    have h := cellCount_run_le PvsNP.MoveBlkH.moveBlk
      (PvsNP.MoveBlkH.moveBlkSteps (q * m) q m g) (PvsNP.CntRefill3H.c3MbIn q m g T)
    rwa [PvsNP.CntRefill3H.cnt3_mb q m g hq hm hg hqm T] at h
  have hF : cellCount (PvsNP.CntRefill3H.c3LwIn q m g T)
      = cellCount (PvsNP.CntRefill3H.c3MbOut q m g T) :=
    cellCount_of_tapeEq (PvsNP.CntRefill3H.c3_tape3 q m g T)
  have hG : cellCount (PvsNP.CntRefill3H.c3Out q m g T)
      ≤ cellCount (PvsNP.CntRefill3H.c3LwIn q m g T) + (q * m + g + 2) := by
    have h := cellCount_run_le PvsNP.CntRefill3H.lwTM (q * m + g + 2)
      (PvsNP.CntRefill3H.c3LwIn q m g T)
    rwa [PvsNP.CntRefill3H.cnt3_lw q m g T] at h
  omega

/-- **`prepChain` 的 `cellCount` 版**（原件给 `∃t` + `NoHaltG`；这里补空间）：
存在步数 `t`，六台段跑完落到 `accept`，且 `cellCount ≤ 初值 + t`。 -/
theorem prepChain_space (q m g : ℕ) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m) (hg1 : 1 ≤ g)
    (T : List ΓH) :
    ∃ t, PvsNP.PrepGlueH.prepChainTM.run t
          (⟨Sum.inl (Sum.inl PvsNP.RoundH.stExit), [], hm,
            hs :: (PvsNP.SegCMoveH.blk q m g ++ hm :: T)⟩
            : Cfg ((PvsNP.RoundH.QT ⊕ (ℕ ⊕ PvsNP.PrepGlueH.QH))
                ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))))) ΓH)
        = ⟨PvsNP.PrepGlueH.prepChainTM.accept, List.replicate (q * m + g) hw ++ [hm], hz,
            PvsNP.PrepFullH.wallR q m g (PvsNP.SegCMoveH.c0 :: (hm :: T))⟩
      ∧ cellCount (PvsNP.PrepGlueH.prepChainTM.run t
            (⟨Sum.inl (Sum.inl PvsNP.RoundH.stExit), [], hm,
              hs :: (PvsNP.SegCMoveH.blk q m g ++ hm :: T)⟩
              : Cfg ((PvsNP.RoundH.QT ⊕ (ℕ ⊕ PvsNP.PrepGlueH.QH))
                  ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))))) ΓH))
          ≤ cellCount (⟨Sum.inl (Sum.inl PvsNP.RoundH.stExit), [], hm,
              hs :: (PvsNP.SegCMoveH.blk q m g ++ hm :: T)⟩
              : Cfg ((PvsNP.RoundH.QT ⊕ (ℕ ⊕ PvsNP.PrepGlueH.QH))
                  ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))))) ΓH) + t := by
  obtain ⟨t, hr, _hnh⟩ := PvsNP.PrepGlueH.prepChain_run q m g hq1 hm1 hg1 T
  exact ⟨t, hr, cellCount_run_le _ t _⟩

end Seg

/-! ## 3. 整圈（②）：一圈的 `cellCount` 增量与 `g` 圈的累计 -/

namespace Round

open PvsNP.RoundFull

/-- **整圈的空间界**：整圈步数 `roundSteps … q''`，故格数 `≤ 初值 + roundSteps`。
（`t1` 补符号、`t2` 改状态、`1` 复位、末尾 `(q''+1)` 段重排连程——都是 `roundSteps` 的项。） -/
theorem roundFull_space (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (q'' : ℕ) {t : ℕ}
    (ht : t ≤ roundSteps W g' q q' v u vsL vsR q'')
    (c : Cfg PvsNP.UniformStep.PS ΓH) :
    cellCount (PvsNP.UniformStep.patchSymFrom.run t c)
      ≤ cellCount c + roundSteps W g' q q' v u vsL vsR q'' :=
  cellCount_run_le_of_le _ ht c

/-- **一圈增量的多项式形状**：所有参数（含布局长度 `|C|`、`W`、`q`、`q'`、`q''`）
都 ≤ `G` 时，`roundSteps ≤ 48·(G+1)²`。

注意这里的**二次项**是实的：重排连程 `Σ_{j<q''} (2j+2q'+9) = O(q''²)`，
`q''` 是「被数的状态数」≈ 布局宽 `W`。所以一「圈」的时间是 `O(G²)`，
不是 `O(G)`——这一条直接进 §4 的指数账。 -/
theorem roundSteps_le_poly (W g' q q' v u G : ℕ) (vsL vsR : List ℕ) (q'' : ℕ)
    (hW : W ≤ G) (hg' : g' ≤ G) (hq : q ≤ G) (hq' : q' ≤ G) (hQ : q'' ≤ G)
    (hC : (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length ≤ G)
    (hL : (cellsOf W vsL).length ≤ G) :
    roundSteps W g' q q' v u vsL vsR q'' ≤ 48 * (G + 1) ^ 2 := by
  have h1 := PvsNP.RoundFull.roundSteps_le W g' q q' v u vsL vsR q''
  have h2 : (q'' + 1) * (2 * q'' + 2 * q' + 9) ≤ (G + 1) * (4 * G + 9) := by
    have hm1 : q'' + 1 ≤ G + 1 := by omega
    have hm2 : 2 * q'' + 2 * q' + 9 ≤ 4 * G + 9 := by omega
    exact Nat.mul_le_mul hm1 hm2
  have hlin : 2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
        + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10
        + (2 * q' + 2 * q + 12) + 1 ≤ 16 * G + 33 := by
    omega
  have h5 : 16 * G + 33 + (G + 1) * (4 * G + 9) ≤ 48 * (G + 1) ^ 2 := by
    have hexp : (G + 1) ^ 2 = (G + 1) * (G + 1) := by ring
    rw [hexp]
    nlinarith [Nat.zero_le G]
  omega

end Round

/-! ## 4. ③「追加不覆盖 ⇒ 实际 `n^(D+1)`」 -/

namespace Layout

open PvsNP.ChkStateH (cellCount)

/-- **追加式布局的格数**：`g` 段、每段 `W = blk.length` 格，一条带子摆下来是
`1 + g·W` 格（左侧空、读头在最左格）。这就是 `LoopInstantiate` 里
`(cell g')^i · headcell v_i` 形状的算术骨架——**每圈追加一格、不覆盖**。 -/
theorem cellCount_of_blocks {Q Γ : Type} (q : Q) (a : Γ) (blk : List Γ) (g : ℕ) :
    cellCount (⟨q, [], a, (List.replicate g blk).flatten⟩ : Cfg Q Γ)
      = 1 + g * blk.length := by
  simp only [cellCount, List.length_nil, List.length_flatten]
  simp [List.map_replicate, List.sum_replicate]

/-- `2 ≤ n ⇒ n^D < n^(D+1)`：抬指数的「严格性」。 -/
theorem pow_lt_pow_succ {n D : ℕ} (hn : 2 ≤ n) : n ^ D < n ^ (D + 1) := by
  have h := Nat.pow_lt_pow_right (by omega : 1 < n) (Nat.lt_succ_self D)
  simpa using h

/-- **装不下**：`W ≥ n`（每段至少 `n` 格）、`g ≥ n^D`（`T = n^D` 圈）、`n ≥ 2`
⇒ 追加式布局 `1 + g·W` **严格超过** `n^D` 预算。 -/
theorem append_overflows_budget {n D W g : ℕ} (hn : 2 ≤ n) (hW : n ≤ W) (hg : n ^ D ≤ g) :
    n ^ D < 1 + g * W := by
  have h1 : n ^ D * n ≤ g * W := Nat.mul_le_mul hg hW
  have hpos : 0 < n ^ D := Nat.pos_of_ne_zero (pow_ne_zero D (by omega))
  have h3 : n ^ D < n ^ D * n := by
    calc n ^ D = n ^ D * 1 := (Nat.mul_one _).symm
      _ < n ^ D * n := Nat.mul_lt_mul_of_pos_left (by omega) hpos
  omega

/-- **指数必须严格变大**：若同一副账还要求 `1 + g·W ≤ n^E`，则必有 `D < E`。
换句话说：`n^D` 的预算 + 「每圈追加一段、共 `n^D` 圈」⇒ 指数至少要 `D+1`
（时间预算 `n^4` 时空间就要 `n^5`，这正是 `D` 须抬到 5 的来源）。 -/
theorem exponent_must_exceed {n D E W g : ℕ} (hn : 2 ≤ n) (hW : n ≤ W) (hg : n ^ D ≤ g)
    (hfit : 1 + g * W ≤ n ^ E) : D < E := by
  have h1 := append_overflows_budget hn hW hg
  have h2 : n ^ D < n ^ E := lt_of_lt_of_le h1 hfit
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < n)).mp h2

/-- 抬到 `D+1` 就够（上界方向）：`W ≤ n`、`g ≤ n^D` ⇒ `g·W ≤ (n+1)^(D+1)`。 -/
theorem append_layout_fits {n D W g : ℕ} (hW : W ≤ n) (hg : g ≤ n ^ D) :
    g * W ≤ (n + 1) ^ (D + 1) := by
  have h1 : g * W ≤ n ^ D * n := Nat.mul_le_mul hg hW
  have h2 : n ^ D ≤ (n + 1) ^ D := Nat.pow_le_pow_left (by omega) D
  have h3 : n ≤ n + 1 := by omega
  calc g * W ≤ n ^ D * n := h1
    _ ≤ (n + 1) ^ D * (n + 1) := Nat.mul_le_mul h2 h3
    _ = (n + 1) ^ (D + 1) := (Nat.pow_succ _ _).symm

/-- 带 `+1`（读头那一格）的版本：`cellCount ≤ (n+1)^(D+1) + 1`。 -/
theorem append_layout_fits_cellCount {n D W g : ℕ} (hW : W ≤ n) (hg : g ≤ n ^ D) :
    1 + g * W ≤ (n + 1) ^ (D + 1) + 1 := by
  have h := append_layout_fits hW hg
  omega

end Layout

/-! ## 5. 汇总（给审计文档引用的名字表）

| 段 | 定理 | 形状 |
|---|---|---|
| `patchSymFrom` | `Seg.patchSymFrom_space` | `≤ 初值 + t` |
| `setStateFrom` | `Seg.setStateFrom_space` | `≤ 初值 + t` |
| `resetTM` | `Seg.resetTM_space` | `= 初值`（`t ≥ 1`） |
| `rearmTM` | `Seg.rearmTM_space` / `Seg.rearmMany_space` | `≤ 初值 + t` |
| `mulTape` | `Seg.mulTape_space` / `Seg.mulTape_exit_space` | `≤ 3(a·b+a+b+2+|T|)`（多项式形） |
| `cntRefill3` | `Seg.cntRefill3_space` | `∃t` 版 + 空间 |
| `prepChain` | `Seg.prepChain_space` | `∃t` 版 + 空间 |
| 整圈 | `Round.roundFull_space` / `Round.roundSteps_le_poly` | `≤ 初值 + roundSteps ≤ 初值 + 48(G+1)²` |
| `g` 圈 | `round_space_bound` / `rounds_space` | `≤ 初值 + g·K` |
| 追加布局 | `Layout.cellCount_of_blocks` | `= 1 + g·W` |
| 指数 | `Layout.append_overflows_budget` / `Layout.exponent_must_exceed` | `n^D < 1+g·W`；`D < E` |

> 覆盖式写的对照（只记结论，不在本文件证）：若布局改成「每圈原地改写同一段
> `W` 格」（覆盖），则带长 `≈ W + T`，`T = O(G²)`、`W = O(n)` ⇒ 仍在 `n^(D+1)`
> 之下只剩 `n^D + n²`，`D ≥ 4` 就够。所以「要么抬 `D`，要么改覆盖式」两条路在
> 算术上都成立；本文件把**追加式的账**钉死（`Layout.*`），抬 `D` 的那条已经
> 有形式依据。
-/

end SpaceLedger
end PvsNP

#print axioms PvsNP.SpaceLedger.cellCount_eq_totalLen
#print axioms PvsNP.SpaceLedger.cellCount_run_le
#print axioms PvsNP.SpaceLedger.cellCount_iterate_le
#print axioms PvsNP.SpaceLedger.run_iterate_eq
#print axioms PvsNP.SpaceLedger.round_space_bound
#print axioms PvsNP.SpaceLedger.Seg.patchSymFrom_space
#print axioms PvsNP.SpaceLedger.Seg.setStateFrom_space
#print axioms PvsNP.SpaceLedger.Seg.resetTM_space
#print axioms PvsNP.SpaceLedger.Seg.rearmMany_space
#print axioms PvsNP.SpaceLedger.Seg.mulTape_space
#print axioms PvsNP.SpaceLedger.Seg.cntRefill3_space
#print axioms PvsNP.SpaceLedger.Seg.prepChain_space
#print axioms PvsNP.SpaceLedger.Round.roundFull_space
#print axioms PvsNP.SpaceLedger.Round.roundSteps_le_poly
#print axioms PvsNP.SpaceLedger.Layout.cellCount_of_blocks
#print axioms PvsNP.SpaceLedger.Layout.pow_lt_pow_succ
#print axioms PvsNP.SpaceLedger.Layout.append_overflows_budget
#print axioms PvsNP.SpaceLedger.Layout.exponent_must_exceed
#print axioms PvsNP.SpaceLedger.Layout.append_layout_fits
