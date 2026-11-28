import PvsNP.StepHTM
import PvsNP.Seq
import PvsNP.RunSafe

/-!
# P6 `StepHSafe`：四件「中途不停机」引理 + `stepHTM` 单机全参数版

P5 的 `StepH.stepH_run` 是「分段 `run` 串接」口径：`cbTM.run (… ) (read3.run (skipMul.run …))`。
真正的单机 `stepHTM.run` 需要每台被串机器在**跑完之前不进停机态**（否则 `TM.seq` 会把
停机格局当成交接点，或者在停机格局上原地冻结）。仓库里只有 `applyTM` / `setStateTM` 有
这套 safe 收尾的引理；本文件补上 `skipMul` / `read3` / `s1cTail` / `cbTM` 四台。

## 手法（照抄 S7a/S7b：只证「停机前一步」）

`TM.not_halted_run_le`：`run k` 没停机 ⇒ 所有 `i ≤ k` 都没停机。所以每台机只需要
**一个**事实：`run (t-1)` 的状态不是停机态。四台机各给一条（都是「轨迹切片」，
不是想当然的步进不变式）：

* `skipMul`：跳项循环里状态是 `2·剩余段数`，最后一段的 `z` 把 `2` 打成 `0` ⇒ 终点前是 `2`；
* `read3`：三块里最后一块的 `hw` 跑完时状态还是 `2`，`z` 那一步才进 `3`；
* `s1cTail`：`g` 个 `hw` 期间状态一直是 `3`，`z` 那一步才进 `4`；
* `cbTM`：左行撞 `hs` 的最后一步才进 `2`，之前状态一直是 `1`。

## 交付

1. `skipMul_noHalt` / `read3_noHalt` / `s1cTail_noHalt` / `cbTM_noHalt`（`∀ i < t`）；
2. `stepHTM_run`：**单机** `(stepHTM q' W g' right).run (stepHSteps … + 4)` 的逐字出口
   （中间三层 `TM.seq` 的交接步 `+1` 各一处，共 `+4`；不走「分段串接」）；
3. `stepHTM_demo`：P5 的 105 步实例用新定理复验。

零 sorry、零 admit；不改任何已绿文件。
-/

set_option autoImplicit false

namespace PvsNP
namespace StepHSafe

open PvsNP.HeadTM3
open PvsNP.ApplyTM (stepOf mvLeft mvRight)
open PvsNP.SkipDyn (hctr hctr_ne_hw hctr_ne_hz)

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

/-! ## 1. 通用件：连续扫 `hw` / 连续左行撞墙 -/

/-- `move` 右移后的 `cfH` 形态：写 `X`、右移，新读头是后一格（`hw^u` 非空时是 `hw`）。 -/
theorem moveRight_cfH (M : TM ℕ ΓH) (q : ℕ) (L : List ΓH) (X : ΓH) (u : ℕ) (t : List ΓH) :
    M.move q L X (List.replicate u hw ++ hz :: t) Dir.right
      = cfH q (X :: L) (List.replicate u hw ++ hz :: t) := by
  cases u with
  | zero => rw [show List.replicate 0 hw = ([] : List ΓH) from rfl]; rfl
  | succ u' => rw [List.replicate_succ]; rfl

/-- **连续扫 `hw`（`cfH` 形态）**：`M.δ q hw = (q, X, right)` 且 `q` 不停机 ⇒
右带 `hw^v z :: t` 的前 `j` 格全被改写成 `X`、状态一直是 `q`（`j ≤ v`）。 -/
theorem scanHW_state (M : TM ℕ ΓH) (q : ℕ) (X : ΓH)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject)
    (hδ : M.δ q hw = (q, X, Dir.right)) :
    ∀ (j v : ℕ), j ≤ v → ∀ (L t : List ΓH),
      M.run j (cfH q L (List.replicate v hw ++ hz :: t))
        = cfH q (List.replicate j X ++ L) (List.replicate (v - j) hw ++ hz :: t) := by
  intro j
  induction j with
  | zero =>
    intro v _ L t
    rfl
  | succ j ih =>
    intro v hv L t
    have hjv : j ≤ v := by omega
    obtain ⟨k, hk⟩ : ∃ k, v - j = k + 1 := ⟨v - j - 1, by omega⟩
    rw [show j + 1 = j + 1 from rfl, TM.run_add (M := M) j 1, ih v hjv L t,
      show List.replicate (v - j) hw ++ hz :: t
          = hw :: (List.replicate k hw ++ hz :: t) from by
        rw [hk, List.replicate_succ]; rfl]
    rw [cfH_cons]
    rw [stepOf M q q hw X Dir.right hacc hrej hδ (List.replicate j X ++ L)
      (List.replicate k hw ++ hz :: t), moveRight_cfH]
    rw [show X :: (List.replicate j X ++ L) = List.replicate (j + 1) X ++ L from by
      rw [List.replicate_succ]; rfl]
    rw [show k = v - (j + 1) from by omega]

/-- **连续左行撞 `σ`**：`M.δ q g = (q, g, left)`（`g ≠ σ`）⇒ 左带 `D ++ σ :: L`
的前 `|D|` 格全部走过后状态一直是 `q`（`σ ∉ D`、读头 `x ≠ σ`）。 -/
theorem run_left_state {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ : ΓH) (q : Q)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject)
    (hstep : ∀ g, g ≠ σ → M.δ q g = (q, g, Dir.left)) :
    ∀ (D : List ΓH), σ ∉ D → ∀ (x : ΓH), x ≠ σ → ∀ (L t : List ΓH),
      (M.run (D.length + 1) ⟨q, D ++ (σ :: L), x, t⟩).state = q := by
  intro D
  induction D with
  | nil =>
    intro _ x hx L t
    rw [show ([].length + 1) = 1 from rfl,
      show ([] : List ΓH) ++ σ :: L = σ :: L from rfl,
      stepOf M q q x x Dir.left hacc hrej (hstep x hx) (σ :: L) t, mvLeft]
  | cons b D' ih =>
    intro hD x hx L t
    have hb : b ≠ σ := fun h => hD (by simp [h])
    have hD' : σ ∉ D' := fun h => hD (by simp [h])
    rw [show (b :: D').length + 1 = 1 + (D'.length + 1) from by
        simp only [List.length_cons]; omega,
      TM.run_add (M := M) 1 (D'.length + 1),
      show b :: D' ++ σ :: L = b :: (D' ++ (σ :: L)) from rfl,
      stepOf M q q x x Dir.left hacc hrej (hstep x hx) (b :: (D' ++ (σ :: L))) t,
      mvLeft]
    exact ih hD' b hb L (x :: t)

/-! ## 2. `skipMul`：跳项循环走到最后一格之前不停机 -/

/-- **跳项循环（带偏移计数版）**：从「还剩 `c + |pre|` 段」起跳 `pre` 全部，
落点状态 `2c`、跳过的前缀原样留在左带（倒序）。`c = 0` 即 `SkipMul.run_gen`。 -/
theorem run_gen_at : ∀ (pre : List ℕ) (c : ℕ) (L rest : List ΓH),
    PvsNP.SkipMul.skipMulTM.run (PvsNP.SkipTM.skipSteps pre)
      (cfH (2 * (c + pre.length)) L (PvsNP.SkipMul.segsH pre ++ rest))
      = cfH (2 * c) ((PvsNP.SkipMul.segsH pre).reverse ++ L) rest
  | [], c, L, rest => by
    rw [PvsNP.SkipTM.skipSteps, List.sum_nil, List.length_nil, Nat.add_zero]
    show cfH (2 * (c + 0)) L (PvsNP.SkipMul.segsH [] ++ rest)
      = cfH (2 * c) ((PvsNP.SkipMul.segsH []).reverse ++ L) rest
    rfl
  | v :: vs, c, L, rest => by
    have hk : 0 < c + (v :: vs).length := by
      simp only [List.length_cons]; omega
    have h1 : PvsNP.SkipMul.skipMulTM.run (v + 1)
        (cfH (2 * (c + (v :: vs).length)) L (PvsNP.SkipMul.segsH (v :: vs) ++ rest))
        = cfH (2 * (c + vs.length)) (hz :: (List.replicate v hw ++ L))
            (PvsNP.SkipMul.segsH vs ++ rest) := by
      have hsk := PvsNP.SkipMul.skipOne (c + (v :: vs).length) hk v L
        (PvsNP.SkipMul.segsH vs ++ rest)
      rw [show c + (v :: vs).length - 1 = c + vs.length from by
        simp only [List.length_cons]; omega] at hsk
      simpa [PvsNP.SkipMul.segsH_cons, List.append_assoc] using hsk
    rw [PvsNP.SkipTM.skipSteps_cons,
      TM.run_add (M := PvsNP.SkipMul.skipMulTM) (v + 1),
      h1, run_gen_at vs c (hz :: (List.replicate v hw ++ L)) rest,
      PvsNP.SkipMul.segsH_rev_cons]

/-- **`skipMul` 停机前一步**：`pre = vs ++ [v]` 时，终点前一步状态是 `2`
（还剩最后一段没跳完，状态 `2·1`）。 -/
theorem skipMul_prev_state (vs : List ℕ) (v : ℕ) (L rest : List ΓH) :
    (PvsNP.SkipMul.skipMulTM.run (PvsNP.SkipTM.skipSteps (vs ++ [v]) - 1)
      (cfH (2 * (vs ++ [v]).length) L (PvsNP.SkipMul.segsH (vs ++ [v]) ++ rest))).state
      = 2 := by
  have hS : PvsNP.SkipTM.skipSteps (vs ++ [v])
      = PvsNP.SkipTM.skipSteps vs + (v + 1) := by
    simp only [PvsNP.SkipTM.skipSteps, List.sum_append, List.length_append, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil]
    omega
  have hlen : (vs ++ [v]).length = vs.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hS, show PvsNP.SkipTM.skipSteps vs + (v + 1) - 1
      = PvsNP.SkipTM.skipSteps vs + v from by omega, hlen,
    show 2 * (vs.length + 1) = 2 * (1 + vs.length) from by omega,
    PvsNP.SkipMul.segsH_append,
    show PvsNP.SkipMul.segsH [v] = List.replicate v hw ++ [hz] from by
      rw [PvsNP.SkipMul.segsH_cons, PvsNP.SkipMul.segsH_nil],
    show (PvsNP.SkipMul.segsH vs ++ (List.replicate v hw ++ [hz])) ++ rest
      = PvsNP.SkipMul.segsH vs ++ (List.replicate v hw ++ ([hz] ++ rest)) from by
      rw [List.append_assoc, List.append_assoc],
    TM.run_add (M := PvsNP.SkipMul.skipMulTM) (PvsNP.SkipTM.skipSteps vs),
    run_gen_at vs 1 L (List.replicate v hw ++ ([hz] ++ rest)),
    show List.replicate v hw ++ ([hz] ++ rest)
      = List.replicate v hw ++ hz :: rest from by rw [List.singleton_append],
    scanHW_state PvsNP.SkipMul.skipMulTM 2 hw (by decide) (by decide)
      (PvsNP.SkipMul.dB_hw 1 (by omega)) v v (by omega) ((PvsNP.SkipMul.segsH vs).reverse ++ L)
      rest]
  rw [show v - v = 0 from by omega, List.replicate_zero, List.nil_append]
  rfl

/-- **`skipMul` 全程不停机**（`∀ i < t`）：用到 `TM.not_halted_run_le`。 -/
theorem skipMul_noHalt (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (a b c sg : ℕ) (c0 : ΓH) (C : List ΓH)
    (L1 : List ΓH) (hd : ΓH) (rest : List ΓH) :
    ∀ i < PvsNP.SkipMul.cntSteps q m g
        + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))),
      (PvsNP.SkipMul.skipMulTM.run i
        ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: L1), hz,
          PvsNP.SkipMul.segsH (pre ++ [a, b, c])
            ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩).state ≠ 0 := by
  have hpre' : pre ≠ [] := by
    rintro rfl
    rw [List.length_nil] at hpre
    omega
  obtain ⟨vs, v, hv⟩ : ∃ vs v, pre = vs ++ [v] := by
    rcases List.eq_nil_or_concat pre with h | ⟨l, a, h⟩
    · exact absurd h hpre'
    · rw [List.concat_eq_append] at h
      exact ⟨l, a, h⟩
  have htake : pre.take (3 * (q * m + g)) = pre := by
    rw [hpre, List.take_length]
  have hSpos : 1 ≤ PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) := by
    rw [htake, hv]
    simp only [PvsNP.SkipTM.skipSteps, List.sum_append, List.length_append, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil]
    omega
  have hT : PvsNP.SkipMul.cntSteps q m g
      + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1
      = ((PvsNP.SkipMul.cntRev q m g).length + 1)
        + (1 + (((PvsNP.SkipMul.cntRev q m g).length + 1)
          + (PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1))) := by
    have hsub : PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1 + 1
        = PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) :=
      Nat.sub_add_cancel hSpos
    simp only [PvsNP.SkipMul.cntSteps]
    omega
  have hprev : ¬ PvsNP.SkipMul.skipMulTM.halted
      (PvsNP.SkipMul.skipMulTM.run
        (PvsNP.SkipMul.cntSteps q m g
          + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1)
        ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: L1), hz,
          PvsNP.SkipMul.segsH (pre ++ [a, b, c])
            ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩) := by
    have hst : (PvsNP.SkipMul.skipMulTM.run
        (PvsNP.SkipMul.cntSteps q m g
          + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1)
        ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: L1), hz,
          PvsNP.SkipMul.segsH (pre ++ [a, b, c])
            ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩).state = 2 := by
      have hCount : PvsNP.SkipMul.skipMulTM.run
          ((PvsNP.SkipMul.cntRev q m g).length + 1)
          ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: L1), hz,
            PvsNP.SkipMul.segsH (pre ++ [a, b, c])
              ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩
          = ⟨2 * (3 * (q * m + g)) + 1, c0 :: C ++ hs :: L1, hctr,
              List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
                ++ (PvsNP.SkipMul.segsH (pre ++ [a, b, c])
                    ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))⟩ :=
        PvsNP.SkipMul.countRun q m g (c0 :: C ++ hs :: L1)
          (PvsNP.SkipMul.segsH (pre ++ [a, b, c])
            ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))
      have hTurn : PvsNP.SkipMul.skipMulTM.run 1
          ⟨2 * (3 * (q * m + g)) + 1, c0 :: C ++ hs :: L1, hctr,
            List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
              ++ (PvsNP.SkipMul.segsH (pre ++ [a, b, c])
                  ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))⟩
          = ⟨2 * (3 * (q * m + g)), hctr :: c0 :: C ++ hs :: L1, hx,
              List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1 - 1) hx
                ++ (PvsNP.SkipMul.segsH (pre ++ [a, b, c])
                    ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))⟩ :=
        PvsNP.SkipMul.turnRun (3 * (q * m + g))
          ((PvsNP.SkipMul.cntRev q m g).length + 1) (by omega) (by omega)
          (c0 :: C ++ hs :: L1)
          (PvsNP.SkipMul.segsH (pre ++ [a, b, c])
            ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))
      have hSub : (PvsNP.SkipMul.cntRev q m g).length + 1 - 1
          = (PvsNP.SkipMul.cntRev q m g).length := by omega
      have hCross : PvsNP.SkipMul.skipMulTM.run
          ((PvsNP.SkipMul.cntRev q m g).length + 1)
          ⟨2 * (3 * (q * m + g)), hctr :: c0 :: C ++ hs :: L1, hx,
            List.replicate ((PvsNP.SkipMul.cntRev q m g).length) hx
              ++ (PvsNP.SkipMul.segsH (pre ++ [a, b, c])
                  ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))⟩
          = cfH (2 * (3 * (q * m + g)))
              (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
                ++ (hctr :: c0 :: C ++ hs :: L1))
              (PvsNP.SkipMul.segsH (pre ++ [a, b, c])
                ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) :=
        PvsNP.SkipMul.crossGen (3 * (q * m + g)) (by omega)
          ((PvsNP.SkipMul.cntRev q m g).length)
          (hctr :: c0 :: C ++ hs :: L1)
          (PvsNP.SkipMul.segsH (pre ++ [a, b, c])
            ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))
      have hPrev : (PvsNP.SkipMul.skipMulTM.run
          (PvsNP.SkipTM.skipSteps (vs ++ [v]) - 1)
          (cfH (2 * (vs ++ [v]).length)
            (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
              ++ (hctr :: c0 :: C ++ hs :: L1))
            (PvsNP.SkipMul.segsH (vs ++ [v])
              ++ (PvsNP.SkipMul.segsH ([a, b, c])
                  ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))))).state = 2 :=
        skipMul_prev_state vs v
          (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
            ++ (hctr :: c0 :: C ++ hs :: L1))
          (PvsNP.SkipMul.segsH ([a, b, c])
            ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))
      rw [hT,
        TM.run_add (M := PvsNP.SkipMul.skipMulTM),
        TM.run_add (M := PvsNP.SkipMul.skipMulTM),
        hCount, hTurn, hSub,
        TM.run_add (M := PvsNP.SkipMul.skipMulTM)
          ((PvsNP.SkipMul.cntRev q m g).length + 1),
        hCross,
        show PvsNP.SkipMul.segsH (pre ++ [a, b, c])
              ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))
            = PvsNP.SkipMul.segsH pre
              ++ (PvsNP.SkipMul.segsH ([a, b, c])
                  ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) from by
          rw [PvsNP.SkipMul.segsH_append, List.append_assoc],
        show 2 * (3 * (q * m + g)) = 2 * pre.length from by rw [hpre],
        htake, hv, hPrev]
    intro hh
    rcases hh with h | h
    · rw [hst, PvsNP.SkipMul.skipMulTM_accept] at h
      omega
    · rw [hst, PvsNP.SkipMul.skipMulTM_reject] at h
      omega
  intro i hi
  set s := PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) with hs
  have hle : i ≤ PvsNP.SkipMul.cntSteps q m g + s - 1 := Nat.le_sub_one_of_lt hi
  exact fun h => TM.not_halted_run_le PvsNP.SkipMul.skipMulTM hle hprev (Or.inl h)

/-! ## 3. `read3`：三个块扫完之前不停机 -/

/-- **`read3` 全程不停机**：总步数 `(a+1)+(b+1)+(c+1)`，终点前一步还停在第三块里（状态 `2`）。 -/
theorem read3_noHalt (a b c : ℕ) (L rest : List ΓH) :
    ∀ i < (a + 1) + (b + 1) + (c + 1),
      (PvsNP.Read3TM.read3TM.run i
        (cfH 0 L (PvsNP.Read3TM.hwEntry a b c ++ rest))).state ≠ 3 := by
  have hprev : ¬ PvsNP.Read3TM.read3TM.halted
      (PvsNP.Read3TM.read3TM.run ((a + 1) + (b + 1) + (c + 1) - 1)
        (cfH 0 L (PvsNP.Read3TM.hwEntry a b c ++ rest))) := by
    have h1 : PvsNP.Read3TM.read3TM.run (a + 1)
        (cfH 0 L (PvsNP.Read3TM.hwEntry a b c ++ rest))
        = cfH 1 (hz :: (List.replicate a ho ++ L))
            (List.replicate b hw ++ hz :: (List.replicate c hw ++ hz :: rest)) := by
      rw [PvsNP.Read3TM.hwEntry_append]
      exact PvsNP.Read3TM.scanHW 0 (by decide) (by decide) (PvsNP.Read3TM.d0_hw)
        (PvsNP.Read3TM.d0_z) a L
        (List.replicate b hw ++ hz :: (List.replicate c hw ++ hz :: rest))
    have h2 : PvsNP.Read3TM.read3TM.run (b + 1)
        (cfH 1 (hz :: (List.replicate a ho ++ L))
          (List.replicate b hw ++ hz :: (List.replicate c hw ++ hz :: rest)))
        = cfH 2 (hz :: (List.replicate b ho ++ (hz :: (List.replicate a ho ++ L))))
            (List.replicate c hw ++ hz :: rest) := by
      have h := PvsNP.Read3TM.scanHW 1 (by decide) (by decide) (PvsNP.Read3TM.d1_hw)
        (PvsNP.Read3TM.d1_z) b (hz :: (List.replicate a ho ++ L))
        (List.replicate c hw ++ hz :: rest)
      rw [show 1 + 1 = 2 from rfl] at h
      exact h
    have h3 : PvsNP.Read3TM.read3TM.run c
        (cfH 2 (hz :: (List.replicate b ho ++ (hz :: (List.replicate a ho ++ L))))
          (List.replicate c hw ++ hz :: rest))
        = cfH 2 (List.replicate c ho
            ++ (hz :: (List.replicate b ho ++ (hz :: (List.replicate a ho ++ L)))))
            (List.replicate (c - c) hw ++ hz :: rest) :=
      scanHW_state PvsNP.Read3TM.read3TM 2 ho (by decide) (by decide)
        (PvsNP.Read3TM.d2_hw) c c (by omega)
        (hz :: (List.replicate b ho ++ (hz :: (List.replicate a ho ++ L)))) rest
    have hst : (PvsNP.Read3TM.read3TM.run ((a + 1) + (b + 1) + (c + 1) - 1)
        (cfH 0 L (PvsNP.Read3TM.hwEntry a b c ++ rest))).state = 2 := by
      rw [show (a + 1) + (b + 1) + (c + 1) - 1 = (a + 1) + ((b + 1) + c) from by omega,
        TM.run_add (M := PvsNP.Read3TM.read3TM) (a + 1) ((b + 1) + c),
        TM.run_add (M := PvsNP.Read3TM.read3TM) (b + 1) c,
        h1, h2, h3, show c - c = 0 from by omega, List.replicate_zero, List.nil_append]
      rfl
    intro hh
    rcases hh with h | h
    · rw [hst] at h
      exact absurd h (by decide)
    · rw [hst] at h
      exact absurd h (by decide)
  intro i hi
  exact fun h => TM.not_halted_run_le PvsNP.Read3TM.read3TM (Nat.le_sub_one_of_lt hi) hprev
    (Or.inl h)

/-! ## 4. `s1cTail`：读尾巴的 `g` 个 `hw` 期间不停机 -/

/-- **`s1cTail` 全程不停机**：总步数 `g+1`，最后一步才从 `3` 进 `4`。 -/
theorem s1cTail_noHalt (g : ℕ) (L rest : List ΓH) :
    ∀ i < PvsNP.S1cTail.s1cTailSteps g,
      (PvsNP.S1cTail.s1cTailTM.run i
        (cfH 3 L (PvsNP.SkipMul.blk g ++ rest))).state ≠ 4 := by
  have hprev : ¬ PvsNP.S1cTail.s1cTailTM.halted
      (PvsNP.S1cTail.s1cTailTM.run (PvsNP.S1cTail.s1cTailSteps g - 1)
        (cfH 3 L (PvsNP.SkipMul.blk g ++ rest))) := by
    have hst : (PvsNP.S1cTail.s1cTailTM.run (PvsNP.S1cTail.s1cTailSteps g - 1)
        (cfH 3 L (PvsNP.SkipMul.blk g ++ rest))).state = 3 := by
      rw [PvsNP.S1cTail.s1cTailSteps_eq,
        show g + 1 - 1 = g from by omega,
        show PvsNP.SkipMul.blk g ++ rest = List.replicate g hw ++ hz :: rest from by
          simp [PvsNP.SkipMul.blk],
        scanHW_state PvsNP.S1cTail.s1cTailTM 3 ho (by decide) (by decide)
          (PvsNP.S1cTail.d3_hw) g g (by omega) L rest,
        show g - g = 0 from by omega, List.replicate_zero, List.nil_append]
      rfl
    intro hh
    rcases hh with h | h
    · rw [hst] at h
      exact absurd h (by decide)
    · rw [hst] at h
      exact absurd h (by decide)
  intro i hi
  exact fun h => TM.not_halted_run_le PvsNP.S1cTail.s1cTailTM (Nat.le_sub_one_of_lt hi) hprev
    (Or.inl h)

/-! ## 5. `cbTM`：左行撞 `hs` 之前不停机 -/

/-- **`cbTM` 全程不停机**：总步数 `|A|+|C|+4`，最后一步才撞 `hs` 进 `2`。 -/
theorem cbTM_noHalt (A : List ΓH) (hA : hm ∉ A) (a : ΓH) (ha : a ≠ hm)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C) (L1 t : List ΓH) :
    ∀ i < A.length + C.length + 4,
      (PvsNP.CarryBack.cbTM.run i
        ⟨0, A ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩).state ≠ 2 := by
  have hprev : ¬ PvsNP.CarryBack.cbTM.halted
      (PvsNP.CarryBack.cbTM.run (A.length + C.length + 4 - 1)
        ⟨0, A ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩) := by
    have hst : (PvsNP.CarryBack.cbTM.run (A.length + C.length + 4 - 1)
        ⟨0, A ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩).state = 1 := by
      rw [show A.length + C.length + 4 - 1
          = (A.length + 1) + (1 + (C.length + 1)) from by omega,
        TM.run_add (M := PvsNP.CarryBack.cbTM) (A.length + 1) (1 + (C.length + 1)),
        TM.run_add (M := PvsNP.CarryBack.cbTM) 1 (C.length + 1),
        PvsNP.CarryBack.walkGen A hA a ha (c0 :: (C ++ (hs :: L1))) t,
        PvsNP.CarryBack.st0_wall c0 (C ++ (hs :: L1)) (A.reverse ++ (a :: t)),
        run_left_state PvsNP.CarryBack.cbTM hs 1 (by decide) (by decide)
          (fun g hg => PvsNP.CarryBack.d1_other g hg) C hC c0 hc0 L1
          (hm :: (A.reverse ++ (a :: t)))]
    intro hh
    rcases hh with h | h
    · rw [hst] at h
      exact absurd h (by decide)
    · rw [hst] at h
      exact absurd h (by decide)
  intro i hi
  exact fun h => TM.not_halted_run_le PvsNP.CarryBack.cbTM (Nat.le_sub_one_of_lt hi) hprev
    (Or.inl h)


/-! ## 6. 通用件：`M ▸ N` 在「`M` 跑到接受 + `N` 没停」时全程不停机 -/

/-- **`TM.seq` 的全程不停机**：`M` 用 `t` 步到接受态（之前一步没停），交接一步进 `N.start`，
`N` 在自己的 `s` 步里没停 ⇒ 复合机器在 `t + 1 + s` 步之内一步都没停。
（`inl` 半边永远不停机：`seq_not_halted_inl`。） -/
theorem seq_noHalt {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Γ]
    (M : TM Q₁ Γ) (N : TM Q₂ Γ) (hbl : M.blank = N.blank)
    {c c' : Cfg Q₁ Γ} {t s : ℕ} (hrun : M.run t c = c')
    (hacc : c'.state = M.accept) (hM : ∀ i < t, ¬ M.halted (M.run i c))
    (hstart : N.start ≠ N.accept ∧ N.start ≠ N.reject)
    (hN : ∀ i < s, ¬ N.halted (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩)) :
    ∀ i < t + 1 + s,
      ¬ (M.seq N).halted ((M.seq N).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩) := by
  have hM' : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject :=
    fun i hi => ⟨fun h => hM i hi (Or.inl h), fun h => hM i hi (Or.inr h)⟩
  have hN' : ∀ i < s,
      (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.accept
        ∧ (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.reject :=
    fun i hi => ⟨fun h => hN i hi (Or.inl h), fun h => hN i hi (Or.inr h)⟩
  have hmid : (M.seq N).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr N.start, c'.left, c'.head, c'.right⟩ := by
    rw [TM.run_succ (M := M.seq N) t,
      TM.seq_run_inl_from (M := M) (N := N) c t hM', hrun, hacc]
    exact TM.seq_step_accept M N c'.left c'.head c'.right
  intro i hi
  rcases lt_or_ge i (t + 1) with hi1 | hi1
  · have hr := TM.seq_run_inl_from (M := M) (N := N) c i (fun j hj => hM' j (by omega))
    rw [hr]
    exact TM.seq_not_halted_inl M N _ _ _ _
  · obtain ⟨k, rfl⟩ : ∃ k, i = t + 1 + k := ⟨i - (t + 1), by omega⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [hmid]
      rintro (h | h)
      · exact hstart.1 (Sum.inr.inj h)
      · exact hstart.2 (Sum.inr.inj h)
    · have hks : k < s := by omega
      rw [TM.run_add (M := M.seq N) (t + 1) k, hmid]
      have hr := TM.seq_run_inr (M := M) (N := N) hbl _ _ _ k
        (fun j hj => hN' j (by omega))
      rw [hr]
      rintro (h | h)
      · exact (hN' k hks).1 (Sum.inr.inj h)
      · exact (hN' k hks).2 (Sum.inr.inj h)

/-! ## 7. `patchState`：`applyTM ▸ setStateTM` 全程不停机 -/

/-- **`patchStateTM` 全程不停机**：`patchStateSteps` 步之内一步都没进 `Sum.inr halt`。 -/
theorem patchState_noHalt (q q' W g' v u : ℕ) (BL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH) (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ∀ i < PvsNP.PatchState.patchStateSteps W Dir.right
        (PvsNP.ApplyTM.cellsOf W vsL).length q q',
      ((PvsNP.PatchState.patchStateTM q' W g' Dir.right).run i
        ⟨Sum.inl PvsNP.ApplyTM.St.scan,
          List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]), hs,
          PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
            ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: rest⟩).state
        ≠ Sum.inr PvsNP.SetStateTM.St.halt := by
  have hrun := PvsNP.ApplyTM.applyTM_right W g' v u vsL vsR
    (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])) rest hW hWg hv
  have hM : ∀ i < 2 * (PvsNP.ApplyTM.cellsOf W vsL).length + 2 * W + 5,
      ¬ (PvsNP.ApplyTM.applyTM W g' Dir.right).halted
        ((PvsNP.ApplyTM.applyTM W g' Dir.right).run i
          ⟨PvsNP.ApplyTM.St.scan,
            List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]), hs,
            PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
              ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: rest⟩) := by
    intro i hi
    have h := PvsNP.ApplyTM.applyTM_safe_right W g' v u vsL vsR
      (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])) rest hW hWg hv i hi
    rintro (h' | h')
    · exact h h'
    · exact h h'
  have hN : ∀ i < 2 * q + 2 * q' + 14,
      ¬ (PvsNP.SetStateTM.setStateTM q').halted
        ((PvsNP.SetStateTM.setStateTM q').run i
          ⟨PvsNP.SetStateTM.St.s0,
            List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]), hs,
            PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
              ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR
              ++ hm :: rest⟩) := by
    intro i hi
    have h := PvsNP.SetStateTM.setState_safe q q' BL hl hlen
      (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
        ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: rest) i hi
    rintro (h' | h')
    · exact h h'
    · exact h h'
  have hstart : (PvsNP.SetStateTM.setStateTM q').start ≠ (PvsNP.SetStateTM.setStateTM q').accept
      ∧ (PvsNP.SetStateTM.setStateTM q').start
        ≠ (PvsNP.SetStateTM.setStateTM q').reject := by
    refine ⟨?_, ?_⟩ <;> intro hc <;> cases hc
  intro i hi
  rw [PvsNP.PatchState.patchStateSteps_right] at hi
  have h := seq_noHalt (M := PvsNP.ApplyTM.applyTM W g' Dir.right)
    (N := PvsNP.SetStateTM.setStateTM q')
    (c := ⟨PvsNP.ApplyTM.St.scan,
      List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]), hs,
      PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
        ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: rest⟩)
    (c' := ⟨PvsNP.ApplyTM.St.halt,
      List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]), hs,
      PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
        ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: rest⟩)
    rfl hrun rfl hM hstart hN i hi
  exact fun hh => h (Or.inl hh)


/-! ## 8. `cfH` 的坐标投影（带子任意，空带读 `hz`） -/

theorem cfH_state (q : ℕ) (L t : List ΓH) : (cfH q L t).state = q := by
  cases t <;> rfl

theorem cfH_left (q : ℕ) (L t : List ΓH) : (cfH q L t).left = L := by
  cases t <;> rfl

theorem cfH_eta (q : ℕ) (L t : List ΓH) :
    cfH q L t = ⟨q, L, (cfH q L t).head, (cfH q L t).right⟩ := by
  cases t <;> rfl

theorem cfH_eta' (q : ℕ) (L t : List ΓH) :
    (⟨q, L, (cfH q L t).head, (cfH q L t).right⟩ : Cfg ℕ ΓH) = cfH q L t :=
  (cfH_eta q L t).symm

/-! ## 9. `stepHTM` 单机全参数版：四层 `seq`，步数 `stepHSteps + 4` -/

/-- **`stepHTM_run`（单机）**：入口 = `fetch3H` 的入口（三层 `inl`），
`stepHSteps … + 4` 步后落在 `Sum.inr (Sum.inr (Sum.inr halt))`；带子出口逐字
= `stepH_run` 的右端（`readTrace` 原样、`L1` 不动）。四个 `seq` 交接各 1 步，故总数 `+4`。 -/
theorem stepHTM_run (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (a b c sg : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C)
    (BL : List ΓH) (hl : ∀ b ∈ BL, b = hz) (q' : ℕ) (hlen : q' + 1 ≤ BL.length)
    (W g' v u : ℕ) (vsL vsR : List ℕ) (hd : ΓH) (hd_ne : hd ≠ hm) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W)
    (hcell : C.reverse ++ [c0]
      = PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
        ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR) :
    (StepH.stepHTM q' W g' Dir.right).run
      (StepH.stepHSteps q m g pre a b c sg W Dir.right q' (PvsNP.ApplyTM.cellsOf W vsL).length
        C.length + 4)
      ⟨Sum.inl (Sum.inl (Sum.inl 1)), (PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))), hz, (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))⟩
    = ⟨Sum.inr (Sum.inr (Sum.inr PvsNP.SetStateTM.St.halt)), (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g' ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: ((StepH.readTrace a b c sg q m g pre).reverse ++ hd :: rest))⟩ := by

  -- 各段的「跑到接受」等式
  have hlenT : 3 * (q * m + g) ≤ (pre ++ [a, b, c]).length := by
    rw [List.length_append, hpre]; simp
  have htake : (pre ++ [a, b, c]).take (3 * (q * m + g)) = pre.take (3 * (q * m + g)) := by
    rw [hpre, List.take_append, List.take_length, Nat.sub_self, List.take_zero, List.append_nil]
  have hdrop : (pre ++ [a, b, c]).drop (3 * (q * m + g)) = [a, b, c] := by
    rw [hpre]; exact PvsNP.Fetch3H.drop_pre_three pre a b c
  have hS0 : PvsNP.SkipMul.skipMulTM.run ((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))) ((⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ℕ ΓH)) = ((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH)) := by
    have h := PvsNP.SkipMul.skipMulTM_run q m g hk (pre ++ [a, b, c]) hlenT
      (c0 :: C ++ hs :: (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))) ((PvsNP.SkipMul.blk sg ++ (hd :: rest)))
    rw [htake, hdrop, PvsNP.Fetch3H.segsH_three] at h
    exact h
  have hS1 : PvsNP.Read3TM.read3TM.run (((a + 1) + (b + 1) + (c + 1))) ((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH)) = ((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH)) :=
    PvsNP.Read3TM.read3TM_spec a b c (((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) ((PvsNP.SkipMul.blk sg ++ (hd :: rest)))
  have hS2 : PvsNP.S1cTail.s1cTailTM.run ((sg + 1)) ((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH)) = ((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH)) :=
    PvsNP.S1cTail.s1cTail_run sg ((PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))))) (hd :: rest)
  have hE1eta : (⟨(PvsNP.Read3TM.read3TM).start, (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).left, (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).head, (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).right⟩ : Cfg ℕ ΓH) = ((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH)) := by
    rw [cfH_left]
    exact cfH_eta' 0 (((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) ((PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))))
  have hE2eta : (⟨3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg ℕ ΓH) = ((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH)) := by
    rw [cfH_left]
    exact cfH_eta' 3 ((PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))))) ((PvsNP.SkipMul.blk sg ++ (hd :: rest)))
  have hE2seta : (⟨(PvsNP.S1cTail.s1cTailTM).start,
      (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).left, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).head, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).right⟩ : Cfg ℕ ΓH) = ((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH)) := by
    show (⟨3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg ℕ ΓH) = ((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))
    exact hE2eta
  have hE3seta : (⟨((StepH.carryPatchTM q' W g' Dir.right)).start, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).left, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).head, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).right⟩
      : Cfg (ℕ ⊕ (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St)) ΓH)
      = ⟨Sum.inl 0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ := by
    show (⟨Sum.inl 0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩
      : Cfg (ℕ ⊕ (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St)) ΓH)
      = ⟨Sum.inl 0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩
    rfl
  have hS2p : PvsNP.S1cTail.s1cTailTM.run ((sg + 1))
      ⟨(PvsNP.S1cTail.s1cTailTM).start, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).left, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).head, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).right⟩ = ((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH)) := by
    rw [hE2seta]; exact hS2
  -- `cbTM` 段
  have hA_notMem : hm ∉ ((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hm_ne_hz h
    rcases List.mem_append.mp h with h | h
    · exact PvsNP.CarryBackH.hm_notMem_rep_ho sg h
    · exact PvsNP.CarryBackH.hm_notMem_pre3_trailH a b c q m g pre h
  have hent3 : (⟨0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ℕ ΓH)
      = ⟨0, ((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))) ++ (hm :: c0 :: (C ++ (hs :: (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))), hd, rest⟩ := by
    rw [cfH_left]
    rw [PvsNP.CarryBackRead3.out3_eq]
    rw [show PvsNP.CarryBackH.trailH q m g pre
          = ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse
              ++ List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx) from rfl]
    simp only [List.append_assoc, List.cons_append]
    rfl
  have hlen3 : ((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)) = ((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).length + C.length + 4 := by
    simp only [List.length_cons, List.length_append, List.length_replicate]; omega
  have hS3 : PvsNP.CarryBack.cbTM.run ((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)) ⟨0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ = ((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH)) := by
    rw [hent3, hlen3]
    exact PvsNP.CarryBack.carryToCfg ((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))) hA_notMem hd hd_ne c0 hc0 C hC (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])) rest
  -- `patchState` 段
  have hCf : ∀ Y : List ΓH, C.reverse ++ (c0 :: Y)
      = (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
          ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR) ++ Y := by
    intro Y
    rw [← hcell]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hS4 : ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).run ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q'))
      ⟨Sum.inl PvsNP.ApplyTM.St.scan, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR) ++ hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre))).reverse ++ hd :: rest))⟩ = ((⟨Sum.inr PvsNP.SetStateTM.St.halt, (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g' ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: ((StepH.readTrace a b c sg q m g pre).reverse ++ hd :: rest))⟩ : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH)) :=
    PvsNP.PatchState.patchState_run q q' W g' v u BL vsL vsR (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre))).reverse ++ hd :: rest)) hl hlen hW hWg hv
  have hS4p : ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).run ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q'))
      ⟨((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).start, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).left, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).head, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).right⟩ = ((⟨Sum.inr PvsNP.SetStateTM.St.halt, (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g' ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: ((StepH.readTrace a b c sg q m g pre).reverse ++ hd :: rest))⟩ : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH)) := by
    simpa only [hCf, PvsNP.PatchState.patchState_start] using hS4
  -- 各段「跑到接受之前不停机」
  have n0 : ∀ i < ((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))), ¬ PvsNP.SkipMul.skipMulTM.halted (PvsNP.SkipMul.skipMulTM.run i ((⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ℕ ΓH))) := by
    have h := skipMul_noHalt q m g hk pre hpre a b c sg c0 C (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])) hd rest
    intro i hi
    exact fun hh => h i hi (hh.elim id id)
  have n1 : ∀ i < (((a + 1) + (b + 1) + (c + 1))), ¬ PvsNP.Read3TM.read3TM.halted (PvsNP.Read3TM.read3TM.run i ((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))) := by
    have h := read3_noHalt a b c (((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) ((PvsNP.SkipMul.blk sg ++ (hd :: rest)))
    intro i hi
    exact fun hh => h i hi (hh.elim id id)
  have n2 : ∀ i < ((sg + 1)), ¬ PvsNP.S1cTail.s1cTailTM.halted (PvsNP.S1cTail.s1cTailTM.run i ((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))) := by
    have h := s1cTail_noHalt sg ((PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))))) (hd :: rest)
    intro i hi
    exact fun hh => h i hi (hh.elim id id)
  have n3 : ∀ i < ((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)), ¬ PvsNP.CarryBack.cbTM.halted
      (PvsNP.CarryBack.cbTM.run i ⟨0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩) := by
    have h := cbTM_noHalt ((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))) hA_notMem hd hd_ne c0 hc0 C hC (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])) rest
    rw [hlen3]
    intro i hi
    rw [hent3]
    exact fun hh => h i hi (hh.elim id id)
  have nP : ∀ i < ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q')), ¬ ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).halted
      (((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).run i ⟨Sum.inl PvsNP.ApplyTM.St.scan, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR) ++ hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre))).reverse ++ hd :: rest))⟩) := by
    have h := patchState_noHalt q q' W g' v u BL vsL vsR (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre))).reverse ++ hd :: rest)) hl hlen hW hWg hv
    intro i hi
    exact fun hh => h i hi (hh.elim id id)
  -- 第一层（`skipMul ▸ read3`）
  have hblB : PvsNP.SkipMul.skipMulTM.blank = PvsNP.Read3TM.read3TM.blank := rfl
  have hs1 : PvsNP.Read3TM.read3TM.start ≠ PvsNP.Read3TM.read3TM.accept
      ∧ PvsNP.Read3TM.read3TM.start ≠ PvsNP.Read3TM.read3TM.reject := by
    refine ⟨?_, ?_⟩ <;> intro hc <;> exact absurd hc (by decide)
  have hM0 : ∀ i < ((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))), (PvsNP.SkipMul.skipMulTM.run i ((⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ℕ ΓH))).state ≠ PvsNP.SkipMul.skipMulTM.accept
      ∧ (PvsNP.SkipMul.skipMulTM.run i ((⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ℕ ΓH))).state ≠ PvsNP.SkipMul.skipMulTM.reject :=
    fun i hi => ⟨fun hh => n0 i hi (Or.inl hh), fun hh => n0 i hi (Or.inr hh)⟩
  have hacc1 : (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).state = PvsNP.SkipMul.skipMulTM.accept := by rw [cfH_state]; rfl
  have hN1 : ∀ i < (((a + 1) + (b + 1) + (c + 1))),
      (PvsNP.Read3TM.read3TM.run i
        ⟨(PvsNP.Read3TM.read3TM).start, (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).left, (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).head, (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).right⟩).state
        ≠ PvsNP.Read3TM.read3TM.accept
      ∧ (PvsNP.Read3TM.read3TM.run i
        ⟨(PvsNP.Read3TM.read3TM).start, (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).left, (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).head, (((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))).right⟩).state
        ≠ PvsNP.Read3TM.read3TM.reject := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rw [hE1eta]; exact fun hh => n1 i hi (Or.inl hh)
    · rw [hE1eta]; exact fun hh => n1 i hi (Or.inr hh)
  have nB : ∀ i < ((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))) + 1 + (((a + 1) + (b + 1) + (c + 1))), ¬ ((PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)).halted (((PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)).run i ((⟨Sum.inl 1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg (ℕ ⊕ ℕ) ΓH))) := by
    intro i hi
    exact seq_noHalt (M := PvsNP.SkipMul.skipMulTM) (N := PvsNP.Read3TM.read3TM)
      (c := ((⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ℕ ΓH))) (c' := ((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))) (t := ((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g)))))) (s := (((a + 1) + (b + 1) + (c + 1)))) hblB hS0 hacc1 n0 hs1 (fun i hi h => h.elim (hN1 i hi).1 (hN1 i hi).2) i hi
  have hB : ((PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)).run (((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))) + 1 + (((a + 1) + (b + 1) + (c + 1)))) ((⟨Sum.inl 1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg (ℕ ⊕ ℕ) ΓH)) = ((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH)) := by
    have h1 := TM.seq_run_accept_from' (M := PvsNP.SkipMul.skipMulTM) (N := PvsNP.Read3TM.read3TM)
        (c := ((⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ℕ ΓH))) (c' := ((cfH 0 ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])))) (PvsNP.Read3TM.hwEntry a b c ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))) : Cfg ℕ ΓH))) hblB hS0 hM0 hacc1 (((a + 1) + (b + 1) + (c + 1))) hN1
    rw [hE1eta] at h1
    rw [hS1] at h1
    rw [cfH_state] at h1
    exact h1
  have hMB : ∀ i < ((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))) + 1 + (((a + 1) + (b + 1) + (c + 1))),
      (((PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)).run i ((⟨Sum.inl 1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).state ≠ ((PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)).accept ∧ (((PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)).run i ((⟨Sum.inl 1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).state ≠ ((PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)).reject :=
    fun i hi => ⟨fun hh => nB i hi (Or.inl hh), fun hh => nB i hi (Or.inr hh)⟩
  -- 第二层（`readChain ▸ s1cTail`）
  have hblA : StepH.readChainTM.blank = PvsNP.S1cTail.s1cTailTM.blank := rfl
  have haccB : (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).state = ((PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)).accept := rfl
  have hs2 : PvsNP.S1cTail.s1cTailTM.start ≠ PvsNP.S1cTail.s1cTailTM.accept
      ∧ PvsNP.S1cTail.s1cTailTM.start ≠ PvsNP.S1cTail.s1cTailTM.reject := by
    refine ⟨?_, ?_⟩ <;> intro hc <;> exact absurd hc (by decide)
  have hN2 : ∀ i < ((sg + 1)),
      (PvsNP.S1cTail.s1cTailTM.run i
        ⟨(PvsNP.S1cTail.s1cTailTM).start, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).left, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).head, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).right⟩).state
        ≠ PvsNP.S1cTail.s1cTailTM.accept
      ∧ (PvsNP.S1cTail.s1cTailTM.run i
        ⟨(PvsNP.S1cTail.s1cTailTM).start, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).left, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).head, (((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))).right⟩).state
        ≠ PvsNP.S1cTail.s1cTailTM.reject := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rw [hE2seta]; exact fun hh => n2 i hi (Or.inl hh)
    · rw [hE2seta]; exact fun hh => n2 i hi (Or.inr hh)
  have hA : StepH.readChainTM.run (((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))) + 1 + (((a + 1) + (b + 1) + (c + 1))) + 1 + ((sg + 1))) ((⟨Sum.inl (Sum.inl 1), PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH)) = ((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH)) := by
    have h1 := TM.seq_run_accept_from' (M := (PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)) (N := PvsNP.S1cTail.s1cTailTM)
        (c := ((⟨Sum.inl 1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg (ℕ ⊕ ℕ) ΓH))) (c' := ((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))) hblA hB hMB haccB ((sg + 1)) hN2
    rw [hS2p] at h1
    exact h1
  have nA : ∀ i < ((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))) + 1 + (((a + 1) + (b + 1) + (c + 1))) + 1 + ((sg + 1)), ¬ StepH.readChainTM.halted
      (StepH.readChainTM.run i ((⟨Sum.inl (Sum.inl 1), PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))) := by
    intro i hi
    exact seq_noHalt (M := (PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM)) (N := PvsNP.S1cTail.s1cTailTM)
      (c := ((⟨Sum.inl 1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg (ℕ ⊕ ℕ) ΓH))) (c' := ((⟨Sum.inr 3, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).left, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).head, (((cfH 3 (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))) (PvsNP.SkipMul.blk sg ++ (hd :: rest)) : Cfg ℕ ΓH))).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH))) (t := ((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))) + 1 + (((a + 1) + (b + 1) + (c + 1)))) (s := ((sg + 1)))
      hblA hB haccB (fun i hi h => h.elim (hMB i hi).1 (hMB i hi).2) hs2 (fun i hi h => h.elim (hN2 i hi).1 (hN2 i hi).2) i hi
  have hMA : ∀ i < ((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))) + 1 + (((a + 1) + (b + 1) + (c + 1))) + 1 + ((sg + 1)),
      (StepH.readChainTM.run i ((⟨Sum.inl (Sum.inl 1), PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).state ≠ StepH.readChainTM.accept
      ∧ (StepH.readChainTM.run i ((⟨Sum.inl (Sum.inl 1), PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).state ≠ StepH.readChainTM.reject :=
    fun i hi => ⟨fun hh => nA i hi (Or.inl hh), fun hh => nA i hi (Or.inr hh)⟩
  -- 第三层（`cbTM ▸ patchState`）
  have hblD : PvsNP.CarryBack.cbTM.blank = ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).blank := rfl
  have hsP : ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).start ≠ ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).accept ∧ ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).start ≠ ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).reject := by
    refine ⟨?_, ?_⟩ <;> intro hc <;> cases hc
  have hacc3 : (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).state = PvsNP.CarryBack.cbTM.accept := rfl
  have hM3 : ∀ i < ((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)), (PvsNP.CarryBack.cbTM.run i ⟨0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩).state
        ≠ PvsNP.CarryBack.cbTM.accept
      ∧ (PvsNP.CarryBack.cbTM.run i ⟨0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩).state
        ≠ PvsNP.CarryBack.cbTM.reject :=
    fun i hi => ⟨fun hh => n3 i hi (Or.inl hh), fun hh => n3 i hi (Or.inr hh)⟩
  have hNP : ∀ i < ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q')),
      (((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).run i ⟨((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).start, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).left, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).head, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).right⟩).state
        ≠ ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).accept
      ∧ (((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).run i ⟨((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).start, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).left, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).head, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).right⟩).state
        ≠ ((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).reject := by
    intro i hi
    have hc4 : (⟨((PvsNP.PatchState.patchStateTM q' W g' Dir.right)).start, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).left, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).head, (((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH))).right⟩
        : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH)
        = ⟨Sum.inl PvsNP.ApplyTM.St.scan, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR) ++ hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre))).reverse ++ hd :: rest))⟩ := by
      rw [← hCf]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hc4]; exact fun hh => nP i hi (Or.inl hh)
    · rw [hc4]; exact fun hh => nP i hi (Or.inr hh)
  have hD : ((StepH.carryPatchTM q' W g' Dir.right)).run (((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)) + 1 + ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q')))
      ⟨((StepH.carryPatchTM q' W g' Dir.right)).start, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).left, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).head, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).right⟩
      = ⟨Sum.inr (((⟨Sum.inr PvsNP.SetStateTM.St.halt, (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g' ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: ((StepH.readTrace a b c sg q m g pre).reverse ++ hd :: rest))⟩ : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH))).state, (((⟨Sum.inr PvsNP.SetStateTM.St.halt, (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g' ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: ((StepH.readTrace a b c sg q m g pre).reverse ++ hd :: rest))⟩ : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH))).left, (((⟨Sum.inr PvsNP.SetStateTM.St.halt, (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g' ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: ((StepH.readTrace a b c sg q m g pre).reverse ++ hd :: rest))⟩ : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH))).head, (((⟨Sum.inr PvsNP.SetStateTM.St.halt, (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g' ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: ((StepH.readTrace a b c sg q m g pre).reverse ++ hd :: rest))⟩ : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH))).right⟩ := by
    rw [hE3seta]
    have h1 := TM.seq_run_accept_from' (M := PvsNP.CarryBack.cbTM) (N := (PvsNP.PatchState.patchStateTM q' W g' Dir.right))
        (c := ⟨0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩) (c' := ((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH)))
        hblD hS3 hM3 hacc3 ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q')) hNP
    rw [hS4p] at h1
    exact h1
  have nD : ∀ i < ((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)) + 1 + ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q')), ¬ ((StepH.carryPatchTM q' W g' Dir.right)).halted
      (((StepH.carryPatchTM q' W g' Dir.right)).run i ⟨((StepH.carryPatchTM q' W g' Dir.right)).start, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).left, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).head, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).right⟩) := by
    rw [hE3seta]
    intro i hi
    exact seq_noHalt (M := PvsNP.CarryBack.cbTM) (N := (PvsNP.PatchState.patchStateTM q' W g' Dir.right))
      (c := ⟨0, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩) (c' := ((⟨2, (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hs, C.reverse ++ (c0 :: (hm :: (((hz :: (List.replicate sg ho ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre)))).reverse ++ hd :: rest)))⟩ : Cfg ℕ ΓH)))
      (t := ((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5))) (s := ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q'))) hblD hS3 hacc3 n3 hsP (fun i hi h => h.elim (hNP i hi).1 (hNP i hi).2) i hi
  have hMD : ∀ i < ((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)) + 1 + ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q')),
      (((StepH.carryPatchTM q' W g' Dir.right)).run i ⟨((StepH.carryPatchTM q' W g' Dir.right)).start, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).left, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).head, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).right⟩).state
        ≠ ((StepH.carryPatchTM q' W g' Dir.right)).accept
      ∧ (((StepH.carryPatchTM q' W g' Dir.right)).run i ⟨((StepH.carryPatchTM q' W g' Dir.right)).start, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).left, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).head, (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).right⟩).state
        ≠ ((StepH.carryPatchTM q' W g' Dir.right)).reject :=
    fun i hi => ⟨fun hh => nD i hi (Or.inl hh), fun hh => nD i hi (Or.inr hh)⟩
  -- 第四层（`readChain ▸ carryPatch`）= 主定理
  have hblS : StepH.readChainTM.blank = ((StepH.carryPatchTM q' W g' Dir.right)).blank := rfl
  have haccA : (((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))).state = StepH.readChainTM.accept := rfl
  have hcount : StepH.stepHSteps q m g pre a b c sg W Dir.right q'
      (PvsNP.ApplyTM.cellsOf W vsL).length C.length + 4
      = (((PvsNP.SkipMul.cntSteps q m g + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))) + 1 + (((a + 1) + (b + 1) + (c + 1))) + 1 + ((sg + 1))) + 1 + (((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)) + 1 + ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q'))) := by
    simp only [StepH.stepHSteps, PvsNP.PatchState.patchStateSteps,
      PvsNP.PatchSym.patchSymSteps_right]
    omega
  rw [hcount]
  have h1 := TM.seq_run_accept_from' (M := StepH.readChainTM) (N := (StepH.carryPatchTM q' W g' Dir.right))
      (c := ((⟨Sum.inl (Sum.inl 1), PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])), hz, PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))) (c' := ((⟨Sum.inr 4, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).left, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).head, (((cfH 4 (hz :: (List.replicate sg ho ++ (PvsNP.Read3TM.out3 a b c ((PvsNP.SkipMul.segsH (pre.take (3 * (q * m + g)))).reverse ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))))))) (hd :: rest) : Cfg ℕ ΓH))).right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH))) hblS hA hMA haccA (((sg + (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)) + 1 + ((PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q'))) hMD
  rw [hD] at h1
  exact h1


/-! ## 10. 实例复验：`stepHTM_run` 落到 P5 的 105 步 `demoOut` -/

/-- 实例的格数组（= `demoIn` 里的 `cells`）。 -/
def demoCells : List ΓH :=
  PvsNP.ApplyTM.cellsOf 4 [] ++ PvsNP.ApplyTM.headcell 4 0
    ++ PvsNP.ApplyTM.cell 4 0 ++ PvsNP.ApplyTM.cellsOf 4 [0]

/-- **实例复验**：把 `stepHTM_run` 在 P5 的实例参数上落地（`q=m=g=a=b=c=sg=1`、
`pre` 六块、`W=4`、`g'=1`、`q'=0`、`BL=[hz,hz]`、`vsL=[]`、`v=u=0`、`vsR=[0]`），
得到 `105` 步后逐字 `= StepH.demoOut` —— 与 `StepH.stepHTM_demo`（`decide` 真跑）同一条结果。 -/
theorem stepHTM_run_demo :
    (StepH.stepHTM 0 4 1 Dir.right).run 105 StepH.demoIn = StepH.demoOut := by
  have hcell : demoCells.dropLast.reverse.reverse ++ [hz] = demoCells := by
    have h1 : demoCells.getLast (by decide) = hz := by decide
    rw [List.reverse_reverse, ← h1]
    exact List.dropLast_append_getLast (l := demoCells) (by decide)
  have h := stepHTM_run (q := 1) (m := 1) (g := 1) (by decide) [1, 1, 1, 1, 1, 1]
    (by decide) 1 1 1 1 hz (by decide) demoCells.dropLast.reverse (by decide)
    [hz, hz] (by decide) 0 (by decide) 4 1 0 0 [] [0] ho (by decide) []
    (by decide) (by decide) (by decide) hcell
  rw [StepH.cellsOf_nil, List.length_nil] at h
  rw [show demoCells.dropLast.reverse.length = 11 from by decide] at h
  rw [show StepH.stepHSteps 1 1 1 [1, 1, 1, 1, 1, 1] 1 1 1 1 4 Dir.right 0 0 11 + 4
      = 105 from by decide] at h
  simp only [StepH.demoIn, StepH.demoOut, demoCells] at h ⊢
  convert h using 2 <;> decide

#print axioms PvsNP.StepHSafe.cfH_state
#print axioms PvsNP.StepHSafe.cfH_eta
#print axioms PvsNP.StepHSafe.stepHTM_run
#print axioms PvsNP.StepHSafe.stepHTM_run_demo

end StepHSafe
end PvsNP
