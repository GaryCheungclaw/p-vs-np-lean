import PvsNP.ShiftTM
import PvsNP.RunSafe

/-!
# E2 `shiftRTM` 的运行规格

主定理 `shiftRTM_run`：`shiftSteps W S` 步内把墙右边 `S` 整体右移 `W` 格
（贴墙插进 `W` 个 `hz`，收尾 `hs` 一起右移），读头回到墙上；步数闭式见 `shiftSteps`。
`shiftRTM_safe`：终点前不进 `halt`（不进 `accept`/`reject`）。

结构：`iterFirst`（带尾还没材料化时的第一格）、`iterStep`（已材料化的常规一格，
各 `2W+1` 步）、`core`（对左带剩余格子的归纳）。`S` 只要求 `hs ∉ S`
（理由见 `ShiftTM` 文件头：任意 `S` 在单带机上不可能，`hs` 是分隔符）。

零 sorry、零 admit。
-/

namespace PvsNP
namespace ShiftTM

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-! ## 1. 空白块的三种形状 -/

theorem mvRightNil (W : ℕ) (s : StSh) (L : List ΓH) (a : ΓH) :
    (shiftRTM W).move s L a [] Dir.right = ⟨s, a :: L, hz, []⟩ := rfl

/-- `hz^W ++ X = hz :: (hz^(W−1) ++ X)`（`W ≥ 1`）。 -/
theorem rep_cons_form (W : ℕ) (hW : 1 ≤ W) (X : List ΓH) :
    List.replicate W hz ++ X = hz :: (List.replicate (W - 1) hz ++ X) := by
  conv_lhs => rw [show W = W - 1 + 1 from by omega]
  rw [List.replicate_succ, List.cons_append]

/-- `hz^(W−1) ++ hz :: X = hz^W ++ X`（`W ≥ 1`）。 -/
theorem rep_grow (W : ℕ) (hW : 1 ≤ W) (X : List ΓH) :
    List.replicate (W - 1) hz ++ hz :: X = List.replicate W hz ++ X := by
  have h := rep_cons_append (W - 1) hz X
  rwa [show W - 1 + 1 = W from by omega] at h

/-- `hz^(W−1) ++ y :: Lb` 的左边再补一格的全形。 -/
theorem rep_eq_cons (W : ℕ) (hW : 1 ≤ W) :
    List.replicate W hz = hz :: List.replicate (W - 1) hz := by
  conv_lhs => rw [show W = W - 1 + 1 from by omega]
  rw [List.replicate_succ]

/-! ## 2. 计数右行 `carr`（写 `hz`） -/

/-- `carr c k` 右行 `k` 格（每格写 `hz`）；右侧有 `k` 个已材料化空白。 -/
theorem carrRun (W : ℕ) (c : ΓH) :
    ∀ (k : ℕ) (L : List ΓH) (Z : List ΓH),
      (shiftRTM W).run k ⟨StSh.carr c k, L, hz, List.replicate k hz ++ Z⟩
        = ⟨StSh.carr c 0, List.replicate k hz ++ L, hz, Z⟩
  | 0, L, Z => rfl
  | k + 1, L, Z => by
    have hne : StSh.carr c (k + 1) ≠ (shiftRTM W).accept := by intro h; cases h
    have hstep : (shiftRTM W).step
        ⟨StSh.carr c (k + 1), L, hz, List.replicate (k + 1) hz ++ Z⟩
        = ⟨StSh.carr c k, hz :: L, hz, List.replicate k hz ++ Z⟩ := by
      rw [stepOf' (shiftRTM W) (StSh.carr c (k + 1)) (StSh.carr c k) hz hz Dir.right hne hne
        (dCarrPos W c (k + 1) (by omega) hz) L (List.replicate (k + 1) hz ++ Z),
        List.replicate_succ, List.cons_append, mvRight]
    rw [run_succ (shiftRTM W) k ⟨StSh.carr c (k + 1), L, hz, List.replicate (k + 1) hz ++ Z⟩,
      hstep, carrRun W c k (hz :: L) Z, rep_cons_append k hz L]

/-- `carr c k` 右行 `k` 格，右侧无已材料化空白（带尾，走一步开一格空白）。 -/
theorem carrRunShort (W : ℕ) (c : ΓH) :
    ∀ (k : ℕ) (L : List ΓH),
      (shiftRTM W).run k ⟨StSh.carr c k, L, hz, []⟩
        = ⟨StSh.carr c 0, List.replicate k hz ++ L, hz, []⟩
  | 0, L => rfl
  | k + 1, L => by
    have hne : StSh.carr c (k + 1) ≠ (shiftRTM W).accept := by intro h; cases h
    have hstep : (shiftRTM W).step ⟨StSh.carr c (k + 1), L, hz, []⟩
        = ⟨StSh.carr c k, hz :: L, hz, []⟩ := by
      rw [stepOf' (shiftRTM W) (StSh.carr c (k + 1)) (StSh.carr c k) hz hz Dir.right hne hne
        (dCarrPos W c (k + 1) (by omega) hz) L [], mvRightNil]
    rw [run_succ (shiftRTM W) k ⟨StSh.carr c (k + 1), L, hz, []⟩,
      hstep, carrRunShort W c k (hz :: L), rep_cons_append k hz L]

/-! ## 3. 计数左行 `ret` -/

/-- `ret (k+1)` 左行 `k+1` 格（原样写回），落到 `y` 上、进 `proc`。 -/
theorem retRun (W : ℕ) :
    ∀ (k : ℕ) (y : ΓH) (Lb B : List ΓH),
      (shiftRTM W).run (k + 1) ⟨StSh.ret (k + 1), List.replicate k hz ++ y :: Lb, hz, B⟩
        = ⟨StSh.proc, Lb, y, List.replicate (k + 1) hz ++ B⟩
  | 0, y, Lb, B => by
    have hne : StSh.ret 1 ≠ (shiftRTM W).accept := by intro h; cases h
    have hstep : (shiftRTM W).step ⟨StSh.ret 1, y :: Lb, hz, B⟩
        = ⟨StSh.proc, Lb, y, hz :: B⟩ := by
      rw [stepOf' (shiftRTM W) (StSh.ret 1) StSh.proc hz hz Dir.left hne hne
        (dRetLe W 1 (by omega) hz) (y :: Lb) B, mvLeftSh]
      rfl
    show (shiftRTM W).run 1 ⟨StSh.ret 1, y :: Lb, hz, B⟩ = ⟨StSh.proc, Lb, y, hz :: B⟩
    rw [run_succ (shiftRTM W) 0 ⟨StSh.ret 1, y :: Lb, hz, B⟩, hstep]
    rfl
  | k + 1, y, Lb, B => by
    have hne : StSh.ret (k + 1 + 1) ≠ (shiftRTM W).accept := by intro h; cases h
    have hle : ¬ (k + 1 + 1) ≤ 1 := by omega
    have hstep : (shiftRTM W).step
        ⟨StSh.ret (k + 1 + 1), List.replicate (k + 1) hz ++ y :: Lb, hz, B⟩
        = ⟨StSh.ret (k + 1), List.replicate k hz ++ y :: Lb, hz, hz :: B⟩ := by
      rw [stepOf' (shiftRTM W) (StSh.ret (k + 1 + 1)) (StSh.ret (k + 1)) hz hz Dir.left
        hne hne (dRetPos W (k + 1 + 1) hle hz) (List.replicate (k + 1) hz ++ y :: Lb) B,
        List.replicate_succ, List.cons_append, mvLeftSh]
      rfl
    rw [run_succ (shiftRTM W) (k + 1)
        ⟨StSh.ret (k + 1 + 1), List.replicate (k + 1) hz ++ y :: Lb, hz, B⟩,
      hstep, retRun W k y Lb (hz :: B), rep_cons_append (k + 1) hz B]

/-! ## 4. 搬一格：`2W+1` 步 -/

/-- 常规一格：右侧已有 `W` 个材料化空白。 -/
theorem iterStep (W : ℕ) (hW : 1 ≤ W) (q : StSh) (c : ΓH) (hq : q ≠ StSh.halt)
    (hδ : (shiftRTM W).δ q c = (StSh.carr c (W - 1), hz, Dir.right))
    (y : ΓH) (Lb Z : List ΓH) :
    (shiftRTM W).run (2 * W + 1) ⟨q, y :: Lb, c, List.replicate W hz ++ Z⟩
      = ⟨StSh.proc, Lb, y, List.replicate W hz ++ c :: Z⟩ := by
  have hneQ : q ≠ (shiftRTM W).accept := hq
  have h1 : (shiftRTM W).run 1 ⟨q, y :: Lb, c, List.replicate W hz ++ Z⟩
      = ⟨StSh.carr c (W - 1), hz :: (y :: Lb), hz, List.replicate (W - 1) hz ++ Z⟩ := by
    rw [stepOf (shiftRTM W) q (StSh.carr c (W - 1)) c hz Dir.right hneQ hneQ hδ
      (y :: Lb) (List.replicate W hz ++ Z), rep_cons_form W hW Z, mvRight]
  have h2 := carrRun W c (W - 1) (hz :: y :: Lb) Z
  have hneC : StSh.carr c 0 ≠ (shiftRTM W).accept := by intro h; cases h
  have h3 : (shiftRTM W).run 1
      ⟨StSh.carr c 0, List.replicate W hz ++ y :: Lb, hz, Z⟩
      = ⟨StSh.ret W, List.replicate (W - 1) hz ++ y :: Lb, hz, c :: Z⟩ := by
    rw [stepOf (shiftRTM W) (StSh.carr c 0) (StSh.ret W) hz c Dir.left hneC hneC
      (dCarrZero W c hz) (List.replicate W hz ++ y :: Lb) Z,
      rep_cons_form W hW (y :: Lb), mvLeftSh]
    simp only [List.tail_cons, List.headD_cons]
  have h4 : (shiftRTM W).run W
      ⟨StSh.ret W, List.replicate (W - 1) hz ++ y :: Lb, hz, c :: Z⟩
      = ⟨StSh.proc, Lb, y, List.replicate W hz ++ c :: Z⟩ := by
    have h := retRun W (W - 1) y Lb (c :: Z)
    rw [show W - 1 + 1 = W from by omega] at h
    exact h
  rw [show 2 * W + 1 = 1 + ((W - 1) + (1 + W)) from by omega,
    TM.run_add (M := shiftRTM W) 1 ((W - 1) + (1 + W)), h1,
    TM.run_add (M := shiftRTM W) (W - 1) (1 + W), h2,
    rep_grow W hW (y :: Lb),
    TM.run_add (M := shiftRTM W) 1 W, h3, h4]

/-- 第一格：带尾还没材料化（右侧空），走一步开一格空白。 -/
theorem iterFirst (W : ℕ) (hW : 1 ≤ W) (q : StSh) (c : ΓH) (hq : q ≠ StSh.halt)
    (hδ : (shiftRTM W).δ q c = (StSh.carr c (W - 1), hz, Dir.right))
    (y : ΓH) (Lb : List ΓH) :
    (shiftRTM W).run (2 * W + 1) ⟨q, y :: Lb, c, []⟩
      = ⟨StSh.proc, Lb, y, List.replicate W hz ++ [c]⟩ := by
  have hneQ : q ≠ (shiftRTM W).accept := hq
  have h1 : (shiftRTM W).run 1 ⟨q, y :: Lb, c, []⟩
      = ⟨StSh.carr c (W - 1), hz :: (y :: Lb), hz, []⟩ := by
    rw [stepOf (shiftRTM W) q (StSh.carr c (W - 1)) c hz Dir.right hneQ hneQ hδ
      (y :: Lb) [], mvRightNil]
  have h2 := carrRunShort W c (W - 1) (hz :: y :: Lb)
  have hneC : StSh.carr c 0 ≠ (shiftRTM W).accept := by intro h; cases h
  have h3 : (shiftRTM W).run 1
      ⟨StSh.carr c 0, List.replicate W hz ++ y :: Lb, hz, []⟩
      = ⟨StSh.ret W, List.replicate (W - 1) hz ++ y :: Lb, hz, c :: []⟩ := by
    rw [stepOf (shiftRTM W) (StSh.carr c 0) (StSh.ret W) hz c Dir.left hneC hneC
      (dCarrZero W c hz) (List.replicate W hz ++ y :: Lb) [],
      rep_cons_form W hW (y :: Lb), mvLeftSh]
    simp only [List.tail_cons, List.headD_cons]
  have h4 : (shiftRTM W).run W
      ⟨StSh.ret W, List.replicate (W - 1) hz ++ y :: Lb, hz, c :: []⟩
      = ⟨StSh.proc, Lb, y, List.replicate W hz ++ [c]⟩ := by
    have h := retRun W (W - 1) y Lb [c]
    rw [show W - 1 + 1 = W from by omega] at h
    exact h
  rw [show 2 * W + 1 = 1 + ((W - 1) + (1 + W)) from by omega,
    TM.run_add (M := shiftRTM W) 1 ((W - 1) + (1 + W)), h1,
    TM.run_add (M := shiftRTM W) (W - 1) (1 + W), h2,
    rep_grow W hW (y :: Lb),
    TM.run_add (M := shiftRTM W) 1 W, h3, h4]

/-! ## 5. 对左带剩余格子的归纳 -/

/-- 处理左带 `V`（最近在前）的全部格子，每次落到更左一格。 -/
theorem core (W : ℕ) (hW : 1 ≤ W) :
    ∀ (V : List ΓH), V ≠ [] → (∀ x ∈ V, x ≠ hs) → ∀ (Z : List ΓH) (L1 : List ΓH),
      (shiftRTM W).run (V.length * (2 * W + 1))
        ⟨StSh.proc, V.tail ++ hs :: L1, V.headD hs, List.replicate W hz ++ Z⟩
        = ⟨StSh.proc, L1, hs, List.replicate W hz ++ V.reverse ++ Z⟩
  | [], hne, _, Z, L1 => by simp at hne
  | [v], _, hVs, Z, L1 => by
    have hv : v ≠ hs := hVs v (by simp)
    have h := iterStep W hW StSh.proc v (by intro h; cases h) (dProcOther W v hv) hs L1 Z
    simpa using h
  | v :: w :: V'', _, hVs, Z, L1 => by
    have hv : v ≠ hs := hVs v (by simp)
    have hVs' : ∀ x ∈ w :: V'', x ≠ hs := fun x hx => hVs x (by simp [hx])
    have h1 := iterStep W hW StSh.proc v (by intro h; cases h) (dProcOther W v hv)
      w (V'' ++ hs :: L1) Z
    have h2 := core W hW (w :: V'') (by simp) hVs' (v :: Z) L1
    simp only [List.tail_cons, List.headD_cons] at h2
    rw [show (v :: w :: V'').length * (2 * W + 1)
        = (2 * W + 1) + ((w :: V'').length * (2 * W + 1)) from by
      simp only [List.length_cons]; ring,
      TM.run_add (M := shiftRTM W) (2 * W + 1) ((w :: V'').length * (2 * W + 1))]
    simp only [List.tail_cons, List.headD_cons, List.cons_append]
    rw [h1, h2, List.reverse_cons]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

/-! ## 6. 主规格 -/

/-- **停机前一步**：已经回到墙上，状态是 `proc`。 -/
theorem shiftRTM_run_pre (W : ℕ) (hW : 1 ≤ W) (S : List ΓH) (L1 : List ΓH) (hS : hs ∉ S) :
    (shiftRTM W).run (S.length + 2 + (S.length + 1) * (2 * W + 1))
      ⟨StSh.go, L1, hs, S ++ [hs]⟩
      = ⟨StSh.proc, L1, hs, List.replicate W hz ++ S ++ [hs]⟩ := by
  have hneG : StSh.go ≠ (shiftRTM W).accept := by intro h; cases h
  have hneS : StSh.seek ≠ (shiftRTM W).accept := by intro h; cases h
  cases hV : S.reverse with
  | nil =>
    have hS0 : S = [] := by
      have h1 := congrArg List.reverse hV
      simpa using h1
    subst hS0
    have h1 : (shiftRTM W).run 1 ⟨StSh.go, L1, hs, hs :: []⟩
        = ⟨StSh.seek, hs :: L1, hs, []⟩ := by
      rw [stepOf (shiftRTM W) StSh.go StSh.seek hs hs Dir.right hneG hneG (dGo W hs) L1 [hs],
        mvRight]
    have h2 : (shiftRTM W).run 1 ⟨StSh.seek, hs :: L1, hs, []⟩
        = ⟨StSh.procH, hs :: L1, hs, []⟩ := by
      rw [stepOf (shiftRTM W) StSh.seek StSh.procH hs hs Dir.stay hneS hneS (dSeekHit W)
        (hs :: L1) [], mvStay]
    have h3 := iterFirst W hW StSh.procH hs (by intro h; cases h) (dProcH W hs) hs L1
    have hchain : (shiftRTM W).run (1 + (1 + (2 * W + 1))) ⟨StSh.go, L1, hs, hs :: []⟩
        = ⟨StSh.proc, L1, hs, List.replicate W hz ++ [hs]⟩ := by
      rw [TM.run_add (M := shiftRTM W) 1 (1 + (2 * W + 1)), h1,
        TM.run_add (M := shiftRTM W) 1 (2 * W + 1), h2, h3]
    rw [show ([] : List ΓH).length + 2 + (([] : List ΓH).length + 1) * (2 * W + 1)
        = 1 + (1 + (2 * W + 1)) from by simp only [List.length_nil]; omega]
    simpa using hchain
  | cons a t =>
    have hSne : S ≠ [] := by
      intro h; rw [h] at hV; simp at hV
    obtain ⟨c0, S', rfl⟩ : ∃ c0 S', S = c0 :: S' := by
      cases S with
      | nil => exact absurd rfl hSne
      | cons x y => exact ⟨x, y, rfl⟩
    have hc0 : c0 ≠ hs := by
      intro h; exact hS (by rw [← h]; exact List.mem_cons_self ..)
    have hS' : hs ∉ S' := fun h => hS (List.mem_cons_of_mem c0 h)
    have hleft : S'.reverse ++ c0 :: hs :: L1 = a :: (t ++ hs :: L1) := by
      rw [show (c0 :: hs :: L1) = [c0] ++ (hs :: L1) from rfl, ← List.append_assoc,
        ← List.reverse_cons, hV]
      rfl
    have hVs : ∀ x ∈ a :: t, x ≠ hs := by
      intro x hx hxh
      have hxS : x ∈ (c0 :: S') := by
        have h1 : x ∈ (c0 :: S').reverse := by rw [hV]; exact hx
        exact List.mem_reverse.mp h1
      exact hS (hxh ▸ hxS)
    have hlen : (a :: t).length = S'.length + 1 := by
      rw [← hV, List.length_reverse, List.length_cons]
    have h1 : (shiftRTM W).run 1 ⟨StSh.go, L1, hs, (c0 :: S') ++ hs :: []⟩
        = ⟨StSh.seek, hs :: L1, c0, S' ++ hs :: []⟩ := by
      rw [stepOf (shiftRTM W) StSh.go StSh.seek hs hs Dir.right hneG hneG (dGo W hs) L1
        ((c0 :: S') ++ hs :: []), List.cons_append, mvRight]
    have h2 : (shiftRTM W).run (S'.length + 2)
        ⟨StSh.seek, hs :: L1, c0, S' ++ hs :: []⟩
        = ⟨StSh.procH, S'.reverse ++ c0 :: hs :: L1, hs, []⟩ := by
      rw [walkHit (shiftRTM W) hs StSh.seek StSh.procH hs Dir.stay hneS hneS
        (fun g hg => dSeekOther W g hg) (dSeekHit W) S' hS' c0 hc0 (hs :: L1) []]
      rfl
    have h3 : (shiftRTM W).run (2 * W + 1)
        ⟨StSh.procH, a :: (t ++ hs :: L1), hs, []⟩
        = ⟨StSh.proc, t ++ hs :: L1, a, List.replicate W hz ++ [hs]⟩ :=
      iterFirst W hW StSh.procH hs (by intro h; cases h) (dProcH W hs) a (t ++ hs :: L1)
    have h4 := core W hW (a :: t) (by simp) hVs [hs] L1
    simp only [List.tail_cons, List.headD_cons] at h4
    have hchain : (shiftRTM W).run (1 + ((S'.length + 2) + ((2 * W + 1)
        + ((a :: t).length * (2 * W + 1)))))
        ⟨StSh.go, L1, hs, (c0 :: S') ++ hs :: []⟩
        = ⟨StSh.proc, L1, hs, List.replicate W hz ++ (c0 :: S') ++ [hs]⟩ := by
      rw [TM.run_add (M := shiftRTM W) 1 ((S'.length + 2) + ((2 * W + 1)
          + ((a :: t).length * (2 * W + 1)))), h1,
        TM.run_add (M := shiftRTM W) (S'.length + 2) ((2 * W + 1)
          + ((a :: t).length * (2 * W + 1))), h2,
        hleft,
        TM.run_add (M := shiftRTM W) (2 * W + 1) ((a :: t).length * (2 * W + 1)),
        h3, h4,
        show (a :: t).reverse = c0 :: S' from by rw [← hV, List.reverse_reverse]]
    rw [show (c0 :: S').length + 2 + ((c0 :: S').length + 1) * (2 * W + 1)
        = 1 + ((S'.length + 2) + ((2 * W + 1) + ((a :: t).length * (2 * W + 1)))) from by
      rw [show (c0 :: S').length = S'.length + 1 from rfl, hlen]
      ring]
    simpa using hchain

/-- **主规格**：`S` 整体右移 `W` 格（贴墙插 `W` 个 `hz`，收尾 `hs` 一起走）。 -/
theorem shiftRTM_run (W : ℕ) (hW : 1 ≤ W) (S : List ΓH) (L1 : List ΓH) (hS : hs ∉ S) :
    (shiftRTM W).run (shiftSteps W S) ⟨StSh.go, L1, hs, S ++ [hs]⟩
      = ⟨StSh.halt, L1, hs, List.replicate W hz ++ S ++ [hs]⟩ := by
  have hpre := shiftRTM_run_pre W hW S L1 hS
  have hneP : StSh.proc ≠ (shiftRTM W).accept := by intro h; cases h
  have hstep : (shiftRTM W).run 1 ⟨StSh.proc, L1, hs, List.replicate W hz ++ S ++ [hs]⟩
      = ⟨StSh.halt, L1, hs, List.replicate W hz ++ S ++ [hs]⟩ := by
    rw [stepOf (shiftRTM W) StSh.proc StSh.halt hs hs Dir.stay hneP hneP (dProcHit W) L1
      (List.replicate W hz ++ S ++ [hs]), mvStay]
  rw [shiftSteps,
    show S.length + 3 + (S.length + 1) * (2 * W + 1)
      = (S.length + 2 + (S.length + 1) * (2 * W + 1)) + 1 from by omega,
    TM.run_add (M := shiftRTM W) (S.length + 2 + (S.length + 1) * (2 * W + 1)) 1, hpre, hstep]

/-- 停机前一步（`shiftSteps` 的倒数一步）状态是 `proc`。 -/
theorem shiftRTM_run_prev (W : ℕ) (hW : 1 ≤ W) (S : List ΓH) (L1 : List ΓH) (hS : hs ∉ S) :
    ((shiftRTM W).run (S.length + 2 + (S.length + 1) * (2 * W + 1))
      ⟨StSh.go, L1, hs, S ++ [hs]⟩).state = StSh.proc := by
  rw [shiftRTM_run_pre W hW S L1 hS]

/-- **安全**：`shiftSteps` 步内不进 `halt`（`accept` = `reject` = `halt`）。 -/
theorem shiftRTM_safe (W : ℕ) (hW : 1 ≤ W) (S : List ΓH) (L1 : List ΓH) (hS : hs ∉ S) :
    ∀ j < shiftSteps W S,
      ((shiftRTM W).run j ⟨StSh.go, L1, hs, S ++ [hs]⟩).state ≠ StSh.halt := by
  have hprev := shiftRTM_run_prev W hW S L1 hS
  have hnh : ¬ (shiftRTM W).halted
      ((shiftRTM W).run (S.length + 2 + (S.length + 1) * (2 * W + 1))
        ⟨StSh.go, L1, hs, S ++ [hs]⟩) := by
    unfold TM.halted
    rw [hprev]
    exact fun h => h.elim (by intro hh; cases hh) (by intro hh; cases hh)
  intro j hj
  have hle : j ≤ S.length + 2 + (S.length + 1) * (2 * W + 1) := by
    rw [shiftSteps] at hj; omega
  exact fun h => TM.not_halted_run_le (shiftRTM W) hle hnh (Or.inl h)

/-! ## 7. 实测（`decide`：直接跑转移表，逐字对终态） -/

/-- `W=4`、`S=[]`：贴墙补 4 个 `hz`（终态只有原墙 `hs` 挪到末尾）。 -/
example : (shiftRTM 4).run 12 ⟨StSh.go, [], hs, [hs]⟩
    = ⟨StSh.halt, [], hs, [hz, hz, hz, hz, hs]⟩ := by decide

/-- `W=4`、`S=[hz]`（尾部全是空白也要留 `W` 格）。 -/
example : (shiftRTM 4).run 22 ⟨StSh.go, [], hs, [hz, hs]⟩
    = ⟨StSh.halt, [], hs, [hz, hz, hz, hz, hz, hs]⟩ := by decide

/-- `W=1`、`S=[ho,hz,hm]`：一次退一格。 -/
example : (shiftRTM 1).run 18 ⟨StSh.go, [], hs, [ho, hz, hm, hs]⟩
    = ⟨StSh.halt, [], hs, [hz, ho, hz, hm, hs]⟩ := by decide

/-- 左边距非空（`L1=[hz,hm]`）也要原样不动。 -/
example : (shiftRTM 2).run 14 ⟨StSh.go, [hz, hm], hs, [ho, hs]⟩
    = ⟨StSh.halt, [hz, hm], hs, [hz, hz, ho, hs]⟩ := by decide

/-- `W=4`、`S` 里含头标 `6`、`hm`、`ho`、`hz`（`|S|=10`，共 112 步）。 -/
example : (shiftRTM 4).run 112
    ⟨StSh.go, [], hs, [(6 : ΓH), ho, ho, ho, hz, hz, ho, hz, hm, ho, hs]⟩
    = ⟨StSh.halt, [], hs,
        [hz, hz, hz, hz, (6 : ΓH), ho, ho, ho, hz, hz, ho, hz, hm, ho, hs]⟩ := by decide

/-- 闭式与实测步数一致：`|S|=10, W=4` ⇒ `10+3+11*9 = 112`。 -/
example : shiftSteps 4 [(6 : ΓH), ho, ho, ho, hz, hz, ho, hz, hm, ho] = 112 := by decide

end ShiftTM
end PvsNP
