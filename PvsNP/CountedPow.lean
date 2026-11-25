import PvsNP.Counted
import PvsNP.PowCycle

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option linter.dupNamespace false
set_option linter.unusedVariables false

/-!
# 幂打印机（brick 3）：带步数的版本

`PowCycle.lean` 只给「能跑到」；这里把每一块都换成 `TM.RunWithin`，
步数一律用**宽松但可加**的上界（多给常数倍、多给 `m²` 都不心疼）。

| 砖 | 步数 |
|---|---|
| `walkLeft1_within` / `walkLeft1Blank_within` | `zs.length + 1` |
| `walkRight2/3/5_within` | `R.length + 1` |
| `resetSweep_within` | `zs.length + 1` |
| `scanTo1_within` / `scanToH_within` | `zs.length + 2` |
| `passGen_within` | `2*zs.length + 5` |
| `pass_within` | `4*i + 5` |
| `passIter_within` | `2*j*j + 3*j` |
| `exitScan_within` / `exitReset_within` | `4*i + 3` |
| `exit_within` | `8*i + 6` |
| `round_within` | `2*k*k + 11*k + 6` |
| `rounds_within` | `m * (2*B*B + 11*B + 6)`，`B = blk m b` |
| `finish_within` | `2*k*k + 5*k + 3` |

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace PowCounted
open PvsNP.PowProof

/-! ## 组合子 -/

theorem rw_zero {c : Cfg PowQ Γ₅} : powTM.RunWithin 0 c c := TM.runWithin_zero (M := powTM)

theorem rw_one {c c' : Cfg PowQ Γ₅} (h : powTM.step c = c') : powTM.RunWithin 1 c c' :=
  ⟨1, le_rfl, Eq.trans (by rfl : powTM.run 1 c = powTM.step c) h⟩

theorem rw_trans {P Q : ℕ} {c c' c'' : Cfg PowQ Γ₅}
    (h1 : powTM.RunWithin P c c') (h2 : powTM.RunWithin Q c' c'') :
    powTM.RunWithin (P + Q) c c'' :=
  TM.RunWithin.trans (M := powTM) h1 h2

theorem rw_mono {P P' : ℕ} {c c' : Cfg PowQ Γ₅}
    (h : powTM.RunWithin P c c') (hP : P ≤ P') : powTM.RunWithin P' c c' :=
  TM.RunWithin.mono (M := powTM) h hP

/-! ## 单步砖 -/

/-- 状态 1 往左扫一步（标记符号）。 -/
theorem step1_markL_within {g : Γ₅} (hg : g = cX ∨ g = cC) (l r : List Γ₅) :
    powTM.RunWithin 1 (Cfg.mk ⟨1, by decide⟩ l g r)
      (match l with
        | [] => Cfg.mk ⟨1, by decide⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b (g :: r)) :=
  rw_one (step1_markL hg l r)

/-! ## 左扫 -/

/-- 状态 1 往左扫过一串标记，停在任意符号 `x` 上。 -/
theorem walkLeft1_within (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (x : Γ₅) (L0 R : List Γ₅) (g : Γ₅),
      (g = cX ∨ g = cC) →
      powTM.RunWithin (zs.length + 1)
        (Cfg.mk ⟨1, by decide⟩ (zs ++ x :: L0) g R)
        (Cfg.mk ⟨1, by decide⟩ L0 x (zs.reverse ++ g :: R)) := by
  induction zs with
  | nil =>
    intro _ x L0 R g hg
    simpa using rw_one (step1_markL hg (x :: L0) R)
  | cons y ys ih =>
    intro hM x L0 R g hg
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hstep : powTM.RunWithin 1
        (Cfg.mk ⟨1, by decide⟩ ((y :: ys) ++ x :: L0) g R)
        (Cfg.mk ⟨1, by decide⟩ (ys ++ x :: L0) y (g :: R)) :=
      rw_one (step1_markL hg (y :: (ys ++ x :: L0)) R)
    have hbud : 1 + (ys.length + 1) ≤ (y :: ys).length + 1 := by simp; omega
    simpa [List.reverse_cons, List.append_assoc] using
      rw_mono (rw_trans hstep (ih hys x L0 (g :: R) y hy)) hbud

/-- 状态 1 往左扫过一串标记，一直扫到最左端空白。 -/
theorem walkLeft1Blank_within (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (R : List Γ₅) (g : Γ₅), (g = cX ∨ g = cC) →
      powTM.RunWithin (zs.length + 1)
        (Cfg.mk ⟨1, by decide⟩ zs g R)
        (Cfg.mk ⟨1, by decide⟩ [] 0 (zs.reverse ++ g :: R)) := by
  induction zs with
  | nil =>
    intro _ R g hg
    simpa using rw_one (step1_markL hg [] R)
  | cons y ys ih =>
    intro hM R g hg
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hstep : powTM.RunWithin 1
        (Cfg.mk ⟨1, by decide⟩ (y :: ys) g R)
        (Cfg.mk ⟨1, by decide⟩ ys y (g :: R)) :=
      rw_one (step1_markL hg (y :: ys) R)
    have hbud : 1 + (ys.length + 1) ≤ (y :: ys).length + 1 := by simp; omega
    simpa [List.reverse_cons, List.append_assoc] using
      rw_mono (rw_trans hstep (ih hys (g :: R) y hy)) hbud

/-! ## 右扫 -/

/-- 状态 `s` 往右扫：跨完 `R`（全非空白），停在后面的空白上。 -/
theorem walkRightB_within {s : PowQ}
    (hstep : ∀ (l : List Γ₅) (g : Γ₅) (r : List Γ₅), g ≠ 0 →
      powTM.RunWithin 1 (Cfg.mk s l g r) (Cfg.mk s (g :: l) (r.headD 0) r.tail))
    (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      powTM.RunWithin (R.length + 1)
        (Cfg.mk s L g (R ++ [0])) (Cfg.mk s (R.reverse ++ g :: L) 0 []) := by
  induction R with
  | nil =>
    intro _ L g hg
    simpa using hstep L g [0] hg
  | cons x xs ih =>
    intro hR L g hg
    have hx0 : x ≠ 0 := hR x (by simp)
    have hxs0 : ∀ y ∈ xs, y ≠ 0 := fun y hy => hR y (by simp [hy])
    have hstep1 : powTM.RunWithin 1 (Cfg.mk s L g ((x :: xs) ++ [0]))
        (Cfg.mk s (g :: L) x (xs ++ [0])) :=
      hstep L g ((x :: xs) ++ [0]) hg
    have hbud : 1 + (xs.length + 1) ≤ (x :: xs).length + 1 := by simp; omega
    simpa [List.reverse_cons, List.append_assoc] using
      rw_mono (rw_trans hstep1 (ih hxs0 (g :: L) x hx0)) hbud

/-- 状态 2 往右扫的实例。 -/
theorem walkRight2_within (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      powTM.RunWithin (R.length + 1)
        (Cfg.mk ⟨2, by decide⟩ L g (R ++ [0]))
        (Cfg.mk ⟨2, by decide⟩ (R.reverse ++ g :: L) 0 []) :=
  walkRightB_within (s := ⟨2, by decide⟩) (fun l g r hg => rw_one (PowStep.step2_right hg l r)) R

/-- 状态 3 往右扫的实例。 -/
theorem walkRight3_within (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      powTM.RunWithin (R.length + 1)
        (Cfg.mk ⟨3, by decide⟩ L g (R ++ [0]))
        (Cfg.mk ⟨3, by decide⟩ (R.reverse ++ g :: L) 0 []) :=
  walkRightB_within (s := ⟨3, by decide⟩) (fun l g r hg => rw_one (PowStep.step3_right hg l r)) R

/-- 状态 5 往右扫的实例。 -/
theorem walkRight5_within (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      powTM.RunWithin (R.length + 1)
        (Cfg.mk ⟨5, by decide⟩ L g (R ++ [0]))
        (Cfg.mk ⟨5, by decide⟩ (R.reverse ++ g :: L) 0 []) :=
  walkRightB_within (s := ⟨5, by decide⟩) (fun l g r hg => rw_one (PowStep.step5_right hg l r)) R

/-! ## 复位 -/

/-- 状态 4 复位：往左把一串标记改回 `1`，停在最近的 `H` 上。 -/
theorem resetSweep_within (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (L0 R : List Γ₅) (g : Γ₅), (g = cX ∨ g = cC) →
      powTM.RunWithin (zs.length + 1)
        (Cfg.mk ⟨4, by decide⟩ (zs ++ cH :: L0) g R)
        (Cfg.mk ⟨4, by decide⟩ L0 cH (List.replicate (zs.length + 1) c1 ++ R)) := by
  induction zs with
  | nil =>
    intro _ L0 R g hg
    have hstep : powTM.step (Cfg.mk ⟨4, by decide⟩ (cH :: L0) g R)
        = (match cH :: L0 with
            | [] => Cfg.mk ⟨4, by decide⟩ [] 0 (c1 :: R)
            | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b (c1 :: R)) := by
      rcases hg with h | h
      · rw [h]; exact PowStep.step4_X (cH :: L0) R
      · rw [h]; exact PowStep.step4_C (cH :: L0) R
    simpa using rw_one hstep
  | cons y ys ih =>
    intro hM L0 R g hg
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hstep : powTM.step (Cfg.mk ⟨4, by decide⟩ ((y :: ys) ++ cH :: L0) g R)
        = (match (y :: ys) ++ cH :: L0 with
            | [] => Cfg.mk ⟨4, by decide⟩ [] 0 (c1 :: R)
            | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b (c1 :: R)) := by
      rcases hg with h | h
      · rw [h]; exact PowStep.step4_X ((y :: ys) ++ cH :: L0) R
      · rw [h]; exact PowStep.step4_C ((y :: ys) ++ cH :: L0) R
    have hstep' : powTM.RunWithin 1 (Cfg.mk ⟨4, by decide⟩ ((y :: ys) ++ cH :: L0) g R)
        (Cfg.mk ⟨4, by decide⟩ (ys ++ cH :: L0) y (c1 :: R)) := by
      simpa using rw_one hstep
    have hlen : (y :: ys).length + 1 = (ys.length + 1) + 1 := by simp
    rw [hlen]
    have hbud : 1 + (ys.length + 1) ≤ (ys.length + 1) + 1 := by omega
    simpa [List.replicate_succ', List.append_assoc] using
      rw_mono (rw_trans hstep' (ih hys L0 (c1 :: R) y hy)) hbud

/-! ## 扫到 `1` / 一趟 -/

/-- 从一轮开头扫到最近的 `1`。 -/
theorem scanTo1_within (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (j s : ℕ),
      powTM.RunWithin (zs.length + 2)
        (Cfg.mk ⟨0, by decide⟩ (zs ++ List.replicate (j + 1) c1 ++ List.replicate s cH) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (List.replicate j c1 ++ List.replicate s cH) c1
          (zs.reverse ++ [0])) := by
  intro hM j s
  cases zs with
  | nil =>
    have hs := rw_one (PowStep.step0 (c1 :: (List.replicate j c1 ++ List.replicate s cH)) 0 ([] : List Γ₅))
    simpa [List.replicate_succ] using rw_mono hs (by simp)
  | cons y ys =>
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hs1 : powTM.RunWithin 1
        (Cfg.mk ⟨0, by decide⟩ ((y :: ys) ++ List.replicate (j + 1) c1 ++ List.replicate s cH) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (ys ++ List.replicate (j + 1) c1 ++ List.replicate s cH) y [0]) :=
      rw_one (PowStep.step0 (y :: (ys ++ List.replicate (j + 1) c1 ++ List.replicate s cH)) 0 [])
    have hs2 := walkLeft1_within ys hys c1 (List.replicate j c1 ++ List.replicate s cH) [0] y hy
    have hbud : 1 + (ys.length + 1) ≤ (y :: ys).length + 2 := by simp; omega
    simpa [List.replicate_succ, List.reverse_cons, List.append_assoc] using
      rw_mono (rw_trans (by simpa [List.replicate_succ, List.append_assoc] using hs1) hs2) hbud

/-- **一趟**：消费一个 `1`，`X` 和 `C` 各加一个。 -/
theorem passGen_within (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (j s : ℕ),
      powTM.RunWithin (2 * zs.length + 5)
        (Cfg.mk ⟨0, by decide⟩ (zs ++ List.replicate (j + 1) c1 ++ List.replicate s cH) 0 [])
        (Cfg.mk ⟨0, by decide⟩ (cC :: (zs ++ [cX]) ++ List.replicate j c1 ++ List.replicate s cH) 0 []) := by
  intro hM j s
  have hmark := rw_trans (scanTo1_within zs hM j s)
    (rw_one (PowStep.step1_one (List.replicate j c1 ++ List.replicate s cH) (zs.reverse ++ [0])))
  cases zs with
  | nil =>
    have hnil : (([].reverse : List Γ₅) ++ ([(0 : Γ₅)])).headD (0 : Γ₅) = (0 : Γ₅) := rfl
    have hnil2 : (([].reverse : List Γ₅) ++ ([(0 : Γ₅)])).tail = ([] : List Γ₅) := rfl
    rw [hnil, hnil2] at hmark
    have hfin := rw_one (PowStep.step2_blank (cX :: (List.replicate j c1 ++ List.replicate s cH)) ([] : List Γ₅))
    refine rw_mono (rw_trans (by simpa using hmark) hfin) ?_
    simp
  | cons y ys =>
    have hne : ((y :: ys) : List Γ₅).reverse ≠ [] := by simp
    obtain ⟨g, zs', hzsq⟩ := List.exists_cons_of_ne_nil hne
    have hg : g = cX ∨ g = cC := by
      have hmem : g ∈ ((y :: ys) : List Γ₅) := by
        rw [← List.mem_reverse, hzsq]; simp
      exact hM g hmem
    have hg0 : g ≠ 0 := by rcases hg with h | h <;> rw [h] <;> decide
    have hzs'0 : ∀ x ∈ zs', x ≠ 0 := by
      intro x hx
      have hmem : x ∈ ((y :: ys) : List Γ₅) := by
        rw [← List.mem_reverse, hzsq]; simp [hx]
      rcases hM x hmem with h | h <;> rw [h] <;> decide
    have hMform : ((y :: ys) : List Γ₅).reverse ++ [0] = g :: (zs' ++ [0]) := by
      rw [hzsq]; rfl
    rw [hMform] at hmark
    have hwalk := walkRight2_within zs' hzs'0 (cX :: (List.replicate j c1 ++ List.replicate s cH)) g hg0
    have h2 : zs'.reverse ++ [g] = ((y :: ys) : List Γ₅) := by
      have h3 : ((g :: zs') : List Γ₅).reverse = zs'.reverse ++ [g] := List.reverse_cons
      rw [← h3, ← hzsq, List.reverse_reverse]
    have hrev : zs'.reverse ++ g :: (cX :: (List.replicate j c1 ++ List.replicate s cH))
        = (y :: ys) ++ cX :: (List.replicate j c1 ++ List.replicate s cH) := by
      rw [show g :: (cX :: (List.replicate j c1 ++ List.replicate s cH))
          = [g] ++ cX :: (List.replicate j c1 ++ List.replicate s cH) from rfl]
      rw [← List.append_assoc, h2]
    rw [hrev] at hwalk
    have hfin := rw_one (PowStep.step2_blank
      ((y :: ys) ++ cX :: (List.replicate j c1 ++ List.replicate s cH)) ([] : List Γ₅))
    have hzl : zs'.length = ys.length := by
      have := congrArg List.length hzsq
      simp at this
      omega
    have hbud : ((y :: ys).length + 2 + 1) + (zs'.length + 1) + 1 ≤ 2 * (y :: ys).length + 5 := by
      rw [hzl]; simp; omega
    simpa using rw_mono (rw_trans (rw_trans hmark hwalk) hfin) hbud

/-- **一趟**（`Pcfg` 版）：`Pcfg s (k+1) i → Pcfg s k (i+1)`。 -/
theorem pass_within (s k i : ℕ) :
    powTM.RunWithin (4 * i + 5) (Pcfg s (k + 1) i) (Pcfg s k (i + 1)) := by
  have hM : ∀ y ∈ marks i, y = cX ∨ y = cC := marks_clean i
  have h := passGen_within (marks i) hM k s
  have hb : 2 * (marks i).length + 5 ≤ 4 * i + 5 := by
    simp [marks]
    omega
  unfold Pcfg
  rw [marks_succ i]
  exact rw_mono h hb

/-- **跑 `k` 趟**：`Pcfg s k 0 → Pcfg s 0 k`。 -/
theorem passIter_within (s k : ℕ) : ∀ j, j ≤ k →
    powTM.RunWithin (2 * j * j + 3 * j) (Pcfg s k 0) (Pcfg s (k - j) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using (rw_zero : powTM.RunWithin 0 (Pcfg s k 0) (Pcfg s k 0))
  | succ n ih =>
    intro hj
    have hn : n ≤ k := by omega
    have h1 := ih hn
    have h2 := pass_within s (k - n - 1) n
    have he : k - n = (k - n - 1) + 1 := by omega
    rw [he] at h1
    have h3 := rw_trans h1 h2
    have hbud : 2 * n * n + 3 * n + (4 * n + 5) ≤ 2 * (n + 1) * (n + 1) + 3 * (n + 1) := by
      ring_nf
      omega
    rw [show k - (n + 1) = k - n - 1 from by omega]
    exact rw_mono h3 hbud

/-! ## 扫到 `H` -/

/-- 从一轮开头扫到最近的 `H`（此时块已空）。 -/
theorem scanToH_within (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (t : ℕ),
      powTM.RunWithin (zs.length + 2)
        (Cfg.mk ⟨0, by decide⟩ (zs ++ List.replicate (t + 1) cH) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (List.replicate t cH) cH (zs.reverse ++ [(0 : Γ₅)])) := by
  intro hM t
  cases zs with
  | nil =>
    have hs : powTM.step (Cfg.mk ⟨0, by decide⟩ (List.replicate (t + 1) cH) 0 [])
        = (match List.replicate (t + 1) cH with
            | [] => Cfg.mk ⟨1, by decide⟩ [] 0 ((0 : Γ₅) :: [])
            | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
      PowStep.step0 _ 0 _
    simpa [List.replicate_succ] using rw_mono (rw_one hs) (by simp)
  | cons y ys =>
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hs1 : powTM.RunWithin 1 (Cfg.mk ⟨0, by decide⟩ ((y :: ys) ++ List.replicate (t + 1) cH) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (ys ++ List.replicate (t + 1) cH) y [(0 : Γ₅)]) := by
      have hs : powTM.step (Cfg.mk ⟨0, by decide⟩ ((y :: ys) ++ List.replicate (t + 1) cH) 0 [])
          = (match (y :: ys) ++ List.replicate (t + 1) cH with
              | [] => Cfg.mk ⟨1, by decide⟩ [] 0 ((0 : Γ₅) :: [])
              | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
        PowStep.step0 _ 0 _
      simpa using rw_one hs
    have hs2 := walkLeft1_within ys hys cH (List.replicate t cH) [(0 : Γ₅)] y hy
    have hbud : 1 + (ys.length + 1) ≤ (y :: ys).length + 2 := by simp; omega
    simpa [List.replicate_succ, List.reverse_cons, List.append_assoc] using
      rw_mono (rw_trans (by simpa [List.replicate_succ, List.append_assoc] using hs1) hs2) hbud

/-! ## 一轮：扫描段 + 复位段 -/

/-- 扫描段：一轮开头 → 撞到 `H` 后跑到最右端（状态 3）。 -/
theorem exitScan_within (t i : ℕ) :
    powTM.RunWithin (4 * i + 3) (Pcfg (t + 1) 0 i)
      (Cfg.mk ⟨3, by decide⟩ (marks i ++ List.replicate (t + 1) cH) 0 []) := by
  have h0 : powTM.RunWithin ((marks i).length + 2) (Pcfg (t + 1) 0 i)
      (Cfg.mk ⟨1, by decide⟩ (List.replicate t cH) cH (Mx i)) := by
    have hz : Pcfg (t + 1) 0 i
        = Cfg.mk ⟨0, by decide⟩ (marks i ++ List.replicate (t + 1) cH) 0 [] := by
      unfold Pcfg
      simp
    rw [hz]
    have hsc := scanToH_within (marks i) (marks_clean i) t
    rw [← Mx_eq i] at hsc
    exact hsc
  cases i with
  | zero =>
    have h1 := rw_one (PowStep.step1_H (List.replicate t cH) (Mx 0))
    refine rw_mono (by simpa [Mx_zero, List.replicate_succ, marks] using rw_trans h0 h1) ?_
    simp
  | succ j =>
    have h1 : powTM.RunWithin 1 (Cfg.mk ⟨1, by decide⟩ (List.replicate t cH) cH (Mx (j + 1)))
        (Cfg.mk ⟨3, by decide⟩ (cH :: List.replicate t cH) cX
          (List.replicate j cX ++ List.replicate (j + 1) cC ++ [(0 : Γ₅)])) := by
      simpa [Mx_succ] using rw_one (PowStep.step1_H (List.replicate t cH) (Mx (j + 1)))
    have h2 := walkRight3_within (List.replicate j cX ++ List.replicate (j + 1) cC)
      (fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with h | h
        · rw [List.eq_of_mem_replicate h]; decide
        · rw [List.eq_of_mem_replicate h]; decide)
      (cH :: List.replicate t cH) cX (by decide)
    have hconv : Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨3, by decide⟩
          (marks (j + 1) ++ List.replicate (t + 1) cH) 0 []
        = Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨3, by decide⟩
          (List.replicate (j + 1) cC ++ List.replicate j cX ++ cX :: cH :: List.replicate t cH) 0 [] := by
      simp only [marks, List.append_assoc, List.replicate_succ, List.cons_append, rep_cons_shift]
    have hbud : ((marks (j + 1)).length + 2) + 1
        + ((List.replicate j cX ++ List.replicate (j + 1) cC).length + 1) ≤ 4 * (j + 1) + 3 := by
      simp [marks, List.length_append]
      omega
    have hres : powTM.RunWithin (4 * (j + 1) + 3) (Pcfg (t + 1) 0 (j + 1))
        (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨3, by decide⟩
          (List.replicate (j + 1) cC ++ List.replicate j cX ++ cX :: cH :: List.replicate t cH) 0 []) := by
      simpa [List.reverse_append, List.append_assoc, rep_cons_shift] using
        rw_mono (rw_trans (rw_trans h0 h1) h2) hbud
    rw [hconv]
    exact hres

/-- 复位段：状态 3 在最右端 → 消费一个 `H`、回到一轮开头。 -/
theorem exitReset_within (t i : ℕ) :
    powTM.RunWithin (4 * i + 3)
      (Cfg.mk ⟨3, by decide⟩ (marks i ++ List.replicate (t + 1) cH) 0 [])
      (Pcfg t (2 * i + 1) 0) := by
  cases i with
  | zero =>
    have h1 : powTM.RunWithin 1 (Cfg.mk ⟨3, by decide⟩ (marks 0 ++ List.replicate (t + 1) cH) 0 [])
        (Cfg.mk ⟨4, by decide⟩ (List.replicate t cH) cH [(0 : Γ₅)]) := by
      have hs : powTM.step (Cfg.mk ⟨3, by decide⟩ (marks 0 ++ List.replicate (t + 1) cH) 0 [])
          = (match marks 0 ++ List.replicate (t + 1) cH with
              | [] => Cfg.mk ⟨4, by decide⟩ [] 0 ((0 : Γ₅) :: [])
              | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
        PowStep.step3_blank _ _
      simpa [marks, List.replicate_succ] using rw_one hs
    have h2 : powTM.RunWithin 1 (Cfg.mk ⟨4, by decide⟩ (List.replicate t cH) cH [(0 : Γ₅)])
        (Cfg.mk ⟨5, by decide⟩ (c1 :: List.replicate t cH) 0 []) := by
      simpa using rw_one (PowStep.step4_H (List.replicate t cH) [(0 : Γ₅)])
    have h3 : powTM.RunWithin 1 (Cfg.mk ⟨5, by decide⟩ (c1 :: List.replicate t cH) 0 [])
        (Pcfg t (2 * 0 + 1) 0) := by
      have hs := rw_one (PowStep.step5_blank (c1 :: List.replicate t cH) [])
      simpa [Pcfg, marks, List.replicate_succ] using hs
    refine rw_mono (rw_trans h1 (rw_trans h2 h3)) ?_
    simp
  | succ j =>
    have h1 : powTM.RunWithin 1 (Cfg.mk ⟨3, by decide⟩ (marks (j + 1) ++ List.replicate (t + 1) cH) 0 [])
        (Cfg.mk ⟨4, by decide⟩
          ((List.replicate j cC ++ List.replicate (j + 1) cX) ++ cH :: List.replicate t cH) cC [(0 : Γ₅)]) := by
      have hs : powTM.step (Cfg.mk ⟨3, by decide⟩ (marks (j + 1) ++ List.replicate (t + 1) cH) 0 [])
          = (match marks (j + 1) ++ List.replicate (t + 1) cH with
              | [] => Cfg.mk ⟨4, by decide⟩ [] 0 ((0 : Γ₅) :: [])
              | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
        PowStep.step3_blank _ _
      simpa [marks, List.replicate_succ, List.append_assoc] using rw_one hs
    have h2 : powTM.RunWithin (2 * (j + 1))
        (Cfg.mk ⟨4, by decide⟩
          ((List.replicate j cC ++ List.replicate (j + 1) cX) ++ cH :: List.replicate t cH) cC [(0 : Γ₅)])
        (Cfg.mk ⟨4, by decide⟩ (List.replicate t cH) cH (List.replicate (2 * (j + 1)) c1 ++ [(0 : Γ₅)])) := by
      have hs := resetSweep_within (List.replicate j cC ++ List.replicate (j + 1) cX)
        (fun y hy => by
          simp only [List.mem_append] at hy
          rcases hy with h | h
          · exact Or.inr (List.eq_of_mem_replicate h)
          · exact Or.inl (List.eq_of_mem_replicate h))
        (List.replicate t cH) [(0 : Γ₅)] cC (Or.inr rfl)
      have hlen : (List.replicate j cC ++ List.replicate (j + 1) cX).length + 1 = 2 * (j + 1) := by
        simp
        omega
      rw [hlen] at hs
      exact hs
    have h3 : powTM.RunWithin 1
        (Cfg.mk ⟨4, by decide⟩ (List.replicate t cH) cH (List.replicate (2 * (j + 1)) c1 ++ [(0 : Γ₅)]))
        (Cfg.mk ⟨5, by decide⟩ (c1 :: List.replicate t cH) c1
          (List.replicate (2 * (j + 1) - 1) c1 ++ [(0 : Γ₅)])) := by
      have hs := rw_one (PowStep.step4_H (List.replicate t cH) (List.replicate (2 * (j + 1)) c1 ++ [(0 : Γ₅)]))
      rw [show 2 * (j + 1) = (2 * (j + 1) - 1) + 1 from by omega, List.replicate_succ] at hs
      exact hs
    have h4 : powTM.RunWithin ((List.replicate (2 * (j + 1) - 1) c1).length + 1)
        (Cfg.mk ⟨5, by decide⟩ (c1 :: List.replicate t cH) c1 (List.replicate (2 * (j + 1) - 1) c1 ++ [(0 : Γ₅)]))
        (Cfg.mk ⟨5, by decide⟩ (List.replicate (2 * (j + 1) - 1) c1 ++ c1 :: c1 :: List.replicate t cH) 0 []) := by
      have hs := walkRight5_within (List.replicate (2 * (j + 1) - 1) c1)
        (fun x hx => by rw [List.eq_of_mem_replicate hx]; decide)
        (c1 :: List.replicate t cH) c1 (by decide)
      simpa [List.reverse_append, List.append_assoc, rep_cons_shift] using hs
    have h5 : powTM.RunWithin 1
        (Cfg.mk ⟨5, by decide⟩ (List.replicate (2 * (j + 1) - 1) c1 ++ c1 :: c1 :: List.replicate t cH) 0 [])
        (Pcfg t (2 * (j + 1) + 1) 0) := by
      have hs := rw_one (PowStep.step5_blank
        (List.replicate (2 * (j + 1) - 1) c1 ++ c1 :: c1 :: List.replicate t cH) [])
      have hrep : Pcfg t (2 * (j + 1) + 1) 0
          = Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨0, by decide⟩
            (List.replicate (2 * (j + 1) - 1) c1 ++ c1 :: c1 :: List.replicate t cH) 0 [] := by
        unfold Pcfg
        simp only [marks, List.replicate_zero, List.nil_append]
        rw [show 2 * (j + 1) + 1 = (2 * (j + 1) - 1) + 1 + 1 from by omega,
          List.replicate_succ', List.replicate_succ']
        simp [List.append_assoc, List.singleton_append]
      simpa [hrep] using hs
    have hbud : 1 + (2 * (j + 1) + (1 + ((List.replicate (2 * (j + 1) - 1) c1).length + 1 + 1)))
        ≤ 4 * (j + 1) + 3 := by
      simp [List.length_append]
      omega
    exact rw_mono (rw_trans h1 (rw_trans h2 (rw_trans h3 (rw_trans h4 h5)))) hbud

/-- 一轮：`Pcfg (t+1) k 0 → Pcfg t (2k+1) 0`。 -/
theorem exit_within (t i : ℕ) :
    powTM.RunWithin (8 * i + 6) (Pcfg (t + 1) 0 i) (Pcfg t (2 * i + 1) 0) := by
  have hbud : (4 * i + 3) + (4 * i + 3) ≤ 8 * i + 6 := by omega
  exact rw_mono (rw_trans (exitScan_within t i) (exitReset_within t i)) hbud

/-- 一整轮：`Pcfg (t+1) k 0 → Pcfg t (2k+1) 0`。 -/
theorem round_within (t k : ℕ) :
    powTM.RunWithin (2 * k * k + 11 * k + 6) (Pcfg (t + 1) k 0) (Pcfg t (2 * k + 1) 0) := by
  have h1 : powTM.RunWithin (2 * k * k + 3 * k) (Pcfg (t + 1) k 0) (Pcfg (t + 1) 0 k) := by
    simpa using passIter_within (t + 1) k k (le_refl k)
  have h2 := exit_within t k
  have hbud : 2 * k * k + 3 * k + (8 * k + 6) ≤ 2 * k * k + 11 * k + 6 := by omega
  exact rw_mono (rw_trans h1 h2) hbud

/-- 跑满 `m` 轮：`m * (2B² + 11B + 6)` 步，`B = blk m b`。 -/
theorem rounds_within (m b : ℕ) :
    powTM.RunWithin (m * (2 * blk m b * blk m b + 11 * blk m b + 6))
      (Pcfg m b 0) (Pcfg 0 (blk m b) 0) := by
  induction m generalizing b with
  | zero =>
    simp only [blk_zero]
    simpa using (rw_zero : powTM.RunWithin 0 (Pcfg 0 b 0) (Pcfg 0 b 0))
  | succ m ih =>
    have h1 := round_within m b
    have h2 := ih (2 * b + 1)
    rw [blk_succ] at h2
    have hb : b ≤ blk (m + 1) b := by
      unfold blk
      have hge : b + 1 ≤ 2 ^ (m + 1) * (b + 1) := by
        have hpos : 0 < 2 ^ (m + 1) := pow_pos (by decide : 0 < 2) (m + 1)
        have h1le : 1 ≤ 2 ^ (m + 1) := hpos
        calc b + 1 = 1 * (b + 1) := by rw [Nat.one_mul]
          _ ≤ 2 ^ (m + 1) * (b + 1) := Nat.mul_le_mul_right _ h1le
      omega
    have hbb : 2 * b * b ≤ 2 * blk (m + 1) b * blk (m + 1) b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hb
    have hstep : 2 * b * b + 11 * b + 6
        ≤ 2 * blk (m + 1) b * blk (m + 1) b + 11 * blk (m + 1) b + 6 := by omega
    have hbud : (2 * b * b + 11 * b + 6)
        + m * (2 * blk (m + 1) b * blk (m + 1) b + 11 * blk (m + 1) b + 6)
        ≤ (m + 1) * (2 * blk (m + 1) b * blk (m + 1) b + 11 * blk (m + 1) b + 6) := by
      have hEq : (m + 1) * (2 * blk (m + 1) b * blk (m + 1) b + 11 * blk (m + 1) b + 6)
          = m * (2 * blk (m + 1) b * blk (m + 1) b + 11 * blk (m + 1) b + 6)
            + (2 * blk (m + 1) b * blk (m + 1) b + 11 * blk (m + 1) b + 6) := by ring
      rw [hEq]
      omega
    exact rw_mono (rw_trans h1 h2) hbud

/-! ## 收尾 -/

/-- 收尾：计数器空了以后把标记全部扫完就接受。 -/
theorem finish_within (k : ℕ) :
    ∃ c, powTM.RunWithin (2 * k * k + 5 * k + 3) (Pcfg 0 k 0) c ∧
      c.state = ⟨6, by decide⟩ ∧ uc (content c) = 2 * k := by
  cases k with
  | zero =>
    have hP : Pcfg 0 0 0 = Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨0, by decide⟩ [] (0 : Γ₅) [] := by
      simp [Pcfg, marks]
    have hs : powTM.RunWithin 1 (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨0, by decide⟩ [] (0 : Γ₅) [])
        (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨1, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)]) := by
      simpa using rw_one (PowStep.step0 [] (0 : Γ₅) [])
    have hb : powTM.RunWithin 1 (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨1, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)])
        (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨6, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)]) := by
      simpa using rw_one (PowStep.step1_blank [] [(0 : Γ₅)])
    have hrun : powTM.RunWithin (2 * 0 * 0 + 5 * 0 + 3) (Pcfg 0 0 0)
        (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨6, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)]) := by
      rw [hP]
      exact rw_mono (rw_trans hs hb) (by simp)
    exact ⟨_, hrun, rfl,
      by simp [uc, content, c1, cX, cC, List.count_cons, List.count_nil]⟩
  | succ j =>
    have h1 := passIter_within 0 (j + 1) (j + 1) (le_refl (j + 1))
    simp only [Nat.sub_self] at h1
    have hP : Pcfg 0 0 (j + 1) = Cfg.mk ⟨0, by decide⟩ (marks (j + 1)) 0 [] := by
      unfold Pcfg
      simp
    rw [hP] at h1
    have h2 : powTM.RunWithin 1 (Cfg.mk ⟨0, by decide⟩ (marks (j + 1)) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (List.replicate j cC ++ List.replicate (j + 1) cX) cC [(0 : Γ₅)]) := by
      have hs : powTM.step (Cfg.mk ⟨0, by decide⟩ (marks (j + 1)) 0 [])
          = (match marks (j + 1) with
              | [] => Cfg.mk ⟨1, by decide⟩ [] 0 ((0 : Γ₅) :: [])
              | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
        PowStep.step0 _ 0 _
      simpa [marks, List.replicate_succ, List.append_assoc] using rw_one hs
    have h3 : powTM.RunWithin ((List.replicate j cC ++ List.replicate (j + 1) cX).length + 2)
        (Cfg.mk ⟨1, by decide⟩ (List.replicate j cC ++ List.replicate (j + 1) cX) cC [(0 : Γ₅)])
        (Cfg.mk ⟨6, by decide⟩ [] 0
          (List.replicate (j + 1) cX ++ List.replicate j cC ++ cC :: [(0 : Γ₅)])) := by
      have hw := walkLeft1Blank_within (List.replicate j cC ++ List.replicate (j + 1) cX)
        (fun y hy => by
          simp only [List.mem_append] at hy
          rcases hy with h | h
          · exact Or.inr (List.eq_of_mem_replicate h)
          · exact Or.inl (List.eq_of_mem_replicate h))
        [(0 : Γ₅)] cC (Or.inr rfl)
      have hfin : powTM.RunWithin 1
          (Cfg.mk ⟨1, by decide⟩ [] 0
            ((List.replicate j cC ++ List.replicate (j + 1) cX).reverse ++ cC :: [(0 : Γ₅)]))
          (Cfg.mk ⟨6, by decide⟩ [] 0
            (List.replicate (j + 1) cX ++ List.replicate j cC ++ cC :: [(0 : Γ₅)])) := by
        have hb := rw_one (PowStep.step1_blank []
            ((List.replicate j cC ++ List.replicate (j + 1) cX).reverse ++ cC :: [(0 : Γ₅)]))
        simpa [List.reverse_append, List.append_assoc, rep_cons_shift] using hb
      refine rw_mono (rw_trans hw hfin) ?_
      simp [List.length_append]
    have hrun : powTM.RunWithin (2 * (j + 1) * (j + 1) + 5 * (j + 1) + 3) (Pcfg 0 (j + 1) 0)
        (Cfg.mk ⟨6, by decide⟩ [] 0
          (List.replicate (j + 1) cX ++ List.replicate j cC ++ cC :: [(0 : Γ₅)])) := by
      have hbud : (2 * (j + 1) * (j + 1) + 3 * (j + 1))
          + (1 + ((List.replicate j cC ++ List.replicate (j + 1) cX).length + 2))
          ≤ 2 * (j + 1) * (j + 1) + 5 * (j + 1) + 3 := by
        simp [List.length_append]
        omega
      exact rw_mono (rw_trans h1 (rw_trans h2 h3)) hbud
    exact ⟨_, hrun, rfl,
      by simp [uc, content, List.count_append, List.count_replicate, List.count_nil, c1, cX, cC]
         omega⟩

/-- **主定理（带计数）**：跑满 `m` 轮并收尾，带子一元计数正好 `2·blk m b`。 -/
theorem powTM_budget_within (m b : ℕ) :
    ∃ c, powTM.RunWithin
        (m * (2 * blk m b * blk m b + 11 * blk m b + 6)
          + (2 * blk m b * blk m b + 5 * blk m b + 3)) (Pcfg m b 0) c ∧
      c.state = ⟨6, by decide⟩ ∧ uc (content c) = 2 * blk m b := by
  obtain ⟨c, h1, h2, h3⟩ := finish_within (blk m b)
  exact ⟨c, rw_trans (rounds_within m b) h1, h2, h3⟩

/-- 用 `2^m` 写的宽松版：`(m+1) · 4^m · (2(b+1)² + 11(b+1) + 6) + 3`。 -/
theorem powTM_budget_within_exp (m b : ℕ) :
    ∃ c, powTM.RunWithin
        ((m + 1) * (4 ^ m * (2 * (b + 1) * (b + 1) + 11 * (b + 1) + 6)) + 3)
        (Pcfg m b 0) c ∧
      c.state = ⟨6, by decide⟩ ∧ uc (content c) = 2 * blk m b := by
  obtain ⟨c, h1, h2, h3⟩ := powTM_budget_within m b
  refine ⟨c, rw_mono h1 ?_, h2, h3⟩
  have hpow4 : 4 ^ m = 2 ^ m * 2 ^ m := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
  rw [hpow4]
  have hX : 1 ≤ 2 ^ m := pow_pos (by decide : 0 < 2) m
  have hN : 1 ≤ b + 1 := by omega
  have hBle : blk m b ≤ 2 ^ m * (b + 1) := by
    unfold blk
    omega
  have hQ : 2 * blk m b * blk m b + 11 * blk m b + 6
      ≤ (2 ^ m * 2 ^ m) * (2 * (b + 1) * (b + 1) + 11 * (b + 1) + 6) := by
    nlinarith [hBle, Nat.mul_le_mul hBle hBle, Nat.mul_le_mul_left (2 ^ m) hBle,
      Nat.mul_le_mul_left (2 ^ m * (b + 1)) hBle,
      Nat.mul_le_mul_left (2 ^ m) (Nat.mul_le_mul_left (2 ^ m) hBle)]
  have hSS : 2 * blk m b * blk m b + 5 * blk m b + 3
      ≤ 2 * blk m b * blk m b + 11 * blk m b + 6 := by omega
  have hmul : (m + 1) * ((2 ^ m * 2 ^ m) * (2 * (b + 1) * (b + 1) + 11 * (b + 1) + 6))
      = m * ((2 ^ m * 2 ^ m) * (2 * (b + 1) * (b + 1) + 11 * (b + 1) + 6))
        + ((2 ^ m * 2 ^ m) * (2 * (b + 1) * (b + 1) + 11 * (b + 1) + 6)) := by ring
  have hle : m * (2 * blk m b * blk m b + 11 * blk m b + 6)
      ≤ m * ((2 ^ m * 2 ^ m) * (2 * (b + 1) * (b + 1) + 11 * (b + 1) + 6)) :=
    Nat.mul_le_mul_left m hQ
  rw [hmul]
  omega

end PowCounted

end PvsNP

#print axioms PvsNP.PowCounted.walkLeft1_within
#print axioms PvsNP.PowCounted.walkLeft1Blank_within
#print axioms PvsNP.PowCounted.walkRightB_within
#print axioms PvsNP.PowCounted.resetSweep_within
#print axioms PvsNP.PowCounted.scanTo1_within
#print axioms PvsNP.PowCounted.passGen_within
#print axioms PvsNP.PowCounted.pass_within
#print axioms PvsNP.PowCounted.passIter_within
#print axioms PvsNP.PowCounted.scanToH_within
#print axioms PvsNP.PowCounted.exitScan_within
#print axioms PvsNP.PowCounted.exitReset_within
#print axioms PvsNP.PowCounted.exit_within
#print axioms PvsNP.PowCounted.round_within
#print axioms PvsNP.PowCounted.rounds_within
#print axioms PvsNP.PowCounted.finish_within
#print axioms PvsNP.PowCounted.powTM_budget_within
#print axioms PvsNP.PowCounted.powTM_budget_within_exp
