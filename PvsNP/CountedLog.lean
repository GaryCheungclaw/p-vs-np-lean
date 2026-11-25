import PvsNP.Counted
import PvsNP.LogShape

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option linter.dupNamespace false
set_option linter.unusedVariables false

/-!
# 对数段的显式步数（`logTMd d`）

把 `LogProofD` 那套可达性证明（`ReachesLogD`）逐条换成 `RunWithin`。

步数账（`U` = 工作块长 `n`、`K` = 计数器长、`d` = 参数）：

| 段 | 步数 |
|---|---|
| `sweepCell`（扫一格） | `1` |
| `sweepAll`（扫完一块 `U`） | `U.length + 1` |
| `walkL4` / `walkR5'` / `walkR6'` | `len + 1` |
| `stampTo j` | `j` |
| `stampD`（写 `d` 个记号） | `len + 2d` |
| `bumpD`（计数器 +`d`） | `2*L.length + W2.length + 2d + 4` |
| `round_live` | `2*U.length + 2*K.length + 2d + 5` |
| `round_dead` | `2*U.length + 3` |
| `rounds j` | `2jn + 2jK + d·j(j-1) + (2d+5)j` |

主定理：`logTMd d` 在 `1^n` 上跑完，步数
`2jn + d·j(j-1) + (2d+5)j + 2n + 3`（`j = ⌊log₂n⌋+1`）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace LogProofD

/-! ## 工具：`RunWithin` 的零步 / 单步 / 拼接 / 放宽 -/

theorem rw_zero {c : Cfg (LogQd d) Γ₅} : (logTMd d).RunWithin 0 c c :=
  TM.runWithin_zero (M := logTMd d)

theorem rw_one {c c' : Cfg (LogQd d) Γ₅} (h : (logTMd d).step c = c') :
    (logTMd d).RunWithin 1 c c' :=
  ⟨1, le_rfl, Eq.trans (by rfl : (logTMd d).run 1 c = (logTMd d).step c) h⟩

theorem rw_trans {P P' : ℕ} {a b c : Cfg (LogQd d) Γ₅}
    (h1 : (logTMd d).RunWithin P a b) (h2 : (logTMd d).RunWithin P' b c) :
    (logTMd d).RunWithin (P + P') a c :=
  TM.RunWithin.trans (M := logTMd d) h1 h2

theorem rw_mono {P P' : ℕ} {a b : Cfg (LogQd d) Γ₅} (h : (logTMd d).RunWithin P a b)
    (hP : P ≤ P') : (logTMd d).RunWithin P' a b :=
  TM.RunWithin.mono (M := logTMd d) h hP

/-! ## 扫块（带计数） -/

/-- 从「读头落在块的右端格」出发，一直扫到分隔符 `#`：`Vr.length + 1` 步。 -/
theorem sweepCell_within (K : List Γ₅) (Vr : List Γ₅) :
    ∀ (q : LogQd d), (q.val = 1 ∨ q.val = 2 ∨ q.val = 3) →
      ∀ (a : Γ₅) (r : List Γ₅), (∀ x ∈ Vr, x = c1 ∨ x = cX) →
        (a = c1 ∨ a = cX) →
        (logTMd d).RunWithin (Vr.length + 1)
          (Cfg.mk (Q := LogQd d) q (Vr ++ cH :: K.reverse) a r)
          (Cfg.mk (Q := LogQd d) (sweepFrom q (a :: Vr)).1 K.reverse cH
            (((sweepFrom q (a :: Vr)).2).reverse ++ r)) := by
  induction Vr with
  | nil =>
    intro q hq a r _ ha
    have hstep := sweepStepGen q hq K [] a r ha
    exact rw_one (by simpa [sweepFrom] using hstep)
  | cons b Vr' ih =>
    intro q hq a r hV ha
    have hstep := sweepStepGen q hq K (b :: Vr') a r ha
    have hV' : ∀ x ∈ Vr', x = c1 ∨ x = cX := fun x hx => hV x (by simp [hx])
    have hIH := ih (markNext q a).1 (markNext_state q hq a) b ((markNext q a).2 :: r)
      hV' (hV b (by simp))
    have hbud : 1 + (Vr'.length + 1) ≤ (b :: Vr').length + 1 := by
      rw [List.length_cons]; omega
    simpa [sweepFrom, List.reverse_cons, List.append_assoc] using
      rw_mono (rw_trans (rw_one (by simpa using hstep)) hIH) hbud

/-- 从最右空白（状态 0）进入，扫完整块：`U.length + 1` 步。 -/
theorem sweepAll_within (K : List Γ₅) (U : List Γ₅) (r : List Γ₅)
    (hU : ∀ x ∈ U, x = c1 ∨ x = cX) (hne : U ≠ []) :
    (logTMd d).RunWithin (U.length + 1)
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 r)
      (Cfg.mk (Q := LogQd d) (sweepFrom (d := d) ⟨1, by omega⟩ U).1 K.reverse cH
        ((sweepFrom (d := d) ⟨1, by omega⟩ U).2.reverse ++ 0 :: r)) := by
  cases U with
  | nil => exact absurd rfl hne
  | cons a Vr =>
    have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ ((a :: Vr) ++ cH :: K.reverse) 0 r)
        = Cfg.mk (Q := LogQd d) ⟨1, by omega⟩ (Vr ++ cH :: K.reverse) a (0 :: r) := by
      have h := LogStepd.step0 (d := d) (l := a :: (Vr ++ cH :: K.reverse)) (g := 0) (r := r)
      simpa using h
    have hrest := sweepCell_within (d := d) K Vr ⟨1, by omega⟩ (Or.inl rfl) a (0 :: r)
      (fun x hx => hU x (by simp [hx])) (hU a (by simp))
    have hbud : 1 + (Vr.length + 1) ≤ (a :: Vr).length + 1 := by
      rw [List.length_cons]; omega
    exact rw_mono (rw_trans (rw_one hstep) hrest) hbud

/-- 状态 4 往左走过计数器，停在最左空白：`zs.length + 1` 步。 -/
theorem walkL4_within (zs : List Γ₅) (hz : ∀ z ∈ zs, z = c1) :
    ∀ (a : Γ₅) (r : List Γ₅), a = c1 →
      (logTMd d).RunWithin (zs.length + 1)
        (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ zs a r)
        (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 (zs.reverse ++ a :: r)) := by
  induction zs with
  | nil =>
    intro a r ha
    have h : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ ([] : List Γ₅) a r)
        = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 (a :: r) := by
      have hh := LogStepd.step4_other (d := d) (g := a) (l := []) (r := r) (by rw [ha]; decide)
      simpa using hh
    exact rw_one h
  | cons b zs' ih =>
    intro a r ha
    have hb : b = c1 := hz b (by simp)
    have hz' : ∀ z ∈ zs', z = c1 := fun z hzz => hz z (by simp [hzz])
    have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ (b :: zs') a r)
        = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ zs' b (a :: r) := by
      have h := LogStepd.step4_other (d := d) (g := a) (l := b :: zs') (r := r) (by rw [ha]; decide)
      simpa using h
    have hrest := ih hz' b (a :: r) hb
    have hbud : 1 + (zs'.length + 1) ≤ (b :: zs').length + 1 := by
      rw [List.length_cons]; omega
    simpa [List.reverse_cons, List.append_assoc] using rw_mono (rw_trans (rw_one hstep) hrest) hbud

/-- 状态 5 往右走过 `rest`（非空白），停在末尾空白：`rest.length + 1` 步。 -/
theorem walkR5'_within (rest : List Γ₅) :
    ∀ (hrest : ∀ z ∈ rest, z ≠ 0) (A : List Γ₅),
      (logTMd d).RunWithin (rest.length + 1)
        (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ A ((rest ++ [0]).headD (0 : Γ₅)) ((rest ++ [0]).tail))
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (rest.reverse ++ A) 0 []) := by
  induction rest with
  | nil =>
    intro _hrest A
    have h : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ A 0 ([] : List Γ₅))
        = Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ A 0 [] := by
      have hb := LogStepd.step5_blank (d := d) A ([] : List Γ₅)
      simpa using hb
    exact rw_one h
  | cons c rest' ih =>
    intro hrest A
    have hc : c ≠ 0 := hrest c (by simp)
    have hrest' : ∀ z ∈ rest', z ≠ 0 := fun z hz => hrest z (by simp [hz])
    have hstep : (logTMd d).step
        (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ A (((c :: rest') ++ [0]).headD (0 : Γ₅)) (((c :: rest') ++ [0]).tail))
        = Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ (c :: A) ((rest' ++ [0]).headD (0 : Γ₅)) ((rest' ++ [0]).tail) := by
      have h := LogStepd.step5_other (d := d) (g := c) (l := A) (r := rest' ++ [0]) hc
      simpa using h
    have hrest2 := ih hrest' (c :: A)
    have hbud : 1 + (rest'.length + 1) ≤ (c :: rest').length + 1 := by
      rw [List.length_cons]; omega
    simpa [List.reverse_cons, List.append_assoc] using rw_mono (rw_trans (rw_one hstep) hrest2) hbud

/-- 状态 6 往右清场到接受：`rest.length + 1` 步。 -/
theorem walkR6'_within (rest : List Γ₅) :
    ∀ (hrest : ∀ z ∈ rest, z ≠ 0) (A : List Γ₅),
      (logTMd d).RunWithin (rest.length + 1)
        (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ A ((rest ++ [0]).headD (0 : Γ₅)) ((rest ++ [0]).tail))
        (Cfg.mk (Q := LogQd d) ⟨7, by omega⟩ (List.replicate rest.length 0 ++ A) 0 []) := by
  induction rest with
  | nil =>
    intro _hrest A
    have h : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ A 0 ([] : List Γ₅))
        = Cfg.mk (Q := LogQd d) ⟨7, by omega⟩ A 0 [] := by
      have hb := LogStepd.step6_blank (d := d) A ([] : List Γ₅)
      simpa using hb
    exact rw_one h
  | cons c rest' ih =>
    intro hrest A
    have hc : c ≠ 0 := hrest c (by simp)
    have hrest' : ∀ z ∈ rest', z ≠ 0 := fun z hz => hrest z (by simp [hz])
    have hstep : (logTMd d).step
        (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ A (((c :: rest') ++ [0]).headD (0 : Γ₅)) (((c :: rest') ++ [0]).tail))
        = Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ (0 :: A) ((rest' ++ [0]).headD (0 : Γ₅)) ((rest' ++ [0]).tail) := by
      have h := LogStepd.step6_other (d := d) (g := c) (l := A) (r := rest' ++ [0]) hc
      simpa using h
    have hrest2 := ih hrest' (0 :: A)
    have hbud : 1 + (rest'.length + 1) ≤ (c :: rest').length + 1 := by
      rw [List.length_cons]; omega
    simpa [List.replicate_succ', List.append_assoc] using rw_mono (rw_trans (rw_one hstep) hrest2) hbud

/-- 从状态 `9` 起写 `j` 个记号：`j` 步。 -/
theorem stampTo_within (hd2 : 2 ≤ d) (j : ℕ) (hj : j ≤ d - 2) (r : List Γ₅) :
    (logTMd d).RunWithin j
      (Cfg.mk (Q := LogQd d) ⟨9, by omega⟩ [] 0 r)
      (Cfg.mk (Q := LogQd d) ⟨9 + j, by omega⟩ [] 0 (List.replicate j c1 ++ r)) := by
  induction j with
  | zero => exact rw_zero
  | succ j ih =>
    have hj' : j ≤ d - 2 := by omega
    have h := ih hj'
    have hkb : 9 + j ≤ 7 + d := by omega
    have hne : 9 + j ≠ 7 + d := by omega
    have hstep := LogStepd.stepX_mid (d := d) (j := j) hkb hne ([] : List Γ₅)
      (List.replicate j c1 ++ r)
    simpa [List.replicate_succ, List.append_assoc, show 9 + (j + 1) = 9 + j + 1 from by omega]
      using rw_trans h (rw_one hstep)

/-- 状态 4 在计数器最左空白：写 `d` 个记号再回到最右空白，`rest.length + 2d` 步。 -/
theorem stampD_within (rest : List Γ₅) (hrest : ∀ z ∈ rest, z ≠ 0) (hd1 : 1 ≤ d) :
    (logTMd d).RunWithin (rest.length + 2 * d)
      (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 (rest ++ [0]))
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (rest.reverse ++ List.replicate d c1) 0 []) := by
  by_cases hd : d ≤ 1
  · have hde : d = 1 := by omega
    subst hde
    have h1 : (logTMd 1).step (Cfg.mk (Q := LogQd 1) ⟨4, by omega⟩ ([] : List Γ₅) 0 (rest ++ [0]))
        = Cfg.mk (Q := LogQd 1) ⟨5, by omega⟩ (c1 :: []) (((rest ++ [0])).headD (0 : Γ₅)) ((rest ++ [0])).tail := by
      have h := LogStepd.step4_blank_one (d := 1) (l := ([] : List Γ₅)) (r := rest ++ [0]) (by omega)
      simpa using h
    have h2 := walkR5'_within (d := 1) rest hrest [c1]
    have hbud : 1 + (rest.length + 1) ≤ rest.length + 2 * 1 := by omega
    simpa [List.reverse_cons, List.append_assoc] using rw_mono (rw_trans (rw_one h1) h2) hbud
  · have hd2 : 2 ≤ d := by omega
    have h1 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 (rest ++ [0]))
        = Cfg.mk (Q := LogQd d) ⟨9, by omega⟩ [] 0 (c1 :: (rest ++ [0])) := by
      simpa using LogStepd.step4_blank_more (d := d) (l := ([] : List Γ₅)) (r := rest ++ [0]) hd
    have h2 := stampTo_within (d := d) hd2 (d - 2) (le_refl _) (c1 :: (rest ++ [0]))
    have h9 : 9 + (d - 2) = 7 + d := by omega
    have hnn : ∀ z ∈ (List.replicate (d - 2) c1 ++ c1 :: rest), z ≠ 0 := by
      intro z hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · rw [List.eq_of_mem_replicate hz1]; exact c1_ne_blank
      · rcases List.mem_cons.mp hz2 with rfl | hz3
        · exact c1_ne_blank
        · exact hrest z hz3
    have h4 := walkR5'_within (d := d) (List.replicate (d - 2) c1 ++ c1 :: rest) hnn [c1]
    have hstep3 : (logTMd d).step
        (Cfg.mk (Q := LogQd d) ⟨9 + (d - 2), by omega⟩ [] 0
          (List.replicate (d - 2) c1 ++ c1 :: (rest ++ [0])))
        = Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ (c1 :: ([] : List Γ₅))
          (((List.replicate (d - 2) c1 ++ c1 :: rest) ++ [0]).headD (0 : Γ₅))
          (((List.replicate (d - 2) c1 ++ c1 :: rest) ++ [0]).tail) := by
      have h := LogStepd.stepX_last (d := d) (k := 9 + (d - 2)) h9 hd2 ([] : List Γ₅)
        (List.replicate (d - 2) c1 ++ c1 :: rest ++ [0])
      simpa [List.append_assoc] using h
    have hA1 : (logTMd d).RunWithin ((d - 2) + 1)
        (Cfg.mk (Q := LogQd d) ⟨9, by omega⟩ [] 0 (c1 :: (rest ++ [0])))
        (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ (c1 :: ([] : List Γ₅))
          (((List.replicate (d - 2) c1 ++ c1 :: rest) ++ [0]).headD (0 : Γ₅))
          (((List.replicate (d - 2) c1 ++ c1 :: rest) ++ [0]).tail)) :=
      rw_trans h2 (rw_one hstep3)
    have h35 : (logTMd d).RunWithin ((d - 2) + 1 + ((List.replicate (d - 2) c1 ++ c1 :: rest).length + 1))
        (Cfg.mk (Q := LogQd d) ⟨9, by omega⟩ [] 0
          (c1 :: (rest ++ [0])))
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          ((List.replicate (d - 2) c1 ++ c1 :: rest).reverse ++ [c1]) 0 []) :=
      rw_trans (by simpa using hA1) h4
    have hbud : 1 + ((d - 2) + 1 + ((List.replicate (d - 2) c1 ++ c1 :: rest).length + 1))
        ≤ rest.length + 2 * d := by
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
    simpa [stamp_rev (d := d) hd2 rest, rep_d (d := d) hd2] using
      rw_mono (rw_trans (rw_one h1) h35) hbud

/-- 计数器加 `d`：`2*L.length + W2.length + 2d + 4` 步。 -/
theorem bumpD_within (hd1 : 1 ≤ d) (L W2 : List Γ₅) (hL : ∀ x ∈ L, x = c1)
    (hW2 : ∀ z ∈ W2, z ≠ 0) (q : LogQd d) (hq : q.val = 2 ∨ q.val = 3) :
    (logTMd d).RunWithin (2 * L.length + W2.length + 2 * d + 4)
      (Cfg.mk (Q := LogQd d) q L cH (W2 ++ [0]))
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
        (W2.reverse ++ cH :: L ++ List.replicate d c1) 0 []) := by
  have hcW2 : ∀ z ∈ (cH :: W2), z ≠ 0 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp
    · exact hW2 z hz'
  rcases hq with h2 | h3
  · have hq2 : q = ⟨2, fin9 (by decide)⟩ := Fin.ext h2
    subst hq2
    cases L with
    | nil =>
      have h1 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨2, by omega⟩ ([] : List Γ₅) cH (W2 ++ [0]))
          = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 ((cH :: W2) ++ [0]) := by
        have h := LogStepd.step2_H (d := d) (l := ([] : List Γ₅)) (r := W2 ++ [0])
        simpa using h
      have h2' := stampD_within (d := d) (cH :: W2) hcW2 hd1
      have hbud : 1 + ((cH :: W2).length + 2 * d)
          ≤ 2 * ([] : List Γ₅).length + W2.length + 2 * d + 4 := by
        simp only [List.length_cons, List.length_nil]; omega
      simpa [List.reverse_cons, List.append_assoc] using rw_mono (rw_trans (rw_one h1) h2') hbud
    | cons b L' =>
      have hb : b = c1 := hL b (by simp)
      have hL' : ∀ x ∈ L', x = c1 := fun x hx => hL x (by simp [hx])
      have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨2, by omega⟩ (b :: L') cH (W2 ++ [0]))
          = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ L' b (cH :: W2 ++ [0]) := by
        have h := LogStepd.step2_H (d := d) (l := b :: L') (r := W2 ++ [0])
        simpa using h
      have hwalk := walkL4_within (d := d) L' hL' b (cH :: W2 ++ [0]) hb
      have hmem : ∀ z ∈ (L'.reverse ++ b :: cH :: W2), z ≠ 0 := by
        intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · have hz' : z ∈ L' := List.mem_reverse.mp hz1
          have hzc : z = c1 := hL' z hz'
          rw [hzc]; exact c1_ne_blank
        · rcases List.mem_cons.mp hz2 with rfl | hz3
          · rw [hb]; exact c1_ne_blank
          · exact hcW2 z hz3
      have h5 := stampD_within (d := d) (L'.reverse ++ b :: cH :: W2) hmem hd1
      have hbud : (1 + (L'.length + 1)) + ((L'.reverse ++ b :: cH :: W2).length + 2 * d)
          ≤ 2 * (b :: L').length + W2.length + 2 * d + 4 := by
        simp only [List.length_append, List.length_cons, List.length_reverse]
        omega
      have hA : (logTMd d).RunWithin (1 + (L'.length + 1))
          (Cfg.mk (Q := LogQd d) ⟨2, by omega⟩ (b :: L') cH (W2 ++ [0]))
          (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 (L'.reverse ++ b :: (cH :: W2 ++ [0]))) :=
        rw_trans (rw_one hstep) hwalk
      have hB : (logTMd d).RunWithin ((1 + (L'.length + 1)) + ((L'.reverse ++ b :: cH :: W2).length + 2 * d))
          (Cfg.mk (Q := LogQd d) ⟨2, by omega⟩ (b :: L') cH (W2 ++ [0]))
          (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
            ((L'.reverse ++ b :: cH :: W2).reverse ++ List.replicate d c1) 0 []) :=
        rw_trans hA (by simpa [List.append_assoc] using h5)
      simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using rw_mono hB hbud
  · have hq3 : q = ⟨3, fin9 (by decide)⟩ := Fin.ext h3
    subst hq3
    cases L with
    | nil =>
      have h1 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨3, by omega⟩ ([] : List Γ₅) cH (W2 ++ [0]))
          = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 ((cH :: W2) ++ [0]) := by
        have h := LogStepd.step3_H (d := d) (l := ([] : List Γ₅)) (r := W2 ++ [0])
        simpa using h
      have h2' := stampD_within (d := d) (cH :: W2) hcW2 hd1
      have hbud : 1 + ((cH :: W2).length + 2 * d)
          ≤ 2 * ([] : List Γ₅).length + W2.length + 2 * d + 4 := by
        simp only [List.length_cons, List.length_nil]; omega
      simpa [List.reverse_cons, List.append_assoc] using rw_mono (rw_trans (rw_one h1) h2') hbud
    | cons b L' =>
      have hb : b = c1 := hL b (by simp)
      have hL' : ∀ x ∈ L', x = c1 := fun x hx => hL x (by simp [hx])
      have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨3, by omega⟩ (b :: L') cH (W2 ++ [0]))
          = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ L' b (cH :: W2 ++ [0]) := by
        have h := LogStepd.step3_H (d := d) (l := b :: L') (r := W2 ++ [0])
        simpa using h
      have hwalk := walkL4_within (d := d) L' hL' b (cH :: W2 ++ [0]) hb
      have hmem : ∀ z ∈ (L'.reverse ++ b :: cH :: W2), z ≠ 0 := by
        intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · have hz' : z ∈ L' := List.mem_reverse.mp hz1
          have hzc : z = c1 := hL' z hz'
          rw [hzc]; exact c1_ne_blank
        · rcases List.mem_cons.mp hz2 with rfl | hz3
          · rw [hb]; exact c1_ne_blank
          · exact hcW2 z hz3
      have h5 := stampD_within (d := d) (L'.reverse ++ b :: cH :: W2) hmem hd1
      have hbud : (1 + (L'.length + 1)) + ((L'.reverse ++ b :: cH :: W2).length + 2 * d)
          ≤ 2 * (b :: L').length + W2.length + 2 * d + 4 := by
        simp only [List.length_append, List.length_cons, List.length_reverse]
        omega
      have hA : (logTMd d).RunWithin (1 + (L'.length + 1))
          (Cfg.mk (Q := LogQd d) ⟨3, by omega⟩ (b :: L') cH (W2 ++ [0]))
          (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 (L'.reverse ++ b :: (cH :: W2 ++ [0]))) :=
        rw_trans (rw_one hstep) hwalk
      have hB : (logTMd d).RunWithin ((1 + (L'.length + 1)) + ((L'.reverse ++ b :: cH :: W2).length + 2 * d))
          (Cfg.mk (Q := LogQd d) ⟨3, by omega⟩ (b :: L') cH (W2 ++ [0]))
          (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
            ((L'.reverse ++ b :: cH :: W2).reverse ++ List.replicate d c1) 0 []) :=
        rw_trans hA (by simpa [List.append_assoc] using h5)
      simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using rw_mono hB hbud

/-- 这一轮还有活格：`2*U.length + 2*K.length + 2d + 5` 步。 -/
theorem round_live_within (hd1 : 1 ≤ d) (K U : List Γ₅) (hK : ∀ x ∈ K, x = c1)
    (hU : ∀ x ∈ U, x = c1 ∨ x = cX) (hne : U ≠ []) (hlive : 0 < U.count c1) :
    (logTMd d).RunWithin (2 * U.length + 2 * K.length + 2 * d + 5)
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
        ((sweepFrom (d := d) ⟨1, by omega⟩ U).2 ++ cH
          :: (K.reverse ++ List.replicate d c1)) 0 []) := by
  have hsw := sweepAll_within (d := d) K U [] hU hne
  have hstate : (sweepFrom (d := d) ⟨1, by omega⟩ U).1.val = 2 ∨
      (sweepFrom (d := d) ⟨1, by omega⟩ U).1.val = 3 := by
    rcases sweepFrom_state_123 U hU with h1 | h2 | h3
    · exact absurd (sweepFrom_state_one_dead U hU h1) (by omega)
    · exact Or.inl h2
    · exact Or.inr h3
  have hW2 : ∀ z ∈ (sweepFrom (d := d) ⟨1, by omega⟩ U).2.reverse, z ≠ 0 := by
    intro z hz
    have hz' : z ∈ (sweepFrom (d := d) ⟨1, by omega⟩ U).2 := List.mem_reverse.mp hz
    rcases sweepFrom_clean U hU ⟨1, by omega⟩ (Or.inl rfl) z hz' with h | h
    · rw [h]; exact c1_ne_blank
    · rw [h]; exact cX_ne_blank
  have hK' : ∀ x ∈ K.reverse, x = c1 := fun x hx => hK x (List.mem_reverse.mp hx)
  have hb := bumpD_within (d := d) hd1 K.reverse
    ((sweepFrom (d := d) ⟨1, by omega⟩ U).2.reverse) hK' hW2
    (sweepFrom (d := d) ⟨1, by omega⟩ U).1 hstate
  have hbud : (U.length + 1) + (2 * (K.reverse).length
        + ((sweepFrom (d := d) ⟨1, by omega⟩ U).2.reverse).length + 2 * d + 4)
      ≤ 2 * U.length + 2 * K.length + 2 * d + 5 := by
    have hKrev : (K.reverse).length = K.length := List.length_reverse
    have hrev : ((sweepFrom (d := d) ⟨1, by omega⟩ U).2.reverse).length
        = (sweepFrom (d := d) ⟨1, by omega⟩ U).2.length := List.length_reverse
    have hlen := sweepFrom_length (d := d) U ⟨1, by omega⟩
    omega
  simpa [List.reverse_reverse, List.append_assoc] using rw_mono (rw_trans hsw hb) hbud

/-- 这一轮已经没有活格：`2*U.length + 3` 步。 -/
theorem round_dead_within (K U : List Γ₅) (hK : ∀ x ∈ K, x = c1)
    (hU : ∀ x ∈ U, x = c1 ∨ x = cX) (hne : U ≠ []) (hdead : U.count c1 = 0) :
    (logTMd d).RunWithin (2 * U.length + 3)
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
      (Cfg.mk (Q := LogQd d) ⟨7, by omega⟩ (List.replicate U.length 0 ++ (cH :: K.reverse)) 0 []) := by
  have hUx : ∀ x ∈ U, x = cX := by
    intro x hx
    rcases hU x hx with h | h
    · subst h
      exact absurd hx (List.count_eq_zero.mp hdead)
    · exact h
  have hsw := sweepAll_within (d := d) K U [] hU hne
  have hdeadU : sweepFrom (d := d) ⟨1, by omega⟩ U = (⟨1, by omega⟩, U) := sweepFrom_dead U hUx
  have hH : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨1, by omega⟩ K.reverse cH (U.reverse ++ [0]))
      = Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ (cH :: K.reverse)
          ((U.reverse ++ [0]).headD (0 : Γ₅)) ((U.reverse ++ [0]).tail) := by
    have h := LogStepd.step1_H (d := d) (l := K.reverse) (r := U.reverse ++ [0])
    simpa using h
  have hrest : ∀ z ∈ U.reverse, z ≠ 0 := by
    intro z hz
    have hz' : z ∈ U := List.mem_reverse.mp hz
    rw [hUx z hz']; exact cX_ne_blank
  have h6 := walkR6'_within (d := d) U.reverse hrest (cH :: K.reverse)
  have hsw' : (logTMd d).RunWithin (U.length + 1)
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
      (Cfg.mk (Q := LogQd d) ⟨1, by omega⟩ K.reverse cH (U.reverse ++ [0])) := by
    rw [hdeadU] at hsw
    simpa using hsw
  have hall := rw_trans hsw' (rw_trans (rw_one hH) h6)
  have hbud : (U.length + 1) + (1 + (U.reverse.length + 1)) ≤ 2 * U.length + 3 := by
    have hrev : U.reverse.length = U.length := List.length_reverse
    omega
  simpa [List.length_reverse] using rw_mono hall hbud

/-- 跑 `j` 轮：`2jn + 2jK + d·j(j-1) + (2d+5)j` 步。 -/
theorem rounds_within (hd1 : 1 ≤ d) (j : ℕ) :
    ∀ (K U : List Γ₅), (∀ x ∈ K, x = c1) → (∀ x ∈ U, x = c1 ∨ x = cX) →
      (∀ i, i < j → halveIte d i U ≠ []) → (∀ i, i < j → 0 < (halveIte d i U).count c1) →
      (logTMd d).RunWithin
        (2 * j * U.length + 2 * j * K.length + d * (j * j) + (2 * d + 6) * j)
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          (halveIte d j U ++ cH :: (List.replicate (j * d) c1 ++ K).reverse) 0 []) := by
  induction j with
  | zero =>
    intro K U hK hU hne hlive
    have h : (logTMd d).RunWithin 0
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 []) := rw_zero
    simpa [halveIte] using h
  | succ k ih =>
    intro K U hK hU hne hlive
    have hU1 : ∀ x ∈ halveIte d 1 U, x = c1 ∨ x = cX := halveIte_clean 1 U hU
    have hne0 : U ≠ [] := hne 0 (by omega)
    have hlive0 : 0 < U.count c1 := hlive 0 (by omega)
    have h1 := round_live_within (d := d) hd1 K U hK hU hne0 hlive0
    have hne' : ∀ i, i < k → halveIte d i (halveIte d 1 U) ≠ [] := by
      intro i hi
      have hh := hne (i + 1) (by omega)
      simpa [halveIte] using hh
    have hlive' : ∀ i, i < k → 0 < (halveIte d i (halveIte d 1 U)).count c1 := by
      intro i hi
      have hh := hlive (i + 1) (by omega)
      simpa [halveIte] using hh
    have hK' : ∀ x ∈ (List.replicate d c1 ++ K), x = c1 := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact List.eq_of_mem_replicate hx1
      · exact hK x hx2
    have h2 := ih (List.replicate d c1 ++ K) (halveIte d 1 U) hK' hU1 hne' hlive'
    have hh : (logTMd d).RunWithin
        (2 * k * (halveIte d 1 U).length + 2 * k * (List.replicate d c1 ++ K).length
          + d * (k * k) + (2 * d + 6) * k)
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          (halveIte d 1 U ++ cH :: (K.reverse ++ List.replicate d c1)) 0 [])
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          (halveIte d k (halveIte d 1 U) ++ cH ::
            (List.replicate (k * d) c1 ++ (List.replicate d c1 ++ K)).reverse) 0 []) := by
      simpa [List.reverse_append, List.reverse_replicate] using h2
    have hinner : (List.replicate (k * d) c1 ++ (List.replicate d c1 ++ K))
        = (List.replicate ((k + 1) * d) c1 ++ K) := by
      rw [Nat.succ_mul, List.replicate_add, List.append_assoc]
    have hgoal : (halveIte d k (halveIte d 1 U) ++ cH ::
          (List.replicate (k * d) c1 ++ (List.replicate d c1 ++ K)).reverse)
        = (halveIte d (k + 1) U ++ cH :: (List.replicate ((k + 1) * d) c1 ++ K).reverse) := by
      rw [hinner, show halveIte d (k + 1) U = halveIte d k (halveIte d 1 U) from rfl]
    rw [hgoal] at hh
    have hbud : (2 * U.length + 2 * K.length + 2 * d + 5)
        + (2 * k * (halveIte d 1 U).length + 2 * k * (List.replicate d c1 ++ K).length
           + d * (k * k) + (2 * d + 6) * k)
        ≤ 2 * (k + 1) * U.length + 2 * (k + 1) * K.length
          + d * ((k + 1) * (k + 1)) + (2 * d + 6) * (k + 1) := by
      rw [halveIte_length (d := d) 1 U, List.length_append, List.length_replicate]
      nlinarith
    exact rw_mono (rw_trans h1 hh) hbud

/-- **主定理（带计数）**：`1^n` → `0^n # 1^{d(log₂n+1)}`，步数显式给出。 -/
theorem logTM_halt_shape_within (n : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    (logTMd d).RunWithin
      (2 * (Nat.log 2 n + 1) * n + d * ((Nat.log 2 n + 1) * (Nat.log 2 n + 1))
        + (2 * d + 6) * (Nat.log 2 n + 1) + (2 * n + 3))
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
        (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 [])
      (Cfg.mk (Q := LogQd d) ⟨7, by omega⟩
        (List.replicate n 0 ++ cH :: List.replicate (d * (Nat.log 2 n + 1)) c1) 0 []) := by
  set j := Nat.log 2 n + 1 with hj
  have hU : ∀ x ∈ List.replicate n c1, x = c1 ∨ x = cX := by
    intro x hx
    exact Or.inl (List.eq_of_mem_replicate hx)
  have hcnt0 : (List.replicate n c1).count c1 = n := by simp
  have hlen0 : (List.replicate n c1).length = n := List.length_replicate
  have hK0 : ∀ x ∈ ([] : List Γ₅), x = c1 := by intro x hx; simp at hx
  have hKrep : ∀ x ∈ List.replicate (j * d) c1, x = c1 := by
    intro x hx
    exact List.eq_of_mem_replicate hx
  have hne : ∀ i, i < j → halveIte d i (List.replicate n c1) ≠ [] := by
    intro i hi hnil
    have hlen := halveIte_length (d := d) i (List.replicate n c1)
    rw [hnil, hlen0] at hlen
    simp at hlen
    omega
  have hlive : ∀ i, i < j → 0 < (halveIte d i (List.replicate n c1)).count c1 := by
    intro i hi
    have hc := halveIte_count (d := d) i (List.replicate n c1) hU
    rw [hc, hcnt0]
    have hi' : i ≤ Nat.log 2 n := by omega
    have h1 : 2 ^ i ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hi'
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    exact Nat.div_pos (by omega) (Nat.two_pow_pos i)
  have hrun := rounds_within (d := d) hd1 j [] (List.replicate n c1) hK0 hU hne hlive
  have hdead : (halveIte d j (List.replicate n c1)).count c1 = 0 := by
    have hc := halveIte_count (d := d) j (List.replicate n c1) hU
    rw [hc, hcnt0, Nat.div_eq_of_lt]
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    simpa [hj, Nat.succ_eq_add_one] using hlt
  have hUj : ∀ x ∈ halveIte d j (List.replicate n c1), x = c1 ∨ x = cX :=
    halveIte_clean (d := d) j (List.replicate n c1) hU
  have hneU : halveIte d j (List.replicate n c1) ≠ [] := by
    intro hnil
    have hlen := halveIte_length (d := d) j (List.replicate n c1)
    rw [hnil, hlen0] at hlen
    simp at hlen
    omega
  have hfin := round_dead_within (d := d) (List.replicate (j * d) c1)
    (halveIte d j (List.replicate n c1)) hKrep hUj hneU hdead
  have hrun' := hrun
  rw [show (List.replicate (j * d) c1 ++ ([] : List Γ₅)).reverse
      = (List.replicate (j * d) c1).reverse from by simp] at hrun'
  have hlenU : (halveIte d j (List.replicate n c1)).length = n := by
    rw [halveIte_length (d := d), hlen0]
  have hjd : j * d = d * (Nat.log 2 n + 1) := by rw [hj, Nat.mul_comm]
  refine rw_mono (by simpa [hlenU, List.reverse_replicate, hjd] using rw_trans hrun' hfin) ?_
  simpa [hj]

/-- 多项式界（`16·d·(n+1)²`，`d ≥ 1`）。 -/
theorem logTM_halt_shape_within_poly (n : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    (logTMd d).RunWithin (16 * d * (n + 1) * (n + 1))
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
        (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 [])
      (Cfg.mk (Q := LogQd d) ⟨7, by omega⟩
        (List.replicate n 0 ++ cH :: List.replicate (d * (Nat.log 2 n + 1)) c1) 0 []) := by
  refine rw_mono (logTM_halt_shape_within (d := d) n hn hd1) ?_
  set L := Nat.log 2 n with hL
  have hL1 : L + 1 ≤ n + 1 := by
    rw [hL]; have := Nat.log_le_self 2 n; omega
  have hN : 1 ≤ n + 1 := by omega
  have hLN : L ≤ n + 1 := by omega
  have hnN : n ≤ n + 1 := by omega
  have h1 : 2 * (L + 1) * n ≤ 2 * (n + 1) * (n + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL1) hnN
  have h2 : d * ((L + 1) * (L + 1)) ≤ d * ((n + 1) * (n + 1)) :=
    Nat.mul_le_mul_left d (Nat.mul_le_mul hL1 hL1)
  have h3 : (2 * d + 6) * (L + 1) ≤ (2 * d + 6) * (n + 1) := Nat.mul_le_mul_left _ hL1
  have h4 : 2 * n + 3 ≤ 2 * (n + 1) + 3 := by omega
  have key : 2 * (n + 1) * (n + 1) + d * ((n + 1) * (n + 1)) + (2 * d + 6) * (n + 1)
      + (2 * (n + 1) + 3) ≤ 16 * d * (n + 1) * (n + 1) := by
    nlinarith [Nat.mul_le_mul_left (n + 1) hN, Nat.mul_le_mul_left ((n + 1) * (n + 1)) hd1,
      Nat.mul_le_mul_left (2 * (n + 1)) hN, Nat.mul_le_mul_left 5 hN,
      Nat.mul_le_mul_left 3 hN]
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) key

end LogProofD
end PvsNP

#print axioms PvsNP.LogProofD.round_live_within
#print axioms PvsNP.LogProofD.round_dead_within
#print axioms PvsNP.LogProofD.rounds_within
#print axioms PvsNP.LogProofD.logTM_halt_shape_within
#print axioms PvsNP.LogProofD.logTM_halt_shape_within_poly

#print axioms PvsNP.LogProofD.sweepCell_within
#print axioms PvsNP.LogProofD.sweepAll_within
#print axioms PvsNP.LogProofD.walkL4_within
#print axioms PvsNP.LogProofD.walkR5'_within
#print axioms PvsNP.LogProofD.walkR6'_within
#print axioms PvsNP.LogProofD.stampTo_within
#print axioms PvsNP.LogProofD.stampD_within
