/-
# D36：`singleTM2` 整趟拼装（跑到第 2 相）＋「第 3 相入口够不到」机器检查

本文件（新增，不改任何已存在 `.lean`）：

1. **`run_shift2_lt`**：`SingleChain.run_shift2_upto` 的**开区间版**
   （`hsafe : ∀ j, j < k`，末态允许是 accept）——拼装真正要的形（D31 §4.1 的结论）。
   另附 `run_shift2_lt_cfH`（配置写成 `cfH q L R`）。
2. **`run_state_lt`**：机器无关「状态不出块」归纳（`δ` 在块内闭合 ⟹ `run j` 也在块内），
   用来把 D35 的「不停机」升级成 `run_shift2_lt` 要的 `< bnd`。
3. **相一 `mulU`（`phase1_run`）**：`mulSteps a b` 步，出口逐字 = `mulU_run` 的出口。
4. **相接 1 步**（`SingleChain.switch_step_mulU`，`9 → 40`）。
5. **相二 `rm1`（`phase2_run`）**：`roundMoveSteps (a*b) c` 步，出口状态 **`0`**（全局 `31`）。
6. 🔴 **缺陷机器检查（`singleTM2_stuck` / `singleTM2_upto_31_stuck`）**：
   `roundMove_run` 的出口状态是 `0`（不是它的 `accept = 1`），而 `singleδ2` 只在
   `32`（`= 31 + 1`）上换相 ⇒ 全局 `31` 是 `singleTM2` 的**不动点**，
   整趟跑到 `31` 就永远停在那儿（既不 halted、也永不到 `accept`）。
   **五相拼装到此为止：`mulU → rm1` 成了，`rm1 → addU` 的接口是坏的（差 1：`31` vs `32`）。**

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/
import PvsNP.SingleChain
import PvsNP.MulUHsafe
import PvsNP.AddUHsafe
import PvsNP.CrossR

namespace PvsNP
namespace SingleFull

open PvsNP.HeadTM3
open PvsNP.SingleFix
open PvsNP.SingleChain
open PvsNP.MulUHsafe

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

/-! ## 1. 机器无关小件 -/

theorem move_state (M : TM ℕ ΓH) (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (d : Dir) : (M.move s l a r d).state = s := by
  cases d <;> (try cases l) <;> (try cases r) <;> rfl

/-- 未停机的配置走一步，状态 = 转移函数给的那个。 -/
theorem step_state (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) (hn : ¬ M.halted c) :
    (M.step c).state = (M.δ c.state c.head).1 := by
  rcases c with ⟨q, L, a, R⟩
  rw [TM.step, if_neg hn]
  obtain ⟨s, b, d⟩ := M.δ q a
  show (M.move s L b R d).state = s
  exact move_state M s L b R d

/-- 未停机 ⟹ 状态不等于 accept 也不等于 reject。 -/
theorem not_halted_ne (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) (h : ¬ M.halted c) :
    c.state ≠ M.accept ∧ c.state ≠ M.reject :=
  ⟨fun he => h (Or.inl he), fun he => h (Or.inr he)⟩

/-- **`run_state_lt`**：`δ` 在 `[0,bnd)` 内闭合 ⟹ 从块内出发永远在块内。 -/
theorem run_state_lt (M : TM ℕ ΓH) (bnd : ℕ)
    (hδ : ∀ (q : ℕ) (g : ΓH), q < bnd → (M.δ q g).1 < bnd) :
    ∀ (j : ℕ) (c : Cfg ℕ ΓH), c.state < bnd → (M.run j c).state < bnd
  | 0, c, h => h
  | j + 1, c, h => by
    rw [show j + 1 = 1 + j from by omega, TM.run_add (m := 1),
      show M.run 1 c = M.step c from rfl]
    show (M.run j (M.step c)).state < bnd
    by_cases hh : M.halted c
    · rw [TM.step_of_halted M hh]
      exact run_state_lt M bnd hδ j c h
    · exact run_state_lt M bnd hδ j (M.step c) (by rw [step_state M c hh]; exact hδ _ _ h)

/-! ## 2. 开区间版相间 run（`j < k` 的 `hsafe`） -/

theorem run_shift2_lt (M : TM ℕ ΓH) (hbl : M.blank = hz) (n c o bnd : ℕ)
    (hbnd : bnd ≤ 70 + c + n)
    (hδ : ∀ (q : ℕ) (g : ΓH), o + q < bnd → o + (M.δ q g).1 < bnd →
      q ≠ M.accept → q ≠ M.reject →
      singleδ2 n c (o + q) g = (o + (M.δ q g).1, (M.δ q g).2.1, (M.δ q g).2.2))
    (hbd : ∀ (q : ℕ) (g : ΓH), o + q < bnd → q ≠ M.accept → q ≠ M.reject →
      o + (M.δ q g).1 < bnd)
    (k : ℕ) (q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hb : o + q < bnd)
    (hsafe : ∀ j, j < k → o + (M.run j ⟨q, l, a, r⟩).state < bnd
      ∧ (M.run j ⟨q, l, a, r⟩).state ≠ M.accept
      ∧ (M.run j ⟨q, l, a, r⟩).state ≠ M.reject) :
    (singleTM2 n c).run k ⟨o + q, l, a, r⟩
      = ⟨o + (M.run k ⟨q, l, a, r⟩).state, (M.run k ⟨q, l, a, r⟩).left,
         (M.run k ⟨q, l, a, r⟩).head, (M.run k ⟨q, l, a, r⟩).right⟩ := by
  induction k generalizing q l a r with
  | zero => rfl
  | succ k ih =>
    have h0 := hsafe 0 (by omega)
    have hstem : (singleTM2 n c).step ⟨o + q, l, a, r⟩
        = ⟨o + (M.step ⟨q, l, a, r⟩).state, (M.step ⟨q, l, a, r⟩).left,
           (M.step ⟨q, l, a, r⟩).head, (M.step ⟨q, l, a, r⟩).right⟩ :=
      step_shift2 M hbl n c o bnd hbnd hδ q l a r hb
        (hbd q a hb h0.2.1 h0.2.2) h0.2.1 h0.2.2
    rw [show k + 1 = 1 + k from by omega, TM.run_add (m := 1),
      show (singleTM2 n c).run 1 ⟨o + q, l, a, r⟩ = (singleTM2 n c).step ⟨o + q, l, a, r⟩
        from rfl, hstem]
    have hstep_run : ∀ j, M.run j (M.step ⟨q, l, a, r⟩) = M.run (j + 1) ⟨q, l, a, r⟩ := by
      intro j
      have hh := TM.run_add (M := M) 1 j ⟨q, l, a, r⟩
      rw [show 1 + j = j + 1 from by omega] at hh
      exact hh.symm
    have hn : ¬ M.halted ⟨q, l, a, r⟩ := by
      intro hh
      rw [TM.halted] at hh
      exact hh.elim h0.2.1 h0.2.2
    have hb' : o + (M.step ⟨q, l, a, r⟩).state < bnd := by
      rw [step_state M ⟨q, l, a, r⟩ hn]
      exact hbd q a hb h0.2.1 h0.2.2
    have hsafe' : ∀ j, j < k → o + (M.run j (M.step ⟨q, l, a, r⟩)).state < bnd
        ∧ (M.run j (M.step ⟨q, l, a, r⟩)).state ≠ M.accept
        ∧ (M.run j (M.step ⟨q, l, a, r⟩)).state ≠ M.reject := by
      intro j hj
      rw [hstep_run j]
      exact hsafe (j + 1) (by omega)
    have key := ih (M.step ⟨q, l, a, r⟩).state (M.step ⟨q, l, a, r⟩).left
      (M.step ⟨q, l, a, r⟩).head (M.step ⟨q, l, a, r⟩).right hb' hsafe'
    rw [key, hstep_run k, show 1 + k = k + 1 from by omega]

/-- `cfH` 版（配置写成 `cfH q L R`）。 -/
theorem run_shift2_lt_cfH (M : TM ℕ ΓH) (hbl : M.blank = hz) (n c o bnd : ℕ)
    (hbnd : bnd ≤ 70 + c + n)
    (hδ : ∀ (q : ℕ) (g : ΓH), o + q < bnd → o + (M.δ q g).1 < bnd →
      q ≠ M.accept → q ≠ M.reject →
      singleδ2 n c (o + q) g = (o + (M.δ q g).1, (M.δ q g).2.1, (M.δ q g).2.2))
    (hbd : ∀ (q : ℕ) (g : ΓH), o + q < bnd → q ≠ M.accept → q ≠ M.reject →
      o + (M.δ q g).1 < bnd)
    (k : ℕ) (q : ℕ) (L R : List ΓH) (hb : o + q < bnd)
    (hsafe : ∀ j, j < k → o + (M.run j (cfH q L R)).state < bnd
      ∧ (M.run j (cfH q L R)).state ≠ M.accept
      ∧ (M.run j (cfH q L R)).state ≠ M.reject) :
    (singleTM2 n c).run k (cfH (o + q) L R)
      = ⟨o + (M.run k (cfH q L R)).state, (M.run k (cfH q L R)).left,
         (M.run k (cfH q L R)).head, (M.run k (cfH q L R)).right⟩ := by
  cases R with
  | nil =>
    exact run_shift2_lt M hbl n c o bnd hbnd hδ hbd k q L hz [] hb
      (by intro j hj; exact hsafe j hj)
  | cons b R' =>
    exact run_shift2_lt M hbl n c o bnd hbnd hδ hbd k q L b R' hb
      (by intro j hj; exact hsafe j hj)

/-! ## 3. `roundMove` 的「永不停机」（D34 思路，本文件自足重证） -/

theorem rmδ_zero (c : ℕ) (g : ΓH) : (RoundMove.roundMove c).δ 0 g = (0, g, Dir.stay) := by
  show RoundMove.rmδ c 0 g = (0, g, Dir.stay)
  unfold RoundMove.rmδ
  simp

theorem rm_snd_ne_accept (c q : ℕ) (g : ΓH) : (RoundMove.rmδ c q g).1 ≠ 1 := by
  unfold RoundMove.rmδ
  split_ifs <;> simp_all <;> omega

theorem rm_snd_ne_reject (c q : ℕ) (g : ΓH) : (RoundMove.rmδ c q g).1 ≠ 2 := by
  unfold RoundMove.rmδ
  split_ifs <;> simp_all <;> omega

/-- `δ` 永不产停机态 ⟹ 起点非停机 ⟹ 全程非停机（两条一起给）。 -/
theorem rm_run_ne (c : ℕ) :
    ∀ (j : ℕ) (x : Cfg ℕ ΓH), x.state ≠ (RoundMove.roundMove c).accept →
      x.state ≠ (RoundMove.roundMove c).reject →
      ((RoundMove.roundMove c).run j x).state ≠ (RoundMove.roundMove c).accept
        ∧ ((RoundMove.roundMove c).run j x).state ≠ (RoundMove.roundMove c).reject
  | 0, x, h1, h2 => ⟨h1, h2⟩
  | j + 1, x, h1, h2 => by
    obtain ⟨ha, hr⟩ := rm_run_ne c j x h1 h2
    have hn : ¬ (RoundMove.roundMove c).halted ((RoundMove.roundMove c).run j x) := by
      rintro (h | h)
      · exact ha h
      · exact hr h
    rw [TM.run_add (m := j) (n := 1),
      show (RoundMove.roundMove c).run 1 ((RoundMove.roundMove c).run j x)
        = (RoundMove.roundMove c).step ((RoundMove.roundMove c).run j x) from rfl,
      step_state (RoundMove.roundMove c) _ hn]
    exact ⟨rm_snd_ne_accept c _ _, rm_snd_ne_reject c _ _⟩

theorem rm_noHalt (c : ℕ) (j : ℕ) (q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (h1 : q ≠ 1) (h2 : q ≠ 2) :
    ¬ (RoundMove.roundMove c).halted ((RoundMove.roundMove c).run j ⟨q, l, a, r⟩) := by
  intro h
  obtain ⟨ha, hr⟩ := rm_run_ne c j ⟨q, l, a, r⟩ h1 h2
  rw [TM.halted] at h
  rcases h with h | h
  · exact ha h
  · exact hr h

/-! ## 4. 相一：`mulU` -/

theorem phase1_run (n c a b : ℕ) (L : List ΓH) :
    (singleTM2 n c).run (MulU.mulSteps a b) (entry a b L)
      = ⟨9, (MulU.mulU.run (MulU.mulSteps a b) (entry a b L)).left,
           (MulU.mulU.run (MulU.mulSteps a b) (entry a b L)).head,
           (MulU.mulU.run (MulU.mulSteps a b) (entry a b L)).right⟩ := by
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
    (MulU.mulSteps a b) 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))
    (by
      have h0 := RoundMove.cfH_state 0 L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))
      omega)
    (fun j hj => by
      have hH : ¬ MulU.mulU.halted (MulU.mulU.run j
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))) :=
        mulU_hsafe a b L j hj
      obtain ⟨h1, h2⟩ := not_halted_ne MulU.mulU _ hH
      have hlt : (MulU.mulU.run j
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state < 31 :=
        run_state_lt MulU.mulU 31 (fun q g hq => mulUδ_lt q g hq) j
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
          (by
            have h0 := RoundMove.cfH_state 0 L
              (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))
            omega)
      exact ⟨by omega, h1, h2⟩)
  rw [h, MulU.mulU_run, RoundMove.cfH_state]

/-- 相一出口逐字（`mulU_run` 的形）。 -/
theorem phase1_exit (n c a b : ℕ) (L : List ΓH) :
    (singleTM2 n c).run (MulU.mulSteps a b) (entry a b L)
      = cfH 9 (List.replicate (a+b+1) hz ++ L) (List.replicate (a*b) hw ++ [hz]) := by
  have h := phase1_run n c a b L
  rw [show (MulU.mulU.run (MulU.mulSteps a b) (entry a b L))
      = cfH 9 (List.replicate (a+b+1) hz ++ L) (List.replicate (a*b) hw ++ [hz])
      from MulU.mulU_run a b L] at h
  rw [h]
  cases List.replicate (a*b) hw ++ [hz] with
  | nil => rfl
  | cons x R' => rfl

theorem rm_noHalt_cfH (c : ℕ) (j : ℕ) (q : ℕ) (L R : List ΓH)
    (h1 : q ≠ 1) (h2 : q ≠ 2) :
    ¬ (RoundMove.roundMove c).halted ((RoundMove.roundMove c).run j (cfH q L R)) := by
  cases R with
  | nil => exact rm_noHalt c j q L hz [] h1 h2
  | cons x R' => exact rm_noHalt c j q L x R' h1 h2

/-- 相接一步，`cfH` 形：`9 → 40`。 -/
theorem switch_cfH (n c : ℕ) (L R : List ΓH) :
    (singleTM2 n c).run 1 (cfH 9 L R) = cfH 40 L R := by
  cases R with
  | nil => exact switch_step_mulU n c L hz []
  | cons x R' => exact switch_step_mulU n c L x R'

/-! ## 5. 相二：`rm1`（`roundMove c`，偏移 `31`） -/

theorem cfH_left (q : ℕ) (L R : List ΓH) : (cfH q L R).left = L := by
  cases R <;> rfl

theorem rep_succ' (k : ℕ) (hk : 1 ≤ k) :
    List.replicate k hw = hw :: List.replicate (k - 1) hw := by
  conv_lhs => rw [show k = (k - 1) + 1 from by omega]
  rw [List.replicate_succ]

theorem phase2_run (n c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : List ΓH) :
    (singleTM2 n c).run (RoundMove.roundMoveSteps (a*b) c)
        (cfH 40 (hz :: (List.replicate (a+b) hz ++ L)) (List.replicate (a*b) hw ++ [hz]))
      = ⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ := by
  have hab : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
  have h := run_shift2_lt_cfH (RoundMove.roundMove c) rfl n c 31 (43 + c) (by omega)
    (fun q g hb hr h1 h2 => step_rm1_2 n c q (by omega) h1 h2 g (by omega))
    (fun q g hb h1 h2 => by
      have := rmδ_lt c q g
      show 31 + (RoundMove.rmδ c q g).1 < 43 + c
      omega)
    (RoundMove.roundMoveSteps (a*b) c) 9 (hz :: (List.replicate (a+b) hz ++ L))
    (List.replicate (a*b) hw ++ [hz])
    (by
      have h0 := RoundMove.cfH_state (31 + 9) (hz :: (List.replicate (a+b) hz ++ L))
        (List.replicate (a*b) hw ++ [hz])
      omega)
    (fun j hj => by
      have hnh := rm_noHalt_cfH c j 9 (hz :: (List.replicate (a+b) hz ++ L))
        (List.replicate (a*b) hw ++ [hz]) (by decide) (by decide)
      obtain ⟨h1, h2⟩ := not_halted_ne (RoundMove.roundMove c) _ hnh
      have hlt : ((RoundMove.roundMove c).run j
          (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
            (List.replicate (a*b) hw ++ [hz]))).state < 12 + c :=
        run_state_lt (RoundMove.roundMove c) (12 + c)
          (fun q g hq => by
            have h1 := rmδ_lt c q g
            show (RoundMove.rmδ c q g).1 < 12 + c
            omega)
          j (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
            (List.replicate (a*b) hw ++ [hz]))
          (by
            have h0 := RoundMove.cfH_state 9 (hz :: (List.replicate (a+b) hz ++ L))
              (List.replicate (a*b) hw ++ [hz])
            omega)
      exact ⟨by omega, h1, h2⟩)
  rw [h, RoundMove.roundMove_run, RoundMove.cfH_state, cfH_left]
  rw [rep_succ' (a*b) hab, List.cons_append]
  rfl

/-! ## 6. 拼装：`mulU → (1 步) → rm1`，跑到全局状态 `31` -/

theorem singleTM2_upto_31 (n c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : List ΓH) :
    (singleTM2 n c).run (MulU.mulSteps a b + (1 + RoundMove.roundMoveSteps (a*b) c))
        (entry a b L)
      = ⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ := by
  rw [TM.run_add (m := MulU.mulSteps a b), phase1_exit n c a b L]
  rw [show List.replicate (a+b+1) hz ++ L = hz :: (List.replicate (a+b) hz ++ L) from by
        rw [show a+b+1 = (a+b)+1 from by omega, List.replicate_succ, List.cons_append]]
  rw [show (1 : ℕ) + RoundMove.roundMoveSteps (a*b) c
      = 1 + RoundMove.roundMoveSteps (a*b) c from rfl, TM.run_add (m := 1)]
  exact (congrArg ((singleTM2 n c).run (RoundMove.roundMoveSteps (a*b) c))
    (switch_cfH n c (hz :: (List.replicate (a+b) hz ++ L))
      (List.replicate (a*b) hw ++ [hz]))).trans (phase2_run n c a b ha hb L)

/-! ## 7. 🔴 缺陷：全局状态 `31` 是 `singleTM2` 的不动点 -/

/-- `singleδ2` 在 `31` 上：`roundMove` 的状态 `0` 被抬成 `31 + 0 = 31`，原地不动。 -/
theorem singleδ2_31 (n c : ℕ) (g : ΓH) : singleδ2 n c 31 g = (31, g, Dir.stay) := by
  rw [singleδ2, if_neg (by omega : (31 : ℕ) ≠ 9), if_neg (by omega : ¬ (31 : ℕ) < 31),
    if_neg (by omega : (31 : ℕ) ≠ 32), if_neg (by omega : (31 : ℕ) ≠ 33),
    if_pos (by omega : (31 : ℕ) < 43 + c)]
  rw [show 31 - 31 = 0 from rfl, rmδ_zero]
  simp only [PvsNP.SinglePhase.lift]
  rw [if_pos (by omega : 31 + 0 < 43 + c)]

theorem singleTM2_step_31 (n c : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM2 n c).step ⟨31, l, a, r⟩ = ⟨31, l, a, r⟩ := by
  have ha : (singleTM2 n c).accept = 70 + c + n := rfl
  have hb : (singleTM2 n c).reject = 70 + c + n := rfl
  have hh : ¬ (singleTM2 n c).halted ⟨31, l, a, r⟩ := by
    intro h
    rw [TM.halted] at h
    have hs : (⟨31, l, a, r⟩ : Cfg ℕ ΓH).state = 31 := rfl
    rw [hs] at h
    omega
  simp only [TM.step, hh, if_false]
  show (singleTM2 n c).move (singleδ2 n c 31 a).1 l (singleδ2 n c 31 a).2.1 r
    (singleδ2 n c 31 a).2.2 = ⟨31, l, a, r⟩
  rw [singleδ2_31]
  rfl

/-- **`singleTM2_stuck`**：从 `31` 出发任意步数都原地不动。 -/
theorem singleTM2_stuck (n c : ℕ) :
    ∀ (j : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH),
      (singleTM2 n c).run j ⟨31, l, a, r⟩ = ⟨31, l, a, r⟩
  | 0, l, a, r => rfl
  | j + 1, l, a, r => by
    rw [show j + 1 = 1 + j from by omega, TM.run_add (m := 1),
      show (singleTM2 n c).run 1 ⟨31, l, a, r⟩ = (singleTM2 n c).step ⟨31, l, a, r⟩ from rfl,
      singleTM2_step_31]
    exact singleTM2_stuck n c j l a r

/-- 推论：从 `31` 出发永不停机（状态恒 `31`，而停机态是 `70+c+n`）。 -/
theorem singleTM2_noHalt_from_31 (n c : ℕ) (j : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ (singleTM2 n c).halted ((singleTM2 n c).run j ⟨31, l, a, r⟩) := by
  rw [singleTM2_stuck]
  have ha : (singleTM2 n c).accept = 70 + c + n := rfl
  have hb : (singleTM2 n c).reject = 70 + c + n := rfl
  intro h
  rw [TM.halted] at h
  have hs : (⟨31, l, a, r⟩ : Cfg ℕ ΓH).state = 31 := rfl
  rw [hs] at h
  omega

/-- **机器检查的缺陷陈述**：整趟跑到 `31` 后，再跑任意步都还在 `31`
（既不停机、也永不到 `accept = 70+c+n`）。即 `mulU → rm1` 之后**接不上** `addU`：
`singleδ2` 只在 `32`（`rm1` 的 accept 态 `31+1`）上换相，而 `roundMove_run` 的出口是状态 `0`。 -/
theorem singleTM2_upto_31_stuck (n c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : List ΓH)
    (j : ℕ) :
    (singleTM2 n c).run (MulU.mulSteps a b + (1 + RoundMove.roundMoveSteps (a*b) c) + j)
        (entry a b L)
      = ⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ := by
  rw [TM.run_add (m := MulU.mulSteps a b + (1 + RoundMove.roundMoveSteps (a*b) c)),
    singleTM2_upto_31 n c a b ha hb L]
  exact singleTM2_stuck n c j (hz :: (List.replicate (a+b) hz ++ L)) hw
    (List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz]))

/-! ## 8. `decide` 小例 -/

/-- 相接一步：`9 → 40`。 -/
theorem decide_switch :
    (singleTM2 1 1).run 1 ⟨9, [], hw, [hz]⟩ = ⟨40, [], hw, [hz]⟩ := by decide

/-- `31` 上的不动点（小参数直接跑 5 步）。 -/
theorem decide_stuck :
    (singleTM2 1 1).run 5 ⟨31, [hz], hw, [hw, hx, hw, hz]⟩
      = ⟨31, [hz], hw, [hw, hx, hw, hz]⟩ := by decide

/-- 整趟小例：`a = b = 1, c = 1, n = 1`，`mulSteps 1 1 + 1 + roundMoveSteps 1 1` 步后落在 `31`。 -/
theorem decide_upto_31 :
    (singleTM2 1 1).run (MulU.mulSteps 1 1 + (1 + RoundMove.roundMoveSteps 1 1))
        (entry 1 1 [])
      = ⟨31, [hz, hz, hz], hw, [hx, hw, hz]⟩ := by decide

end SingleFull
end PvsNP
