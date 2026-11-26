import PvsNP.StepNavDir
import PvsNP.StepA

/-!
# T3 · 缺件 D 装配第七步：整趟 `oneStep`（导航机 + 写槽 + 回槽）

`NOTES_T3_gapD_design.md` §6 第 7 行。

`stepA` 出口的头停在**源段终止符 `z`**（带子最右），第 0 格在**最左**；`toSlot0` 与写格机
都要求头落在**格内**。本文件补两台导航机，并用同一套 `eraseSlot ▸ pushSlot ▸ copyRun`
（`s`-边界版，`slotWriteS`）把新状态写回配置段第 0 格。

* `toMark3`：左走数三个 `s`，停在第三个（= `L` 头的地标 `s`）上。格内一律无 `s`，
  所以「数三个」是形状可判的，不需要数带子长度。
* `rearm`：把地标右边那格 `x^(q+1) z w^fill`（`readState` 涂出来的）**就地**改写成
  `o^(q+1) x w^fill` —— 三个 `x` 改 `o`、原来那个 `z` 改 `x`，宽度不变、符号不搬。
* `slotWriteS` = `eraseSlot ▸ pushSlot ▸ copyRun`（边界 `s`，`copyRun` 的 `L` 全称量化）。
* `slotNavX`：从源段终止符左走到新格的 `x`。
* `toSlot0`：左扫回槽位，顺手把新格的 `x` 写成 `z`（第 5 步的机，原样用）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace StepB

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 0. 小工具：编码段里没有 `s` / `y` / `x` -/

theorem rep_o_ne_s {n : ℕ} : ∀ c ∈ List.replicate n o, c ≠ s := by
  intro c hc
  have h : c = o := (List.mem_replicate.mp hc).2
  rw [h]; decide

theorem rep_w_ne_s {n : ℕ} : ∀ c ∈ List.replicate n w, c ≠ s := by
  intro c hc
  have h : c = w := (List.mem_replicate.mp hc).2
  rw [h]; decide

theorem rep_x_ne_s {n : ℕ} : ∀ c ∈ List.replicate n x, c ≠ s := by
  intro c hc
  have h : c = x := (List.mem_replicate.mp hc).2
  rw [h]; decide

theorem rep_x_ne_w {n : ℕ} : ∀ c ∈ List.replicate n x, c ≠ w := by
  intro c hc
  have h : c = x := (List.mem_replicate.mp hc).2
  rw [h]; decide

theorem rep_o_ne_x {n : ℕ} : ∀ c ∈ List.replicate n o, c ≠ x := by
  intro c hc
  have h : c = o := (List.mem_replicate.mp hc).2
  rw [h]; decide

theorem rep_w_ne_x {n : ℕ} : ∀ c ∈ List.replicate n w, c ≠ x := by
  intro c hc
  have h : c = w := (List.mem_replicate.mp hc).2
  rw [h]; decide

theorem encCellW_ne_s (W v : ℕ) : ∀ c ∈ encCellW W v, c ≠ s := by
  intro c hc
  rw [encCellW] at hc
  rcases List.mem_append.mp hc with h | h
  · exact rep_o_ne_s c h
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  exact rep_w_ne_s c h

theorem encHeadW_ne_s (W v : ℕ) : ∀ c ∈ encHeadW W v, c ≠ s := by
  intro c hc
  rw [encHeadW] at hc
  rcases List.mem_append.mp hc with h | h
  · exact rep_o_ne_s c h
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  exact rep_w_ne_s c h

theorem encCellsW_ne_s (W : ℕ) : ∀ (vs : List (ℕ × Bool)), ∀ c ∈ encCellsW W vs, c ≠ s
  | [], c, hc => by simp [encCellsW] at hc
  | (v, b) :: vs, c, hc => by
    rw [encCellsW] at hc
    rcases List.mem_append.mp hc with h | h
    · rcases b with _ | _
      · exact encCellW_ne_s W v c h
      · exact encHeadW_ne_s W v c h
    · exact encCellsW_ne_s W vs c h

theorem encU_ne_s (n : ℕ) : ∀ c ∈ Lookup.encU n, c ≠ s := by
  intro c hc
  rw [Lookup.encU] at hc
  rcases List.mem_append.mp hc with h | h
  · exact rep_o_ne_s c h
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  exact absurd h (by simp)

theorem encCellW_ne_x (W v : ℕ) : ∀ c ∈ encCellW W v, c ≠ x := by
  intro c hc
  rw [encCellW] at hc
  rcases List.mem_append.mp hc with h | h
  · exact rep_o_ne_x c h
  rcases List.mem_cons.mp h with h | h
  · rw [h]; decide
  exact rep_w_ne_x c h

/-! ## 0'. 常量两两不等（`simp` 用来定 `δ` 的分支） -/

theorem g_z_ne_x : (z : ΓL) ≠ x := by decide
theorem g_z_ne_s : (z : ΓL) ≠ s := by decide
theorem g_s_ne_x : (s : ΓL) ≠ x := by decide
theorem g_x_ne_z : (x : ΓL) ≠ z := by decide
theorem g_x_ne_s : (x : ΓL) ≠ s := by decide
theorem g_x_ne_w : (x : ΓL) ≠ w := by decide
theorem g_w_ne_x : (w : ΓL) ≠ x := by decide

/-! ## 1. `toMark3`：左走数三个 `s`，停在第三个（地标）上

状态 `0/1/2` = 已见 0/1/2 个 `s`（都左移）；`3` 接受（原地）、`4` 拒绝。 -/

/-- 左走数三个 `s`，停在地标上。 -/
def toMark3 : TM (Fin 5) ΓL where
  start := 0
  accept := 3
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then ((if g = s then (1 : Fin 5) else 0), g, Dir.left)
    else if q = 1 then ((if g = s then (2 : Fin 5) else 1), g, Dir.left)
    else if q = 2 then
      (if g = s then ((3 : Fin 5), g, Dir.stay) else (2, g, Dir.left))
    else (q, g, Dir.stay)

theorem toMark3_accept : toMark3.accept = (3 : Fin 5) := rfl
theorem toMark3_reject : toMark3.reject = (4 : Fin 5) := rfl

theorem tm3_ns0 (a : ΓL) (L R : List ΓL) (g : ΓL) (hg : g ≠ s) :
    toMark3.run 1 ⟨(0 : Fin 5), a :: L, g, R⟩ = ⟨(0 : Fin 5), L, a, g :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, toMark3, TM.move, hg]

theorem tm3_ns1 (a : ΓL) (L R : List ΓL) (g : ΓL) (hg : g ≠ s) :
    toMark3.run 1 ⟨(1 : Fin 5), a :: L, g, R⟩ = ⟨(1 : Fin 5), L, a, g :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, toMark3, TM.move, hg]

theorem tm3_ns2 (a : ΓL) (L R : List ΓL) (g : ΓL) (hg : g ≠ s) :
    toMark3.run 1 ⟨(2 : Fin 5), a :: L, g, R⟩ = ⟨(2 : Fin 5), L, a, g :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, toMark3, TM.move, hg]

theorem tm3_s0 (a : ΓL) (L R : List ΓL) :
    toMark3.run 1 ⟨(0 : Fin 5), a :: L, s, R⟩ = ⟨(1 : Fin 5), L, a, s :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, toMark3, TM.move]

theorem tm3_s1 (a : ΓL) (L R : List ΓL) :
    toMark3.run 1 ⟨(1 : Fin 5), a :: L, s, R⟩ = ⟨(2 : Fin 5), L, a, s :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, toMark3, TM.move]

theorem tm3_s2 (a : ΓL) (L R : List ΓL) :
    toMark3.run 1 ⟨(2 : Fin 5), a :: L, s, R⟩ = ⟨(3 : Fin 5), a :: L, s, R⟩ := by
  simp [TM.run, TM.step, TM.halted, toMark3, TM.move]

theorem tm3_fin (P R : List ΓL) :
    toMark3.run 1 ⟨(2 : Fin 5), P, s, R⟩ = ⟨(3 : Fin 5), P, s, R⟩ := by
  simp [TM.run, TM.step, TM.halted, toMark3, TM.move]

/-- 扫一段（全不含 `s`），停在紧随其后的 `s` 上。 -/
theorem tm3_scan (q : Fin 5) (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    ∀ (A : List ΓL), (∀ c ∈ A, c ≠ s) → ∀ (L R : List ΓL) (g : ΓL), g ≠ s →
    toMark3.run (A.length + 1) ⟨q, A ++ s :: L, g, R⟩ = ⟨q, L, s, A.reverse ++ g :: R⟩
  | [], _, L, R, g, hg => by
    rcases hq with rfl | rfl | rfl
    · exact tm3_ns0 s L R g hg
    · exact tm3_ns1 s L R g hg
    · exact tm3_ns2 s L R g hg
  | c :: A', hA, L, R, g, hg => by
    have hc : c ≠ s := hA c (by simp)
    have hA' : ∀ d ∈ A', d ≠ s := fun d hd => hA d (by simp [hd])
    have hshape : (c :: A') ++ s :: L = c :: (A' ++ s :: L) := rfl
    rw [show (c :: A').length + 1 = 1 + (A'.length + 1) by
      simp only [List.length_cons]; omega, hshape, TM.run_add]
    rcases hq with rfl | rfl | rfl
    · rw [tm3_ns0 c (A' ++ s :: L) R g hg,
        tm3_scan 0 (Or.inl rfl) A' hA' L (g :: R) c hc]
      simp [List.reverse_cons, List.append_assoc]
    · rw [tm3_ns1 c (A' ++ s :: L) R g hg,
        tm3_scan 1 (Or.inr (Or.inl rfl)) A' hA' L (g :: R) c hc]
      simp [List.reverse_cons, List.append_assoc]
    · rw [tm3_ns2 c (A' ++ s :: L) R g hg,
        tm3_scan 2 (Or.inr (Or.inr rfl)) A' hA' L (g :: R) c hc]
      simp [List.reverse_cons, List.append_assoc]

/-- 扫段时状态恒为 `q`（`i ≤ |A| + 1`，最后一格是「踩上 `s`」那步的前一步）。 -/
theorem tm3_scan_state (q : Fin 5) (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    ∀ (A : List ΓL), (∀ c ∈ A, c ≠ s) → ∀ (L R : List ΓL) (g : ΓL), g ≠ s → ∀ i : ℕ,
    i ≤ A.length + 1 → (toMark3.run i ⟨q, A ++ s :: L, g, R⟩).state = q
  | [], _, L, R, g, hg, i, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    interval_cases i
    · rfl
    · rcases hq with rfl | rfl | rfl
      · exact congrArg Cfg.state (tm3_ns0 s L R g hg)
      · exact congrArg Cfg.state (tm3_ns1 s L R g hg)
      · exact congrArg Cfg.state (tm3_ns2 s L R g hg)
  | c :: A', hA, L, R, g, hg, i, hi => by
    have hc : c ≠ s := hA c (by simp)
    have hA' : ∀ d ∈ A', d ≠ s := fun d hd => hA d (by simp [hd])
    have hshape : (c :: A') ++ s :: L = c :: (A' ++ s :: L) := rfl
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j ≤ A'.length + 1 := by simp only [List.length_cons] at hi; omega
      rw [show j + 1 = 1 + j by omega, hshape, TM.run_add]
      rcases hq with rfl | rfl | rfl
      · rw [tm3_ns0 c (A' ++ s :: L) R g hg]
        exact tm3_scan_state 0 (Or.inl rfl) A' hA' L (g :: R) c hc j hj
      · rw [tm3_ns1 c (A' ++ s :: L) R g hg]
        exact tm3_scan_state 1 (Or.inr (Or.inl rfl)) A' hA' L (g :: R) c hc j hj
      · rw [tm3_ns2 c (A' ++ s :: L) R g hg]
        exact tm3_scan_state 2 (Or.inr (Or.inr rfl)) A' hA' L (g :: R) c hc j hj

/-- **`toMark3` 主定理**：左扫 `X1`、`s`、`a2 :: X2'`、`s`、`b2 :: X3'`、`s`，停在地标上。 -/
theorem tm3_run (X1 X2' X3' : List ΓL) (a2 b2 : ΓL) (P : List ΓL)
    (h1 : ∀ c ∈ X1, c ≠ s) (h2 : ∀ c ∈ X2', c ≠ s) (ha2 : a2 ≠ s)
    (h3 : ∀ c ∈ X3', c ≠ s) (hb2 : b2 ≠ s)
    (g : ΓL) (hg : g ≠ s) (R : List ΓL) :
    toMark3.run (X1.length + X2'.length + X3'.length + 6)
      ⟨(0 : Fin 5), X1 ++ s :: (a2 :: (X2' ++ s :: (b2 :: (X3' ++ s :: P)))), g, R⟩
      = ⟨(3 : Fin 5), P, s,
          (b2 :: X3').reverse ++ s :: ((a2 :: X2').reverse ++ s :: (X1.reverse ++ g :: R))⟩ := by
  have h1s := tm3_scan 0 (Or.inl rfl) X1 h1 (a2 :: (X2' ++ s :: (b2 :: (X3' ++ s :: P)))) R g hg
  have h2s := tm3_s0 a2 (X2' ++ s :: (b2 :: (X3' ++ s :: P))) (X1.reverse ++ g :: R)
  have h3s := tm3_scan 1 (Or.inr (Or.inl rfl)) X2' h2 (b2 :: (X3' ++ s :: P))
    (s :: (X1.reverse ++ g :: R)) a2 ha2
  have h4s := tm3_s1 b2 (X3' ++ s :: P)
    (X2'.reverse ++ a2 :: s :: (X1.reverse ++ g :: R))
  have h5s := tm3_scan 2 (Or.inr (Or.inr rfl)) X3' h3 P
    (s :: (X2'.reverse ++ a2 :: s :: (X1.reverse ++ g :: R))) b2 hb2
  have h6s := tm3_fin P (X3'.reverse ++ b2 :: s ::
    (X2'.reverse ++ a2 :: s :: (X1.reverse ++ g :: R)))
  rw [show X1.length + X2'.length + X3'.length + 6
      = (X1.length + 1) + (1 + ((X2'.length + 1) + (1 + ((X3'.length + 1) + 1)))) by omega]
  rw [TM.run_add, h1s]
  rw [TM.run_add, h2s]
  rw [TM.run_add, h3s]
  rw [TM.run_add, h4s]
  rw [TM.run_add, h5s]
  rw [h6s]
  simp [List.reverse_cons]

/-- `toMark3` 中途不停机。 -/
theorem tm3_run_state (X1 X2' X3' : List ΓL) (a2 b2 : ΓL) (P : List ΓL)
    (h1 : ∀ c ∈ X1, c ≠ s) (h2 : ∀ c ∈ X2', c ≠ s) (ha2 : a2 ≠ s)
    (h3 : ∀ c ∈ X3', c ≠ s) (hb2 : b2 ≠ s)
    (g : ΓL) (hg : g ≠ s) (R : List ΓL) (i : ℕ)
    (hi : i < X1.length + X2'.length + X3'.length + 6) :
    (toMark3.run i ⟨(0 : Fin 5),
        X1 ++ s :: (a2 :: (X2' ++ s :: (b2 :: (X3' ++ s :: P)))), g, R⟩).state
      ≠ toMark3.accept ∧
    (toMark3.run i ⟨(0 : Fin 5),
        X1 ++ s :: (a2 :: (X2' ++ s :: (b2 :: (X3' ++ s :: P)))), g, R⟩).state
      ≠ toMark3.reject := by
  rw [toMark3_accept, toMark3_reject]
  have h1s := tm3_scan 0 (Or.inl rfl) X1 h1 (a2 :: (X2' ++ s :: (b2 :: (X3' ++ s :: P)))) R g hg
  have h2s := tm3_s0 a2 (X2' ++ s :: (b2 :: (X3' ++ s :: P))) (X1.reverse ++ g :: R)
  have h3s := tm3_scan 1 (Or.inr (Or.inl rfl)) X2' h2 (b2 :: (X3' ++ s :: P))
    (s :: (X1.reverse ++ g :: R)) a2 ha2
  have h4s := tm3_s1 b2 (X3' ++ s :: P)
    (X2'.reverse ++ a2 :: s :: (X1.reverse ++ g :: R))
  have h5s := tm3_scan 2 (Or.inr (Or.inr rfl)) X3' h3 P
    (s :: (X2'.reverse ++ a2 :: s :: (X1.reverse ++ g :: R))) b2 hb2
  have key : ∀ i, i < X1.length + X2'.length + X3'.length + 6 →
      (toMark3.run i ⟨(0 : Fin 5),
        X1 ++ s :: (a2 :: (X2' ++ s :: (b2 :: (X3' ++ s :: P)))), g, R⟩).state = (0 : Fin 5) ∨
      (toMark3.run i ⟨(0 : Fin 5),
        X1 ++ s :: (a2 :: (X2' ++ s :: (b2 :: (X3' ++ s :: P)))), g, R⟩).state = (1 : Fin 5) ∨
      (toMark3.run i ⟨(0 : Fin 5),
        X1 ++ s :: (a2 :: (X2' ++ s :: (b2 :: (X3' ++ s :: P)))), g, R⟩).state = (2 : Fin 5) := by
    intro i hi
    by_cases hA : i ≤ X1.length + 1
    · left; exact tm3_scan_state 0 (Or.inl rfl) X1 h1 _ R g hg i hA
    by_cases hB : i ≤ X1.length + X2'.length + 3
    · right; left
      obtain ⟨j, rfl⟩ : ∃ j, i = (X1.length + 1) + 1 + j := ⟨i - (X1.length + 1) - 1, by omega⟩
      have hj : j ≤ X2'.length + 1 := by omega
      rw [show (X1.length + 1) + 1 + j = (X1.length + 1) + (1 + j) by omega,
        TM.run_add, h1s, TM.run_add, h2s]
      exact tm3_scan_state 1 (Or.inr (Or.inl rfl)) X2' h2 _ _ a2 ha2 j hj
    · right; right
      obtain ⟨j, rfl⟩ : ∃ j, i = (X1.length + 1) + 1 + (X2'.length + 1) + 1 + j :=
        ⟨i - (X1.length + 1) - 1 - (X2'.length + 1) - 1, by omega⟩
      have hj : j ≤ X3'.length + 1 := by omega
      rw [show (X1.length + 1) + 1 + (X2'.length + 1) + 1 + j
          = (X1.length + 1) + (1 + ((X2'.length + 1) + (1 + j))) by omega,
        TM.run_add, h1s, TM.run_add, h2s, TM.run_add, h3s, TM.run_add, h4s]
      exact tm3_scan_state 2 (Or.inr (Or.inr rfl)) X3' h3 _ _ b2 hb2 j hj
  constructor
  · intro h3'
    rcases key i hi with h | h | h <;> rw [h] at h3' <;> exact absurd h3' (by decide)
  · intro h4'
    rcases key i hi with h | h | h <;> rw [h] at h4' <;> exact absurd h4' (by decide)

/-! ## 2. `rearm`：地标右边那格 `x^(q+1) z w^fill` → `o^(q+1) x w^fill` -/

/-- 就地「反涂」：`x` 改 `o` 一路右移，把格终止符 `z` 改成 `x`。 -/
def rearm : TM (Fin 4) ΓL where
  start := 0
  accept := 2
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then ((1 : Fin 4), g, Dir.right)
    else if q = 1 then
      (if g = x then ((1 : Fin 4), o, Dir.right)
       else if g = z then ((2 : Fin 4), x, Dir.stay) else ((3 : Fin 4), g, Dir.stay))
    else (q, g, Dir.stay)

theorem rearm_accept : rearm.accept = (2 : Fin 4) := rfl
theorem rearm_reject : rearm.reject = (3 : Fin 4) := rfl

theorem ra_go (P : List ΓL) (c : ΓL) (R : List ΓL) :
    rearm.run 1 ⟨(0 : Fin 4), P, s, c :: R⟩ = ⟨(1 : Fin 4), s :: P, c, R⟩ := by
  simp [TM.run, TM.step, TM.halted, rearm, TM.move]

/-- 环上一步：头在 `x`，右边还有 `x`：`x→o`、右移。 -/
theorem ra_xx (A : List ΓL) (R : List ΓL) :
    rearm.run 1 ⟨(1 : Fin 4), A, x, x :: R⟩ = ⟨(1 : Fin 4), o :: A, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, rearm, TM.move]

/-- 环上一步：头在 `x`，右边是 `z`：`x→o`、右移，头落到 `z`。 -/
theorem ra_xz (A : List ΓL) (R : List ΓL) :
    rearm.run 1 ⟨(1 : Fin 4), A, x, z :: R⟩ = ⟨(1 : Fin 4), o :: A, z, R⟩ := by
  simp [TM.run, TM.step, TM.halted, rearm, TM.move]

/-- 收尾一步：头在 `z`：`z→x`、原地，接受。 -/
theorem ra_zt (A : List ΓL) (R : List ΓL) :
    rearm.run 1 ⟨(1 : Fin 4), A, z, R⟩ = ⟨(2 : Fin 4), A, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, rearm, TM.move, g_z_ne_x]

/-- 环：从 `x` 起，右走 `m` 个 `x` 再吃一个 `z`。 -/
theorem ra_loop : ∀ (m : ℕ) (A R : List ΓL),
    rearm.run (m + 2) ⟨(1 : Fin 4), A, x, List.replicate m x ++ z :: R⟩
      = ⟨(2 : Fin 4), List.replicate (m + 1) o ++ A, x, R⟩
  | 0, A, R => by
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega, TM.run_add, List.replicate_zero, List.nil_append,
      ra_xz A R, ra_zt (o :: A) R]
    simp
  | m + 1, A, R => by
    rw [show (m + 1) + 2 = 1 + (m + 2) by omega, TM.run_add, List.replicate_succ,
      List.cons_append, ra_xx A (List.replicate m x ++ z :: R), ra_loop m (o :: A) R,
      es_rep_shift (m + 1) o A]

theorem rearm_run (m : ℕ) (P R : List ΓL) :
    rearm.run (m + 3) ⟨(0 : Fin 4), P, s, List.replicate (m + 1) x ++ z :: R⟩
      = ⟨(2 : Fin 4), List.replicate (m + 1) o ++ s :: P, x, R⟩ := by
  rw [show m + 3 = 1 + (m + 2) by omega, TM.run_add, List.replicate_succ, List.cons_append,
    ra_go P x (List.replicate m x ++ z :: R), ra_loop m (s :: P) R]

theorem ra_loop_state : ∀ (m : ℕ) (A R : List ΓL) (j : ℕ), j ≤ m + 1 →
    (rearm.run j ⟨(1 : Fin 4), A, x, List.replicate m x ++ z :: R⟩).state = (1 : Fin 4)
  | 0, A, R, j, hj => by
    have hj1 : j ≤ 1 := by omega
    interval_cases j
    · rfl
    · rw [List.replicate_zero, List.nil_append, ra_xz A R]
  | m + 1, A, R, j, hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj' : j' ≤ m + 1 := by omega
      rw [show j' + 1 = 1 + j' by omega, TM.run_add, List.replicate_succ, List.cons_append,
        ra_xx A (List.replicate m x ++ z :: R), ra_loop_state m (o :: A) R j' hj']

/-- `rearm` 中途不停机。 -/
theorem rearm_run_state (m : ℕ) (P R : List ΓL) (i : ℕ) (hi : i < m + 3) :
    (rearm.run i ⟨(0 : Fin 4), P, s, List.replicate (m + 1) x ++ z :: R⟩).state
      ≠ rearm.accept ∧
    (rearm.run i ⟨(0 : Fin 4), P, s, List.replicate (m + 1) x ++ z :: R⟩).state
      ≠ rearm.reject := by
  rw [rearm_accept, rearm_reject]
  have key : (rearm.run i ⟨(0 : Fin 4), P, s, List.replicate (m + 1) x ++ z :: R⟩).state
      = (0 : Fin 4) ∨
      (rearm.run i ⟨(0 : Fin 4), P, s, List.replicate (m + 1) x ++ z :: R⟩).state
      = (1 : Fin 4) := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · left; rfl
    · right
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j ≤ m + 1 := by omega
      rw [show j + 1 = 1 + j by omega, TM.run_add, List.replicate_succ, List.cons_append,
        ra_go P x (List.replicate m x ++ z :: R), ra_loop_state m (s :: P) R j hj]
  constructor
  · intro h
    rcases key with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  · intro h
    rcases key with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)

/-! ## 3. 写槽三件套（`s` 边界版）：`slotWriteS = eraseSlot ▸ pushSlot ▸ copyRun`

`rearm` 的出口是「头在 `o^(v+1)` 与填充 `w` 之间的 `x` 上」：
`⟨0, o^(v+1) ++ s :: L, x, w^(W-(v+2)) ++ s :: (encU k ++ R)⟩`。
这正好是第 6 步 `eraseSlot` / `pushSlot` 的入口（边界是 `s`），最后 `copyRun` 用
`pad = W-1` 把新值 `k`（源段就是紧挨 `s` 右边那格的 `o^(k+1) z`）写进原格。

出口左文是 `Carry.slotOut k (W-1) (s :: L)`（物理序 = 新格 `o^(k+1) x w^(W-k-2)` 后跟
`s` 和原样还源的 `o^(k+1)`），头停在源段终止符 `z` 上。 -/

/-- `s` 边界版「擦 → 推 → 抄」。 -/
def slotWriteS : TM (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL :=
  eraseSlot.seq (pushSlot.seq StepWrite.copyRun)

theorem slotWriteS_accept : slotWriteS.accept = Sum.inr (Sum.inr (8 : Fin 10)) := rfl
theorem slotWriteS_reject : slotWriteS.reject = Sum.inr (Sum.inr (9 : Fin 10)) := rfl

/-- 步数：三段之和 + 两次交接各 1 步。 -/
def swsSteps (v k W : ℕ) : ℕ :=
  (2 * v + 5) + 1 + ((4 * (v + 1) + 2) + 1 + Carry.csteps k (W - 1))

/-- 擦出来的 `w^(v+1)` 与格内填充的 `w^(W-(v+2))` 首尾相接成 `w^(W-1)`。 -/
theorem sws_fill (v W : ℕ) (X : List ΓL) (hvW : v + 2 ≤ W) :
    List.replicate (v + 1) w ++ (List.replicate (W - (v + 2)) w ++ X)
      = List.replicate (W - 1) w ++ X := by
  rw [← List.append_assoc, ← List.replicate_add,
    show v + 1 + (W - (v + 2)) = W - 1 by omega]

/-- **`slotWriteS` 主干（含全程不停机）**。 -/
theorem slotWriteS_run_aux (W v k : ℕ) (L R : List ΓL) (hvW : v + 2 ≤ W)
    (hk : k + 2 ≤ W - 1) :
    slotWriteS.run (swsSteps v k W)
        ⟨Sum.inl eraseSlot.start, List.replicate (v + 1) o ++ s :: L, x,
          List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩
      = ⟨Sum.inr (Sum.inr (8 : Fin 10)), Carry.slotOut k (W - 1) (s :: L), z, R⟩ ∧
    (∀ i < swsSteps v k W,
      (slotWriteS.run i ⟨Sum.inl eraseSlot.start, List.replicate (v + 1) o ++ s :: L, x,
          List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩).state
        ≠ slotWriteS.accept ∧
      (slotWriteS.run i ⟨Sum.inl eraseSlot.start, List.replicate (v + 1) o ++ s :: L, x,
          List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩).state
        ≠ slotWriteS.reject) := by
  -- `pushSlot` 出口：头 `x` 紧贴 `s`，右边 `w^(v+1) ++ w^(W-(v+2)) = w^(W-1)`
  have hps : pushSlot.run (4 * (v + 1) + 2)
      ⟨(0 : Fin 6), List.replicate (v + 1) w ++ s :: L, x,
        List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩
      = ⟨(1 : Fin 6), s :: L, x,
          List.replicate (W - 1) w ++ s :: (Lookup.encU k ++ R)⟩ := by
    rw [pushSlot_run v L (List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)),
      sws_fill v W (s :: (Lookup.encU k ++ R)) hvW]
  have hpsafe : ∀ i < 4 * (v + 1) + 2,
      (pushSlot.run i ⟨(0 : Fin 6), List.replicate (v + 1) w ++ s :: L, x,
        List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩).state
          ≠ pushSlot.accept ∧
      (pushSlot.run i ⟨(0 : Fin 6), List.replicate (v + 1) w ++ s :: L, x,
        List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩).state
          ≠ pushSlot.reject :=
    fun i hi => pushSlot_run_state v L
      (List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)) i (by omega)
  -- `pushSlot ▸ copyRun`
  have hcs := seq_round pushSlot StepWrite.copyRun (by rfl)
    (⟨(0 : Fin 6), List.replicate (v + 1) w ++ s :: L, x,
      List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩ : Cfg (Fin 6) ΓL)
    (4 * (v + 1) + 2)
    (⟨(1 : Fin 6), s :: L, x, List.replicate (W - 1) w ++ s :: (Lookup.encU k ++ R)⟩ :
      Cfg (Fin 6) ΓL)
    hps hpsafe (pushSlot_accept.symm) (Carry.csteps k (W - 1))
    (⟨(8 : Fin 10), Carry.slotOut k (W - 1) (s :: L), z, R⟩ : Cfg (Fin 10) ΓL)
    (Carry.copyRun_slot k (W - 1) (s :: L) R hk)
    (fun i hi => Carry.copyRun_slot_state k (W - 1) (s :: L) R hk i hi)
  -- `eraseSlot ▸ (pushSlot ▸ copyRun)`
  have h1 := seq_round eraseSlot (pushSlot.seq StepWrite.copyRun) (by rfl)
    (⟨eraseSlot.start, List.replicate (v + 1) o ++ s :: L, x,
      List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩ : Cfg (Fin 5) ΓL)
    (2 * v + 5)
    (⟨(3 : Fin 5), List.replicate (v + 1) w ++ s :: L, x,
      List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩ : Cfg (Fin 5) ΓL)
    (eraseSlot_run v L (List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)))
    (fun i hi => eraseSlot_run_state v L
      (List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)) i (by omega))
    (eraseSlot_accept.symm)
    (4 * (v + 1) + 2 + 1 + Carry.csteps k (W - 1))
    (⟨Sum.inr (8 : Fin 10), Carry.slotOut k (W - 1) (s :: L), z, R⟩ :
      Cfg (Fin 6 ⊕ Fin 10) ΓL)
    hcs.1 hcs.2
  exact ⟨h1.1, h1.2⟩

/-- **`slotWriteS` 主定理**：`o^(v+1) ⟨x⟩ w^fill | s | encU k` → 新格装 `k`，头回源段 `z`。 -/
theorem slotWriteS_run (W v k : ℕ) (L R : List ΓL) (hvW : v + 2 ≤ W)
    (hk : k + 2 ≤ W - 1) :
    slotWriteS.run (swsSteps v k W)
        ⟨Sum.inl eraseSlot.start, List.replicate (v + 1) o ++ s :: L, x,
          List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩
      = ⟨Sum.inr (Sum.inr (8 : Fin 10)), Carry.slotOut k (W - 1) (s :: L), z, R⟩ :=
  (slotWriteS_run_aux W v k L R hvW hk).1

/-- **`slotWriteS` 前缀安全**：`swsSteps` 步之内既不接受也不拒绝。 -/
theorem slotWriteS_run_state (W v k : ℕ) (L R : List ΓL) (hvW : v + 2 ≤ W)
    (hk : k + 2 ≤ W - 1) :
    ∀ i < swsSteps v k W,
      (slotWriteS.run i ⟨Sum.inl eraseSlot.start, List.replicate (v + 1) o ++ s :: L, x,
          List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩).state
        ≠ slotWriteS.accept ∧
      (slotWriteS.run i ⟨Sum.inl eraseSlot.start, List.replicate (v + 1) o ++ s :: L, x,
          List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩).state
        ≠ slotWriteS.reject :=
  (slotWriteS_run_aux W v k L R hvW hk).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `#eval` 复核（`W=5, v=1, k=1`，实测 `65` 步，出口物理 `s | o o x w w | s | o o ⟨z⟩`）。 -/
example : slotWriteS.run (swsSteps 1 1 5) ⟨Sum.inl eraseSlot.start, [o, o, s], x,
    [w, w, s, o, o, z]⟩
    = ⟨Sum.inr (Sum.inr (8 : Fin 10)), [o, o, s, w, w, x, o, o, s], z, []⟩ := by decide

/-! ## 4. `slotNavX`：从源段终止符左走回新格的 `x`

`slotWriteS` 出口头停在源段终止符 `z` 上，新写的那格在左边（`slotOut` 里的 `x`）。
格内符号是 `o` / `w` / `s`，都不等于 `x`，所以「左走撞 `x`」是形状可判的。 -/

/-- 左走直到踩上 `x`。状态 `0` 走、`1` 接受、`2` 拒绝。 -/
def slotNavX : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then (if g = x then ((1 : Fin 3), g, Dir.stay) else ((0 : Fin 3), g, Dir.left))
    else (q, g, Dir.stay)

theorem slotNavX_accept : slotNavX.accept = (1 : Fin 3) := rfl
theorem slotNavX_reject : slotNavX.reject = (2 : Fin 3) := rfl

theorem nx_ns (a : ΓL) (L R : List ΓL) (g : ΓL) (hg : g ≠ x) :
    slotNavX.run 1 ⟨(0 : Fin 3), a :: L, g, R⟩ = ⟨(0 : Fin 3), L, a, g :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, slotNavX, TM.move, hg]

theorem nx_hit (A : List ΓL) (R : List ΓL) :
    slotNavX.run 1 ⟨(0 : Fin 3), A, x, R⟩ = ⟨(1 : Fin 3), A, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, slotNavX, TM.move]

/-- 扫一段（全不含 `x`），停在紧随其后的 `x` 上。 -/
theorem nx_scan : ∀ (K : List ΓL), (∀ c ∈ K, c ≠ x) → ∀ (A R : List ΓL) (g : ΓL), g ≠ x →
    slotNavX.run (K.length + 2) ⟨(0 : Fin 3), K ++ x :: A, g, R⟩
      = ⟨(1 : Fin 3), A, x, K.reverse ++ g :: R⟩
  | [], _, A, R, g, hg => by
    rw [show ([] : List ΓL).length + 2 = 1 + 1 by simp, TM.run_add, List.nil_append,
      nx_ns x A R g hg, nx_hit A (g :: R)]
    simp
  | c :: K', hK, A, R, g, hg => by
    have hc : c ≠ x := hK c (by simp)
    have hK' : ∀ d ∈ K', d ≠ x := fun d hd => hK d (by simp [hd])
    rw [show (c :: K').length + 2 = 1 + (K'.length + 2) by
      rw [List.length_cons]; omega, TM.run_add, List.cons_append,
      nx_ns c (K' ++ x :: A) R g hg, nx_scan K' hK' A (g :: R) c hc]
    simp

theorem nx_scan_state : ∀ (K : List ΓL), (∀ c ∈ K, c ≠ x) → ∀ (A R : List ΓL) (g : ΓL),
    g ≠ x → ∀ i : ℕ, i ≤ K.length + 1 →
    (slotNavX.run i ⟨(0 : Fin 3), K ++ x :: A, g, R⟩).state = (0 : Fin 3)
  | [], _, A, R, g, hg, i, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    interval_cases i
    · rfl
    · rw [List.nil_append, nx_ns x A R g hg]
  | c :: K', hK, A, R, g, hg, i, hi => by
    have hc : c ≠ x := hK c (by simp)
    have hK' : ∀ d ∈ K', d ≠ x := fun d hd => hK d (by simp [hd])
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j ≤ K'.length + 1 := by simp only [List.length_cons] at hi; omega
      rw [show j + 1 = 1 + j by omega, TM.run_add, List.cons_append,
        nx_ns c (K' ++ x :: A) R g hg]
      exact nx_scan_state K' hK' A (g :: R) c hc j hj

/-- **`slotNavX` 主定理**：左走 `|K|+2` 步，停在 `x` 上。 -/
theorem slotNavX_run (K : List ΓL) (hK : ∀ c ∈ K, c ≠ x) (A R : List ΓL) (g : ΓL)
    (hg : g ≠ x) :
    slotNavX.run (K.length + 2) ⟨(0 : Fin 3), K ++ x :: A, g, R⟩
      = ⟨(1 : Fin 3), A, x, K.reverse ++ g :: R⟩ :=
  nx_scan K hK A R g hg

/-- **`slotNavX` 全程不停机**。 -/
theorem slotNavX_run_state (K : List ΓL) (hK : ∀ c ∈ K, c ≠ x) (A R : List ΓL) (g : ΓL)
    (hg : g ≠ x) (i : ℕ) (hi : i < K.length + 2) :
    (slotNavX.run i ⟨(0 : Fin 3), K ++ x :: A, g, R⟩).state ≠ slotNavX.accept ∧
    (slotNavX.run i ⟨(0 : Fin 3), K ++ x :: A, g, R⟩).state ≠ slotNavX.reject := by
  rw [slotNavX_accept, slotNavX_reject]
  have hi' : i ≤ K.length + 1 := by omega
  rw [nx_scan_state K hK A R g hg i hi']
  constructor <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `#eval` 复核：`K=[s,w,w]`，头在 `z`，3+2=5 步回到 `x`。 -/
example : slotNavX.run (([s, w, w] : List ΓL).length + 2)
    ⟨(0 : Fin 3), [s, w, w] ++ x :: [o, o, s], z, []⟩
    = ⟨(1 : Fin 3), [o, o, s], x, ([s, w, w] : List ΓL).reverse ++ [z]⟩ := by decide

/-! ## 5. 整趟 `oneStep`：`stepA ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`

接线（**不是**设计表第 7 行字面上的 `stepA ▸ slotWrite ▸ zMark ▸ toSlot0`）：`stepA` 出口把第 0 格
涂成 `x^(q+1) z w^fill`、把新符号 `k` 写进格区最后那一格、头停在最右源段 `z` 上。
所以要先 `toMark3` 数三个 `s` 回前地标、`rearm` 把第 0 格就地反涂成 `o^(q+1) ⟨x⟩ w^fill`，
再 `slotWriteS` 在**第 0 格**原地把新状态 `m` 写进去（源段 = 紧跟其后的镜像格的头 `o^(m+1) z`）。

**第 0 格争用**：`toSlot0` 左扫会把扫过的 `x` 改成 `z`。这里选**② 先写状态再扫描**：
`slotWriteS` 先把新状态写进第 0 格（那时它是 `o^(m+1) ⟨x⟩ w^fill`），`toSlot0` 的左扫随后
把那个 `x` 收成 `z`，正好把格子复原成 `encCellW W m`；`toSlot0` 的扫描区里再没有别的 `x`
（新格是唯一带 `x` 的格，`slotNavX` 已把头停到它上面）。不选①（扫描止步第 0 格之前）是因为
`toSlot0` 是第 5 步已证的机、陈述全称量化，改它就等于削弱既有定理；不选③（另造机）是因为
①的成本才是真的「改既有陈述」。

出口**逐字**是 `phase12_run_cfg` 的入口形状（`L := s :: L'`，状态槽回到配置段第 0 格）。
⚠ 口径：残留源段 `s :: encU k :: R6` 落在出口的 `R` 区里（逐字同形），下一趟查表阶段负责改写它；
`oneStep` 的出口状态是 `toSlot0.accept`（= `Sum.inr` 嵌套 5 层后的 `1`），要接成循环
（`T7`）时用 `TM.seq` 交接一步即可，本块不改任何既有陈述。

前提 `m + 2 ≤ W - 1`：新状态要过 `slotWriteS` 里 `copyRun` 的 `k + 2 ≤ pad = W - 1`（逐字同前提）。 -/

set_option synthInstance.maxSize 2000

abbrev QstepA : Type := Fin 4 ⊕ (Fin 3 ⊕ (Fin 4 ⊕ (Fin 5 ⊕ (Fin 6 ⊕ Fin 10))))
abbrev Qrest : Type := Fin 5 ⊕ (Fin 4 ⊕ ((Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ⊕ (Fin 3 ⊕ Fin 4)))
abbrev Qone : Type := QstepA ⊕ Qrest

/-- 整趟：`stepA ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`。 -/
def oneStep : TM Qone ΓL :=
  StepA.stepA.seq (toMark3.seq (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0))))

def oneStepIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Qone ΓL :=
  ⟨Sum.inl (Sum.inl (0 : Fin 4)), s :: L, o,
    (encCfgW W q (((m, false) :: A) ++ (a, true) :: (v, false) :: [])).tail
      ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩

def oneStepOut (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Qone ΓL :=
  ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (1 : Fin 4))))), s :: L, o,
    (encCfgW W m ((m, false) :: (A ++ (a, false) :: (k, true) :: []))).tail
      ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩

def oneStepSteps (W q m k a v : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  StepA.stepAsteps W q k a v ((m, false) :: A)
    + 1 + ((k + 1 + W * (A.length + 3) + W + 4)
      + 1 + ((q + 3) + 1 + (swsSteps q m W + 1 + ((W + 2) + 1 + (m + 3)))))

/-! ### 5.0 辅助：`toMark3` 的接线版（中段任意非空 `List`） -/

theorem exists_cons {α : Type} {l : List α} (h : l ≠ []) : ∃ a l', l = a :: l' := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, t, rfl⟩

/-- `toMark3` 的接线版：中段写成任意 `List`（只要求非空），步数 `|X1|+|X2|+|X3|+4`。 -/
theorem tm3_run3 (X1 X2 X3 P : List ΓL) (g : ΓL) (R : List ΓL)
    (h1 : ∀ c ∈ X1, c ≠ s) (h2 : ∀ c ∈ X2, c ≠ s) (h3 : ∀ c ∈ X3, c ≠ s)
    (hn2 : X2 ≠ []) (hn3 : X3 ≠ []) (hg : g ≠ s) :
    toMark3.run (X1.length + X2.length + X3.length + 4)
      ⟨(0 : Fin 5), X1 ++ s :: (X2 ++ s :: (X3 ++ s :: P)), g, R⟩
      = ⟨(3 : Fin 5), P, s,
          X3.reverse ++ s :: (X2.reverse ++ s :: (X1.reverse ++ g :: R))⟩ := by
  obtain ⟨a2, X2', rfl⟩ := exists_cons hn2
  obtain ⟨b2, X3', rfl⟩ := exists_cons hn3
  have hlen : X1.length + (a2 :: X2').length + (b2 :: X3').length + 4
      = X1.length + X2'.length + X3'.length + 6 := by
    simp only [List.length_cons]; omega
  rw [hlen]
  exact tm3_run X1 X2' X3' a2 b2 P h1 (fun c hc => h2 c (List.mem_cons_of_mem _ hc))
    (h2 a2 (by simp)) (fun c hc => h3 c (List.mem_cons_of_mem _ hc)) (h3 b2 (by simp))
    g hg R

/-! ### 5.1 `stepA` 出口的两段物理明文 -/

/-- `stepA` 出口第 0 格（`readState` 涂过 `x` 的），物理序。 -/
def swC0 (W q : ℕ) : List ΓL :=
  List.replicate (q + 1) x ++ (z :: List.replicate (W - (q + 2)) w)

/-- `stepA` 出口的格区（物理序）：镜像格 + `A` 的格 + 擦过的头格 + 新写的格。 -/
def swCells (W m a k : ℕ) (A : List (ℕ × Bool)) : List ΓL :=
  encCellsW W ((m, false) :: A) ++ (List.replicate (a + 1) o
    ++ (z :: List.replicate (k + 1) o ++ (x :: List.replicate (W - (k + 2)) w)))

theorem swC0_ne_s (W q : ℕ) : ∀ c ∈ swC0 W q, c ≠ s := by
  intro c hc
  simp only [swC0, List.mem_append, List.mem_replicate] at hc
  rcases hc with ⟨-, rfl⟩ | h
  · exact g_x_ne_s
  rcases List.mem_cons.mp h with rfl | h
  · exact g_z_ne_s
  exact rep_w_ne_s c h

theorem swCells_ne_s (W m a k : ℕ) (A : List (ℕ × Bool)) :
    ∀ c ∈ swCells W m a k A, c ≠ s := by
  intro c hc
  simp only [swCells] at hc
  rcases List.mem_append.mp hc with h | h
  · exact encCellsW_ne_s W ((m, false) :: A) c h
  rcases List.mem_append.mp h with h | h
  · exact rep_o_ne_s c h
  rcases List.mem_cons.mp h with rfl | h
  · exact g_z_ne_s
  rcases List.mem_append.mp h with h | h
  · exact rep_o_ne_s c h
  rcases List.mem_cons.mp h with rfl | h
  · exact g_x_ne_s
  exact rep_w_ne_s c h

theorem swC0_length (W q : ℕ) (hq : q + 2 ≤ W) : (swC0 W q).length = W := by
  simp only [swC0, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem swCells_length (W m a k : ℕ) (A : List (ℕ × Bool)) (haW : a + 2 = W)
    (hk : k + 2 ≤ W) (hA : ∀ v ∈ ((m, false) :: A), v.1 + 2 ≤ W) :
    (swCells W m a k A).length = W * (A.length + 3) := by
  have h2 : W * (A.length + 3) = W * (A.length + 1) + 2 * W := by ring
  rw [h2]
  simp only [swCells, List.length_append, List.length_replicate, List.length_cons]
  rw [encCellsW_length W ((m, false) :: A) hA]
  simp only [List.length_cons]
  omega

theorem swC0_rev (W q : ℕ) :
    (swC0 W q).reverse = List.replicate (W - (q + 2)) w ++ (z :: List.replicate (q + 1) x) := by
  simp [swC0, List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc]

theorem swCells_rev (W m a k : ℕ) (A : List (ℕ × Bool)) :
    (swCells W m a k A).reverse
      = List.replicate (W - (k + 2)) w ++ (x :: (List.replicate (k + 1) o
          ++ (z :: (encCellsW W ((m, false) :: A) ++ List.replicate (a + 1) o).reverse))) := by
  simp [swCells, List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc]

/-- `stepA` 出口左文（近端序）= `toMark3` 的入口形状。 -/
theorem stepAOut_left_form (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (StepA.stepAOut W q k a v ((m, false) :: A) (s :: L) R6).left
      = List.replicate (k + 1) o ++ (s :: ((swCells W m a k A).reverse
          ++ (s :: ((swC0 W q).reverse ++ (s :: L))))) := by
  rw [swCells_rev, swC0_rev]
  simp [StepA.stepAOut, List.append_assoc]
  omega

/-! ### 5.2 `stepA` 出口 → `slotWriteS` 入口的桥（源段 = 镜像格的头 `encU m`） -/

/-- `swCells` 劈出「源段 `encU m` + 其余」。 -/
theorem swCells_split (W m a k : ℕ) (A : List (ℕ × Bool)) (X : List ΓL) :
    swCells W m a k A ++ X
      = Lookup.encU m ++ (List.replicate (W - (m + 2)) w ++ (encCellsW W A
          ++ (List.replicate (a + 1) o ++ (z :: List.replicate (k + 1) o
            ++ (x :: List.replicate (W - (k + 2)) w)))) ++ X) := by
  simp only [swCells, encCellsW, Lookup.encU, CfgCodec.encCellW]
  simp [List.append_assoc, List.replicate]

/-- `oneStepOut` 的右文展开（物理序）。 -/
theorem oneStepOut_right (W m a k : ℕ) (A : List (ℕ × Bool)) (R6 : List ΓL) (haW : a + 2 = W) :
    (encCfgW W m ((m, false) :: (A ++ (a, false) :: (k, true) :: []))).tail
        ++ (s :: List.replicate (k + 1) o ++ z :: R6)
      = List.replicate m o ++ z :: (List.replicate (W - (m + 2)) w
          ++ (s :: (List.replicate (m + 1) o ++ z :: (List.replicate (W - (m + 2)) w
            ++ (encCellsW W A ++ (List.replicate (a + 1) o
              ++ (z :: List.replicate (k + 1) o ++ (x :: List.replicate (W - (k + 2)) w))))
            ++ s :: (List.replicate (k + 1) o ++ z :: R6))))) := by
  simp [encCfgW, encCellsW, StepPhase.encCellsW_append, CfgCodec.encCellW, CfgCodec.encHeadW,
    haW, List.append_assoc]


theorem swCells_ne_nil (W m a k : ℕ) (A : List (ℕ × Bool)) : swCells W m a k A ≠ [] := by
  simp [swCells, encCellsW, CfgCodec.encCellW]

theorem swC0_ne_nil (W q : ℕ) : swC0 W q ≠ [] := by
  simp [swC0]

/-- `toMark3` 接线版的前缀安全。 -/
theorem tm3_run3_state (X1 X2 X3 P : List ΓL) (g : ΓL) (R : List ΓL)
    (h1 : ∀ c ∈ X1, c ≠ s) (h2 : ∀ c ∈ X2, c ≠ s) (h3 : ∀ c ∈ X3, c ≠ s)
    (hn2 : X2 ≠ []) (hn3 : X3 ≠ []) (hg : g ≠ s) (i : ℕ)
    (hi : i < X1.length + X2.length + X3.length + 4) :
    (toMark3.run i ⟨(0 : Fin 5), X1 ++ s :: (X2 ++ s :: (X3 ++ s :: P)), g, R⟩).state
        ≠ toMark3.accept ∧
    (toMark3.run i ⟨(0 : Fin 5), X1 ++ s :: (X2 ++ s :: (X3 ++ s :: P)), g, R⟩).state
        ≠ toMark3.reject := by
  obtain ⟨a2, X2', rfl⟩ := exists_cons hn2
  obtain ⟨b2, X3', rfl⟩ := exists_cons hn3
  have hlen : X1.length + (a2 :: X2').length + (b2 :: X3').length + 4
      = X1.length + X2'.length + X3'.length + 6 := by
    simp only [List.length_cons]; omega
  rw [hlen] at hi
  exact tm3_run_state X1 X2' X3' a2 b2 P h1 (fun c hc => h2 c (List.mem_cons_of_mem _ hc))
    (h2 a2 (by simp)) (fun c hc => h3 c (List.mem_cons_of_mem _ hc)) (h3 b2 (by simp))
    g hg R i hi


/-! ### 5.3 五段的落点常量 -/

/-- `stepA` 出口（第 1–6 段之后）。 -/
def midA (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QstepA ΓL :=
  StepA.stepAOut W q k a v ((m, false) :: A) (s :: L) R6

/-- `toMark3` 出口：头停在前地标 `s`。 -/
def midB (W q m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 5) ΓL :=
  ⟨(3 : Fin 5), L, s,
    swC0 W q ++ s :: (swCells W m a k A ++ s :: (List.replicate (k + 1) o ++ z :: R6))⟩

/-- `rearm` 出口：第 0 格反涂成 `o^(q+1) ⟨x⟩ w^fill`。 -/
def midC (W q m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(2 : Fin 4), List.replicate (q + 1) o ++ s :: L, x,
    List.replicate (W - (q + 2)) w
      ++ s :: (swCells W m a k A ++ s :: (List.replicate (k + 1) o ++ z :: R6))⟩

/-- `slotWriteS` 读完之后剩下的右文（源段 `encU m` 之外）。 -/
def swTail (W m a k : ℕ) (A : List (ℕ × Bool)) (R6 : List ΓL) : List ΓL :=
  List.replicate (W - (m + 2)) w
    ++ (encCellsW W A ++ (List.replicate (a + 1) o
      ++ (z :: List.replicate (k + 1) o ++ (x :: List.replicate (W - (k + 2)) w))))
    ++ s :: (List.replicate (k + 1) o ++ z :: R6)

/-- `slotWriteS` 出口：第 0 格装新状态 `m`，头回源段 `z`。 -/
def midD (W m a k : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inr (Sum.inr (8 : Fin 10)), Carry.slotOut m (W - 1) (s :: L), z, swTail W m a k A R6⟩

/-- `slotNavX` 出口：头回到新格的 `x`。 -/
def midE (W m a k : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 3) ΓL :=
  ⟨(1 : Fin 3), List.replicate m o ++ o :: s :: L, x,
    (List.replicate (W - (m + 2)) w ++ (s :: List.replicate (m + 1) o))
      ++ z :: swTail W m a k A R6⟩

/-- `toSlot0` 出口：状态槽回位，**逐字** = `phase12_run_cfg` 的入口形状。 -/
def midF (W m a k : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(1 : Fin 4), s :: L, o, List.replicate m o ++ z :: ((List.replicate (W - (m + 2)) w
    ++ (s :: List.replicate (m + 1) o)) ++ z :: swTail W m a k A R6)⟩

/-- 把落点配置按 `Sum.inr` 嵌进更深的求和（只换状态）。 -/
def liftR {Q₁ Q₂ : Type} (c : Cfg Q₂ ΓL) : Cfg (Q₁ ⊕ Q₂) ΓL :=
  ⟨Sum.inr c.state, c.left, c.head, c.right⟩

/-! ### 5.4 五段各自的 `run` / 前缀安全 -/

theorem seg_tm3_steps (W q m k a : ℕ) (A : List (ℕ × Bool)) (hq : q + 2 ≤ W)
    (haW : a + 2 = W) (hk : k + 2 ≤ W) (hAf : ∀ p ∈ ((m, false) :: A), p.1 + 2 ≤ W) :
    (List.replicate (k + 1) o).length + (swCells W m a k A).reverse.length
        + (swC0 W q).reverse.length + 4 = k + 1 + W * (A.length + 3) + W + 4 := by
  rw [List.length_reverse, List.length_reverse,
    swCells_length W m a k A haW hk hAf, swC0_length W q hq, List.length_replicate]

theorem seg_tm3_entry (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (⟨(0 : Fin 5), (midA W q m k a v A L R6).left, z, (midA W q m k a v A L R6).right⟩ :
        Cfg (Fin 5) ΓL)
      = ⟨(0 : Fin 5), List.replicate (k + 1) o ++ (s :: ((swCells W m a k A).reverse
          ++ (s :: ((swC0 W q).reverse ++ (s :: L))))), z, R6⟩ := by
  rw [midA, stepAOut_left_form]
  rfl

theorem seg_tm3 (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hk : k + 2 ≤ W)
    (hAf : ∀ p ∈ ((m, false) :: A), p.1 + 2 ≤ W) :
    toMark3.run (k + 1 + W * (A.length + 3) + W + 4)
      ⟨(0 : Fin 5), (midA W q m k a v A L R6).left, z, (midA W q m k a v A L R6).right⟩
      = midB W q m k a A L R6 := by
  have h := tm3_run3 (List.replicate (k + 1) o) (swCells W m a k A).reverse (swC0 W q).reverse
    L z R6 rep_o_ne_s
    (fun c hc => swCells_ne_s W m a k A c (List.mem_reverse.mp hc))
    (fun c hc => swC0_ne_s W q c (List.mem_reverse.mp hc))
    (fun h0 => swCells_ne_nil W m a k A (List.reverse_eq_nil_iff.mp h0))
    (fun h0 => swC0_ne_nil W q (List.reverse_eq_nil_iff.mp h0))
    g_z_ne_s
  rw [seg_tm3_steps W q m k a A hq haW hk hAf] at h
  rw [seg_tm3_entry]
  refine h.trans ?_
  simp [midB]

theorem seg_tm3_state (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hk : k + 2 ≤ W)
    (hAf : ∀ p ∈ ((m, false) :: A), p.1 + 2 ≤ W) (i : ℕ)
    (hi : i < k + 1 + W * (A.length + 3) + W + 4) :
    (toMark3.run i
        ⟨(0 : Fin 5), (midA W q m k a v A L R6).left, z, (midA W q m k a v A L R6).right⟩).state
        ≠ toMark3.accept ∧
    (toMark3.run i
        ⟨(0 : Fin 5), (midA W q m k a v A L R6).left, z, (midA W q m k a v A L R6).right⟩).state
        ≠ toMark3.reject := by
  have h := tm3_run3_state (List.replicate (k + 1) o) (swCells W m a k A).reverse
    (swC0 W q).reverse L z R6 rep_o_ne_s
    (fun c hc => swCells_ne_s W m a k A c (List.mem_reverse.mp hc))
    (fun c hc => swC0_ne_s W q c (List.mem_reverse.mp hc))
    (fun h0 => swCells_ne_nil W m a k A (List.reverse_eq_nil_iff.mp h0))
    (fun h0 => swC0_ne_nil W q (List.reverse_eq_nil_iff.mp h0))
    g_z_ne_s i
  rw [seg_tm3_steps W q m k a A hq haW hk hAf] at h
  rw [seg_tm3_entry]
  exact h hi

theorem seg_rearm (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    rearm.run (q + 3)
      ⟨(0 : Fin 4), (midB W q m k a A L R6).left, (midB W q m k a A L R6).head,
        (midB W q m k a A L R6).right⟩
      = midC W q m k a A L R6 := by
  have h := rearm_run q L (List.replicate (W - (q + 2)) w
    ++ s :: (swCells W m a k A ++ s :: (List.replicate (k + 1) o ++ z :: R6)))
  simpa only [midB, midC, swC0, List.append_assoc, List.cons_append] using h

theorem seg_rearm_state (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (i : ℕ) (hi : i < q + 3) :
    (rearm.run i ⟨(0 : Fin 4), (midB W q m k a A L R6).left, (midB W q m k a A L R6).head,
        (midB W q m k a A L R6).right⟩).state ≠ rearm.accept ∧
    (rearm.run i ⟨(0 : Fin 4), (midB W q m k a A L R6).left, (midB W q m k a A L R6).head,
        (midB W q m k a A L R6).right⟩).state ≠ rearm.reject := by
  have h := rearm_run_state q L (List.replicate (W - (q + 2)) w
    ++ s :: (swCells W m a k A ++ s :: (List.replicate (k + 1) o ++ z :: R6))) i hi
  simpa only [midB, swC0, List.append_assoc, List.cons_append] using h

theorem seg_sws_right (W q m k a : ℕ) (A : List (ℕ × Bool)) (R6 : List ΓL) :
    List.replicate (W - (q + 2)) w
        ++ s :: (swCells W m a k A ++ s :: (List.replicate (k + 1) o ++ z :: R6))
      = List.replicate (W - (q + 2)) w ++ s :: (Lookup.encU m ++ swTail W m a k A R6) := by
  rw [swCells_split]
  simp [swTail, List.append_assoc]

theorem seg_sws (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hqW : q + 2 ≤ W) (hm : m + 2 ≤ W - 1) :
    slotWriteS.run (swsSteps q m W)
      ⟨Sum.inl eraseSlot.start, (midC W q m k a A L R6).left, (midC W q m k a A L R6).head,
        (midC W q m k a A L R6).right⟩
      = ⟨Sum.inr (Sum.inr (8 : Fin 10)), Carry.slotOut m (W - 1) (s :: L), z,
          swTail W m a k A R6⟩ := by
  have h := slotWriteS_run W q m L (swTail W m a k A R6) hqW hm
  simpa only [midC, seg_sws_right W q m k a A R6] using h

theorem seg_sws_state (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hqW : q + 2 ≤ W) (hm : m + 2 ≤ W - 1) (i : ℕ) (hi : i < swsSteps q m W) :
    (slotWriteS.run i ⟨Sum.inl eraseSlot.start, (midC W q m k a A L R6).left,
        (midC W q m k a A L R6).head, (midC W q m k a A L R6).right⟩).state
        ≠ slotWriteS.accept ∧
    (slotWriteS.run i ⟨Sum.inl eraseSlot.start, (midC W q m k a A L R6).left,
        (midC W q m k a A L R6).head, (midC W q m k a A L R6).right⟩).state
        ≠ slotWriteS.reject := by
  have h := slotWriteS_run_state W q m L (swTail W m a k A R6) hqW hm i hi
  simpa only [midC, seg_sws_right W q m k a A R6] using h

theorem seg_nav_K (W m : ℕ) :
    (List.replicate (m + 1) o ++ (s :: List.replicate (W - (m + 2)) w)).reverse
      = List.replicate (W - (m + 2)) w ++ (s :: List.replicate (m + 1) o) := by
  simp [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc]

theorem seg_nav_entry (W m a k : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (⟨(0 : Fin 3), (midD W m a k A L R6).left, (midD W m a k A L R6).head,
        (midD W m a k A L R6).right⟩ : Cfg (Fin 3) ΓL)
      = ⟨(0 : Fin 3), (List.replicate (m + 1) o ++ (s :: List.replicate (W - (m + 2)) w))
          ++ x :: (List.replicate (m + 1) o ++ s :: L), z, swTail W m a k A R6⟩ := by
  simp only [midD, Carry.slotOut, show W - 1 - (m + 1) = W - (m + 2) by omega]
  simp [List.append_assoc]

theorem seg_nav_Kmem (W m : ℕ) :
    ∀ c ∈ List.replicate (m + 1) o ++ (s :: List.replicate (W - (m + 2)) w), c ≠ x := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact rep_o_ne_x c h
  rcases List.mem_cons.mp h with rfl | h
  · exact g_s_ne_x
  exact rep_w_ne_x c h

theorem seg_nav_Klen (W m : ℕ) (hm : m + 2 ≤ W) :
    (List.replicate (m + 1) o ++ (s :: List.replicate (W - (m + 2)) w)).length = W := by
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

theorem seg_nav (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) (hm : m + 2 ≤ W) :
    slotNavX.run (W + 2)
      ⟨(0 : Fin 3), (midD W m a k A L R6).left, (midD W m a k A L R6).head,
        (midD W m a k A L R6).right⟩
      = midE W m a k A L R6 := by
  have h := slotNavX_run (List.replicate (m + 1) o ++ (s :: List.replicate (W - (m + 2)) w))
    (seg_nav_Kmem W m) (List.replicate (m + 1) o ++ s :: L) (swTail W m a k A R6) z g_z_ne_x
  rw [seg_nav_Klen W m hm] at h
  rw [seg_nav_entry]
  rw [h, midE, seg_nav_K W m, es_rep_shift m o (s :: L)]

theorem seg_nav_state (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hm : m + 2 ≤ W) (i : ℕ) (hi : i < W + 2) :
    (slotNavX.run i ⟨(0 : Fin 3), (midD W m a k A L R6).left, (midD W m a k A L R6).head,
        (midD W m a k A L R6).right⟩).state ≠ slotNavX.accept ∧
    (slotNavX.run i ⟨(0 : Fin 3), (midD W m a k A L R6).left, (midD W m a k A L R6).head,
        (midD W m a k A L R6).right⟩).state ≠ slotNavX.reject := by
  have h := slotNavX_run_state (List.replicate (m + 1) o ++ (s :: List.replicate (W - (m + 2)) w))
    (seg_nav_Kmem W m) (List.replicate (m + 1) o ++ s :: L) (swTail W m a k A R6) z g_z_ne_x i
    (by rw [seg_nav_Klen W m hm]; exact hi)
  rw [seg_nav_entry]
  exact h

theorem seg_slot0 (W m a k : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    toSlot0.run (m + 3)
      ⟨(0 : Fin 4), (midE W m a k A L R6).left, (midE W m a k A L R6).head,
        (midE W m a k A L R6).right⟩
      = midF W m a k A L R6 := by
  have hA : ∀ c ∈ List.replicate m o, slotAll c := by
    intro c hc
    exact Or.inl ((List.mem_replicate.mp hc).2)
  have h := toSlot0_run (List.replicate m o) hA L
    ((List.replicate (W - (m + 2)) w ++ (s :: List.replicate (m + 1) o))
      ++ z :: swTail W m a k A R6) x (Or.inr (Or.inr (Or.inr rfl)))
  simpa only [midE, midF, slotId_o, slotId_x, List.map_replicate, List.reverse_replicate,
    List.length_replicate, List.append_assoc] using h

theorem seg_slot0_state (W m a k : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) (i : ℕ)
    (hi : i < m + 3) :
    (toSlot0.run i ⟨(0 : Fin 4), (midE W m a k A L R6).left, (midE W m a k A L R6).head,
        (midE W m a k A L R6).right⟩).state ≠ toSlot0.accept ∧
    (toSlot0.run i ⟨(0 : Fin 4), (midE W m a k A L R6).left, (midE W m a k A L R6).head,
        (midE W m a k A L R6).right⟩).state ≠ toSlot0.reject := by
  have hA : ∀ c ∈ List.replicate m o, slotAll c := by
    intro c hc
    exact Or.inl ((List.mem_replicate.mp hc).2)
  have h := toSlot0_run_state (List.replicate m o) hA L
    ((List.replicate (W - (m + 2)) w ++ (s :: List.replicate (m + 1) o))
      ++ z :: swTail W m a k A R6) x (Or.inr (Or.inr (Or.inr rfl))) i
    (by simpa using hi)
  simpa only [midE] using h

/-- **第 7 步整趟**：`stepA ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`，
含出口形状与全程不停机。 -/
theorem oneStep_run_aux (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    oneStep.run (oneStepSteps W q m k a v A) (oneStepIn W q m k a v A L R6)
        = oneStepOut W q m k a v A L R6
      ∧ ∀ i < oneStepSteps W q m k a v A,
          (oneStep.run i (oneStepIn W q m k a v A L R6)).state ≠ oneStep.accept
          ∧ (oneStep.run i (oneStepIn W q m k a v A L R6)).state ≠ oneStep.reject := by
  have hAall : ∀ p ∈ (m, false) :: A, p.2 = false ∧ p.1 + 2 ≤ W := by
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]; exact ⟨rfl, by omega⟩
    · exact hA p h
  have hAf : ∀ p ∈ ((m, false) :: A), p.1 + 2 ≤ W := fun p hp => (hAall p hp).2
  -- 第 1–6 段
  have hSA := StepA.stepA_run W q k a v ((m, false) :: A) (s :: L) R6 hq haW hv hk hAall
  have hSAs := StepA.stepA_run_state W q k a v ((m, false) :: A) (s :: L) R6 hq haW hv hk hAall
  -- 第 5–7 段（`slotNavX ▸ toSlot0`）
  have h45 := seq_round slotNavX toSlot0 rfl
    (⟨(0 : Fin 3), (midD W m a k A L R6).left, (midD W m a k A L R6).head,
      (midD W m a k A L R6).right⟩ : Cfg (Fin 3) ΓL)
    (W + 2) (midE W m a k A L R6)
    (seg_nav W q m k a v A L R6 (by omega)) (seg_nav_state W q m k a v A L R6 (by omega)) rfl
    (m + 3) (midF W m a k A L R6) (seg_slot0 W m a k A L R6) (seg_slot0_state W m a k A L R6)
  -- 第 4 段
  have h345 := seq_round slotWriteS (slotNavX.seq toSlot0) rfl
    (⟨Sum.inl eraseSlot.start, (midC W q m k a A L R6).left, (midC W q m k a A L R6).head,
      (midC W q m k a A L R6).right⟩ : Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL)
    (swsSteps q m W)
    (⟨Sum.inr (Sum.inr (8 : Fin 10)), Carry.slotOut m (W - 1) (s :: L), z,
      swTail W m a k A R6⟩ : Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL)
    (seg_sws W q m k a v A L R6 hq (by omega)) (seg_sws_state W q m k a v A L R6 hq (by omega))
    rfl (W + 2 + 1 + (m + 3)) (liftR (midF W m a k A L R6)) h45.1 h45.2
  -- 第 3 段
  have h2345 := seq_round rearm (slotWriteS.seq (slotNavX.seq toSlot0)) rfl
    (⟨(0 : Fin 4), (midB W q m k a A L R6).left, (midB W q m k a A L R6).head,
      (midB W q m k a A L R6).right⟩ : Cfg (Fin 4) ΓL)
    (q + 3) (midC W q m k a A L R6)
    (seg_rearm W q m k a v A L R6) (seg_rearm_state W q m k a v A L R6) rfl
    (swsSteps q m W + 1 + (W + 2 + 1 + (m + 3))) (liftR (liftR (midF W m a k A L R6)))
    h345.1 h345.2
  -- 第 2 段
  have h12345 := seq_round toMark3
    (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0))) rfl
    (⟨(0 : Fin 5), (midA W q m k a v A L R6).left, z, (midA W q m k a v A L R6).right⟩ :
      Cfg (Fin 5) ΓL)
    (k + 1 + W * (A.length + 3) + W + 4) (midB W q m k a A L R6)
    (seg_tm3 W q m k a v A L R6 hq haW (by omega) hAf)
    (seg_tm3_state W q m k a v A L R6 hq haW (by omega) hAf) rfl
    (q + 3 + 1 + (swsSteps q m W + 1 + (W + 2 + 1 + (m + 3))))
    (liftR (liftR (liftR (midF W m a k A L R6)))) h2345.1 h2345.2
  -- 第 1 段
  obtain ⟨hfin, hsaf⟩ := seq_round StepA.stepA
    (toMark3.seq (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0)))) rfl
    (StepA.stepAIn W q k a v ((m, false) :: A) (s :: L) R6)
    (StepA.stepAsteps W q k a v ((m, false) :: A)) (midA W q m k a v A L R6)
    hSA hSAs rfl
    ((k + 1 + W * (A.length + 3) + W + 4)
      + 1 + ((q + 3) + 1 + (swsSteps q m W + 1 + ((W + 2) + 1 + (m + 3)))))
    (liftR (liftR (liftR (liftR (midF W m a k A L R6))))) h12345.1 h12345.2
  have hsteps : oneStepSteps W q m k a v A
      = StepA.stepAsteps W q k a v ((m, false) :: A)
        + 1 + ((k + 1 + W * (A.length + 3) + W + 4)
          + 1 + ((q + 3) + 1 + (swsSteps q m W + 1 + ((W + 2) + 1 + (m + 3))))) := rfl
  simp only [StepA.stepAIn] at hfin hsaf
  constructor
  · rw [hsteps]
    simp only [oneStep, oneStepIn]
    rw [hfin]
    simp only [oneStepOut]
    rw [oneStepOut_right W m a k A R6 haW]
    simp only [midF, liftR, swTail, List.append_assoc, List.cons_append]
  · intro i hi
    rw [hsteps] at hi
    exact hsaf i hi



/-- **第 7 步出口形状**（整趟 `oneStep`）。 -/
theorem oneStep_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    oneStep.run (oneStepSteps W q m k a v A) (oneStepIn W q m k a v A L R6)
      = oneStepOut W q m k a v A L R6 :=
  (oneStep_run_aux W q m k a v A L R6 hq haW hv hk hm hA).1

/-- **第 7 步全程不停机**（整趟 `oneStep`）。 -/
theorem oneStep_run_state (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    ∀ i < oneStepSteps W q m k a v A,
      (oneStep.run i (oneStepIn W q m k a v A L R6)).state ≠ oneStep.accept
      ∧ (oneStep.run i (oneStepIn W q m k a v A L R6)).state ≠ oneStep.reject :=
  (oneStep_run_aux W q m k a v A L R6 hq haW hv hk hm hA).2

set_option maxRecDepth 400000 in
set_option maxHeartbeats 20000000 in
/-- `#eval` 复核（`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`，实测 **226** 步，
出口物理 `s | o o o z w | s | o o o z w | o o o o z | o o x w w | s | o o ⟨z⟩`）。 -/
example : oneStep.run (oneStepSteps 5 1 2 1 3 2 []) (oneStepIn 5 1 2 1 3 2 [] [] [])
    = oneStepOut 5 1 2 1 3 2 [] [] [] := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 20000000 in
/-- `#eval` 复核（`W=6,q=3,m=1,k=1,a=4,v=2,A=[(1,false)]`，`L=[w,z]`、`R6=[y]`，实测 **251** 步）。 -/
example : oneStep.run (oneStepSteps 6 3 1 1 4 2 [(1, false)])
      (oneStepIn 6 3 1 1 4 2 [(1, false)] [w, z] [y])
    = oneStepOut 6 3 1 1 4 2 [(1, false)] [w, z] [y] := by decide

end StepB
end PvsNP
