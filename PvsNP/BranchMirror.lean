import PvsNP.StepNavDir
import PvsNP.StepBFree

/-!
# T3 · 左分支（`dir = 0`）的镜像导航/搬运机 `slotSep`

## 为什么还缺一台（缺件清单最后两块之一）

`dir = 1` 那支的写状态链是 `tail3 = moveRight ▸ copyRun ▸ backToSep`
（`StepBFree.tail3_run`）。`dir = 0` 那支的镜像骨架 `dirStepL = moveLeft ▸ eraseSlot ▸ pushSlot`
（`StepNavDir.dirStepL_run`）已经证好，**但它的出口喂不进 `copyRun`**：

```
dirStepL 出口（`dirStepL_run` 逐字）：
  ⟨inr(inr 1), s :: L0, x,  w^(v+1) ++ w^npad ++ o^(u+1) ++ z :: R⟩
copyRun 入口（`Carry.copyRun_slot` 逐字）：
  ⟨0,        L,      x,  w^pad ++ s :: encU k ++ R'⟩
```

差的就是空白段与源段之间的那个 **`s`**：`dir = 1` 时它是**下一格自己的分隔符**
（`tail9` 里现成的，`moveRight` 出口右文 `w^npad o^(u+1) z :: w^pad2 s :: encU kk :: R`），
`dir = 0` 时那一格在右边、拿不到 —— 所以左分支需要一台「导航到空白段末端、在最后一个 `w`
上写 `s`、再走回游标」的机，就是本文件的 `slotSep`。

⚠️ **不接 `slotSep` 直接写 `dirStepL ▸ copyRun` 是假证**（`#eval` 实测，`scratch/probe_mirror.lean` §4）：
`copyRun` 的 0 态是「右扫找 `s`」，喂进 `w^.. ++ encU u` 会**越过源段**去找区里别的 `s`，
把源段当空格吃掉、一路跑到带尾（实测 40 步后状态 `1`、右文已空），**永不接受**。
补上 `slotSep` 之后同一条带子 200 步内真跑到 `copyRun` 的接受态 `8`（探针 §3）。

## `slotSep` 的逐字契约（`slotSep_run`）

```
入口： L                              ⟨x⟩  w^n ++ g :: R          （n ≥ 1, g ∉ {w, x}）
出口： L                              ⟨x⟩  w^(n-1) ++ s :: g :: R       状态 3（接受）
步数： 2·n + 3（`slotSepsteps n`）
```

即：**左文一个符号不动**，头仍压在原来的游标 `x` 上，`s` 落在空白段的最后一格上，
源段 `g :: R` 原样留在 `s` 右边 —— 逐字就是 `copyRun` 的入口（`pad = n-1`, `k` 由源段定）。

工作段：`0` 右扫（`x`/`w` 都往右）；`2` 在最后一个 `w` 上写 `s`、左移；`1` 左扫回 `x`；
`3` 接受、`4` 拒绝。**状态用 `Fin 8`**：①`Fin 4` 会把字面量 `4` 回绕成 `0`，让 `start` 与
`reject` 撞在一起（这台机器的第一版就这么栽的，`#eval` 才发现）；②`Fin 5` 的 `OfNat` 实例把
类型写成 `Fin (4+1)`，后面步数账里 `rw [show 4 = 3+1]` 会连类型里那个 `4` 一起抽象掉，报
`motive is not type correct`。`Fin 8` 两个坑都躲开（`7` 不出现在任何步数账里）。

判据：零 sorry、零新 axiom（只 `propext` / `Quot.sound`）。
-/

namespace PvsNP
namespace BranchMirror

open PvsNP Lookup

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

/-- `0` 右扫（`x`/`w`）；`2` 在最后一个 `w` 上写 `s` 再左移；`1` 左扫回 `x`；`3` 接受；`4` 拒绝。 -/
def slotSep : TM (Fin 8) ΓL where
  start := 0
  accept := 3
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = w then (0, w, Dir.right)
       else if g = x then (0, x, Dir.right) else (2, g, Dir.left))
    else if q = 2 then
      (if g = w then (1, s, Dir.left) else (1, g, Dir.left))
    else if q = 1 then
      (if g = w then (1, w, Dir.left) else if g = x then (3, x, Dir.stay) else (1, g, Dir.left))
    else (q, g, Dir.stay)

theorem slotSep_accept : slotSep.accept = (3 : Fin 8) := rfl
theorem slotSep_reject : slotSep.reject = (4 : Fin 8) := rfl

/-- 工作态 `{0,1,2}` 都不是接受态 / 拒绝态（安全半句的两条一起给）。 -/
theorem ss_ne (q : Fin 8) (hq : q = 0 ∨ q = 1 ∨ q = 2) : q ≠ 3 ∧ q ≠ 4 := by
  rcases hq with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-! ## 2. 单步 -/

theorem ss_step_x (L : List ΓL) (g : ΓL) (R : List ΓL) :
    slotSep.run 1 ⟨0, L, x, g :: R⟩ = ⟨0, x :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, slotSep, TM.move,
    show (0 : Fin 8) ≠ 3 from by decide, show (0 : Fin 8) ≠ 4 from by decide,
    show x ≠ w from by decide]

theorem ss_step_w (L : List ΓL) (g : ΓL) (R : List ΓL) :
    slotSep.run 1 ⟨0, L, w, g :: R⟩ = ⟨0, w :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, slotSep, TM.move,
    show (0 : Fin 8) ≠ 3 from by decide, show (0 : Fin 8) ≠ 4 from by decide]

/-- 撞到非空白（源段首符号）：原样写回、左移一格、进 `2`。 -/
theorem ss_step_g (a : ΓL) (L : List ΓL) (R : List ΓL) (g : ΓL) (hg : g ≠ w) (hgx : g ≠ x) :
    slotSep.run 1 ⟨0, a :: L, g, R⟩ = ⟨2, L, a, g :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, slotSep, TM.move, hg, hgx,
    show (0 : Fin 8) ≠ 3 from by decide, show (0 : Fin 8) ≠ 4 from by decide]

/-- 在最后一个 `w` 上写 `s`、左移一格、进 `1`。 -/
theorem ss_step2_w (a : ΓL) (L : List ΓL) (R : List ΓL) :
    slotSep.run 1 ⟨2, a :: L, w, R⟩ = ⟨1, L, a, s :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, slotSep, TM.move,
    show (2 : Fin 8) ≠ 3 from by decide, show (2 : Fin 8) ≠ 4 from by decide]

/-- 左扫一步。 -/
theorem ss_step1_w (a : ΓL) (L : List ΓL) (R : List ΓL) :
    slotSep.run 1 ⟨1, a :: L, w, R⟩ = ⟨1, L, a, w :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, slotSep, TM.move,
    show (1 : Fin 8) ≠ 3 from by decide, show (1 : Fin 8) ≠ 4 from by decide]

/-- 左扫撞到游标 `x`：接受。 -/
theorem ss_step1_x (L : List ΓL) (R : List ΓL) :
    slotSep.run 1 ⟨1, L, x, R⟩ = ⟨3, L, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, slotSep, TM.move,
    show (1 : Fin 8) ≠ 4 from by decide, show x ≠ w from by decide]

/-! ## 3. 两段扫 -/

/-- `w^n ++ w :: X = w :: (w^n ++ X)`（全是 `w` 才能这样搬家）。 -/
theorem rep_cons : ∀ (n : ℕ) (X : List ΓL),
    List.replicate n w ++ w :: X = w :: (List.replicate n w ++ X)
  | 0, X => rfl
  | n + 1, X => by
    simp only [List.replicate_succ, List.cons_append, rep_cons n X]

/-- **右扫**：头压在 `h ∈ {x, w}` 上、右文是「全 `w` 的 `A` + 非空白 `g`」，
`|A|+1` 步后头压在 `g` 上、`A` 与原头符号全部进左文。 -/
theorem ss_scan : ∀ (A : List ΓL), (∀ c ∈ A, c = w) → ∀ (L : List ΓL) (h : ΓL), (h = x ∨ h = w) →
    ∀ (g : ΓL) (R : List ΓL), slotSep.run (A.length + 1) ⟨0, L, h, A ++ g :: R⟩
      = ⟨0, List.replicate A.length w ++ (h :: L), g, R⟩
  | [], _, L, h, hh, g, R => by
    simp only [List.length_nil, List.replicate_zero, List.nil_append]
    rcases hh with rfl | rfl
    · exact ss_step_x L g R
    · exact ss_step_w L g R
  | c :: A, hA, L, h, hh, g, R => by
    have hc : c = w := hA c (by simp)
    have hA' : ∀ d ∈ A, d = w := fun d hd => hA d (by simp [hd])
    subst hc
    rw [show (w :: A).length + 1 = 1 + (A.length + 1) by
      simp only [List.length_cons]; omega, List.cons_append, TM.run_add]
    rcases hh with rfl | rfl
    · rw [ss_step_x L w (A ++ g :: R), ss_scan A hA' (x :: L) w (Or.inr rfl) g R]
      simp only [List.length_cons]
      exact congrArg (fun l : List ΓL => (⟨0, l, g, R⟩ : Cfg (Fin 8) ΓL)) (rep_cons A.length (x :: L))
    · rw [ss_step_w L w (A ++ g :: R), ss_scan A hA' (w :: L) w (Or.inr rfl) g R]
      simp only [List.length_cons]
      exact congrArg (fun l : List ΓL => (⟨0, l, g, R⟩ : Cfg (Fin 8) ΓL)) (rep_cons A.length (w :: L))

/-- 右扫全程状态恒 `0`（含扫完停在 `g` 上那一刻）。 -/
theorem ss_scan_state : ∀ (A : List ΓL), (∀ c ∈ A, c = w) → ∀ (L : List ΓL) (h : ΓL),
    (h = x ∨ h = w) → ∀ (g : ΓL) (R : List ΓL) (i : ℕ), i ≤ A.length + 1 →
    (slotSep.run i ⟨0, L, h, A ++ g :: R⟩).state = (0 : Fin 8)
  | [], _, L, h, hh, g, R, i, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    interval_cases i
    · rfl
    · rcases hh with rfl | rfl
      · exact congrArg Cfg.state (ss_step_x L g R)
      · exact congrArg Cfg.state (ss_step_w L g R)
  | c :: A, hA, L, h, hh, g, R, i, hi => by
    have hc : c = w := hA c (by simp)
    have hA' : ∀ d ∈ A, d = w := fun d hd => hA d (by simp [hd])
    subst hc
    rcases i with _ | j
    · rfl
    · have hj : j ≤ A.length + 1 := by simp only [List.length_cons] at hi; omega
      rw [show j + 1 = 1 + j by omega, List.cons_append, TM.run_add]
      rcases hh with rfl | rfl
      · rw [ss_step_x L w (A ++ g :: R)]
        exact ss_scan_state A hA' (x :: L) w (Or.inr rfl) g R j hj
      · rw [ss_step_w L w (A ++ g :: R)]
        exact ss_scan_state A hA' (w :: L) w (Or.inr rfl) g R j hj

/-- **左扫回游标**：从「最后一个 `w` 已改成 `s`、头压在它左边那个 `w` 上」起，
`m+2` 步回到 `x` 并接受。 -/
theorem ss_back : ∀ (m : ℕ) (L R : List ΓL),
    slotSep.run (m + 2) ⟨1, List.replicate m w ++ x :: L, w, R⟩
      = ⟨3, L, x, List.replicate (m + 1) w ++ R⟩
  | 0, L, R => by
    have h1 : slotSep.run 1 ⟨1, List.replicate 0 w ++ x :: L, w, R⟩ = ⟨1, L, x, w :: R⟩ := by
      simp only [List.replicate_zero, List.nil_append]
      exact ss_step1_w x L R
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega, TM.run_add, h1, ss_step1_x L (w :: R)]
    simp
  | m + 1, L, R => by
    have h1 : slotSep.run 1 ⟨1, List.replicate (m + 1) w ++ x :: L, w, R⟩
        = ⟨1, List.replicate m w ++ x :: L, w, w :: R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact ss_step1_w w (List.replicate m w ++ x :: L) R
    rw [show (m + 1) + 2 = 1 + (m + 2) by omega, TM.run_add, h1, ss_back m L (w :: R)]
    simp only [List.replicate_succ, List.cons_append]
    rw [rep_cons m R]

/-- 左扫全程状态恒 `1`。 -/
theorem ss_back_state : ∀ (m : ℕ) (L R : List ΓL) (i : ℕ), i ≤ m + 1 →
    (slotSep.run i ⟨1, List.replicate m w ++ x :: L, w, R⟩).state = (1 : Fin 8)
  | 0, L, R, i, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    interval_cases i
    · rfl
    · have h1 : slotSep.run 1 ⟨1, List.replicate 0 w ++ x :: L, w, R⟩
          = ⟨1, L, x, w :: R⟩ := by
        simp only [List.replicate_zero, List.nil_append]
        exact ss_step1_w x L R
      rw [h1]
  | m + 1, L, R, i, hi => by
    rcases i with _ | j
    · rfl
    · have h1 : slotSep.run 1 ⟨1, List.replicate (m + 1) w ++ x :: L, w, R⟩
          = ⟨1, List.replicate m w ++ x :: L, w, w :: R⟩ := by
        rw [List.replicate_succ, List.cons_append]
        exact ss_step1_w w (List.replicate m w ++ x :: L) R
      rw [show j + 1 = 1 + j by omega, TM.run_add, h1]
      exact ss_back_state m L (w :: R) j (by omega)

/-! ## 4. 主定理 -/

/-- `slotSep` 的步数：`2n+3`。 -/
def slotSepsteps (n : ℕ) : ℕ := 2 * n + 3

/-- **`slotSep_run`**：右扫空白段、在最后一个 `w` 上写 `s`、走回游标。
左文 `L` 一个符号不动，头仍压 `x`，状态 `3`（接受）。 -/
theorem slotSep_run (n : ℕ) (L R : List ΓL) (g : ΓL) (hn : 1 ≤ n) (hg : g ≠ w) (hgx : g ≠ x) :
    slotSep.run (slotSepsteps n) ⟨0, L, x, List.replicate n w ++ g :: R⟩
      = ⟨3, L, x, List.replicate (n - 1) w ++ s :: g :: R⟩ := by
  have hcases : n = 1 ∨ ∃ k, n = k + 2 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · left; omega
    · right; exact ⟨n - 2, by omega⟩
  rcases hcases with rfl | ⟨k, rfl⟩
  · -- `n = 1`：`x` 一步、`w` 一步、撞 `g`、写 `s`（头正好落回 `x`）、接受
    have h1 : slotSep.run 2 ⟨0, L, x, w :: g :: R⟩ = ⟨0, w :: x :: L, g, R⟩ := by
      rw [show 2 = 1 + 1 by omega, TM.run_add, ss_step_x L w (g :: R), ss_step_w (x :: L) g R]
    have h3 : slotSep.run 3 ⟨0, L, x, w :: g :: R⟩ = ⟨2, x :: L, w, g :: R⟩ := by
      rw [show 3 = 2 + 1 by omega, TM.run_add, h1, ss_step_g w (x :: L) R g hg hgx]
    have h4 : slotSep.run 4 ⟨0, L, x, w :: g :: R⟩ = ⟨1, L, x, s :: g :: R⟩ := by
      rw [show 4 = 3 + 1 by omega, TM.run_add, h3, ss_step2_w x L (g :: R)]
    have h5 : slotSep.run 5 ⟨0, L, x, w :: g :: R⟩ = ⟨3, L, x, s :: g :: R⟩ := by
      rw [show 5 = 4 + 1 by omega, TM.run_add, h4, ss_step1_x L (s :: g :: R)]
    rw [show slotSepsteps 1 = 5 by decide]
    exact h5
  · -- `n = k+2`；相位端点：`k+3`（扫完）、`k+4`（撞 `g`）、`k+5`（写完 `s`）
    have h1 : slotSep.run (k + 3) ⟨0, L, x, List.replicate (k + 2) w ++ g :: R⟩
        = ⟨0, List.replicate (k + 2) w ++ x :: L, g, R⟩ := by
      have h := ss_scan (List.replicate (k + 2) w)
        (fun c hc => List.eq_of_mem_replicate hc) L x (Or.inl rfl) g R
      rw [show (List.replicate (k + 2) w).length + 1 = k + 3 by
        simp only [List.length_replicate]] at h
      simpa using h
    have h2 : slotSep.run (k + 4) ⟨0, L, x, List.replicate (k + 2) w ++ g :: R⟩
        = ⟨2, List.replicate (k + 1) w ++ x :: L, w, g :: R⟩ := by
      rw [show k + 4 = (k + 3) + 1 by omega, TM.run_add, h1]
      rw [show List.replicate (k + 2) w ++ x :: L = w :: (List.replicate (k + 1) w ++ x :: L) by
        rw [List.replicate_succ, List.cons_append]]
      exact ss_step_g w (List.replicate (k + 1) w ++ x :: L) R g hg hgx
    have h3 : slotSep.run (k + 5) ⟨0, L, x, List.replicate (k + 2) w ++ g :: R⟩
        = ⟨1, List.replicate k w ++ x :: L, w, s :: g :: R⟩ := by
      rw [show k + 5 = (k + 4) + 1 by omega, TM.run_add, h2]
      rw [show List.replicate (k + 1) w ++ x :: L = w :: (List.replicate k w ++ x :: L) by
        rw [List.replicate_succ, List.cons_append]]
      exact ss_step2_w w (List.replicate k w ++ x :: L) (g :: R)
    have h4 : slotSep.run ((k + 5) + (k + 2)) ⟨0, L, x, List.replicate (k + 2) w ++ g :: R⟩
        = ⟨3, L, x, List.replicate (k + 1) w ++ s :: g :: R⟩ := by
      rw [TM.run_add, h3, ss_back k L (s :: g :: R)]
    rw [show slotSepsteps (k + 2) = (k + 5) + (k + 2) by unfold slotSepsteps; omega]
    exact h4

/-- **`slotSep_run_state`**：到接受态之前既不是 `3` 也不是 `4`（两条都有）。 -/
theorem slotSep_run_state (n : ℕ) (L R : List ΓL) (g : ΓL) (hn : 1 ≤ n)
    (hg : g ≠ w) (hgx : g ≠ x) (i : ℕ) (hi : i < slotSepsteps n) :
    (slotSep.run i ⟨0, L, x, List.replicate n w ++ g :: R⟩).state ≠ (3 : Fin 8) ∧
    (slotSep.run i ⟨0, L, x, List.replicate n w ++ g :: R⟩).state ≠ (4 : Fin 8) := by
  have hcases : n = 1 ∨ ∃ k, n = k + 2 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · left; omega
    · right; exact ⟨n - 2, by omega⟩
  rcases hcases with rfl | ⟨k, rfl⟩
  · -- `n = 1`：`i < 5`，逐格真跑
    have hx : slotSep.run 1 ⟨0, L, x, w :: g :: R⟩ = ⟨0, x :: L, w, g :: R⟩ :=
      ss_step_x L w (g :: R)
    have h1 : slotSep.run 2 ⟨0, L, x, w :: g :: R⟩ = ⟨0, w :: x :: L, g, R⟩ := by
      rw [show 2 = 1 + 1 by omega, TM.run_add, hx, ss_step_w (x :: L) g R]
    have h3 : slotSep.run 3 ⟨0, L, x, w :: g :: R⟩ = ⟨2, x :: L, w, g :: R⟩ := by
      rw [show 3 = 2 + 1 by omega, TM.run_add, h1, ss_step_g w (x :: L) R g hg hgx]
    have h4 : slotSep.run 4 ⟨0, L, x, w :: g :: R⟩ = ⟨1, L, x, s :: g :: R⟩ := by
      rw [show 4 = 3 + 1 by omega, TM.run_add, h3, ss_step2_w x L (g :: R)]
    rw [show slotSepsteps 1 = 5 by decide] at hi
    have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi5 with rfl | rfl | rfl | rfl | rfl
    · exact ss_ne _ (Or.inl rfl)
    · exact ss_ne _ (Or.inl (congrArg Cfg.state hx))
    · exact ss_ne _ (Or.inl (congrArg Cfg.state h1))
    · exact ss_ne _ (Or.inr (Or.inr (congrArg Cfg.state h3)))
    · exact ss_ne _ (Or.inr (Or.inl (congrArg Cfg.state h4)))
  · -- `n = k+2`
    have h1 : slotSep.run (k + 3) ⟨0, L, x, List.replicate (k + 2) w ++ g :: R⟩
        = ⟨0, List.replicate (k + 2) w ++ x :: L, g, R⟩ := by
      have h := ss_scan (List.replicate (k + 2) w)
        (fun c hc => List.eq_of_mem_replicate hc) L x (Or.inl rfl) g R
      rw [show (List.replicate (k + 2) w).length + 1 = k + 3 by
        simp only [List.length_replicate]] at h
      simpa using h
    have h2 : slotSep.run (k + 4) ⟨0, L, x, List.replicate (k + 2) w ++ g :: R⟩
        = ⟨2, List.replicate (k + 1) w ++ x :: L, w, g :: R⟩ := by
      rw [show k + 4 = (k + 3) + 1 by omega, TM.run_add, h1]
      rw [show List.replicate (k + 2) w ++ x :: L = w :: (List.replicate (k + 1) w ++ x :: L) by
        rw [List.replicate_succ, List.cons_append]]
      exact ss_step_g w (List.replicate (k + 1) w ++ x :: L) R g hg hgx
    have h3 : slotSep.run (k + 5) ⟨0, L, x, List.replicate (k + 2) w ++ g :: R⟩
        = ⟨1, List.replicate k w ++ x :: L, w, s :: g :: R⟩ := by
      rw [show k + 5 = (k + 4) + 1 by omega, TM.run_add, h2]
      rw [show List.replicate (k + 1) w ++ x :: L = w :: (List.replicate k w ++ x :: L) by
        rw [List.replicate_succ, List.cons_append]]
      exact ss_step2_w w (List.replicate k w ++ x :: L) (g :: R)
    have hi' : i < (k + 5) + (k + 2) := by
      have h2' : slotSepsteps (k + 2) = (k + 5) + (k + 2) := by unfold slotSepsteps; omega
      omega
    rcases Nat.lt_or_ge i (k + 3) with hlt | hge
    · have h := ss_scan_state (List.replicate (k + 2) w)
        (fun c hc => List.eq_of_mem_replicate hc) L x (Or.inl rfl) g R i
        (by simp only [List.length_replicate]; omega)
      exact ss_ne _ (Or.inl h)
    · rcases Nat.lt_or_ge i (k + 4) with hlt2 | hge2
      · rw [show i = k + 3 by omega, h1]
        exact ss_ne _ (Or.inl rfl)
      · rcases Nat.lt_or_ge i (k + 5) with hlt3 | hge3
        · rw [show i = k + 4 by omega, h2]
          exact ss_ne _ (Or.inr (Or.inr rfl))
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge3
          have ht : t ≤ k + 1 := by omega
          rw [TM.run_add, h3]
          exact ss_ne _ (Or.inr (Or.inl (ss_back_state k L (s :: g :: R) t ht)))

/-! ## 5. 接到 `dir = 0` 的分支上（出口逐字 = `copyRun` 入口） -/

/-- **`slotSep_on_dirStepL`**：`dirStepL` 出口的空白段 `n = (v+1) + npad`、源段 `o^(u+1) z`。
跑 `2n+3` 步后：左文 `s :: L0`（一个符号不动）、头压 `x`、
右文 `w^(v+npad) ++ s :: o^(u+1) ++ z :: R`、状态 `3` ——
逐字是 `Carry.copyRun_slot` 的入口（`pad = v+npad`, `k = u`）。 -/
theorem slotSep_on_dirStepL (npad u v : ℕ) (L0 R : List ΓL) :
    slotSep.run (slotSepsteps (v + 1 + npad))
      ⟨0, s :: L0, x, List.replicate (v + 1 + npad) w ++ o :: (List.replicate u o ++ z :: R)⟩
      = ⟨3, s :: L0, x, List.replicate (v + npad) w ++ s ::
          o :: (List.replicate u o ++ z :: R)⟩ := by
  have h := slotSep_run (v + 1 + npad) (s :: L0) (List.replicate u o ++ z :: R) o
    (by omega) (by decide) (by decide)
  rw [show v + 1 + npad - 1 = v + npad by omega] at h
  exact h

end BranchMirror
end PvsNP

#print axioms PvsNP.BranchMirror.slotSep_run
#print axioms PvsNP.BranchMirror.slotSep_run_state
#print axioms PvsNP.BranchMirror.slotSep_on_dirStepL
