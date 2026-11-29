import PvsNP.DeviceGradedInst

/-!
# T38 · 具体 `M` 上的 codec：`simx` / `hstep` / `hpre`（+ `hacc`）真证

T37（`PvsNP/DeviceGradedInst.lean`）把 `DeviceLayerGraded` 的 `sim` 义务降到
「逐 `x` 单步同步 `simx` + 前缀命中 `hpre` + 验收 `hacc`」，但**在具体机器上没有写**。
本文件交一台**具体机器**并在它上面把这三件全部证掉。

## 具体机器（`eraseTM q`：把任意输入擦成内容无关的在家形）

状态 `Q ⊕ ES`（`ES = {p1, bk, rej}`），两相位：

* `p1`：右扫，把经过的每一格写成 `some false`（输入内容全丢）；
* 碰到第一个空白 ⇒ 再写一个 `some false` 并**左转**进 `bk`；
* `bk`：左行，遇 `some` 保持内容左移；碰到左侧空白 ⇒ 右移一格、进家 `Sum.inl q`（可接受）。

于是 `n` 格输入 → `0^(n+1)` 的在家形，**步数 `2n+2`，与内容无关**（`erase_run`）。
这正好接 `EnumLoop.loopTM` 的起跑形，而宽度 `n+1` 给出 `cq := X + 1`（`cq_eval`）。

## 设备机与三件义务

`M := finTM (threeTM (eraseTM q) trivTM (loopTM (B 0))) eQ eΓ`（`threeTM` 的第 2 段是
「立刻停机」的平凡机，所以 3 段 = 前缀 + 0 步 + 环，两个接缝 ⇒ `Tp x = 2|x|+4`）。

* `hpre`：`M.run (Tp x) (M.init x) = finEnc (encR (homeAt loop.start (0^(q.eval|x|))))`
  —— `erase_run` + `DevFour.three_run`（`n₂ = n₃ = 0`）+ `finEnc_run`；
* `hstep`：`simx x c c'` 取 `c = finEnc (encR c')`，单步由 `finTM_step` + `segment_step_inr`
  （右段 `step` 就是内层的编码像，**无前提**）；
* `hacc`：`M.accept = eQ (Sum.inr loop.accept)` + `gradedLoop_accept_eq`。

## 收口

`hsem_graded_full`：`B` 为**同 δ 族**（`hB : ∀ m, B m = B 0`）时，上机器无条件满足
`HSem j (X+1) M T`（只余语义假设 `hG` / `hInner`，都是关于内层机 `B` 的，不是 codec 的）。

判据：零 sorry / admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`（文末审计）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP
namespace DevMachine

open TM

variable {Q : Type} [DecidableEq Q]

/-! ## 1. 擦写前缀机 -/

/-- 前缀机内部状态：`p1` 右扫擦写、`bk` 左行回程、`rej` 占位（永不进入）。 -/
inductive ES where
  | p1
  | bk
  | rej
  deriving DecidableEq

/-- 转移表。`q` = 在家状态（进去即停机）。 -/
def eδ (q : Q) : Q ⊕ ES → Option Bool → (Q ⊕ ES) × Option Bool × Dir
  | Sum.inr .p1, some _ => (Sum.inr .p1, some false, Dir.right)
  | Sum.inr .p1, none => (Sum.inr .bk, some false, Dir.left)
  | Sum.inr .bk, some b => (Sum.inr .bk, some b, Dir.left)
  | Sum.inr .bk, none => (Sum.inl q, none, Dir.right)
  | _, a => (Sum.inr .rej, a, Dir.stay)

/-- **擦写前缀机**：任意 `x` → `homeAt (Sum.inl q) (0^(|x|+1))`，`2|x|+2` 步。 -/
def eraseTM (q : Q) : TM (Q ⊕ ES) (Option Bool) where
  start := Sum.inr .p1
  accept := Sum.inl q
  reject := Sum.inr .rej
  blank := none
  inp := some
  δ := eδ q

/-- `0^w` 的在家形（状态 `q`）。 -/
abbrev homeZ {Q' : Type} (q : Q') (w : ℕ) : Cfg Q' (Option Bool) :=
  EnumLoop.homeAt q (List.replicate w false)

theorem homeZ_succ {Q' : Type} (q : Q') (w : ℕ) :
    homeZ q (w + 1) = (⟨q, [none], some false, List.replicate w (some false)⟩ :
      Cfg Q' (Option Bool)) := by
  show EnumLoop.homeAt q (false :: List.replicate w false) = _
  rw [EnumLoop.homeAt_cons]
  simp [PvsNP.Count.pack, List.map_replicate]

/-! ## 2. 单步展开与非停机 -/

theorem not_halted_inr (q : Q) (s : ES) (hs : s ≠ ES.rej) (l r : List (Option Bool))
    (a : Option Bool) : ¬ (eraseTM q).halted ⟨Sum.inr s, l, a, r⟩ := by
  simp only [TM.halted, eraseTM]
  rintro (h | h)
  · exact Sum.inr_ne_inl h
  · exact hs (Sum.inr.inj h)

/-- 未停机时 `step` = `δ` + `move`（本机专用展开）。 -/
theorem step_def (q : Q) (s : Q ⊕ ES) (l r : List (Option Bool)) (a : Option Bool)
    (h : ¬ (eraseTM q).halted ⟨s, l, a, r⟩) :
    (eraseTM q).step ⟨s, l, a, r⟩
      = (eraseTM q).move ((eδ q) s a).1 l ((eδ q) s a).2.1 r ((eδ q) s a).2.2 := by
  show (if (eraseTM q).halted ⟨s, l, a, r⟩ then (⟨s, l, a, r⟩ : Cfg (Q ⊕ ES) (Option Bool))
      else let p := (eδ q) s a; (eraseTM q).move p.1 l p.2.1 r p.2.2) = _
  rw [if_neg h]

theorem p1_step_some_nil (q : Q) (P : List (Option Bool)) (b0 : Bool) :
    (eraseTM q).step ⟨Sum.inr .p1, P, some b0, []⟩
      = ⟨Sum.inr .p1, some false :: P, none, []⟩ := by
  rw [step_def _ _ _ _ _ (not_halted_inr q .p1 (by decide) _ _ _)]
  rfl

theorem p1_step_some_cons (q : Q) (P : List (Option Bool)) (b0 : Bool) (a : Option Bool)
    (L : List (Option Bool)) :
    (eraseTM q).step ⟨Sum.inr .p1, P, some b0, a :: L⟩
      = ⟨Sum.inr .p1, some false :: P, a, L⟩ := by
  rw [step_def _ _ _ _ _ (not_halted_inr q .p1 (by decide) _ _ _)]
  rfl

theorem p1_step_none_nil (q : Q) :
    (eraseTM q).step ⟨Sum.inr .p1, [], none, []⟩
      = ⟨Sum.inr .bk, [], none, [some false]⟩ := by
  rw [step_def _ _ _ _ _ (not_halted_inr q .p1 (by decide) _ _ _)]
  rfl

theorem p1_step_none_cons (q : Q) (b : Option Bool) (P : List (Option Bool)) :
    (eraseTM q).step ⟨Sum.inr .p1, b :: P, none, []⟩
      = ⟨Sum.inr .bk, P, b, [some false]⟩ := by
  rw [step_def _ _ _ _ _ (not_halted_inr q .p1 (by decide) _ _ _)]
  rfl

theorem bk_step_some_nil (q : Q) (b : Bool) (R : List (Option Bool)) :
    (eraseTM q).step ⟨Sum.inr .bk, [], some b, R⟩
      = ⟨Sum.inr .bk, [], none, some b :: R⟩ := by
  rw [step_def _ _ _ _ _ (not_halted_inr q .bk (by decide) _ _ _)]
  rfl

theorem bk_step_some_cons (q : Q) (b b' : Bool) (P R : List (Option Bool)) :
    (eraseTM q).step ⟨Sum.inr .bk, some b' :: P, some b, R⟩
      = ⟨Sum.inr .bk, P, some b', some b :: R⟩ := by
  rw [step_def _ _ _ _ _ (not_halted_inr q .bk (by decide) _ _ _)]
  rfl

theorem bk_step_none_nil (q : Q) :
    (eraseTM q).step ⟨Sum.inr .bk, [], none, []⟩
      = (⟨Sum.inl q, [none], none, []⟩ : Cfg (Q ⊕ ES) (Option Bool)) := by
  rw [step_def _ _ _ _ _ (not_halted_inr q .bk (by decide) _ _ _)]
  rfl

theorem bk_step_none_cons (q : Q) (c : Option Bool) (R : List (Option Bool)) :
    (eraseTM q).step ⟨Sum.inr .bk, [], none, c :: R⟩
      = (⟨Sum.inl q, [none], c, R⟩ : Cfg (Q ⊕ ES) (Option Bool)) := by
  rw [step_def _ _ _ _ _ (not_halted_inr q .bk (by decide) _ _ _)]
  rfl

/-! ## 3. 运行引理（两相位 + 合成） -/

/-- `m` 个 `some false` 格（擦写后的左文）。 -/
abbrev zrep (m : ℕ) : List (Option Bool) := List.replicate m (some false)

theorem zrep_succ (m : ℕ) : zrep (m + 1) = some false :: zrep m := rfl
theorem zrep_zero : zrep 0 = ([] : List (Option Bool)) := rfl

theorem zrep_append_cons (m : ℕ) (P : List (Option Bool)) :
    zrep m ++ some false :: P = zrep (m + 1) ++ P := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [zrep_succ m, zrep_succ (m + 1), List.cons_append]
    exact congrArg (List.cons (some false)) ih

theorem zrep_append (m k : ℕ) : zrep m ++ zrep k = zrep (m + k) := by
  induction k generalizing m with
  | zero => rw [zrep_zero, List.append_nil, Nat.add_zero]
  | succ k ih =>
    rw [zrep_succ k, zrep_append_cons m (zrep k), ih (m + 1),
      show m + 1 + k = m + (k + 1) from by omega]


/-- `p1` 右扫：把整段输入改写成 `some false`，头停在右侧空白。 -/
theorem p1_run (q : Q) (P : List (Option Bool)) (b0 : Bool) (bs : List Bool) :
    (eraseTM q).run (bs.length + 1) ⟨Sum.inr .p1, P, some b0, bs.map some⟩
      = ⟨Sum.inr .p1, zrep (bs.length + 1) ++ P, none, []⟩ := by
  induction bs generalizing P b0 with
  | nil =>
    rw [show (eraseTM q).run (([].length) + 1) ⟨Sum.inr .p1, P, some b0, ([] : List Bool).map some⟩
        = (eraseTM q).step ⟨Sum.inr .p1, P, some b0, []⟩ from rfl, p1_step_some_nil]
    rfl
  | cons b bs ih =>
    rw [show (eraseTM q).run ((b :: bs).length + 1)
          ⟨Sum.inr .p1, P, some b0, (b :: bs).map some⟩
        = (eraseTM q).run (bs.length + 1)
            ((eraseTM q).step ⟨Sum.inr .p1, P, some b0, some b :: bs.map some⟩) from rfl,
      p1_step_some_cons, ih (some false :: P) b]
    refine congrArg (fun (l : List (Option Bool)) =>
      (⟨Sum.inr (ES.p1), l, none, []⟩ : Cfg (Q ⊕ ES) (Option Bool))) ?_
    exact zrep_append_cons (bs.length + 1) P

/-- `bk` 左行：走过 `m` 个 `some false` 格再一步，头停在左侧空白。 -/
theorem bk_walk (q : Q) (m : ℕ) (b : Bool) (R : List (Option Bool)) :
    (eraseTM q).run (m + 1) ⟨Sum.inr .bk, zrep m, some b, R⟩
      = ⟨Sum.inr .bk, [], none, zrep m ++ some b :: R⟩ := by
  induction m generalizing b R with
  | zero =>
    rw [show (eraseTM q).run (0 + 1) ⟨Sum.inr .bk, zrep 0, some b, R⟩
        = (eraseTM q).step ⟨Sum.inr .bk, [], some b, R⟩ from rfl, bk_step_some_nil]
    rfl
  | succ m ih =>
    rw [show (eraseTM q).run ((m + 1) + 1) ⟨Sum.inr .bk, zrep (m + 1), some b, R⟩
        = (eraseTM q).run (m + 1)
            ((eraseTM q).step ⟨Sum.inr .bk, zrep (m + 1), some b, R⟩) from rfl]
    rw [show (eraseTM q).step ⟨Sum.inr .bk, zrep (m + 1), some b, R⟩
        = ⟨Sum.inr .bk, zrep m, some false, some b :: R⟩ from by
          rw [zrep_succ m, bk_step_some_cons]]
    rw [ih false (some b :: R)]
    refine congrArg (fun (l : List (Option Bool)) =>
      (⟨Sum.inr (ES.bk), [], none, l⟩ : Cfg (Q ⊕ ES) (Option Bool))) ?_
    exact zrep_append_cons m (some b :: R)

/-- `p1` 段 + 进 `bk` 的接缝（`n = |bs| + 1 ≥ 1`）。 -/
theorem p1_then_entry (q : Q) (b : Bool) (bs : List Bool) :
    (eraseTM q).run (bs.length + 1 + 1) ⟨Sum.inr .p1, [], some b, bs.map some⟩
      = ⟨Sum.inr .bk, zrep bs.length, some false, [some false]⟩ := by
  rw [show (bs.length + 1 + 1) = (bs.length + 1) + 1 from rfl, TM.run_add, p1_run]
  simp only [List.append_nil]
  rw [show (eraseTM q).run 1 ⟨Sum.inr .p1, zrep (bs.length + 1), none, []⟩
      = (eraseTM q).step ⟨Sum.inr .p1, zrep (bs.length + 1), none, []⟩ from rfl,
    zrep_succ bs.length, p1_step_none_cons]

/-- **主运行定理**：`2|x| + 2` 步 → `0^(|x|+1)` 的在家形（与内容无关）。 -/
theorem erase_run (q : Q) (x : List Bool) :
    (eraseTM q).run (2 * x.length + 2) ((eraseTM q).init x)
      = homeZ (Sum.inl q) (x.length + 1) := by
  cases x with
  | nil =>
    rw [show (eraseTM q).init ([] : List Bool) = ⟨Sum.inr .p1, [], none, []⟩ from rfl]
    rw [show (eraseTM q).run (2 * ([] : List Bool).length + 2) ⟨Sum.inr .p1, [], none, []⟩
        = (eraseTM q).step ((eraseTM q).step ⟨Sum.inr .p1, [], none, []⟩) from rfl,
      p1_step_none_nil, bk_step_none_cons, homeZ_succ]
    rfl
  | cons b bs =>
    rw [show (eraseTM q).init (b :: bs) = ⟨Sum.inr .p1, [], some b, bs.map some⟩ from rfl]
    rw [show 2 * (b :: bs).length + 2 = (bs.length + 1 + 1) + ((bs.length + 1) + 1) from by
      simp only [List.length_cons]; omega]
    rw [TM.run_add, p1_then_entry, TM.run_add, bk_walk q bs.length false [some false]]
    rw [zrep_append_cons bs.length [some false],
      show ([some false] : List (Option Bool)) = zrep 1 from rfl, zrep_append (bs.length + 1) 1,
      show bs.length + 1 + 1 + 0 = bs.length + 2 from rfl]
    rw [show (eraseTM q).run 1 ⟨Sum.inr .bk, [], none, zrep (bs.length + 2)⟩
        = (eraseTM q).step ⟨Sum.inr .bk, [], none, zrep (bs.length + 2)⟩ from rfl,
      zrep_succ (bs.length + 1), bk_step_none_cons, homeZ_succ]
    simp

/-! ## 4. 非停机（任意 `j < 2|x|+2`） -/

/-- 状态不是两个停机态 ⇒ 不停机。 -/
theorem not_halted_of_state (q : Q) (c : Cfg (Q ⊕ ES) (Option Bool))
    (h1 : c.state ≠ Sum.inl q) (h2 : c.state ≠ Sum.inr (ES.rej)) :
    ¬ (eraseTM q).halted c := by
  rintro (h | h)
  · exact h1 h
  · exact h2 h

theorem p1_state (q : Q) (j : ℕ) (P : List (Option Bool)) (b0 : Bool) (bs : List Bool)
    (h : j ≤ bs.length + 1) :
    ((eraseTM q).run j ⟨Sum.inr .p1, P, some b0, bs.map some⟩).state = Sum.inr (ES.p1) := by
  induction j generalizing P b0 bs with
  | zero => rfl
  | succ j ih =>
    cases bs with
    | nil =>
      rw [show (eraseTM q).run (j + 1) ⟨Sum.inr .p1, P, some b0, ([] : List Bool).map some⟩
          = (eraseTM q).run j ((eraseTM q).step ⟨Sum.inr .p1, P, some b0, []⟩) from rfl,
        p1_step_some_nil]
      have hj0 : j = 0 := by simp at h; omega
      subst hj0
      rfl
    | cons b bs' =>
      rw [show (eraseTM q).run (j + 1)
            ⟨Sum.inr .p1, P, some b0, (b :: bs').map some⟩
          = (eraseTM q).run j
              ((eraseTM q).step ⟨Sum.inr .p1, P, some b0, some b :: bs'.map some⟩) from rfl,
        p1_step_some_cons]
      exact ih (some false :: P) b bs' (by simp at h ⊢; omega)

theorem bk_state (q : Q) (m j : ℕ) (R : List (Option Bool)) (h : j ≤ m + 1) :
    ((eraseTM q).run j ⟨Sum.inr .bk, zrep m, some false, R⟩).state = Sum.inr (ES.bk) := by
  induction j generalizing m R with
  | zero => rfl
  | succ j ih =>
    cases m with
    | zero =>
      rw [show (eraseTM q).run (j + 1) ⟨Sum.inr .bk, zrep 0, some false, R⟩
          = (eraseTM q).run j ((eraseTM q).step ⟨Sum.inr .bk, [], some false, R⟩) from rfl,
        bk_step_some_nil]
      have hj0 : j = 0 := by omega
      subst hj0
      rfl
    | succ m' =>
      rw [show (eraseTM q).run (j + 1) ⟨Sum.inr .bk, zrep (m' + 1), some false, R⟩
          = (eraseTM q).run j
              ((eraseTM q).step ⟨Sum.inr .bk, zrep (m' + 1), some false, R⟩) from rfl,
        zrep_succ m', bk_step_some_cons]
      exact ih m' (some false :: R) (by omega)

theorem erase_nonhalt (q : Q) (x : List Bool) :
    ∀ j < 2 * x.length + 2,
      ¬ (eraseTM q).halted ((eraseTM q).run j ((eraseTM q).init x)) := by
  intro j hj
  cases x with
  | nil =>
    rw [show (eraseTM q).init ([] : List Bool) = ⟨Sum.inr .p1, [], none, []⟩ from rfl]
    have hj2 : j < 2 := by simpa using hj
    interval_cases j
    · exact not_halted_inr q .p1 (by decide) _ _ _
    · rw [show (eraseTM q).run 1 ⟨Sum.inr .p1, [], none, []⟩
          = (eraseTM q).step ⟨Sum.inr .p1, [], none, []⟩ from rfl, p1_step_none_nil]
      exact not_halted_inr q .bk (by decide) _ _ _
  | cons b bs =>
    rw [show (eraseTM q).init (b :: bs) = ⟨Sum.inr .p1, [], some b, bs.map some⟩ from rfl]
    rw [show (b :: bs).length = bs.length + 1 from rfl] at hj
    by_cases hjc : j ≤ bs.length + 1
    · have hst := p1_state q j [] b bs (by simpa using hjc)
      refine not_halted_of_state q _ ?_ ?_
      · rw [hst]; exact Sum.inr_ne_inl
      · rw [hst]; exact fun hx => (by decide : ES.p1 ≠ ES.rej) (Sum.inr.inj hx)
    · push_neg at hjc
      obtain ⟨k, rfl⟩ : ∃ k, j = (bs.length + 1 + 1) + k :=
        ⟨j - (bs.length + 1 + 1), by omega⟩
      rw [TM.run_add, p1_then_entry]
      have hst := bk_state q bs.length k [some false] (by omega)
      refine not_halted_of_state q _ ?_ ?_
      · rw [hst]; exact Sum.inr_ne_inl
      · rw [hst]; exact fun hx => (by decide : ES.bk ≠ ES.rej) (Sum.inr.inj hx)

end DevMachine

/-! ## 5. 设备机装配（`threeTM`：擦写 → 平凡 → 枚举环），`q := X + 1` -/

namespace Codec

open Polynomial

variable {Qb : Type} [DecidableEq Qb]

/-- 平凡机：起始即停机（占住 `threeTM` 的第二段，`n₂ = 0`）。 -/
def trivTM : TM Unit (Option Bool) where
  start := ()
  accept := ()
  reject := ()
  blank := none
  inp := some
  δ := fun _ a => ((), a, Dir.stay)

theorem trivTM_halted (l r : List (Option Bool)) (a : Option Bool) :
    trivTM.halted (⟨(), l, a, r⟩ : Cfg Unit (Option Bool)) := Or.inl rfl

/-- **设备机**：擦写前缀 → 平凡段（0 步） → 枚举环（`2` 个接缝）。 -/
abbrev devTM {Q : Type} [DecidableEq Q] (q : Q) (B : ℕ → TM Qb (Option Bool)) :
    TM (((Q ⊕ DevMachine.ES) ⊕ Unit) ⊕ (Qb ⊕ Fin 6)) (Option Bool) :=
  DevFour.threeTM (DevMachine.eraseTM q) trivTM (EnumLoop.loopTM (B 0))

/-- 目标多项式 `q := X + 1`：`q.eval n = n + 1`（正是擦写机的输出宽度）。 -/
noncomputable def cq : ℕ[X] := Polynomial.X + Polynomial.C 1

theorem cq_eval (n : ℕ) : cq.eval n = n + 1 := by simp [cq]

/-- 前缀段步数：擦写 `2|x|+2` + 2 个接缝 = `2|x|+4`。 -/
def TpCodec (x : List Bool) : ℕ := 2 * x.length + 4

noncomputable def tpCodec : ℕ[X] := Polynomial.C 2 * Polynomial.X + Polynomial.C 4

theorem TpCodec_le (x : List Bool) : TpCodec x ≤ tpCodec.eval x.length := by
  simp [TpCodec, tpCodec]

theorem devTM_init {Q : Type} [DecidableEq Q] (q : Q) (B : ℕ → TM Qb (Option Bool))
    (x : List Bool) :
    (devTM (Q := Q) q B).init x
      = DevStage.encL (DevStage.encL ((DevMachine.eraseTM q).init x)) := by
  cases x <;> rfl

/-- **设备机跑到环的在家形**（`threeTM` 展开形）：`Tp x` 步后逐字是环在家形的编码像。 -/
theorem dev_run_three {Q : Type} [DecidableEq Q] (q : Q) (B : ℕ → TM Qb (Option Bool))
    (x : List Bool) :
    (DevFour.threeTM (DevMachine.eraseTM q) trivTM (EnumLoop.loopTM (B 0))).run (TpCodec x)
      (DevStage.encL (DevStage.encL ((DevMachine.eraseTM q).init x)))
      = DevStage.encR (EnumLoop.homeAt (EnumLoop.loopTM (B 0)).start
          (List.replicate (cq.eval x.length) false)) := by
  have hb21 : trivTM.blank = (DevMachine.eraseTM q).blank := rfl
  have hb32 : (EnumLoop.loopTM (B 0)).blank = trivTM.blank := rfl
  have h1 : ∀ j < 2 * x.length + 2,
      ¬ (DevMachine.eraseTM q).halted
        ((DevMachine.eraseTM q).run j ((DevMachine.eraseTM q).init x)) :=
    DevMachine.erase_nonhalt q x
  have hn1 : (DevMachine.eraseTM q).halted
      ((DevMachine.eraseTM q).run (2 * x.length + 2) ((DevMachine.eraseTM q).init x)) := by
    rw [DevMachine.erase_run]
    exact Or.inl rfl
  have h2 : ∀ j < 0, ¬ trivTM.halted
      (trivTM.run j (DevFour.nextCfg trivTM.start
        ((DevMachine.eraseTM q).run (2 * x.length + 2) ((DevMachine.eraseTM q).init x)))) := by
    intro j hj; omega
  have hn2 : trivTM.halted
      (trivTM.run 0 (DevFour.nextCfg trivTM.start
        ((DevMachine.eraseTM q).run (2 * x.length + 2) ((DevMachine.eraseTM q).init x)))) :=
    trivTM_halted _ _ _
  have hd₂ : (⟨(), [none], some false, DevMachine.zrep x.length⟩ : Cfg Unit (Option Bool))
      = trivTM.run 0 (DevFour.nextCfg trivTM.start
        ((DevMachine.eraseTM q).run (2 * x.length + 2) ((DevMachine.eraseTM q).init x))) := by
    rw [DevMachine.erase_run]
    change (⟨(), [none], some false, DevMachine.zrep x.length⟩ : Cfg Unit (Option Bool))
      = DevFour.nextCfg trivTM.start (DevMachine.homeZ (Sum.inl q) (x.length + 1))
    rw [DevMachine.homeZ_succ]
    rfl
  have hd₃ : DevFour.nextCfg (EnumLoop.loopTM (B 0)).start
        (⟨(), [none], some false, DevMachine.zrep x.length⟩ : Cfg Unit (Option Bool))
      = (EnumLoop.loopTM (B 0)).run 0 (DevFour.nextCfg (EnumLoop.loopTM (B 0)).start
        (⟨(), [none], some false, DevMachine.zrep x.length⟩ : Cfg Unit (Option Bool))) := rfl
  have hmain := DevFour.three_run (DevMachine.eraseTM q) trivTM (EnumLoop.loopTM (B 0))
    hb21 hb32 (2 * x.length + 2) 0 0 ((DevMachine.eraseTM q).init x)
    (⟨(), [none], some false, DevMachine.zrep x.length⟩ : Cfg Unit (Option Bool))
    (DevFour.nextCfg (EnumLoop.loopTM (B 0)).start
      (⟨(), [none], some false, DevMachine.zrep x.length⟩ : Cfg Unit (Option Bool)))
    h1 hn1 h2 hn2 hd₂ hd₃
  rw [show TpCodec x = 2 * x.length + 2 + 0 + 0 + 2 from by simp [TpCodec]]
  rw [hmain]
  rw [show DevFour.nextCfg (EnumLoop.loopTM (B 0)).start
        (⟨(), [none], some false, DevMachine.zrep x.length⟩ : Cfg Unit (Option Bool))
      = EnumLoop.homeAt (EnumLoop.loopTM (B 0)).start
          (List.replicate (cq.eval x.length) false) from by
    rw [cq_eval]
    change DevFour.nextCfg (EnumLoop.loopTM (B 0)).start
        (⟨(), [none], some false, DevMachine.zrep x.length⟩ : Cfg Unit (Option Bool))
      = DevMachine.homeZ (EnumLoop.loopTM (B 0)).start (x.length + 1)
    rw [DevMachine.homeZ_succ]
    rfl]

/-- **设备机跑到环的在家形**（`devTM` 形）。 -/
theorem dev_run {Q : Type} [DecidableEq Q] (q : Q) (B : ℕ → TM Qb (Option Bool))
    (x : List Bool) :
    (devTM (Q := Q) q B).run (TpCodec x) ((devTM (Q := Q) q B).init x)
      = DevStage.encR (EnumLoop.homeAt (EnumLoop.loopTM (B 0)).start
          (List.replicate (cq.eval x.length) false)) := by
  have key := dev_run_three q B x
  rw [← devTM_init q B x] at key
  exact key

/-- 单步同步关系：`M` 的格局 = 环格局的编码像。 -/
def simx {Q : Type} {k K : ℕ} (eQ : (((Q ⊕ DevMachine.ES) ⊕ Unit) ⊕ (Qb ⊕ Fin 6)) ≃ Fin k)
    (eΓ : Option Bool ≃ Fin K) (_x : List Bool) (c : Cfg (Fin k) (Fin K))
    (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)) : Prop :=
  c = DevFin.finEnc eQ eΓ (DevStage.encR c')

/-- **`hpre`（前缀命中）**：`Tp x` 步后 `M` 的格局正是环在家形的编码像。 -/
theorem codec_hpre {Q : Type} [DecidableEq Q] {k K : ℕ} (q : Q)
    (B : ℕ → TM Qb (Option Bool))
    (eQ : (((Q ⊕ DevMachine.ES) ⊕ Unit) ⊕ (Qb ⊕ Fin 6)) ≃ Fin k)
    (eΓ : Option Bool ≃ Fin K) (hB : ∀ m, B m = B 0) (x : List Bool) :
    simx eQ eΓ x
      ((DevFin.finTM (devTM (Q := Q) q B) eQ eΓ).run (TpCodec x)
        ((DevFin.finTM (devTM (Q := Q) q B) eQ eΓ).init x))
      (EnumLoop.homeAt (EnumLoop.loopTM (B (cq.eval x.length))).start
        (List.replicate (cq.eval x.length) false)) := by
  show (DevFin.finTM (devTM (Q := Q) q B) eQ eΓ).run (TpCodec x)
      ((DevFin.finTM (devTM (Q := Q) q B) eQ eΓ).init x)
    = DevFin.finEnc eQ eΓ (DevStage.encR
        (EnumLoop.homeAt (EnumLoop.loopTM (B (cq.eval x.length))).start
          (List.replicate (cq.eval x.length) false)))
  rw [DevFin.finEnc_run, dev_run, hB (cq.eval x.length)]

/-- **`hstep`（单步同步）**：`M.step` 的编码像 = 环的一步（`segment_step_inr`，无前提）。 -/
theorem codec_hstep {Q : Type} [DecidableEq Q] {k K : ℕ} (q : Q)
    (B : ℕ → TM Qb (Option Bool))
    (eQ : (((Q ⊕ DevMachine.ES) ⊕ Unit) ⊕ (Qb ⊕ Fin 6)) ≃ Fin k)
    (eΓ : Option Bool ≃ Fin K) (hB : ∀ m, B m = B 0) (x : List Bool)
    (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool))
    (h : simx eQ eΓ x c c') :
    simx eQ eΓ x ((DevFin.finTM (devTM (Q := Q) q B) eQ eΓ).step c)
      ((EnumLoop.loopTM (B (cq.eval x.length))).step c') := by
  have hc : c = DevFin.finEnc eQ eΓ (DevStage.encR c') := h
  subst hc
  rw [DevFin.finTM_step, hB (cq.eval x.length)]
  show DevFin.finEnc eQ eΓ
      ((DevStage.segmentTM (DevStage.segmentTM (DevMachine.eraseTM q) trivTM)
        (EnumLoop.loopTM (B 0))).step (DevStage.encR c')) = _
  rw [DevStage.segment_step_inr (DevStage.segmentTM (DevMachine.eraseTM q) trivTM)
      (EnumLoop.loopTM (B 0)) (by rfl) c']

/-- **`hacc`（验收对应）**：`M.accept` 的编码像 = 环的接受态（`m` 无关）。 -/
theorem codec_hacc {Q : Type} [DecidableEq Q] {k K : ℕ} (q : Q)
    (B : ℕ → TM Qb (Option Bool))
    (eQ : (((Q ⊕ DevMachine.ES) ⊕ Unit) ⊕ (Qb ⊕ Fin 6)) ≃ Fin k)
    (eΓ : Option Bool ≃ Fin K)
    (x : List Bool)
    (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool))
    (h : simx eQ eΓ x c c') :
    (c.state = (DevFin.finTM (devTM (Q := Q) q B) eQ eΓ).accept
      ↔ c'.state = (EnumLoop.loopTM (B 0)).accept) := by
  have hc : c = DevFin.finEnc eQ eΓ (DevStage.encR c') := h
  subst hc
  show (eQ (Sum.inr c'.state) = eQ (Sum.inr (EnumLoop.loopTM (B 0)).accept))
      ↔ c'.state = (EnumLoop.loopTM (B 0)).accept
  rw [eQ.injective.eq_iff, Sum.inr.injEq]

/-- **`hsem_graded_full`**：`B` 同 δ 族时，上机器**无条件**满足 `HSem j (X+1) M T`。 -/
theorem hsem_graded_full {Q : Type} [DecidableEq Q] {k K : ℕ} {j : ℕ} (q : Q)
    (B : ℕ → TM Qb (Option Bool)) (bb : ℕ → ℕ)
    (eQ : (((Q ⊕ DevMachine.ES) ⊕ Unit) ⊕ (Qb ⊕ Fin 6)) ≃ Fin k)
    (eΓ : Option Bool ≃ Fin K)
    (hG : HsemGraded.HFlipGraded B j)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m))
    (hB : ∀ m : ℕ, B m = B 0) :
    SelfRefSem.HSem j cq (DevFin.finTM (devTM (Q := Q) q B) eQ eΓ)
      (fun x : List Bool => TpCodec x
        + HSemAssembly.LoopBudget (bb (cq.eval x.length)) (cq.eval x.length)) :=
  DevGraded.hsemGraded_from_stepsync (DevFin.finTM (devTM (Q := Q) q B) eQ eΓ)
    (fun x : List Bool => TpCodec x
      + HSemAssembly.LoopBudget (bb (cq.eval x.length)) (cq.eval x.length))
    TpCodec tpCodec B bb hG hInner TpCodec_le (simx eQ eΓ)
    (fun x => codec_hpre q B eQ eΓ hB x)
    (fun x c c' h => codec_hstep q B eQ eΓ hB x c c' h)
    (fun x c c' h => codec_hacc q B eQ eΓ x c c' h)
    (fun x => rfl)

end Codec
end PvsNP

/-! ## 6. 公理审计 -/
#print axioms PvsNP.DevMachine.erase_run
#print axioms PvsNP.DevMachine.erase_nonhalt
#print axioms PvsNP.Codec.dev_run
#print axioms PvsNP.Codec.codec_hpre
#print axioms PvsNP.Codec.codec_hstep
#print axioms PvsNP.Codec.codec_hacc
#print axioms PvsNP.Codec.hsem_graded_full
