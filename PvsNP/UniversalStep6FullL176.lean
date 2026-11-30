/-
# L176 · `step6` 总接口：选择段 + 三支 = **一条 `run`**

新文件（不改任何已存在 `.lean`）。

> ⚠️ **文件名**：任务写的是 `PvsNP/UniversalStep6Full.lean`，但那个文件 **L74 已占用**
> （`proj6` 投影同态 + `mkB` 判据 + 锚计数守恒）。按红线「不改任何已存在 `.lean`」，
> 本次交付放在 `UniversalStep6FullL176.lean`（与 L169 的处理一致）。

## 做了什么

L175 的派发器给的是 `run K6steps ((selTM k d).run 1 ⟨selEntry k, …⟩) = cout`——**两台机器**
接起来的写法。通用机要的是「**一台机器、一条 `run`**」。本文件造这台机器：

```lean
def step6FullTM (U) (w) (d) : TM (Option (Step6Q k)) Sym6
```

* 状态空间 `Option (Step6Q k)`：`none` = 新增的**唯一**入口态；`some q` = `step6TM` 的 `q`。
* `δ none a = (some (selTarget k d), a, stay)` —— **一步派发**，带子原地不动
  （与 L175 `selTM_run_one` 逐字同效）。
* `δ (some q) a = some` 像上的 `step6TM.δ q a` —— 之后**逐字**是 `step6TM`。
* `accept/reject = some step6TM.accept / some step6TM.reject` ⇒ `none` 永不停机，
  且 `some` 侧的停机与 `step6TM` **充要**（不是单向）。

主定理（`1 + K6steps d w n m` 步，**一条 `run`**）：

```lean
theorem step6_full (U) (d) (l a r) (n m) {cout}
  (hnh : ∀ i, i < K6steps d w n m → ¬ (step6TM U w).halted ((step6TM U w).run i ⟨selTarget k d, l, a, r⟩))
  (h : (step6TM U w).run (K6steps d w n m) ⟨selTarget k d, l, a, r⟩ = cout) :
  (step6FullTM U w d).run (1 + K6steps d w n m) ⟨none, l, a, r⟩
    = ⟨some cout.state, cout.left, cout.head, cout.right⟩
```

以及三支实例（`d` 定死，接 L169 的 `step6TM_no_halt_*` + L175 的 `step6_sel_run_*`，零重复证明）。

零 sorry / 零 admit / 零新 axiom。
-/
import PvsNP.UniversalStep6SelectDone
import PvsNP.UniversalStep6AssembleL169

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace UnivStep6Full176

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym
open PvsNP.UnivSymRecode
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivStep6Budget
open PvsNP.UnivStep6Asm169
open PvsNP.UnivStep6Sel175

/-! ## §0 一个实例坑（L169 §4 的同一个坑的变体）

`Step6Q k` 是**带参数的 `abbrev`**：`DecidableEq (Step6Q k)` 自己（作为目标的头）能解析，
但**包在 `Option` 里**就解析不出来（`DecidableEq (Option (Step6Q k))` 直接 synthInstanceFailed；
换成 `⊕ Unit` 也一样）。所以这里显式给一条**古典**实例（`Classical.choice` 本来就在 axiom 表里）。 -/
noncomputable instance instDecEqOptStep6Q (k : ℕ) : DecidableEq (Option (Step6Q k)) :=
  Classical.decEq _

/-! ## §1 一台「先派发、后跑支」的机器 -/

/-- **★ `step6FullTM`**：入口 `none`，一步跳到 `some (selTarget k d)`，之后逐字是 `step6TM`。 -/
noncomputable def step6FullTM {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) (d : Step6Dir) :
    TM (Option (Step6Q k)) Sym6 where
  start := none
  accept := some (step6TM U w).accept
  reject := some (step6TM U w).reject
  blank := (step6TM U w).blank
  inp := (step6TM U w).inp
  δ := fun s a =>
    match s with
    | none => (some (selTarget k d), a, Dir.stay)
    | some q =>
      (fun r => ((some r.1 : Option (Step6Q k)), r.2.1, r.2.2)) ((step6TM U w).δ q a)

/-! ## §2 入口：不停机、一步到 target -/

/-- 入口态（`none`）不是接受/拒绝态 ⇒ 不停机。 -/
theorem step6Full_entry_not_halted {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    (l : List Sym6) (a : Sym6) (r : List Sym6) :
    ¬ (step6FullTM U w d).halted (⟨none, l, a, r⟩ : Cfg (Option (Step6Q k)) Sym6) := by
  show ¬ ((none : Option (Step6Q k)) = some (step6TM U w).accept
      ∨ (none : Option (Step6Q k)) = some (step6TM U w).reject)
  rintro (h | h) <;> simp at h

/-- **★ 一步派发**：`none` → `some (selTarget k d)`，带子逐字不动。 -/
theorem step6Full_run_one {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (step6FullTM U w d).run 1 ⟨none, l, a, r⟩ = ⟨some (selTarget k d), l, a, r⟩ := by
  show (step6FullTM U w d).step ⟨none, l, a, r⟩ = ⟨some (selTarget k d), l, a, r⟩
  rw [TM.step, if_neg (step6Full_entry_not_halted U d l a r)]
  rfl

/-- `some` 像上的停机 ⟺ `step6TM` 停机（**充要**，两侧都要用）。 -/
theorem step6Full_halted_some_iff {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    (q : Step6Q k) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (step6FullTM U w d).halted (⟨some q, l, a, r⟩ : Cfg (Option (Step6Q k)) Sym6)
      ↔ (step6TM U w).halted (⟨q, l, a, r⟩ : Cfg (Step6Q k) Sym6) := by
  show (some q = some (step6TM U w).accept ∨ some q = some (step6TM U w).reject)
      ↔ (q = (step6TM U w).accept ∨ q = (step6TM U w).reject)
  rw [Option.some.injEq, Option.some.injEq]

/-! ## §3 `some` 像上的整段模拟（`lift_run` 的特化） -/

/-- **★ `some` 像上的 `n` 步 = `step6TM` 的 `n` 步（包在 `some` 里）**。 -/
theorem step6Full_run_some {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    (q : Step6Q k) (l : List Sym6) (a : Sym6) (r : List Sym6) (n : ℕ)
    (hnh : ∀ i, i < n → ¬ (step6TM U w).halted
      ((step6TM U w).run i ⟨q, l, a, r⟩)) :
    (step6FullTM U w d).run n ⟨some q, l, a, r⟩
      = ⟨some ((step6TM U w).run n ⟨q, l, a, r⟩).state,
          ((step6TM U w).run n ⟨q, l, a, r⟩).left,
          ((step6TM U w).run n ⟨q, l, a, r⟩).head,
          ((step6TM U w).run n ⟨q, l, a, r⟩).right⟩ :=
  lift_run (step6TM U w) (step6FullTM U w d) (fun s => some s) rfl
    (fun s b => rfl)
    (fun s l' b r' h => (step6Full_halted_some_iff U d s l' b r').mp h)
    ⟨q, l, a, r⟩ n hnh

/-! ## §4 主定理：选择 1 步 + 支内全程 = 一条 `run` -/

/-- **★★★ `step6_full`（总接口）**：`step6FullTM` 从入口 `none` 跑 `1 + K6steps` 步 = 支出口的
`some` 像。选择段的 `+1` 与支内步数 `K6steps` **合成一条 `run`**。 -/
theorem step6_full {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    (l : List Sym6) (a : Sym6) (r : List Sym6) (n m : ℕ)
    {cout : Cfg (Step6Q k) Sym6}
    (hnh : ∀ i, i < K6steps d w n m → ¬ (step6TM U w).halted
      ((step6TM U w).run i ⟨selTarget k d, l, a, r⟩))
    (h : (step6TM U w).run (K6steps d w n m) ⟨selTarget k d, l, a, r⟩ = cout) :
    (step6FullTM U w d).run (1 + K6steps d w n m) ⟨none, l, a, r⟩
      = ⟨some cout.state, cout.left, cout.head, cout.right⟩ := by
  rw [TM.run_add (M := step6FullTM U w d) 1 (K6steps d w n m), step6Full_run_one]
  rw [step6Full_run_some U d (selTarget k d) l a r (K6steps d w n m) hnh, h]

/-- **★ 全程不停机**：入口那 1 步不停 + 支内 `K6steps` 步不停 ⇒ **整条 `run`** 沿途不停机。 -/
theorem step6_full_no_halt {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    (l : List Sym6) (a : Sym6) (r : List Sym6) (n m : ℕ)
    (hnh : ∀ i, i < K6steps d w n m → ¬ (step6TM U w).halted
      ((step6TM U w).run i ⟨selTarget k d, l, a, r⟩)) :
    ∀ i, i < 1 + K6steps d w n m →
      ¬ (step6FullTM U w d).halted
        ((step6FullTM U w d).run i ⟨none, l, a, r⟩) := by
  intro i hi
  cases i with
  | zero =>
    show ¬ (step6FullTM U w d).halted
      (⟨none, l, a, r⟩ : Cfg (Option (Step6Q k)) Sym6)
    exact step6Full_entry_not_halted U d l a r
  | succ j =>
    have hsplit : (step6FullTM U w d).run (j + 1) ⟨none, l, a, r⟩
        = (step6FullTM U w d).run j ⟨some (selTarget k d), l, a, r⟩ := by
      rw [show j + 1 = 1 + j from by omega, TM.run_add (M := step6FullTM U w d) 1 j,
        step6Full_run_one]
    have hrunj := step6Full_run_some U d (selTarget k d) l a r j
      (fun i hi' => hnh i (by omega))
    rw [hsplit, hrunj]
    exact fun h => hnh j (by omega)
      ((step6Full_halted_some_iff (w := w) U d _ _ _ _).mp h)

/-- 出口态不停机（`some` 侧 ⟺ `step6TM` 侧）——通用机接着往下走要用。 -/
theorem step6_full_end_not_halted {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    {cout : Cfg (Step6Q k) Sym6} (hc : ¬ (step6TM U w).halted cout) :
    ¬ (step6FullTM U w d).halted
      (⟨some cout.state, cout.left, cout.head, cout.right⟩ : Cfg (Option (Step6Q k)) Sym6) :=
  fun h => hc ((step6Full_halted_some_iff (w := w) U d cout.state cout.left cout.head cout.right).mp h)

/-! ## §5 三支实例（`d` 定死的 `step6_full`，假设与 L169/L175 逐字相同） -/

/-- **★★ 右支**：选择 1 步 + `2|bs|+m+7` 步。 -/
theorem step6_full_right {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
    (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    (step6FullTM U w .right).run (1 + K6steps .right w bs.length m)
        ⟨none, bs ++ (mkA :: rest), b, mkB :: p0⟩
      = ⟨some (Sum.inl (Sum.inr 1)), c2.left, mkA, c2.right⟩ := by
  have hbr := step6_sel_run_right U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2
  refine step6_full (cout := ⟨Sum.inl (Sum.inr 1), c2.left, mkA, c2.right⟩)
    U .right (bs ++ (mkA :: rest)) b (mkB :: p0) bs.length m
    (step6TM_no_halt_right U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2) ?_
  rw [← selTM_run_one]
  exact hbr

/-- **★★ 左支**：选择 1 步 + `2|bs|+m+7` 步。 -/
theorem step6_full_left {k w : ℕ} (U : TM (Fin k) (Fin 3)) (b : Sym6)
    (bs rest p0 : List Sym6) (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    (step6FullTM U w .left).run (1 + K6steps .left w bs.length m)
        ⟨none, mkA :: p0, b, bs ++ (mkB :: rest)⟩
      = ⟨some (Sum.inr (Sum.inl (Sum.inr 1))), c2.left, mkA, c2.right⟩ := by
  have hbr := step6_sel_run_left U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2
  refine step6_full (cout := ⟨Sum.inr (Sum.inl (Sum.inr 1)), c2.left, mkA, c2.right⟩)
    U .left (mkA :: p0) b (bs ++ (mkB :: rest)) bs.length m
    (step6TM_no_halt_left U b bs rest p0 hbB hbA hbsB hbsA hrec hnh2 hacc2) ?_
  rw [← selTM_run_one]
  exact hbr

/-- **★★ stay 支**：选择 1 步 + `7w+5` 步。 -/
theorem step6_full_stay {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    (step6FullTM U w .stay).run (1 + K6steps .stay w 0 0)
        ⟨none, pre.map f6, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: post.map f6⟩
      = ⟨some (Sum.inr (Sum.inr (Sum.inr 1))),
          ((bitsList w (entryOf U q a)).map f6).reverse ++ pre.map f6, mkA, post.map f6⟩ := by
  have hbr := step6_sel_run_stay U q a d0 he he' hq ha pre post
  refine step6_full
    (cout := ⟨Sum.inr (Sum.inr (Sum.inr 1)),
      ((bitsList w (entryOf U q a)).map f6).reverse ++ pre.map f6, mkA, post.map f6⟩)
    U .stay (pre.map f6) (f6 (some true))
    ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: post.map f6) 0 0
    (step6TM_no_halt_stay U q a d0 he he' hq ha pre post) ?_
  rw [← selTM_run_one]
  exact hbr

/-! ## §6 预算：总步数 / 总状态数 -/

/-- 总步数界：`1 + K6steps ≤ 14d + 12`（选择段 +1）。 -/
theorem step6_full_steps_le (dir : Step6Dir) (w L m d : ℕ)
    (hw : w ≤ d) (hL : L ≤ d) (hm : m ≤ 12 * w + 4) :
    1 + K6steps dir w L m ≤ 14 * d + 12 := by
  have h := K6steps_le dir w L m d hw hL hm
  omega

/-- 总状态数界：`K6b`（修正 `+2` 账）+ 1（新入口 `none`）`≤ 11d + 26`。 -/
theorem step6_full_states_le (k w d : ℕ) (hk : k ≤ d) (hw : w ≤ d) :
    K6b k w d + 3 ≤ 11 * d + 26 := by
  have h := K6b_corrected_le k w d hk hw
  omega

end UnivStep6Full176
end PvsNP

#print axioms PvsNP.UnivStep6Full176.step6Full_run_one
#print axioms PvsNP.UnivStep6Full176.step6Full_run_some
#print axioms PvsNP.UnivStep6Full176.step6_full
#print axioms PvsNP.UnivStep6Full176.step6_full_no_halt
#print axioms PvsNP.UnivStep6Full176.step6_full_right
#print axioms PvsNP.UnivStep6Full176.step6_full_left
#print axioms PvsNP.UnivStep6Full176.step6_full_stay
#print axioms PvsNP.UnivStep6Full176.step6_full_steps_le
#print axioms PvsNP.UnivStep6Full176.step6_full_states_le
