import PvsNP.AskQueryDep

/-!
# F13 · `SubAnswerSpec` 实例：`qSub` 真落到 `TM (Fin 4) (Fin 2)` 的空间版

F12（`NOTES_F12_QDEP.md` §5.2）列了两件剩活，本文件按配方做前一件的一半：

1. **`qSubF`**：`qSub` 的 `Fin` 版（`Bool ≡ Fin 2`，`blank = 0`、`hw = 1`），
   `start = 0 / accept = 2 / reject = 3`，两步判定查询块首符号（`init` 把头放在首符号上，
   所以第一步只挪状态、第二步判，语义与 F12 的 `qSub` 逐字一致）。
2. 空间界：`qSubF_space_run`（任意步 `space ≤ |z|+2`）+ `qSubF_run2_nil/cons`（2 步闭式）。
3. `acceptsInSpaceBound_eq_of_run`（机器层小引理）+ `TM.runInSpace_eq_run` ⇒
   `qSubF_acceptsInSpace : acceptsInSpace qSubF z (|z|^2+2) = qAns z`。
4. **`qSub_spec : SubAnswerSpec qAns 2`**。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice。
-/

namespace PvsNP

namespace AskSubSpec

open TM
open AskQueryDep

/-! ## 1. `Fin` 版子机 `qSubF` -/

/-- 子机 `Fin` 版：`0` 起、`1` 中转、`2` 接受、`3` 拒绝；`blank = 0`、`hw = 1`、其余 `0`。
两步判定 `init` 头格（= 查询块首符号）：`1 ⇒ accept`，否则 `reject`。 -/
def qSubF : TM (Fin 4) (Fin 2) where
  start := 0
  accept := 2
  reject := 3
  blank := 0
  inp := fun b => if b then 1 else 0
  δ q a :=
    if q = 0 then (1, a, Dir.stay)
    else if q = 1 then (if a = 1 then 2 else 3, a, Dir.stay)
    else (q, a, Dir.stay)

/-- `0` 上走一步：只挪状态到 `1`（带子逐字）。 -/
theorem qSubF_step0 (a : Fin 2) (r : List (Fin 2)) :
    qSubF.step ⟨0, [], a, r⟩ = ⟨1, [], a, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSubF, TM.move]

/-- `1` 上走一步：头格 `1` ⇒ `2`（接受），否则 `3`（拒绝）。 -/
theorem qSubF_step1 (a : Fin 2) (r : List (Fin 2)) :
    qSubF.step ⟨1, [], a, r⟩ = ⟨(if a = 1 then 2 else 3), [], a, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSubF, TM.move]

/-- 空输入的 `init` 形。 -/
theorem qSubF_init_nil : qSubF.init [] = ⟨(0 : Fin 4), [], 0, []⟩ := rfl

/-- 非空输入的 `init` 形。 -/
theorem qSubF_init_cons (b : Bool) (bs : List Bool) :
    qSubF.init (b :: bs)
      = ⟨(0 : Fin 4), [], (if b then 1 else 0), bs.map (fun x => if x then 1 else 0)⟩ := rfl

/-- **2 步闭式（空块）**：落拒绝态。 -/
theorem qSubF_run2_nil : qSubF.run 2 (qSubF.init []) = ⟨(3 : Fin 4), [], 0, []⟩ := by
  show qSubF.step (qSubF.step (qSubF.init [])) = _
  rw [qSubF_init_nil, qSubF_step0, qSubF_step1]
  rfl

/-- **2 步闭式（非空块）**：块首 `true` ⇒ `2`，否则 `3`。 -/
theorem qSubF_run2_cons (b : Bool) (bs : List Bool) :
    qSubF.run 2 (qSubF.init (b :: bs))
      = ⟨(if b then 2 else 3), [], (if b then 1 else 0),
          bs.map (fun x => if x then 1 else 0)⟩ := by
  show qSubF.step (qSubF.step (qSubF.init (b :: bs))) = _
  rw [qSubF_init_cons, qSubF_step0, qSubF_step1]
  cases b <;> rfl

/-- 2 步内停机。 -/
theorem qSubF_halts (z : List Bool) : qSubF.haltsWithin z 2 := by
  unfold TM.haltsWithin TM.halted
  cases z with
  | nil => rw [qSubF_run2_nil]; exact Or.inr rfl
  | cons b bs =>
    rw [qSubF_run2_cons]
    cases b with
    | false => exact Or.inr rfl
    | true => exact Or.inl rfl

/-- 2 步后的空间 `≤ |z| + 2`。 -/
theorem qSubF_run2_space (z : List Bool) :
    (qSubF.run 2 (qSubF.init z)).space ≤ z.length + 2 := by
  cases z with
  | nil => rw [qSubF_run2_nil]; simp [Cfg.space]
  | cons b bs => rw [qSubF_run2_cons]; simp [Cfg.space]; omega

/-- **任意步的空间界**：`≤ |z| + 2`（2 步后冻结）。 -/
theorem qSubF_space_run (z : List Bool) (i : ℕ) :
    (qSubF.run i (qSubF.init z)).space ≤ z.length + 2 := by
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i
    · show (qSubF.init z).space ≤ z.length + 2
      cases z with
      | nil => rw [qSubF_init_nil]; simp [Cfg.space]
      | cons b bs => rw [qSubF_init_cons]; simp [Cfg.space]; omega
    · cases z with
      | nil =>
        rw [show qSubF.run 1 (qSubF.init []) = qSubF.step (qSubF.init []) from rfl,
          qSubF_init_nil, qSubF_step0]
        simp [Cfg.space]
      | cons b bs =>
        rw [show qSubF.run 1 (qSubF.init (b :: bs)) = qSubF.step (qSubF.init (b :: bs)) from rfl,
          qSubF_init_cons, qSubF_step0]
        simp [Cfg.space]; omega
  · rw [TM.run_stable (M := qSubF) (qSubF_halts z) hi]
    exact qSubF_run2_space z

/-! ## 2. 空间版判定 = `qAns` -/

/-- **机器层小引理**：「停在 `t` 步的格局上、全程装得进 `S`」⇒ `acceptsInSpaceBound` 就是
`decide (第 t 步状态 = accept)`。拆开就是 `runInSpace_eq_run` + 一次格局改写。 -/
theorem acceptsInSpaceBound_eq_of_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (x : List Bool) (S tmax t : ℕ)
    (hsp : ∀ i ≤ tmax, (M.run i (M.init x)).space ≤ S)
    (hstab : M.run tmax (M.init x) = M.run t (M.init x)) :
    M.acceptsInSpaceBound x S tmax = decide ((M.run t (M.init x)).state = M.accept) := by
  unfold TM.acceptsInSpaceBound
  rw [TM.runInSpace_eq_run M S tmax (M.init x) hsp, hstab]

/-- `2 ≤ configCount 4 2 S`（`configCount = 4*(S+1)*3^S+1`）。 -/
theorem two_le_configCount (S : ℕ) : 2 ≤ configCount 4 2 S := by
  have h1 : (1 : ℕ) ≤ 3 ^ S := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have h2 : 4 * (S + 1) * 1 ≤ 4 * (S + 1) * 3 ^ S := Nat.mul_le_mul_left _ h1
  simp only [mul_one] at h2
  unfold configCount
  calc 2 ≤ 4 * (S + 1) := by omega
    _ ≤ 4 * (S + 1) * 3 ^ S := h2
    _ ≤ 4 * (S + 1) * 3 ^ S + 1 := by omega

/-- **空间版判定 = `qAns`**：`qSubF` 在 `|z|^2+2` 空间内判定 `qAns z`。 -/
theorem qSubF_acceptsInSpace (z : List Bool) :
    acceptsInSpace qSubF z (z.length ^ 2 + 2) = qAns z := by
  have hsp : ∀ i ≤ configCount 4 2 (z.length ^ 2 + 2),
      (qSubF.run i (qSubF.init z)).space ≤ z.length ^ 2 + 2 := by
    intro i _
    refine le_trans (qSubF_space_run z i) ?_
    have h1 : z.length ≤ z.length ^ 2 := by
      rw [pow_two]; exact Nat.le_mul_self _
    omega
  have hstab : qSubF.run (configCount 4 2 (z.length ^ 2 + 2)) (qSubF.init z)
      = qSubF.run 2 (qSubF.init z) :=
    TM.run_stable (M := qSubF) (qSubF_halts z) (two_le_configCount _)
  rw [show acceptsInSpace qSubF z (z.length ^ 2 + 2)
      = decide ((qSubF.run 2 (qSubF.init z)).state = qSubF.accept) from
    acceptsInSpaceBound_eq_of_run qSubF z _ _ 2 hsp hstab]
  cases z with
  | nil => rw [qSubF_run2_nil]; rfl
  | cons b bs => rw [qSubF_run2_cons]; cases b <;> rfl

/-- **主结论**：`qSub`（`Fin` 版）是 `qAns` 的 `D = 2` 空间判定器。 -/
theorem qSub_spec : AskDevice.SubAnswerSpec qAns 2 :=
  ⟨{ k := 4, m := 2, M := qSubF, d := 0 }, fun z => qSubF_acceptsInSpace z⟩

end AskSubSpec

end PvsNP
