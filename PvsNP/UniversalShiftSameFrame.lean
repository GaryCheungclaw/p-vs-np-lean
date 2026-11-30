import PvsNP.UniversalShiftRight

/-!
# L113 · 同框右移机 `shiftRightSameFrame`（`mkA` 左 / `mkB` 右）

判断（见 `NOTES_L113_FRAME.md`）：S10 的 `dir = left` 分支需要在**同一物理框**
`mkA 左 / mkB 右` 内把块向右移一格。`asymShiftR`（L112）是 `asymShift` 的**逐字镜像**，
它把物理框翻成 `mkB 左 / mkA 右`——**给不了同框右移**。本文件补这台机。

## 构造（沿 `mapTM` 抬升，零重抄证明）

`σ := Equiv.swap mkA mkB`（锚交换置换，其余符号不动；是**对合**）。
`shiftRightSameFrame := mapTM σ σ asymShiftR`——把 `asymShiftR` 的字母表沿 `σ` 改名：
机器在带子上「看到的 `mkB`」其实是 `mkA`、「看到的 `mkA`」其实是 `mkB`，于是
**扫左停 `mkA`、搬右停 `mkB`**，在 `mkA 左 / mkB 右` 的框内把块向右移一格。

`mapTM_run`（`UniversalFinS6`）一次给出 `run` 引理；主定理 `shiftRightSameFrame_run`
把它落到**原始带子**（外层 `rest`/`p0` 原样，不做任何 `σ` 变换）。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivShiftSameFrame

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym
open PvsNP.UnivShiftRight

/-! ## §1 锚交换置换 `σ` -/

/-- 锚交换 `mkA ↔ mkB`，其余符号不动。 -/
def σ : Sym6 → Sym6 := ⇑(Equiv.swap mkA mkB)

theorem σ_mkA : σ mkA = mkB := by
  simp only [σ, Equiv.swap_apply_left]

theorem σ_mkB : σ mkB = mkA := by
  simp only [σ, Equiv.swap_apply_right]

/-- 非锚符号不动。 -/
theorem σ_eq_self {x : Sym6} (hA : x ≠ mkA) (hB : x ≠ mkB) : σ x = x :=
  Equiv.swap_apply_of_ne_of_ne hA hB

/-- `σ` 是对合。 -/
theorem σ_invol (x : Sym6) : σ (σ x) = x := by
  fin_cases x <;> simp [σ, mkA, mkB]

/-! ## §2 机器：`mapTM σ σ asymShiftR` -/

/-- **同框右移机**：在 `mkA 左 / mkB 右` 的物理框内把块 `b :: bs` 向右移一格、左端垫 `z0`。
（区别于 `asymShiftR` 的翻框 `mkB 左 / mkA 右`。） -/
def shiftRightSameFrame : TM (Fin 10) Sym6 := PvsNP.UnivFinS6.mapTM σ σ asymShiftR

/-- `σ`-像形式的 `run` 引理（`mapTM_run` 的直接实例化）。 -/
theorem shiftRightSameFrame_run_map (n : ℕ) (c : Cfg (Fin 10) Sym6) :
    (shiftRightSameFrame).run n (cfgSym σ c) = cfgSym σ (asymShiftR.run n c) := by
  unfold shiftRightSameFrame
  exact (PvsNP.UnivFinS6.mapTM_run σ σ asymShiftR σ_invol n c).symm

/-! ## §3 列表簿记（`σ` 在无锚列表上、在 `tailD`/`headD` 上是恒等） -/

/-- 全部元素被 `σ` 固定的列表，`map σ` 是恒等。 -/
theorem map_σ_eq_self (l : List Sym6) (h : ∀ x ∈ l, σ x = x) : l.map σ = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, h a (by simp),
        ih (fun x hx => h x (by simp [hx]))]

/-- `σ` 对合 ⇒ 对任意列表 `(l.map σ).map σ = l`。 -/
theorem map_σσ (l : List Sym6) : (l.map σ).map σ = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, σ_invol, ih]

/-- `tailD` 保持 `σ`-不变性（默认 `[]`）。 -/
theorem map_σ_tailD (l : List Sym6) (h : ∀ x ∈ l, σ x = x) :
    (l.tailD []).map σ = l.tailD [] := by
  cases l with
  | nil => rfl
  | cons a t =>
      simp only [List.tailD_cons]
      exact map_σ_eq_self t (fun x hx => h x (by simp [hx]))

/-- `σ z0 = z0`（`z0 = ⟨0⟩` 非锚）。 -/
theorem σ_z0 : σ z0 = z0 := by
  apply σ_eq_self
  · intro h; have := congrArg Fin.val h; simp [z0, mkA] at this
  · intro h; have := congrArg Fin.val h; simp [z0, mkB] at this

/-- `headD` 保持 `σ`-不变性（默认 `z0`）。 -/
theorem σ_headD (l : List Sym6) (h : ∀ x ∈ l, σ x = x) :
    σ (l.headD z0) = l.headD z0 := by
  cases l with
  | nil => simp only [List.headD_nil]; exact σ_z0
  | cons a t => simp only [List.headD_cons]; exact h a (by simp)

/-! ## §4 主定理：`2|bs|+4` 步，**同一物理框**内块右移 -/

/-- **主定理**：`shiftRightSameFrame` 在**同框** `mkA 左 / mkB 右` 内把块 `b :: bs`
向右移一格、左端垫 `z0`；`2|bs|+4` 步（与 `asymShift` / `asymShiftR` 同步数）。
输入 `⟨0, bs ++ (mkA :: rest), b, mkB :: p0⟩`——注意 `mkA` 在这一侧的**块左锚**、
`mkB` 在块右锚，与 `asymShiftR` 的 `mkB 左 / mkA 右` **恰好相反**。
外层 `rest`/`p0` 原样保留（不做 `σ` 变换）。 -/
theorem shiftRightSameFrame_run (b : Sym6) (bs rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    (shiftRightSameFrame).run (2 * bs.length + 4)
        ⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩
      = ⟨⟨8, by omega⟩, (bs ++ [z0]).tailD [] ++ (mkA :: rest),
          (bs ++ [z0]).headD z0, mkB :: p0⟩ := by
  have hbsσ : ∀ x ∈ bs, σ x = x := fun x hx => σ_eq_self (hbsA x hx) (hbsB x hx)
  have hbfA : ∀ x ∈ bs ++ [z0], x ≠ mkA := by
    intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hbsA x hx
    · intro h; have := congrArg Fin.val h; simp [z0, mkA] at this
  have hbfB : ∀ x ∈ bs ++ [z0], x ≠ mkB := by
    intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hbsB x hx
    · intro h; have := congrArg Fin.val h; simp [z0, mkB] at this
  have hbfσ : ∀ x ∈ bs ++ [z0], σ x = x := fun x hx => σ_eq_self (hbfA x hx) (hbfB x hx)
  have hbσ : σ b = b := σ_eq_self hbA hbB
  have h := shiftRightSameFrame_run_map (2 * bs.length + 4)
    ⟨⟨0, by omega⟩, bs ++ (mkB :: rest.map σ), b, mkA :: p0.map σ⟩
  rw [asymShiftR_run b bs (rest.map σ) (p0.map σ) hbB hbA hbsB hbsA] at h
  have hin : cfgSym σ (⟨⟨0, by omega⟩, bs ++ (mkB :: rest.map σ), b, mkA :: p0.map σ⟩
        : Cfg (Fin 10) Sym6)
      = (⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩ : Cfg (Fin 10) Sym6) := by
    simp only [cfgSym, List.map_append, List.map_cons, List.map_nil]
    rw [map_σ_eq_self bs hbsσ, σ_mkB, map_σσ rest, hbσ, σ_mkA, map_σσ p0]
  have hout : cfgSym σ (⟨⟨8, by omega⟩,
        (bs ++ [z0]).tailD [] ++ (mkB :: rest.map σ),
        (bs ++ [z0]).headD z0, mkA :: p0.map σ⟩ : Cfg (Fin 10) Sym6)
      = (⟨⟨8, by omega⟩, (bs ++ [z0]).tailD [] ++ (mkA :: rest),
          (bs ++ [z0]).headD z0, mkB :: p0⟩ : Cfg (Fin 10) Sym6) := by
    simp only [cfgSym, List.map_append, List.map_cons, List.map_nil]
    rw [map_σ_tailD (bs ++ [z0]) hbfσ, σ_mkB, map_σσ rest, σ_headD (bs ++ [z0]) hbfσ,
      σ_mkA, map_σσ p0]
  rw [hin, hout] at h
  exact h

/-- 步数账（与 `asymShiftR_steps` 逐字相同）。 -/
theorem shiftRightSameFrame_steps (n : ℕ) : (n + 1) + (n + 3) = 2 * n + 4 := by omega

end UnivShiftSameFrame
end PvsNP

#print axioms PvsNP.UnivShiftSameFrame.shiftRightSameFrame_run
#print axioms PvsNP.UnivShiftSameFrame.shiftRightSameFrame_run_map
