import PvsNP.Chain6
import PvsNP.PrepTM

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-!
# 记步基础：`RunWithin` / `OrunWithin`

`OracleP` 要的是 `ODecidesInTime M A L (fun n => p.eval n)` —— **显式多项式步数**。
前面所有拼接定理给的都是存在量词 `∃ K`，这一步要把「跑了多少步」变成可加、可比较的东西。

本文件定义两级「有界运行」关系：

* `TM.RunWithin M P c c'`  ⟺ `∃ k ≤ P, M.run k c = c'`
* `OTM.OrunWithin M A P c c'` ⟺ `∃ k ≤ P, M.orun A k c = c'`

并且证明：零步、一步、单调（多给预算没事）、拼接（`P + Q`）。

## 砖的步数现状（`|x| = n`）

| 砖 | 步数 | 是否显式 |
|---|---|---|
| `emitOTM` | `n + 2` | ✅ `emit_run` |
| `stepLOTM` | `1` | ✅ `stepL_run` |
| `bitsEmitOTM` | `(n+2) + (1 + (n+2))` | ✅ `bitsEmit_run` |
| `rwToStartOTM` | `(n+2) + 1` | ✅ `rwToStart_run` |
| `prepTM` | `n + 3`（空块 1） | ✅ **本文件 `prep_run_exact`** |
| `padChainTM d` | **未知（唯一的洞）** | ❌ `pad_run_shape` 只有 `∃ kp` |
| `padQueryOTM` | `1 + (1 + (块长 + (1 + 1)))` | ✅ `padQuery_run_blank_pad` |
| `tagEmitOTM i` | `i + 1` | ✅ `tagEmit_run` |

所以整条链的步数只剩 **pad 段**要数：它内部是 `logTMd d ▸ renTM ▸ powTM`，
三段都只有 `Reaches`（可达性、不带步数）。要拿多项式界，就得把
`LogCycle` / `RenProof` / `DupCycle3` / `PowCycle` 的 `Reaches` 串改成**带计数的可达性**
（每轮 `pass` 的步数 ≤ C·(带长+1)，求和 ≈ C'·(n^d + m²)）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace TM

variable {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)

/-- **有界运行**：存在不超过 `P` 的步数，跑到 `c'`。 -/
def RunWithin (P : ℕ) (c c' : Cfg Q Γ) : Prop := ∃ k ≤ P, M.run k c = c'

theorem runWithin_zero {c : Cfg Q Γ} : M.RunWithin 0 c c := ⟨0, le_rfl, rfl⟩

theorem runWithin_one {c c' : Cfg Q Γ} (h : M.run 1 c = c') : M.RunWithin 1 c c' :=
  ⟨1, le_rfl, h⟩

theorem RunWithin.mono {P P' : ℕ} {c c' : Cfg Q Γ} (h : M.RunWithin P c c') (hP : P ≤ P') :
    M.RunWithin P' c c' := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨k, le_trans hk hP, hr⟩

theorem RunWithin.trans {P Q' : ℕ} {c c' c'' : Cfg Q Γ} (h1 : M.RunWithin P c c')
    (h2 : M.RunWithin Q' c' c'') : M.RunWithin (P + Q') c c'' := by
  obtain ⟨k1, hk1, hr1⟩ := h1
  obtain ⟨k2, hk2, hr2⟩ := h2
  refine ⟨k1 + k2, by omega, ?_⟩
  rw [TM.run_add (M := M), hr1, hr2]

/-- 有界运行 ⇒ 真跑过。 -/
theorem RunWithin.run {P : ℕ} {c c' : Cfg Q Γ} (h : M.RunWithin P c c') :
    ∃ k ≤ P, M.run k c = c' := h

end TM

namespace OTM

variable {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (A : List Bool → Bool)

/-- **有界询问运行**：存在不超过 `P` 的步数，跑到 `c'`。 -/
def OrunWithin (P : ℕ) (c c' : OCfg Q Γ) : Prop := ∃ k ≤ P, M.orun A k c = c'

theorem orunWithin_zero {c : OCfg Q Γ} : M.OrunWithin A 0 c c := ⟨0, le_rfl, rfl⟩

theorem OrunWithin.mono {P P' : ℕ} {c c' : OCfg Q Γ} (h : M.OrunWithin A P c c')
    (hP : P ≤ P') : M.OrunWithin A P' c c' := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨k, le_trans hk hP, hr⟩

theorem OrunWithin.trans {P Q' : ℕ} {c c' c'' : OCfg Q Γ} (h1 : M.OrunWithin A P c c')
    (h2 : M.OrunWithin A Q' c' c'') : M.OrunWithin A (P + Q') c c'' := by
  obtain ⟨k1, hk1, hr1⟩ := h1
  obtain ⟨k2, hk2, hr2⟩ := h2
  refine ⟨k1 + k2, by omega, ?_⟩
  rw [OTM.orun_add M A, hr1, hr2]

/-- 有界运行 ⇒ 真跑过。 -/
theorem OrunWithin.orun {P : ℕ} {c c' : OCfg Q Γ} (h : M.OrunWithin A P c c') :
    ∃ k ≤ P, M.orun A k c = c' := h

end OTM

namespace PrepProof

/-- **`prep` 的精确步数**：非空位块跑 `n + 3` 步就到终点
（左移 1 + 写 `cH` 1 + 扫 `n+1` + 收尾 1）。 -/
theorem prep_run_exact (ys : List Γ₅) (hne : ys ≠ []) (hn : ∀ g ∈ ys, g ≠ 0) :
    prepTM.run (ys.length + 3) ⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩ =
      ⟨⟨3, by decide⟩, List.replicate ys.length c1 ++ [cH], 0, []⟩ := by
  cases ys with
  | nil => exact absurd rfl hne
  | cons g t =>
    have hg : g ≠ (0 : Γ₅) := hn g (by simp)
    simp only [List.length_cons, List.headD_cons, List.tail_cons]
    rw [show t.length + 1 + 3 = (2 + (t.length + 1)) + 1 from by ring]
    rw [TM.run_add (M := prepTM) (2 + (t.length + 1)) 1 _]
    have hmid : prepTM.run (2 + (t.length + 1)) ⟨⟨0, by decide⟩, [], g, t⟩
        = ⟨⟨2, by decide⟩, List.replicate (t.length + 1) c1 ++ [cH], 0, []⟩ := by
      rw [TM.run_add (M := prepTM) 2 (t.length + 1) _, step_prep hg t,
        show prepTM.run (t.length + 1) ⟨⟨2, by decide⟩, [cH], g, t⟩
            = ⟨⟨2, by decide⟩, List.replicate (t.length + 1) c1 ++ [cH], 0, []⟩
          from scan_run (g :: t) hn [cH]]
    rw [hmid, step_done]

/-- 空块的精确步数（1 步）。 -/
theorem prep_run_exact_nil :
    prepTM.run 1 ⟨⟨0, by decide⟩, [], (0 : Γ₅), []⟩ =
      ⟨⟨3, by decide⟩, [cH], 0, []⟩ := by
  rw [step_empty]

/-- **`prep` 的有界运行**（TM 级）：`n + 3` 步预算足够（空块 1 步也在内）。 -/
theorem prep_runWithin (ys : List Γ₅) (hn : ∀ g ∈ ys, g ≠ 0) :
    prepTM.RunWithin (ys.length + 3) ⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩
      ⟨⟨3, by decide⟩, List.replicate ys.length c1 ++ [cH], 0, []⟩ := by
  by_cases hne : ys = []
  · subst hne
    refine ⟨1, by simp, ?_⟩
    exact prep_run_exact_nil
  · exact ⟨ys.length + 3, le_rfl, prep_run_exact ys hne hn⟩

end PrepProof

end PvsNP

#print axioms PvsNP.TM.RunWithin.trans
#print axioms PvsNP.OTM.OrunWithin.trans
#print axioms PvsNP.PrepProof.prep_run_exact
#print axioms PvsNP.PrepProof.prep_runWithin
