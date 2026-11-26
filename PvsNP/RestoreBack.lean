import PvsNP.StepBSafety
import PvsNP.BackSafe
import PvsNP.Search5Run

/-!
# T3 阶段 7 ▸ 11 的最小串联（`restoreBack`）

阶段 7（`restore`，把源段里被涂成 `y` 的 `o` 改回 `o`）和阶段 11（`backToSep`，回锚点）
是整张阶段表里**唯一**一对「出口形状逐字等于下一个入口」的相邻段（原因见
`NOTES_T3_stepB_audit.md`：7 之后的查表需要表布局，9/10 需要格区布局，中间都缺导航段）。

串成的机器 `restoreBack = restore ▸ backToSep`：

```
入口：⟨0, s :: L, y, y^k z R⟩                    （头压在源段第一个 y 上）
出口：⟨1, s :: L, o, o^k z R⟩                     （头停在锚点 s 右边一格 o 上）
步数：(k+2) + 1 + (k+3)                            （seq 交接 1 步）
```

`backToSep` 在这里的入口是 `A'' = o^k`、`b = o`、`g = z`、`L = L`：`o^(k+1)` 里没有 `s`，
所以「往左找第一个 `s`」就是格子区那个锚点，不会误刹。

末尾一个 `decide` 实例真跑一遍。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace RestoreBack

open PvsNP Lookup

set_option autoImplicit false

/-- `restore ▸ backToSep`。 -/
def restoreBack : TM (Fin 3 ⊕ Fin 3) ΓL := StepWrite.restore.seq StepBack.backToSep

/-- 入口：头压在源段第一个 `y` 上，左边紧贴锚点 `s`。 -/
def restoreBackIn (k : ℕ) (L R : List ΓL) : Cfg (Fin 3 ⊕ Fin 3) ΓL :=
  ⟨Sum.inl (0 : Fin 3), s :: L, y, List.replicate k y ++ z :: R⟩

/-- 出口：头停在锚点 `s` 右边那一格 `o` 上，右边是 `o^k z R`。 -/
def restoreBackOut (k : ℕ) (L R : List ΓL) : Cfg (Fin 3 ⊕ Fin 3) ΓL :=
  ⟨Sum.inr (1 : Fin 3), s :: L, o, List.replicate k o ++ z :: R⟩

/-- **主定理**：`restore ▸ backToSep` 走 `(k+2) + 1 + (k+3)` 步，从入口到出口。 -/
theorem restoreBack_run (k : ℕ) (L R : List ΓL) :
    restoreBack.run ((k + 2) + 1 + (k + 3)) (restoreBackIn k L R)
      = restoreBackOut k L R := by
  -- `restore` 的结论（逐字）
  have hro : StepWrite.restore.run (k + 2) ⟨0, s :: L, y, List.replicate k y ++ z :: R⟩
      = ⟨1, List.replicate k o ++ o :: (s :: L), z, R⟩ := by
    have h := StepWrite.restore_run k (s :: L) R
    simpa using h
  have hrs : ∀ i < k + 2,
      (StepWrite.restore.run i ⟨0, s :: L, y, List.replicate k y ++ z :: R⟩).state
          ≠ StepWrite.restore.accept
      ∧ (StepWrite.restore.run i ⟨0, s :: L, y, List.replicate k y ++ z :: R⟩).state
          ≠ StepWrite.restore.reject := by
    intro i hi
    have h := StepBSafe.restore_run_state k (s :: L) R i (by omega)
    simpa [StepWrite.restore] using h
  -- `o^k ++ o :: X = o^(k+1) ++ X`
  have hsplit : List.replicate k o ++ o :: (s :: L) = List.replicate (k + 1) o ++ s :: L := by
    rw [List.replicate_succ', List.append_assoc]
    rfl
  -- `backToSep` 的 `k+3` 步
  have hAs : ∀ c ∈ List.replicate k o, c ≠ s := by
    intro c hc
    have : c = o := (List.mem_replicate.mp hc).2
    subst this
    exact (by decide : o ≠ s)
  have hbsrun : StepBack.backToSep.run (k + 3)
      ⟨0, List.replicate k o ++ o :: (s :: L), z, R⟩
      = ⟨1, s :: L, o, List.replicate k o ++ z :: R⟩ := by
    have h := StepBack.backToSep_run (List.replicate k o) o L R z hAs
      (by decide : z ≠ s) (by decide : o ≠ s)
    simpa [hsplit, List.reverse_replicate] using h
  have hbssafe : ∀ i < k + 3,
      (StepBack.backToSep.run i
        ⟨StepBack.backToSep.start, List.replicate k o ++ o :: (s :: L), z, R⟩).state
          ≠ StepBack.backToSep.accept
      ∧ (StepBack.backToSep.run i
        ⟨StepBack.backToSep.start, List.replicate k o ++ o :: (s :: L), z, R⟩).state
          ≠ StepBack.backToSep.reject := by
    intro i hi
    have h := BackSafe.backToSep_run_state (List.replicate k o) o L R z hAs
      (by decide : z ≠ s) (by decide : o ≠ s) i
      (by simp only [List.length_replicate]; omega)
    simpa [hsplit, StepBack.backToSep] using h
  have hmain := Search5Run.seq_round StepWrite.restore StepBack.backToSep rfl
    ⟨0, s :: L, y, List.replicate k y ++ z :: R⟩
    (k + 2) ⟨1, List.replicate k o ++ o :: (s :: L), z, R⟩ hro hrs rfl
    (k + 3) ⟨(1 : Fin 3), s :: L, o, List.replicate k o ++ z :: R⟩ hbsrun hbssafe
  simpa [restoreBack, restoreBackIn, restoreBackOut] using hmain.1

/-! ## 验算：`k = 2`（源段 `y y y`），`2+2 + 1 + 2+3 = 10` 步 -/

/-- 步数算一遍。 -/
example : (2 + 2) + 1 + (2 + 3) = 10 := by decide

/-- 真跑：`s w | y | y y z o` → `s w | o`（头在 `o` 上），右边 `o o z o`。 -/
example : restoreBack.run 10
    ⟨Sum.inl (0 : Fin 3), [s, w], y, [y, y, z, o]⟩
      = ⟨Sum.inr (1 : Fin 3), [s, w], o, [o, o, z, o]⟩ := by
  decide

/-- 主定理在 `k = 0`（源段只有一个 `y`）也对：`3 + 1 + 3 = 7` 步。 -/
example : restoreBack.run 7
    ⟨Sum.inl (0 : Fin 3), [s], y, [z, w]⟩
      = ⟨Sum.inr (1 : Fin 3), [s], o, [z, w]⟩ := by
  decide

end RestoreBack
end PvsNP

#print axioms PvsNP.RestoreBack.restoreBack_run
