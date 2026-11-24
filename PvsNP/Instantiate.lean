import PvsNP.SymMap

/-!
# 把 `Option Bool` 字母表的机器装进 `Fin m`

`SpaceDecider` 要求 `Γ = Fin m`。计数器机器用的是 `Option Bool`（`none` 空白 / `some false` / `some true`）。
本文件给出具体的 transport：

* `optBoolFin3 : Option Bool ≃ Fin 3`
* `optBoolToFin (h : 3 ≤ m) : Option Bool → Fin m`（`Fin.castLE` 复合），并证明单射
* 推论：`M.mapSym (optBoolToFin h)` 的判定结果与原来**逐位相同**（同空间上限、同步数）

判据：`lake env lean PvsNP/Instantiate.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

/-- `Fin 3` 解回 `Option Bool`：`0 ↦ none`、`1 ↦ some false`、`2 ↦ some true`。 -/
def fin3ToOptBool : Fin 3 → Option Bool
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some false
  | ⟨2, _⟩ => some true
  | ⟨n + 3, h⟩ => absurd h (by omega)

/-- `Option Bool ≃ Fin 3`（三符号字母表换名字）。 -/
def optBoolFin3 : Option Bool ≃ Fin 3 where
  toFun
    | none => 0
    | some false => 1
    | some true => 2
  invFun := fin3ToOptBool
  left_inv := by
    intro x
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  right_inv := by
    intro k
    fin_cases k <;> rfl

/-- `Option Bool → Fin m`（`m ≥ 3`）：先换到 `Fin 3`，再用 `Fin.castLE` 塞进去。 -/
def optBoolToFin {m : ℕ} (h : 3 ≤ m) : Option Bool → Fin m :=
  fun o => Fin.castLE h (optBoolFin3 o)

/-- 上面的映射是单射。 -/
theorem optBoolToFin_injective {m : ℕ} (h : 3 ≤ m) :
    Function.Injective (optBoolToFin h) := by
  intro a b hab
  apply optBoolFin3.injective
  exact Fin.castLE_injective h hab

/-- **装进 `Fin m` 之后判定不变**（同空间上限、同步数上限）。 -/
theorem acceptsInSpaceBound_toFin {Q : Type} [DecidableEq Q] {m : ℕ} (h : 3 ≤ m)
    (M : TM Q (Option Bool)) (x : List Bool) (S t : ℕ) :
    (M.mapSym (optBoolToFin h)).acceptsInSpaceBound x S t =
      M.acceptsInSpaceBound x S t := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact mapSym_acceptsInSpaceBound (optBoolToFin h) (optBoolToFin_injective h) M x S t

end PvsNP

#print axioms PvsNP.optBoolFin3
#print axioms PvsNP.acceptsInSpaceBound_toFin
