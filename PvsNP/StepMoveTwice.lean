import PvsNP.PhaseSafe
import PvsNP.Seq
import PvsNP.StepBack

/-!
# T3 第一次真正串机：头连挪两格

用 `TM.seq` 把 `moveRight` 接上它自己，走两步。这一步验证三件事同时成立：

* `Seq.seq_run_accept_from'`（任意起始格局的复合，终点格局直接给）
* `PhaseSafe.moveRight_run_state`（每台机器到接受态之前不停机）
* `StepMove.moveRight_run`（每台机器走多少步、走到哪儿）

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace StepMoveTwice

open PvsNP Lookup Lookup.CfgCodec StepMove PhaseSafe

/-- **连挪两格**：头在第一格，第二格值 `u`，第三格值 `u'`。 -/
theorem moveRight_twice (npad u npad2 u' : ℕ) (L R : List Lookup.ΓL) :
    (StepMove.moveRight.seq StepMove.moveRight).run
      ((npad + u + 3) + 1 + (npad2 + u' + 3))
      ⟨Sum.inl 0, L, x,
        List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
          (List.replicate npad2 w ++ List.replicate (u' + 1) o ++ z :: R)⟩
      = ⟨Sum.inr 2,
          (List.replicate npad2 w ++ List.replicate (u' + 1) o).reverse ++ z ::
            ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L),
          x, R⟩ := by
  have hM : ∀ i < npad + u + 3,
      ((StepMove.moveRight).run i ⟨0, L, x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
            (List.replicate npad2 w ++ List.replicate (u' + 1) o ++ z :: R)⟩).state ≠ 2
      ∧ ((StepMove.moveRight).run i ⟨0, L, x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
            (List.replicate npad2 w ++ List.replicate (u' + 1) o ++ z :: R)⟩).state ≠ 3 :=
    fun i hi => moveRight_run_state npad u L
      (List.replicate npad2 w ++ List.replicate (u' + 1) o ++ z :: R) i (by omega)
  have hN : ∀ i < npad2 + u' + 3,
      ((StepMove.moveRight).run i ⟨0,
          (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L, x,
          List.replicate npad2 w ++ List.replicate (u' + 1) o ++ z :: R⟩).state ≠ 2
      ∧ ((StepMove.moveRight).run i ⟨0,
          (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L, x,
          List.replicate npad2 w ++ List.replicate (u' + 1) o ++ z :: R⟩).state ≠ 3 :=
    fun i hi => moveRight_run_state npad2 u'
      ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L) R i (by omega)
  have h := TM.seq_run_accept_from' StepMove.moveRight StepMove.moveRight rfl
    ⟨0, L, x, List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
      (List.replicate npad2 w ++ List.replicate (u' + 1) o ++ z :: R)⟩
    ⟨2, (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L, x,
      List.replicate npad2 w ++ List.replicate (u' + 1) o ++ z :: R⟩
    (moveRight_run npad u L (List.replicate npad2 w ++ List.replicate (u' + 1) o ++ z :: R))
    hM rfl (npad2 + u' + 3) hN
  rw [h]
  dsimp only
  rw [show (StepMove.moveRight).start = (0 : Fin 4) from rfl]
  rw [moveRight_run npad2 u'
    ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L) R]

#print axioms PvsNP.StepMoveTwice.moveRight_twice

end StepMoveTwice
end PvsNP
