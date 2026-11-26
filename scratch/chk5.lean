import PvsNP.PolyLayout
namespace PvsNP
variable {Q Γ : Type} [DecidableEq Q]
example (M : TM Q Γ) (c : Cfg Q Γ) : M.run 1 c = M.step c := rfl
example (M : TM Q Γ) (c : Cfg Q Γ) : M.run 1 c = M.step c := by rw [TM.run_succ]; rfl
end PvsNP
