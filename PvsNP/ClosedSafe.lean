import PvsNP.Seq

/-!
# 通用闭集归纳：状态谓词对 `δ` 封闭 ⇒ 跑到哪一步都在里面

`PvsNP.Seq.seq_run_accept` 一类的拼装要的是「到接受态之前每一步都没停机」。
最通用的判据是：找一个不含 accept/reject 的状态谓词 `P`，对 `δ` 封闭，起始状态在 `P` 里。

* `move_state`：`move` 不改状态（`rfl` 级别，但要按 `Dir`/列表形状分类）；
* `closed_invariant`：`P` 对 `δ` 封闭、`P` 里没有 accept/reject ⇒ `run n` 之后仍在 `P`。

判据：零 sorry、零 admit；公理只用 `propext`。
-/

namespace PvsNP
namespace ClosedSafe

set_option autoImplicit false

variable {Q Γ : Type}

/-- `move` 不改状态。 -/
theorem move_state (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M.move s l a r d).state = s := by
  cases d <;> cases l <;> cases r <;> rfl

/-- **通用闭集归纳**：`P` 对 `δ` 封闭、不含 accept/reject ⇒ 从 `P` 里的状态出发，
任意步之后状态仍在 `P` 里。 -/
theorem closed_invariant [DecidableEq Q] (M : TM Q Γ) (P : Q → Prop)
    (hclosed : ∀ (s : Q) (g : Γ), P s → P (M.δ s g).1)
    (hacc : ∀ s, P s → s ≠ M.accept) (hrej : ∀ s, P s → s ≠ M.reject) :
    ∀ (n : ℕ) (c : Cfg Q Γ), P c.state → P (M.run n c).state
  | 0, c, hP => hP
  | n + 1, c, hP => by
    have hPn : P ((M.run n c).state) := closed_invariant M P hclosed hacc hrej n c hP
    rw [TM.run_succ]
    show P ((M.step (M.run n c)).state)
    unfold TM.step
    rw [if_neg (fun hh => hh.elim (hacc _ hPn) (hrej _ hPn))]
    simp only []
    rw [move_state]
    exact hclosed _ _ hPn

end ClosedSafe
end PvsNP

#print axioms PvsNP.ClosedSafe.move_state
#print axioms PvsNP.ClosedSafe.closed_invariant
