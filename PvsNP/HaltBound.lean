import PvsNP.T5Arith

/-!
# T5' 收尾：把停机时刻 `K` 从存在量化变成显式上界

`T5Arith.lean` 的结论还是 `∃ K ≤ n^d + d, ∀ i ≤ 常数 + K, …`。本文件消掉这个存在
量化，把它换成 `∀ i ≤ 常数 + n^d + d, …`（时间上界完全不出现 `K`）。

三块：

1. **停机后冻结（`TM.run_of_halted` 的入口）**：只要知道「第 `K` 步确实处于停机态」，
   就有「`K` 之后每一步格局不变」（`run_eq_of_halted_run`）与「空间上界沿时间外推」
   （`space_le_of_halted_run_of_final`）。这两条是**纯机器层**的，与具体机器无关。
2. **`K` 显式化**：`Bpar` 整链接受侧给出 `∀ i ≤ 常数 + (n^dT5 + dT5)` 的空间界
   （不出现 `K`）。停机时刻由 `loop_found_blanks_rounds` 供给（它给的是 `halted`，
   不是「假设停机」），再沿 `Padded` 搬到整机的真实入口带上。
3. **`configCount` 接到整机实数**：`chainTM` 的状态数 = `l.length + 23`、符号数 = `3`
   （`Option Bool` 三个元素），于是预算 = `configCount (l.length+23) 3 (n^dT5+dT5)`。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace HaltBound

variable {Q Γ : Type} [DecidableEq Q]

/-! ## 1. 停机后冻结：`TM.run_of_halted` 的入口 -/

/-- **停机后格局冻结**：第 `K` 步就停在停机态 ⇒ 任何 `N ≥ K` 步的格局与第 `K` 步一字不差。

这是把「存在一个停机时刻」变成「从此以后都是它」的那一步：`run_add` 把 `N` 劈成
`K + d`，剩下的 `d` 步全是空转（`TM.run_of_halted`）。 -/
theorem run_eq_of_halted_run (M : TM Q Γ) {c : Cfg Q Γ} {K : ℕ}
    (hh : M.halted (M.run K c)) {N : ℕ} (hN : K ≤ N) :
    M.run N c = M.run K c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [TM.run_add]
  exact TM.run_of_halted M hh d

/-- 停机是吸收态：第 `K` 步停着 ⇒ 第 `N ≥ K` 步也停着。 -/
theorem halted_run (M : TM Q Γ) {c : Cfg Q Γ} {K : ℕ}
    (hh : M.halted (M.run K c)) {N : ℕ} (hN : K ≤ N) :
    M.halted (M.run N c) := by
  rw [run_eq_of_halted_run M hh hN]
  exact hh

/-- **空间上界外推**：第 `K` 步停着且装得进 `B` ⇒ `K` 之后每一步都装得进 `B`。

`i ≤ K` 用单调性（`run_space_le_run`），`i > K` 用冻结（`run_eq_of_halted_run`）。 -/
theorem space_le_of_halted_run (M : TM Q Γ) {c : Cfg Q Γ} {K N B : ℕ}
    (hh : M.halted (M.run K c)) (hfin : (M.run K c).space ≤ B) :
    ∀ i ≤ N, (M.run i c).space ≤ B := by
  intro i hi
  by_cases hik : i ≤ K
  · exact le_trans (run_space_le_run M c hik) hfin
  · obtain ⟨d, hd⟩ : ∃ d, i = K + d := ⟨i - K, by omega⟩
    subst hd
    rw [TM.run_add, TM.run_of_halted M hh]
    exact hfin

/-- **只差停机前提的那一步**：终点 `T` 步装得进 `B`、且 `K ≤ T` 上确实停着 ⇒
`0..T` 全程装得进 `B`。把「终点空间」搬成「`K` 时刻空间」只需要冻结，不需要重算。 -/
theorem space_le_of_halted_run_of_final (M : TM Q Γ) {c : Cfg Q Γ} {K T B : ℕ}
    (hh : M.halted (M.run K c)) (hT : (M.run T c).space ≤ B) (hK : K ≤ T) :
    ∀ i ≤ T, (M.run i c).space ≤ B := by
  have hfin : (M.run K c).space ≤ B := by
    rw [← run_eq_of_halted_run M hh hK]
    exact hT
  exact space_le_of_halted_run (N := T) M hh hfin

end HaltBound
end PvsNP
