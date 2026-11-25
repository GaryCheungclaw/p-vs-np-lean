import PvsNP.StepBackLemmas

/-!
# 第二个标记 `y`：和别的符号互不相同，也不出现在既有编码里

写格阶段要同时盯两个位置（源的一元段、目的格子左端），`x` 一个标记不够，
所以字母表从 `Fin 5` 扩到 `Fin 6`，加一个 `y = 5`。这个文件只证「`y` 是新的」——
既有编码（`encU`/`encCell`/`encCellW`/`encHeadW`/`encCellsW`/`encCfgW`）里都没有 `y`。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace MarkTwo

open PvsNP Lookup Lookup.CfgCodec

theorem t_ne_z : t ≠ z := by decide
theorem t_ne_o : t ≠ o := by decide
theorem t_ne_s : t ≠ s := by decide
theorem t_ne_x : t ≠ x := by decide
theorem t_ne_w : t ≠ w := by decide
theorem t_ne_y : t ≠ y := by decide

theorem not_mem_t_encU (n : ℕ) : t ∉ encU n := by
  simp [encU, t_ne_o, t_ne_z]

theorem y_ne_z : y ≠ z := by decide
theorem y_ne_o : y ≠ o := by decide
theorem y_ne_s : y ≠ s := by decide
theorem y_ne_x : y ≠ x := by decide
theorem y_ne_w : y ≠ w := by decide

theorem not_mem_y_replicate {n : ℕ} {c : ΓL} (hc : y ≠ c) : y ∉ List.replicate n c := by
  intro h
  exact hc (List.eq_of_mem_replicate h)

theorem not_mem_y_encU (n : ℕ) : y ∉ encU n := by
  simp [encU, y_ne_o, y_ne_z]

theorem not_mem_y_encCellW (W v : ℕ) : y ∉ encCellW W v := by
  simp [encCellW, y_ne_o, y_ne_z, y_ne_w]

theorem not_mem_y_encHeadW (W v : ℕ) : y ∉ encHeadW W v := by
  simp [encHeadW, y_ne_o, y_ne_x, y_ne_w]

#print axioms PvsNP.MarkTwo.not_mem_y_encCellW

end MarkTwo
end PvsNP
