/-
# ReemitSegsH —— 任意段表的重发机定理（`reemitTwoTM` 的 n 段版）

入口：`segsIn ns D`＝左墙、源区 `segsTape ns`（段长在带上数、段间一个 `hz`、末段后直接 `hk1`）、
目标区空白 `hz^((segsTape ns).length + 1)`、右墙。
出口：`reemitSegs_run`（`doneCfg` 形）与 `reemitSegs_tape`（逐字带串）。
语义：机器从右往左读、往左往右写，所以**整段次序被倒过来**（`reemitTwo_run` 的 `A B ↦ B A` 正是 k=2 特例）。
-/
import PvsNP.Reemit2H

namespace PvsNP
namespace ReemitSegsH

open PvsNP.HeadTM3
open PvsNP.Reemit2H

/-! ## 1. 段表 / 带串 -/

/-- 段表 → 源区带串：段间一个 `hz`，末段后不带定界（紧接 `hk1` 或 `hx`）。 -/
def segsTape : List ℕ → List ΓH
  | [] => []
  | [n] => List.replicate n ho
  | n :: m :: rest => List.replicate n ho ++ hz :: segsTape (m :: rest)

/-- 读一格时往目标区写的符号：`ho ↦ hy`、`hz ↦ hm`。 -/
def emitSym (g : ΓH) : ΓH := if g = hz then hm else hy

theorem sumCost_zero (e : ℕ) : sumCost e 0 = 0 := rfl

theorem emitSym_ho : emitSym ho = hy := by simp [emitSym]
theorem emitSym_hz : emitSym hz = hm := by simp [emitSym]

theorem cleanSym_emitSym (g : ΓH) (hg : g = ho ∨ g = hz) : cleanSym (emitSym g) = g := by
  rcases hg with rfl | rfl
  · rw [emitSym_ho, cleanSym_hy]
  · rw [emitSym_hz, cleanSym_hm]

theorem segsTape_mem (ns : List ℕ) : ∀ x ∈ segsTape ns, x = ho ∨ x = hz := by
  induction ns with
  | nil => simp [segsTape]
  | cons n ns ih =>
    cases ns with
    | nil =>
      intro x hx
      rw [show segsTape [n] = List.replicate n ho from rfl, List.mem_replicate] at hx
      exact Or.inl hx.2
    | cons m rest =>
      rw [show segsTape (n :: m :: rest)
          = List.replicate n ho ++ hz :: segsTape (m :: rest) from rfl]
      intro x hx
      rw [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · rw [List.mem_replicate] at hx; exact Or.inl hx.2
      · exact Or.inr rfl
      · exact ih x hx

theorem emit_map_mem (L : List ΓH) (hL : ∀ x ∈ L, x = ho ∨ x = hz) :
    ∀ x ∈ L.map emitSym, x = hy ∨ x = hm := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  rcases hL g hg with rfl | rfl
  · exact Or.inl emitSym_ho
  · exact Or.inr emitSym_hz

theorem segsTape_emit_mem (ns : List ℕ) :
    ∀ x ∈ (segsTape ns).map emitSym, x = hy ∨ x = hm :=
  emit_map_mem (segsTape ns) (segsTape_mem ns)

theorem segsTape_clean_map (ns : List ℕ) :
    ((segsTape ns).map emitSym).map cleanSym = segsTape ns := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (segsTape ns)]
  apply List.map_congr_left
  intro g hg
  exact cleanSym_emitSym g (segsTape_mem ns g hg)

theorem clean_map_emit_rev (ns : List ℕ) :
    (((segsTape ns).reverse).map emitSym).map cleanSym = (segsTape ns).reverse := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (segsTape ns).reverse]
  apply List.map_congr_left
  intro g hg
  rw [List.mem_reverse] at hg
  exact cleanSym_emitSym g (segsTape_mem ns g hg)

theorem hz_head_replicate (m : ℕ) (X : List ΓH) :
    hz :: (List.replicate m hz ++ hz :: X) = List.replicate (m + 1 + 1) hz ++ X := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ (n := k) (a := hz), List.cons_append, ih]
    rw [show Nat.succ k + 1 + 1 = (k + 1 + 1) + 1 from by omega,
      List.replicate_succ (n := k + 1 + 1) (a := hz), List.cons_append]

theorem map_clean_emit_reverse (ns : List ℕ) :
    ((segsTape ns).map (cleanSym ∘ emitSym)).reverse = (segsTape ns).reverse := by
  rw [← List.map_reverse, ← List.map_map, clean_map_emit_rev]

/-- 末段补一个长度 `n` 的段：`segsTape (L ++ [n])` 的形状（`L ≠ []`）。 -/
theorem segsTape_append_single (L : List ℕ) (n : ℕ) (hL : L ≠ []) :
    segsTape (L ++ [n]) = segsTape L ++ hz :: List.replicate n ho := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    cases L with
    | nil =>
      simp [segsTape]
    | cons b rest =>
      rw [show (a :: b :: rest) ++ [n] = a :: (b :: rest) ++ [n] from rfl]
      rw [show segsTape (a :: (b :: rest) ++ [n])
          = List.replicate a ho ++ hz :: segsTape ((b :: rest) ++ [n]) from rfl]
      rw [show segsTape (a :: b :: rest) = List.replicate a ho ++ hz :: segsTape (b :: rest) from rfl]
      rw [ih (by simp)]
      simp [List.append_assoc]

/-- **倒序**：带串倒过来 = 段表倒过来的带串。 -/
theorem segsTape_reverse (ns : List ℕ) : (segsTape ns).reverse = segsTape ns.reverse := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil => simp [segsTape]
    | cons m rest =>
      have h1 : segsTape (n :: m :: rest)
          = List.replicate n ho ++ hz :: segsTape (m :: rest) := rfl
      have h2 : (n :: m :: rest).reverse = (m :: rest).reverse ++ [n] := by
        rw [List.reverse_cons]
      calc (segsTape (n :: m :: rest)).reverse
          = (hz :: segsTape (m :: rest)).reverse ++ (List.replicate n ho).reverse := by
            simp [h1, List.reverse_append]
        _ = (segsTape (m :: rest)).reverse ++ [hz] ++ List.replicate n ho := by
            simp [List.reverse_cons, List.reverse_replicate]
        _ = segsTape ((m :: rest).reverse) ++ [hz] ++ List.replicate n ho := by rw [ih]
        _ = segsTape ((m :: rest).reverse) ++ hz :: List.replicate n ho := by
            simp
        _ = segsTape ((m :: rest).reverse ++ [n]) := by
            rw [segsTape_append_single ((m :: rest).reverse) n (by simp)]
        _ = segsTape (n :: m :: rest).reverse := by rw [h2]

theorem hW_app_hy (W : List ΓH) (hW : ∀ x ∈ W, x = hy ∨ x = hm) :
    ∀ x ∈ W ++ [hy], x = hy ∨ x = hm := by
  intro x hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with h | rfl
  · exact hW x h
  · exact Or.inl rfl

theorem hW_app_hm (W : List ΓH) (hW : ∀ x ∈ W, x = hy ∨ x = hm) :
    ∀ x ∈ W ++ [hm], x = hy ∨ x = hm := by
  intro x hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with h | rfl
  · exact hW x h
  · exact Or.inr rfl

/-! ## 2. 入口格局与逐格吃 -/

/-- 逐格吃的入口：`T` 是**从右往左**排的剩余源区（头 = 游标那一格）。 -/
def entryC (T : List ΓH) (e r : ℕ) (W D : List ΓH) : Cfg ℕ ΓH :=
  match T with
  | [] => curC [] hx e W r D
  | g :: T' => curC (T' ++ [hx]) g e W r D

/-- **逐格吃**：源区剩 `T`（右往左），吃光写进目标区。 -/
theorem eatStack (T : List ΓH) (hT : ∀ x ∈ T, x = ho ∨ x = hz) (e r : ℕ) (W D : List ΓH)
    (hW : ∀ x ∈ W, x = hy ∨ x = hm) (hlen : W.length = e) (hr : T.length ≤ r) :
    reemitTwoTM.run (sumCost e T.length) (entryC T e r W D)
      = curC [] hx (e + T.length) (W ++ T.map emitSym) (r - T.length) D := by
  cases T with
  | nil =>
    rw [show ([].length : ℕ) = 0 from rfl, show sumCost e 0 = 0 from rfl, run_zero]
    simp [entryC]
  | cons g T' =>
    have hg : g = ho ∨ g = hz := hT g (by simp)
    have hT' : ∀ x ∈ T', x = ho ∨ x = hz := fun x hx => hT x (by simp [hx])
    have hr1 : 1 ≤ r := by simp at hr; omega
    have hne : (T' ++ [hx]) ≠ [] := by simp
    have hrT : T'.length ≤ r - 1 := by simp at hr; omega
    cases T' with
    | nil =>
      rw [show sumCost e (g :: []).length = roundCost e + sumCost (e + 1) 0 by
            simp [sumCost], TM.run_add, sumCost_zero (e + 1), run_zero]
      rcases hg with rfl | rfl
      · rw [show entryC (ho :: []) e r W D = curC [hx] ho e W r D from rfl,
          round_ho hx [] e r W D hW hlen hr1 (by decide) (by decide) (by decide)]
        simp [entryC, emitSym_ho, List.replicate_zero]
      · rw [show entryC (hz :: []) e r W D = curC [hx] hz e W r D from rfl,
          round_hz hx [] e r W D hW hlen hr1 (by decide) (by decide) (by decide)]
        simp [entryC, emitSym_hz, List.replicate_zero]
    | cons a T'' =>
      have ha : a = ho ∨ a = hz := hT' a (by simp)
      have ha1 : a ≠ hy := by rcases ha with rfl | rfl <;> decide
      have ha2 : a ≠ hm := by rcases ha with rfl | rfl <;> decide
      have ha3 : a ≠ hk1 := by rcases ha with rfl | rfl <;> decide
      rw [show sumCost e (g :: a :: T'').length = roundCost e + sumCost (e + 1) (a :: T'').length
        by simp [sumCost], TM.run_add]
      rcases hg with rfl | rfl
      · rw [show entryC (ho :: a :: T'') e r W D = curC (a :: (T'' ++ [hx])) ho e W r D from rfl,
          round_ho a (T'' ++ [hx]) e r W D hW hlen hr1 ha1 ha2 ha3,
          show curC (T'' ++ [hx]) a (e + 1) (W ++ [hy]) (r - 1) D
            = entryC (a :: T'') (e + 1) (r - 1) (W ++ [hy]) D from rfl,
          eatStack (a :: T'') hT' (e + 1) (r - 1) (W ++ [hy]) D
            (hW_app_hy W hW) (by simp [hlen]) hrT]
        rw [show e + 1 + (a :: T'').length = e + (ho :: a :: T'').length by
              simp [List.length_cons]; omega,
            show r - 1 - (a :: T'').length = r - (ho :: a :: T'').length by
              simp [List.length_cons]; omega,
            show (W ++ [hy]) ++ (a :: T'').map emitSym
              = W ++ (ho :: a :: T'').map emitSym by
              simp [emitSym_ho, List.append_assoc]]
      · rw [show entryC (hz :: a :: T'') e r W D = curC (a :: (T'' ++ [hx])) hz e W r D from rfl,
          round_hz a (T'' ++ [hx]) e r W D hW hlen hr1 ha1 ha2 ha3,
          show curC (T'' ++ [hx]) a (e + 1) (W ++ [hm]) (r - 1) D
            = entryC (a :: T'') (e + 1) (r - 1) (W ++ [hm]) D from rfl,
          eatStack (a :: T'') hT' (e + 1) (r - 1) (W ++ [hm]) D
            (hW_app_hm W hW) (by simp [hlen]) hrT]
        rw [show e + 1 + (a :: T'').length = e + (hz :: a :: T'').length by
              simp [List.length_cons]; omega,
            show r - 1 - (a :: T'').length = r - (hz :: a :: T'').length by
              simp [List.length_cons]; omega,
            show (W ++ [hm]) ++ (a :: T'').map emitSym
              = W ++ (hz :: a :: T'').map emitSym by
              simp [emitSym_hz, List.append_assoc]]

/-! ## 3. 入口、代价、主定理 -/

/-- 入口：左墙、源区 `segsTape ns`、`hk1`、目标区空白、右墙。 -/
def segsIn (ns : List ℕ) (D : List ΓH) : Cfg ℕ ΓH :=
  ⟨20, [], hx, segsTape ns ++ hk1 ::
      (List.replicate ((segsTape ns).length + 1) hz ++ hx :: D)⟩

/-- 步数：寻位（`segsTape ns` 非空）+ 逐格吃（`sumCost`）+ 收尾扫。 -/
def segsCost (ns : List ℕ) : ℕ :=
  (segsTape ns).length + 2 + sumCost 0 (segsTape ns).length
    + finishCost (segsTape ns).length 1

/-- 寻位段落：从左墙右行到 `hk1`，落成逐格吃的入口。 -/
theorem seek_entry (ns : List ℕ) (hS : ∀ x ∈ segsTape ns, x = ho ∨ x = hz)
    (hne : segsTape ns ≠ []) (D : List ΓH) :
    reemitTwoTM.run ((segsTape ns).length + 2)
      (⟨20, [], hx, segsTape ns ++ hk1 ::
        (List.replicate ((segsTape ns).length + 1) hz ++ hx :: D)⟩ : Cfg ℕ ΓH)
      = entryC (segsTape ns).reverse 0 ((segsTape ns).length + 1) [] D := by
  obtain ⟨g, T', hrev⟩ : ∃ g T', (segsTape ns).reverse = g :: T' := by
    cases h : (segsTape ns).reverse with
    | nil => exact absurd (by simpa using h) hne
    | cons g T' => exact ⟨g, T', rfl⟩
  rw [seek (segsTape ns) hS hne
    (List.replicate ((segsTape ns).length + 1) hz ++ hx :: D) (by simp), hrev]
  simp [entryC, curC]

/-- **n 段重发主定理**：源区段表 `ns` 全部搬进目标区，次序被倒过来。 -/
theorem reemitSegs_run (ns : List ℕ) (hne : segsTape ns ≠ []) (D : List ΓH) :
    reemitTwoTM.run (segsCost ns) (segsIn ns D)
      = doneCfg (segsTape ns).length 1 (((segsTape ns).reverse).map emitSym) D := by
  have hS : ∀ x ∈ segsTape ns, x = ho ∨ x = hz := segsTape_mem ns
  have hSrev : ∀ x ∈ (segsTape ns).reverse, x = ho ∨ x = hz := by
    intro x hx; rw [List.mem_reverse] at hx; exact hS x hx
  have hL : 1 ≤ (segsTape ns).length := by
    cases h : segsTape ns with
    | nil => exact absurd h hne
    | cons _ _ => simp
  rw [segsCost, TM.run_add, TM.run_add]
  rw [segsIn, seek_entry ns hS hne D]
  rw [show sumCost 0 (segsTape ns).length = sumCost 0 (segsTape ns).reverse.length from by simp]
  rw [eatStack (segsTape ns).reverse hSrev 0 ((segsTape ns).length + 1) [] D
    (by intro x hx; rw [List.mem_nil_iff] at hx; exact absurd hx (by simp)) (by simp) (by simp)]
  rw [show 0 + (segsTape ns).reverse.length = (segsTape ns).length from by simp,
      show ([] : List ΓH) ++ ((segsTape ns).reverse).map emitSym
        = ((segsTape ns).reverse).map emitSym from rfl,
      show (segsTape ns).length + 1 - (segsTape ns).reverse.length = 1 by simp,
      finish (segsTape ns).length 1 (((segsTape ns).reverse).map emitSym) D
        (emit_map_mem _ hSrev) (by simp) hL (by omega)]

/-- 出口带串（逐字）：源区变 `hz`，目标区是**倒序**段表。 -/
theorem reemitSegs_tape (ns : List ℕ) (hne : segsTape ns ≠ []) (D : List ΓH) :
    tapeStr (reemitTwoTM.run (segsCost ns) (segsIn ns D))
      = hx :: (List.replicate ((segsTape ns).length + 1) hz ++ (segsTape ns).reverse
          ++ [hz] ++ hx :: D) := by
  rw [reemitSegs_run ns hne D]
  have hL : 1 ≤ (segsTape ns).length := by
    cases h : segsTape ns with
    | nil => exact absurd h hne
    | cons _ _ => simp
  simp [doneCfg, resList, tapeStr, PvsNP.UniformCell.tapeStr,
    cleanSym_hm, cleanSym_hk1, cleanSym_hy, cleanSym_hz, cleanSym_ho,
    clean_map_emit_rev, map_clean_emit_reverse, List.map_append, List.reverse_append,
    List.map_map, List.map_reverse, List.append_assoc, List.length_reverse]
  rw [show (segsTape ns).length + 1 = (segsTape ns).length - 1 + 1 + 1 from by omega,
    hz_head_replicate]

/-- 空间：`cellCount` 的粗界。 -/
theorem reemitSegs_space (ns : List ℕ) (hne : segsTape ns ≠ []) (D : List ΓH) :
    PvsNP.ChkStateH.cellCount (reemitTwoTM.run (segsCost ns) (segsIn ns D))
      ≤ 3 * (segsTape ns).length + 4 + D.length := by
  rw [reemitSegs_run ns hne D]
  have hL : 1 ≤ (segsTape ns).length := by
    cases h : segsTape ns with
    | nil => exact absurd h hne
    | cons _ _ => simp
  simp only [PvsNP.ChkStateH.cellCount, doneCfg, resList, List.length_append, List.length_reverse,
    List.length_map, List.length_replicate, List.append_assoc, List.length_cons, List.length_nil]
  omega

/-! ## 4. 九段实例（段长全是变元） -/

/-- 九段（`n0…n8`）全搬：出口是**倒序** `n8 … n0`。 -/
theorem nineSegs_run (n0 n1 n2 n3 n4 n5 n6 n7 n8 : ℕ)
    (hne : segsTape [n0, n1, n2, n3, n4, n5, n6, n7, n8] ≠ []) (D : List ΓH) :
    reemitTwoTM.run (segsCost [n0, n1, n2, n3, n4, n5, n6, n7, n8])
        (segsIn [n0, n1, n2, n3, n4, n5, n6, n7, n8] D)
      = doneCfg (segsTape [n0, n1, n2, n3, n4, n5, n6, n7, n8]).length 1
          (((segsTape [n0, n1, n2, n3, n4, n5, n6, n7, n8]).reverse).map emitSym) D :=
  reemitSegs_run _ hne D

/-- 九段出口带串：`hz` 串 + `ho^n8 hz … hz ho^n0` + `hz`。 -/
theorem nineSegs_tape (n0 n1 n2 n3 n4 n5 n6 n7 n8 : ℕ)
    (hne : segsTape [n0, n1, n2, n3, n4, n5, n6, n7, n8] ≠ []) (D : List ΓH) :
    tapeStr (reemitTwoTM.run (segsCost [n0, n1, n2, n3, n4, n5, n6, n7, n8])
        (segsIn [n0, n1, n2, n3, n4, n5, n6, n7, n8] D))
      = hx :: (List.replicate
            ((segsTape [n0, n1, n2, n3, n4, n5, n6, n7, n8]).length + 1) hz
          ++ segsTape [n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ [hz] ++ hx :: D) := by
  rw [reemitSegs_tape _ hne D, segsTape_reverse]
  rfl

/-! ## 5. decide 自检（三段 `[1,2,3]`，出口倒序 `3,2,1`） -/

set_option maxRecDepth 1000000 in
example : tapeStr (reemitTwoTM.run (segsCost [1, 2, 3]) (segsIn [1, 2, 3] []))
    = [hx, hz, hz, hz, hz, hz, hz, hz, hz, hz,
       ho, ho, ho, hz, ho, ho, hz, ho, hz, hx] := by decide

/-! ## 6. 审计 -/

#print axioms reemitSegs_run
#print axioms reemitSegs_tape
#print axioms reemitSegs_space

end ReemitSegsH
end PvsNP
