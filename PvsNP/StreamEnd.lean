import PvsNP.LiteralD16

/-!
# D17：流读空自动判停 —— `streamEnd`（扫到末尾双空白直接 accept）

D16 把「字面相等」收到双空白正规形 `roundInT`，但终点仍要 `haltTM` **外部**一步换相；
前提 `L = hz :: L'` 就是「流还没读完」那条边界。本文件补一台小机 `streamEnd`：

* 入口：`cfH 0 L (l ++ hz :: hz :: R)`，`l` 只由 `hw`（数据格）和 `hx`（块分隔）组成
  —— 这正是 `roundInT a n L` 的右带（`l = hw^a ++ hx :: hw^n`）；
* 出口：`cfH 9 (hz :: (l.reverse ++ L)) (hz :: R)`，即**双空白判停**：
  第一格 `hz` 是「最后一块后面的空白」，第二格 `hz` 才是「流真的空了」；
  两步确认后进 `accept = 9`，带子逐字保留（只把扫过的格子推进左带）。

## 关键结论

| 定理 | 内容 |
|---|---|
| `scan_list` | 扫过任意 `{hw, hx}` 流 `l`（`l.length + 2` 步）→ `cfH 9 (hz :: (l.reverse ++ L)) (hz :: R)` |
| `streamEnd_run` | `l = hw^a ++ hx :: hw^n` 时 = `cfH 9 (hz :: (hw^n ++ (hx :: (hw^a ++ L)))) (hz :: R)` |
| `streamEnd_accepts_roundInT` | 直接吃 `roundInT a n L`：`a+n+3` 步后 `halted`（state = `accept`） |
| `streamEnd_noHalt` | 在到达双空白**之前**任意步都不 halted（不会赖在 `roundIn`/`0` 上假停） |

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`。
-/

namespace PvsNP
namespace StreamEnd

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn)
open PvsNP.LiteralD16 (roundInT)

set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

/-- 读流机：状态 `0` 扫 `hw`（数据）与 `hx`（分隔），撞第一个 `hz` 转 `1`；
状态 `1` 再见到 `hz`（第二格空白 = 流空）就进 `9`（accept）。 -/
def streamEnd : TM ℕ ΓH where
  start := 0
  accept := 9
  reject := 99
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := fun q g =>
    match q with
    | 0 => if g = hw then (0, hw, Dir.right)
           else if g = hx then (0, hx, Dir.right)
           else if g = hz then (1, hz, Dir.right)
           else (9, g, Dir.stay)
    | _ => (9, g, Dir.stay)

/-! ## 2. 单步骨架 -/

theorem step_cfH (q : ℕ) (hq : q ≠ streamEnd.accept) (hq' : q ≠ streamEnd.reject)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    streamEnd.step (cfH q L (g :: R)) =
      (let r := streamEnd.δ q g; streamEnd.move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ streamEnd.halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem run_one (c : Cfg ℕ ΓH) : streamEnd.run 1 c = streamEnd.step c := rfl

theorem step_right (q q' : ℕ) (a a' : ΓH) (hq : q ≠ streamEnd.accept)
    (hq' : q ≠ streamEnd.reject)
    (hd : streamEnd.δ q a = (q', a', Dir.right)) (L R : List ΓH) :
    streamEnd.step (cfH q L (a :: R)) = cfH q' (a' :: L) R := by
  cases R with
  | nil =>
    have h : streamEnd.step (cfH q L [a])
        = (let r := streamEnd.δ q a; streamEnd.move r.1 L r.2.1 [] r.2.2) :=
      step_cfH q hq hq' L a []
    rw [h, hd]; simp [TM.move, cfH, streamEnd]
  | cons b R' =>
    have h : streamEnd.step (cfH q L (a :: b :: R'))
        = (let r := streamEnd.δ q a; streamEnd.move r.1 L r.2.1 (b :: R') r.2.2) :=
      step_cfH q hq hq' L a (b :: R')
    rw [h, hd]; simp [TM.move, cfH]

theorem step_stay (q q' : ℕ) (a a' : ΓH) (hq : q ≠ streamEnd.accept)
    (hq' : q ≠ streamEnd.reject)
    (hd : streamEnd.δ q a = (q', a', Dir.stay)) (L R : List ΓH) :
    streamEnd.step (cfH q L (a :: R)) = cfH q' L (a' :: R) := by
  have h := step_cfH q hq hq' L a R
  rw [h, hd]; simp [TM.move, cfH]

/-! ## 3. 转移表（用到的三条） -/

theorem d0_hw : streamEnd.δ 0 hw = (0, hw, Dir.right) := by decide
theorem d0_hx : streamEnd.δ 0 hx = (0, hx, Dir.right) := by decide
theorem d0_hz : streamEnd.δ 0 hz = (1, hz, Dir.right) := by decide
theorem d1 (g : ΓH) : streamEnd.δ 1 g = (9, g, Dir.stay) := by simp [streamEnd]

/-- 状态 0 读数据/分隔格：右移一格，带回左带。 -/
theorem step_stream (g : ΓH) (hg : g = hw ∨ g = hx) (L R : List ΓH) :
    streamEnd.step (cfH 0 L (g :: R)) = cfH 0 (g :: L) R := by
  rcases hg with rfl | rfl
  · exact step_right 0 0 hw hw (by decide) (by decide) d0_hw L R
  · exact step_right 0 0 hx hx (by decide) (by decide) d0_hx L R

/-! ## 4. 主扫：任意 `{hw, hx}` 流 -/

/-- `cfH q L R` 的状态就是 `q`。 -/
theorem cfH_state (q : ℕ) (L R : List ΓH) : (cfH q L R).state = q := by
  cases R <;> rfl

/-- **`scan_list`**：扫过 `l`（每格是 `hw` 或 `hx`）到末尾双空白即 accept。 -/
theorem scan_list (l : List ΓH) (hl : ∀ g ∈ l, g = hw ∨ g = hx) (L R : List ΓH) :
    streamEnd.run (l.length + 2) (cfH 0 L (l ++ (hz :: (hz :: R))))
      = cfH 9 (hz :: (l.reverse ++ L)) (hz :: R) := by
  induction l generalizing L R with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
    show streamEnd.step (streamEnd.step (cfH 0 L (hz :: hz :: R))) = cfH 9 (hz :: L) (hz :: R)
    rw [step_right 0 1 hz hz (by decide) (by decide) d0_hz L (hz :: R)]
    rw [step_stay 1 9 hz hz (by decide) (by decide) (d1 hz) (hz :: L) R]
  | cons g l ih =>
    have hg : g = hw ∨ g = hx := hl g List.mem_cons_self
    have hl' : ∀ x ∈ l, x = hw ∨ x = hx := fun x hx =>
      hl x (List.mem_cons_of_mem g hx)
    rw [List.length_cons, List.cons_append, List.reverse_cons]
    rw [show l.length + 1 + 2 = 1 + (l.length + 2) from by omega,
      TM.run_add (m := 1) (n := l.length + 2), run_one,
      step_stream g hg L (l ++ (hz :: hz :: R))]
    rw [ih hl' (g :: L) R]
    simp only [List.append_assoc, List.singleton_append]

/-! ## 5. `roundInT` 形状：`hw^a ++ hx :: hw^n ++ [hz, hz]` -/

/-- **`streamEnd_run`**：`l = hw^a ++ hx :: hw^n` 的显式出口。 -/
theorem streamEnd_run (a n : ℕ) (L R : List ΓH) :
    streamEnd.run (a + n + 3)
        (cfH 0 L (List.replicate a hw
          ++ (hx :: (List.replicate n hw ++ (hz :: (hz :: R))))))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate a hw ++ L)))) (hz :: R) := by
  have hl : ∀ g ∈ (List.replicate a hw ++ (hx :: List.replicate n hw)),
      g = hw ∨ g = hx := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate h)
  have h := scan_list (List.replicate a hw ++ (hx :: List.replicate n hw)) hl L R
  rw [show (List.replicate a hw ++ (hx :: List.replicate n hw)).length + 2 = a + n + 3 from by
    simp only [List.length_append, List.length_cons, List.length_replicate]; omega] at h
  rw [show List.replicate a hw ++ (hx :: (List.replicate n hw ++ (hz :: (hz :: R))))
      = (List.replicate a hw ++ (hx :: List.replicate n hw)) ++ (hz :: (hz :: R)) from by
    simp [List.append_assoc]]
  rw [h]
  congr 2
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, List.cons_append, List.nil_append]

/-- **直接吃 `roundInT`**：`a + n + 3` 步后进 `accept`（状态 `9`）。 -/
theorem streamEnd_accepts_roundInT (a n : ℕ) (L : List ΓH) :
    streamEnd.halted (streamEnd.run (a + n + 3) (roundInT a n L)) := by
  have hl : ∀ g ∈ (List.replicate a hw ++ (hx :: List.replicate n hw)),
      g = hw ∨ g = hx := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate h)
  have h := scan_list (List.replicate a hw ++ (hx :: List.replicate n hw)) hl L []
  rw [show (List.replicate a hw ++ (hx :: List.replicate n hw)).length + 2 = a + n + 3 from by
    simp only [List.length_append, List.length_cons, List.length_replicate]; omega] at h
  have hlhs : roundInT a n L
      = cfH 0 L ((List.replicate a hw ++ (hx :: List.replicate n hw))
          ++ (hz :: (hz :: ([] : List ΓH)))) := by
    simp [roundInT, List.append_assoc]
  rw [hlhs, h]
  exact Or.inl (cfH_state 9 _ _)

/-! ## 6. 到空白之前不 halted -/

theorem cfH_not_halted_0 (l r : List ΓH) : ¬ streamEnd.halted (cfH 0 l r) := by
  rw [TM.halted]
  rintro (h | h) <;> rw [cfH_state] at h <;> exact absurd h (by decide)

theorem cfH_not_halted_1 (l r : List ΓH) : ¬ streamEnd.halted (cfH 1 l r) := by
  rw [TM.halted]
  rintro (h | h) <;> rw [cfH_state] at h <;> exact absurd h (by decide)

/-- 只扫了 `k ≤ l.length` 格（还没见到双空白）时逐字形：还在状态 `0`。 -/
theorem scan_partial (l : List ΓH) (hl : ∀ g ∈ l, g = hw ∨ g = hx) :
    ∀ (k : ℕ) (L R : List ΓH), k ≤ l.length →
      ∃ l₁ l₂ : List ΓH, l = l₁ ++ l₂ ∧ l₁.length = k ∧
        streamEnd.run k (cfH 0 L (l ++ (hz :: (hz :: R))))
          = cfH 0 (l₁.reverse ++ L) (l₂ ++ (hz :: (hz :: R))) := by
  intro k
  induction k with
  | zero =>
    intro L R _
    exact ⟨[], l, rfl, rfl, rfl⟩
  | succ k ih =>
    intro L R hk
    obtain ⟨l₁, l₂, hll, hlen, hrun⟩ := ih L R (by omega)
    subst hll
    obtain ⟨g, l₂', rfl⟩ : ∃ g l₂', l₂ = g :: l₂' := by
      cases l₂ with
      | nil =>
        exfalso
        rw [List.append_nil, hlen] at hk
        omega
      | cons g l₂' => exact ⟨g, l₂', rfl⟩
    have hg : g = hw ∨ g = hx := hl g (by
      simp only [List.mem_append]
      exact Or.inr (by simp))
    refine ⟨l₁ ++ [g], l₂', ?_, ?_, ?_⟩
    · simp [List.append_assoc]
    · simp [hlen]
    · rw [TM.run_add (m := k) (n := 1), hrun, run_one, List.cons_append,
        step_stream g hg (l₁.reverse ++ L) (l₂' ++ (hz :: hz :: R))]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.append_assoc, List.cons_append]

/-- **`streamEnd_noHalt`**：到双空白之前（`k ≤ a+n+1`）都不 halted。 -/
theorem streamEnd_noHalt (a n : ℕ) (L : List ΓH) :
    ∀ k, k ≤ a + n + 1 →
      ¬ streamEnd.halted
        (streamEnd.run k (roundInT a n L)) := by
  intro k hk
  have hl : ∀ g ∈ (List.replicate a hw ++ (hx :: List.replicate n hw)),
      g = hw ∨ g = hx := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate h)
  have hlen : (List.replicate a hw ++ (hx :: List.replicate n hw)).length = a + n + 1 := by
    simp only [List.length_append, List.length_cons, List.length_replicate]; omega
  obtain ⟨l₁, l₂, -, -, hrun⟩ :=
    scan_partial (List.replicate a hw ++ (hx :: List.replicate n hw)) hl k L [] (by omega)
  have hlhs : roundInT a n L
      = cfH 0 L ((List.replicate a hw ++ (hx :: List.replicate n hw))
          ++ (hz :: (hz :: ([] : List ΓH)))) := by
    simp [roundInT, List.append_assoc]
  rw [hlhs, hrun]
  exact cfH_not_halted_0 _ _

/-! ## 7. 小例（`decide`） -/

example : (streamEnd.run 5 (cfH 0 [] (List.replicate 3 hw ++ [hz, hz]))).state = 9 := by
  decide
example : streamEnd.run 2 (cfH 0 [] [hz, hz]) = cfH 9 [hz] [hz] := by decide
example : ¬ streamEnd.halted (streamEnd.run 3 (cfH 0 [] (List.replicate 3 hw ++ [hz, hz]))) := by
  decide
example : streamEnd.run 6 (cfH 0 [] [hw, hx, hw, hz, hz]) = cfH 9 [hz, hw, hx, hw] [hz] := by
  decide

#print axioms scan_list
#print axioms streamEnd_run
#print axioms streamEnd_noHalt
#print axioms streamEnd_accepts_roundInT

end StreamEnd
end PvsNP
