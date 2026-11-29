/-
# D32：`crossR`（右带 / 锚点移位段）+ `crossR_run`

`rm2`（`roundMove`）出口逐字是

```
⟨0, hz :: P', hw, hw^(an-1) ++ hx :: (hw^c ++ [hz])⟩
```

（`RoundMove.roundMove_run`，`an ≥ 1`）。块 `hw^c` 在**右带**，读头在 `hw^an` 段首格。
`crossTM`（`CrossMove.lean`）吃的是「块在**左带**」，所以要先有一台把「块右侧」变成
左侧带的机器 —— 本文件给这一段：`crossR` 就一条「右行 + 撞 `hz` 停/换相」的走带机。

出口左带**带 `hw^c`**（块整段落在左带末尾），读头落在末尾 `hz` 上，状态 `4`（可接下一步）。

* `stepR_cons` / `walkR_run`：任意「右行状态」在非 `hz` 段上走带的通用引理（按带段归纳，
  仿 `CrossMove.walk0`，步数 `len + 1`，`L ++ a :: R1` 的形）。
* `crossR_run`：入口逐字 = `roundMove_run` 出口，出口显式、步数 `an + c + 2`。
* `crossR_noHalt`：`{0,4}` 出发任意步都不停（`accept = 5`、`reject = 6`）。
* `decide` 小例：`an = 2/3, c = 1` 与 `an = 2, c = 2`。

零 sorry / 零 admit。未改任何已有 `.lean`。
-/
import PvsNP.RoundMove

namespace PvsNP
namespace CrossR

open PvsNP.HeadTM3
open PvsNP.RoundMove

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1000000

/-! ## 0. 辅助：符号不等 -/

theorem hw_ne_hz' : hw ≠ hz := hw_ne_hz
theorem hz_ne_hx : hz ≠ hx := by decide
theorem hx_ne_hz : hx ≠ hz := by decide

theorem mem_rep_hw_ne_hz (k : ℕ) : ∀ x ∈ List.replicate k hw, x ≠ hz := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  exact hw_ne_hz

/-! ## 1. 机器定义：右行，撞 `hz` 就进 `4`（stay），`4` 上恒 stay -/

/-- 右带走带机。`accept = 5`、`reject = 6`：`{0,4}` 永不误停。 -/
def crossR : TM ℕ ΓH where
  start := 0
  accept := 5
  reject := 6
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun q g =>
    match q with
    | 0 => if g = hz then (4, hz, Dir.stay) else (0, g, Dir.right)
    | 4 => (4, g, Dir.stay)
    | _ => (5, g, Dir.stay)

theorem halted_iff (c : Cfg ℕ ΓH) : crossR.halted c ↔ c.state = 5 ∨ c.state = 6 := by
  simp [TM.halted, crossR]

/-- `move` 不改状态。 -/
theorem move_state (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (crossR.move s l a r d).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

theorem delta_04 (q : ℕ) (hq : q = 0 ∨ q = 4) (g : ΓH) :
    (crossR.δ q g).1 = 0 ∨ (crossR.δ q g).1 = 4 := by
  rcases hq with rfl | rfl
  · by_cases hg : g = hz
    · simp [crossR, hg]
    · simp [crossR, hg]
  · simp [crossR]

/-- `{0,4}` 上的一步仍留在 `{0,4}`（不停机时）。 -/
theorem step_state_04 (q : ℕ) (hq : q = 0 ∨ q = 4) (l : List ΓH) (a : ΓH)
    (r : List ΓH) (hh : ¬ crossR.halted ⟨q, l, a, r⟩) :
    (crossR.step ⟨q, l, a, r⟩).state = 0 ∨ (crossR.step ⟨q, l, a, r⟩).state = 4 := by
  have hd := delta_04 q hq a
  rcases hδ : crossR.δ q a with ⟨s', g', d'⟩
  rw [hδ] at hd
  simp only at hd
  rw [TM.step, if_neg hh, hδ]
  rcases hd with h | h
  · rw [h]; exact Or.inl (move_state 0 _ _ _ _)
  · rw [h]; exact Or.inr (move_state 4 _ _ _ _)

/-- 状态在 `{0,4}` 上跑任意步都不停（状态仍留在 `{0,4}`）。 -/
theorem state_04 : ∀ (n : ℕ) (q : ℕ), q = 0 ∨ q = 4 →
    ∀ (L : List ΓH) (a : ΓH) (r : List ΓH),
      (crossR.run n ⟨q, L, a, r⟩).state = 0 ∨ (crossR.run n ⟨q, L, a, r⟩).state = 4
  | 0, q, hq, L, a, r => hq
  | n + 1, q, hq, L, a, r => by
    have hnot : ¬ crossR.halted ⟨q, L, a, r⟩ := by
      rw [halted_iff, show (⟨q, L, a, r⟩ : Cfg ℕ ΓH).state = q from rfl]
      rintro (h | h) <;> rcases hq with rfl | rfl <;> omega
    have hs := step_state_04 q hq L a r hnot
    exact state_04 n _ hs _ _ _

/-- **不误停**：`{0,4}` 出发任意步数都还没停。 -/
theorem crossR_noHalt (n : ℕ) (q : ℕ) (hq : q = 0 ∨ q = 4)
    (L : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ crossR.halted (crossR.run n ⟨q, L, a, r⟩) := by
  rw [halted_iff]
  rcases state_04 n q hq L a r with h | h <;> omega

theorem run_one (c : Cfg ℕ ΓH) : crossR.run 1 c = crossR.step c := rfl

/-! ## 2. 右行走带（`q = 0`、非 `hz` 段） -/

/-- `q = 0` 上读非 `hz`，一步 = 右移一格（带子不动）。——左带是**近端在前**，故 `a :: L`。 -/
theorem stepR_cons (L : List ΓH) (a b : ΓH) (S : List ΓH) (ha : a ≠ hz) :
    crossR.step ⟨0, L, a, b :: S⟩ = ⟨0, a :: L, b, S⟩ := by
  have hh : ¬ crossR.halted ⟨0, L, a, b :: S⟩ := by
    rw [halted_iff]; simp
  have hd : crossR.δ 0 a = (0, a, Dir.right) := by
    by_cases hg : a = hz
    · exact absurd hg ha
    · simp [crossR, hg]
  rw [TM.step, if_neg hh]
  show crossR.move (crossR.δ 0 a).1 L (crossR.δ 0 a).2.1 (b :: S) (crossR.δ 0 a).2.2
    = ⟨0, a :: L, b, S⟩
  rw [hd]
  rfl

/-- **右行走带**：从 `⟨0, L, a, R1 ++ b :: S⟩` 走 `|R1| + 1` 步，读头落到 `b`，
左带（近端在前）依次吃进 `a` 和 `R1`（即 `R1.reverse ++ a :: L`）。
要求 `a` 与 `R1` 各格都 ≠ `hz`（`b` 任意）。 -/
theorem walkR_run : ∀ (R1 : List ΓH), (∀ x ∈ R1, x ≠ hz) →
    ∀ (L : List ΓH) (a : ΓH) (ha : a ≠ hz) (b : ΓH) (S : List ΓH),
      crossR.run (R1.length + 1) ⟨0, L, a, R1 ++ b :: S⟩
        = ⟨0, R1.reverse ++ a :: L, b, S⟩
  | [], _, L, a, ha, b, S => by
    show crossR.step ⟨0, L, a, b :: S⟩ = ⟨0, [] ++ a :: L, b, S⟩
    exact stepR_cons L a b S ha
  | c :: R1', hR, L, a, ha, b, S => by
    have hc : c ≠ hz := hR c (by simp)
    have hstep := stepR_cons L a c (R1' ++ b :: S) ha
    rw [show (c :: R1').length + 1 = 1 + (R1'.length + 1) from by
          simp only [List.length_cons]; omega, TM.run_add]
    rw [run_one, List.cons_append, hstep]
    rw [walkR_run R1' (fun x hx => hR x (by simp [hx])) (a :: L) c hc b S]
    simp [List.reverse_cons, List.append_assoc]

/-! ## 3. 主定理：`rm2` 出口 → 块进左带 -/

/-- **`crossR_run`**：入口逐字 = `roundMove_run` 出口（左带 `hz :: P'`、读头 `hw`、
右带 `hw^(an-1) ++ hx :: (hw^c ++ [hz])`），走 `an + c + 2` 步后：
左带（近端在前）**以整段 `hw^c` 开头** —— `hw :: hw^(c-1)`，其后是 `hx`、`hw^(an-1)`、`hw`、`hz`、`P'`；
读头落到末尾 `hz`，状态 `4`。 -/
theorem crossR_run (an c : ℕ) (han : 1 ≤ an) (hc : 1 ≤ c) (P' : List ΓH) :
    crossR.run (an + c + 2)
        ⟨0, hz :: P', hw,
          List.replicate (an - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩
      = ⟨4, hw :: (List.replicate (c - 1) hw ++ hx :: (List.replicate (an - 1) hw
            ++ hw :: hz :: P')), hz, []⟩ := by
  have han' : an - 1 + 1 = an := by omega
  have hc' : c - 1 + 1 = c := by omega
  have hrep : List.replicate c hw = List.replicate (c - 1) hw ++ [hw] := by
    conv_lhs => rw [show c = (c - 1) + 1 from by omega]
    rw [List.replicate_add, List.replicate_one]
  -- 段 A：`hw` 走到 `hx`（吃进 `hw^(an-1)`）
  have hA := walkR_run (List.replicate (an - 1) hw) (mem_rep_hw_ne_hz (an - 1))
    (hz :: P') hw hw_ne_hz hx (List.replicate c hw ++ [hz])
  rw [List.length_replicate, han', List.reverse_replicate] at hA
  -- 段 B：`hx` 走过 `hw^c`（吃进 `hw^(c-1)`）
  have hB := walkR_run (List.replicate (c - 1) hw) (mem_rep_hw_ne_hz (c - 1))
    (List.replicate (an - 1) hw ++ hw :: hz :: P') hx hx_ne_hz hw [hz]
  rw [List.length_replicate, hc', List.reverse_replicate] at hB
  -- 段 C/D：撞 `hz`，再一步进状态 4
  have hstepC : crossR.step ⟨0, List.replicate (c - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P'), hw, [hz]⟩
      = ⟨0, hw :: (List.replicate (c - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')), hz, []⟩ := by
    simpa [List.append_assoc] using
      stepR_cons (List.replicate (c - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')) hw hz [] hw_ne_hz
  have hstepD : crossR.step ⟨0, hw :: (List.replicate (c - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')), hz, []⟩
      = ⟨4, hw :: (List.replicate (c - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')), hz, []⟩ := by
    have hh : ¬ crossR.halted ⟨0, hw :: (List.replicate (c - 1) hw
        ++ hx :: (List.replicate (an - 1) hw ++ hw :: hz :: P')), hz, []⟩ := by
      rw [halted_iff]; simp
    rw [TM.step, if_neg hh]
    simp [crossR, TM.move]
  rw [show an + c + 2 = an + (c + 2) from by omega, TM.run_add, hA]
  rw [show List.replicate c hw ++ [hz]
      = List.replicate (c - 1) hw ++ hw :: [hz] from by rw [hrep]; simp]
  rw [TM.run_add (m := c) (n := 2), hB]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, run_one, run_one, hstepC, hstepD]


/-! ## 3b. 入口对齐：`roundMove` 出口 **逐字** = `crossR` 入口 -/

/-- `hw^an = hw :: hw^(an-1)`（`an ≥ 1`）。 -/
theorem rep_succ (an : ℕ) (han : 1 ≤ an) :
    List.replicate an hw = hw :: List.replicate (an - 1) hw := by
  conv_lhs => rw [show an = (an - 1) + 1 from by omega]
  rw [List.replicate_succ]

/-- **`rm2_out_eq_crossR_in`**：`RoundMove.roundMove_run` 的结论（`cfH 0 (hz :: P') (hw^an ++ hx :: (hw^c ++ [hz]))`）
与 `crossR` 的入口（`⟨0, hz :: P', hw, hw^(an-1) ++ hx :: (hw^c ++ [hz])⟩`）**逐字相等**（`an ≥ 1`）。 -/
theorem rm2_out_eq_crossR_in (an c : ℕ) (han : 1 ≤ an) (P' : List ΓH) :
    cfH 0 (hz :: P') (List.replicate an hw ++ hx :: (List.replicate c hw ++ [hz]))
      = ⟨0, hz :: P', hw,
          List.replicate (an - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ := by
  rw [rep_succ an han, List.cons_append, cfH_cons]

/-- **相四 + `crossR` 拼接**：`roundMove` 跑完后直接接 `crossR`（步数相加）。 -/
theorem roundMove_then_crossR (an c : ℕ) (han : 1 ≤ an) (hc : 1 ≤ c) (P' : List ΓH) :
    crossR.run (an + c + 2)
        ((roundMove c).run (roundMoveSteps an c) (cfH 9 (hz :: P') (List.replicate an hw ++ [hz])))
      = ⟨4, hw :: (List.replicate (c - 1) hw ++ hx :: (List.replicate (an - 1) hw
            ++ hw :: hz :: P')), hz, []⟩ := by
  rw [roundMove_run, rm2_out_eq_crossR_in an c han P', crossR_run an c han hc P']

/-! ## 4. `decide` 小例 -/

/-- `an = 2, c = 1`。 -/
theorem decide_crossR_2_1 :
    crossR.run 5 ⟨0, [hz], hw, [hw, hx, hw, hz]⟩
      = ⟨4, [hw, hx, hw, hw, hz], hz, []⟩ := by decide

/-- `an = 3, c = 1`。 -/
theorem decide_crossR_3_1 :
    crossR.run 6 ⟨0, [hz], hw, [hw, hw, hx, hw, hz]⟩
      = ⟨4, [hw, hx, hw, hw, hw, hz], hz, []⟩ := by decide

/-- `an = 2, c = 2`。 -/
theorem decide_crossR_2_2 :
    crossR.run 6 ⟨0, [hz], hw, [hw, hx, hw, hw, hz]⟩
      = ⟨4, [hw, hw, hx, hw, hw, hz], hz, []⟩ := by decide

/-- 中途不停机：跑到第 4 步仍是状态 0。 -/
theorem decide_crossR_noHalt_mid :
    (crossR.run 4 ⟨0, [hz], hw, [hw, hx, hw, hz]⟩).state = 0 := by decide

end CrossR
end PvsNP
