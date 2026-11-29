import PvsNP.MulU

/-!
# D8：`ΓH` 上的一元加法拼接机 `addU`

输入 `hw^p ++ [hx] ++ hw^q ++ [hz]`，输出一整段 `hw^{p+q}`（吃掉分隔符 `hx`，
并把左侧块首格改写成空白留在原地 —— 单带机不能删格）。

## 形状（钉死）

* 入口：`cfH 0 L (hw^p ++ [hx] ++ hw^q ++ [hz])`；
* 出口：`cfH 9 (hz :: L) (hw^{p+q} ++ [hz])`。

即：输出块是一整段连续 `hw`，读头停在**块首格**，左带只比入口多**一格**空白
（= 被吃掉的那格）。与 `mulU` 的出口约定同款（那种多了 `p+q+1` 格空白的版本
在 `MulU` 里是为了不擦块内容；这里块内容要留，所以只吃一格）。

## 机器（3 个状态，`accept = 9`，`reject = 99`）

| 状态 | 作用 |
|---|---|
| `0` | 块首：`hw`（`p ≥ 1`）或 `hx`（`p = 0`）→ 改 `hz`、右移一格（这格就是「被吃掉的」）|
| `1` | 右行：`hw` 原样右移；`hx` 改写为 `hw` 右移；撞 `hz`（块尾空白）→ 转左行 |
| `2` | 左行：`hw` 原样左移；撞 `hz`（被吃的那格）→ 右移一格接受 |

## 步数（线性，如实）

`addSteps p q = 2*(p+q) + 3`：

* 1 步吃掉块首格；
* `p+q` 步右行（`p-1` 个 `hw` + `hx`→`hw` + `q` 个 `hw`）；
* 1 步在块尾空白转身；
* `p+q` 步左行回被吃的那格（`p+q-1` 个 `hw` + 1 个 `hz`），再 1 步右移落到块首。

主定理 `addU_run`，小例 `addU_run_{0,1,2}_{0,1,2}` 用 `decide` 真跑。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`。
-/

namespace PvsNP
namespace AddU

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

def addU : TM ℕ ΓH where
  start := 0
  accept := 9
  reject := 99
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := fun q g =>
    match q with
    | 0 => if g = hw then (1, hz, Dir.right)
           else if g = hx then (1, hz, Dir.right) else (9, g, Dir.stay)
    | 1 => if g = hw then (1, hw, Dir.right)
           else if g = hx then (1, hw, Dir.right)
           else if g = hz then (2, hz, Dir.left) else (9, g, Dir.stay)
    | 2 => if g = hw then (2, hw, Dir.left)
           else if g = hz then (9, hz, Dir.right) else (9, g, Dir.stay)
    | _ => (9, g, Dir.stay)

/-! ## 2. 单步骨架（同 `mulU` 的写法） -/

theorem step_cfH (q : ℕ) (hq : q ≠ addU.accept) (hq' : q ≠ addU.reject)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    addU.step (cfH q L (g :: R)) =
      (let r := addU.δ q g; addU.move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ addU.halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem run_one (c : Cfg ℕ ΓH) : addU.run 1 c = addU.step c := rfl

theorem step_left (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 99)
    (hd : addU.δ q a = (q', a', Dir.left)) (b : ΓH) (L R : List ΓH) :
    addU.step (cfH q (b :: L) (a :: R)) = cfH q' L (b :: a' :: R) := by
  have h : addU.step (cfH q (b :: L) (a :: R))
      = (let r := addU.δ q a; addU.move r.1 (b :: L) r.2.1 R r.2.2) :=
    step_cfH q hq hq' (b :: L) a R
  rw [h, hd]; simp [TM.move, cfH]

theorem step_right_cons (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 99)
    (hd : addU.δ q a = (q', a', Dir.right)) (b : ΓH) (L R : List ΓH) :
    addU.step (cfH q L (a :: b :: R)) = cfH q' (a' :: L) (b :: R) := by
  have h : addU.step (cfH q L (a :: b :: R))
      = (let r := addU.δ q a; addU.move r.1 L r.2.1 (b :: R) r.2.2) :=
    step_cfH q hq hq' L a (b :: R)
  rw [h, hd]; simp [TM.move, cfH]

theorem step_right_blank (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 99)
    (hd : addU.δ q a = (q', a', Dir.right)) (L : List ΓH) :
    addU.step (cfH q L [a]) = cfH q' (a' :: L) [] := by
  show addU.step (cfH q L (a :: [])) = cfH q' (a' :: L) []
  have h : addU.step (cfH q L (a :: []))
      = (let r := addU.δ q a; addU.move r.1 L r.2.1 [] r.2.2) :=
    step_cfH q hq hq' L a []
  rw [h, hd]; simp [TM.move, cfH, addU]

/-- 右移一格（右带任意，空则撞新空白）—— 统一版。 -/
theorem step_right (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 99)
    (hd : addU.δ q a = (q', a', Dir.right)) (L R : List ΓH) :
    addU.step (cfH q L (a :: R)) = cfH q' (a' :: L) R := by
  cases R with
  | nil => simpa using step_right_blank q q' a a' hq hq' hd L
  | cons b R' => simpa using step_right_cons q q' a a' hq hq' hd b L R'

/-- `cfH q L []` 与 `cfH q L [hz]` 是同一配置。 -/
theorem cfH_blank_tail (q : ℕ) (L : List ΓH) :
    cfH q L ([] : List ΓH) = cfH q L ([hz] : List ΓH) := rfl

/-! ## 3. 转移表（逐状态） -/

theorem d0_hw : addU.δ 0 hw = (1, hz, Dir.right) := by decide
theorem d0_hx : addU.δ 0 hx = (1, hz, Dir.right) := by decide
theorem d0_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hx) :
    addU.δ 0 g = (9, g, Dir.stay) := by
  simp only [addU]; split <;> simp_all

theorem d1_hw : addU.δ 1 hw = (1, hw, Dir.right) := by decide
theorem d1_hx : addU.δ 1 hx = (1, hw, Dir.right) := by decide
theorem d1_hz : addU.δ 1 hz = (2, hz, Dir.left) := by decide
theorem d1_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hx) (h3 : g ≠ hz) :
    addU.δ 1 g = (9, g, Dir.stay) := by
  simp only [addU]; split <;> simp_all

theorem d2_hw : addU.δ 2 hw = (2, hw, Dir.left) := by decide
theorem d2_hz : addU.δ 2 hz = (9, hz, Dir.right) := by decide
theorem d2_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hz) :
    addU.δ 2 g = (9, g, Dir.stay) := by
  simp only [addU]; split <;> simp_all

/-! ## 4. 走路引理 -/

/-- 右行走过 `x^n`，停在后面那一格。 -/
theorem walkR_rep (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 99) (x : ΓH)
    (hdx : addU.δ q x = (q, x, Dir.right)) :
    ∀ (n : ℕ) (L R : List ΓH),
      addU.run n (cfH q L (List.replicate n x ++ R))
        = cfH q (List.replicate n x ++ L) R
  | 0, L, R => by simp [TM.run]
  | (n+1), L, R => by
    rw [List.replicate_succ]
    show addU.run n (addU.step (cfH q L (x :: (List.replicate n x ++ R))))
        = cfH q (List.replicate (n+1) x ++ L) R
    rw [step_right q q x x hq hq' hdx L (List.replicate n x ++ R)]
    rw [walkR_rep q hq hq' x hdx n (x :: L) R, MulU.rep_cons_eq]

/-- 左行走过 `k` 个 `hw`（每次写回自己、左移），读头最后落在 `hw` 上。 -/
theorem walkL_hw (L' : List ΓH) (k : ℕ) (R : List ΓH) :
    addU.run k (cfH 2 (List.replicate k hw ++ L') (hw :: R))
      = cfH 2 L' (List.replicate k hw ++ hw :: R) := by
  induction k generalizing R with
  | zero => simp [TM.run]
  | succ k ih =>
    rw [List.replicate_succ]
    show addU.run k (addU.step (cfH 2 (hw :: (List.replicate k hw ++ L')) (hw :: R)))
      = cfH 2 L' (List.replicate (k+1) hw ++ hw :: R)
    rw [step_left 2 2 hw hw (by decide) (by decide) d2_hw hw (List.replicate k hw ++ L') R]
    rw [ih (hw :: R), MulU.rep_cons_eq]

/-- 左行走过 `k` 个 `hw` 再吃掉被占的那格 `hz`（`k+1` 步），读头落在 `hz` 上。 -/
theorem walkL_hz (L' : List ΓH) (k : ℕ) (R : List ΓH) :
    addU.run (k + 1) (cfH 2 (List.replicate k hw ++ hz :: L') (hw :: R))
      = cfH 2 L' (hz :: (List.replicate k hw ++ hw :: R)) := by
  induction k generalizing R with
  | zero =>
    show addU.run 1 (cfH 2 (hz :: L') (hw :: R)) = cfH 2 L' (hz :: (hw :: R))
    rw [run_one, step_left 2 2 hw hw (by decide) (by decide) d2_hw hz L' R]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add (m := 1), run_one]
    rw [step_left 2 2 hw hw (by decide) (by decide) d2_hw hw (List.replicate k hw ++ hz :: L') R]
    rw [ih (hw :: R), MulU.rep_cons_eq k hw (hw :: R)]
    simp only [List.replicate_succ, List.cons_append]

/-! ## 5. 三段分相（`p ≥ 1` / `p = 0` / 转身 / 回程） -/

/-- 相 A（`p ≥ 1`）：吃块首格 + 右行到块尾空白，共 `1 + (p+q)` 步。 -/
theorem phaseA_p1 (p q : ℕ) (L : List ΓH) (hp : 1 ≤ p) :
    addU.run (1 + (p+q))
      (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      = cfH 1 (List.replicate (p+q) hw ++ hz :: L) [hz] := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [show List.replicate (p'+1) hw ++ (hx :: (List.replicate q hw ++ [hz]))
        = hw :: (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz]))) from by
      rw [List.replicate_succ, List.cons_append]]
  rw [TM.run_add (m := 1), run_one]
  rw [step_right 0 1 hw hz (by decide) (by decide) d0_hw L
        (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz])))]
  nth_rewrite 1 [show p' + 1 + q = p' + (1 + q) from by omega]
  rw [TM.run_add (m := p')]
  rw [walkR_rep 1 (by decide) (by decide) hw d1_hw p' (hz :: L)
        (hx :: (List.replicate q hw ++ [hz]))]
  rw [TM.run_add (m := 1), run_one]
  rw [step_right 1 1 hx hw (by decide) (by decide) d1_hx
        (List.replicate p' hw ++ hz :: L) (List.replicate q hw ++ [hz])]
  rw [walkR_rep 1 (by decide) (by decide) hw d1_hw q
        (hw :: (List.replicate p' hw ++ hz :: L)) [hz]]
  rw [MulU.rep_cons_eq q hw (List.replicate p' hw ++ hz :: L), ← List.append_assoc,
      ← List.replicate_add, show (q + 1) + p' = p' + 1 + q from by omega]

/-- 相 A（`p = 0`）：吃掉 `hx` + 右行 `q` 格，共 `1 + q` 步。 -/
theorem phaseA_p0 (q : ℕ) (L : List ΓH) :
    addU.run (1 + q) (cfH 0 L (hx :: (List.replicate q hw ++ [hz])))
      = cfH 1 (List.replicate q hw ++ hz :: L) [hz] := by
  rw [TM.run_add (m := 1), run_one]
  rw [step_right 0 1 hx hz (by decide) (by decide) d0_hx L (List.replicate q hw ++ [hz])]
  rw [walkR_rep 1 (by decide) (by decide) hw d1_hw q (hz :: L) [hz]]

/-- 相 B（`s ≥ 1`）：转身 + 左行回被吃格 + 落到块首，共 `s + 2` 步。 -/
theorem phaseB (s : ℕ) (L : List ΓH) (hs : 1 ≤ s) :
    addU.run (s + 2) (cfH 1 (List.replicate s hw ++ hz :: L) [hz])
      = cfH 9 (hz :: L) (List.replicate s hw ++ [hz]) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [show List.replicate (s'+1) hw ++ hz :: L = hw :: (List.replicate s' hw ++ hz :: L) from by
      rw [List.replicate_succ, List.cons_append]]
  rw [show s' + 1 + 2 = 1 + (s' + 2) from by omega, TM.run_add (m := 1), run_one]
  rw [step_left 1 2 hz hz (by decide) (by decide) d1_hz hw (List.replicate s' hw ++ hz :: L) []]
  rw [show s' + 2 = (s' + 1) + 1 from by omega, TM.run_add (m := s' + 1)]
  rw [walkL_hz L s' (hz :: [])]
  rw [run_one]
  rw [step_right 2 9 hz hz (by decide) (by decide) d2_hz L
        (List.replicate s' hw ++ hw :: hz :: [])]
  rw [MulU.rep_cons_eq s' hw (hz :: [])]

/-- 相 B（`s = 0`）：转身 + 落到（唯一）空白，共 2 步。 -/
theorem phaseB0 (L : List ΓH) :
    addU.run 2 (cfH 1 (hz :: L) [hz]) = cfH 9 (hz :: L) [hz] := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add (m := 1), run_one, run_one]
  rw [step_left 1 2 hz hz (by decide) (by decide) d1_hz hz L []]
  rw [step_right 2 9 hz hz (by decide) (by decide) d2_hz L [hz]]

/-! ## 6. 主定理 `addU_run` -/

/-- 总步数（线性）：`2*(p+q) + 3`。 -/
def addSteps (p q : ℕ) : ℕ := 2 * (p + q) + 3

theorem addU_run (p q : ℕ) (L : List ΓH) :
    addU.run (addSteps p q)
      (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      = cfH 9 (hz :: L) (List.replicate (p+q) hw ++ [hz]) := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp
  · subst hp0
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    rcases Nat.eq_zero_or_pos q with hq0 | hq
    · subst hq0
      have hA := phaseA_p0 0 L
      have hB := phaseB0 L
      simp only [List.replicate_zero, List.nil_append, Nat.add_zero] at hA
      rw [show addSteps 0 0 = (1 + 0) + (0 + 2) from by unfold addSteps; omega,
        TM.run_add (m := 1 + 0)]
      simp only [List.replicate_zero, List.nil_append, Nat.zero_add, Nat.add_zero]
      rw [hA, hB]
    · rw [show addSteps 0 q = (1 + q) + (q + 2) from by unfold addSteps; omega,
        TM.run_add (m := 1 + q)]
      rw [phaseA_p0 q L, phaseB q L hq]
  · rw [show addSteps p q = (1 + (p + q)) + ((p + q) + 2) from by unfold addSteps; omega,
      TM.run_add (m := 1 + (p + q))]
    rw [phaseA_p1 p q L hp, phaseB (p + q) L (by omega)]

set_option maxRecDepth 10000

/-! ## 7. `decide` 真跑：`p, q ∈ {0,1,2}` -/

theorem addU_run_0_0 :
    addU.run (addSteps 0 0) (cfH 0 [] [hx, hz]) = cfH 9 [hz] [hz] := by decide

theorem addU_run_0_1 :
    addU.run (addSteps 0 1) (cfH 0 [] [hx, hw, hz]) = cfH 9 [hz] [hw, hz] := by decide

theorem addU_run_0_2 :
    addU.run (addSteps 0 2) (cfH 0 [] [hx, hw, hw, hz])
      = cfH 9 [hz] [hw, hw, hz] := by decide

theorem addU_run_1_0 :
    addU.run (addSteps 1 0) (cfH 0 [] [hw, hx, hz]) = cfH 9 [hz] [hw, hz] := by decide

theorem addU_run_1_1 :
    addU.run (addSteps 1 1) (cfH 0 [] [hw, hx, hw, hz])
      = cfH 9 [hz] [hw, hw, hz] := by decide

theorem addU_run_1_2 :
    addU.run (addSteps 1 2) (cfH 0 [] [hw, hx, hw, hw, hz])
      = cfH 9 [hz] [hw, hw, hw, hz] := by decide

theorem addU_run_2_0 :
    addU.run (addSteps 2 0) (cfH 0 [] [hw, hw, hx, hz])
      = cfH 9 [hz] [hw, hw, hz] := by decide

theorem addU_run_2_1 :
    addU.run (addSteps 2 1) (cfH 0 [] [hw, hw, hx, hw, hz])
      = cfH 9 [hz] [hw, hw, hw, hz] := by decide

theorem addU_run_2_2 :
    addU.run (addSteps 2 2) (cfH 0 [] [hw, hw, hx, hw, hw, hz])
      = cfH 9 [hz] [hw, hw, hw, hw, hz] := by decide

end AddU
end PvsNP
