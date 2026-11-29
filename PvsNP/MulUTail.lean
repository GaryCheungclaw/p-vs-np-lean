import PvsNP.IterGateT

/-!
# D19 · `mulU` 的 T 尾通式（尾巴 `[hz] ++ P` 可续）

D18 的唯一断点：`MulU.mulU_run` 的右带尾巴锁死 `[hz]`，而 `LiteralD16.roundInT`
是**双空白**入口（`hw^a ++ hx :: hw^b ++ [hz, hz]`）。本文件不改 `MulU.lean`，
只把「尾巴多出来的那一格」第一次被吃掉的过程单独证掉：

* `tail_first`：从 `hw^a ++ hx :: hw^b ++ [hz] ++ P` 跑 `a+b+2` 步，**对任意 `P`**
  都落到同一个配置 `firstCopy a b L P`（写第一个拷贝 `ho`、撞空白回头进状态 4）。
  这一步把显式尾巴 `[hz]` 吃掉、把 `P` 顶到读头处；
* 于是 `P = []`（单空白，`mulU_run` 的入口）与 `P = [hz]`（`roundInT` 的入口）
  **两边的配置字面相等**（`cfH_blank_tail`），后段完全一致 ⇒ `mulU_runT`；
* `mulU_runT`：双空白入口跑完整 `mulSteps a b` 步 = `mulOut a b L`（`a, b ≥ 1`）；
* `iterStepT_run_free`：无假设（`a, n ≥ 1`）的整拍落地，D18 的 `MulUTailSpec` 解除。

⚠️ 退化边（`a = 0` 或 `b = 0`）：多出来的空白**不会**被吃掉（机器从头到尾
不往右踩空），出口右带多一格 `hz`，`mulOut` 的字面等式不成立（见
`mulU_runT_zeroA_not` 的真跑反例）。所以通式必须带 `1 ≤ a`、`1 ≤ b`。

零 sorry、零 admit；未改任何已有 `.lean`。
-/

namespace PvsNP
namespace MulUTail

open PvsNP.HeadTM3

set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

/-! ## 1. 第一次「踩空」前的公共前缀 -/

/-- 写第一个拷贝、踩进 `P`、回头进状态 4 的配置（`P` 原样顶到读头处）。 -/
def firstCopy (a b : ℕ) (L P : List ΓH) : Cfg ℕ ΓH :=
  cfH 4 (ho :: (List.replicate (b-1) hw
        ++ (hm :: (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))) P

/-- **`tail_first`**：入口 `hw^a ++ hx :: (hw^b ++ [hz] ++ P)` 跑 `a+b+2` 步，
落在 `firstCopy a b L P`——**对任意 `P` 同形**（显式空白 `[hz]` 被吃掉一格，
`P` 顶到读头；`P = []` 时读头落在新空白上，与 `P` 非空的写法一致）。 -/
theorem tail_first (a b : ℕ) (L P : List ΓH) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    MulU.mulU.run (a + b + 3)
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P)))))
      = firstCopy a b L P := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hshape : cfH 0 L (List.replicate (a'+1) hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P))))
      = cfH 0 L (hw :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P))))) := by
    simp [List.replicate_succ]
  rw [hshape]
  rw [show a' + 1 + b + 3 = 1 + ((a' + 1) + (1 + (1 + ((b - 1) + 1)))) from by omega]
  -- 段 1：状态 0 写 `hs`
  rw [TM.run_add (m := 1), MulU.run_one]
  rw [MulU.step_stay 0 1 hw hs (by decide) (by decide) MulU.d0_hw L
        (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P))))]
  -- 段 2：状态 1 右行过 `hs ++ hw^{a'}`，撞 `hx` 右移进状态 2
  rw [TM.run_add (m := a' + 1)]
  rw [show (hs :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P)))))
        = (hs :: List.replicate a' hw) ++ (hx :: (List.replicate b hw ++ ([hz] ++ P))) from rfl]
  rw [show a' + 1 = (hs :: List.replicate a' hw).length from by
        simp [List.length_replicate]]
  rw [MulU.walkR_to 1 (by decide) (by decide) (hs :: List.replicate a' hw) hx L
        (List.replicate b hw ++ ([hz] ++ P)) (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · rw [MulU.d1_hs]
          · rw [List.eq_of_mem_replicate hg', MulU.d1_hw])]
  rw [List.reverse_cons, rev_rep]
  rw [show List.replicate a' hw ++ [hs] ++ L = List.replicate a' hw ++ (hs :: L) from by
        rw [List.append_assoc, List.singleton_append]]
  rw [TM.run_add (m := 1), MulU.run_one]
  rw [MulU.step_right 1 2 hx hx (by decide) (by decide) MulU.d1_hx
        (List.replicate a' hw ++ (hs :: L)) (List.replicate b hw ++ ([hz] ++ P))]
  -- 段 3：状态 2 消耗一格计数器 `hw → hm`
  rw [TM.run_add (m := 1), MulU.run_one, MulU.rep_succ₀ hb hw]
  rw [show (hw :: List.replicate (b - 1) hw) ++ ([hz] ++ P)
        = hw :: (List.replicate (b - 1) hw ++ ([hz] ++ P)) from rfl]
  rw [MulU.step_right 2 3 hw hm (by decide) (by decide) MulU.d2_hw
        (hx :: (List.replicate a' hw ++ (hs :: L)))
        (List.replicate (b-1) hw ++ ([hz] ++ P))]
  -- 段 4：状态 3 右行过剩余计数器 `hw^{b-1}`，停在空白
  rw [TM.run_add (m := b - 1), MulU.run_one]
  rw [MulU.walkR_rep 3 (by decide) (by decide) hw MulU.d3_hw (b-1)
        (hm :: (hx :: (List.replicate a' hw ++ (hs :: L)))) ([hz] ++ P)]
  -- 段 5：状态 3 在空白上写 `ho`，踩进 `P`，回头
  rw [show ([hz] : List ΓH) ++ P = hz :: P from rfl]
  rw [MulU.step_right 3 4 hz ho (by decide) (by decide) MulU.d3_hz
        (List.replicate (b-1) hw
          ++ (hm :: (hx :: (List.replicate a' hw ++ (hs :: L))))) P]
  simp only [firstCopy, Nat.succ_sub_one]

/-! ## 2. 主定理：双空白入口 → `mulOut`（`a, b ≥ 1`） -/

theorem roundSteps_pos (a b k : ℕ) : 1 ≤ MulU.roundSteps a b k := by
  simp only [MulU.roundSteps, MulU.preSteps]
  omega

theorem le_loopChain (a b k : ℕ) : ∀ n : ℕ, n ≤ MulU.loopChain a b k n
  | 0 => by simp [MulU.loopChain]
  | (n+1) => by
    rw [MulU.loopChain]
    have h := roundSteps_pos a b (k+n)
    have ih := le_loopChain a b k n
    omega

theorem mulSteps_ge (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b + 3 ≤ MulU.mulSteps a b := by
  have hms : MulU.mulSteps a b
      = (a + 2) + (MulU.loopChain a b 0 b + MulU.finSteps a b) := by
    simp only [MulU.mulSteps, if_neg (by omega : ¬ a = 0), if_neg (by omega : ¬ b = 0)]
  have h := le_loopChain a b 0 b
  have hf : 1 ≤ MulU.finSteps a b := by
    simp only [MulU.finSteps]
    omega
  rw [hms]
  omega

theorem mulU_runT (a b : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    MulU.mulU.run (MulU.mulSteps a b)
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz, hz]))))
      = HornerPoly.mulOut a b L := by
  have hle := mulSteps_ge a b ha hb
  have hpad : MulU.mulU.run (a + b + 3)
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ [hz])))))
      = firstCopy a b L [hz] := tail_first a b L [hz] ha hb
  have hunp : MulU.mulU.run (a + b + 3)
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ [])))))
      = firstCopy a b L [] := tail_first a b L [] ha hb
  have hsame : firstCopy a b L [hz] = firstCopy a b L [] := MulU.cfH_blank_tail 4 _
  rw [show MulU.mulSteps a b = (a + b + 3) + (MulU.mulSteps a b - (a + b + 3)) from by omega]
  rw [TM.run_add]
  rw [show List.replicate b hw ++ [hz, hz] = List.replicate b hw ++ ([hz] ++ [hz]) from rfl]
  rw [hpad, hsame, ← hunp]
  rw [← TM.run_add (m := a + b + 3)]
  rw [show a + b + 3 + (MulU.mulSteps a b - (a + b + 3)) = MulU.mulSteps a b from by omega]
  exact MulU.mulU_run a b L

/-! ## 3. 退化边（`a = 0` 真跑反例：多出来的空白不被吃掉） -/

/-- `a = 0` 时双空白入口**跑不出** `mulOut`（右带多一格 `hz`）。 -/
theorem mulU_runT_zeroA_not :
    MulU.mulU.run (MulU.mulSteps 0 1) (LiteralD16.roundInT 0 1 []) ≠ HornerPoly.mulOut 0 1 [] := by
  decide


/-! ## 3b. 退化边（`a = 0` / `b = 0`）：出口多留一格空白 -/

/-- 起始相（尾巴参数化 `[hz] ++ P`，`P` 任意）：`a+2` 步到状态 2 的轮首。 -/
def outerStart (a b : ℕ) (L P : List ΓH) : Cfg ℕ ΓH :=
  cfH 2 (hx :: (List.replicate (a-1) hw ++ (hs :: L))) (List.replicate b hw ++ ([hz] ++ P))

theorem phase0T (a b : ℕ) (L P : List ΓH) (ha : 1 ≤ a) :
    MulU.mulU.run (a + 2)
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P)))))
      = outerStart a b L P := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hshape : cfH 0 L (List.replicate (a'+1) hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P))))
      = cfH 0 L (hw :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P))))) := by
    simp [List.replicate_succ]
  rw [hshape]
  rw [show a' + 1 + 2 = 1 + ((a' + 1) + 1) from by omega]
  rw [TM.run_add (m := 1), MulU.run_one]
  rw [MulU.step_stay 0 1 hw hs (by decide) (by decide) MulU.d0_hw L
        (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P))))]
  rw [TM.run_add (m := a' + 1)]
  rw [show (hs :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ ([hz] ++ P)))))
        = (hs :: List.replicate a' hw) ++ (hx :: (List.replicate b hw ++ ([hz] ++ P))) from rfl]
  rw [show a' + 1 = (hs :: List.replicate a' hw).length from by
        simp [List.length_replicate]]
  rw [MulU.rwR_map 1 (by decide) (by decide) id (hs :: List.replicate a' hw) L
        (hx :: (List.replicate b hw ++ ([hz] ++ P))) (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · rw [MulU.d1_hs]; rfl
          · rw [List.eq_of_mem_replicate hg', MulU.d1_hw]; rfl)]
  rw [List.map_id, List.reverse_cons, rev_rep, MulU.run_one]
  rw [show List.replicate a' hw ++ [hs] ++ L = List.replicate a' hw ++ (hs :: L) from by
        rw [List.append_assoc, List.singleton_append]]
  rw [MulU.step_right 1 2 hx hx (by decide) (by decide) MulU.d1_hx
        (List.replicate a' hw ++ (hs :: L)) (List.replicate b hw ++ ([hz] ++ P))]
  simp only [outerStart, Nat.succ_sub_one]

/-- `a = 0`：清零路不踩空，出口右带多留一格 `hz`。 -/
theorem mulU_runT_zeroA (b : ℕ) (L : List ΓH) :
    MulU.mulU.run (MulU.mulSteps 0 b) (LiteralD16.roundInT 0 b L)
      = cfH 9 (List.replicate (b + 1) hz ++ L) [hz, hz] := by
  rw [LiteralD16.roundInT]
  simp only [List.replicate_zero, List.nil_append]
  rw [show MulU.mulSteps 0 b = b + 2 from by rw [MulU.mulSteps, if_pos rfl]]
  rw [show b + 2 = 1 + (b + 1) from by omega]
  rw [TM.run_add (m := 1), MulU.run_one]
  rw [MulU.step_right 0 30 hx hz (by decide) (by decide) MulU.d0_hx L
        (List.replicate b hw ++ [hz, hz])]
  rw [TM.run_add (m := b)]
  rw [MulU.walkR_rep_map 30 (by decide) (by decide) hw hz MulU.d30_hw b (hz :: L) [hz, hz]]
  rw [MulU.run_one, MulU.rep_cons_eq b hz L]
  rw [MulU.step_stay 30 9 hz hz (by decide) (by decide) MulU.d30_hz
        (List.replicate (b + 1) hz ++ L) [hz]]

/-- `b = 0`：同样多留一格 `hz`（`1 ≤ a`）。 -/
theorem mulU_runT_zeroB (a : ℕ) (L : List ΓH) (ha : 1 ≤ a) :
    MulU.mulU.run (MulU.mulSteps a 0) (LiteralD16.roundInT a 0 L)
      = cfH 9 (List.replicate (a + 1) hz ++ L) [hz, hz] := by
  rw [LiteralD16.roundInT]
  simp only [List.replicate_zero, List.nil_append]
  rw [show MulU.mulSteps a 0 = (a + 2) + MulU.zeroBSteps a from by
        rw [MulU.mulSteps, if_neg (by omega : ¬ a = 0), if_pos rfl]]
  rw [show ([hz, hz] : List ΓH) = List.replicate 0 hw ++ ([hz] ++ [hz]) from rfl]
  rw [TM.run_add, phase0T a 0 L [hz] ha]
  simp only [outerStart, List.replicate_zero, List.nil_append]
  rw [show ([hz] ++ [hz] : List ΓH) = hz :: [hz] from rfl]
  rw [MulU.zeroBSteps]
  rw [TM.run_add (m := 1), MulU.run_one]
  rw [MulU.step_left 2 20 hz ho (by decide) (by decide) MulU.d2_hz hx
        (List.replicate (a-1) hw ++ (hs :: L)) [hz]]
  rw [TM.run_add (m := (List.replicate (a-1) hw).length + 1)]
  rw [MulU.rwL_map 20 (by decide) (by decide) (fun _ => hz) hx (List.replicate (a-1) hw) hs L
        (ho :: [hz])
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact MulU.d20_other hx (by decide)
          rw [List.eq_of_mem_replicate hg]; exact MulU.d20_other hw (by decide))]
  rw [TM.run_add (m := 1), MulU.run_one]
  rw [show (hs :: (hx :: List.replicate (a-1) hw).reverse.map (fun _ => hz) ++ ho :: ([hz] : List ΓH))
        = hs :: ((hx :: List.replicate (a-1) hw).reverse.map (fun _ => hz) ++ ho :: [hz]) from by
        rw [List.cons_append]]
  rw [MulU.step_right 20 21 hs hz (by decide) (by decide) MulU.d20_hs L
        ((hx :: List.replicate (a-1) hw).reverse.map (fun _ => hz) ++ ho :: [hz])]
  rw [TM.run_add (m := a)]
  rw [show (hx :: List.replicate (a-1) hw).reverse.map (fun _ => hz) = List.replicate a hz from by
        rw [MulU.rev_cons_map]; congr 1; simp only [List.length_replicate]; omega]
  rw [MulU.walkR_rep 21 (by decide) (by decide) hz MulU.d21_hz a (hz :: L) (ho :: [hz])]
  rw [MulU.rep_cons_eq a hz L]
  rw [MulU.run_one]
  rw [MulU.step_stay 21 9 ho hz (by decide) (by decide) MulU.d21_ho
        (List.replicate (a+1) hz ++ L) [hz]]

/-! ## 4. 回填：无假设（`a, n ≥ 1`）的整拍落地 -/

/-- D18 的 `MulUTailSpec` 在 `a, b ≥ 1` 上成立。 -/
theorem mulUTailSpec_pos : ∀ (a b : ℕ) (L : List ΓH), 1 ≤ a → 1 ≤ b →
    MulU.mulU.run (MulU.mulSteps a b) (LiteralD16.roundInT a b L) = HornerPoly.mulOut a b L := by
  intro a b L ha hb
  exact mulU_runT a b L ha hb

/-- **`iterStepT_run_free`**：整拍落地去掉假设（只需 `a, n ≥ 1`）。 -/
theorem iterStepT_run_free (a n c : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    HornerIter.iterStep a n c (LiteralD16.roundInT a n L)
      = HornerPoly.roundIn (a * n + c) n (hz :: (List.replicate (a + n + 1) hz ++ L)) :=
  IterGateT.iterStepT_run_of a n c L (mulU_runT a n L ha hn)

/-- `K` 拍版（`K+1` 拍，双空白入口），假设只剩 `1 ≤ a`、`1 ≤ n`。 -/
theorem runKT_run_free (n c K a : ℕ) (L : List ΓH) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    HornerIter.runK n c (K + 1) a (LiteralD16.roundInT a n L)
      = HornerPoly.roundIn (HornerIter.accK n c (K + 1) a) n
          (HornerIter.hzPrefixK n c (K + 1) a ++ L) := by
  rw [show HornerIter.runK n c (K + 1) a (LiteralD16.roundInT a n L)
      = HornerIter.runK n c K (a * n + c)
          (HornerIter.iterStep a n c (LiteralD16.roundInT a n L)) from rfl]
  rw [iterStepT_run_free a n c L ha hn, HornerIter.runK_run K (a * n + c) n c
      (hz :: (List.replicate (a + n + 1) hz ++ L))]
  rw [← HornerIter.hzPrefixK_layer n c K a]
  simp only [HornerIter.accK, List.append_assoc, List.cons_append]

end MulUTail
end PvsNP
