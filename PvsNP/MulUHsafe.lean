/-
# D35：`mulU` 的有界 `hsafe`（`∀ j < mulSteps a b`, 不停机）

D34 的路线（`NOTES_D34_B2.md` §3.1）是「按 `mulU_run` 的分段账逐段配『状态 ∈ 好集 ∧
带子形状』不变量」。本文件走一条**省一大截**的路：

**关键观察**：`TM.step` 在停机配置上是恒等（`TM.step_of_halted`），所以停机后配置冻结
（`TM.run_of_halted`）。于是

* 若 `run n c` 的状态既不是 accept 也不是 reject，则 `run j c` 对**所有** `j ≤ n` 都未停机
  （`no_halt_upto`：若某个 `j ≤ n` 已停机，则 `run n c = run j c`，状态就撞上停机态，矛盾）。

所以只要在**最后一格之前**拿到一个非停机状态就够了：`mulU` 最后一步分别是
`13 → 9`（一般）、`30 → 9`（`a = 0`）、`21 → 9`（`b = 0`）。因此只需三条
「**只谈状态**」的 `N-1` 段引理：

* `finalize_pred`：`run (finSteps a b - 1) (S a b b L)` 的状态是 `13`；
* `zero_a_pred`：`run (b+1) (inp)` 的状态是 `30`；
* `zero_b_pred`：`run (zeroBSteps a - 1) (S a 0 0 L)` 的状态是 `21`。

三条都只是把 `finalize` / `zero_a` / `zero_b` 的 `rw` 链**抄到倒数第二步**（末尾不归约
带子形状，只要 `(cfH q _ _).state = q` 的 `rfl`），中间相（`phase0` / `loop_aux` /
`inner_*` / `reset_*`）**完全不用碰**。

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`；不改任何已存在 `.lean`。
-/
import PvsNP.MulU

namespace PvsNP
namespace MulUHsafe

open PvsNP.HeadTM3
open PvsNP.MulU

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-- 入口配置（与 `mulU_run` 同款）：`hw^a ++ [hx] ++ hw^b ++ [hz]`。 -/
def entry (a b : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))

/-! ## 1. 机器无关：停机冻结 ⟹ 端点非停机态即全程不停 -/

/-- **`no_halt_upto`**：若 `run n c` 的状态既不是 accept 也不是 reject，则对所有
`j ≤ n`，`run j c` 都未停机。

证明：若某个 `j ≤ n` 已停机，则 `run n c = run (n-j) (run j c) = run j c`
（停机配置是 `step` 的不动点），其状态就是停机态，与端点假设矛盾。 -/
theorem no_halt_upto (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) (n : ℕ)
    (h1 : (M.run n c).state ≠ M.accept) (h2 : (M.run n c).state ≠ M.reject)
    (j : ℕ) (hj : j ≤ n) : ¬ M.halted (M.run j c) := by
  rintro hh
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hfix : M.run (j + k) c = M.run j c := by
    rw [TM.run_add]
    exact TM.run_of_halted M hh k
  rcases hh with h | h
  · exact h1 (by rw [hfix]; exact h)
  · exact h2 (by rw [hfix]; exact h)

/-! ## 2. `a = 0` 分支：倒数第二步状态 `30` -/

theorem zero_a_pred (b : ℕ) (L : List ΓH) :
    (mulU.run (b + 1) (cfH 0 L (hx :: (List.replicate b hw ++ [hz])))).state = 30 := by
  rw [show b + 1 = 1 + b from by omega]
  -- 段 1：状态 0 见 `hx`，写 `hz` 进 30
  rw [TM.run_add (m := 1), run_one]
  rw [step_right 0 30 hx hz (by decide) (by decide) d0_hx L (List.replicate b hw ++ [hz])]
  -- 段 2：状态 30 右行把 `hw` 全改 `hz`
  rw [walkR_rep_map 30 (by decide) (by decide) hw hz d30_hw b (hz :: L) [hz]]
  rfl

/-! ## 3. `b = 0` 分支：倒数第二步状态 `21` -/

theorem zero_b_pred (a : ℕ) (L : List ΓH) (ha : 1 ≤ a) :
    (mulU.run (zeroBSteps a - 1) (S a 0 0 L)).state = 21 := by
  have hsplit : zeroBSteps a - 1
      = 1 + (((List.replicate (a-1) hw).length + 1) + (1 + a)) := by
    simp only [zeroBSteps, List.length_replicate]
    omega
  rw [hsplit]
  simp only [S, Nat.sub_zero, Nat.zero_mul, List.replicate_zero, List.nil_append]
  -- 段 1：状态 2 见空白，写 `ho` 标记、左移
  rw [TM.run_add (m := 1), run_one]
  rw [step_left 2 20 hz ho (by decide) (by decide) d2_hz hx
        (List.replicate (a-1) hw ++ (hs :: L)) []]
  -- 段 2：状态 20 左行把材料全改 `hz`，撞 `hs` 转 21
  rw [TM.run_add (m := (List.replicate (a-1) hw).length + 1)]
  rw [rwL_map 20 (by decide) (by decide) (fun _ => hz) hx (List.replicate (a-1) hw) hs L
        (ho :: [])
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact d20_other hx (by decide)
          rw [List.eq_of_mem_replicate hg]; exact d20_other hw (by decide))]
  rw [TM.run_add (m := 1), run_one]
  rw [show (hs :: (hx :: List.replicate (a-1) hw).reverse.map (fun _ => hz) ++ ho :: ([] : List ΓH))
        = hs :: ((hx :: List.replicate (a-1) hw).reverse.map (fun _ => hz) ++ ho :: []) from by
        rw [List.cons_append]]
  rw [step_right 20 21 hs hz (by decide) (by decide) d20_hs L
        ((hx :: List.replicate (a-1) hw).reverse.map (fun _ => hz) ++ ho :: [])]
  -- 段 3：状态 21 右行过 `hz^a` 到标记 `ho`（停在倒数第二步）
  rw [show (hx :: List.replicate (a-1) hw).reverse.map (fun _ => hz) = List.replicate a hz from by
        rw [rev_cons_map]; congr 1; simp only [List.length_replicate]; omega]
  rw [walkR_rep 21 (by decide) (by decide) hz d21_hz a (hz :: L) (ho :: [])]
  rfl

/-! ## 4. `a, b ≥ 1` 分支：倒数第二步状态 `13` -/

theorem finalize_pred (a b : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (mulU.run (finSteps a b - 1) (S a b b L)).state = 13 := by
  have hba : 1 ≤ b * a := by
    have h1 : 0 < b := by omega
    have h2 : 0 < a := by omega
    exact Nat.mul_pos h1 h2
  have hlen : (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)).length + 1 = a + b := by
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  have hsplit : finSteps a b - 1
      = 1 + (((List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)).length + 1)
          + (1 + (((List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)).length + 1)
            + (1 + ((b*a - 1) + (1 + (b*a))))))) := by
    have hc : a * b = b * a := Nat.mul_comm a b
    rw [finSteps_eq a b ha hb, hc]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  rw [hsplit]
  simp only [S, Nat.sub_self, List.replicate_zero, List.nil_append]
  -- 段 1：状态 2 见 `ho`，左移踩到最后一个 `hm`
  rw [TM.run_add (m := 1), run_one]
  rw [rep_succ₀ hb hm, List.cons_append]
  rw [rep_succ₀ hba ho, List.cons_append]
  try simp only [List.cons_append, List.append_assoc]
  rw [step_left 2 10 ho ho (by decide) (by decide) d2_ho hm
        (List.replicate (b-1) hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))
        (List.replicate (b*a - 1) ho ++ [hz])]
  -- 段 2：状态 10 左行把材料全改 `hz`
  rw [TM.run_add (m := (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)).length + 1)]
  rw [show (List.replicate (b-1) hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))
        = (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)) ++ (hs :: L) from by
        simp [List.append_assoc]]
  rw [rwL_map 10 (by decide) (by decide) (fun _ => hz) hm
        (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)) hs L
        (ho :: (List.replicate (b*a - 1) ho ++ [hz]))
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact d10_other hm (by decide) (by decide)
          rcases List.mem_append.mp hg with h | h
          · rw [List.eq_of_mem_replicate h]; exact d10_other hm (by decide) (by decide)
          rcases List.mem_cons.mp h with rfl | h
          · exact d10_other hx (by decide) (by decide)
          rw [List.eq_of_mem_replicate h]; exact d10_other hw (by decide) (by decide))]
  rw [rev_cons_map]
  -- 段 3：`hs → hz` 掉头转 11
  rw [TM.run_add (m := 1), run_one]
  try simp only [List.cons_append, List.append_assoc]
  rw [step_right 10 11 hs hz (by decide) (by decide) d10_hs L
        (List.replicate ((List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)).length + 1) hz
          ++ (ho :: (List.replicate (b*a - 1) ho ++ [hz])))]
  -- 段 4：状态 11 右行过 `hz^{a+b}` 到第一个 `ho`
  rw [TM.run_add (m := (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)).length + 1)]
  rw [walkR_rep 11 (by decide) (by decide) hz d11_hz
        ((List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)).length + 1) (hz :: L)
        (ho :: (List.replicate (b*a - 1) ho ++ [hz]))]
  rw [show (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)).length + 1 = a + b from hlen]
  rw [rep_cons_eq (a+b) hz L]
  -- 段 5：第一个 `ho → hw`
  rw [TM.run_add (m := 1), run_one]
  try simp only [List.cons_append, List.append_assoc]
  rw [step_right 11 12 ho hw (by decide) (by decide) d11_ho
        (List.replicate (a+b+1) hz ++ L) (List.replicate (b*a - 1) ho ++ [hz])]
  -- 段 6：状态 12 把 `ho` 全改 `hw`
  rw [TM.run_add (m := b*a - 1)]
  rw [walkR_rep_map 12 (by decide) (by decide) ho hw d12_ho (b*a - 1)
        (hw :: (List.replicate (a+b+1) hz ++ L)) [hz]]
  -- 段 7：撞空白回头，踩上最后一个 `hw`
  rw [TM.run_add (m := 1), run_one]
  rw [rep_cons_eq (b*a - 1) hw (List.replicate (a+b+1) hz ++ L)]
  rw [show b*a - 1 + 1 = b*a from Nat.sub_one_add_one_eq_of_pos hba]
  rw [rep_succ₀ hba hw, List.cons_append]
  try simp only [List.cons_append, List.append_assoc]
  rw [step_left 12 13 hz hz (by decide) (by decide) d12_hz hw
        (List.replicate (b*a - 1) hw ++ (List.replicate (a+b+1) hz ++ L)) []]
  -- 段 8：状态 13 左行过 `hw^{ba}`（停在倒数第二步）
  rw [List.replicate_succ, List.cons_append]
  rw [walkL_gen' 13 (by decide) (by decide) hw (List.replicate (b*a - 1) hw) hz
        (List.replicate (a+b) hz ++ L) (hz :: []) (b*a)
        (by simp only [List.length_replicate]; omega)
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact d13_hw
          rw [List.eq_of_mem_replicate hg]; exact d13_hw)]
  rfl

/-! ## 5. 主定理 -/

/-- **`mulU_hsafe`**：`mulU` 从 `hw^a ++ [hx] ++ hw^b ++ [hz]` 出发，
`mulSteps a b` **之前**的每一步都未停机（最后一步正好进 accept `9`）。 -/
theorem mulU_hsafe (a b : ℕ) (L : List ΓH) :
    ∀ j, j < mulSteps a b → ¬ mulU.halted (mulU.run j (entry a b L)) := by
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · -- `a = 0`
    subst ha0
    have hN : mulSteps 0 b = b + 2 := by simp [mulSteps]
    have hentry : entry 0 b L = cfH 0 L (hx :: (List.replicate b hw ++ [hz])) := by
      simp [entry, List.replicate_zero]
    have hpred : (mulU.run (b + 1) (entry 0 b L)).state = 30 := by
      rw [hentry]; exact zero_a_pred b L
    have h1 : (mulU.run (b + 1) (entry 0 b L)).state ≠ mulU.accept := by
      rw [hpred]; show (30 : ℕ) ≠ 9; decide
    have h2 : (mulU.run (b + 1) (entry 0 b L)).state ≠ mulU.reject := by
      rw [hpred]; show (30 : ℕ) ≠ 99; decide
    intro j hj
    rw [hN] at hj
    exact no_halt_upto mulU (entry 0 b L) (b + 1) h1 h2 j (by omega)
  · rcases Nat.eq_zero_or_pos b with hb0 | hb
    · -- `a ≥ 1`，`b = 0`
      subst hb0
      have hN : mulSteps a 0 = (a + 2) + zeroBSteps a := by
        rw [mulSteps, if_neg (by omega : ¬ a = 0), if_pos rfl]
      have hzb : 1 ≤ zeroBSteps a := by
        simp only [zeroBSteps, List.length_replicate]; omega
      have hcomp : mulU.run ((a + 2) + (zeroBSteps a - 1)) (entry a 0 L)
          = mulU.run (zeroBSteps a - 1) (S a 0 0 L) := by
        simp only [entry]
        rw [TM.run_add (m := a + 2), phase0 a 0 L ha]
      have hpred : (mulU.run ((a + 2) + (zeroBSteps a - 1)) (entry a 0 L)).state = 21 := by
        rw [hcomp]; exact zero_b_pred a L ha
      have h1 : (mulU.run ((a + 2) + (zeroBSteps a - 1)) (entry a 0 L)).state ≠ mulU.accept := by
        rw [hpred]; show (21 : ℕ) ≠ 9; decide
      have h2 : (mulU.run ((a + 2) + (zeroBSteps a - 1)) (entry a 0 L)).state ≠ mulU.reject := by
        rw [hpred]; show (21 : ℕ) ≠ 99; decide
      intro j hj
      rw [hN] at hj
      exact no_halt_upto mulU (entry a 0 L) ((a + 2) + (zeroBSteps a - 1)) h1 h2 j (by omega)
    · -- 一般：`a, b ≥ 1`
      have hfs : 1 ≤ finSteps a b := by
        rw [finSteps_eq a b ha hb]; omega
      have hN : mulSteps a b = (a + 2) + (loopChain a b 0 b + finSteps a b) := by
        rw [mulSteps, if_neg (by omega : ¬ a = 0), if_neg (by omega : ¬ b = 0)]
      have hcomp : mulU.run ((a + 2) + (loopChain a b 0 b + (finSteps a b - 1))) (entry a b L)
          = mulU.run (finSteps a b - 1) (S a b b L) := by
        simp only [entry]
        rw [TM.run_add (m := a + 2), TM.run_add (m := loopChain a b 0 b),
          phase0 a b L ha, loop_aux a b 0 L ha b (by omega)]
        simp only [Nat.zero_add]
      have hpred : (mulU.run ((a + 2) + (loopChain a b 0 b + (finSteps a b - 1))) (entry a b L)).state
          = 13 := by
        rw [hcomp]; exact finalize_pred a b L ha hb
      have h1 : (mulU.run ((a + 2) + (loopChain a b 0 b + (finSteps a b - 1))) (entry a b L)).state
          ≠ mulU.accept := by
        rw [hpred]; show (13 : ℕ) ≠ 9; decide
      have h2 : (mulU.run ((a + 2) + (loopChain a b 0 b + (finSteps a b - 1))) (entry a b L)).state
          ≠ mulU.reject := by
        rw [hpred]; show (13 : ℕ) ≠ 99; decide
      intro j hj
      rw [hN] at hj
      exact no_halt_upto mulU (entry a b L)
        ((a + 2) + (loopChain a b 0 b + (finSteps a b - 1))) h1 h2 j (by omega)

end MulUHsafe
end PvsNP
