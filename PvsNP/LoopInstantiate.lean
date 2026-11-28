import PvsNP.StepLoop
import PvsNP.RoundTM2Run

/-!
# S7c3：`stepLoop_run` 的首次真实例化 —— 真回合机 `roundTM2` × `q` 轮

外循环 `StepLoop.stepLoop_run` 只要求回合机 `R` 的两条「单轮规格」（`hsafeR` / `hR`）。
本文件把 `R` 换成 S7c2 的真回合机 `roundTM2 q q n' W g'`：它在墙右边
「改状态段 ▸ 走到分隔墙 ▸ 把当前格写成 `g'` 并右移头标 ▸ 走回墙」，左带（时钟区）原样不动。

带子布局（第 `i` 轮开始）：

```
CL n q i ‖ hs ‖ hz · ho^(q+1) · hz^n' ‖ hs ‖ (cell g')^i · headcell v_i · cell v_{i+1} · cellsOf …
```

关键选择 `q' := q`、`BL := hz^n'`：改完的状态段仍是 `ho^(q+1) ++ hz^n'`，**逐轮不变**
——这正是「多轮」能写成闭式的原因。

主定理 `loop_run_fixed`：`q` 轮跑完，整机停在 `decCtr.reject`（停机态），
表格前 `q` 格全写成 `g'`、头标停在第 `q` 格上，左带被步钟全部涂成 `ctxA` 并以 `hz` 收尾。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace LoopInst

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SetStateR
open PvsNP.HoldCfgH
open PvsNP.StepLoop
open PvsNP.Round2
open PvsNP.LoopWrap
open PvsNP.DecCtr

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

/-! ## 1. 表格读数：`v :: u :: tl → headcell v ++ cell u ++ cellsOf tl` -/

/-- 表格段的「从当前格开始」读数：`[v, u, …]` 读成 `headcell v ++ cell u ++ cellsOf …`。 -/
def tabFrom (W : ℕ) : List ℕ → List ΓH
  | v :: u :: tl => headcell W v ++ cell W u ++ cellsOf W tl
  | [v] => headcell W v
  | [] => []

theorem tabFrom_three (W v u : ℕ) (tl : List ℕ) :
    tabFrom W (v :: u :: tl) = headcell W v ++ cell W u ++ cellsOf W tl := rfl

/-- 两格起：`headcell u ++ cellsOf vsR`（`u` 后面可能空了）。 -/
theorem tabFrom_cons (W u : ℕ) (vsR : List ℕ) :
    tabFrom W (u :: vsR) = headcell W u ++ cellsOf W vsR := by
  cases vsR with
  | nil => simp [tabFrom, cellsOf]
  | cons w tl =>
    rw [tabFrom_three]
    rw [show cellsOf W (w :: tl) = cell W w ++ cellsOf W tl from by simp [cellsOf]]
    rw [List.append_assoc]

/-! ## 2. 起点状态与右带（第 `i` 轮开始） -/

/-- `roundTM2` 的起点状态（`R.start`，嵌套 `Sum.inl`）。 -/
abbrev st0 : Q1234 := Sum.inl (Sum.inl (Sum.inl StR.s0))


/-- **第 `i` 轮开始时整条右带**：状态段（`ho^(q+1) ++ hz^n'`，逐轮不变）、墙 `hs`、
已写的 `i` 个 `g'` 格、当前头格、表格剩余。 -/
def Rgt (q n' W g' : ℕ) (vals : List ℕ) (rest : List ΓH) (i : ℕ) : List ΓH :=
  hz :: (List.replicate (q + 1) ho
    ++ (List.replicate n' hz
      ++ (hs :: (cellsOf W (List.replicate i g') ++ tabFrom W (vals.drop i) ++ hm :: rest))))

/-- `i = 0`：干净形状（还没有任何格被改写）。 -/
theorem Rgt_zero (q n' W g' : ℕ) (vals : List ℕ) (rest : List ΓH) :
    Rgt q n' W g' vals rest 0
      = hz :: (List.replicate (q + 1) ho
          ++ (List.replicate n' hz ++ (hs :: (tabFrom W vals ++ hm :: rest)))) := by
  unfold Rgt
  simp [cellsOf]

/-! ## 3. 步数 -/

/-- 每轮步数（`round2_run` 的闭式，`|BL| = n'`、`|cellsL| = W·i`）。 -/
def roundCost2 (q n' W : ℕ) (i : ℕ) : ℕ :=
  (2 * q + 2 * q + 14) + 1 + (n' + q + 4) + 1
    + (2 * (W * i) + 2 * W + 5) + 1 + (n' + q + 4)

/-- `cellsOf W (g'^i)` 长度是 `W·i`（每格定宽 `W`）。 -/
theorem cellsOf_replicate_length (W g' : ℕ) (hg : g' + 2 ≤ W) (i : ℕ) :
    (cellsOf W (List.replicate i g')).length = W * i := by
  induction i with
  | zero => simp [cellsOf]
  | succ k ih =>
    rw [List.replicate_add, cellsOf_append, List.length_append, ih,
      show List.replicate 1 g' = [g'] from List.replicate_one, cellsOf_singleton,
      cell_length W g' hg, Nat.mul_succ]

/-- 已写区推进：`cellsOf (g'^i) ++ cell g' = cellsOf (g'^(i+1))`。 -/
theorem cellsOf_replicate_succ (W g' : ℕ) (i : ℕ) :
    cellsOf W (List.replicate (i + 1) g') = cellsOf W (List.replicate i g') ++ cell W g' := by
  rw [List.replicate_add, cellsOf_append,
    show List.replicate 1 g' = [g'] from List.replicate_one, cellsOf_singleton]

/-- 步数对齐：`roundCost2` 与 `round2_run` 陈述里的表达式一致。 -/
theorem costR_eq (q n' W g' i : ℕ) (hg : g' + 2 ≤ W) :
    roundCost2 q n' W i
      = (2 * q + 2 * q + 14) + 1 + (n' + q + 4) + 1
        + (2 * (cellsOf W (List.replicate i g')).length + 2 * W + 5) + 1 + (n' + q + 4) := by
  simp only [roundCost2, cellsOf_replicate_length W g' hg i]

/-! ## 4. 每轮的输入 / 输出形状 -/

/-- `vals.drop i` 至少两格时的分解。 -/
theorem drop_two {vals : List ℕ} {i : ℕ} (h : i + 2 ≤ vals.length) :
    ∃ v u tl, vals.drop i = v :: u :: tl := by
  have h2 : 2 ≤ (vals.drop i).length := by rw [List.length_drop]; omega
  cases hd : vals.drop i with
  | nil => rw [hd] at h2; simp at h2
  | cons v t =>
    cases t with
    | nil => rw [hd] at h2; simp at h2
    | cons u tl => exact ⟨v, u, tl, rfl⟩

/-- 第 `i` 轮的输入形状（`round2_run` 的左端）。 -/
theorem Rgt_at (q n' W g' : ℕ) (vals : List ℕ) (rest : List ΓH) (i v u : ℕ) (tl : List ℕ)
    (h1 : vals.drop i = v :: u :: tl) :
    Rgt q n' W g' vals rest i
      = hz :: (List.replicate (q + 1) ho
          ++ (List.replicate n' hz
            ++ (hs :: (cellsOf W (List.replicate i g') ++ headcell W v ++ cell W u
              ++ cellsOf W tl ++ hm :: rest)))) := by
  unfold Rgt
  rw [h1, tabFrom_three]
  simp only [List.append_assoc]

/-- 第 `i+1` 轮形状（`round2_run` 的右端：`v` 写成 `g'`，头标挪到 `u`）。 -/
theorem Rgt_succ (q n' W g' : ℕ) (vals : List ℕ) (rest : List ΓH) (i u : ℕ) (tl : List ℕ)
    (h2 : vals.drop (i + 1) = u :: tl) :
    Rgt q n' W g' vals rest (i + 1)
      = hz :: (List.replicate (q + 1) ho
          ++ (List.replicate n' hz
            ++ (hs :: (cellsOf W (List.replicate i g') ++ cell W g' ++ headcell W u
              ++ cellsOf W tl ++ hm :: rest)))) := by
  unfold Rgt
  rw [h2, tabFrom_cons, cellsOf_replicate_succ W g' i]
  simp only [List.append_assoc]

/-! ## 5. 主定理：`q` 轮 × 真回合 -/

/-- **S7c3 主定理**：`stepLoop_run` 用真回合机 `roundTM2 q q n' W g'` 实例化。

`q ≥ 2` 轮（`q' = q`、`BL = hz^n'`、表格 `vals` 至少 `q+1` 格）跑完：
* 整机停在 `decCtr.reject`（停机）；
* 左带：`hw^n ++ hs :: ctxA^q ++ [hz]`（步钟全部消费完）；
* 右带：状态段不变，表格前 `q` 格全写成 `g'`、头标停在第 `q` 格上。

步数 `Σ_{i<q-1} (m i + 1 + (2i+2n+8) + 1) + (m (q-1) + 1 + (2(q-1)+2n+8))`，
其中 `m i = roundCost2 q n' W i`。 -/
theorem loop_run_fixed (n q n' W g' : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hn' : q + 1 ≤ n')
    (vals : List ℕ) (hvals : ∀ v ∈ vals, v + 2 ≤ W) (hlenv : q + 1 ≤ vals.length)
    (rest : List ΓH) :
    (stepLoopTM (roundTM2 q q n' W g')).run
      (stepSum (roundCost n (roundCost2 q n' W)) (q - 1)
        + (roundCost2 q n' W (q - 1) + 1 + (2 * (q - 1) + 2 * n + 8)))
      ⟨Sum.inl st0, CL n q 0, hs, Rgt q n' W g' vals rest 0⟩
    = ⟨Sum.inr (decCtr.reject),
        List.replicate n hw ++ (hs :: (List.replicate q ctxA ++ [hz])), hs,
        Rgt q n' W g' vals rest q⟩ := by
  have hg2 : g' + 2 ≤ W := by omega
  refine stepLoop_run (R := roundTM2 q q n' W g') (roundTM2_blank q q n' W g') n q hn hq
    (Rgt q n' W g' vals rest) (roundCost2 q n' W) ?_ ?_
  · intro i hi j hj
    obtain ⟨v, u, tl, h1⟩ := drop_two (vals := vals) (i := i) (by omega)
    have hv : v + 2 ≤ W := hvals v (List.mem_of_mem_drop (by rw [h1]; simp))
    have hsafe := round2_not_halted q q n' W g' v u (List.replicate n' hz) (CL n q i)
      (List.replicate i g') tl rest (by simp) (by intro b hb; exact List.eq_of_mem_replicate hb)
      (by simpa using hn') hW hWg hv
    simp only [List.length_replicate] at hsafe
    rw [Rgt_at q n' W g' vals rest i v u tl h1]
    exact hsafe j (by rw [← costR_eq q n' W g' i hg2]; exact hj)
  · intro i hi
    obtain ⟨v, u, tl, h1⟩ := drop_two (vals := vals) (i := i) (by omega)
    have hv : v + 2 ≤ W := hvals v (List.mem_of_mem_drop (by rw [h1]; simp))
    have h2 : vals.drop (i + 1) = u :: tl := by
      rw [← List.drop_drop (i := 1) (j := i) (l := vals), h1]
      simp
    have key := round2_run q q n' W g' v u (List.replicate n' hz) (CL n q i)
      (List.replicate i g') tl rest (by simp) (by intro b hb; exact List.eq_of_mem_replicate hb)
      (by simpa using hn') hW hWg hv
    simp only [List.length_replicate, Nat.add_sub_cancel] at key
    rw [Rgt_at q n' W g' vals rest i v u tl h1,
      Rgt_succ q n' W g' vals rest i u tl h2,
      costR_eq q n' W g' i hg2]
    exact key

/-! ## 6. 端到端实测（`decide`） -/

set_option maxRecDepth 200000

/-- `roundCost2 2 1 3 0 = 50`、`roundCost2 2 1 3 1 = 56`（`q=2, n'=1, W=3`）。 -/
example : roundCost2 2 1 3 0 = 50 ∧ roundCost2 2 1 3 1 = 56 := by decide

/-- `q = 2, n = 1, n' = 1, W = 3`、表格 `[0,0,0]`：两轮共 131 步跑完，整机停机。
末态右带：前两格 `cell 0`、头标在第三格 `headcell 0`。 -/
example :
    (stepLoopTM (roundTM2 2 2 1 3 0)).run 131
      ⟨Sum.inl st0, CL 1 2 0, hs, Rgt 2 1 3 0 [0, 0, 0] [] 0⟩
    = ⟨Sum.inr (decCtr.reject),
        List.replicate 1 hw ++ (hs :: (List.replicate 2 ctxA ++ [hz])), hs,
        Rgt 2 1 3 0 [0, 0, 0] [] 2⟩ := by decide

/-- 前提自洽：`q=2, n=1, n'=3, W=3`、表格 `[0,1,0]` 是 `loop_run_fixed` 的**合法**实例
（`q+1 ≤ n'`、`q+1 ≤ |vals|` 都满足）。 -/
example :
    (stepLoopTM (roundTM2 2 2 3 3 0)).run
      (stepSum (roundCost 1 (roundCost2 2 3 3)) (2 - 1)
        + (roundCost2 2 3 3 (2 - 1) + 1 + (2 * (2 - 1) + 2 * 1 + 8)))
      ⟨Sum.inl st0, CL 1 2 0, hs, Rgt 2 3 3 0 [0, 1, 0] [] 0⟩
    = ⟨Sum.inr (decCtr.reject),
        List.replicate 1 hw ++ (hs :: (List.replicate 2 ctxA ++ [hz])), hs,
        Rgt 2 3 3 0 [0, 1, 0] [] 2⟩ :=
  loop_run_fixed 1 2 3 3 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    [0, 1, 0] (by intro v hv; simp at hv; omega) (by decide) []

/-- 同一实例的端到端 `decide`：`m 0 = 54`、`m 1 = 60`，总共 `66 + 73 = 139` 步。 -/
example :
    (stepLoopTM (roundTM2 2 2 3 3 0)).run 139
      ⟨Sum.inl st0, CL 1 2 0, hs, Rgt 2 3 3 0 [0, 1, 0] [] 0⟩
    = ⟨Sum.inr (decCtr.reject),
        List.replicate 1 hw ++ (hs :: (List.replicate 2 ctxA ++ [hz])), hs,
        Rgt 2 3 3 0 [0, 1, 0] [] 2⟩ := by decide

end LoopInst
end PvsNP

/-! ## 公理审计 -/

#print axioms PvsNP.LoopInst.tabFrom_cons
#print axioms PvsNP.LoopInst.Rgt_zero
#print axioms PvsNP.LoopInst.cellsOf_replicate_length
#print axioms PvsNP.LoopInst.costR_eq
#print axioms PvsNP.LoopInst.drop_two
#print axioms PvsNP.LoopInst.Rgt_at
#print axioms PvsNP.LoopInst.Rgt_succ
#print axioms PvsNP.LoopInst.loop_run_fixed
