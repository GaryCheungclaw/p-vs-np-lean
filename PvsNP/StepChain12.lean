import PvsNP.FindAndBack
import PvsNP.PhaseSafe
import PvsNP.Search5Run

/-!
# T3 · 阶段 1→2 串机：`readState ▸ (phaseFindHead ▸ backToSep)`

`FindAndBack.lean` 已经把「阶段 2 ▸ 阶段 4c」（找头 → 回锚点）串成一台，入口是**配置段第一个 `o`**
（单步机整段配置的起点）。本文件在它前面再接一段：

```
阶段 1   readState    ：读状态格（把 `o^(q+1)` 涂成 `x`），头停在分隔符 `s` 上
阶段 2   phaseFindHead：从 `s` 往右扫到「头格子」的 `x`
阶段 4c  backToSep    ：往左走回 `s`，右移一格站到格子区第一个符号上
```

串起来之后：

* 入口形状与 `StepPhase.readState_run_cfg` **逐字一致**
  （`⟨0, L, o, (encCfgW W q vs).tail ++ R⟩`）；
* 出口形状与 `FindAndBack.findAndBack_run` **同一形状**（差一个左上下文），下一阶段直接能吃：
  左边是 `s` + 状态格反序，头停在格子区第一个 `o`（锚点）上，
  右边是「格子区剩余部分 ++ 头格的 `x` ++ 尾部」；
* 步数写成各段之和：`(W+1) + 1 + (|A|·W+v+3) + 1 + (|A|·W+v+3)`。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace StepChain12

open PvsNP Lookup Lookup.CfgCodec StepPhase StepBack
open PvsNP.Search5Run (seq_round)

set_option maxHeartbeats 800000

/-- **阶段 1 ▸ (2 ▸ 4c)**：读状态 → 找头 → 回锚点（一台 `TM.seq` 机）。 -/
def phase12 : TM (Fin 4 ⊕ (Fin 3 ⊕ Fin 3)) ΓL :=
  StepPhase.readState.seq (StepPhase.phaseFindHead.seq StepBack.backToSep)

/-! ## 0. 入口带子的拆法 -/

/-- `encCfgW` 的尾巴（读头在状态格第一个 `o` 上时，右边的带子）。 -/
theorem encCfgW_tail_eq (W q : ℕ) (vs : List (ℕ × Bool)) :
    (encCfgW W q vs).tail
      = List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w)
        ++ s :: encCellsW W vs := by
  rw [encCfgW, encCellW, List.append_assoc]
  cases q with
  | zero => rfl
  | succ q' =>
    rw [show List.replicate (q' + 1 + 1) o = o :: List.replicate (q' + 1) o from by
      rw [List.replicate_succ]]
    simp

/-- 格子串按「非头格子 ++ 头格子 ++ 后面」拆开。 -/
theorem encCellsW_split (W v : ℕ) (A B : List (ℕ × Bool)) :
    encCellsW W (A ++ (v, true) :: B)
      = (encCellsW W A ++ List.replicate (v + 1) o)
        ++ x :: (List.replicate (W - (v + 2)) w ++ encCellsW W B) := by
  rw [encCellsW_append]
  simp [encCellsW, encHeadW, List.append_assoc]

theorem len_pre (W v : ℕ) (A : List (ℕ × Bool)) (hAW : ∀ p ∈ A, p.1 + 2 ≤ W) :
    (encCellsW W A ++ List.replicate (v + 1) o).length = A.length * W + (v + 1) := by
  rw [List.length_append, StepPhase.encCellsW_length W A hAW, List.length_replicate]

theorem len_tail_rev (W v : ℕ) (A : List (ℕ × Bool)) (hAW : ∀ p ∈ A, p.1 + 2 ≤ W) :
    (encCellsW W A ++ List.replicate (v + 1) o).tail.reverse.length = A.length * W + v := by
  have hpos : 0 < (encCellsW W A ++ List.replicate (v + 1) o).length := by
    rw [len_pre W v A hAW]; omega
  rw [List.length_reverse, List.length_tail, len_pre W v A hAW]
  omega

/-- 头格子之前的整段（`encCellsW W A ++ o^(v+1)`）里没有 `x`。 -/
theorem not_mem_x_pre (W v : ℕ) (A : List (ℕ × Bool)) (hA : ∀ p ∈ A, p.2 = false) :
    x ∉ encCellsW W A ++ List.replicate (v + 1) o :=
  StepPhase.not_mem_x_append (StepPhase.not_mem_x_encCellsW W A hA)
    (StepPhase.not_mem_x_replicate (n := v + 1) (c := o) (by decide))

/-! ## 1. 主定理 -/

/-- **阶段 1→2 串机**（入口与 `readState_run_cfg` 逐字一致）。

`vs = A ++ (v, true) :: B`：`A` 是头格前面的格子、`(v,true)` 是头格子、`B` 是后面的格子。
读完状态格之后头停在 `s` 上，再找头、回锚点，最后站在格子区第一个符号 `o` 上
（`s` 就在左边紧邻格），右边是 `x :: w^(W-(v+2)) ++ encCellsW W B ++ R`。 -/
theorem phase12_run_cfg (W q v : ℕ) (hq : q + 2 ≤ W) (_hv : v + 2 ≤ W)
    (A B : List (ℕ × Bool)) (hA : ∀ p ∈ A, p.2 = false)
    (hAW : ∀ p ∈ A, p.1 + 2 ≤ W) (_hBW : ∀ p ∈ B, p.1 + 2 ≤ W)
    (L R : List ΓL) :
    (phase12).run ((W + 1) + 1 + (A.length * W + v + 3) + 1 + (A.length * W + v + 3))
        ⟨Sum.inl (0 : Fin 4), L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 3)),
          s :: (List.replicate (W - (q + 2)) w ++ z :: (List.replicate (q + 1) x ++ L)), o,
          (encCellsW W A ++ List.replicate (v + 1) o).tail
            ++ x :: (List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R)⟩ := by
  set L' : List ΓL := List.replicate (W - (q + 2)) w ++ z :: (List.replicate (q + 1) x ++ L)
    with hL'
  set pre : List ΓL := encCellsW W A ++ List.replicate (v + 1) o with hpre
  set rest : List ΓL := List.replicate (W - (v + 2)) w ++ encCellsW W B with hrest
  have hvs : encCellsW W (A ++ (v, true) :: B) = pre ++ x :: rest := by
    rw [hpre, hrest]
    exact encCellsW_split W v A B
  -- 阶段 1：读状态，停在 `s` 上
  have h1 : StepPhase.readState.run (W + 1)
      ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩
      = ⟨2, L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩ := by
    simpa only [hL'] using
      StepPhase.readState_run_cfg W q hq (A ++ (v, true) :: B) L R
  have h1s : ∀ i < W + 1,
      (StepPhase.readState.run i
        ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state ≠ (2 : Fin 4) ∧
      (StepPhase.readState.run i
        ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state ≠ (3 : Fin 4) := by
    intro i hi
    have h := PhaseSafe.readState_run_state W q hq L
      (encCellsW W (A ++ (v, true) :: B) ++ R) i (by omega)
    simpa only [encCfgW_tail_eq, List.append_assoc, List.cons_append] using h
  -- 阶段 2：从 `s` 扫到头格子的 `x`
  have hx : x ∉ pre := by
    rw [hpre]
    exact not_mem_x_pre W v A hA
  have h2in : encCellsW W (A ++ (v, true) :: B) ++ R = pre ++ x :: (rest ++ R) := by
    rw [hvs, List.append_assoc]
    rfl
  have h2 : StepPhase.phaseFindHead.run (pre.length + 2)
      ⟨0, L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩
      = ⟨1, pre.reverse ++ s :: L', x, rest ++ R⟩ := by
    rw [h2in]
    exact StepPhase.phaseFindHead_run_generic pre (rest ++ R) L' s (by decide) hx
  have h2s : ∀ i < pre.length + 2,
      (StepPhase.phaseFindHead.run i
        ⟨0, L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩).state ≠ (1 : Fin 3) ∧
      (StepPhase.phaseFindHead.run i
        ⟨0, L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩).state ≠ (2 : Fin 3) := by
    intro i hi
    rw [h2in]
    exact PhaseSafe.phaseFindHead_run_state pre (rest ++ R) L' s i (by decide) hx (by omega)
  -- 阶段 4c：回锚点
  have hpre_cons : pre = o :: pre.tail := by
    rw [hpre]
    exact FindAndBack.encCellsW_head_o W A v hA
  have hshape : pre.reverse ++ s :: L' = pre.tail.reverse ++ o :: s :: L' := by
    rw [hpre_cons, List.reverse_cons]
    simp [List.append_assoc]
  have hsA : ∀ c ∈ pre.tail.reverse, c ≠ s := by
    rw [hpre]
    exact FindAndBack.s_not_mem_tail_reverse W A v
  have h3 : StepBack.backToSep.run (pre.tail.reverse.length + 3)
      ⟨0, pre.reverse ++ s :: L', x, rest ++ R⟩
      = ⟨1, s :: L', o, pre.tail.reverse.reverse ++ x :: (rest ++ R)⟩ := by
    rw [hshape]
    exact StepBack.backToSep_run pre.tail.reverse o L' (rest ++ R) x hsA (by decide) (by decide)
  have h3s : ∀ i < pre.tail.reverse.length + 3,
      (StepBack.backToSep.run i ⟨0, pre.reverse ++ s :: L', x, rest ++ R⟩).state ≠ 1 ∧
      (StepBack.backToSep.run i ⟨0, pre.reverse ++ s :: L', x, rest ++ R⟩).state ≠ 2 := by
    intro i hi
    rw [hshape]
    exact BackSafe.backToSep_run_state pre.tail.reverse o L' (rest ++ R) x hsA (by decide) (by decide)
      i (by omega)
  -- 阶段 2 ▸ 4c（一台 `phaseFindHead.seq backToSep`）
  obtain ⟨hNrun, hNsafe⟩ :=
    seq_round StepPhase.phaseFindHead StepBack.backToSep rfl
      ⟨(0 : Fin 3), L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩ (pre.length + 2)
      ⟨(1 : Fin 3), pre.reverse ++ s :: L', x, rest ++ R⟩ h2 h2s rfl
      (pre.tail.reverse.length + 3)
      ⟨(1 : Fin 3), s :: L', o, pre.tail.reverse.reverse ++ x :: (rest ++ R)⟩ h3 h3s
  -- 阶段 1 ▸ 上述整台
  have hfin : phase12.run
      ((W + 1) + 1 + ((pre.length + 2) + 1 + (pre.tail.reverse.length + 3)))
      ⟨Sum.inl (0 : Fin 4), L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 3)), s :: L', o,
          pre.tail.reverse.reverse ++ x :: (rest ++ R)⟩ :=
    (seq_round StepPhase.readState (StepPhase.phaseFindHead.seq StepBack.backToSep) rfl
      ⟨(0 : Fin 4), L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩ (W + 1)
      ⟨(2 : Fin 4), L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩ h1 h1s rfl
      ((pre.length + 2) + 1 + (pre.tail.reverse.length + 3))
      ⟨Sum.inr (1 : Fin 3), s :: L', o, pre.tail.reverse.reverse ++ x :: (rest ++ R)⟩
      hNrun hNsafe).1
  rw [show (W + 1) + 1 + (A.length * W + v + 3) + 1 + (A.length * W + v + 3)
      = (W + 1) + 1 + ((pre.length + 2) + 1 + (pre.tail.reverse.length + 3)) from by
    rw [hpre, len_pre W v A hAW, len_tail_rev W v A hAW]
    ring]
  rw [hfin, List.reverse_reverse]

/-! ## 2. 具体验算（`W = 2`、`q = 0`、`v = 0`、表 `[(0,true)]`、11 步）

`encCfgW 2 0 [(0,true)] = [o, z, s, o, x]`，尾巴是 `[z, s, o, x]`：

* 阶段 1（3 步）：`o` 涂成 `x`，走过 `z`，停在 `s`（`w^(W-(q+2)) = w^0`）；
* 阶段 2（3 步）：从 `s` 往右扫过 `pre = [o]`，停在头格子的 `x`；
* 阶段 4c（3 步）：退回 `s`、右移一格站到 `o` 上，右边只剩 `x`。

合计 `3 + 1 + 3 + 1 + 3 = 11` 步（与定理里的 `(|A|·W+v+3)` 一致）。 -/
example : (phase12).run 11
    ⟨Sum.inl (0 : Fin 4), [], o, [z, s, o, x]⟩
    = ⟨Sum.inr (Sum.inr (1 : Fin 3)), [s, z, x], o, [x]⟩ := by decide

end StepChain12
end PvsNP

#print axioms PvsNP.StepChain12.encCfgW_tail_eq
#print axioms PvsNP.StepChain12.phase12_run_cfg
