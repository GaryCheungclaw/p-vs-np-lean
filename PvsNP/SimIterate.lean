import PvsNP.SimRel

/-!
# D4b2 多轮迭代到停机

`SimRel` 只证了「一轮 = `M` 走一步」。本文件把它拼成**一条完整的仿真**：

* `costOf`：单轮步数的闭式（与 `stepDyn_run_right` / `stepDyn_run_stay` /
  `stepDyn_run_left` 的步数表达式逐字一致），以及三条 `costOf_eq_right` /
  `costOf_eq_stay` / `costOf_eq_left`（`rfl` 级，后面全靠它转）；
* `StepOk`：一轮的几何前提（未停机、符号宽度、`P` 够长、左右带非空），
  打包成一条 `Prop`，迭代时对轨迹逐点供给；
* `sim_round`：一轮推进（`costOf` 步后 `entry` 态按 `M.run 1` 前进、`Rep` 保持）；
* `sim_iterate`：`n` 轮迭代，步数是 `∑ costOf`；
* `sim_halts`：最终定理 —— 被仿真机跑 `n` 步进 accept/reject ⇒ 本机跑
  `ΣcostOf + 1` 步停在 `.halt`，带子仍是该配置的编码。

## 不变量 `P`

编码里的补零个数 `n'` 每轮都变（`n' ↦ n' + q − q'`），但

```
P := n' + q
```

**不变**。所以本文件一律用 `P` 参数化：`Rep W (P - c.state.val) c L1 T`、
`stepDynTM M dflt W 0`（`n'` 参数在 `δ` 里根本不用，见 `stepDynTM_nirrel`）。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SimIterate

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.RoundDyn
open PvsNP.StepDyn
open PvsNP.SimRel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

variable {k K : ℕ}

/-! ## 1. 单轮成本闭式 -/

/-- 左带最靠读头那一格的值（`Rep` 下它一定是 `Fin` 转来的，空带时记 `0`，用不上）。 -/
def leftHead (c : Cfg (Fin k) (Fin K)) : ℕ :=
  match c.left with
  | [] => 0
  | w :: _ => w.val

/-- 右带最靠读头那一格的值。 -/
def rightHead (c : Cfg (Fin k) (Fin K)) : ℕ :=
  match c.right with
  | [] => 0
  | u :: _ => u.val

/-- **单轮成本**：`stepDynTM` 从 `entry c.state c.head` 跑完一轮的步数。

`P` 是状态段总长不变量 `P = n' + c.state.val`（`n'` 是编码里的补零个数），所以编码的
`n'` 参数写作 `P - c.state.val`。三段共用项记 `t1`/`t2`/`t4`，方向只改 `t3`/`t5`。 -/
def costOf (W P : ℕ) (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K)) : ℕ :=
  let q := c.state.val
  let d := (M.δ c.state c.head).2.2
  let gv := (M.δ c.state c.head).2.1.val
  let t1 := 1 + (2 * q + 2 * (M.δ c.state c.head).1.val + 14) + 1
  let t2 := (P - q) + q + 4 + 1
  let t3 := 2 * (cellsOf W (lc c)).length + 2 * W
    + (match d with | Dir.right => 5 | _ => 4) + 1
  let t4 := (P - q) + q + 4 + 1
  let t5 := (match d with
        | Dir.right =>
            2 * ((P - q) + q + 2) + 2 * (cellsOf W (lc c ++ [gv])).length + 2 * rightHead c
        | Dir.stay =>
            2 * ((P - q) + q + 2) + 2 * (cellsOf W (lc c)).length + 2 * gv
        | Dir.left =>
            2 * ((P - q) + q + 2)
              + 2 * (cellsOf W (((c.left.tail).map Fin.val).reverse)).length + 2 * leftHead c)
    + 10 + 1
  t1 + (t2 + (t3 + (t4 + t5)))

/-- `costOf` 在 `right` 方向就是 `stepDyn_run_right` 的步数（逐字一致）。 -/
theorem costOf_eq_right (W P : ℕ) (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (q' : Fin k) (g' : Fin K) (hd : M.δ c.state c.head = (q', g', Dir.right)) :
    costOf W P M c
      = ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
        + ((((P - c.state.val) + c.state.val + 4) + 1)
          + (((2 * (cellsOf W (lc c)).length + 2 * W + 5) + 1)
            + ((((P - c.state.val) + c.state.val + 4) + 1)
              + (2 * ((P - c.state.val) + c.state.val + 2)
                + 2 * (cellsOf W (lc c ++ [g'.val])).length
                + 2 * rightHead c + 10 + 1))))) := by
  simp only [costOf, hd]

/-- `costOf` 在 `stay` 方向就是 `stepDyn_run_stay` 的步数。 -/
theorem costOf_eq_stay (W P : ℕ) (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (q' : Fin k) (g' : Fin K) (hd : M.δ c.state c.head = (q', g', Dir.stay)) :
    costOf W P M c
      = ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
        + ((((P - c.state.val) + c.state.val + 4) + 1)
          + (((2 * (cellsOf W (lc c)).length + 2 * W + 4) + 1)
            + ((((P - c.state.val) + c.state.val + 4) + 1)
              + (2 * ((P - c.state.val) + c.state.val + 2)
                + 2 * (cellsOf W (lc c)).length
                + 2 * g'.val + 10 + 1))))) := by
  simp only [costOf, hd]

/-- `costOf` 在 `left` 方向就是 `stepDyn_run_left` 的步数（左格数按 `lc c` 计，
即 `stepDyn_run_left` 里要补上被走出的那一格 `w`）。 -/
theorem costOf_eq_left (W P : ℕ) (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (q' : Fin k) (g' : Fin K) (w : Fin K) (ls : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.left)) (hl : c.left = w :: ls) :
    costOf W P M c
      = ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
        + ((((P - c.state.val) + c.state.val + 4) + 1)
          + (((2 * (cellsOf W (lc c)).length + 2 * W + 4) + 1)
            + ((((P - c.state.val) + c.state.val + 4) + 1)
              + (2 * ((P - c.state.val) + c.state.val + 2)
                + 2 * (cellsOf W ((ls.map Fin.val).reverse)).length
                + 2 * w.val + 10 + 1))))) := by
  simp only [costOf, hd, hl, List.tail_cons, leftHead]

/-! ## 2. 机器实例与 `n'` 无关 -/

/-- `stepDynTM` 的 `n'` 参数不进 `δ`，所以同一个 `M` 的任何两个实例都是同一台机器。 -/
theorem stepDynTM_nirrel (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W a b : ℕ) :
    stepDynTM M dflt W a = stepDynTM M dflt W b := rfl

/-- 由此 `run` 也可以随便换 `n'`。 -/
theorem stepDynTM_run_nirrel (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W a b : ℕ)
    (t : ℕ) (cfg : Cfg (StR k K) ΓH) :
    (stepDynTM M dflt W a).run t cfg = (stepDynTM M dflt W b).run t cfg := rfl

/-! ## 3. 一轮的几何前提 -/

/-- 一轮跑得通的几何前提（迭代时对轨迹逐点供给）。

* `hq1`/`hq2`：被仿真机未停机（闸门不开，才会跑整轮）；
* `hWg`：写回的新符号塞得进一格（`+3` 是格内头部/尾部的余量）；
* `hv`：当前头格符号塞得下；
* `he`：状态段够长 —— 编码里 `n' = P - c.state.val`，新状态段要放得下 `q'.val + 1` 个 `ho`；
* `hr`/`hl`：右带、左带都至少有一格（`move` 的 `right`/`left` 分支要用），
  且这两格的值塞得下；`left` 还要左带**再往里**至少有一格（`Rep` 的左格区不能空）。 -/
structure StepOk (M : TM (Fin k) (Fin K)) (W P : ℕ) (c : Cfg (Fin k) (Fin K)) : Prop where
  hq1 : c.state ≠ M.accept
  hq2 : c.state ≠ M.reject
  hWg : (M.δ c.state c.head).2.1.val + 3 ≤ W
  hv : c.head.val + 2 ≤ W
  he : (M.δ c.state c.head).1.val + 1 ≤ P - c.state.val
  hr : ∃ (u : Fin K) (rs : List (Fin K)), c.right = u :: rs ∧ u.val + 2 ≤ W
  hl : ∃ (w : Fin K) (ls : List (Fin K)), c.left = w :: ls ∧ w.val + 2 ≤ W
        ∧ (ls.map Fin.val).reverse ≠ []

/-! ## 4. 一轮推进 = `costOf` 步 -/

/-- **一轮推进**：`costOf` 步后 `entry` 态按 `M.run 1` 前进、`Rep` 保持（`n'` 用 `P - q`）。 -/
theorem sim_round (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH)
    (hrep : Rep W (P - c.state.val) c L1 T)
    (hW : 2 ≤ W) (hok : StepOk M W P c) :
    ∃ T' : List ΓH,
      Rep W (P - (M.run 1 c).state.val) (M.run 1 c) L1 T' ∧
      (stepDynTM M dflt W (P - c.state.val)).run (costOf W P M c)
        ⟨StR.entry c.state c.head, L1, hs, T⟩
      = ⟨StR.entry (M.run 1 c).state (M.run 1 c).head, L1, hs, T'⟩ := by
  rcases hd : M.δ c.state c.head with ⟨q', g', d⟩
  have hWg : g'.val + 3 ≤ W := by
    have h := hok.hWg
    rw [hd] at h
    exact h
  have he : q'.val + 1 ≤ P - c.state.val := by
    have h := hok.he
    rw [hd] at h
    exact h
  have hnh : ¬ M.halted c := by
    unfold TM.halted
    rintro (h | h)
    · exact hok.hq1 h
    · exact hok.hq2 h
  have hPn : (P - c.state.val) + c.state.val = P := by have := hok.he; omega
  cases d
  · -- `left`
    obtain ⟨u, rs, hr, hu⟩ := hok.hr
    obtain ⟨w, ls, hl, hw, hne0⟩ := hok.hl
    have hrun : M.run 1 c = ⟨q', ls, w, g' :: c.right⟩ :=
      run_one_left M c hnh q' g' w ls hd hl
    obtain ⟨T', hrep', heq⟩ :=
      rep_round_left M dflt W (P - c.state.val) c L1 T hrep hok.hq1 hok.hq2 q' g' u w rs ls
        hd hr hl hW hWg hok.hv hu hw hne0 he
    refine ⟨T', ?_, ?_⟩
    · simpa [hPn, hrun] using hrep'
    · simpa [costOf_eq_left W P M c q' g' w ls hd hl, hrun] using heq
  · -- `right`
    obtain ⟨u, rs, hr, hu⟩ := hok.hr
    have hrun : M.run 1 c = ⟨q', g' :: c.left, u, rs⟩ :=
      run_one_right M c hnh q' g' u rs hd hr
    obtain ⟨T', hrep', heq⟩ :=
      rep_round_right M dflt W (P - c.state.val) c L1 T hrep hok.hq1 hok.hq2 q' g' u rs
        hd hr hW hWg hok.hv hu he
    refine ⟨T', ?_, ?_⟩
    · simpa [hPn, hrun] using hrep'
    · simpa [costOf_eq_right W P M c q' g' hd, hrun, rightHead, hr] using heq
  · -- `stay`
    obtain ⟨u, rs, hr, hu⟩ := hok.hr
    have hrun : M.run 1 c = ⟨q', c.left, g', c.right⟩ :=
      run_one_stay M c hnh q' g' hd
    obtain ⟨T', hrep', heq⟩ :=
      rep_round_stay M dflt W (P - c.state.val) c L1 T hrep hok.hq1 hok.hq2 q' g' u rs
        hd hr hW hWg hok.hv hu he
    refine ⟨T', ?_, ?_⟩
    · simpa [hPn, hrun] using hrep'
    · simpa [costOf_eq_stay W P M c q' g' hd, hrun] using heq

/-! ## 5. `n` 轮迭代 -/

/-- **`n` 轮迭代**：本机跑 `Σ_{i<n} costOf(M.run i c)` 步后，`entry` 态是 `M.run n c`，
带子仍是它的编码（`Rep` 保持）。

几何前提 `hok` 沿轨迹逐点供给（每一轮自己的非停机/宽度/长度条件）。 -/
theorem sim_iterate (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH) :
    ∀ n : ℕ, Rep W (P - c.state.val) c L1 T → 2 ≤ W →
      (∀ i < n, StepOk M W P (M.run i c)) →
      ∃ T' : List ΓH,
        Rep W (P - (M.run n c).state.val) (M.run n c) L1 T' ∧
        (stepDynTM M dflt W (P - c.state.val)).run
          (∑ i ∈ Finset.range n, costOf W P M (M.run i c))
          ⟨StR.entry c.state c.head, L1, hs, T⟩
        = ⟨StR.entry (M.run n c).state (M.run n c).head, L1, hs, T'⟩ := by
  intro n
  induction n with
  | zero =>
      intro hrep hW hok
      exact ⟨T, hrep, by simp [TM.run]⟩
  | succ n ih =>
      intro hrep hW hok
      obtain ⟨Tn, hrepn, heqn⟩ := ih hrep hW (fun i hi => hok i (by omega))
      obtain ⟨T', hrep', heq'⟩ :=
        sim_round M dflt W P (M.run n c) L1 Tn hrepn hW (hok n (by omega))
      refine ⟨T', ?_, ?_⟩
      · rw [show M.run (n + 1) c = M.run 1 (M.run n c) from TM.run_add M n 1 c]
        exact hrep'
      · rw [Finset.sum_range_succ,
          TM.run_add (M := stepDynTM M dflt W (P - c.state.val))]
        rw [heqn]
        rw [show M.run (n + 1) c = M.run 1 (M.run n c) from TM.run_add M n 1 c]
        rw [stepDynTM_run_nirrel M dflt W (P - c.state.val) (P - (M.run n c).state.val)]
        exact heq'

/-! ## 6. 终局：跑进 accept/reject 就停在 `.halt` -/

/-- **最终定理（单步仿真到停机）**：被仿真机 `M` 从 `c` 跑 `n` 步进 accept 或 reject
（前 `n` 步都没停），则本机 `stepDynTM` 跑 `Σ_{i<n} costOf(M.run i c) + 1` 步后停在
`.halt`，带子仍是 `M.run n c` 的编码（就是 `sim_iterate` 给的那条 `T'`）。 -/
theorem sim_halts (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH) (n : ℕ)
    (hrep : Rep W (P - c.state.val) c L1 T)
    (hW : 2 ≤ W) (hok : ∀ i < n, StepOk M W P (M.run i c))
    (hstop : (M.run n c).state = M.accept ∨ (M.run n c).state = M.reject) :
    ∃ T_final : List ΓH,
      (stepDynTM M dflt W (P - c.state.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i c)) + 1)
        ⟨StR.entry c.state c.head, L1, hs, T⟩
      = ⟨StR.halt, L1, hs, T_final⟩ := by
  obtain ⟨Tn, hrepn, heqn⟩ := sim_iterate M dflt W P c L1 T n hrep hW hok
  refine ⟨Tn, ?_⟩
  rw [TM.run_add (M := stepDynTM M dflt W (P - c.state.val))]
  rw [heqn]
  rw [stepDynTM_run_nirrel M dflt W (P - c.state.val) (P - (M.run n c).state.val)]
  exact stepDyn_run_halt M dflt W (P - (M.run n c).state.val) (M.run n c).state
    (M.run n c).head L1 Tn hstop

/-! ## 7. 单轮成本的线性界 -/

/-- 每个值都塞得进一格 ⇒ 格区总长就是 `W × 格数`。 -/
theorem cellsOf_length (W : ℕ) (vs : List ℕ) (h : ∀ v ∈ vs, v + 2 ≤ W) :
    (cellsOf W vs).length = W * vs.length := by
  induction vs with
  | nil => simp [cellsOf]
  | cons a t ih =>
      have ha : a + 2 ≤ W := h a (by simp)
      have ht : ∀ v ∈ t, v + 2 ≤ W := fun v hv => h v (by simp [hv])
      rw [cellsOf_cons, List.length_append, cell_length W a ha, ih ht, List.length_cons]
      ring

/-- 左格区的格数 × 格宽。 -/
theorem cellsOf_lc_length (W : ℕ) (c : Cfg (Fin k) (Fin K))
    (h : ∀ v ∈ lc c, v + 2 ≤ W) :
    (cellsOf W (lc c)).length = W * c.left.length := by
  rw [cellsOf_length W _ h, lc, List.length_reverse, List.length_map]

/-- 左格区末尾再添一格（新写的符号）后的总长。 -/
theorem cellsOf_lc_snoc_length (W : ℕ) (c : Cfg (Fin k) (Fin K)) (g : ℕ)
    (h : ∀ v ∈ lc c, v + 2 ≤ W) (hg : g + 2 ≤ W) :
    (cellsOf W (lc c ++ [g])).length = W * c.left.length + W := by
  have hmem : ∀ v ∈ lc c ++ [g], v + 2 ≤ W := by
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact h v h1
    · have : v = g := by simpa using h2
      rw [this]; exact hg
  rw [cellsOf_length W _ hmem, List.length_append, List.length_cons, List.length_nil,
    lc, List.length_reverse, List.length_map]
  ring

/-- 右带最靠读头那格的值不超过 `K`。 -/
theorem rightHead_le (c : Cfg (Fin k) (Fin K)) : rightHead c ≤ K := by
  obtain ⟨s, l, a, r⟩ := c
  cases r with
  | nil => simp [rightHead]
  | cons u t =>
      simp only [rightHead]
      exact Nat.le_of_lt u.isLt

/-- 左带最靠读头那格的值不超过 `K`。 -/
theorem leftHead_le (c : Cfg (Fin k) (Fin K)) : leftHead c ≤ K := by
  obtain ⟨s, l, a, r⟩ := c
  cases l with
  | nil => simp [leftHead]
  | cons w t =>
      simp only [leftHead]
      exact Nat.le_of_lt w.isLt

/-- `lc c` 去掉最靠读头那一格后，格区总长不超过 `W × 左带格数`（`c.left` 空时为 `0`）。 -/
theorem cellsOf_tail_lc_length (W : ℕ) (c : Cfg (Fin k) (Fin K))
    (h : ∀ v ∈ lc c, v + 2 ≤ W) :
    (cellsOf W (((c.left.tail).map Fin.val).reverse)).length ≤ W * c.left.length := by
  obtain ⟨s, l, a, r⟩ := c
  cases l with
  | nil => simp [cellsOf]
  | cons w ls =>
      have hmem : ∀ v ∈ (ls.map Fin.val).reverse, v + 2 ≤ W := by
        intro v hv
        apply h
        simp only [lc, List.map_cons, List.reverse_cons]
        exact List.mem_append.mpr (Or.inl hv)
      simp only [List.tail_cons]
      rw [cellsOf_length W _ hmem, List.length_reverse, List.length_map, List.length_cons]
      exact Nat.mul_le_mul_left W (by omega)

/-- **单轮成本的线性界**：`P`、左带格数、格宽、状态数、字母表大小决定。

（`P` 是状态段总长不变量；`hlc` 说左带每格的值都塞得下；`hgv` 说这轮要写的符号塞得下。） -/
theorem costOf_le (M : TM (Fin k) (Fin K)) (W P : ℕ) (c : Cfg (Fin k) (Fin K))
    (hW : 2 ≤ W) (hqP : c.state.val ≤ P)
    (hlc : ∀ v ∈ lc c, v + 2 ≤ W)
    (hgv : (M.δ c.state c.head).2.1.val + 2 ≤ W) :
    costOf W P M c ≤ 6 * P + 4 * (W * c.left.length) + 4 * W + 2 * k + 2 * K + 47 := by
  rcases hd : M.δ c.state c.head with ⟨q', g', d⟩
  have hgv' : g'.val + 2 ≤ W := by
    have h := hgv
    rw [hd] at h
    exact h
  have hPs : (P - c.state.val) + c.state.val = P := Nat.sub_add_cancel hqP
  have hqk : q'.val ≤ k := by have := q'.isLt; omega
  have hK : g'.val ≤ K := by have := g'.isLt; omega
  have hL : (cellsOf W (lc c)).length = W * c.left.length := cellsOf_lc_length W c hlc
  cases d
  · -- `left`
    simp only [costOf, hd]
    have hLt := cellsOf_tail_lc_length W c hlc
    have hwv := leftHead_le (k := k) (K := K) c
    rw [hPs, hL]
    omega
  · -- `right`
    rw [costOf_eq_right W P M c q' g' hd, hPs, hL,
      cellsOf_lc_snoc_length W c g'.val hlc hgv']
    have hrH := rightHead_le (k := k) (K := K) c
    omega
  · -- `stay`
    rw [costOf_eq_stay W P M c q' g' hd, hPs, hL]
    omega

/-! ## 8. 实测：`costOf` 的数值 + 端到端一步 -/

open PvsNP.StepDyn in
/-- `demoM`（读什么都 `(1, 0, right)`，`accept = reject = 1`）、`q = 0`、左带空、右带 `[0]`、
`W = 4`、`P = 3` 时 `costOf = 18 + 8 + 14 + 8 + 29 = 77`。 -/
example : costOf 4 3 PvsNP.StepDyn.demoM (⟨0, [], 0, [0]⟩ : Cfg (Fin 2) (Fin 2)) = 77 := by
  set_option maxRecDepth 100000 in
  decide

open PvsNP.StepDyn in
/-- **端到端**：`costOf` 步之后机器真的回到 `entry`，且带子就是「`M` 走了一步」的编码
（`q = 0 → q' = 1`、头往右挪一格）。 -/
example :
    (stepDynTM PvsNP.StepDyn.demoM 0 4 3).run (costOf 4 3 PvsNP.StepDyn.demoM (⟨0, [], 0, [0]⟩ : Cfg (Fin 2) (Fin 2)))
      ⟨StR.entry 0 0, [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 3 hz
          ++ (hs :: ([] ++ headcell 4 0 ++ cell 4 0 ++ [] ++ hm :: []))))⟩
    = ⟨StR.entry 1 0, [], hs,
        hz :: (List.replicate 2 ho ++ (List.replicate (3 + 0 - 1) hz
          ++ (hs :: ([] ++ cell 4 0 ++ headcell 4 0 ++ [] ++ hm :: []))))⟩ := by
  set_option maxRecDepth 100000 in
  decide

end SimIterate
end PvsNP
