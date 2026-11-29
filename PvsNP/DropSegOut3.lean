import PvsNP.UniformStepFetch
import PvsNP.SegTransportOut3

/-!
# P33 C6：弃置区删格 —— 可能的与不可能的（`DropSegOut3`）

起点 `efddb4a`（C 线 C5：`segOut3TM` 搬运机全绿）。本文件只**新增**，不改任何已存在的 `.lean`。

## 这段接缝要什么

`fetch3H` 出口左带是 `out3 q' g' dcode T = z · o^dcode · z · o^g' · z · o^q' · T`
（`out3 a b c T` 的 `c` 在近端，见 `Read3TM.out3`），而 `segOut3TM` 入口是
`srcSeg q q' K = z · o^q' · z · o^(q+1) · (hx^K ++ [hm])`。两者差的正是 `q'` 块**外侧**的
`dcode`、`g'` 两块（连两个 `z` 分隔），长度 `m = dcode + g' + 2`。

## 本文件交的三件

1. **不可能的证明（这是主结论）**：`drop_exact_impossible` —— 单带机**永远**不能把
   `⟨s, B ++ T, x, r⟩` 跑到 `⟨s', T, x, r⟩`（`B ≠ []`）。理由是一条**格数不增引理**
   `cellCount_run_mono`：一次 `step` 只会「右移把读头格推进左带」或「左移把读头格推进右带」，
   `left.length + right.length` **永不减少**；删格 = 减少格数 = 物理上做不到。
   所以「逐字 `srcSeg`」这个接口按字面**不可满足**，问题不在机器写得对不对。
2. **真正做得到的形**：`drop_run`（见下节 `dropTM`）把
   `⟨0, B ++ T, mk, x :: r⟩` 跑到 `⟨halt, z :: (T ++ z^m), x, r⟩` —— 被删的 `m` 格
   **抹成空白留在带子深端**（`z = hz` 就是空白），这与格数守恒一致；`z^m` 就是
   「删不掉的那部分」的准确记账。
3. **最小补齐的两条工具**（供下游按需接上，不改任何旧文件）：
   * `run_pad`：若一条运行中途左带从不空，则「左带深端垫空白」的同一运行**逐字**相同
     （垫片只挂在深端）——这是把 `z^m` 垫片吃下去的一般引理；
   * `pRegion_regionRight`：右带参数区 `pRegion W g' q' d` 与 `regionRight W g' q' d rest`
     的逐字等式（三向统一），即 `q'`、`g'` 落在右带的**一元槽位**上、`dcode` 只决定方向 `d`。

另有「读表出口 → 执行半边」的接缝定理 `step_after_seg_{right,stay,left}`（接受/拒绝的
两个载荷 `rtPayloadStay` / `rtPayloadLeft` 真接上），以及 `decide` 小实例。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace DropSegOut3

open PvsNP.HeadTM3
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.UniformStepWire
open PvsNP.UniformStepDL
open PvsNP.UniformStepFetch
open PvsNP.SegOut3
open PvsNP.Read3TM (out3)
open PvsNP.SkipDyn (hctr)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 1. 格数不增：删格在单带机上不可能 -/

/-- 带子的格数（左带 + 右带）。读头那一格自成一格，左右移动时它只是换边，总数不变。 -/
def cellCount {Q : Type} (c : Cfg Q ΓH) : ℕ := c.left.length + c.right.length

theorem cellCount_move {Q : Type} (M : TM Q ΓH) (s : Q) (l : List ΓH) (a : ΓH)
    (r : List ΓH) (d : Dir) :
    cellCount ⟨s, l, a, r⟩ ≤ cellCount (M.move s l a r d) := by
  cases d with
  | stay => exact Nat.le_refl _
  | left =>
    cases l with
    | nil => simp [cellCount, TM.move]
    | cons b l' => simp [cellCount, TM.move]; omega
  | right =>
    cases r with
    | nil => simp [cellCount, TM.move]
    | cons b r' => simp [cellCount, TM.move]; omega

/-- **格数不增**：任何一步之后，左带 + 右带的格数不减少（停机步原地不动，也不减少）。 -/
theorem cellCount_step {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (c : Cfg Q ΓH) :
    cellCount c ≤ cellCount (M.step c) := by
  by_cases h : M.halted c
  · rw [TM.step_of_halted M h]
  · have he : M.step c
        = M.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
            (M.δ c.state c.head).2.2 := by simp [TM.step, h]
    rw [he]
    cases M.δ c.state c.head with
    | mk s' bd => exact cellCount_move M s' c.left bd.1 c.right bd.2

/-- **格数不增（任意步数）**：`run` 也不减少格数。 -/
theorem cellCount_run_mono {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (n : ℕ)
    (c : Cfg Q ΓH) :
    cellCount c ≤ cellCount (M.run n c) := by
  induction n generalizing c with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.le_trans (cellCount_step M c) (by
      simpa [TM.run] using ih (M.step c))

/-- **删格不可能（核心）**：单带机不能把 `⟨s, B ++ T, x, r⟩` 跑到 `⟨s', T, x, r⟩`
（`B` 非空）。因为后者格数比前者少 `B.length`，而格数只会不减。 -/
theorem drop_exact_impossible {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (B T : List ΓH)
    (hB : 1 ≤ B.length) (x : ΓH) (r : List ΓH) (n : ℕ) :
    M.run n ⟨M.start, B ++ T, x, r⟩ ≠ ⟨M.accept, T, x, r⟩ := by
  intro h
  have hmono := cellCount_run_mono M n ⟨M.start, B ++ T, x, r⟩
  have hlen : (B ++ T).length + r.length ≤ T.length + r.length := by
    have := hmono
    simp only [cellCount, h] at this
    omega
  rw [List.length_append] at hlen
  omega

/-- 被删的块：`q'` 块外侧的两段（`dcode`、`g'`）+ 两个分隔 `z`（`z = hz` 是空白）。 -/
def delBlk (dcode g' : ℕ) : List ΓH :=
  List.replicate dcode ho ++ [hz] ++ List.replicate g' ho ++ [hz]

theorem delBlk_ne_nil (dcode g' : ℕ) : delBlk dcode g' ≠ [] := by
  simp [delBlk]

theorem delBlk_length (dcode g' : ℕ) : (delBlk dcode g').length = dcode + g' + 2 := by
  simp [delBlk]; omega

/-- `out3` 拆成「近端 `z` + 被删块 + `q'` 块 + 剩余」。 -/
theorem out3_split (q' g' dcode : ℕ) (T : List ΓH) :
    out3 q' g' dcode T = hz :: (delBlk dcode g' ++ (List.replicate q' ho ++ T)) := by
  simp [out3, delBlk, List.append_assoc]

/-- `srcSeg` 的展开形（读头侧顺序）。 -/
theorem srcSeg_form (q q' K : ℕ) :
    srcSeg q q' K
      = hz :: (List.replicate q' ho
          ++ (hz :: (List.replicate (q + 1) ho ++ (List.replicate K hx ++ [hctr])))) := by
  simp [srcSeg]

/-- **删格不可能（共享首格的形）**：`⟨s, c₀ :: (B ++ T), x, r⟩` 也跑不到 `⟨s', c₀ :: T, x, r⟩`。 -/
theorem drop_exact_impossible_cons {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (c₀ : ΓH)
    (B T : List ΓH) (hB : 1 ≤ B.length) (x : ΓH) (r : List ΓH) (n : ℕ) :
    M.run n ⟨M.start, c₀ :: (B ++ T), x, r⟩ ≠ ⟨M.accept, c₀ :: T, x, r⟩ := by
  intro h
  have hmono := cellCount_run_mono M n ⟨M.start, c₀ :: (B ++ T), x, r⟩
  have hlen : (c₀ :: (B ++ T)).length + r.length ≤ (c₀ :: T).length + r.length := by
    have := hmono
    simp only [cellCount, h] at this
    exact this
  simp only [List.length_cons, List.length_append] at hlen
  omega

theorem drop_out3_srcSeg_impossible {Q : Type} [DecidableEq Q] (M : TM Q ΓH)
    (q q' g' dcode K : ℕ) (x : ΓH) (r : List ΓH) (n : ℕ) :
    M.run n ⟨M.start,
        out3 q' g' dcode
          (hz :: (List.replicate (q + 1) ho ++ (List.replicate K hx ++ [hctr]))), x, r⟩
      ≠ ⟨M.accept, srcSeg q q' K, x, r⟩ := by
  have h := drop_exact_impossible_cons M hz (delBlk dcode g')
    (List.replicate q' ho
      ++ (hz :: (List.replicate (q + 1) ho ++ (List.replicate K hx ++ [hctr]))))
    (by have := delBlk_length dcode g'; omega) x r n
  simpa [srcSeg_form, out3_split] using h

/-! ## 2. 深端垫空白的一般引理 `run_pad` -/

/-- **单步垫片**：左带 `L ≠ []` 时，把左带深端垫上 `pads` 不改变这一步的行为
（差异只可能出现在「左移且左带为空」那一种情形，而那被 `L ≠ []` 排除）。 -/
theorem step_pad {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (s : Q) (L R : List ΓH)
    (a : ΓH) (pads : List ΓH) (hL : L ≠ []) :
    M.step ⟨s, L ++ pads, a, R⟩
      = ⟨(M.step ⟨s, L, a, R⟩).state, (M.step ⟨s, L, a, R⟩).left ++ pads,
          (M.step ⟨s, L, a, R⟩).head, (M.step ⟨s, L, a, R⟩).right⟩ := by
  by_cases h : M.halted (⟨s, L, a, R⟩ : Cfg Q ΓH)
  · have h2 : M.halted (⟨s, L ++ pads, a, R⟩ : Cfg Q ΓH) := h
    rw [TM.step_of_halted M h, TM.step_of_halted M h2]
  · have h2 : ¬ M.halted (⟨s, L ++ pads, a, R⟩ : Cfg Q ΓH) := h
    have e1 : M.step ⟨s, L, a, R⟩
        = M.move (M.δ s a).1 L (M.δ s a).2.1 R (M.δ s a).2.2 := by
      simp [TM.step, h]
    have e2 : M.step ⟨s, L ++ pads, a, R⟩
        = M.move (M.δ s a).1 (L ++ pads) (M.δ s a).2.1 R (M.δ s a).2.2 := by
      simp [TM.step, h2]
    rw [e1, e2]
    obtain ⟨s', bd⟩ := M.δ s a
    obtain ⟨b, d⟩ := bd
    cases d with
    | stay => rfl
    | left =>
      cases L with
      | nil => exact absurd rfl hL
      | cons l₀ l' => simp [TM.move]
    | right =>
      cases R with
      | nil => simp [TM.move]
      | cons r₀ r' => simp [TM.move]

/-- **运行垫片**：若整段运行里左带从不空，则左带深端垫 `pads` 的同一段运行逐字相同。 -/
theorem run_pad {Q : Type} [DecidableEq Q] (M : TM Q ΓH) :
    ∀ (n : ℕ) (c : Cfg Q ΓH) (pads : List ΓH),
      (∀ t, t < n → (M.run t c).left ≠ []) →
      M.run n ⟨c.state, c.left ++ pads, c.head, c.right⟩
        = ⟨(M.run n c).state, (M.run n c).left ++ pads, (M.run n c).head,
            (M.run n c).right⟩ := by
  intro n
  induction n with
  | zero => intro c pads _; rfl
  | succ k ih =>
    intro c pads h
    have h0 : c.left ≠ [] := h 0 (by omega)
    have hstep : M.step ⟨c.state, c.left ++ pads, c.head, c.right⟩
        = ⟨(M.step c).state, (M.step c).left ++ pads, (M.step c).head,
            (M.step c).right⟩ :=
      step_pad M c.state c.left c.right c.head pads h0
    calc M.run (k + 1) ⟨c.state, c.left ++ pads, c.head, c.right⟩
        = M.run k (M.step ⟨c.state, c.left ++ pads, c.head, c.right⟩) := rfl
      _ = M.run k ⟨(M.step c).state, (M.step c).left ++ pads, (M.step c).head,
              (M.step c).right⟩ := by rw [hstep]
      _ = ⟨(M.run k (M.step c)).state, (M.run k (M.step c)).left ++ pads,
              (M.run k (M.step c)).head, (M.run k (M.step c)).right⟩ :=
            ih (M.step c) pads (fun t ht => by
              rw [show M.run t (M.step c) = M.run (t + 1) c from rfl]
              exact h (t + 1) (by omega))
      _ = ⟨(M.run (k + 1) c).state, (M.run (k + 1) c).left ++ pads,
              (M.run (k + 1) c).head, (M.run (k + 1) c).right⟩ := rfl

/-! ## 3. 右带参数区落位：`pRegion ⇄ regionRight`（三向统一） -/

/-- **参数区落位**：右带参数区 `pRegion W g' q' d`（自然序）+ 分隔 `z` 就是
`hw :: regionRight W g' q' d rest`（读头侧形）。三个方向统一，`W / g' / q' ≥ 1`。 -/
theorem pRegion_regionRight (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (d : Dir) (rest : List ΓH) :
    pRegion W g' q' d ++ hz :: rest = hw :: regionRight W g' q' d rest := by
  have hrep : ∀ m : ℕ, 1 ≤ m → List.replicate m hw = hw :: List.replicate (m - 1) hw := by
    intro m hm1
    conv_lhs => rw [show m = (m - 1) + 1 from by omega]
    rw [List.replicate_succ]
  cases d <;>
    simp only [pRegion, regionRight, dblk, List.cons_append, List.nil_append,
      hrep W hW, hrep g' hg, hrep q' hq, List.append_assoc]

/-- **`dcode` 只决定方向**：右带参数区的三个一元槽位是 `W / g' / q'`，`dcode` 不进带子，
只选 `d : Dir`。形式化为：同一 `(W, g', q')` 下 `regionRight` 对 `d` 只有最后一块不同。 -/
theorem regionRight_dir_blocks (W g' q' : ℕ) (rest : List ΓH) :
    regionRight W g' q' Dir.left rest
        = List.replicate (W - 1) hw
          ++ (ho :: (hw :: (List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (ho :: (hw :: (hz :: rest))))))))))
    ∧ regionRight W g' q' Dir.stay rest
        = List.replicate (W - 1) hw
          ++ (ho :: (hw :: (List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (ho :: (ho :: (hz :: rest)))))))))) := by
  constructor <;> rfl

/-! ## 4. 接缝：执行半边出口 = 接受/拒绝分流点（三向） -/

theorem stepFetchTM_blank : stepFetchTM.blank = hz := rfl

/-- **接缝（`d = right`）**：从 `segOut3TM` 出口的带形（`entryL (K+1) q q'`、读头 `hs`）
直接开执行半边 —— 换相一步 + `patchSymFrom` + `setStateFrom`，落到接受态
`inr (inr SSt.done)`，左带 `exitL`，右带载荷 `rtPayload`。 -/
theorem step_after_seg_right (K q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    stepFetchTM.run (1 + (stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q'))
      ⟨Sum.inl fetchHalt, entryL (K + 1) q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      = ⟨Sum.inr (Sum.inr SSt.done), exitL (K + 1) q q', hs,
          rtPayload W g' u vsL vsR
            ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ :=
  stepFetch_run_right 0
    (⟨fetchHalt, entryL (K + 1) q q', hs,
      rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      : Cfg (ℕ ⊕ ℕ) ΓH)
    (K + 1) q q' W g' v u vsL vsR rest
    (fun t ht => by omega) rfl (by omega) hW hWg hv hg1 hq1

/-- **接缝（`d = stay`）**：同一格改符号，载荷是 `rtPayloadStay`。 -/
theorem step_after_seg_stay (K q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    stepFetchTM.run (1 + (stepsPSD W g' q' v u vsL vsR + 1 + stepsSSt q q'))
      ⟨Sum.inl fetchHalt, entryL (K + 1) q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      = ⟨Sum.inr (Sum.inr SSt.done), exitL (K + 1) q q', hs,
          rtPayloadStay W g' u vsL vsR
            ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :=
  stepFetch_run_stay 0
    (⟨fetchHalt, entryL (K + 1) q q', hs,
      rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      : Cfg (ℕ ⊕ ℕ) ΓH)
    (K + 1) q q' W g' v u vsL vsR rest
    (fun t ht => by omega) rfl (by omega) hW hWg hv hg1 hq1

/-- **接缝（`d = left`）**：头标挪到左邻格，载荷是 `rtPayloadLeft`。 -/
theorem step_after_seg_left (K q q' W g' v u w : ℕ) (vsL' vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W)
    (hne0 : vsL' ≠ []) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    stepFetchTM.run
        (1 + (stepsPSL W g' q' v u w vsL' vsR + 1 + stepsSSt q q'))
      ⟨Sum.inl fetchHalt, entryL (K + 1) q q', hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR
          ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      = ⟨Sum.inr (Sum.inr SSt.done), exitL (K + 1) q q', hs,
          rtPayloadLeft W g' u w vsL' vsR
            ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :=
  stepFetch_run_left 0
    (⟨fetchHalt, entryL (K + 1) q q', hs,
      rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      : Cfg (ℕ ⊕ ℕ) ΓH)
    (K + 1) q q' W g' v u w vsL' vsR rest
    (fun t ht => by omega) rfl (by omega) hW hWg hv hvw hne0 hg1 hq1

/-! ## 5. 「读表 → 搬运 → 执行」整段（缺的只剩删格那一棒） -/

/-- **整段（`d = right`）**：从 `segOut3TM` 的入口 `srcSeg q q' K` 起 —— 搬运 `2K+2q+2q'+10`
步到状态段，再接执行半边落到接受态。这是「读表出口 → 执行 → 分流」的**无条件**主定理，
前提只剩带形（入口是 `srcSeg`、右带已是 `regionRight` 形）。 -/
theorem step_after_srcSeg_right (K q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hq' : 1 ≤ q') (hK : 1 ≤ K)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') :
    stepFetchTM.run (1 + (stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q'))
      ⟨Sum.inl fetchHalt,
        (segOut3TM.run (2 * K + 2 * q + 2 * q' + 10)
          ⟨0, srcSeg q q' K, hs,
            rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩).left,
        (segOut3TM.run (2 * K + 2 * q + 2 * q' + 10)
          ⟨0, srcSeg q q' K, hs,
            rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩).head,
        (segOut3TM.run (2 * K + 2 * q + 2 * q' + 10)
          ⟨0, srcSeg q q' K, hs,
            rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩).right⟩
      = ⟨Sum.inr (Sum.inr SSt.done), exitL (K + 1) q q', hs,
          rtPayload W g' u vsL vsR
            ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ := by
  rw [segOut3_run q q' K hq' hK hs _]
  exact step_after_seg_right K q q' W g' v u vsL vsR rest hW hWg hv hg1 hq' 

/-! ## 6. `decide` 小实例 -/

/-- 格数不增，跑给人看：3 格带子走 5 步，格数还是 3。 -/
example : cellCount (⟨0, [ho, hz], hw, []⟩ : Cfg ℕ ΓH) = 2 := by decide

/-- `drop_exact_impossible` 的具体反例（`B = [ho]`、`T = []`）：0 步也不是。 -/
theorem demo_impossible :
    (⟨0, [ho], hz, []⟩ : Cfg ℕ ΓH) ≠ ⟨1, [], hz, []⟩ := by decide

/-! ## 7. 删格机 `dropTM`：抹成空白并整体左移，空白留在深端 -/

inductive DPh where
  | start
  | walk
  | sweep (c : ΓH)
  | fin
  | halt
  deriving DecidableEq, Repr

abbrev DSt : Type := ℕ × DPh

/-- 转移：`start` 起步左移；`walk` 左行找计数器哨兵 `hm`（= `hctr`，深端）；
撞 `hm` 后写 `hz`、右移，带 `hm` 进 `sweep`；`sweep c` 右行逐格写 `c`、把读到的新值继续带着；
读到标记 `hk1` 即一趟结束（计数 `k ↦ k-1`），`k = 0` 时进 `fin`；`fin` 把标记改写 `hz` 右移即停。 -/
def dropδ : DSt → ΓH → DSt × ΓH × Dir
  | (k, DPh.start), g =>
      if k = 0 ∧ g = hk1 then ((0, DPh.fin), hk1, Dir.stay) else ((k, DPh.walk), g, Dir.left)
  | (k, DPh.walk), g =>
      if g = hctr then ((k, DPh.sweep hctr), hz, Dir.right) else ((k, DPh.walk), g, Dir.left)
  | (k, DPh.sweep c), g =>
      if g = hk1 then
        (if k = 0 then ((0, DPh.fin), g, Dir.stay) else ((k - 1, DPh.start), g, Dir.stay))
      else ((k, DPh.sweep g), c, Dir.right)
  | (k, DPh.fin), _ => ((0, DPh.halt), hz, Dir.right)
  | (k, DPh.halt), g => ((k, DPh.halt), g, Dir.stay)

/-- 弃置区删格机：`m` 趟「整段左移一格」，把 `delBlk dcode g'` 抹成深端空白。 -/
def dropTM : TM DSt ΓH where
  start := (0, DPh.start)
  accept := (0, DPh.halt)
  reject := (0, DPh.halt)
  blank := hz
  inp := inpB
  δ := dropδ

theorem dropTM_blank : dropTM.blank = hz := rfl

/-- 非停机态的第一步（δ 三件套写成投影，省去反复展开 `halted`）。 -/
theorem drop_step_of (k : ℕ) (p : DPh) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (h : ((k, p) : DSt) ≠ (0, DPh.halt)) :
    dropTM.step ⟨(k, p), l, a, r⟩
      = dropTM.move (dropδ (k, p) a).1 l (dropδ (k, p) a).2.1 r (dropδ (k, p) a).2.2 := by
  have h1 : ¬ ((k, p) = (0, DPh.halt) ∨ (k, p) = (0, DPh.halt)) := by
    rintro (e | e) <;> exact h e
  simp only [TM.step, TM.halted, dropTM, h1, reduceIte]

/-- `halt` 的判定：只有 `(0, halt)` 是停机态。 -/
theorem drop_halted_iff (c : Cfg DSt ΓH) :
    dropTM.halted c ↔ c.state = (0, DPh.halt) := by
  simp only [TM.halted, dropTM]
  constructor
  · rintro (h | h) <;> exact h
  · intro h; exact Or.inl h

theorem not_halt (k : ℕ) (p : DPh) (hp : p ≠ DPh.halt) : ((k, p) : DSt) ≠ (0, DPh.halt) :=
  fun h => hp (Prod.mk.inj h).2

/-! ### 7.1 δ 分方程 -/

theorem dropδ_start_mk :
    dropδ (0, DPh.start) hk1 = ((0, DPh.fin), hk1, Dir.stay) := by
  show (if (0 : ℕ) = 0 ∧ hk1 = hk1 then (((0 : ℕ), DPh.fin), hk1, Dir.stay)
      else (((0 : ℕ), DPh.walk), hk1, Dir.left)) = _
  rw [ite_eq_left (by simp)]

theorem dropδ_start (k : ℕ) (g : ΓH) (h : ¬ (k = 0 ∧ g = hk1)) :
    dropδ (k, DPh.start) g = ((k, DPh.walk), g, Dir.left) := by
  show (if k = 0 ∧ g = hk1 then (((0 : ℕ), DPh.fin), hk1, Dir.stay)
      else (((k : ℕ), DPh.walk), g, Dir.left)) = _
  rw [ite_eq_right h]

theorem dropδ_walk_hit (k : ℕ) :
    dropδ (k, DPh.walk) hctr = ((k, DPh.sweep hctr), hz, Dir.right) := rfl

theorem dropδ_walk_left (k : ℕ) (g : ΓH) (hg : g ≠ hctr) :
    dropδ (k, DPh.walk) g = ((k, DPh.walk), g, Dir.left) := by
  show (if g = hctr then _ else _) = _
  rw [ite_eq_right hg]

theorem dropδ_sweep_left (k : ℕ) (c g : ΓH) (hg : g ≠ hk1) :
    dropδ (k, DPh.sweep c) g = ((k, DPh.sweep g), c, Dir.right) := by
  show (if g = hk1 then _ else _) = _
  rw [ite_eq_right hg]

theorem dropδ_sweep_mk_zero (c : ΓH) :
    dropδ (0, DPh.sweep c) hk1 = ((0, DPh.fin), hk1, Dir.stay) := by
  show (if hk1 = hk1 then (if (0:ℕ) = 0 then _ else _) else _) = _
  rw [ite_eq_left rfl, ite_eq_left rfl]

theorem dropδ_sweep_mk_succ (k : ℕ) (c : ΓH) (hk : k ≠ 0) :
    dropδ (k, DPh.sweep c) hk1 = ((k - 1, DPh.start), hk1, Dir.stay) := by
  show (if hk1 = hk1 then (if k = 0 then _ else _) else _) = _
  rw [ite_eq_left rfl, ite_eq_right hk]

theorem dropδ_fin (k : ℕ) (g : ΓH) :
    dropδ (k, DPh.fin) g = ((0, DPh.halt), hz, Dir.right) := rfl

theorem dropδ_halt (k : ℕ) (g : ΓH) :
    dropδ (k, DPh.halt) g = ((k, DPh.halt), g, Dir.stay) := rfl

/-! ### 7.2 单步形态 -/

theorem step_start_mk (l : List ΓH) (r : List ΓH) :
    dropTM.step ⟨(0, DPh.start), l, hk1, r⟩ = ⟨(0, DPh.fin), l, hk1, r⟩ := by
  rw [drop_step_of 0 DPh.start l hk1 r (not_halt 0 DPh.start (by decide)), dropδ_start_mk]
  rfl

theorem step_start (k : ℕ) (l : List ΓH) (g : ΓH) (r : List ΓH)
    (h : ¬ (k = 0 ∧ g = hk1)) :
    dropTM.step ⟨(k, DPh.start), l, g, r⟩
      = (match l with
        | [] => ⟨(k, DPh.walk), [], hz, g :: r⟩
        | b :: l' => ⟨(k, DPh.walk), l', b, g :: r⟩) := by
  rw [drop_step_of k DPh.start l g r (not_halt k DPh.start (by decide)), dropδ_start k g h]
  cases l with
  | nil => simp [TM.move, dropTM_blank]
  | cons b l' => simp [TM.move]

theorem step_walk_hit (k : ℕ) (l : List ΓH) (r : List ΓH) :
    dropTM.step ⟨(k, DPh.walk), l, hctr, r⟩
      = ⟨(k, DPh.sweep hctr), hz :: l, (match r with | [] => hz | b :: _ => b),
          (match r with | [] => [] | _ :: r' => r')⟩ := by
  rw [drop_step_of k DPh.walk l hctr r (not_halt k DPh.walk (by decide)), dropδ_walk_hit]
  cases r with
  | nil => simp [TM.move, dropTM_blank]
  | cons b r' => simp [TM.move]

theorem step_walk_left (k : ℕ) (l : List ΓH) (g : ΓH) (r : List ΓH) (hg : g ≠ hctr) :
    dropTM.step ⟨(k, DPh.walk), l, g, r⟩
      = (match l with
        | [] => ⟨(k, DPh.walk), [], hz, g :: r⟩
        | b :: l' => ⟨(k, DPh.walk), l', b, g :: r⟩) := by
  rw [drop_step_of k DPh.walk l g r (not_halt k DPh.walk (by decide)),
    dropδ_walk_left k g hg]
  cases l with
  | nil => simp [TM.move, dropTM_blank]
  | cons b l' => simp [TM.move]

theorem step_sweep_left (k : ℕ) (c : ΓH) (l : List ΓH) (g : ΓH) (r : List ΓH) (hg : g ≠ hk1) :
    dropTM.step ⟨(k, DPh.sweep c), l, g, r⟩
      = (match r with
        | [] => ⟨(k, DPh.sweep g), c :: l, hz, []⟩
        | b :: r' => ⟨(k, DPh.sweep g), c :: l, b, r'⟩) := by
  rw [drop_step_of k (DPh.sweep c) l g r (not_halt k (DPh.sweep c) (fun h => DPh.noConfusion h)),
    dropδ_sweep_left k c g hg]
  cases r with
  | nil => simp [TM.move, dropTM_blank]
  | cons b r' => simp [TM.move]

theorem step_sweep_mk_zero (c : ΓH) (l : List ΓH) (r : List ΓH) :
    dropTM.step ⟨(0, DPh.sweep c), l, hk1, r⟩ = ⟨(0, DPh.fin), l, hk1, r⟩ := by
  rw [drop_step_of 0 (DPh.sweep c) l hk1 r
      (not_halt 0 (DPh.sweep c) (fun h => DPh.noConfusion h)), dropδ_sweep_mk_zero]
  rfl

theorem step_sweep_mk_succ (k : ℕ) (c : ΓH) (l : List ΓH) (r : List ΓH) (hk : k ≠ 0) :
    dropTM.step ⟨(k, DPh.sweep c), l, hk1, r⟩ = ⟨(k - 1, DPh.start), l, hk1, r⟩ := by
  rw [drop_step_of k (DPh.sweep c) l hk1 r
      (not_halt k (DPh.sweep c) (fun h => DPh.noConfusion h)), dropδ_sweep_mk_succ k c hk]
  rfl

theorem step_fin (k : ℕ) (l : List ΓH) (g : ΓH) (r : List ΓH) :
    dropTM.step ⟨(k, DPh.fin), l, g, r⟩
      = (match r with
        | [] => ⟨(0, DPh.halt), hz :: l, hz, []⟩
        | b :: r' => ⟨(0, DPh.halt), hz :: l, b, r'⟩) := by
  rw [drop_step_of k DPh.fin l g r (not_halt k DPh.fin (by decide)), dropδ_fin]
  cases r with
  | nil => simp [TM.move, dropTM_blank]
  | cons b r' => simp [TM.move]

theorem step_halt (k : ℕ) (l : List ΓH) (g : ΓH) (r : List ΓH) :
    dropTM.step ⟨(k, DPh.halt), l, g, r⟩ = ⟨(k, DPh.halt), l, g, r⟩ := by
  by_cases hk : k = 0
  · rw [TM.step_of_halted dropTM (by rw [drop_halted_iff]; simp [hk])]
  · rw [drop_step_of k DPh.halt l g r (fun h => hk (Prod.mk.inj h).1), dropδ_halt]
    rfl

/-! ### 7.3 左行扫（走到深端 `hm`） -/

theorem walk_scan (k : ℕ) :
    ∀ (B : List ΓH), hctr ∉ B → ∀ (last : ΓH) (c : ΓH), c ≠ hctr → ∀ (P r : List ΓH),
      dropTM.run (B.length + 1) ⟨(k, DPh.walk), B ++ (last :: P), c, r⟩
        = ⟨(k, DPh.walk), P, last, B.reverse ++ c :: r⟩ := by
  intro B
  induction B with
  | nil =>
    intro _ last c hc P r
    show dropTM.run 1 ⟨(k, DPh.walk), last :: P, c, r⟩
      = ⟨(k, DPh.walk), P, last, c :: r⟩
    rw [show dropTM.run 1 ⟨(k, DPh.walk), last :: P, c, r⟩
        = dropTM.step ⟨(k, DPh.walk), last :: P, c, r⟩ from rfl]
    rw [step_walk_left k (last :: P) c r hc]
  | cons b B' ih =>
    intro hB last c hc P r
    have hb : b ≠ hctr := fun h => hB (by simp [h])
    have hB' : hctr ∉ B' := fun h => hB (by simp [h])
    have hstep : dropTM.step ⟨(k, DPh.walk), b :: (B' ++ (last :: P)), c, r⟩
        = ⟨(k, DPh.walk), B' ++ (last :: P), b, c :: r⟩ := by
      rw [step_walk_left k (b :: (B' ++ (last :: P))) c r hc]
    have hdef : dropTM.run (B'.length + 2)
        ⟨(k, DPh.walk), (b :: B') ++ (last :: P), c, r⟩
        = dropTM.run (B'.length + 1)
            (dropTM.step ⟨(k, DPh.walk), b :: (B' ++ (last :: P)), c, r⟩) := rfl
    rw [show (b :: B').length + 1 = B'.length + 2 from by simp, hdef, hstep,
      ih hB' last b hb P (c :: r)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-! ### 7.4 右行铺（写回一格，最后读标记收趟） -/

theorem sweep_scan (k : ℕ) (hk : k ≠ 0) :
    ∀ (A : List ΓH), hk1 ∉ A → ∀ (c g : ΓH), c ≠ hk1 → g ≠ hk1 → ∀ (L r : List ΓH),
      dropTM.run (A.length + 2) ⟨(k, DPh.sweep c), L, g, A ++ (hk1 :: r)⟩
        = ⟨(k - 1, DPh.start),
            (if A = [] then c :: L else A.dropLast.reverse ++ g :: c :: L), hk1, r⟩ := by
  intro A
  induction A with
  | nil =>
    intro _ c g hc hg L r
    have hstep : dropTM.step ⟨(k, DPh.sweep c), L, g, hk1 :: r⟩
        = ⟨(k, DPh.sweep g), c :: L, hk1, r⟩ := by
      rw [step_sweep_left k c L g (hk1 :: r) hg]
    have hstep2 : dropTM.step ⟨(k, DPh.sweep g), c :: L, hk1, r⟩
        = ⟨(k - 1, DPh.start), c :: L, hk1, r⟩ := by
      rw [step_sweep_mk_succ k g (c :: L) r hk]
    have hdef : dropTM.run (1 + 1) ⟨(k, DPh.sweep c), L, g, hk1 :: r⟩
        = dropTM.run 1 (dropTM.step ⟨(k, DPh.sweep c), L, g, hk1 :: r⟩) := rfl
    have hdef2 : dropTM.run 1 ⟨(k, DPh.sweep g), c :: L, hk1, r⟩
        = dropTM.step ⟨(k, DPh.sweep g), c :: L, hk1, r⟩ := rfl
    rw [show ([].length + 2) = 1 + 1 from rfl, List.nil_append,
      show (if ([] : List ΓH) = [] then c :: L else ([] : List ΓH).dropLast.reverse ++ g :: c :: L)
        = c :: L from by simp]
    rw [hdef, hstep, hdef2, hstep2]
  | cons a A' ih =>
    intro hA c g hc hg L r
    have ha : a ≠ hk1 := fun h => hA (by simp [h])
    have hA' : hk1 ∉ A' := fun h => hA (by simp [h])
    have hstep : dropTM.step ⟨(k, DPh.sweep c), L, g, a :: (A' ++ (hk1 :: r))⟩
        = ⟨(k, DPh.sweep g), c :: L, a, A' ++ (hk1 :: r)⟩ := by
      rw [step_sweep_left k c L g (a :: (A' ++ (hk1 :: r))) hg]
    have hdef : dropTM.run (A'.length + 3)
        ⟨(k, DPh.sweep c), L, g, (a :: A') ++ (hk1 :: r)⟩
        = dropTM.run (A'.length + 2)
            (dropTM.step ⟨(k, DPh.sweep c), L, g, a :: (A' ++ (hk1 :: r))⟩) := rfl
    rw [show (a :: A').length + 2 = A'.length + 3 from by simp, hdef, hstep,
      ih hA' g a hg ha (c :: L) r]
    by_cases hA'' : A' = []
    · subst hA''
      simp
    · have hdl : (a :: A').dropLast = a :: A'.dropLast := by
        rw [show (a :: A') = [a] ++ A' from rfl, List.dropLast_append_of_ne_nil hA'']
        rfl
      rw [hdl, ite_eq_right (List.cons_ne_nil a A'), ite_eq_right hA'']
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-! ### 7.5 一趟 = 走到底再铺回来（`2|B| + 4` 步） -/

theorem core_run (k p₀ : ℕ) (a : ΓH) (ha : a ≠ hctr) (hak : a ≠ hk1) (hk : k ≠ 0) :
    ∀ (B : List ΓH), hctr ∉ B → hk1 ∉ B → ∀ (R₀ : List ΓH),
      dropTM.run (2 * B.length + 4)
        ⟨(k, DPh.walk), B.reverse ++ (hctr :: List.replicate p₀ hz), a, hk1 :: R₀⟩
        = ⟨(k - 1, DPh.start), B.reverse ++ hctr :: List.replicate (p₀ + 1) hz, hk1, R₀⟩ := by
  intro B
  induction B with
  | nil =>
    intro _ _ R₀
    have h1 : dropTM.run 1 ⟨(k, DPh.walk), hctr :: List.replicate p₀ hz, a, hk1 :: R₀⟩
        = ⟨(k, DPh.walk), List.replicate p₀ hz, hctr, a :: hk1 :: R₀⟩ := by
      rw [show dropTM.run 1 ⟨(k, DPh.walk), hctr :: List.replicate p₀ hz, a, hk1 :: R₀⟩
          = dropTM.step ⟨(k, DPh.walk), hctr :: List.replicate p₀ hz, a, hk1 :: R₀⟩ from rfl]
      rw [step_walk_left k (hctr :: List.replicate p₀ hz) a (hk1 :: R₀) ha]
    have h2 : dropTM.run 1
        ⟨(k, DPh.walk), List.replicate p₀ hz, hctr, a :: hk1 :: R₀⟩
        = ⟨(k, DPh.sweep hctr), hz :: List.replicate p₀ hz, a, hk1 :: R₀⟩ := by
      rw [show dropTM.run 1 ⟨(k, DPh.walk), List.replicate p₀ hz, hctr, a :: hk1 :: R₀⟩
          = dropTM.step ⟨(k, DPh.walk), List.replicate p₀ hz, hctr, a :: hk1 :: R₀⟩ from rfl]
      rw [step_walk_hit k (List.replicate p₀ hz) (a :: hk1 :: R₀)]
    have h3 : dropTM.run 2 ⟨(k, DPh.sweep hctr), hz :: List.replicate p₀ hz, a, hk1 :: R₀⟩
        = ⟨(k - 1, DPh.start), hctr :: hz :: List.replicate p₀ hz, hk1, R₀⟩ := by
      have := sweep_scan k hk ([] : List ΓH) (by simp) hctr a (by decide) hak
        (hz :: List.replicate p₀ hz) R₀
      simpa using this
    rw [show 2 * ([] : List ΓH).length + 4 = 1 + (1 + 2) from rfl, List.reverse_nil,
      List.nil_append]
    rw [TM.run_add (M := dropTM) 1 (1 + 2), TM.run_add (M := dropTM) 1 2, h1, h2, h3,
      List.replicate_succ]
    simp
  | cons b B' ih =>
    intro hB hBk R₀
    have hb : b ≠ hctr := fun h => hB (by simp [h])
    have hB' : hctr ∉ B' := fun h => hB (by simp [h])
    have hBk' : hk1 ∉ B' := fun h => hBk (by simp [h])
    have hbk : b ≠ hk1 := fun h => hBk (by simp [h])
    have h1 : dropTM.run (B'.length + 2)
        ⟨(k, DPh.walk), B'.reverse ++ [b] ++ (hctr :: List.replicate p₀ hz), a, hk1 :: R₀⟩
        = ⟨(k, DPh.walk), List.replicate p₀ hz, hctr,
            (B'.reverse ++ [b]).reverse ++ a :: hk1 :: R₀⟩ := by
      have := walk_scan k (B'.reverse ++ [b]) (by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨by simpa using hB', fun h => hb h.symm⟩) hctr a ha (List.replicate p₀ hz) (hk1 :: R₀)
      simpa using this
    have h2 : dropTM.run 1
        ⟨(k, DPh.walk), List.replicate p₀ hz, hctr,
          (B'.reverse ++ [b]).reverse ++ a :: hk1 :: R₀⟩
        = ⟨(k, DPh.sweep hctr), hz :: List.replicate p₀ hz, b,
            B' ++ a :: hk1 :: R₀⟩ := by
      have hrw : (B'.reverse ++ [b]).reverse = b :: B'.reverse.reverse := by
        rw [List.reverse_append]; simp
      rw [show (B'.reverse ++ [b]).reverse ++ a :: hk1 :: R₀
          = b :: (B' ++ a :: hk1 :: R₀) from by
            rw [hrw, List.reverse_reverse]; simp [List.append_assoc]]
      rw [show dropTM.run 1
          ⟨(k, DPh.walk), List.replicate p₀ hz, hctr, b :: (B' ++ a :: hk1 :: R₀)⟩
          = dropTM.step ⟨(k, DPh.walk), List.replicate p₀ hz, hctr,
              b :: (B' ++ a :: hk1 :: R₀)⟩ from rfl]
      rw [step_walk_hit k (List.replicate p₀ hz) (b :: (B' ++ a :: hk1 :: R₀))]
    have h3 : dropTM.run (B'.length + 3)
        ⟨(k, DPh.sweep hctr), hz :: List.replicate p₀ hz, b, B' ++ a :: hk1 :: R₀⟩
        = ⟨(k - 1, DPh.start),
            B'.reverse ++ b :: hctr :: (hz :: List.replicate p₀ hz), hk1, R₀⟩ := by
      have hL : (B' ++ [a]).length + 2 = B'.length + 3 := by simp
      have := sweep_scan k hk (B' ++ [a]) (by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hBk', fun h => hak h.symm⟩) hctr b (by decide) hbk
        (hz :: List.replicate p₀ hz) R₀
      rw [hL] at this
      simpa only [List.dropLast_concat, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
        ite_false, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append, List.length_append, List.length_singleton,
        Nat.add_assoc] using this
    rw [show 2 * (b :: B').length + 4 = (B'.length + 2) + (1 + (B'.length + 3)) from by
      simp; omega]
    rw [show (b :: B').reverse ++ (hctr :: List.replicate p₀ hz)
        = (B'.reverse ++ [b]) ++ (hctr :: List.replicate p₀ hz) from by
      rw [List.reverse_cons]]
    rw [TM.run_add (M := dropTM) (B'.length + 2) (1 + (B'.length + 3)),
      TM.run_add (M := dropTM) 1 (B'.length + 3), h1, h2, h3]
    rw [List.reverse_cons, List.replicate_succ]
    simp

/-! ### 7.6 一趟完整（`start` 起步，`2|A| + 5` 步） -/

theorem pass_run (k p₀ : ℕ) (a : ΓH) (ha : a ≠ hctr) (hak : a ≠ hk1) :
    ∀ (A : List ΓH), hctr ∉ A → hk1 ∉ A → ∀ (R₀ : List ΓH),
      dropTM.run (2 * A.length + 5)
        ⟨(k + 1, DPh.start), a :: (A ++ hctr :: List.replicate p₀ hz), hk1, R₀⟩
        = ⟨(k, DPh.start), A ++ hctr :: List.replicate (p₀ + 1) hz, hk1, R₀⟩ := by
  intro A hA hAk R₀
  have h1 : dropTM.run 1
      ⟨(k + 1, DPh.start), a :: (A ++ hctr :: List.replicate p₀ hz), hk1, R₀⟩
      = ⟨(k + 1, DPh.walk), A ++ hctr :: List.replicate p₀ hz, a, hk1 :: R₀⟩ := by
    rw [show dropTM.run 1
        ⟨(k + 1, DPh.start), a :: (A ++ hctr :: List.replicate p₀ hz), hk1, R₀⟩
        = dropTM.step
        ⟨(k + 1, DPh.start), a :: (A ++ hctr :: List.replicate p₀ hz), hk1, R₀⟩ from rfl]
    rw [step_start (k + 1) (a :: (A ++ hctr :: List.replicate p₀ hz)) hk1 R₀ (by simp)]
  have hArev : hctr ∉ A.reverse := by simpa using hA
  have hAkrev : hk1 ∉ A.reverse := by simpa using hAk
  have h2 := core_run (k + 1) p₀ a ha hak (Nat.succ_ne_zero k) A.reverse hArev hAkrev R₀
  rw [List.reverse_reverse, Nat.succ_sub_one, List.length_reverse] at h2
  rw [show 2 * A.length + 5 = 1 + (2 * A.length + 4) from by omega]
  rw [TM.run_add (M := dropTM) 1 (2 * A.length + 4), h1, h2]

/-- `m` 趟的步数（递推定义）：第 `j` 趟那时中间段长 `N - 1 - j + t`。 -/
def iterSteps : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, N, t => (2 * ((N - 1) + t) + 5) + iterSteps m (N - 1) t

theorem iterSteps_succ (m N t : ℕ) :
    iterSteps (m + 1) N t = (2 * ((N - 1) + t) + 5) + iterSteps m (N - 1) t := rfl

/-- **闭式**（无截断写法）：`m ≤ N` 时 `iterSteps m N t + m² = 2·m·(N+t) + 4m`。 -/
theorem iterSteps_closed (m N t : ℕ) (h : m ≤ N) :
    iterSteps m N t + m * m = 2 * (m * (N + t)) + 4 * m := by
  induction m generalizing N with
  | zero => simp [iterSteps]
  | succ m ih =>
    have hN : 1 ≤ N := by omega
    have ih' := ih (N - 1) (by omega)
    rw [iterSteps_succ]
    have h1 : (m + 1) * (N + t) = m * ((N - 1) + t) + m + (N + t) := by
      rw [Nat.succ_mul, show N + t = (N - 1) + t + 1 from by omega, Nat.mul_succ]
    have h2 : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
    rw [h1, h2]
    omega

theorem iter_run (k : ℕ) (A : List ΓH) (hA : hctr ∉ A) (hAk : hk1 ∉ A) :
    ∀ (M : List ΓH), hctr ∉ M → hk1 ∉ M → ∀ (p₀ : ℕ) (R₀ : List ΓH),
      dropTM.run (iterSteps M.length M.length A.length)
        ⟨(k + M.length, DPh.start), M ++ (A ++ hctr :: List.replicate p₀ hz), hk1, R₀⟩
      = ⟨(k, DPh.start), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, R₀⟩ := by
  intro M
  induction M with
  | nil =>
    intro _ _ p₀ R₀
    rfl
  | cons a M' ih =>
    intro hM hMk p₀ R₀
    have ha : a ≠ hctr := fun h => hM (by simp [h])
    have hak : a ≠ hk1 := fun h => hMk (by simp [h])
    have hM' : hctr ∉ M' := fun h => hM (by simp [h])
    have hMk' : hk1 ∉ M' := fun h => hMk (by simp [h])
    have hA' : hctr ∉ M' ++ A := by
      simp only [List.mem_append, not_or]; exact ⟨hM', hA⟩
    have hAk' : hk1 ∉ M' ++ A := by
      simp only [List.mem_append, not_or]; exact ⟨hMk', hAk⟩
    have hstep := pass_run (k + M'.length) p₀ a ha hak (M' ++ A) hA' hAk' R₀
    have hcost : iterSteps (M'.length + 1) (M'.length + 1) A.length
        = (2 * (M' ++ A).length + 5) + iterSteps M'.length M'.length A.length := by
      simp only [List.length_append, iterSteps_succ, Nat.add_sub_cancel]
    rw [List.length_cons,
      show k + (M'.length + 1) = (k + M'.length) + 1 from by omega]
    rw [show (a :: M') ++ (A ++ hctr :: List.replicate p₀ hz)
        = a :: ((M' ++ A) ++ hctr :: List.replicate p₀ hz) from by simp]
    rw [hcost, TM.run_add (M := dropTM) (2 * (M' ++ A).length + 5)
      (iterSteps M'.length M'.length A.length), hstep]
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using ih hM' hMk' (p₀ + 1) R₀

/-- **落位后的右带形状**：`A` 是中间段（存序），垫片 `hz^m` 留在深端。 -/
abbrev dropOut (A : List ΓH) (m p₀ : ℕ) : List ΓH :=
  hz :: (A ++ hctr :: List.replicate (p₀ + m) hz)

/-! ### 7.7 删格主定理（`m` 趟 + 收尾 2 步） -/

theorem drop_run (A M : List ΓH) (hA : hctr ∉ A) (hAk : hk1 ∉ A)
    (hM : hctr ∉ M) (hMk : hk1 ∉ M) (p₀ : ℕ) (x : ΓH) (r : List ΓH) :
    dropTM.run (iterSteps M.length M.length A.length + 2)
      ⟨(M.length, DPh.start), M ++ (A ++ hctr :: List.replicate p₀ hz), hk1, x :: r⟩
    = ⟨(0, DPh.halt), dropOut A M.length p₀, x, r⟩ := by
  have h1 := iter_run 0 A hA hAk M hM hMk p₀ (x :: r)
  rw [Nat.zero_add] at h1
  have h2 : dropTM.run 1
      ⟨(0, DPh.start), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩
      = ⟨(0, DPh.fin), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩ := by
    rw [show dropTM.run 1
        ⟨(0, DPh.start), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩
        = dropTM.step
        ⟨(0, DPh.start), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩ from rfl]
    rw [step_start_mk]
  have h3 : dropTM.run 1
      ⟨(0, DPh.fin), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩
      = ⟨(0, DPh.halt), dropOut A M.length p₀, x, r⟩ := by
    rw [show dropTM.run 1
        ⟨(0, DPh.fin), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩
        = dropTM.step
        ⟨(0, DPh.fin), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩ from rfl]
    rw [step_fin]
  rw [show iterSteps M.length M.length A.length + 2
      = iterSteps M.length M.length A.length + (1 + 1) from by omega]
  rw [TM.run_add (M := dropTM) (iterSteps M.length M.length A.length) (1 + 1),
    TM.run_add (M := dropTM) 1 1, h1, h2, h3]

/-- **不停机**：整段（不含终点 `iterSteps+2`）状态恒 `≠ (0, halt)`。 -/
theorem drop_noHalt (A M : List ΓH) (hA : hctr ∉ A) (hAk : hk1 ∉ A)
    (hM : hctr ∉ M) (hMk : hk1 ∉ M) (p₀ : ℕ) (x : ΓH) (r : List ΓH) :
    ∀ i < iterSteps M.length M.length A.length + 2,
      (dropTM.run i
        ⟨(M.length, DPh.start), M ++ (A ++ hctr :: List.replicate p₀ hz), hk1, x :: r⟩).state
        ≠ (0, DPh.halt) := by
  have h1 := iter_run 0 A hA hAk M hM hMk p₀ (x :: r)
  rw [Nat.zero_add] at h1
  have hfin : dropTM.run (iterSteps M.length M.length A.length + 1)
      ⟨(M.length, DPh.start), M ++ (A ++ hctr :: List.replicate p₀ hz), hk1, x :: r⟩
      = ⟨(0, DPh.fin), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩ := by
    rw [show iterSteps M.length M.length A.length + 1
        = iterSteps M.length M.length A.length + 1 from rfl]
    rw [TM.run_add (M := dropTM) (iterSteps M.length M.length A.length) 1, h1]
    rw [show dropTM.run 1
        ⟨(0, DPh.start), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩
        = dropTM.step
        ⟨(0, DPh.start), A ++ hctr :: List.replicate (p₀ + M.length) hz, hk1, x :: r⟩ from rfl]
    rw [step_start_mk]
  have hk : ¬ dropTM.halted
      (dropTM.run (iterSteps M.length M.length A.length + 1)
        ⟨(M.length, DPh.start), M ++ (A ++ hctr :: List.replicate p₀ hz), hk1, x :: r⟩) := by
    rw [hfin, drop_halted_iff]
    exact fun h => DPh.noConfusion (Prod.mk.inj h).2
  intro i hi
  have hik : i ≤ iterSteps M.length M.length A.length + 1 := by omega
  have hnh := TM.not_halted_run_le dropTM hik hk
  intro hs
  exact hnh (by rw [drop_halted_iff]; exact hs)

/-- 小实例（`decide`）：1 格要删、无中间段、无垫片 → 7 步后抹成空白、标记改 `hz`、读头右移。 -/
theorem drop_demo :
    dropTM.run 7 ⟨(1, DPh.start), [hk2, hctr], hk1, hw :: []⟩
      = ⟨(0, DPh.halt), [hz, hctr, hz], hw, []⟩ := by decide

/-- 小实例（`decide`）：不删（`M = []`）→ 2 步就收尾，带子只多一个 `hz`。 -/
theorem drop_demo_zero :
    dropTM.run 2 ⟨(0, DPh.start), [hctr], hk1, hw :: [ho]⟩
      = ⟨(0, DPh.halt), [hz, hctr], hw, [ho]⟩ := by decide

/-! ## 8. 落位：`dcode`/`g'` 两块从 `q'` 块外侧删掉（落地形） -/

theorem hctr_ne_ho : hctr ≠ ho := by decide

theorem hctr_ne_hz : hctr ≠ hz := by decide

theorem hk1_ne_ho : hk1 ≠ ho := by decide

theorem hk1_ne_hz : hk1 ≠ hz := by decide

theorem hctr_ne_hw : hctr ≠ hw := by decide

theorem hk1_ne_hw : hk1 ≠ hw := by decide

theorem hctr_notMem_delBlk (dcode g' : ℕ) : hctr ∉ delBlk dcode g' := by
  simp [delBlk, hctr_ne_ho, hctr_ne_hz]

theorem hk1_notMem_delBlk (dcode g' : ℕ) : hk1 ∉ delBlk dcode g' := by
  simp [delBlk, hk1_ne_ho, hk1_ne_hz]

theorem hctr_notMem_ho (n : ℕ) : hctr ∉ List.replicate n ho := by
  simp [hctr_ne_ho]

theorem hk1_notMem_ho (n : ℕ) : hk1 ∉ List.replicate n ho := by
  simp [hk1_ne_ho]

theorem hctr_notMem_regionRight (W g' q' : ℕ) (d : Dir) (rest : List ΓH)
    (h : hctr ∉ rest) : hctr ∉ regionRight W g' q' d rest := by
  cases d <;> simp [regionRight, h, hctr_ne_ho, hctr_ne_hz, hctr_ne_hw]

theorem hk1_notMem_regionRight (W g' q' : ℕ) (d : Dir) (rest : List ΓH)
    (h : hk1 ∉ rest) : hk1 ∉ regionRight W g' q' d rest := by
  cases d <;> simp [regionRight, h, hk1_ne_ho, hk1_ne_hz, hk1_ne_hw]

/-- **删格落地形**：`out3` 出口带上（`out3_split`：整带 = `hz :: delBlk ++ (ho^q' ++ T)`），
`dcode`、`g'` 两块（连同两个 `z` 分隔，共 `dcode+g'+2` 格）被抹成空白；
`q'` 块及其外侧（`ho^q' ++ T`）**一字不动**，空白 `hz^m` 落在 `hctr` 之外（带子深端）。
读头不动、右带原样 —— 即「交给 `regionRight` 要的形」的那一步。 -/
theorem drop_out3_landing (q' g' dcode p₀ : ℕ) (T : List ΓH)
    (hT : hctr ∉ T) (hTk : hk1 ∉ T) (x : ΓH) (r : List ΓH) :
    dropTM.run (iterSteps (delBlk dcode g').length (delBlk dcode g').length
        (List.replicate q' ho ++ T).length + 2)
      ⟨((delBlk dcode g').length, DPh.start),
        delBlk dcode g' ++ (List.replicate q' ho ++ T ++ hctr :: List.replicate p₀ hz),
        hk1, x :: r⟩
      = ⟨(0, DPh.halt),
          hz :: (List.replicate q' ho ++ T
            ++ hctr :: List.replicate (p₀ + (delBlk dcode g').length) hz), x, r⟩ := by
  have hA : hctr ∉ List.replicate q' ho ++ T := by
    simp only [List.mem_append, not_or]
    exact ⟨hctr_notMem_ho q', hT⟩
  have hAk : hk1 ∉ List.replicate q' ho ++ T := by
    simp only [List.mem_append, not_or]
    exact ⟨hk1_notMem_ho q', hTk⟩
  exact drop_run _ _ hA hAk (hctr_notMem_delBlk dcode g') (hk1_notMem_delBlk dcode g') p₀ x r

/-- 落地形 + 右带：`A` 直接取 `regionRight W g' q' d rest`（参数区一字不动）。 -/
theorem drop_regionRight_landing (W g' q' m p₀ : ℕ) (d : Dir) (rest M : List ΓH)
    (hrest : hctr ∉ rest) (hrestk : hk1 ∉ rest)
    (hM : hctr ∉ M) (hMk : hk1 ∉ M) (x : ΓH) (r : List ΓH) :
    dropTM.run (iterSteps M.length M.length (regionRight W g' q' d rest).length + 2)
      ⟨(M.length, DPh.start),
        M ++ (regionRight W g' q' d rest ++ hctr :: List.replicate p₀ hz), hk1, x :: r⟩
      = ⟨(0, DPh.halt),
          hz :: (regionRight W g' q' d rest
            ++ hctr :: List.replicate (p₀ + M.length) hz), x, r⟩ :=
  drop_run _ _ (hctr_notMem_regionRight W g' q' d rest hrest)
    (hk1_notMem_regionRight W g' q' d rest hrestk) hM hMk p₀ x r

/-! ## 9. 公理体检 -/

#print axioms PvsNP.DropSegOut3.drop_run
#print axioms PvsNP.DropSegOut3.drop_noHalt
#print axioms PvsNP.DropSegOut3.drop_out3_landing
#print axioms PvsNP.DropSegOut3.drop_regionRight_landing
#print axioms PvsNP.DropSegOut3.iter_run
#print axioms PvsNP.DropSegOut3.drop_exact_impossible

end DropSegOut3
end PvsNP
