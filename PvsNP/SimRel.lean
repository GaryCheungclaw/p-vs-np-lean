import PvsNP.StepDynRun

/-!
# D4b1 编码关系 `Rep`：「一轮 = 被仿真机走一步」

本文件把**带子布局**（`ApplyTM.cell` / `headcell` / `cellsOf`）与**被仿真机 `M` 的真实配置**
（`TuringMachine.Cfg`）之间的对应写死，并证明：`stepDynTM` 跑完 `stepDyn_run_*` 那么多步之后，
带子正好变成「`M` 走一步」后的编码，而且对应关系保持。

## 编码（`EncTape` / `Rep`）

`M : TM (Fin k) (Fin K)` 的配置 `c = ⟨q, left, v, right⟩` 编码成回合机的一段带子：

```
物理左→右：  hz · ho^(q+1) · hz^n' · hs · [左格区] · [头格] · [右格区] · hm · rest
```

* `[左格区] = cellsOf W (lc c)`，其中 `lc c = (c.left.map Fin.val).reverse`
  —— `Cfg.left` 是**最近在前**、而 `cellsOf` 从**左往右**铺，所以必须反序；
* `[头格] = headcell W c.head.val`；
* `[右格区] = cellsOf W (rc c)`，其中 `rc c = c.right.map Fin.val`（顺序不变）。

`L1` 是 `hs` 左边那段上下文，任何一轮都不碰它，`Rep` 把它原样带着（见第 1 节说明）。

## 主结论

`rep_round_right` / `rep_round_stay` / `rep_round_left`：前提 `Rep W n' c L1 T` 加上
`M.δ c.state c.head = (q', g', d)` 和几何条件，跑 `stepDyn_run_*` 的步数后带子变成 `T'`，且

```
Rep W (n' + c.state.val - q'.val) (M.run 1 c) L1 T'
```

⚠️ **注意补零位不是不变量**：状态段 `ho^(q+1) · hz^n'` 的**总长** `n' + q + 1` 才守恒；
跑完一轮后 `n'` 变成 `n' + c.state.val - q'.val`（上面写的就是这个）。这与
`stepDyn_run_*` 自己的结论（`List.replicate (n' + q.val - q'.val) hz`）逐字一致。

## 语义三问（答案；依据见第 2 节的 `example`）

1. **`TM.run` 不会在 `accept`/`reject` 处提前停**：`run` 就是 `step` 迭代 `n` 次
   （`TuringMachine.lean` 的 `def run`）。但 `step` 在停机配置上是**恒等**
   （`def step` 的 `if M.halted c then c`），所以停机后配置冻结（`TM.run_of_halted`），
   计时器照样走完剩下的步数。
2. **`Cfg.left` 是「最近的在前」（nearest-cell-first）**：依据是 `structure Cfg` 的注释
   「`left` is stored nearest-cell-first」和 `TM.move` 的 `.left` 分支——`b :: l'` 里的
   `b`（`left` 的**表头**）成为新读头符号。`example` 第 1 条钉死。
3. **`cellsOf` 的第一个元素铺在左带的最外（最左）格**：因为
   `cellsOf W (a :: t) = cell W a ++ cellsOf W t`（`cellsOf_cons`），`flatMap` 从表头开始
   依次往右拼。所以左带要**反序**放进 `cellsOf`（`lc`），这样最远的格在最左。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SimRel

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.RoundDyn
open PvsNP.StepDyn

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

variable {k K : ℕ}

/-! ## 1. 编码 -/

/-- 左带的值序列：`Cfg.left` 最近在前 ⇒ 反序成「从左往右」。 -/
def lc (c : Cfg (Fin k) (Fin K)) : List ℕ := (c.left.map Fin.val).reverse

/-- 右带的值序列（`Cfg.right` 本来就是「由近到远」，顺序不变）。 -/
def rc (c : Cfg (Fin k) (Fin K)) : List ℕ := c.right.map Fin.val

/-- 一段带子的编码：状态段 `ho^(q+1) · hz^n'`、`hs`、左格区、头格、右格区、`hm`、`rest`。 -/
def EncTape (W n' : ℕ) (q : Fin k) (v : Fin K) (vsL vsR : List ℕ) (rest : List ΓH) : List ΓH :=
  hz :: (List.replicate (q.val + 1) ho ++ (List.replicate n' hz
    ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cellsOf W vsR ++ hm :: rest))))

/-- 编码关系：`T` 是 `c` 的一段带子（`L1` 是 `hs` 左侧、一轮内不变的上下文）。

`L1` 不进入 `T` 的形状（它只说明整台回合机的配置是 `⟨StR.entry c.state c.head, L1, hs, T⟩`）；
三条 `rep_round_*` 结论里 `L1` 原样进出，这就是它在场的原因。 -/
def Rep (W n' : ℕ) (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH) : Prop :=
  ∃ (vsL vsR : List ℕ) (rest : List ΓH),
    vsL = lc c ∧ vsR = rc c ∧ T = EncTape W n' c.state c.head vsL vsR rest

/-- 造 `Rep` 的标准入口。 -/
theorem rep_intro {W n' : ℕ} {c : Cfg (Fin k) (Fin K)} {L1 T : List ΓH}
    {vsL vsR : List ℕ} {rest : List ΓH}
    (hL : vsL = lc c) (hR : vsR = rc c)
    (hT : T = EncTape W n' c.state c.head vsL vsR rest) : Rep W n' c L1 T :=
  ⟨vsL, vsR, rest, hL, hR, hT⟩

/-- `Rep` 展开成带子形状（把 `∃` 的见证摊开，便于人说「编码长这样」）。 -/
theorem rep_tape {W n' : ℕ} {c : Cfg (Fin k) (Fin K)} {L1 T : List ΓH}
    (h : Rep W n' c L1 T) :
    ∃ (vsR : List ℕ) (rest : List ΓH), vsR = rc c ∧
      T = hz :: (List.replicate (c.state.val + 1) ho ++ (List.replicate n' hz
        ++ (hs :: (cellsOf W (lc c) ++ headcell W c.head.val ++ cellsOf W vsR
          ++ hm :: rest)))) := by
  obtain ⟨vsL, vsR, rest, rfl, rfl, hT⟩ := h
  exact ⟨rc c, rest, rfl, hT.trans (by rfl)⟩

/-! ## 2. 语义钉死（`rfl` 级 `example`） -/

/-- **(1) `Cfg.left` 最近在前**：往左走时 `left` 的表头 `5` 成为新读头，`4` 留在左区。 -/
example (M : TM ℕ ℕ) (s : ℕ) :
    M.move s [5, 4] 3 ([7, 8] : List ℕ) Dir.left = ⟨s, [4], 5, 3 :: [7, 8]⟩ := rfl

/-- 往右走时 `right` 的表头 `7` 成为新读头，写回的 `3` 压到左区最前面。 -/
example (M : TM ℕ ℕ) (s : ℕ) :
    M.move s [5, 4] 3 (7 :: [8]) Dir.right = ⟨s, 3 :: [5, 4], 7, [8]⟩ := rfl

/-- **(3) `cellsOf` 第一个元素铺在最左**（离读头最远）：`[2,1]` ⇒ `cell 2 ++ cell 1`。 -/
example : cellsOf 4 ([2, 1] : List ℕ) = cell 4 2 ++ cell 4 1 := rfl

/-- **(2)(3) 合起来**：`c.left = [1, 0]`（`0` 最靠读头）⇒ 物理左区从左往右是 `0, 1`。 -/
example : lc (⟨0, ([1, 0] : List (Fin 2)), 1, [0]⟩ : Cfg (Fin 2) (Fin 2)) = [0, 1] := rfl

/-- `EncTape` 的一例（`q = 0`、`n' = 1`、`v = 0`、左 `[1]`、右 `[1,0]`）：形状一眼可见。 -/
example : EncTape (k := 2) (K := 2) 4 1 0 0 [1] [1, 0] (hz :: [])
    = hz :: (ho :: (hz :: (hs :: (cellsOf 4 [1] ++ headcell 4 0 ++ cellsOf 4 [1, 0]
      ++ hm :: hz :: [])))) := by
  simp [EncTape]

/-! ## 3. `M.run 1` 一步 = `M.move` 一步（非停机时） -/

/-- `move` 的三个方向在具体表形上的值（都 `rfl`）。 -/
theorem move_stay (M : TM (Fin k) (Fin K)) (s : Fin k) (l r : List (Fin K)) (a : Fin K) :
    M.move s l a r Dir.stay = ⟨s, l, a, r⟩ := rfl

theorem move_right_cons (M : TM (Fin k) (Fin K)) (s : Fin k) (l : List (Fin K))
    (a u : Fin K) (rs : List (Fin K)) :
    M.move s l a (u :: rs) Dir.right = ⟨s, a :: l, u, rs⟩ := rfl

theorem move_left_cons (M : TM (Fin k) (Fin K)) (s : Fin k) (w : Fin K)
    (ls r : List (Fin K)) (a : Fin K) :
    M.move s (w :: ls) a r Dir.left = ⟨s, ls, w, a :: r⟩ := rfl

/-- 一步展开：非停机 ⇒ `M.run 1 c = M.move (δ 的结果)`。 -/
theorem run_one_eq_move (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (h : ¬ M.halted c) (q' : Fin k) (g' : Fin K) (d : Dir)
    (hd : M.δ c.state c.head = (q', g', d)) :
    M.run 1 c = M.move q' c.left g' c.right d := by
  have h1 : M.run 1 c = M.step c := rfl
  rw [h1]
  simp only [TM.step, h, hd, ↓reduceIte]

/-- `M.run 1` 走一步（向右，`c.right = u :: rs`）。 -/
theorem run_one_right (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (h : ¬ M.halted c) (q' : Fin k) (g' u : Fin K) (rs : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.right)) (hr : c.right = u :: rs) :
    M.run 1 c = ⟨q', g' :: c.left, u, rs⟩ := by
  rw [run_one_eq_move M c h q' g' Dir.right hd, hr]
  exact move_right_cons M q' c.left g' u rs

/-- `M.run 1` 走一步（不动，`c.right = u :: rs`）。 -/
theorem run_one_stay (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (h : ¬ M.halted c) (q' : Fin k) (g' : Fin K)
    (hd : M.δ c.state c.head = (q', g', Dir.stay)) :
    M.run 1 c = ⟨q', c.left, g', c.right⟩ := by
  rw [run_one_eq_move M c h q' g' Dir.stay hd]
  exact move_stay M q' c.left c.right g'

/-- `M.run 1` 走一步（向左，`c.left = w :: ls`）。 -/
theorem run_one_left (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (h : ¬ M.halted c) (q' : Fin k) (g' w : Fin K) (ls : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.left)) (hl : c.left = w :: ls) :
    M.run 1 c = ⟨q', ls, w, g' :: c.right⟩ := by
  rw [run_one_eq_move M c h q' g' Dir.left hd, hl]
  exact move_left_cons M q' w ls c.right g'

/-! ## 3.5 带子重排：把 `cellsOf` 的 `cons` / `append` 拆进编码形 -/

/-- `EncTape` 的右区第一格拆出来（`vsR = u :: vsR'`）。两边形如「展开 vs 不展开」，
用独立等式做重排，免得在主证明里跟 `++` 的结合方向打架。 -/
theorem enc_cons (W n' : ℕ) (q : Fin k) (v : Fin K) (vsL : List ℕ)
    (u : ℕ) (vsR : List ℕ) (rest : List ΓH) :
    EncTape W n' q v vsL (u :: vsR) rest
      = hz :: (List.replicate (q.val + 1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR
            ++ hm :: rest)))) := by
  simp [EncTape, cellsOf_cons, List.append_assoc]

/-- 同上，拆两格（`vsR = a :: b :: vsR'`）。 -/
theorem enc_cons2 (W n' : ℕ) (q : Fin k) (v : Fin K) (vsL : List ℕ)
    (a b : ℕ) (vsR : List ℕ) (rest : List ΓH) :
    EncTape W n' q v vsL (a :: b :: vsR) rest
      = hz :: (List.replicate (q.val + 1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W a ++ cell W b
            ++ cellsOf W vsR ++ hm :: rest)))) := by
  simp [EncTape, cellsOf_cons, List.append_assoc]

/-- 左区末尾追加一格（`vsL = vsL' ++ [g]`）。 -/
theorem enc_append (W n' : ℕ) (q : Fin k) (v : Fin K) (vsL : List ℕ)
    (g : ℕ) (vsR : List ℕ) (rest : List ΓH) :
    EncTape W n' q v (vsL ++ [g]) vsR rest
      = hz :: (List.replicate (q.val + 1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W vsL ++ cell W g ++ headcell W v.val ++ cellsOf W vsR
            ++ hm :: rest)))) := by
  simp [EncTape, cellsOf_append, cellsOf_singleton, List.append_assoc]

/-! ## 4. 主规格（`right`）：一轮 = `M` 走一步，`Rep` 保持 -/

theorem rep_round_right {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH)
    (hrep : Rep W n' c L1 T)
    (hq1 : c.state ≠ M.accept) (hq2 : c.state ≠ M.reject)
    (q' : Fin k) (g' u : Fin K) (rs : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.right)) (hr : c.right = u :: rs)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : c.head.val + 2 ≤ W)
    (hu : u.val + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    ∃ T' : List ΓH,
      Rep W (n' + c.state.val - q'.val) (M.run 1 c) L1 T' ∧
      (stepDynTM M dflt W n').run
        ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
          + (((n' + c.state.val + 4) + 1)
            + (((2 * (cellsOf W (lc c)).length + 2 * W + 5) + 1)
              + (((n' + c.state.val + 4) + 1)
                + (2 * (n' + c.state.val + 2)
                  + 2 * (cellsOf W (lc c ++ [g'.val])).length
                  + 2 * u.val + 10 + 1)))))
        ⟨StR.entry c.state c.head, L1, hs, T⟩
      = ⟨StR.entry q' u, L1, hs, T'⟩ := by
  obtain ⟨vsL, vsR, rest, rfl, rfl, hT⟩ := hrep
  have hnh : ¬ M.halted c := by
    unfold TM.halted
    rintro (h | h)
    · exact hq1 h
    · exact hq2 h
  have hrun : M.run 1 c = ⟨q', g' :: c.left, u, rs⟩ :=
    run_one_right M c hnh q' g' u rs hd hr
  refine ⟨hz :: (List.replicate (q'.val + 1) ho
      ++ (List.replicate (n' + c.state.val - q'.val) hz
        ++ (hs :: (cellsOf W (lc c) ++ cell W g'.val ++ headcell W u.val
          ++ cellsOf W (rs.map Fin.val) ++ hm :: rest)))), ?_, ?_⟩
  · rw [hrun]
    refine ⟨lc c ++ [g'.val], rs.map Fin.val, rest, ?_, rfl, ?_⟩
    · simp only [lc, List.map_cons, List.reverse_cons]
    · rw [enc_append]
  · rw [hT]
    simp only [rc, hr, List.map_cons]
    rw [enc_cons]
    rw [stepDyn_run_right M dflt W n' c.state c.head q' g' L1 (lc c) (rs.map Fin.val)
      rest u.val hq1 hq2 hd u.isLt hW hWg hv hu he]

/-! ## 5. 主规格（`stay`） -/

theorem rep_round_stay {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH)
    (hrep : Rep W n' c L1 T)
    (hq1 : c.state ≠ M.accept) (hq2 : c.state ≠ M.reject)
    (q' : Fin k) (g' u : Fin K) (rs : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.stay)) (hr : c.right = u :: rs)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : c.head.val + 2 ≤ W)
    (hu : u.val + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    ∃ T' : List ΓH,
      Rep W (n' + c.state.val - q'.val) (M.run 1 c) L1 T' ∧
      (stepDynTM M dflt W n').run
        ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
          + (((n' + c.state.val + 4) + 1)
            + (((2 * (cellsOf W (lc c)).length + 2 * W + 4) + 1)
              + (((n' + c.state.val + 4) + 1)
                + (2 * (n' + c.state.val + 2)
                  + 2 * (cellsOf W (lc c)).length
                  + 2 * g'.val + 10 + 1)))))
        ⟨StR.entry c.state c.head, L1, hs, T⟩
      = ⟨StR.entry q' g', L1, hs, T'⟩ := by
  obtain ⟨vsL, vsR, rest, rfl, rfl, hT⟩ := hrep
  have hnh : ¬ M.halted c := by
    unfold TM.halted
    rintro (h | h)
    · exact hq1 h
    · exact hq2 h
  have hrun : M.run 1 c = ⟨q', c.left, g', c.right⟩ :=
    run_one_stay M c hnh q' g' hd
  refine ⟨hz :: (List.replicate (q'.val + 1) ho
      ++ (List.replicate (n' + c.state.val - q'.val) hz
        ++ (hs :: (cellsOf W (lc c) ++ headcell W g'.val ++ cell W u.val
          ++ cellsOf W (rs.map Fin.val) ++ hm :: rest)))), ?_, ?_⟩
  · rw [hrun, hr]
    refine ⟨lc c, u.val :: rs.map Fin.val, rest, rfl, rfl, ?_⟩
    rw [enc_cons]
  · rw [hT]
    simp only [rc, hr, List.map_cons]
    rw [enc_cons]
    rw [stepDyn_run_stay M dflt W n' c.state c.head q' g' L1 (lc c) (rs.map Fin.val)
      rest u.val hq1 hq2 hd u.isLt hW hWg hv hu he]

/-! ## 6. 主规格（`left`） -/

theorem rep_round_left {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH)
    (hrep : Rep W n' c L1 T)
    (hq1 : c.state ≠ M.accept) (hq2 : c.state ≠ M.reject)
    (q' : Fin k) (g' u w : Fin K) (rs ls : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.left))
    (hr : c.right = u :: rs) (hl : c.left = w :: ls)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : c.head.val + 2 ≤ W)
    (hu : u.val + 2 ≤ W) (hw : w.val + 2 ≤ W)
    (hne0 : (ls.map Fin.val).reverse ≠ []) (he : q'.val + 1 ≤ n') :
    ∃ T' : List ΓH,
      Rep W (n' + c.state.val - q'.val) (M.run 1 c) L1 T' ∧
      (stepDynTM M dflt W n').run
        ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
          + (((n' + c.state.val + 4) + 1)
            + (((2 * (cellsOf W (lc c)).length + 2 * W + 4) + 1)
              + (((n' + c.state.val + 4) + 1)
                + (2 * (n' + c.state.val + 2)
                  + 2 * (cellsOf W ((ls.map Fin.val).reverse)).length
                  + 2 * w.val + 10 + 1)))))
        ⟨StR.entry c.state c.head, L1, hs, T⟩
      = ⟨StR.entry q' w, L1, hs, T'⟩ := by
  obtain ⟨vsL, vsR, rest, rfl, rfl, hT⟩ := hrep
  have hnh : ¬ M.halted c := by
    unfold TM.halted
    rintro (h | h)
    · exact hq1 h
    · exact hq2 h
  have hrun : M.run 1 c = ⟨q', ls, w, g' :: c.right⟩ :=
    run_one_left M c hnh q' g' w ls hd hl
  refine ⟨hz :: (List.replicate (q'.val + 1) ho
      ++ (List.replicate (n' + c.state.val - q'.val) hz
        ++ (hs :: (cellsOf W ((ls.map Fin.val).reverse) ++ headcell W w.val
          ++ cell W g'.val ++ cell W u.val
          ++ cellsOf W (rs.map Fin.val) ++ hm :: rest)))), ?_, ?_⟩
  · rw [hrun, hr]
    refine ⟨(ls.map Fin.val).reverse, g'.val :: u.val :: rs.map Fin.val, rest, rfl, rfl, ?_⟩
    rw [enc_cons2]
  · rw [hT]
    simp only [rc, hr, lc, hl, List.map_cons, List.reverse_cons]
    rw [enc_cons]
    rw [stepDyn_run_left M dflt W n' c.state c.head q' g' L1 ((ls.map Fin.val).reverse)
      (rs.map Fin.val) rest u.val w.val hq1 hq2 hd u.isLt w.isLt hW hWg hv hu hw hne0 he]

end SimRel
end PvsNP

#print axioms PvsNP.SimRel.rep_round_right
#print axioms PvsNP.SimRel.rep_round_stay
#print axioms PvsNP.SimRel.rep_round_left
