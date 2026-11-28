import PvsNP.WalkPosH
import PvsNP.RoundMachine
import PvsNP.RearmLoopFull

/-!
# `WallRoundH`：从墙到墙的**完整一圈**（回合 ▸ 标块 ▸ 回墙 ▸ 收数 ▸ 收尾）

`WalkPosH` 交付了「去程 → 标块 → 复原 → 回程」的**自闭合**一趟（`wallRoundTrip_run`），
`RearmLoopFull` 交付了「回合走后，`cntRearmTM` 把块里 `q''` 个 `hj` 收成 `hw`」的连程。
本文件把两者和 `RoundMachine.roundFull3_run` 接到一张**形状对账表**上，交出整圈：

```
stateIn n q q'  --① 回合：patch ▸ setState ▸ reset-->  stateOut n q q'
                --② 去程+标块：hw^q'' ↦ hj^q''------>  块尾（带子卷起）
                --③ 空手回墙：一个字都不写回-------->  墙（块仍是 hj^q''）
                --④ 收数 q'' 圈 + 收尾 hz 程-------->  stateIn (n+q-q'') q' q''
```

出口左带 = `stateIn (n+q-q'') q' q''`、参数区 = `pRegion W g' q'' d`（`pRegionC_zero`）
—— 与入口**同形**，只是三元组 `(n,q,q')` 变成 `(n+q-q'', q', q'')`：整圈就是一步模拟。

## 两处几何对不上，逐条如实交代

1. **顺序**：`markVerify_wp` 的出口读头在**块尾**、带子卷在左带；而 `roundFull3_run`、
   `rearmLoop_run/exit` 都要求「读头在墙 `hs`、右侧整条带子」。所以标块腿不能排在回合腿
   **之前**，也不能排在那两腿**之后**（那时块已复原成 `hw`，`rearmLoop_run` 的入口带形
   `pRegionC W g' q'' 0` 要的是 `hj`）——只能夹在中间。本文件按「回合 → 标块腿 → 收数腿」排。
2. **回墙腿必须「不写回」**：`WalkPosH.walkBack_run` 顺手把 `hj^q'' ↦ hw^q''` 复原，
   标就没了，后面 `rearmLoop_run` 用不了。可是 `wpTM` 的 δ 里 `unm0` 只有一条
   `(.unm, g, Dir.left)`，而 `unm` 见 `hj` 必写 `hw` —— **`wpTM` 无法「不写回」地左穿块**
   （差一格 δ）。最小改法：把「转身 + 空手左行」独立成一台三态小机 `retTM`
   （`turn ↦ walk` 原地、`walk` 见 `hs` 停、其余左移不写），带子与 `wpTM` 逐字相接。
   这不是凑：`wpTM` 的两条腿（复原 / 不复原）本就该是两台 δ 不同的机。

## 交接（只有状态标签不同，带子逐字）

| 处 | 前机出口 | 后机入口 |
|---|---|---|
| ①→② | `Sum.inr RSt.done` | `WS.scan` |
| ②→③ | `WS.unm0` | `RT.turn` |
| ③→④ | `RT.done` | `Sum.inl CS.arm`（`stateOut = rearmTape 0 q' (n+q)`） |

零 sorry、零 admit。不动任何已绿件。
-/

set_option autoImplicit false

namespace PvsNP
namespace WallRoundH

open PvsNP.HeadTM3
open PvsNP.RearmCount
open PvsNP.MarkPreH
open PvsNP.RearmCountLoop
open PvsNP.WalkPosH
open PvsNP.RoundDrv (stateIn stateOut)
open PvsNP.ApplyTM (cellsOf headcell cell)

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 0. 空手回墙机 `retTM`（`wpTM` 缺的那一格 δ，独立成机） -/

/-- 状态：`turn`（原地交棒）、`walk`（左行，撞 `hs` 停）、`done`（停机）。 -/
inductive RT
  | turn | walk | done
  deriving DecidableEq, Repr

/-- 转移表：左行**原样写回**（`hj` 不动、`ho`/`hm`/`hw` 不动），只在 `hs` 上停。 -/
def rδ : RT → ΓH → RT × ΓH × Dir
  | .turn, g => (.walk, g, Dir.stay)
  | .walk, g => if g = hs then (.done, g, Dir.stay) else (.walk, g, Dir.left)
  | .done, g => (.done, g, Dir.stay)

/-- 空手回墙机。空白 `hz`、输入 `hw`、接受 = 拒绝 = `done`。 -/
def retTM : TM RT ΓH where
  start := .turn
  accept := .done
  reject := .done
  blank := hz
  inp := inpB
  δ := rδ

/-- 带上「读头 + 右带」的展开形（与 `WalkPosH.cfW` 同款）。 -/
def cfR (q : RT) (L : List ΓH) : List ΓH → Cfg RT ΓH
  | [] => ⟨q, L, hz, []⟩
  | a :: t => ⟨q, L, a, t⟩

theorem run_one_R (c : Cfg RT ΓH) : retTM.run 1 c = retTM.step c := rfl

/-- 任意状态单步（`done` 之外都不停机）。 -/
theorem stepR (q q' : RT) (a a' : ΓH) (dd : Dir)
    (hA : q ≠ RT.done) (hδ : retTM.δ q a = (q', a', dd)) (L r : List ΓH) :
    retTM.run 1 ⟨q, L, a, r⟩ = retTM.move q' L a' r dd := by
  have hh : ¬ retTM.halted ⟨q, L, a, r⟩ := by
    show ¬(q = RT.done ∨ q = RT.done)
    simp [hA]
  have hstep : retTM.step ⟨q, L, a, r⟩ = retTM.move q' L a' r dd := by
    unfold TM.step
    rw [if_neg hh, hδ]
  rw [run_one_R, hstep]

theorem d_turn (g : ΓH) : retTM.δ RT.turn g = (RT.walk, g, Dir.stay) := by
  simp [retTM, rδ]

theorem d_walk_hs : retTM.δ RT.walk hs = (RT.done, hs, Dir.stay) := by
  decide

theorem d_walk_other (g : ΓH) (h : g ≠ hs) :
    retTM.δ RT.walk g = (RT.walk, g, Dir.left) := by
  simp [retTM, rδ, h]

theorem s_turn (g : ΓH) (L : List ΓH) (t : List ΓH) :
    retTM.run 1 (cfR RT.turn L (g :: t)) = cfR RT.walk L (g :: t) := by
  rw [show cfR RT.turn L (g :: t) = ⟨RT.turn, L, g, t⟩ from rfl,
    stepR RT.turn RT.walk g g Dir.stay (by decide) (d_turn g) L t]
  rfl

theorem s_walk_other (g : ΓH) (h : g ≠ hs) (b : ΓH) (L : List ΓH) (t : List ΓH) :
    retTM.run 1 (cfR RT.walk (b :: L) (g :: t)) = cfR RT.walk L (b :: g :: t) := by
  rw [show cfR RT.walk (b :: L) (g :: t) = ⟨RT.walk, b :: L, g, t⟩ from rfl,
    stepR RT.walk RT.walk g g Dir.left (by decide) (d_walk_other g h) (b :: L) t]
  rfl

theorem s_walk_hs (L : List ΓH) (t : List ΓH) :
    retTM.run 1 (cfR RT.walk L (hs :: t)) = cfR RT.done L (hs :: t) := by
  rw [show cfR RT.walk L (hs :: t) = ⟨RT.walk, L, hs, t⟩ from rfl,
    stepR RT.walk RT.done hs hs Dir.stay (by decide) d_walk_hs L t]
  rfl

/-- 空手左行回墙：从任意 `a0` 左穿 `A`，撞 `hs` 停（`|A| + 2` 步），**一字不写**。 -/
theorem retWalk (A : List ΓH) (hA : hs ∉ A) (a0 : ΓH) (ha0 : a0 ≠ hs)
    (L t : List ΓH) :
    retTM.run (A.length + 2) (cfR RT.walk (A ++ hs :: L) (a0 :: t))
      = cfR RT.done L (hs :: (A.reverse ++ a0 :: t)) := by
  induction A generalizing a0 t with
  | nil =>
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, List.nil_append, TM.run_add,
      s_walk_other a0 ha0 hs L t]
    simp only [List.reverse_nil, List.nil_append]
    exact s_walk_hs L (a0 :: t)
  | cons b A' ih =>
    have hb : b ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    rw [show (b :: A').length + 2 = 1 + (A'.length + 2) from by
        rw [List.length_cons]; omega,
      TM.run_add, List.cons_append, s_walk_other a0 ha0 b (A' ++ hs :: L) t,
      ih hA' b hb (a0 :: t)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 1. ② 去程 + 标块（`wpTM`）：`cells ⊕ hm ⊕ pRegion` ⇒ 块尾、块成 `hj^q''` -/

/-- `pRegion W g' q'' d` 摊成 `walkToBlock_run` 要的嵌套形（`q'' ≥ 1`）。 -/
theorem pRegion_nest (W g' q'' : ℕ) (d : Dir) (hq : 1 ≤ q'') :
    PvsNP.UniformStep.pRegion W g' q'' d
      = List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho ::
          (hw :: (List.replicate (q'' - 1) hw ++ ho :: PvsNP.UniformStep.dblk d))) := by
  rw [PvsNP.UniformStep.pRegion, rep_eq_succ q'' hw hq]
  simp [List.append_assoc]

/-- **② 标块腿**：从墙 `hs` 出发（`WS.scan`），右行穿 `cells`、`hm`、参数区两段，
在计数块上把 `hw^q''` 标成 `hj^q''`，停在块尾的 `ho` 上、状态 `unm0`。
步数 `(|cells| + W + g' + 5) + (q'' + 1)`。 -/
theorem markTrip_run (W g' q'' : ℕ) (d : Dir) (cells rest L : List ΓH)
    (hmc : hm ∉ cells) (hq : 1 ≤ q'') :
    wpTM.run ((cells.length + W + g' + 5) + (q'' + 1))
      ⟨WS.scan, L, hs, cells ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' d ++ hz :: rest)⟩
      = ⟨WS.unm0, List.replicate q'' hj ++ readyLeft W g' cells (hs :: L), ho,
          PvsNP.UniformStep.dblk d ++ hz :: rest⟩ := by
  have h1 : wpTM.run (cells.length + W + g' + 5)
      ⟨WS.scan, L, hs, cells ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' d ++ hz :: rest)⟩
      = ⟨WS.mk MS.go, readyLeft W g' cells (hs :: L), hw,
          List.replicate (q'' - 1) hw ++ ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)⟩ := by
    rw [pRegion_nest W g' q'' d hq]
    simp only [List.append_assoc, List.cons_append]
    exact walkToBlock_run W g' cells
      (List.replicate (q'' - 1) hw ++ ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)) L hmc
  have h2 : wpTM.run (q'' + 1)
      ⟨WS.mk MS.go, readyLeft W g' cells (hs :: L), hw,
        List.replicate (q'' - 1) hw ++ ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)⟩
      = ⟨WS.unm0, List.replicate q'' hj ++ readyLeft W g' cells (hs :: L), ho,
          PvsNP.UniformStep.dblk d ++ hz :: rest⟩ :=
    markVerify_wp q'' _ (PvsNP.UniformStep.dblk d ++ hz :: rest) hq
  rw [TM.run_add, h1, h2]

/-! ## 2. ③ 空手回墙（`retTM`）：块保持 `hj^q''`，带子整条摊回右侧 -/

/-- **③ 回墙腿**：从块尾 `ho`（左带 `hj^q'' ++ readyLeft`）出发，`turn` 一步、左行不写，
撞 `hs` 停。步数 `|cells| + W + g' + q'' + 6`；出口带形逐字
`cells ++ hm :: (pRegionC W g' q'' 0 d ++ hz :: rest)`（块= `hj^q''`，标没丢）。 -/
theorem retRun (W g' q'' : ℕ) (d : Dir) (cells rest L : List ΓH)
    (hsc : hs ∉ cells) :
    retTM.run (cells.length + W + g' + q'' + 6)
      ⟨RT.turn, List.replicate q'' hj ++ readyLeft W g' cells (hs :: L), ho,
        PvsNP.UniformStep.dblk d ++ hz :: rest⟩
      = ⟨RT.done, L, hs, cells ++ hm :: (pRegionC W g' q'' 0 d ++ hz :: rest)⟩ := by
  set R0 := PvsNP.UniformStep.dblk d ++ hz :: rest with hR0
  set A := List.replicate q'' hj ++ (ho :: (List.replicate g' hw ++
    (ho :: (List.replicate W hw ++ (hm :: cells.reverse))))) with hA
  have hAsc : hs ∉ A := by
    rw [hA]
    simp [hsc, show hs ≠ ho from by decide, show hs ≠ hm from by decide,
      show hs ≠ hw from by decide, show hs ≠ hj from by decide, List.mem_reverse]
  have e1 : retTM.run 1
      ⟨RT.turn, List.replicate q'' hj ++ readyLeft W g' cells (hs :: L), ho, R0⟩
      = ⟨RT.walk, A ++ hs :: L, ho, R0⟩ := by
    have he : List.replicate q'' hj ++ readyLeft W g' cells (hs :: L) = A ++ hs :: L := by
      rw [hA]
      simp only [readyLeft, List.append_assoc, List.cons_append]
    rw [he]
    exact s_turn ho _ R0
  have e2 : retTM.run (A.length + 2) ⟨RT.walk, A ++ hs :: L, ho, R0⟩
      = ⟨RT.done, L, hs, A.reverse ++ ho :: R0⟩ :=
    retWalk A hAsc ho ho_ne_hs L R0
  rw [show cells.length + W + g' + q'' + 6 = 1 + (A.length + 2) from by
      rw [hA]; simp [List.length_append, List.length_replicate]; omega,
    TM.run_add, e1, e2, hA, hR0]
  simp only [List.append_assoc, List.cons_append, List.reverse_append,
    List.reverse_replicate, List.reverse_cons, List.reverse_reverse, List.nil_append,
    pRegionC, List.replicate_zero, List.append_nil]

/-! ## 3. ④ 收数 + 收尾（`cntRearmTM`，`RearmLoopFull.rearmLoopFull_run` 原样引用） -/

/-- **④ 收数腿**：从墙 `hs`（`CS.arm`、左带 `rearmTape 0 q' (n+q)`）出发，
`q''` 圈 `hw` 程 + 收尾 `hz` 程，出口左带 `stateIn (n+q-q'') q' q''`、
参数区 `pRegionC W g' 0 q'' d`（全 `hw`，复原）。 -/
theorem rearmTrip_run (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1q : 1 ≤ q'') (hc : q'' ≤ n + q) :
    (cntRearmTM hz).run (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9))
      ((cntRearmTM hw).run (q'' * (2*(cells.length + W + g' + q'') + 2*q' + 21))
        ⟨Sum.inl CS.arm, rearmTape 0 q' (n + q), hs,
          cells ++ hm :: (pRegionC W g' q'' 0 d ++ hz :: rest)⟩)
    = ⟨Sum.inr PvsNP.RearmH.RS.halt, stateIn (n + q - q'') q' q'', hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
  PvsNP.RearmLoopFull.rearmLoopFull_run n q q' W g' q'' d cells rest hmc hsc h1q hc

/-! ## 3.5 回合出口的模拟区（`cell W g'` 与 `headcell W u` 对调）里没有 `hm` / `hs` -/

/-- 拆分辅助：`cellsOf vsL ++ cell g' ++ headcell u ++ cellsOf vsR` 的成员。 -/
theorem mem_swap_split (c : ΓH) (W g' u : ℕ) (vsL vsR : List ℕ)
    (h : c ∈ cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR) :
    c ∈ cellsOf W vsL ∨ c ∈ cell W g' ∨ c ∈ headcell W u ∨ c ∈ cellsOf W vsR := by
  rcases List.mem_append.mp h with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · rcases List.mem_append.mp h2 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h1))

theorem hm_notMem_cellsSwap (W g' u : ℕ) (vsL vsR : List ℕ) :
    hm ∉ cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR := by
  intro h
  rcases mem_swap_split hm W g' u vsL vsR h with h1 | h1 | h1 | h1
  · exact PvsNP.UniformStep.hm_notMem_cellsOf W vsL h1
  · exact PvsNP.UniformStep.hm_notMem_cell W g' h1
  · exact PvsNP.UniformStep.hm_notMem_headcell W u h1
  · exact PvsNP.UniformStep.hm_notMem_cellsOf W vsR h1

theorem hs_notMem_cellsSwap (W g' u : ℕ) (vsL vsR : List ℕ) :
    hs ∉ cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR := by
  intro h
  rcases mem_swap_split hs W g' u vsL vsR h with h1 | h1 | h1 | h1
  · exact PvsNP.ApplyTM.hs_notMem_cellsOf W vsL h1
  · exact PvsNP.ApplyTM.hs_notMem_cell W g' h1
  · exact PvsNP.UniformStep.hs_notMem_headcell W u h1
  · exact PvsNP.ApplyTM.hs_notMem_cellsOf W vsR h1

/-! ## 4. 整圈：形状对账表（四段 `run` + 交接点逐字相接） -/

/-- **从墙到墙的完整一圈**（配置级）：

入口 `⟨Sum.inl (Sum.inl PS.pre), stateIn n q q'', hs, S ⊕ hm :: pRegion W g' q'' Dir.right …⟩`
（读头在墙、左带状态段、右带模拟区 + 参数区，计数块 `hw^q''`）。

四段：① `roundFull3_run`（`patchSymFrom ▸ setStateFrom ▸ resetTM`）→ ② 标块腿（`wpTM`）
→ ③ 空手回墙（`retTM`）→ ④ 收数 + 收尾（`cntRearmTM`）。

出口 `⟨Sum.inr PvsNP.RearmH.RS.halt, stateIn (n+q-q'') q'' q'', hs, S' ⊕ hm :: pRegionC W g' 0 q'' …⟩`
—— `pRegionC_zero` 后参数区就是 `pRegion W g' q'' Dir.right`，与入口同形（三元组滚动）。

**交接**（只有状态标签不同、带子逐字，见文件头表）；`roundFull3_run` 的两条相位不停机
（`h1nh`/`h2nh`）原样收成前提 —— 仓库里这两台机的逐相位账尚未导出（B/C 线已如实记录）。 -/
theorem wallToWall_run (W g' n q q'' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (h1q : 1 ≤ q'') (hn : 1 ≤ n) (hc : q'' ≤ n + q)
    (h1nh : ∀ i < (2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q'' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10),
        (PvsNP.UniformStep.patchSymFrom.run i
          ⟨PvsNP.UniformStep.PS.pre, stateIn n q q'', hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' Dir.right ++ hz :: rest)⟩).state
          ≠ PvsNP.UniformStep.PS.halt)
    (h2nh : ∀ i < (2*q'' + 2*q + 12),
        (PvsNP.UniformState.SetStateFrom.setStateFrom.run i
          ⟨PvsNP.UniformState.SetStateFrom.SSt.s0, stateIn n q q'', hs,
            cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
              ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' Dir.right ++ hz :: rest)⟩).state
          ≠ PvsNP.UniformState.SetStateFrom.SSt.done) :
    -- ① 回合：stateIn → stateOut（= rearmTape 0 q'' (n+q)），模拟区 `v,u ↦ g',u`
    (PvsNP.RoundMachine.roundFull3TM.run
        ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q'' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          + 1 + (2*q'' + 2*q + 12) + 1 + 1)
      ⟨Sum.inl (Sum.inl PvsNP.UniformStep.PS.pre), stateIn n q q'', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' Dir.right ++ hz :: rest)⟩
      = ⟨Sum.inr PvsNP.RoundDrv.RSt.done, stateOut n q q'', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' Dir.right ++ hz :: rest)⟩)
    -- ② 标块腿：hw^q'' ↦ hj^q''，停在块尾
  ∧ (wpTM.run ((cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR).length
        + W + g' + 5 + (q'' + 1))
      ⟨WS.scan, stateOut n q q'', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' Dir.right ++ hz :: rest)⟩
      = ⟨WS.unm0, List.replicate q'' hj ++ readyLeft W g'
          (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR)
          (hs :: stateOut n q q''), ho,
          PvsNP.UniformStep.dblk Dir.right ++ hz :: rest⟩)
    -- ③ 空手回墙：一字不写，块保持 hj^q''
  ∧ (retTM.run ((cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR).length
        + W + g' + q'' + 6)
      ⟨RT.turn, List.replicate q'' hj ++ readyLeft W g'
          (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR)
          (hs :: stateOut n q q''), ho,
        PvsNP.UniformStep.dblk Dir.right ++ hz :: rest⟩
      = ⟨RT.done, stateOut n q q'', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegionC W g' q'' 0 Dir.right ++ hz :: rest)⟩)
    -- ④ 收数 q'' 圈 + 收尾：块复原成 hw^q''，状态段 stateIn (n+q-q'') q'' q''
  ∧ ((cntRearmTM hz).run
        (2*((cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR).length + W + g')
          + 9 + 1 + (2*q'' + 2*q'' + 9))
      ((cntRearmTM hw).run
        (q'' * (2*((cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR).length
          + W + g' + q'') + 2*q'' + 21))
        ⟨Sum.inl CS.arm, rearmTape 0 q'' (n + q), hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegionC W g' q'' 0 Dir.right ++ hz :: rest)⟩)
      = ⟨Sum.inr PvsNP.RearmH.RS.halt, stateIn (n + q - q'') q'' q'', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegionC W g' 0 q'' Dir.right ++ hz :: rest)⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (PvsNP.RoundMachine.roundFull3_run W g' q q'' v u vsL vsR n rest
      hW hWg hv hg1 h1q hn hc h1nh h2nh).1
  · exact markTrip_run W g' q'' Dir.right
      (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR) rest
      (stateOut n q q'')
      (hm_notMem_cellsSwap W g' u vsL vsR) h1q
  · exact retRun W g' q'' Dir.right
      (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR) rest
      (stateOut n q q'')
      (hs_notMem_cellsSwap W g' u vsL vsR)
  · exact rearmTrip_run n q q'' W g' q'' Dir.right
      (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR) rest
      (hm_notMem_cellsSwap W g' u vsL vsR)
      (hs_notMem_cellsSwap W g' u vsL vsR) h1q hc

/-! ## 5. 收口：出口就是下一圈的入口（同形） -/

/-- ④ 的出口左带 `stateOut = rearmTape`：接得上（对齐 `stateOut_eq_rearmTape`）。 -/
theorem wallToWall_stateOut_eq_rearmTape (n q q'' : ℕ) :
    stateOut n q q'' = rearmTape 0 q'' (n + q) :=
  stateOut_eq_rearmTape n q q''

/-- ④ 出口参数区 = 原 `pRegion`：下一圈照样能标、能读（`pRegionC_zero`）。 -/
theorem wallToWall_region (W g' q'' : ℕ) (d : Dir) :
    pRegionC W g' 0 q'' d = PvsNP.UniformStep.pRegion W g' q'' d :=
  pRegionC_zero W g' q'' d

end WallRoundH
end PvsNP

#print axioms PvsNP.WallRoundH.retWalk
#print axioms PvsNP.WallRoundH.markTrip_run
#print axioms PvsNP.WallRoundH.retRun
#print axioms PvsNP.WallRoundH.rearmTrip_run
#print axioms PvsNP.WallRoundH.wallToWall_run
