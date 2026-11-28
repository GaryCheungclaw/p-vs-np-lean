import PvsNP.PatchSymTM
import PvsNP.SetStateTMSafe
import PvsNP.Seq
import PvsNP.SpaceBound

/-!
# S5 `patchStateTM`：状态段改写成 `encU q'`（定稿：情形 A —— 只接线）

本文件把 S4 `patchSymTM`（写符号 + 挪头标）与已有的**左侧**改状态段机
`SetStateTM.setStateTM` 串成一条流水线：

```
(patchStateTM q' W g' d) := (applyTM W g' d).seq (setStateTM q')
```

即 `patchSym ▸ patchState`：先把头格写成 `g'`、把 `hhd` 挪到位（`hhd` 已落位、符号已写），
再从 `hs` 上直接吃掉状态段改写。**机器本体一字不造**，全部是已绿件的接线。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。

---

## §0 先判断：现成的够不够？（三个问题逐条回答）

### Q1 `setStateR_run` 改写的段在哪一侧？

`PvsNP/SetStateTMRRun.lean` 的主规格：

```
(setStateTMR q').run (2q+2q'+14)
  ⟨StR.s0, L1, hs, hz :: (ho^(q+1) ++ (BL ++ cells))⟩
= ⟨StR.halt, L1, hs, hz :: (ho^(q'+1) ++ (hz^(|BL|+q−q') ++ cells))⟩
```

* 改写的是**右带**（读头右侧紧邻 `hz`，然后是 `ho^(q+1)` 段），
* **左带 `L1` 原样不动**，
* 入口要求「读头读 `hs`，右边紧跟 `hz :: ho^(q+1) :: …`」。

⇒ 这是**镜像版**（往右走）。解释器要的是**左侧**（见 Q2），方向不对，**不能直接用**。

### Q2 解释器配置段里，状态段 `encU q` 在哪一侧？

`NOTES_S5_LAYOUT.md` / `SetStateTM.lean` 头注的布局：

```
… hz^|BL| | ho^(q+1) hz | hs | 格数组（hhd 在头格首格） | hm | …
          └ 状态段 encU q ┘  └左墙┘
```

* 状态段 `encU q = ho^(q+1) :: hz` 紧贴在**左墙 `hs` 的左侧**；
* 头标 `hhd = 6` 在**格数组内部**（占头格首格），与状态段隔着 `hs`，是 `hs` 的**右侧**；
* 记号不混（`NOTES_INTERP_AUDIT.md` §四）：表项 `hw^v z`（`hw` 段）、配置格 `ho^(v+1) hz`。
  本文件吃的是后者，`ho`/`hz` 两个字形，从不碰 `hw`。

### Q3 现成的够用吗？⇒ **够，情形 A（只接线 + 合并闭式）**

仓库里**已有**左侧版：`SetStateTM.setState_run`

```
(setStateTM q').run (2q+2q'+14)
  ⟨St.s0, List.reverse (BL ++ ho^(q+1) ++ [hz]), hs, cells⟩
= ⟨St.halt, List.reverse (hz^(|BL|+q−q') ++ ho^(q'+1) ++ [hz]), hs, cells⟩
```

入口左带 = 状态段（左带按「贴头端在前」写，所以是 `reverse`），右带 `cells` 自由；
出口左带 = 新状态段，右带不动，起终点都在 `hs`。**方向正对、形状正对、步数写死。**

所以本卡不补左侧新机（情形 B 不需要），只做三件事：

1. `patchStateTM` 接线（`applyTM ▸ setStateTM` 的 `TM.seq`）；
2. 合并闭式 `patchState_run` / `patchState_run_stay` / `patchState_run_left`（步数两段相加写死）+ 出口逐字；
3. 复合定理 `patchState_mid_right`（在 `patchSym` 出口交接）+ 空间界 + `decide` 真跑实例。

⚠️ `RoundTM.lean` 已有**反序**复合（`setStateTM ▸ applyTM`，先改状态再改格）。
本文件的顺序是 `applyTM ▸ setStateTM`（头标先落位、再改状态段），是流水线真正跑的那一序，
两者不重复。`RoundTM` 未改一行。
-/

namespace PvsNP
namespace PatchState

open PvsNP.HeadTM3
open PvsNP.SpaceBound (totalLen run_totalLen_le)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- 格数组拼接（`ApplyTM.cellsOf` 的本地别名，只为本文件书写方便；可归约，不影响陈述）。 -/
abbrev cellsOf (W : ℕ) (vs : List ℕ) : List ΓH := ApplyTM.cellsOf W vs

/-! ## 1. 机器与步数 -/

/-- **流水线机**：`patchSym ▸ patchState`，即 `applyTM ▸ setStateTM`。
状态编号 `Sum.inl` 属于写符号段，`Sum.inr` 属于改状态段。 -/
def patchStateTM (q' W g' : ℕ) (d : Dir) : TM (ApplyTM.St ⊕ SetStateTM.St) ΓH :=
  (ApplyTM.applyTM W g' d).seq (SetStateTM.setStateTM q')

theorem patchState_blank (q' W g' : ℕ) (d : Dir) : (patchStateTM q' W g' d).blank = hz := rfl

theorem patchState_accept (q' W g' : ℕ) (d : Dir) :
    (patchStateTM q' W g' d).accept = Sum.inr SetStateTM.St.halt := rfl

theorem patchState_start (q' W g' : ℕ) (d : Dir) :
    (patchStateTM q' W g' d).start = Sum.inl ApplyTM.St.scan := rfl

/-- 合并步数：`patchSym` 段 `+ 1`（交接）`+ setState` 段。写死，不是 big-O。 -/
def patchStateSteps (W : ℕ) (d : Dir) (S q q' : ℕ) : ℕ :=
  PatchSym.patchSymSteps W d S + 1 + (2 * q + 2 * q' + 14)

theorem patchStateSteps_right (W S q q' : ℕ) :
    patchStateSteps W Dir.right S q q' = 2 * S + 2 * W + 5 + 1 + (2 * q + 2 * q' + 14) := by
  simp [patchStateSteps, PatchSym.patchSymSteps_right]

theorem patchStateSteps_stay (W S q q' : ℕ) :
    patchStateSteps W Dir.stay S q q' = 2 * S + 2 * W + 4 + 1 + (2 * q + 2 * q' + 14) := by
  simp [patchStateSteps, PatchSym.patchSymSteps_stay]

theorem patchStateSteps_left (W S q q' : ℕ) :
    patchStateSteps W Dir.left S q q' = 2 * S + 2 * W + 4 + 1 + (2 * q + 2 * q' + 14) := by
  simp [patchStateSteps, PatchSym.patchSymSteps_left]

/-! ## 2. 交接格局：`patchSym` 出口（复合定理的中间点） -/

/-- **`patchSym ▸ patchState` 的交接点**：跑完 `patchSym` 段（`2·|cellsL| + 2W + 5` 步），
带子交到 `setStateTM` 的起始态 `s0` 上 —— 此时 `hhd` 已落位（`headcell W u`）、
符号已写（`cell W g'`），左带上的状态段**一动没动**，就等改状态段吃掉。

这就是复合定理：前半段逐字等于 `applyTM_right` 的出口，后一段由 `seq_step_accept` 交接。 -/
theorem patchState_mid_right (q q' W g' v u : ℕ) (BL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (patchStateTM q' W g' Dir.right).run (2 * (cellsOf W vsL).length + 2 * W + 5 + 1)
      ⟨Sum.inl ApplyTM.St.scan,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
    = ⟨Sum.inr SetStateTM.St.s0,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ ApplyTM.cell W g' ++ ApplyTM.headcell W u ++ cellsOf W vsR
          ++ hm :: rest⟩ := by
  rw [show patchStateTM q' W g' Dir.right
      = (ApplyTM.applyTM W g' Dir.right).seq (SetStateTM.setStateTM q') from rfl]
  have hrun := ApplyTM.applyTM_right (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (BL ++ List.replicate (q+1) ho ++ [hz])) rest hW hWg hv
  have hsafe := ApplyTM.applyTM_safe_right (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (BL ++ List.replicate (q+1) ho ++ [hz])) rest hW hWg hv
  have hM : ∀ i < 2 * (cellsOf W vsL).length + 2 * W + 5,
      ((ApplyTM.applyTM W g' Dir.right).run i
        ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.right).accept
      ∧ ((ApplyTM.applyTM W g' Dir.right).run i
        ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.right).reject :=
    fun i hi => ⟨fun h => hsafe i hi h, fun h => hsafe i hi h⟩
  rw [show 2 * (cellsOf W vsL).length + 2 * W + 5 + 1
        = (2 * (cellsOf W vsL).length + 2 * W + 5) + 1 from by omega,
    TM.run_succ (M := (ApplyTM.applyTM W g' Dir.right).seq (SetStateTM.setStateTM q'))
      (2 * (cellsOf W vsL).length + 2 * W + 5),
    TM.seq_run_inl_from (M := ApplyTM.applyTM W g' Dir.right)
      (N := SetStateTM.setStateTM q')
      ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
      (2 * (cellsOf W vsL).length + 2 * W + 5) hM,
    hrun]
  dsimp only
  show ((ApplyTM.applyTM W g' Dir.right).seq (SetStateTM.setStateTM q')).step
      ⟨Sum.inl (ApplyTM.applyTM W g' Dir.right).accept,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ ApplyTM.cell W g' ++ ApplyTM.headcell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
    = ⟨Sum.inr (SetStateTM.setStateTM q').start,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ ApplyTM.cell W g' ++ ApplyTM.headcell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
  rw [TM.seq_step_accept]

/-! ## 3. 主规格（三向逐字）+ 合并闭式 -/

/-- **主规格（`right`）**：入口 = 状态段在左带上、当前格是头格 `v`；
`2·|cellsL| + 2W + 5 + 1 + 2q + 2q' + 14` 步后，
当前格写成 `g'`、头标挪到右邻格（`headcell W u`）、状态段改成 `encU q'`，落在 `halt`。

两段步数：S4 `2·|cellsL| + 2W + 5`（`applyTM_right`）+ 交接 `1` + S5 `2q + 2q' + 14`
（`setState_run`）。出口逐字，不弱化。 -/
theorem patchState_run (q q' W g' v u : ℕ) (BL : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (patchStateTM q' W g' Dir.right).run
        (2 * (cellsOf W vsL).length + 2 * W + 5 + 1 + (2*q + 2*q' + 14))
      ⟨Sum.inl ApplyTM.St.scan,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
    = ⟨Sum.inr SetStateTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz
          ++ List.replicate (q'+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ ApplyTM.cell W g' ++ ApplyTM.headcell W u ++ cellsOf W vsR
          ++ hm :: rest⟩ := by
  rw [show patchStateTM q' W g' Dir.right
      = (ApplyTM.applyTM W g' Dir.right).seq (SetStateTM.setStateTM q') from rfl]
  have hbl : (ApplyTM.applyTM W g' Dir.right).blank = (SetStateTM.setStateTM q').blank := rfl
  have hrun := ApplyTM.applyTM_right (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (BL ++ List.replicate (q+1) ho ++ [hz])) rest hW hWg hv
  have hsafe := ApplyTM.applyTM_safe_right (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (BL ++ List.replicate (q+1) ho ++ [hz])) rest hW hWg hv
  have hM : ∀ i < 2 * (cellsOf W vsL).length + 2 * W + 5,
      ((ApplyTM.applyTM W g' Dir.right).run i
        ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.right).accept
      ∧ ((ApplyTM.applyTM W g' Dir.right).run i
        ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.right).reject :=
    fun i hi => ⟨fun h => hsafe i hi h, fun h => hsafe i hi h⟩
  have hsafeS := SetStateTM.setState_safe (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL ++ ApplyTM.cell W g' ++ ApplyTM.headcell W u ++ cellsOf W vsR ++ hm :: rest)
  have hN : ∀ i < 2*q + 2*q' + 14,
      ((SetStateTM.setStateTM q').run i
        ⟨(SetStateTM.setStateTM q').start,
          List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.cell W g' ++ ApplyTM.headcell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').accept
      ∧ ((SetStateTM.setStateTM q').run i
        ⟨(SetStateTM.setStateTM q').start,
          List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.cell W g' ++ ApplyTM.headcell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').reject :=
    fun i hi => ⟨fun h => hsafeS i hi h, fun h => hsafeS i hi h⟩
  have hmain := TM.seq_run_accept_from'
    (M := ApplyTM.applyTM W g' Dir.right) (N := SetStateTM.setStateTM q') hbl
    ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
      cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩
    ⟨ApplyTM.St.halt,
      List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
      cellsOf W vsL ++ ApplyTM.cell W g' ++ ApplyTM.headcell W u ++ cellsOf W vsR
        ++ hm :: rest⟩
    hrun hM rfl (2*q + 2*q' + 14) hN
  rw [hmain]
  dsimp only []
  have hset := SetStateTM.setState_run (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL ++ ApplyTM.cell W g' ++ ApplyTM.headcell W u ++ cellsOf W vsR ++ hm :: rest)
  rw [show SetStateTM.St.s0 = (SetStateTM.setStateTM q').start from rfl] at hset
  rw [hset]

/-- **主规格（`stay`）**：写 `g'`、头标留在本格（`headcell W g'`），再改状态段。
步数 `2·|cellsL| + 2W + 4 + 1 + 2q + 2q' + 14`。 -/
theorem patchState_run_stay (q q' W g' v u : ℕ) (BL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH) (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (patchStateTM q' W g' Dir.stay).run
        (2 * (cellsOf W vsL).length + 2 * W + 4 + 1 + (2*q + 2*q' + 14))
      ⟨Sum.inl ApplyTM.St.scan,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
    = ⟨Sum.inr SetStateTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz
          ++ List.replicate (q'+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ ApplyTM.headcell W g' ++ ApplyTM.cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩ := by
  rw [show patchStateTM q' W g' Dir.stay
      = (ApplyTM.applyTM W g' Dir.stay).seq (SetStateTM.setStateTM q') from rfl]
  have hbl : (ApplyTM.applyTM W g' Dir.stay).blank = (SetStateTM.setStateTM q').blank := rfl
  have hrun := ApplyTM.applyTM_stay (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (BL ++ List.replicate (q+1) ho ++ [hz])) rest hW hWg hv
  have hsafe := ApplyTM.applyTM_safe_stay (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (BL ++ List.replicate (q+1) ho ++ [hz])) rest hW hWg hv
  have hM : ∀ i < 2 * (cellsOf W vsL).length + 2 * W + 4,
      ((ApplyTM.applyTM W g' Dir.stay).run i
        ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.stay).accept
      ∧ ((ApplyTM.applyTM W g' Dir.stay).run i
        ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.stay).reject :=
    fun i hi => ⟨fun h => hsafe i hi h, fun h => hsafe i hi h⟩
  have hsafeS := SetStateTM.setState_safe (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL ++ ApplyTM.headcell W g' ++ ApplyTM.cell W u ++ cellsOf W vsR ++ hm :: rest)
  have hN : ∀ i < 2*q + 2*q' + 14,
      ((SetStateTM.setStateTM q').run i
        ⟨(SetStateTM.setStateTM q').start,
          List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.headcell W g' ++ ApplyTM.cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').accept
      ∧ ((SetStateTM.setStateTM q').run i
        ⟨(SetStateTM.setStateTM q').start,
          List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ ApplyTM.headcell W g' ++ ApplyTM.cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').reject :=
    fun i hi => ⟨fun h => hsafeS i hi h, fun h => hsafeS i hi h⟩
  have hmain := TM.seq_run_accept_from'
    (M := ApplyTM.applyTM W g' Dir.stay) (N := SetStateTM.setStateTM q') hbl
    ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
      cellsOf W vsL ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩
    ⟨ApplyTM.St.halt,
      List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
      cellsOf W vsL ++ ApplyTM.headcell W g' ++ ApplyTM.cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩
    hrun hM rfl (2*q + 2*q' + 14) hN
  rw [hmain]
  dsimp only []
  have hset := SetStateTM.setState_run (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL ++ ApplyTM.headcell W g' ++ ApplyTM.cell W u ++ cellsOf W vsR ++ hm :: rest)
  rw [show SetStateTM.St.s0 = (SetStateTM.setStateTM q').start from rfl] at hset
  rw [hset]

/-- **主规格（`left`）**：写 `g'`、头标挪到左邻格（`headcell W w`），再改状态段。
要求左邻格存在（`vsL' ≠ []`）。步数 `2·|cellsL| + 2W + 4 + 1 + 2q + 2q' + 14`。 -/
theorem patchState_run_left (q q' W g' v u w : ℕ) (BL : List ΓH) (vsL' vsR : List ℕ)
    (rest : List ΓH) (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W)
    (hne0 : vsL' ≠ []) :
    (patchStateTM q' W g' Dir.left).run
        (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4 + 1 + (2*q + 2*q' + 14))
      ⟨Sum.inl ApplyTM.St.scan,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W (vsL' ++ [w]) ++ ApplyTM.headcell W v ++ ApplyTM.cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
    = ⟨Sum.inr SetStateTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz
          ++ List.replicate (q'+1) ho ++ [hz]), hs,
        cellsOf W vsL' ++ ApplyTM.headcell W w ++ ApplyTM.cell W g' ++ ApplyTM.cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩ := by
  rw [show patchStateTM q' W g' Dir.left
      = (ApplyTM.applyTM W g' Dir.left).seq (SetStateTM.setStateTM q') from rfl]
  have hbl : (ApplyTM.applyTM W g' Dir.left).blank = (SetStateTM.setStateTM q').blank := rfl
  have hrun := ApplyTM.applyTM_left (W := W) (g' := g') (v := v) (u := u) (w := w)
    (vsL' := vsL') (vsR := vsR)
    (List.reverse (BL ++ List.replicate (q+1) ho ++ [hz])) rest hW hWg hv hw hne0
  have hsafe := ApplyTM.applyTM_safe_left (W := W) (g' := g') (v := v) (u := u) (w := w)
    (vsL' := vsL') (vsR := vsR)
    (List.reverse (BL ++ List.replicate (q+1) ho ++ [hz])) rest hW hWg hv hw hne0
  have hM : ∀ i < 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4,
      ((ApplyTM.applyTM W g' Dir.left).run i
        ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W (vsL' ++ [w]) ++ ApplyTM.headcell W v ++ ApplyTM.cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.left).accept
      ∧ ((ApplyTM.applyTM W g' Dir.left).run i
        ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W (vsL' ++ [w]) ++ ApplyTM.headcell W v ++ ApplyTM.cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.left).reject :=
    fun i hi => ⟨fun h => hsafe i hi h, fun h => hsafe i hi h⟩
  have hsafeS := SetStateTM.setState_safe (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL' ++ ApplyTM.headcell W w ++ ApplyTM.cell W g' ++ ApplyTM.cell W u
      ++ cellsOf W vsR ++ hm :: rest)
  have hN : ∀ i < 2*q + 2*q' + 14,
      ((SetStateTM.setStateTM q').run i
        ⟨(SetStateTM.setStateTM q').start,
          List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL' ++ ApplyTM.headcell W w ++ ApplyTM.cell W g' ++ ApplyTM.cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').accept
      ∧ ((SetStateTM.setStateTM q').run i
        ⟨(SetStateTM.setStateTM q').start,
          List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL' ++ ApplyTM.headcell W w ++ ApplyTM.cell W g' ++ ApplyTM.cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').reject :=
    fun i hi => ⟨fun h => hsafeS i hi h, fun h => hsafeS i hi h⟩
  have hmain := TM.seq_run_accept_from'
    (M := ApplyTM.applyTM W g' Dir.left) (N := SetStateTM.setStateTM q') hbl
    ⟨ApplyTM.St.scan, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
      cellsOf W (vsL' ++ [w]) ++ ApplyTM.headcell W v ++ ApplyTM.cell W u
        ++ cellsOf W vsR ++ hm :: rest⟩
    ⟨ApplyTM.St.halt,
      List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
      cellsOf W vsL' ++ ApplyTM.headcell W w ++ ApplyTM.cell W g' ++ ApplyTM.cell W u
        ++ cellsOf W vsR ++ hm :: rest⟩
    hrun hM rfl (2*q + 2*q' + 14) hN
  rw [hmain]
  dsimp only []
  have hset := SetStateTM.setState_run (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL' ++ ApplyTM.headcell W w ++ ApplyTM.cell W g' ++ ApplyTM.cell W u
      ++ cellsOf W vsR ++ hm :: rest)
  rw [show SetStateTM.St.s0 = (SetStateTM.setStateTM q').start from rfl] at hset
  rw [hset]

/-- **「从 `patchSym` 出口直接吃到」**：把 `patchState_run` 的入口换成 `patchSym` 的出口格局
（`hhd` 已落位、符号已写），后一段就是 `setState_run` 本身，步数 `2q+2q'+14`。

这是卡片两种读法都覆盖的那一条：入口是 `patchSym` 出口，出口是状态段改完。 -/
theorem patchState_run_from_sym_exit (q q' : ℕ) (BL : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : q' + 1 ≤ BL.length) (cells : List ΓH) :
    (patchStateTM q' 0 0 Dir.stay).run (2*q + 2*q' + 14)
      ⟨Sum.inr SetStateTM.St.s0,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs, cells⟩
    = ⟨Sum.inr SetStateTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz
          ++ List.replicate (q'+1) ho ++ [hz]), hs, cells⟩ := by
  rw [show patchStateTM q' 0 0 Dir.stay
      = (ApplyTM.applyTM 0 0 Dir.stay).seq (SetStateTM.setStateTM q') from rfl]
  have hsafe := SetStateTM.setState_safe (q := q) (q' := q') (BL := BL) hl hlen cells
  have key : ((ApplyTM.applyTM 0 0 Dir.stay).seq (SetStateTM.setStateTM q')).run
        (2*q + 2*q' + 14)
      ⟨Sum.inr (SetStateTM.setStateTM q').start,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs, cells⟩
    = ⟨Sum.inr SetStateTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz
          ++ List.replicate (q'+1) ho ++ [hz]), hs, cells⟩ := by
    -- 复合机在 `inr` 半边与 `setStateTM` 同步（`N` 未停机）
    rw [TM.seq_run_inr (M := ApplyTM.applyTM 0 0 Dir.stay) (N := SetStateTM.setStateTM q') rfl
      (List.reverse (BL ++ List.replicate (q+1) ho ++ [hz])) hs cells (2*q + 2*q' + 14)
      (fun i hi => ⟨fun h => hsafe i hi h, fun h => hsafe i hi h⟩)]
    rw [show (SetStateTM.setStateTM q').run (2*q + 2*q' + 14)
          ⟨(SetStateTM.setStateTM q').start,
            List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs, cells⟩
        = ⟨SetStateTM.St.halt,
            List.reverse (List.replicate (BL.length + q - q') hz
              ++ List.replicate (q'+1) ho ++ [hz]), hs, cells⟩ from
      SetStateTM.setState_run (q := q) (q' := q') (BL := BL) hl hlen cells]
  exact key

/-! ## 4. 空间界（复合不额外花空间，整趟 `≤ 入口 + 步数`） -/

/-- **通用空间界**：跑 `t ≤ T` 步，带长 `≤ 入口带长 + T`。 -/
theorem patchState_space (q' W g' : ℕ) (d : Dir) (T : ℕ)
    (e : Cfg (ApplyTM.St ⊕ SetStateTM.St) ΓH) :
    ∀ t, t ≤ T → totalLen ((patchStateTM q' W g' d).run t e) ≤ totalLen e + T := by
  intro t ht
  have h := run_totalLen_le (patchStateTM q' W g' d) t e
  omega

/-- 主规格（`right`）的空间界：`T = 2S + 2W + 5 + 1 + 2q + 2q' + 14`。 -/
theorem patchState_space_right (q q' W g' S : ℕ)
    (e : Cfg (ApplyTM.St ⊕ SetStateTM.St) ΓH) :
    ∀ t, t ≤ patchStateSteps W Dir.right S q q' →
      totalLen ((patchStateTM q' W g' Dir.right).run t e)
        ≤ totalLen e + (2 * S + 2 * W + 5 + 1 + (2*q + 2*q' + 14)) := by
  intro t ht
  have h := patchState_space q' W g' Dir.right
    (2 * S + 2 * W + 5 + 1 + (2*q + 2*q' + 14)) e t (by
      simpa [patchStateSteps, PatchSym.patchSymSteps_right] using ht)
  simpa using h

/-! ## 5. 端到端实测（`decide`）

参数：`W = 4`（保证 `g'+3 ≤ W`、`v+2 ≤ W`）、`g' = ho = 1`、`v = u = 0`、`vsL = vsR = []`、
`rest = []`（右带收尾 `hm`）。`BL = [hz, hz]`（`n = 2`，满足 `q'+1 ≤ 2`）。

两实例 `q ≠ q'` 各走一个方向：`q = 1 → q' = 0`（段缩一格）、`q = 0 → q' = 1`（段长一格）。 -/

/-- 实例 1（`right`）：`q = 1, q' = 0`，步数 `13 + 1 + 16 = 30`。
右带 `headcell 0 ++ cell 0 ++ [hm]` → `cell 1 ++ headcell 0 ++ [hm]`；
左带 `ho^2 hz`（`0,1,1,0,0`）→ `hz ho hz hz`（`0,1,0,0,0`，段缩一格，空位并进 `hz` 区）。 -/
theorem patchState_ex_right_shrink :
    (patchStateTM 0 4 1 Dir.right).run 30
      ⟨Sum.inl ApplyTM.St.scan, [0, 1, 1, 0, 0], hs,
        [6, 1, 0, 0, 0, 1, 0, 0, 7]⟩
    = ⟨Sum.inr SetStateTM.St.halt, [0, 1, 0, 0, 0], hs,
        [0, 1, 1, 0, 6, 1, 0, 0, 7]⟩ := by
  decide

/-- 实例 2（`stay`）：`q = 0, q' = 1`，步数 `12 + 1 + 16 = 29`。
头标留在本格、写成 `headcell 1`（`hhd` 占位 + `ho^2 hz`）；
左带 `ho hz hz`（`0,1,0,0`）→ `ho^2 hz`（`0,1,1,0`，段长一格，吃掉一格 `hz`）。 -/
theorem patchState_ex_stay_grow :
    (patchStateTM 1 4 1 Dir.stay).run 29
      ⟨Sum.inl ApplyTM.St.scan, [0, 1, 0, 0], hs,
        [6, 1, 0, 0, 0, 1, 0, 0, 7]⟩
    = ⟨Sum.inr SetStateTM.St.halt, [0, 1, 1, 0], hs,
        [6, 1, 1, 0, 0, 1, 0, 0, 7]⟩ := by
  decide

end PatchState
end PvsNP

#print axioms PvsNP.PatchState.patchState_mid_right
#print axioms PvsNP.PatchState.patchState_run
#print axioms PvsNP.PatchState.patchState_run_stay
#print axioms PvsNP.PatchState.patchState_run_left
#print axioms PvsNP.PatchState.patchState_run_from_sym_exit
#print axioms PvsNP.PatchState.patchState_space
#print axioms PvsNP.PatchState.patchState_space_right
#print axioms PvsNP.PatchState.patchState_ex_right_shrink
#print axioms PvsNP.PatchState.patchState_ex_stay_grow
