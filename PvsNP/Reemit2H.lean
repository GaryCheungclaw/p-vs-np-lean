import PvsNP.ReemitH
import PvsNP.ChkStateH

/-!
# `Reemit2H`：两段交换机 `reemitTwoTM` —— `A B ↦ B A`（`A = ho^a`、`B = ho^b`）

`NOTES_REEMIT_PLAN.md` §4 的落地。要点（为什么不能白拿单段机）：

* 单段机的「写次序 = 读次序」（都从左往右）；交换必须**从右往左读**源区
  （先把 `B` 搬到目标区，再搬 `A`）——因为两段都是 `ho` 串，段内顺序无所谓，
  从右往左读 + 从左往右写正好得到 `B A`。
* 从右往左读 ⇒ 已读格必须留**等长标记** `hm`（已吃区与定界 `hz` 不能混，否则走不回游标）。
* 目标区里「写进去的 `ho`」用 `hy` 记（收尾扫时 `hy → ho`）、段间定界写 `hm`
  （收尾扫时 `hm → hz`），这样**回程扫描不需要分两相**：`hy/hm/hk1` 一路向左，
  停在第一个别的符号上（游标必是 `ho/hz/hx`）。

## 带上布局

```
hx  ho^a hz ho^b  |  hk1  |  hz^(a+b+2)  |  hx  D
└──── 源区 S ────┘  分隔     └─ 目标区 ─┘   墙
```

入口：读头在左墙 `hx` 上、状态 20（先向右寻到 `hk1`，退一格压到源区最右格）。
出口（逐字）：

```
hx  hz^(a+b+2)  |  ho^b hz ho^a hz  |  hx  D
    └源区吃空 + 分隔─┘  └─ 交换后的结果 ─┘
```

## 相位（状态是 `ℕ`；`30` accept、`31` reject）

| 相 | 干什么 |
|---|---|
| 20 | 寻位：右行过 `hx/ho/hz`，遇 `hk1` 一步转 0、左移一格（压在源区最右格） |
| 0 | 游标：`ho` ⇒ 吃（写 `hm`）、转 1；`hz`（段间定界）⇒ 吃、转 5；`hx` ⇒ 转 9 |
| 1 / 5 | 右行过吃空的 `hm` 到 `hk1`，转 2 / 6 |
| 2 / 6 | 右行过目标区已写 `hy/hm/hk1`，第一个空白上写 `hy` / `hm`，转 3（左移） |
| 3 | 左行过 `hy/hm/hk1`，停在别的符号上，转 0 |
| 9 | 收尾：`hy → ho`、`hm → hz`、`hk1 → hz`，到右墙 `hx` ⇒ accept |

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace Reemit2H

open PvsNP.HeadTM3

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## 0a. 符号互异（`decide`）—— 让 `simp` 能化简转移表里的 `if`。 -/
theorem nhz_ho : hz ≠ ho := by decide
theorem nhz_hk1 : hz ≠ hk1 := by decide
theorem nhz_hx : hz ≠ hx := by decide
theorem nhz_hk2 : hz ≠ hk2 := by decide
theorem nhz_hy : hz ≠ hy := by decide
theorem nhz_hj : hz ≠ hj := by decide
theorem nhz_hm : hz ≠ hm := by decide
theorem nhz_hw : hz ≠ hw := by decide
theorem nhz_hs : hz ≠ hs := by decide
theorem nho_hz : ho ≠ hz := by decide
theorem nho_hk1 : ho ≠ hk1 := by decide
theorem nho_hx : ho ≠ hx := by decide
theorem nho_hk2 : ho ≠ hk2 := by decide
theorem nho_hy : ho ≠ hy := by decide
theorem nho_hj : ho ≠ hj := by decide
theorem nho_hm : ho ≠ hm := by decide
theorem nho_hw : ho ≠ hw := by decide
theorem nho_hs : ho ≠ hs := by decide
theorem nhk1_hz : hk1 ≠ hz := by decide
theorem nhk1_ho : hk1 ≠ ho := by decide
theorem nhk1_hx : hk1 ≠ hx := by decide
theorem nhk1_hk2 : hk1 ≠ hk2 := by decide
theorem nhk1_hy : hk1 ≠ hy := by decide
theorem nhk1_hj : hk1 ≠ hj := by decide
theorem nhk1_hm : hk1 ≠ hm := by decide
theorem nhk1_hw : hk1 ≠ hw := by decide
theorem nhk1_hs : hk1 ≠ hs := by decide
theorem nhx_hz : hx ≠ hz := by decide
theorem nhx_ho : hx ≠ ho := by decide
theorem nhx_hk1 : hx ≠ hk1 := by decide
theorem nhx_hk2 : hx ≠ hk2 := by decide
theorem nhx_hy : hx ≠ hy := by decide
theorem nhx_hj : hx ≠ hj := by decide
theorem nhx_hm : hx ≠ hm := by decide
theorem nhx_hw : hx ≠ hw := by decide
theorem nhx_hs : hx ≠ hs := by decide
theorem nhk2_hz : hk2 ≠ hz := by decide
theorem nhk2_ho : hk2 ≠ ho := by decide
theorem nhk2_hk1 : hk2 ≠ hk1 := by decide
theorem nhk2_hx : hk2 ≠ hx := by decide
theorem nhk2_hy : hk2 ≠ hy := by decide
theorem nhk2_hj : hk2 ≠ hj := by decide
theorem nhk2_hm : hk2 ≠ hm := by decide
theorem nhk2_hw : hk2 ≠ hw := by decide
theorem nhk2_hs : hk2 ≠ hs := by decide
theorem nhy_hz : hy ≠ hz := by decide
theorem nhy_ho : hy ≠ ho := by decide
theorem nhy_hk1 : hy ≠ hk1 := by decide
theorem nhy_hx : hy ≠ hx := by decide
theorem nhy_hk2 : hy ≠ hk2 := by decide
theorem nhy_hj : hy ≠ hj := by decide
theorem nhy_hm : hy ≠ hm := by decide
theorem nhy_hw : hy ≠ hw := by decide
theorem nhy_hs : hy ≠ hs := by decide
theorem nhj_hz : hj ≠ hz := by decide
theorem nhj_ho : hj ≠ ho := by decide
theorem nhj_hk1 : hj ≠ hk1 := by decide
theorem nhj_hx : hj ≠ hx := by decide
theorem nhj_hk2 : hj ≠ hk2 := by decide
theorem nhj_hy : hj ≠ hy := by decide
theorem nhj_hm : hj ≠ hm := by decide
theorem nhj_hw : hj ≠ hw := by decide
theorem nhj_hs : hj ≠ hs := by decide
theorem nhm_hz : hm ≠ hz := by decide
theorem nhm_ho : hm ≠ ho := by decide
theorem nhm_hk1 : hm ≠ hk1 := by decide
theorem nhm_hx : hm ≠ hx := by decide
theorem nhm_hk2 : hm ≠ hk2 := by decide
theorem nhm_hy : hm ≠ hy := by decide
theorem nhm_hj : hm ≠ hj := by decide
theorem nhm_hw : hm ≠ hw := by decide
theorem nhm_hs : hm ≠ hs := by decide
theorem nhw_hz : hw ≠ hz := by decide
theorem nhw_ho : hw ≠ ho := by decide
theorem nhw_hk1 : hw ≠ hk1 := by decide
theorem nhw_hx : hw ≠ hx := by decide
theorem nhw_hk2 : hw ≠ hk2 := by decide
theorem nhw_hy : hw ≠ hy := by decide
theorem nhw_hj : hw ≠ hj := by decide
theorem nhw_hm : hw ≠ hm := by decide
theorem nhw_hs : hw ≠ hs := by decide
theorem nhs_hz : hs ≠ hz := by decide
theorem nhs_ho : hs ≠ ho := by decide
theorem nhs_hk1 : hs ≠ hk1 := by decide
theorem nhs_hx : hs ≠ hx := by decide
theorem nhs_hk2 : hs ≠ hk2 := by decide
theorem nhs_hy : hs ≠ hy := by decide
theorem nhs_hj : hs ≠ hj := by decide
theorem nhs_hm : hs ≠ hm := by decide
theorem nhs_hw : hs ≠ hw := by decide

attribute [local simp] nhz_ho nhz_hk1 nhz_hx nhz_hk2 nhz_hy nhz_hj nhz_hm nhz_hw nhz_hs nho_hz nho_hk1 nho_hx nho_hk2 nho_hy nho_hj nho_hm nho_hw nho_hs nhk1_hz nhk1_ho nhk1_hx nhk1_hk2 nhk1_hy nhk1_hj nhk1_hm nhk1_hw nhk1_hs nhx_hz nhx_ho nhx_hk1 nhx_hk2 nhx_hy nhx_hj nhx_hm nhx_hw nhx_hs nhk2_hz nhk2_ho nhk2_hk1 nhk2_hx nhk2_hy nhk2_hj nhk2_hm nhk2_hw nhk2_hs nhy_hz nhy_ho nhy_hk1 nhy_hx nhy_hk2 nhy_hj nhy_hm nhy_hw nhy_hs nhj_hz nhj_ho nhj_hk1 nhj_hx nhj_hk2 nhj_hy nhj_hm nhj_hw nhj_hs nhm_hz nhm_ho nhm_hk1 nhm_hx nhm_hk2 nhm_hy nhm_hj nhm_hw nhm_hs nhw_hz nhw_ho nhw_hk1 nhw_hx nhw_hk2 nhw_hy nhw_hj nhw_hm nhw_hs nhs_hz nhs_ho nhs_hk1 nhs_hx nhs_hk2 nhs_hy nhs_hj nhs_hm nhs_hw


/-! ## 0. 小件 -/

abbrev tapeStr (c : Cfg ℕ ΓH) : List ΓH := PvsNP.UniformCell.tapeStr c

/-- 一格拼接（复用 `ReemitH` 的那条）。 -/
theorem rep_cons (k : ℕ) (μ : ΓH) (L : List ΓH) :
    List.replicate k μ ++ μ :: L = List.replicate (k + 1) μ ++ L :=
  PvsNP.ReemitH.rh_rep_cons k μ L

/-- 收尾扫的改写：`hy → ho`、`hm/hk1 → hz`，其余不动。 -/
def cleanSym (g : ΓH) : ΓH :=
  if g = hy then ho else if g = hm then hz else if g = hk1 then hz else g

theorem cleanSym_hy : cleanSym hy = ho := by simp [cleanSym]
theorem cleanSym_hm : cleanSym hm = hz := by simp [cleanSym]
theorem cleanSym_hk1 : cleanSym hk1 = hz := by simp [cleanSym]
theorem cleanSym_hz : cleanSym hz = hz := by simp [cleanSym]
theorem cleanSym_ho : cleanSym ho = ho := by simp [cleanSym]

/-! ## 1. 机器 -/

/-- 转移表（见文件头的相位表）。 -/
def reemitTwoδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 0 then
    (if g = ho then (1, hm, Dir.stay)
     else if g = hz then (5, hm, Dir.stay)
     else if g = hx then (9, hx, Dir.right)
     else (31, g, Dir.stay))
  else if s = 1 then
    (if g = hm then (1, hm, Dir.right)
     else if g = hk1 then (2, hk1, Dir.stay)
     else (31, g, Dir.stay))
  else if s = 5 then
    (if g = hm then (5, hm, Dir.right)
     else if g = hk1 then (6, hk1, Dir.stay)
     else (31, g, Dir.stay))
  else if s = 2 then
    (if g = hy then (2, hy, Dir.right)
     else if g = hm then (2, hm, Dir.right)
     else if g = hk1 then (2, hk1, Dir.right)
     else if g = hz then (3, hy, Dir.left)
     else (31, g, Dir.stay))
  else if s = 6 then
    (if g = hy then (6, hy, Dir.right)
     else if g = hm then (6, hm, Dir.right)
     else if g = hk1 then (6, hk1, Dir.right)
     else if g = hz then (3, hm, Dir.left)
     else (31, g, Dir.stay))
  else if s = 3 then
    (if g = hy then (3, hy, Dir.left)
     else if g = hm then (3, hm, Dir.left)
     else if g = hk1 then (3, hk1, Dir.left)
     else (0, g, Dir.stay))
  else if s = 9 then
    (if g = hy then (9, ho, Dir.right)
     else if g = hm then (9, hz, Dir.right)
     else if g = hk1 then (9, hz, Dir.right)
     else if g = hz then (9, hz, Dir.right)
     else if g = ho then (9, ho, Dir.right)
     else if g = hx then (30, hx, Dir.stay)
     else (31, g, Dir.stay))
  else if s = 20 then
    (if g = hx then (20, hx, Dir.right)
     else if g = ho then (20, ho, Dir.right)
     else if g = hz then (20, hz, Dir.right)
     else if g = hk1 then (0, hk1, Dir.left)
     else (31, g, Dir.stay))
  else (30, g, Dir.stay)

/-- **两段交换机**：从右往左读源区、逐格写到目标区（源区吃成 `hm`）。 -/
def reemitTwoTM : TM ℕ ΓH where
  start := 20
  accept := 30
  reject := 31
  blank := hz
  inp := inpB
  δ := reemitTwoδ

theorem run_zero (c : Cfg ℕ ΓH) : reemitTwoTM.run 0 c = c := rfl

theorem run_one (c : Cfg ℕ ΓH) : reemitTwoTM.run 1 c = reemitTwoTM.step c := by
  simp [TM.run]

/-! ## 2. 单步 -/

theorem p0_ho (L : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨0, L, ho, R⟩ : Cfg ℕ ΓH) = ⟨1, L, hm, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p0_hz (L : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨0, L, hz, R⟩ : Cfg ℕ ΓH) = ⟨5, L, hm, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p0_hx (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨0, L, hx, b :: R⟩ : Cfg ℕ ΓH) = ⟨9, hx :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p1_hm (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨1, L, hm, b :: R⟩ : Cfg ℕ ΓH) = ⟨1, hm :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p1_hk1 (L : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨1, L, hk1, R⟩ : Cfg ℕ ΓH) = ⟨2, L, hk1, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p5_hm (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨5, L, hm, b :: R⟩ : Cfg ℕ ΓH) = ⟨5, hm :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p5_hk1 (L : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨5, L, hk1, R⟩ : Cfg ℕ ΓH) = ⟨6, L, hk1, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p2_hy (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨2, L, hy, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hy :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p2_hm (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨2, L, hm, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hm :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p2_hk1 (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨2, L, hk1, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hk1 :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

/-- 相 2 的写：第一个空白上写 `hy`、左移（转 3）。 -/
theorem p2_write (a : ΓH) (L' : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨2, a :: L', hz, R⟩ : Cfg ℕ ΓH) = ⟨3, L', a, hy :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p6_hy (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨6, L, hy, b :: R⟩ : Cfg ℕ ΓH) = ⟨6, hy :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p6_hm (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨6, L, hm, b :: R⟩ : Cfg ℕ ΓH) = ⟨6, hm :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p6_hk1 (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨6, L, hk1, b :: R⟩ : Cfg ℕ ΓH) = ⟨6, hk1 :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

/-- 相 6 的写：第一个空白上写 `hm`、左移（转 3）。 -/
theorem p6_write (a : ΓH) (L' : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨6, a :: L', hz, R⟩ : Cfg ℕ ΓH) = ⟨3, L', a, hm :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p3_hy (c : ΓH) (L' : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨3, c :: L', hy, R⟩ : Cfg ℕ ΓH) = ⟨3, L', c, hy :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p3_hm (c : ΓH) (L' : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨3, c :: L', hm, R⟩ : Cfg ℕ ΓH) = ⟨3, L', c, hm :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p3_hk1 (c : ΓH) (L' : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨3, c :: L', hk1, R⟩ : Cfg ℕ ΓH) = ⟨3, L', c, hk1 :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p3_stop (g : ΓH) (L : List ΓH) (R : List ΓH) (h1 : g ≠ hy) (h2 : g ≠ hm)
    (h3 : g ≠ hk1) :
    reemitTwoTM.step (⟨3, L, g, R⟩ : Cfg ℕ ΓH) = ⟨0, L, g, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ, h1, h2, h3]

theorem p9_hy (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨9, L, hy, b :: R⟩ : Cfg ℕ ΓH) = ⟨9, ho :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ, cleanSym]

theorem p9_hm (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨9, L, hm, b :: R⟩ : Cfg ℕ ΓH) = ⟨9, hz :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ, cleanSym]

theorem p9_hk1 (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨9, L, hk1, b :: R⟩ : Cfg ℕ ΓH) = ⟨9, hz :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ, cleanSym]

theorem p9_hz (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨9, L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨9, hz :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ, cleanSym]

theorem p9_ho (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨9, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨9, ho :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ, cleanSym]

theorem p9_hx (L : List ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨9, L, hx, R⟩ : Cfg ℕ ΓH) = ⟨30, L, hx, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p20_hx (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨20, L, hx, b :: R⟩ : Cfg ℕ ΓH) = ⟨20, hx :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p20_ho (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨20, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨20, ho :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p20_hz (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨20, L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨20, hz :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

theorem p20_hk1 (c : ΓH) (L' : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨20, c :: L', hk1, b :: R⟩ : Cfg ℕ ΓH) = ⟨0, L', c, hk1 :: b :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTwoTM, reemitTwoδ]

/-! ## 3. 扫描 -/

/-- 相 1 右行过 `hm`（含起点那格），落在 `hk1` 上。 -/
theorem walk1 (k : ℕ) (L : List ΓH) (R : List ΓH) :
    reemitTwoTM.run (k + 1) (⟨1, L, hm, List.replicate k hm ++ hk1 :: R⟩ : Cfg ℕ ΓH)
      = ⟨1, List.replicate (k + 1) hm ++ L, hk1, R⟩ := by
  induction k generalizing L with
  | zero => simp [TM.run, p1_hm]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, TM.run,
      p1_hm L hm (List.replicate k hm ++ hk1 :: R), ih (hm :: L)]
    simp [rep_cons]

/-- 相 5 右行过 `hm`（含起点那格），落在 `hk1` 上。 -/
theorem walk5 (k : ℕ) (L : List ΓH) (R : List ΓH) :
    reemitTwoTM.run (k + 1) (⟨5, L, hm, List.replicate k hm ++ hk1 :: R⟩ : Cfg ℕ ΓH)
      = ⟨5, List.replicate (k + 1) hm ++ L, hk1, R⟩ := by
  induction k generalizing L with
  | zero => simp [TM.run, p5_hm]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, TM.run,
      p5_hm L hm (List.replicate k hm ++ hk1 :: R), ih (hm :: L)]
    simp [rep_cons]

/-- 状态 2 的「过格」单步（`hy/hm/hk1` 都是过路符）。 -/
theorem p2_pass (z : ΓH) (hzmem : z = hy ∨ z = hm ∨ z = hk1) (L : List ΓH) (b : ΓH)
    (R : List ΓH) :
    reemitTwoTM.step (⟨2, L, z, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, z :: L, b, R⟩ := by
  rcases hzmem with rfl | rfl | rfl
  · exact p2_hy L b R
  · exact p2_hm L b R
  · exact p2_hk1 L b R

/-- 状态 6 的「过格」单步。 -/
theorem p6_pass (z : ΓH) (hzmem : z = hy ∨ z = hm ∨ z = hk1) (L : List ΓH) (b : ΓH)
    (R : List ΓH) :
    reemitTwoTM.step (⟨6, L, z, b :: R⟩ : Cfg ℕ ΓH) = ⟨6, z :: L, b, R⟩ := by
  rcases hzmem with rfl | rfl | rfl
  · exact p6_hy L b R
  · exact p6_hm L b R
  · exact p6_hk1 L b R

/-- 状态 3 的「过格」单步（左行；只看左边）。 -/
theorem p3_pass (z : ΓH) (hzmem : z = hy ∨ z = hm ∨ z = hk1) (c : ΓH) (L' : List ΓH)
    (R : List ΓH) :
    reemitTwoTM.step (⟨3, c :: L', z, R⟩ : Cfg ℕ ΓH) = ⟨3, L', c, z :: R⟩ := by
  rcases hzmem with rfl | rfl | rfl
  · exact p3_hy c L' R
  · exact p3_hm c L' R
  · exact p3_hk1 c L' R

/-- 状态 2 的扫描：过一串「已写格」，停在第一个 `hz` 上（head 在 `hz`）。 -/
theorem scan2 (S : List ΓH) (hS : ∀ x ∈ S, x = hy ∨ x = hm ∨ x = hk1)
    (L : List ΓH) (z : ΓH) (hzmem : z = hy ∨ z = hm ∨ z = hk1) (R : List ΓH) :
    reemitTwoTM.run (S.length + 1) (⟨2, L, z, S ++ hz :: R⟩ : Cfg ℕ ΓH)
      = ⟨2, S.reverse ++ z :: L, hz, R⟩ := by
  induction S generalizing L z with
  | nil => simp [TM.run, p2_pass z hzmem L hz R]
  | cons a S' ih =>
    have ha : a = hy ∨ a = hm ∨ a = hk1 := hS a (by simp)
    have hS' : ∀ x ∈ S', x = hy ∨ x = hm ∨ x = hk1 := fun x hx => hS x (by simp [hx])
    rw [show (a :: S').length + 1 = 1 + (S'.length + 1) by simp; omega,
      TM.run_add, run_one]
    simp only [List.cons_append]
    rw [p2_pass z hzmem L a (S' ++ hz :: R), ih hS' (z :: L) a ha]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 6 的扫描（同 `scan2`，只是状态号）。 -/
theorem scan6 (S : List ΓH) (hS : ∀ x ∈ S, x = hy ∨ x = hm ∨ x = hk1)
    (L : List ΓH) (z : ΓH) (hzmem : z = hy ∨ z = hm ∨ z = hk1) (R : List ΓH) :
    reemitTwoTM.run (S.length + 1) (⟨6, L, z, S ++ hz :: R⟩ : Cfg ℕ ΓH)
      = ⟨6, S.reverse ++ z :: L, hz, R⟩ := by
  induction S generalizing L z with
  | nil => simp [TM.run, p6_pass z hzmem L hz R]
  | cons a S' ih =>
    have ha : a = hy ∨ a = hm ∨ a = hk1 := hS a (by simp)
    have hS' : ∀ x ∈ S', x = hy ∨ x = hm ∨ x = hk1 := fun x hx => hS x (by simp [hx])
    rw [show (a :: S').length + 1 = 1 + (S'.length + 1) by simp; omega,
      TM.run_add, run_one]
    simp only [List.cons_append]
    rw [p6_pass z hzmem L a (S' ++ hz :: R), ih hS' (z :: L) a ha]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 3 的回程扫：一路向左过 `hy/hm/hk1`，停在 `g`（游标）上。 -/
theorem walk3 (P : List ΓH) (hP : ∀ x ∈ P, x = hy ∨ x = hm ∨ x = hk1)
    (z : ΓH) (hzmem : z = hy ∨ z = hm ∨ z = hk1)
    (g : ΓH) (hg1 : g ≠ hy) (hg2 : g ≠ hm) (hg3 : g ≠ hk1)
    (L : List ΓH) (R : List ΓH) :
    reemitTwoTM.run (P.length + 2) (⟨3, P ++ g :: L, z, R⟩ : Cfg ℕ ΓH)
      = ⟨0, L, g, P.reverse ++ z :: R⟩ := by
  induction P generalizing z R with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show 0 + 2 = 1 + 1 by omega, TM.run_add]
    rw [show reemitTwoTM.run 1 (⟨3, g :: L, z, R⟩ : Cfg ℕ ΓH) = ⟨3, L, g, z :: R⟩ from by
      rw [run_one]; exact p3_pass z hzmem g L R]
    rw [show reemitTwoTM.run 1 (⟨3, L, g, z :: R⟩ : Cfg ℕ ΓH) = ⟨0, L, g, z :: R⟩ from by
      rw [run_one]; exact p3_stop g L (z :: R) hg1 hg2 hg3]
  | cons a P' ih =>
    have ha : a = hy ∨ a = hm ∨ a = hk1 := hP a (by simp)
    have hP' : ∀ x ∈ P', x = hy ∨ x = hm ∨ x = hk1 := fun x hx => hP x (by simp [hx])
    rw [show (a :: P').length + 2 = 1 + (P'.length + 2) by simp; omega,
      TM.run_add, run_one]
    simp only [List.cons_append]
    rw [p3_pass z hzmem a (P' ++ g :: L) R, ih hP' a ha (z :: R)]
    simp [List.reverse_cons, List.append_assoc]

/-- 收尾扫的「过格」单步。 -/
theorem p9_pass (z : ΓH) (hzmem : z = hm ∨ z = hk1 ∨ z = hy ∨ z = hz ∨ z = ho)
    (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTwoTM.step (⟨9, L, z, b :: R⟩ : Cfg ℕ ΓH) = ⟨9, cleanSym z :: L, b, R⟩ := by
  rcases hzmem with rfl | rfl | rfl | rfl | rfl
  · simpa [cleanSym_hm] using p9_hm L b R
  · simpa [cleanSym_hk1] using p9_hk1 L b R
  · simpa [cleanSym_hy] using p9_hy L b R
  · simpa [cleanSym_hz] using p9_hz L b R
  · simpa [cleanSym_ho] using p9_ho L b R

/-- 收尾扫：一路向右改写，到右墙 `hx` 停机接受。 -/
theorem sweep (X : List ΓH)
    (hX : ∀ x ∈ X, x = hm ∨ x = hk1 ∨ x = hy ∨ x = hz ∨ x = ho)
    (z : ΓH) (hzmem : z = hm ∨ z = hk1 ∨ z = hy ∨ z = hz ∨ z = ho)
    (L : List ΓH) (R : List ΓH) :
    reemitTwoTM.run (X.length + 2) (⟨9, L, z, X ++ hx :: R⟩ : Cfg ℕ ΓH)
      = ⟨30, (X.map cleanSym).reverse ++ cleanSym z :: L, hx, R⟩ := by
  induction X generalizing z L with
  | nil => simp [TM.run, p9_pass z hzmem L hx R, p9_hx]
  | cons a X' ih =>
    have ha : a = hm ∨ a = hk1 ∨ a = hy ∨ a = hz ∨ a = ho := hX a (by simp)
    have hX' : ∀ x ∈ X', x = hm ∨ x = hk1 ∨ x = hy ∨ x = hz ∨ x = ho :=
      fun x hx => hX x (by simp [hx])
    rw [show (a :: X').length + 2 = 1 + (X'.length + 2) by simp; omega,
      TM.run_add, run_one]
    simp only [List.cons_append]
    rw [p9_pass z hzmem L a (X' ++ hx :: R), ih hX' a ha (cleanSym z :: L)]
    simp [List.reverse_cons, List.append_assoc]

/-! ## 4. 不变式（游标格局） -/

/-- **游标格局**：读头压在 `g` 上；左边是 `U`（最近的一格在前，末尾是左墙 `hx`）；
右边是已吃区 `hm^e`、分隔 `hk1`、目标区已写 `W`、空白 `hz^r`、右墙 `hx`。 -/
def curC (U : List ΓH) (g : ΓH) (e : ℕ) (W : List ΓH) (r : ℕ) (D : List ΓH) :
    Cfg ℕ ΓH :=
  ⟨0, U, g, List.replicate e hm ++ hk1 :: W ++ List.replicate r hz ++ hx :: D⟩

/-- 一格换序（吃一格 + 写一格）的步数。 -/
def roundCost (e : ℕ) : ℕ := 4 * e + 8

/-- `k` 圈、从已吃 `e` 起的步数累加。 -/
def sumCost (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => roundCost e + sumCost (e + 1) k

/-- 收尾扫的步数。 -/
def finishCost (e r : ℕ) : ℕ := 2 * e + r + 3

/-- **中段**（写 `hy`）：从 `⟨2, …, hk1, Z.reverse ++ hz :: …⟩`（`Z` = 已写区，最近在前）
扫到第一个空白、写 `hy`、再回程压到游标 `g` 上。 -/
theorem midHo (Z : List ΓH) (hZ : ∀ x ∈ Z, x = hy ∨ x = hm)
    (e r' : ℕ) (L : List ΓH) (g : ΓH) (D : List ΓH)
    (hg1 : g ≠ hy) (hg2 : g ≠ hm) (hg3 : g ≠ hk1) :
    reemitTwoTM.run (Z.length + 2 + (Z.length + e + 3))
      (⟨2, List.replicate (e + 1) hm ++ g :: L, hk1,
        Z.reverse ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
      = curC L g (e + 1) (Z.reverse ++ [hy]) r' D := by
  have hpass : ∀ x ∈ Z, x = hy ∨ x = hm ∨ x = hk1 := by
    intro x hx; rcases hZ x hx with h | h <;> simp [h]
  have hpassR : ∀ x ∈ Z.reverse, x = hy ∨ x = hm ∨ x = hk1 := by
    intro x hx; rw [List.mem_reverse] at hx; exact hpass x hx
  have hrep : ∀ x ∈ List.replicate (e + 1) hm, x = hy ∨ x = hm ∨ x = hk1 := by
    intro x hx; rw [List.mem_replicate] at hx; exact Or.inr (Or.inl hx.2)
  cases Z with
  | nil =>
    have h1 : reemitTwoTM.run 1
        (⟨2, List.replicate (e + 1) hm ++ g :: L, hk1,
          hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨2, hk1 :: (List.replicate (e + 1) hm ++ g :: L), hz,
          List.replicate r' hz ++ hx :: D⟩ := by
      rw [run_one]; exact p2_pass hk1 (Or.inr (Or.inr rfl)) _ hz _
    have h2 : reemitTwoTM.run 1
        (⟨2, hk1 :: (List.replicate (e + 1) hm ++ g :: L), hz,
          List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨3, List.replicate (e + 1) hm ++ g :: L, hk1,
          hy :: List.replicate r' hz ++ hx :: D⟩ := by
      rw [run_one]; exact p2_write hk1 _ _
    have h3 : reemitTwoTM.run ((List.replicate (e + 1) hm).length + 2)
        (⟨3, List.replicate (e + 1) hm ++ g :: L, hk1,
          hy :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨0, L, g, (List.replicate (e + 1) hm).reverse ++ hk1 ::
            hy :: List.replicate r' hz ++ hx :: D⟩ := by
      have h := walk3 (List.replicate (e + 1) hm) hrep hk1 (Or.inr (Or.inr rfl))
        g hg1 hg2 hg3 L (hy :: List.replicate r' hz ++ hx :: D)
      simpa [List.cons_append] using h
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show 0 + 2 + (0 + e + 3) = 1 + (1 + ((List.replicate (e + 1) hm).length + 2))
      by simp; omega, TM.run_add, h1, TM.run_add, h2, h3]
    simp [curC, List.reverse_replicate, List.append_assoc]
  | cons z0 Zs =>
    have h1 : reemitTwoTM.run ((z0 :: Zs).length + 1)
        (⟨2, List.replicate (e + 1) hm ++ g :: L, hk1,
          (z0 :: Zs).reverse ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨2, z0 :: (Zs ++ hk1 :: (List.replicate (e + 1) hm ++ g :: L)), hz,
          List.replicate r' hz ++ hx :: D⟩ := by
      have h := scan2 ((z0 :: Zs).reverse) hpassR (List.replicate (e + 1) hm ++ g :: L)
        hk1 (by simp) (List.replicate r' hz ++ hx :: D)
      rw [List.reverse_reverse] at h
      simpa using h
    have h2 : reemitTwoTM.run 1
        (⟨2, z0 :: (Zs ++ hk1 :: (List.replicate (e + 1) hm ++ g :: L)), hz,
          List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨3, Zs ++ hk1 :: (List.replicate (e + 1) hm ++ g :: L), z0,
          hy :: List.replicate r' hz ++ hx :: D⟩ := by
      rw [run_one]; exact p2_write z0 _ _
    have h3 : reemitTwoTM.run ((Zs ++ hk1 :: List.replicate (e + 1) hm).length + 2)
        (⟨3, Zs ++ hk1 :: (List.replicate (e + 1) hm ++ g :: L), z0,
          hy :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨0, L, g, (Zs ++ hk1 :: List.replicate (e + 1) hm).reverse ++ z0 ::
            hy :: List.replicate r' hz ++ hx :: D⟩ := by
      have hP : ∀ x ∈ Zs ++ hk1 :: List.replicate (e + 1) hm,
          x = hy ∨ x = hm ∨ x = hk1 := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hpass x (List.mem_cons_of_mem z0 hx)
        · rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inr (Or.inr rfl)
          · exact hrep x hx
      have hz0 : z0 = hy ∨ z0 = hm ∨ z0 = hk1 := hpass z0 (by simp)
      have h := walk3 (Zs ++ hk1 :: List.replicate (e + 1) hm) hP z0 hz0 g hg1 hg2 hg3
        L (hy :: List.replicate r' hz ++ hx :: D)
      simpa [List.cons_append, List.append_assoc] using h
    rw [show (z0 :: Zs).length + 2 + ((z0 :: Zs).length + e + 3)
      = ((z0 :: Zs).length + 1) + (1 + ((Zs ++ hk1 :: List.replicate (e + 1) hm).length + 2))
      by simp; omega, TM.run_add, h1, TM.run_add, h2, h3]
    simp [curC, List.reverse_replicate, List.append_assoc, List.cons_append, List.reverse_cons]

/-- **中段**（写 `hm`，段间定界）：同 `midHo`，写的是 `hm`。 -/
theorem midHm (Z : List ΓH) (hZ : ∀ x ∈ Z, x = hy ∨ x = hm)
    (e r' : ℕ) (L : List ΓH) (g : ΓH) (D : List ΓH)
    (hg1 : g ≠ hy) (hg2 : g ≠ hm) (hg3 : g ≠ hk1) :
    reemitTwoTM.run (Z.length + 2 + (Z.length + e + 3))
      (⟨6, List.replicate (e + 1) hm ++ g :: L, hk1,
        Z.reverse ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
      = curC L g (e + 1) (Z.reverse ++ [hm]) r' D := by
  have hpass : ∀ x ∈ Z, x = hy ∨ x = hm ∨ x = hk1 := by
    intro x hx; rcases hZ x hx with h | h <;> simp [h]
  have hpassR : ∀ x ∈ Z.reverse, x = hy ∨ x = hm ∨ x = hk1 := by
    intro x hx; rw [List.mem_reverse] at hx; exact hpass x hx
  have hrep : ∀ x ∈ List.replicate (e + 1) hm, x = hy ∨ x = hm ∨ x = hk1 := by
    intro x hx; rw [List.mem_replicate] at hx; exact Or.inr (Or.inl hx.2)
  cases Z with
  | nil =>
    have h1 : reemitTwoTM.run 1
        (⟨6, List.replicate (e + 1) hm ++ g :: L, hk1,
          hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨6, hk1 :: (List.replicate (e + 1) hm ++ g :: L), hz,
          List.replicate r' hz ++ hx :: D⟩ := by
      rw [run_one]; exact p6_pass hk1 (Or.inr (Or.inr rfl)) _ hz _
    have h2 : reemitTwoTM.run 1
        (⟨6, hk1 :: (List.replicate (e + 1) hm ++ g :: L), hz,
          List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨3, List.replicate (e + 1) hm ++ g :: L, hk1,
          hm :: List.replicate r' hz ++ hx :: D⟩ := by
      rw [run_one]; exact p6_write hk1 _ _
    have h3 : reemitTwoTM.run ((List.replicate (e + 1) hm).length + 2)
        (⟨3, List.replicate (e + 1) hm ++ g :: L, hk1,
          hm :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨0, L, g, (List.replicate (e + 1) hm).reverse ++ hk1 ::
            hm :: List.replicate r' hz ++ hx :: D⟩ := by
      have h := walk3 (List.replicate (e + 1) hm) hrep hk1 (Or.inr (Or.inr rfl))
        g hg1 hg2 hg3 L (hm :: List.replicate r' hz ++ hx :: D)
      simpa [List.cons_append] using h
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show 0 + 2 + (0 + e + 3) = 1 + (1 + ((List.replicate (e + 1) hm).length + 2))
      by simp; omega, TM.run_add, h1, TM.run_add, h2, h3]
    simp [curC, List.reverse_replicate, List.append_assoc]
  | cons z0 Zs =>
    have h1 : reemitTwoTM.run ((z0 :: Zs).length + 1)
        (⟨6, List.replicate (e + 1) hm ++ g :: L, hk1,
          (z0 :: Zs).reverse ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨6, z0 :: (Zs ++ hk1 :: (List.replicate (e + 1) hm ++ g :: L)), hz,
          List.replicate r' hz ++ hx :: D⟩ := by
      have h := scan6 ((z0 :: Zs).reverse) hpassR (List.replicate (e + 1) hm ++ g :: L)
        hk1 (by simp) (List.replicate r' hz ++ hx :: D)
      rw [List.reverse_reverse] at h
      simpa using h
    have h2 : reemitTwoTM.run 1
        (⟨6, z0 :: (Zs ++ hk1 :: (List.replicate (e + 1) hm ++ g :: L)), hz,
          List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨3, Zs ++ hk1 :: (List.replicate (e + 1) hm ++ g :: L), z0,
          hm :: List.replicate r' hz ++ hx :: D⟩ := by
      rw [run_one]; exact p6_write z0 _ _
    have h3 : reemitTwoTM.run ((Zs ++ hk1 :: List.replicate (e + 1) hm).length + 2)
        (⟨3, Zs ++ hk1 :: (List.replicate (e + 1) hm ++ g :: L), z0,
          hm :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨0, L, g, (Zs ++ hk1 :: List.replicate (e + 1) hm).reverse ++ z0 ::
            hm :: List.replicate r' hz ++ hx :: D⟩ := by
      have hP : ∀ x ∈ Zs ++ hk1 :: List.replicate (e + 1) hm,
          x = hy ∨ x = hm ∨ x = hk1 := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hpass x (List.mem_cons_of_mem z0 hx)
        · rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inr (Or.inr rfl)
          · exact hrep x hx
      have hz0 : z0 = hy ∨ z0 = hm ∨ z0 = hk1 := hpass z0 (by simp)
      have h := walk3 (Zs ++ hk1 :: List.replicate (e + 1) hm) hP z0 hz0 g hg1 hg2 hg3
        L (hm :: List.replicate r' hz ++ hx :: D)
      simpa [List.cons_append, List.append_assoc] using h
    rw [show (z0 :: Zs).length + 2 + ((z0 :: Zs).length + e + 3)
      = ((z0 :: Zs).length + 1) + (1 + ((Zs ++ hk1 :: List.replicate (e + 1) hm).length + 2))
      by simp; omega, TM.run_add, h1, TM.run_add, h2, h3]
    simp [curC, List.reverse_replicate, List.append_assoc, List.cons_append, List.reverse_cons]

/-! ## 5. 一圈（吃一格 + 写一格） -/

/-- **吃一个 `ho`**：`curC (g :: L) ho e W r ↦ curC L g (e+1) (W ++ [hy]) (r-1)`。 -/
theorem round_ho (g : ΓH) (L : List ΓH) (e r : ℕ) (W : List ΓH) (D : List ΓH)
    (hW : ∀ x ∈ W, x = hy ∨ x = hm) (hlen : W.length = e) (hr : 1 ≤ r)
    (hg1 : g ≠ hy) (hg2 : g ≠ hm) (hg3 : g ≠ hk1) :
    reemitTwoTM.run (roundCost e) (curC (g :: L) ho e W r D)
      = curC L g (e + 1) (W ++ [hy]) (r - 1) D := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hWrev : ∀ x ∈ W.reverse, x = hy ∨ x = hm := by
    intro x hx; rw [List.mem_reverse] at hx; exact hW x hx
  have e1 : reemitTwoTM.run 1 (curC (g :: L) ho e W (r' + 1) D)
      = ⟨1, g :: L, hm,
          List.replicate e hm ++ hk1 :: W ++ hz :: List.replicate r' hz ++ hx :: D⟩ := by
    unfold curC
    rw [List.replicate_succ, run_one]
    exact p0_ho (g :: L) _
  have e2 : reemitTwoTM.run (e + 1)
      (⟨1, g :: L, hm,
        List.replicate e hm ++ hk1 :: W ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
      = ⟨1, List.replicate (e + 1) hm ++ g :: L, hk1,
          W ++ hz :: List.replicate r' hz ++ hx :: D⟩ := by
    simpa [List.cons_append] using
      walk1 e (g :: L) (W ++ hz :: List.replicate r' hz ++ hx :: D)
  have e3 : reemitTwoTM.run 1
      (⟨1, List.replicate (e + 1) hm ++ g :: L, hk1,
        W ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
      = ⟨2, List.replicate (e + 1) hm ++ g :: L, hk1,
          W ++ hz :: List.replicate r' hz ++ hx :: D⟩ := by
    rw [run_one]; exact p1_hk1 _ _
  have e4 : reemitTwoTM.run (W.reverse.length + 2 + (W.reverse.length + e + 3))
      (⟨2, List.replicate (e + 1) hm ++ g :: L, hk1,
        W ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
      = curC L g (e + 1) (W ++ [hy]) r' D := by
    have h := midHo W.reverse hWrev e r' L g D hg1 hg2 hg3
    rw [List.reverse_reverse] at h
    exact h
  rw [show roundCost e
      = 1 + ((e + 1) + (1 + (W.reverse.length + 2 + (W.reverse.length + e + 3)))) by
    unfold roundCost
    have : W.reverse.length = e := by rw [List.length_reverse, hlen]
    omega,
    TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, e4]
  simp

/-- **吃段间定界 `hz`**：`curC (g :: L) hz e W r ↦ curC L g (e+1) (W ++ [hm]) (r-1)`。 -/
theorem round_hz (g : ΓH) (L : List ΓH) (e r : ℕ) (W : List ΓH) (D : List ΓH)
    (hW : ∀ x ∈ W, x = hy ∨ x = hm) (hlen : W.length = e) (hr : 1 ≤ r)
    (hg1 : g ≠ hy) (hg2 : g ≠ hm) (hg3 : g ≠ hk1) :
    reemitTwoTM.run (roundCost e) (curC (g :: L) hz e W r D)
      = curC L g (e + 1) (W ++ [hm]) (r - 1) D := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hWrev : ∀ x ∈ W.reverse, x = hy ∨ x = hm := by
    intro x hx; rw [List.mem_reverse] at hx; exact hW x hx
  have e1 : reemitTwoTM.run 1 (curC (g :: L) hz e W (r' + 1) D)
      = ⟨5, g :: L, hm,
          List.replicate e hm ++ hk1 :: W ++ hz :: List.replicate r' hz ++ hx :: D⟩ := by
    unfold curC
    rw [List.replicate_succ, run_one]
    exact p0_hz (g :: L) _
  have e2 : reemitTwoTM.run (e + 1)
      (⟨5, g :: L, hm,
        List.replicate e hm ++ hk1 :: W ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
      = ⟨5, List.replicate (e + 1) hm ++ g :: L, hk1,
          W ++ hz :: List.replicate r' hz ++ hx :: D⟩ := by
    simpa [List.cons_append] using
      walk5 e (g :: L) (W ++ hz :: List.replicate r' hz ++ hx :: D)
  have e3 : reemitTwoTM.run 1
      (⟨5, List.replicate (e + 1) hm ++ g :: L, hk1,
        W ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
      = ⟨6, List.replicate (e + 1) hm ++ g :: L, hk1,
          W ++ hz :: List.replicate r' hz ++ hx :: D⟩ := by
    rw [run_one]; exact p5_hk1 _ _
  have e4 : reemitTwoTM.run (W.reverse.length + 2 + (W.reverse.length + e + 3))
      (⟨6, List.replicate (e + 1) hm ++ g :: L, hk1,
        W ++ hz :: List.replicate r' hz ++ hx :: D⟩ : Cfg ℕ ΓH)
      = curC L g (e + 1) (W ++ [hm]) r' D := by
    have h := midHm W.reverse hWrev e r' L g D hg1 hg2 hg3
    rw [List.reverse_reverse] at h
    exact h
  rw [show roundCost e
      = 1 + ((e + 1) + (1 + (W.reverse.length + 2 + (W.reverse.length + e + 3)))) by
    unfold roundCost
    have : W.reverse.length = e := by rw [List.length_reverse, hlen]
    omega,
    TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, e4]
  simp

/-- 收尾后目标区（还原符号后）。 -/
def resList (e r : ℕ) (W : List ΓH) : List ΓH :=
  (List.replicate (e - 1) hm ++ hk1 :: W ++ List.replicate r hz).map cleanSym

/-- 收尾后的整副配置。 -/
def doneCfg (e r : ℕ) (W : List ΓH) (D : List ΓH) : Cfg ℕ ΓH :=
  ⟨30, (resList e r W).reverse ++ hz :: [hx], hx, D⟩

/-- **收尾扫**：`curC [] hx e W r ↦ doneCfg`。 -/
theorem finish (e r : ℕ) (W : List ΓH) (D : List ΓH)
    (hW : ∀ x ∈ W, x = hy ∨ x = hm) (hlen : W.length = e) (he : 1 ≤ e) (_hr : 1 ≤ r) :
    reemitTwoTM.run (finishCost e r) (curC [] hx e W r D) = doneCfg e r W D := by
  have hrep : List.replicate e hm = hm :: List.replicate (e - 1) hm := by
    cases e with
    | zero => omega
    | succ n => rw [List.replicate_succ, show n + 1 - 1 = n by omega]
  have hXmem : ∀ x ∈ List.replicate (e - 1) hm ++ hk1 :: W ++ List.replicate r hz,
      x = hm ∨ x = hk1 ∨ x = hy ∨ x = hz ∨ x = ho := by
    intro x hx
    rw [List.mem_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · rw [List.mem_replicate] at hx; exact Or.inl hx.2
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      · rcases hW x hx with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
    · rw [List.mem_replicate] at hx; exact Or.inr (Or.inr (Or.inr (Or.inl hx.2)))
  have e1 : reemitTwoTM.run 1 (curC [] hx e W r D)
      = ⟨9, [hx], hm,
          List.replicate (e - 1) hm ++ hk1 :: W ++ List.replicate r hz ++ hx :: D⟩ := by
    unfold curC
    rw [hrep, run_one]
    exact p0_hx [] hm _
  have e2 : reemitTwoTM.run
      ((List.replicate (e - 1) hm ++ hk1 :: W ++ List.replicate r hz).length + 2)
      (⟨9, [hx], hm,
        List.replicate (e - 1) hm ++ hk1 :: W ++ List.replicate r hz ++ hx :: D⟩ : Cfg ℕ ΓH)
      = ⟨30, ((List.replicate (e - 1) hm ++ hk1 :: W ++ List.replicate r hz).map cleanSym).reverse
          ++ hz :: [hx], hx, D⟩ := by
    have h := sweep (List.replicate (e - 1) hm ++ hk1 :: W ++ List.replicate r hz) hXmem hm
      (Or.inl rfl) [hx] D
    simpa [cleanSym_hm] using h
  have hlenX : (List.replicate (e - 1) hm ++ hk1 :: W ++ List.replicate r hz).length
      = e - 1 + 1 + W.length + r := by
    simp [List.length_append]
    omega
  rw [show finishCost e r
      = 1 + ((List.replicate (e - 1) hm ++ hk1 :: W ++ List.replicate r hz).length + 2) by
    unfold finishCost
    rw [hlenX, hlen]
    omega,
    TM.run_add, e1, e2]
  rw [doneCfg, resList]

/-! ## 6. 三段串起来 -/

theorem hW_app (W : List ΓH) (hW : ∀ x ∈ W, x = hy ∨ x = hm) :
    ∀ x ∈ W ++ [hy], x = hy ∨ x = hm := by
  intro x hx; rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with h | rfl
  · exact hW x h
  · exact Or.inl rfl

/-- `A` 段（`a` 个 `ho`）的入口（游标在第一个 `ho` 上）。 -/
def Astate (S : List ΓH) (e r : ℕ) (W : List ΓH) (D : List ΓH) : Cfg ℕ ΓH :=
  curC S.tail (S.headD ho) e W r D

/-- `A` 段全搬完：`runA`。 -/
theorem runA (a : ℕ) (e r : ℕ) (W : List ΓH) (D : List ΓH)
    (hW : ∀ x ∈ W, x = hy ∨ x = hm) (hlen : W.length = e) (hr : a ≤ r) :
    reemitTwoTM.run (sumCost e a) (Astate (List.replicate a ho ++ [hx]) e r W D)
      = curC [] hx (e + a) (W ++ List.replicate a hy) (r - a) D := by
  induction a generalizing e r W with
  | zero =>
    simp [Astate, sumCost, curC, List.replicate_zero, TM.run]
  | succ a ih =>
    have hA : Astate (List.replicate (a + 1) ho ++ [hx]) e r W D
        = curC (List.replicate a ho ++ [hx]) ho e W r D := by
      simp [Astate, List.replicate_succ]
    rw [hA, show sumCost e (a + 1) = roundCost e + sumCost (e + 1) a by simp [sumCost],
      TM.run_add]
    cases a with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      rw [round_ho hx [] e r W D hW hlen (by omega) (by simp) (by simp) (by simp)]
      rw [show curC [] hx (e + 1) (W ++ [hy]) (r - 1) D
          = Astate (List.replicate 0 ho ++ [hx]) (e + 1) (r - 1) (W ++ [hy]) D from rfl]
      rw [ih (e + 1) (r - 1) (W ++ [hy]) (hW_app W hW) (by simp [hlen]) (by omega)]
      rw [show e + 1 + 0 = e + (0 + 1) by omega,
          show r - 1 - 0 = r - (0 + 1) by omega]
      simp [List.append_assoc]
    | succ a' =>
      simp only [List.replicate_succ, List.cons_append]
      rw [round_ho ho (List.replicate a' ho ++ [hx]) e r W D hW hlen (by omega)
        (by simp) (by simp) (by simp)]
      rw [show curC (List.replicate a' ho ++ [hx]) ho (e + 1) (W ++ [hy]) (r - 1) D
          = Astate (List.replicate (a' + 1) ho ++ [hx]) (e + 1) (r - 1) (W ++ [hy]) D from rfl]
      rw [ih (e + 1) (r - 1) (W ++ [hy]) (hW_app W hW) (by simp [hlen]) (by omega)]
      rw [show e + 1 + (a' + 1) = e + (a' + 1 + 1) by omega,
          show r - 1 - (a' + 1) = r - (a' + 1 + 1) by omega,
          show (W ++ [hy] ++ List.replicate (a' + 1) hy) = (W ++ hy :: hy :: List.replicate a' hy) by
            simp [List.append_assoc, List.replicate_succ]]

/-- `B` 段（游标在 `B` 的最右格上，左边还有 `k` 个 `ho`）。 -/
def Bstate (k a : ℕ) (e r : ℕ) (W : List ΓH) (D : List ΓH) : Cfg ℕ ΓH :=
  curC (List.replicate k ho ++ hz :: List.replicate a ho ++ [hx]) ho e W r D

/-- `B` 段（`k+1` 个 `ho`）全搬完，落到段间定界上的游标。 -/
theorem runB (k a : ℕ) (e r : ℕ) (W : List ΓH) (D : List ΓH)
    (hW : ∀ x ∈ W, x = hy ∨ x = hm) (hlen : W.length = e) (hr : k + 1 ≤ r) :
    reemitTwoTM.run (sumCost e (k + 1)) (Bstate k a e r W D)
      = curC (List.replicate a ho ++ [hx]) hz (e + k + 1)
          (W ++ List.replicate (k + 1) hy) (r - (k + 1)) D := by
  induction k generalizing e r W with
  | zero =>
    show reemitTwoTM.run (roundCost e)
      (curC (hz :: (List.replicate a ho ++ [hx])) ho e W r D) = _
    rw [round_ho hz (List.replicate a ho ++ [hx]) e r W D hW hlen (by omega)
      (by simp) (by simp) (by simp)]
    simp
  | succ k ih =>
    have hB : Bstate (k + 1) a e r W D
        = curC (ho :: (List.replicate k ho ++ hz :: List.replicate a ho ++ [hx])) ho e W r D := by
      simp [Bstate, List.replicate_succ]
    rw [hB, show sumCost e (k + 1 + 1) = roundCost e + sumCost (e + 1) (k + 1) by
      simp [sumCost], TM.run_add]
    rw [round_ho ho (List.replicate k ho ++ hz :: List.replicate a ho ++ [hx]) e r W D hW hlen
      (by omega) (by simp) (by simp) (by simp)]
    have hBeq : curC (List.replicate k ho ++ hz :: List.replicate a ho ++ [hx]) ho (e + 1)
        (W ++ [hy]) (r - 1) D
        = Bstate k a (e + 1) (r - 1) (W ++ [hy]) D := rfl
    rw [hBeq, ih (e + 1) (r - 1) (W ++ [hy]) (hW_app W hW) (by simp [hlen]) (by omega)]
    rw [show e + 1 + k + 1 = e + (k + 1) + 1 by omega,
        show r - 1 - (k + 1) = r - (k + 1 + 1) by omega,
        show (W ++ [hy] ++ List.replicate (k + 1) hy) = (W ++ List.replicate (k + 1 + 1) hy) by
          simp [List.append_assoc, List.replicate_succ]]

/-- `hz` 那一步：`A` 段为空（`a = 0`）。 -/
theorem runD_zero (e r : ℕ) (W : List ΓH) (D : List ΓH)
    (hW : ∀ x ∈ W, x = hy ∨ x = hm) (hlen : W.length = e) (hr : 1 ≤ r) :
    reemitTwoTM.run (roundCost e) (curC (List.replicate 0 ho ++ [hx]) hz e W r D)
      = curC [] hx (e + 1) (W ++ [hm]) (r - 1) D := by
  rw [show List.replicate 0 ho ++ [hx] = hx :: ([] : List ΓH) by simp]
  rw [round_hz hx [] e r W D hW hlen hr (by simp) (by simp) (by simp)]

/-- `hz` 那一步：`A` 段非空（`a + 1`）。 -/
theorem runD_pos (a e r : ℕ) (W : List ΓH) (D : List ΓH)
    (hW : ∀ x ∈ W, x = hy ∨ x = hm) (hlen : W.length = e) (hr : 1 ≤ r) :
    reemitTwoTM.run (roundCost e) (curC (List.replicate (a + 1) ho ++ [hx]) hz e W r D)
      = Astate (List.replicate (a + 1) ho ++ [hx]) (e + 1) (r - 1) (W ++ [hm]) D := by
  have hS : List.replicate (a + 1) ho ++ [hx]
      = ho :: (List.replicate a ho ++ [hx]) := by
    rw [List.replicate_succ]; simp
  rw [hS]
  rw [round_hz ho (List.replicate a ho ++ [hx]) e r W D hW hlen hr (by simp) (by simp) (by simp)]
  simp [Astate]

/-! ## 7. 寻位（寻到源区最右格） -/

theorem p20_pass (z : ΓH) (hzmem : z = hx ∨ z = ho ∨ z = hz) (L : List ΓH) (b : ΓH)
    (R : List ΓH) :
    reemitTwoTM.step (⟨20, L, z, b :: R⟩ : Cfg ℕ ΓH) = ⟨20, z :: L, b, R⟩ := by
  rcases hzmem with rfl | rfl | rfl
  · exact p20_hx L b R
  · exact p20_ho L b R
  · exact p20_hz L b R

/-- 相 20 右行过 `hx/ho/hz`，落在 `hk1` 上。 -/
theorem seekScan (S : List ΓH) (hS : ∀ x ∈ S, x = ho ∨ x = hz) (L : List ΓH) (z : ΓH)
    (hzmem : z = hx ∨ z = ho ∨ z = hz) (R : List ΓH) :
    reemitTwoTM.run (S.length + 1) (⟨20, L, z, S ++ hk1 :: R⟩ : Cfg ℕ ΓH)
      = ⟨20, S.reverse ++ z :: L, hk1, R⟩ := by
  induction S generalizing L z with
  | nil => simp [TM.run, p20_pass z hzmem L hk1 R]
  | cons a S' ih =>
    have ha : a = hx ∨ a = ho ∨ a = hz := by
      rcases hS a (by simp) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hS' : ∀ x ∈ S', x = ho ∨ x = hz := fun x hx => hS x (by simp [hx])
    rw [show (a :: S').length + 1 = 1 + (S'.length + 1) by simp; omega, TM.run_add, run_one]
    simp only [List.cons_append]
    rw [p20_pass z hzmem L a (S' ++ hk1 :: R), ih hS' (z :: L) a ha]
    simp [List.reverse_cons, List.append_assoc]

/-- 寻位整趟：从左墙右行到 `hk1`，退一格压在源区最右格上。 -/
theorem seek (S : List ΓH) (hS : ∀ x ∈ S, x = ho ∨ x = hz) (hne : S ≠ [])
    (R : List ΓH) (hR : R ≠ []) :
    reemitTwoTM.run (S.length + 2) (⟨20, [], hx, S ++ hk1 :: R⟩ : Cfg ℕ ΓH)
      = ⟨0, S.reverse.tail ++ [hx], S.reverse.headD ho, hk1 :: R⟩ := by
  have hne' : S.reverse ≠ [] := by simpa using hne
  have hcons : S.reverse ++ [hx] = S.reverse.headD ho :: (S.reverse.tail ++ [hx]) := by
    cases h : S.reverse with
    | nil => exact absurd h hne'
    | cons a b => simp [h]
  rw [show S.length + 2 = (S.length + 1) + 1 by omega, TM.run_add,
    seekScan S hS [] hx (Or.inl rfl) R, hcons, run_one]
  obtain ⟨b0, R0, rfl⟩ : ∃ b0 R0, R = b0 :: R0 := by
    cases R with
    | nil => exact absurd rfl hR
    | cons b0 R0 => exact ⟨b0, R0, rfl⟩
  exact p20_hk1 _ _ _ _

/-- `hz` 那一步（统一形）：落到 `Astate`。 -/
theorem runD (a e r : ℕ) (W : List ΓH) (D : List ΓH)
    (hW : ∀ x ∈ W, x = hy ∨ x = hm) (hlen : W.length = e) (hr : 1 ≤ r) :
    reemitTwoTM.run (roundCost e) (curC (List.replicate a ho ++ [hx]) hz e W r D)
      = Astate (List.replicate a ho ++ [hx]) (e + 1) (r - 1) (W ++ [hm]) D := by
  cases a with
  | zero =>
    rw [runD_zero e r W D hW hlen hr]
    simp [Astate, curC]
  | succ a' =>
    exact runD_pos a' e r W D hW hlen hr

/-- 入口配置：`hx | ho^a hz ho^b | hk1 | hz^(a+b+2) | hx D`，读头在左墙。 -/
def reemitTwoIn (a b : ℕ) (D : List ΓH) : Cfg ℕ ΓH :=
  ⟨20, [], hx, List.replicate a ho ++ hz :: List.replicate b ho ++ hk1 ::
      List.replicate (a + b + 2) hz ++ hx :: D⟩

theorem revS_zero (a : ℕ) :
    (List.replicate a ho ++ [hz]).reverse = hz :: List.replicate a ho := by
  simp [List.reverse_append, List.reverse_replicate]

theorem revS_pos (a b : ℕ) :
    (List.replicate a ho ++ hz :: List.replicate b ho).reverse
      = List.replicate b ho ++ hz :: List.replicate a ho := by
  simp [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.append_assoc]

/-- `b = 0` 的寻位：直接落在段间定界的游标上。 -/
theorem seek_zero (a : ℕ) (D : List ΓH) :
    reemitTwoTM.run (a + 3) (reemitTwoIn a 0 D)
      = curC (List.replicate a ho ++ [hx]) hz 0 [] (a + 2) D := by
  have hS : ∀ x ∈ List.replicate a ho ++ [hz], x = ho ∨ x = hz := by
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rw [List.mem_replicate] at hx; exact Or.inl hx.2
    · exact Or.inr rfl
  have hne : (List.replicate a ho ++ [hz]) ≠ [] := by simp
  have h := seek (List.replicate a ho ++ [hz]) hS hne
    (List.replicate (a + 0 + 2) hz ++ hx :: D) (by simp)
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    revS_zero, List.tail_cons, List.headD_cons] at h
  have h2 : reemitTwoIn a 0 D
      = ⟨20, [], hx, (List.replicate a ho ++ [hz]) ++ hk1 ::
          (List.replicate (a + 0 + 2) hz ++ hx :: D)⟩ := by
    simp [reemitTwoIn, List.append_assoc]
  rw [h2, show a + 3 = a + 1 + 2 by omega, h]
  simp [curC, List.replicate_zero]

/-- `b ≥ 1` 的寻位：落在 `B` 段最右格上。 -/
theorem seek_pos (a b : ℕ) (hb : 1 ≤ b) (D : List ΓH) :
    reemitTwoTM.run (a + b + 3) (reemitTwoIn a b D)
      = Bstate (b - 1) a 0 (a + b + 2) [] D := by
  have hS : ∀ x ∈ List.replicate a ho ++ hz :: List.replicate b ho, x = ho ∨ x = hz := by
    intro x hx
    rw [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · rw [List.mem_replicate] at hx; exact Or.inl hx.2
    · exact Or.inr rfl
    · rw [List.mem_replicate] at hx; exact Or.inl hx.2
  have hne : (List.replicate a ho ++ hz :: List.replicate b ho) ≠ [] := by simp
  have h := seek (List.replicate a ho ++ hz :: List.replicate b ho) hS hne
    (List.replicate (a + b + 2) hz ++ hx :: D) (by simp)
  have hb' : b - 1 + 1 = b := by omega
  simp only [List.length_append, List.length_cons, List.length_replicate, revS_pos,
    List.headD_cons] at h
  have h2 : reemitTwoIn a b D
      = ⟨20, [], hx, (List.replicate a ho ++ hz :: List.replicate b ho) ++ hk1 ::
          (List.replicate (a + b + 2) hz ++ hx :: D)⟩ := by
    simp [reemitTwoIn, List.append_assoc]
  have hrep : List.replicate b ho = ho :: List.replicate (b - 1) ho := by
    rw [show b = b - 1 + 1 by omega, List.replicate_succ,
      show b - 1 + 1 - 1 = b - 1 by omega]
  rw [hrep] at h
  simp only [List.cons_append] at h
  rw [List.tail_cons, List.headD_cons] at h
  rw [h2, hrep, show a + b + 3 = a + (b + 1) + 2 by omega, h]
  simp [Bstate, curC, List.replicate_zero, List.append_assoc,
    show a + (b - 1 + 1) + 2 = a + b + 2 by omega, show b - 1 + 1 = b by omega]

/-! ## 8. 组装：两段换序主定理 -/

/-- 总步数。 -/
def reemitTwoCost (a b : ℕ) : ℕ :=
  (a + b + 3) + sumCost 0 b + roundCost b + sumCost (b + 1) a + finishCost (a + b + 1) 1

theorem hW_nil : ∀ x ∈ ([] : List ΓH), x = hy ∨ x = hm := by simp

theorem hW_rep (k : ℕ) : ∀ x ∈ List.replicate k hy, x = hy ∨ x = hm := by
  intro x hx; rw [List.mem_replicate] at hx; exact Or.inl hx.2

theorem hW_gen (b a : ℕ) :
    ∀ x ∈ List.replicate b hy ++ [hm] ++ List.replicate a hy, x = hy ∨ x = hm := by
  intro x hx
  rw [List.mem_append, List.mem_append, List.mem_singleton] at hx
  rcases hx with (hx | hx) | hx
  · rw [List.mem_replicate] at hx; exact Or.inl hx.2
  · exact Or.inr hx
  · rw [List.mem_replicate] at hx; exact Or.inl hx.2

theorem hlen_gen (b a : ℕ) :
    (List.replicate b hy ++ [hm] ++ List.replicate a hy).length = b + 1 + a := by
  simp
  omega

/-- **两段换序主定理**（`A B ↦ B A`，段长 `a`、`b` 在带上数）。 -/
theorem reemitTwo_run (a b : ℕ) (D : List ΓH) :
    reemitTwoTM.run (reemitTwoCost a b) (reemitTwoIn a b D)
      = doneCfg (a + b + 1) 1 (List.replicate b hy ++ [hm] ++ List.replicate a hy) D := by
  cases b with
  | zero =>
    rw [reemitTwoCost, show sumCost 0 0 = 0 from rfl,
      TM.run_add, TM.run_add, TM.run_add, TM.run_add, run_zero]
    rw [seek_zero a D]
    rw [runD a 0 (a + 2) [] D hW_nil rfl (by omega)]
    rw [show a + 2 - 1 = a + 1 by omega]
    simp only [Nat.zero_add, List.nil_append]
    rw [runA a 1 (a + 1) [hm] D (by
        intro x hx; rw [List.mem_singleton] at hx; exact Or.inr hx) (by simp) (by omega)]
    rw [show 1 + a = a + 0 + 1 by omega, show (a + 1) - a = 1 by omega,
      show List.replicate 0 hy ++ [hm] ++ List.replicate a hy = [hm] ++ List.replicate a hy by simp]
    rw [finish (a + 0 + 1) 1 ([hm] ++ List.replicate a hy) D (hW_gen 0 a)
      (by show ([hm] ++ List.replicate a hy).length = a + 0 + 1
          simp)
      (by omega) (by omega)]
  | succ b' =>
    rw [reemitTwoCost,
      show sumCost 0 (b' + 1) = sumCost 0 (b' + 1 - 1 + 1) by
        rw [show b' + 1 - 1 + 1 = b' + 1 by omega],
      TM.run_add, TM.run_add, TM.run_add, TM.run_add]
    rw [seek_pos a (b' + 1) (by omega) D]
    rw [runB (b' + 1 - 1) a 0 (a + (b' + 1) + 2) [] D hW_nil rfl (by omega)]
    simp only [List.nil_append, Nat.zero_add]
    rw [show b' + 1 - 1 + 1 = b' + 1 by omega,
      show a + (b' + 1) + 2 - (b' + 1) = a + 2 by omega]
    rw [runD a (b' + 1) (a + 2) (List.replicate (b' + 1) hy) D (hW_rep (b' + 1)) (by simp)
      (by omega)]
    rw [show a + 2 - 1 = a + 1 by omega]
    rw [runA a (b' + 1 + 1) (a + 1) (List.replicate (b' + 1) hy ++ [hm]) D
      (fun x hx => by
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with h | rfl
        · exact hW_rep (b' + 1) x h
        · exact Or.inr rfl)
      (by simp) (by omega)]
    rw [show (b' + 1 + 1) + a = a + (b' + 1) + 1 by omega,
      show (a + 1) - a = 1 by omega,
      show (List.replicate (b' + 1) hy ++ [hm]) ++ List.replicate a hy
        = List.replicate (b' + 1) hy ++ [hm] ++ List.replicate a hy by rw [List.append_assoc]]
    rw [finish (a + (b' + 1) + 1) 1
      (List.replicate (b' + 1) hy ++ [hm] ++ List.replicate a hy) D (hW_gen (b' + 1) a)
      (by rw [hlen_gen]; omega) (by omega) (by omega)]

/-! ## 9. 出口逐字、空间、实例 -/

/-- 出口带串（逐字）：`hx | hz^(a+b+2) | ho^b hz ho^a hz | hx D`。 -/
theorem reemitTwo_tape (a b : ℕ) (D : List ΓH) :
    tapeStr (reemitTwoTM.run (reemitTwoCost a b) (reemitTwoIn a b D))
      = hx :: (List.replicate (a + b + 2) hz ++ List.replicate b ho ++ hz ::
          List.replicate a ho ++ hz :: hx :: D) := by
  rw [reemitTwo_run]
  simp [doneCfg, resList, tapeStr, PvsNP.UniformCell.tapeStr, cleanSym, List.map_append,
    List.reverse_append, List.append_assoc]
  rw [rep_cons, ← List.cons_append, ← List.replicate_succ]

/-- 空间：`cellCount` 的粗界（其实是准确值）。 -/
theorem reemitTwo_space (a b : ℕ) (D : List ΓH) :
    PvsNP.ChkStateH.cellCount (reemitTwoTM.run (reemitTwoCost a b) (reemitTwoIn a b D))
      ≤ 2 * a + 2 * b + 6 + D.length := by
  rw [reemitTwo_run]
  simp [PvsNP.ChkStateH.cellCount, doneCfg, resList, List.length_append, List.length_reverse,
    List.length_map, List.length_replicate]
  omega

/-! 小实例自检（`decide` 纯计算）：`a = 1, b = 2`，出口带串应为
`hx hz^5 ho^2 hz ho hz hx`。 -/
set_option maxRecDepth 1000000 in
example : tapeStr (reemitTwoTM.run (reemitTwoCost 1 2) (reemitTwoIn 1 2 []))
    = [hx, hz, hz, hz, hz, hz, ho, ho, hz, ho, hz, hx] := by decide

/-! ## 10. 审计 -/

#print axioms reemitTwo_run
#print axioms reemitTwo_tape
#print axioms reemitTwo_space

end Reemit2H
end PvsNP
