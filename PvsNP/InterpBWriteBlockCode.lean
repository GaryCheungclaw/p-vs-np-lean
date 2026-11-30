import PvsNP.InterpBMachineWriteRun
import PvsNP.MulVarBlockSim4Wire

/-!
# L235 · 6′ 写回机 × `blockCode` 的复合：让写回机在 `Fin 4` 出口上跑出整条 `run`

新文件（不改任何已存在 `.lean`），namespace `PvsNP.InterpBWriteBlockCode`。

## 补的是哪块

L232 的诚实边界写着：**不声称 6′ 写回机自身的 `run`**（那条归 L205）。
L205 给了 6′ 写在 `Fin (stateCount …)` 侧、带 `t : List G10` 的入口 `writePhaseIn` 与
`2·|pack t| + 4` 步真 `run` 等式；L228 给了 `Fin 4 → Fin (altCount m B)` 的接驳
`blockCode` 及 6′ 真带（尾 `[]`）**无条件**路由存在（`routeStepWrite_block_nil`）。

本卡把两者**复合**：6′ 写回机跑在 `Fin 4` 带经 `blockCode` 投影出的目标带形上，
得到整条 `run`（同一台机器、同一步数），并交 `Fin 4` 侧的写回义务。

| 名字 | 内容 |
|---|---|
| `writePhase4` | 6′ 写回机在 `Fin 4` 侧入口：右带 = `l6.map blockCode` |
| `writePhase4_eq_in` | 若 `l6.map blockCode = wmL :: pack t ++ [wmR]`，则它就是 `writePhaseIn t L₀ a []` |
| `writePhase4_run` | **真 `run`**：`2·|pack t| + 4` 步落到 `writePhaseOut … t L₀ []` |
| `writePhase4_decode` | 解码回：区段 `unpack = some t`、答案格 `= wAns`、状态 `Sum.inl (p, ans)` |
| `writePhase4_space` | 空间精确相等（写回零开销，逐字 `=`） |
| `writeback4_obligation_holds` | `Fin 4` 侧写回义务：**存在**这样的 `Fin 4` 源带且四条性质全成立 |

## 诚实边界

* 复合是**真**复合：机器仍是 L205 的 `WTM`，步数 `2·|pack t| + 4` 未变；
  唯一「新东西」是把右带换成 `Fin 4` 带的 `blockCode` 像 —— 由 `routeStepWrite_block_nil` 无条件保证存在。
* 不声称转写机存在性（`TranscribeSpec`，L206）；不声称 `blockSim4` 整机 `run`（L231 负责）。
* `Fin 4` 源带 `l6` 只是**存在**（`∃`），具体是哪串由路由给出；其格数不影响空间等式（结论经 `blockCode` 保持格数）。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace InterpBWriteBlockCode

open PvsNP.TM
open PvsNP.InterpBSeg2
open PvsNP.InterpBSeg2c
open PvsNP.InterpBSeg3
open PvsNP.InterpBMachineWrite
open PvsNP.BlockSim4Wire
open PvsNP.InterpBMachineWriteRun

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k m P ki ctrl B : ℕ}

/-! ## §1 `Fin 4` 侧入口形态 -/

/-- **6′ 写回机在 `Fin 4` 侧入口**：头停在外层答案格 `a`，右带 = `l6` 经 `blockCode` 的目标带。
（`p ans M` 不参与构造，只用于说明「哪台写回机」，故不入参；机器由 `WTM hc B2 p ans M` 给出。） -/
def writePhase4 (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (l6 : List (Fin 4))
    (L₀ : List (Fin (altCount m B))) (a : Fin (altCount m B)) :
    Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)) :=
  ⟨q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀, a,
    l6.map (blockCode (m := m) (B := B) B2)⟩

/-- 带形对齐：若 `l6` 的 `blockCode` 像恰是 6′ 真带 `wmL :: pack t ++ [wmR]`，
则 `writePhase4` 就是 `writePhaseIn t L₀ a []`（尾空）。 -/
theorem writePhase4_eq_in (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (t : List InterpBSeg2c.G10)
    (L₀ : List (Fin (altCount m B))) (a : Fin (altCount m B)) (l6 : List (Fin 4))
    (hl6 : l6.map (blockCode (m := m) (B := B) B2)
        = wmL (m := m) (B := B) B2 :: InterpBSeg2c.pack (m := m) (B := B) t
            ++ [wmR (m := m) (B := B) B2]) :
    writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a
      = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a [] := by
  unfold writePhase4 writePhaseIn
  rw [hl6]

/-! ## §2 整条 `run` 等式 -/

/-- **主定理**：写回机跑在 `Fin 4` 带形上，仍是 `2·|pack t| + 4` 步真落到出口
`writePhaseOut … t L₀ []`。 -/
theorem writePhase4_run (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (t : List InterpBSeg2c.G10)
    (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (L₀ : List (Fin (altCount m B))) (a : Fin (altCount m B)) (l6 : List (Fin 4))
    (hl6 : l6.map (blockCode (m := m) (B := B) B2)
        = wmL (m := m) (B := B) B2 :: InterpBSeg2c.pack (m := m) (B := B) t
            ++ [wmR (m := m) (B := B) B2]) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
        (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)
      = writePhaseOut (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) B2 p ans M t L₀ [] := by
  rw [writePhase4_eq_in hc B2 t L₀ a l6 hl6]
  exact writePhase_run (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) t L₀ a []

/-! ## §3 解码 + 空间 -/

/-- **解码**：写回后区段读出仍是 `pack t`（`unpack = some t`）、答案格 `= wAns`、
状态解码成 `Sum.inl (p, ans)`。（经 `blockCode` 投影后与 L205 同一条解码。） -/
theorem writePhase4_decode (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (hk : 0 < k)
    (t : List InterpBSeg2c.G10) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (L₀ : List (Fin (altCount m B))) (a : Fin (altCount m B)) (l6 : List (Fin 4))
    (hl6 : l6.map (blockCode (m := m) (B := B) B2)
        = wmL (m := m) (B := B) B2 :: InterpBSeg2c.pack (m := m) (B := B) t
            ++ [wmR (m := m) (B := B) B2]) :
    (unpack (m := m) (B := B)
        (readRegion (wmR (m := m) (B := B) B2)
          ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
            (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)).right) = some t)
    ∧ ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
            (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)).left.head?
        = some (wAns (m := m) (B := B) ans M)
    ∧ stateDecode (ki := ki) (ctrl := ctrl) hk
        ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
            (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)).state
        = Sum.inl (p, ans) := by
  rw [writePhase4_eq_in hc B2 t L₀ a l6 hl6]
  exact writePhase_decode (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) hk t L₀ a []

/-- **空间精确相等**：写回前后 `Cfg.space` 逐字相等（经 `blockCode` 保持格数）。
`acceptsInSpace` 对预算不单调，故必须等式而非 `≤`。 -/
theorem writePhase4_space (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (t : List InterpBSeg2c.G10)
    (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (L₀ : List (Fin (altCount m B))) (a : Fin (altCount m B)) (l6 : List (Fin 4))
    (hl6 : l6.map (blockCode (m := m) (B := B) B2)
        = wmL (m := m) (B := B) B2 :: InterpBSeg2c.pack (m := m) (B := B) t
            ++ [wmR (m := m) (B := B) B2]) :
    ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
        (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)).space
      = (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a).space := by
  rw [writePhase4_eq_in hc B2 t L₀ a l6 hl6]
  exact writePhase_space (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) t L₀ a []

/-! ## §4 `Fin 4` 侧写回义务（一条拿全） -/

/-- **`Fin 4` 侧写回义务成立**：对任意内层内容 `t`、答案/外层数据 `p ans M L₀ a`、
内层 `k > 0`，**存在**一串 `Fin 4` 源带 `l6`，其 `blockCode` 像恰为 6′ 真带
`wmL :: pack t ++ [wmR]`，且写回机从 `writePhase4 l6` 跑 `2·|pack t| + 4` 步：
落 `writePhaseOut`、区段解回 `t`、答案格 `wAns`、状态解回 `(p, ans)`、空间精确相等。 -/
theorem writeback4_obligation_holds (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (hk : 0 < k)
    (t : List InterpBSeg2c.G10) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (L₀ : List (Fin (altCount m B))) (a : Fin (altCount m B)) :
    ∃ l6 : List (Fin 4),
      l6.map (blockCode (m := m) (B := B) B2)
          = wmL (m := m) (B := B) B2 :: InterpBSeg2c.pack (m := m) (B := B) t
              ++ [wmR (m := m) (B := B) B2]
      ∧ (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
            (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)
          = writePhaseOut (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) B2 p ans M t L₀ []
      ∧ unpack (m := m) (B := B)
          (readRegion (wmR (m := m) (B := B) B2)
            ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
              (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
              (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)).right) = some t
      ∧ ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
              (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
              (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)).left.head?
          = some (wAns (m := m) (B := B) ans M)
      ∧ stateDecode (ki := ki) (ctrl := ctrl) hk
          ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
              (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
              (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)).state
          = Sum.inl (p, ans)
      ∧ ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
              (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
              (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a)).space
          = (writePhase4 (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B) hc B2 l6 L₀ a).space := by
  obtain ⟨l6, hl6⟩ := routeStepWrite_block_nil (m := m) (B := B) B2 t
  exact ⟨l6, hl6,
    writePhase4_run hc B2 t p ans M L₀ a l6 hl6,
    (writePhase4_decode hc B2 hk t p ans M L₀ a l6 hl6).1,
    (writePhase4_decode hc B2 hk t p ans M L₀ a l6 hl6).2.1,
    (writePhase4_decode hc B2 hk t p ans M L₀ a l6 hl6).2.2,
    writePhase4_space hc B2 t p ans M L₀ a l6 hl6⟩

end InterpBWriteBlockCode
end PvsNP

#print axioms PvsNP.InterpBWriteBlockCode.writePhase4_eq_in
#print axioms PvsNP.InterpBWriteBlockCode.writePhase4_run
#print axioms PvsNP.InterpBWriteBlockCode.writePhase4_decode
#print axioms PvsNP.InterpBWriteBlockCode.writePhase4_space
#print axioms PvsNP.InterpBWriteBlockCode.writeback4_obligation_holds
