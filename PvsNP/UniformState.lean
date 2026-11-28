import PvsNP.SetStateTM

/-!
# 一致版状态改写：`dirDecode` + `setStateFrom`（值驱动，q' 在带上）

`GAP_AUDIT_2_20261128.md` §1 的致命项：`setStateTM (q' : ℕ)` / `applyTM W g' d` 把
`q'`、方向烧进 `δ`。一台固定机器只有一个 `δ`，被仿真机的 `(q',d)` 来自查询串 ⇒
**必须在运行期从带上读**。本文件补两台无参数机（状态里只有固定相位 + 带上计数器）：

## 1. `dirDecode`（读方向）

方向编码是带上一个**两符号块** `b₀ :: b₁`（读头在块首）：

```
ho :: hw   ⇒  左   (halt 在 .dirL = accept)
hw :: ho   ⇒  右   (halt 在 .dirR = reject)
```

`.rc` 读 `b₀`（写回）右移 → `.ckL`/`.ckR` 核对 `b₁` 是另一半（写回）左移 →
控制态落 `.dirL` / `.dirR`，**块原样、读头回到块首**。坏块 → `.err`。

## 2. `setStateFrom`（写状态段）

入口布局（物理左→右，读头在 `hs`）：

```
BL = hz^n | ho^(q+1) | hz | hw^q' | hz | hs | cells
```

`hw^q'` 就是「新状态号」的一元块（`q'` 只在带上，不在状态/δ）。出口：

```
hz^(n+q+1) | ho^(q'+1) | hz | hs | cells        （读头回 hs，带长不变）
```

即状态段被值驱动地改写成 `ho^(q'+1) hz`，新状态块与旧段一起化成 `hz`，
几何与 `SetStateTM.setState_run` 出口同形（`ho` 串夹在两段 `hz` 之间、紧贴 `hs`），
可直接接下一回合。

相位（全部固定，无计数状态）：
`.s0`（hs 上左移）→ `.cr`（跨过块尾 `hz`）→ `.bw`（左行跨 `hw` 块、写回；
撞非 `hw` 即旧段尾 `hz`，改写成多出的那一格 `ho`）→ `.er`（左行擦旧 `ho` 写 `hz`，撞 `hz` 停）
→ `.bk`（右行跨刚擦出的 `hz` 区，撞 `ho` 停）→ `.cv`（右行把 `hw` 逐个改写成 `ho`，撞非 `hw` 停）
→ `.fin` → `.done`。

主规格步数：**`2q' + 2q + 12`**（按 `setStateFrom_run`，其中 1 步是停机后的填充；
`q' = 0` 的退化块见 `setStateFrom_run_zero`，`2q + 12`）；带长**不增长**
（`setStateFrom_space`）。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace UniformState

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem ho_ne_hz : ho ≠ hz := fun h => hz_ne_ho h.symm
theorem hw_ne_ho : hw ≠ ho := by decide
theorem ho_ne_hw : ho ≠ hw := fun h => hw_ne_ho h.symm
theorem hw_ne_hs : hw ≠ hs := fun h => hs_ne_hw h.symm

/-! ## 1. 方向解码 `dirDecode` -/

namespace DirDecode

/-- 状态：读符号 / 核对 / 两个出口 / 坏块。`accept = dirL`、`reject = dirR`（都停）。 -/
inductive DSt : Type where
  | dirL
  | dirR
  | rc
  | ckL
  | ckR
  | err
  deriving DecidableEq

/-- 转移表（无参数）。 -/
def ddδ : DSt → ΓH → DSt × ΓH × Dir
  | .dirL, g => (.dirL, g, Dir.stay)
  | .dirR, g => (.dirR, g, Dir.stay)
  | .err, g => (.err, g, Dir.stay)
  | .rc, g =>
    if g = ho then (.ckL, ho, Dir.right)
    else if g = hw then (.ckR, hw, Dir.right) else (.err, g, Dir.stay)
  | .ckL, g => if g = hw then (.dirL, g, Dir.left) else (.err, g, Dir.stay)
  | .ckR, g => if g = ho then (.dirR, g, Dir.left) else (.err, g, Dir.stay)

/-- 方向解码机。 -/
def dirDecode : TM DSt ΓH where
  start := .rc
  accept := .dirL
  reject := .dirR
  blank := hz
  inp := inpB
  δ := ddδ

theorem dRcL : dirDecode.δ DSt.rc ho = (DSt.ckL, ho, Dir.right) := by
  simp [dirDecode, ddδ]

theorem dRcR : dirDecode.δ DSt.rc hw = (DSt.ckR, hw, Dir.right) := by
  simp [dirDecode, ddδ, hw_ne_ho]

theorem dCkL : dirDecode.δ DSt.ckL hw = (DSt.dirL, hw, Dir.left) := by
  simp [dirDecode, ddδ]

theorem dCkR : dirDecode.δ DSt.ckR ho = (DSt.dirR, ho, Dir.left) := by
  simp [dirDecode, ddδ]

theorem rc_ne_acc : DSt.rc ≠ dirDecode.accept := by intro h; cases h
theorem rc_ne_rej : DSt.rc ≠ dirDecode.reject := by intro h; cases h
theorem ckL_ne_acc : DSt.ckL ≠ dirDecode.accept := by intro h; cases h
theorem ckL_ne_rej : DSt.ckL ≠ dirDecode.reject := by intro h; cases h
theorem ckR_ne_acc : DSt.ckR ≠ dirDecode.accept := by intro h; cases h
theorem ckR_ne_rej : DSt.ckR ≠ dirDecode.reject := by intro h; cases h

/-- **左支**：块 `ho :: hw` ⇒ 2 步后停在 `.dirL`，块原样、读头回块首。 -/
theorem dirDecode_run_left (L t : List ΓH) :
    dirDecode.run 2 ⟨DSt.rc, L, ho, hw :: t⟩ = ⟨DSt.dirL, L, ho, hw :: t⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add (M := dirDecode) 1 1,
    stepOf dirDecode DSt.rc DSt.ckL ho ho Dir.right rc_ne_acc rc_ne_rej dRcL L (hw :: t),
    mvRight,
    stepOf dirDecode DSt.ckL DSt.dirL hw hw Dir.left ckL_ne_acc ckL_ne_rej dCkL (ho :: L) t,
    mvLeft]

/-- **右支**：块 `hw :: ho` ⇒ 2 步后停在 `.dirR`，块原样、读头回块首。 -/
theorem dirDecode_run_right (L t : List ΓH) :
    dirDecode.run 2 ⟨DSt.rc, L, hw, ho :: t⟩ = ⟨DSt.dirR, L, hw, ho :: t⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add (M := dirDecode) 1 1,
    stepOf dirDecode DSt.rc DSt.ckR hw hw Dir.right rc_ne_acc rc_ne_rej dRcR L (ho :: t),
    mvRight,
    stepOf dirDecode DSt.ckR DSt.dirR ho ho Dir.left ckR_ne_acc ckR_ne_rej dCkR (hw :: L) t,
    mvLeft]

/-- 例：`ho :: hw` 解成「左」。 -/
example : dirDecode.run 2 ⟨DSt.rc, [], ho, [hw]⟩ = ⟨DSt.dirL, [], ho, [hw]⟩ := by
  decide

/-- 例：`hw :: ho` 解成「右」。 -/
example : dirDecode.run 2 ⟨DSt.rc, [], hw, [ho]⟩ = ⟨DSt.dirR, [], hw, [ho]⟩ := by
  decide

end DirDecode

/-! ## 2. 状态段改写 `setStateFrom` -/

namespace SetStateFrom

/-- 状态：八个固定相位，别名 `done` = accept = reject。 -/
inductive SSt : Type where
  | done
  | s0
  | cr
  | bw
  | er
  | bk
  | cv
  | fin
  deriving DecidableEq

/-- 转移表（无参数：`q'`、`q` 全在带上）。 -/
def sfδ : SSt → ΓH → SSt × ΓH × Dir
  | .done, g => (.done, g, Dir.stay)
  | .s0, g => (.cr, g, Dir.left)
  | .cr, g => (.bw, g, Dir.left)
  | .bw, g => if g = hw then (.bw, hw, Dir.left) else (.er, ho, Dir.left)
  | .er, g => if g = hz then (.bk, hz, Dir.stay) else (.er, hz, Dir.left)
  | .bk, g => if g = ho then (.cv, ho, Dir.right) else (.bk, g, Dir.right)
  | .cv, g => if g = hw then (.cv, ho, Dir.right) else (.fin, g, Dir.right)
  | .fin, g => (.done, g, Dir.stay)

/-- 值驱动的改状态段机。 -/
def setStateFrom : TM SSt ΓH where
  start := .s0
  accept := .done
  reject := .done
  blank := hz
  inp := inpB
  δ := sfδ

/-! ### 转移表引理 -/

theorem dS0 (g : ΓH) : setStateFrom.δ SSt.s0 g = (SSt.cr, g, Dir.left) := by
  simp [setStateFrom, sfδ]

theorem dCr (g : ΓH) : setStateFrom.δ SSt.cr g = (SSt.bw, g, Dir.left) := by
  simp [setStateFrom, sfδ]

theorem dBwHw : setStateFrom.δ SSt.bw hw = (SSt.bw, hw, Dir.left) := by
  simp [setStateFrom, sfδ]

theorem dBwOther (g : ΓH) (h : g ≠ hw) :
    setStateFrom.δ SSt.bw g = (SSt.er, ho, Dir.left) := by
  simp [setStateFrom, sfδ, h]

theorem dErStop : setStateFrom.δ SSt.er hz = (SSt.bk, hz, Dir.stay) := by
  simp [setStateFrom, sfδ]

theorem dErOther (g : ΓH) (h : g ≠ hz) :
    setStateFrom.δ SSt.er g = (SSt.er, hz, Dir.left) := by
  simp [setStateFrom, sfδ, h]

theorem dBkHo : setStateFrom.δ SSt.bk ho = (SSt.cv, ho, Dir.right) := by
  simp [setStateFrom, sfδ]

theorem dBkOther (g : ΓH) (h : g ≠ ho) :
    setStateFrom.δ SSt.bk g = (SSt.bk, g, Dir.right) := by
  simp [setStateFrom, sfδ, h]

theorem dCvHw : setStateFrom.δ SSt.cv hw = (SSt.cv, ho, Dir.right) := by
  simp [setStateFrom, sfδ]

theorem dCvOther (g : ΓH) (h : g ≠ hw) :
    setStateFrom.δ SSt.cv g = (SSt.fin, g, Dir.right) := by
  simp [setStateFrom, sfδ, h]

theorem dFin (g : ΓH) : setStateFrom.δ SSt.fin g = (SSt.done, g, Dir.stay) := by
  simp [setStateFrom, sfδ]

/-! ### 非停机（`accept = reject = done`） -/

theorem s0_ne : SSt.s0 ≠ setStateFrom.accept := by intro h; cases h
theorem s0_ne' : SSt.s0 ≠ setStateFrom.reject := by intro h; cases h
theorem cr_ne : SSt.cr ≠ setStateFrom.accept := by intro h; cases h
theorem cr_ne' : SSt.cr ≠ setStateFrom.reject := by intro h; cases h
theorem bw_ne : SSt.bw ≠ setStateFrom.accept := by intro h; cases h
theorem bw_ne' : SSt.bw ≠ setStateFrom.reject := by intro h; cases h
theorem er_ne : SSt.er ≠ setStateFrom.accept := by intro h; cases h
theorem er_ne' : SSt.er ≠ setStateFrom.reject := by intro h; cases h
theorem bk_ne : SSt.bk ≠ setStateFrom.accept := by intro h; cases h
theorem bk_ne' : SSt.bk ≠ setStateFrom.reject := by intro h; cases h
theorem cv_ne : SSt.cv ≠ setStateFrom.accept := by intro h; cases h
theorem cv_ne' : SSt.cv ≠ setStateFrom.reject := by intro h; cases h
theorem fin_ne : SSt.fin ≠ setStateFrom.accept := by intro h; cases h
theorem fin_ne' : SSt.fin ≠ setStateFrom.reject := by intro h; cases h

/-! ### 段内归纳：跨 `hw` 块（`.bw` → `.er`） -/

/-- **跨 `hw` 块**：`.bw` 在 `hw` 上、左边还有 `k` 个 `hw`，左行原样写回；
撞 `b`（≠ `hw`，即旧段尾 `hz`）改写成 `ho` 并左移一格到 `c`。步数 `k+2`。 -/
theorem bwWalk (k : ℕ) (L t : List ΓH) (b c : ΓH) (hb : b ≠ hw) :
    setStateFrom.run (k + 2)
      ⟨SSt.bw, List.replicate k hw ++ (b :: c :: L), hw, t⟩
    = ⟨SSt.er, L, c, ho :: (List.replicate (k + 1) hw ++ t)⟩ := by
  induction k generalizing L t with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    rw [show 2 = 1 + 1 from rfl, TM.run_add (M := setStateFrom) 1 1,
      stepOf setStateFrom SSt.bw SSt.bw hw hw Dir.left bw_ne bw_ne' dBwHw
        (b :: c :: L) t, mvLeft,
      stepOf setStateFrom SSt.bw SSt.er b ho Dir.left bw_ne bw_ne' (dBwOther b hb)
        (c :: L) (hw :: t), mvLeft]
    rfl
  | succ k ih =>
    rw [show k + 1 + 2 = 1 + (k + 2) from by omega,
      TM.run_add (M := setStateFrom) 1 (k + 2),
      show List.replicate (k + 1) hw ++ (b :: c :: L)
        = hw :: (List.replicate k hw ++ (b :: c :: L)) from by
        rw [List.replicate_succ, List.cons_append],
      stepOf setStateFrom SSt.bw SSt.bw hw hw Dir.left bw_ne bw_ne' dBwHw
        (hw :: (List.replicate k hw ++ (b :: c :: L))) t, mvLeft,
      ih (L) (hw :: t)]
    rw [rep_cons_append]

/-- **旧段尾独有一格**（`q' = 0` 退化）：`.bw` 直接在 `b` 上，改写成 `ho`、左移。 -/
theorem z1Step (L t : List ΓH) (b c : ΓH) (_f : ΓH) (hb : b ≠ hw) :
    setStateFrom.run 1 ⟨SSt.bw, c :: L, b, t⟩
      = ⟨SSt.er, L, c, ho :: t⟩ := by
  rw [stepOf setStateFrom SSt.bw SSt.er b ho Dir.left bw_ne bw_ne' (dBwOther b hb)
      (c :: L) t, mvLeft]

/-! ### 段内归纳：右行把 `hw` 改写成 `ho`（`.cv` 内部） -/

/-- **改写成 `ho`**：`.cv` 在 `hw` 上，右带 `hw^j ++ b :: rest`（`b` ≠ `hw`）。
`j+1` 步后读头停 `b`，左带 `ho^(j+1) ++ L`。 -/
theorem convRun (j : ℕ) (L : List ΓH) (b : ΓH) (_hb : b ≠ hw) (rest : List ΓH) :
    setStateFrom.run (j + 1) ⟨SSt.cv, L, hw, List.replicate j hw ++ b :: rest⟩
      = ⟨SSt.cv, List.replicate (j + 1) ho ++ L, b, rest⟩ := by
  induction j generalizing L with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    rw [stepOf setStateFrom SSt.cv SSt.cv hw ho Dir.right cv_ne cv_ne' dCvHw
      L (b :: rest), mvRight]
    rfl
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega,
      TM.run_add (M := setStateFrom) 1 (k + 1),
      show List.replicate (k + 1) hw ++ b :: rest
        = hw :: (List.replicate k hw ++ b :: rest) from by
        rw [List.replicate_succ, List.cons_append],
      stepOf setStateFrom SSt.cv SSt.cv hw ho Dir.right cv_ne cv_ne' dCvHw
        L (hw :: (List.replicate k hw ++ b :: rest)), mvRight,
      ih (ho :: L),
      show (1 : ℕ) + (k + 1) = k + 1 + 1 from by omega,
      rep_cons_append]

/-- **收尾**：`.cv` 在非 `hw` 上（块尾 `hz`）→ 右移进 `hs` → `.fin` 停下。2 步。 -/
theorem endRun (L : List ΓH) (rest : List ΓH) :
    setStateFrom.run 2 ⟨SSt.cv, L, hz, hs :: rest⟩
      = ⟨SSt.done, hz :: L, hs, rest⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add (M := setStateFrom) 1 1,
    stepOf setStateFrom SSt.cv SSt.fin hz hz Dir.right cv_ne cv_ne'
      (dCvOther hz hz_ne_hw) L (hs :: rest), mvRight,
    stepOf setStateFrom SSt.fin SSt.done hs hs Dir.stay fin_ne fin_ne' (dFin hs)
      (hz :: L) rest, mvStay]

/-! ## 3. 主规格：后半段（从 `.er` 起） -/
/-- `.done` 上多少步都不动（accept = reject）。 -/
theorem donePad (n : ℕ) (L : List ΓH) (g : ΓH) (r : List ΓH) :
    setStateFrom.run n ⟨SSt.done, L, g, r⟩ = ⟨SSt.done, L, g, r⟩ :=
  TM.run_of_halted (M := setStateFrom) (c := ⟨SSt.done, L, g, r⟩) (Or.inl rfl) n

/-- **后半段**：`.er` 在最近一个旧 `ho` 上，左带 `ho^q ++ hz^n`（`n ≥ 1`），
右带 `ho :: (hw^q' ++ hz :: hs :: cells)`。落 `.done` 在 `hs` 上。

步数 `(q+2) + (q+3) + (q'+3)`（真跑完提前停的那一步由 `donePad` 填）；
出口左带 `hz :: (ho^(q'+1) ++ hz^(n+q+1))`。 -/
theorem tail_run (n q q' : ℕ) (hn : 1 ≤ n) (cells : List ΓH) :
    setStateFrom.run ((q + 2) + (q + 3) + (q' + 3))
      ⟨SSt.er, List.replicate q ho ++ List.replicate n hz, ho,
        ho :: (List.replicate q' hw ++ hz :: hs :: cells)⟩
    = ⟨SSt.done, hz :: (List.replicate (q'+1) ho ++ List.replicate (n + q + 1) hz),
        hs, cells⟩ := by
  -- `hz^n = hz :: hz^(n-1)`
  have hsplit : List.replicate n hz = hz :: List.replicate (n - 1) hz := by
    have hn0 : 0 < n := by omega
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hn0]
    rw [List.replicate_succ]
    congr 1
  -- (1) 擦旧段：`.er` 左行写 hz 撞 hz 停
  have h1 : setStateFrom.run (q + 2)
      ⟨SSt.er, List.replicate q ho ++ (hz :: List.replicate (n - 1) hz), ho,
        ho :: (List.replicate q' hw ++ hz :: hs :: cells)⟩
      = ⟨SSt.bk, List.replicate (n - 1) hz, hz,
          List.replicate (q + 1) hz
            ++ (ho :: (List.replicate q' hw ++ hz :: hs :: cells))⟩ := by
    rw [show q + 2 = (List.replicate q ho).length + 2 from by simp,
      PvsNP.SetStateTM.eraseLeft setStateFrom hz hz SSt.er SSt.bk er_ne er_ne'
        (fun g hg => dErOther g hg) dErStop
        (List.replicate q ho) (PvsNP.SetStateTM.notMem_replicate_of_ne hz_ne_ho q)
        ho ho_ne_hz (List.replicate (n - 1) hz)
        (ho :: (List.replicate q' hw ++ hz :: hs :: cells)),
      List.length_replicate]
  -- `.bk` 停下时左带形状
  have hLk : ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz))
      = ho :: List.replicate (n + q + 1) hz := by
    rw [show List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)
        = List.replicate (n + q + 1) hz from by
      rw [rep_cons_append, ← List.replicate_add]
      congr 1
      omega]
  rcases q' with _ | k
  · -- q' = 0：块空，`.cv` 直接在块尾 `hz` 上
    have h2 : setStateFrom.run (q + 3)
        ⟨SSt.bk, List.replicate (n - 1) hz, hz,
            List.replicate (q + 1) hz
              ++ (ho :: (List.replicate 0 hw ++ hz :: hs :: cells))⟩
        = ⟨SSt.cv,
            ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)),
            hz, hs :: cells⟩ := by
      rw [show q + 3 = (List.replicate (q + 1) hz).length + 2 from by simp,
        walkHit setStateFrom ho SSt.bk SSt.cv ho Dir.right bk_ne bk_ne'
          (fun g hg => dBkOther g hg) dBkHo
          (List.replicate (q + 1) hz)
          (PvsNP.SetStateTM.notMem_replicate_of_ne ho_ne_hz (q + 1))
          hz hz_ne_ho (List.replicate (n - 1) hz)
          (List.replicate 0 hw ++ hz :: hs :: cells),
        show List.replicate 0 hw = ([] : List ΓH) from rfl,
        List.nil_append, mvRight, List.reverse_replicate]
    rw [show (q + 2) + (q + 3) + (0 + 3) = ((q + 2) + ((q + 3) + 2)) + 1 from by omega,
      TM.run_add (M := setStateFrom) ((q + 2) + ((q + 3) + 2)) 1,
      TM.run_add (M := setStateFrom) (q + 2) ((q + 3) + 2),
      hsplit, h1,
      TM.run_add (M := setStateFrom) (q + 3) 2,
      h2, hLk, endRun,
      donePad 1 (hz :: ho :: List.replicate (n + q + 1) hz) hs cells]
    rw [show List.replicate (0 + 1) ho = [ho] from by rw [List.replicate_succ]; rfl]
    rfl
  · -- q' = k+1：`.cv` 在块首 `hw` 上，右行改写
    have h2 : setStateFrom.run (q + 3)
        ⟨SSt.bk, List.replicate (n - 1) hz, hz,
            List.replicate (q + 1) hz
              ++ (ho :: (List.replicate (k + 1) hw ++ hz :: hs :: cells))⟩
        = ⟨SSt.cv,
            ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)),
            hw, List.replicate k hw ++ hz :: hs :: cells⟩ := by
      rw [show q + 3 = (List.replicate (q + 1) hz).length + 2 from by simp,
        walkHit setStateFrom ho SSt.bk SSt.cv ho Dir.right bk_ne bk_ne'
          (fun g hg => dBkOther g hg) dBkHo
          (List.replicate (q + 1) hz)
          (PvsNP.SetStateTM.notMem_replicate_of_ne ho_ne_hz (q + 1))
          hz hz_ne_ho (List.replicate (n - 1) hz)
          (List.replicate (k + 1) hw ++ hz :: hs :: cells),
        show List.replicate (k + 1) hw = hw :: List.replicate k hw from by
          rw [List.replicate_succ],
        List.cons_append, mvRight, List.reverse_replicate]
    rw [show (q + 2) + (q + 3) + ((k + 1) + 3)
          = ((q + 2) + ((q + 3) + (k + 3))) + 1 from by omega,
      TM.run_add (M := setStateFrom) ((q + 2) + ((q + 3) + (k + 3))) 1,
      TM.run_add (M := setStateFrom) (q + 2) ((q + 3) + (k + 3)),
      hsplit, h1,
      TM.run_add (M := setStateFrom) (q + 3) (k + 3),
      h2, hLk,
      TM.run_add (M := setStateFrom) (k + 1) 2,
      convRun k _ hz hz_ne_hw (hs :: cells),
      show (List.replicate (k + 1) ho ++ (ho :: List.replicate (n + q + 1) hz))
          = List.replicate (k + 2) ho ++ List.replicate (n + q + 1) hz from by
        rw [rep_cons_append],
      endRun,
      donePad 1 (hz :: (List.replicate (k + 2) ho
        ++ List.replicate (n + q + 1) hz)) hs cells]

/-! ## 4. 主规格：`setStateFrom_run`（`1 ≤ q'`） -/

/-- **值驱动改状态段**。入口（物理左→右，读头在 `hs`）：

```
hz^n | ho^(q+1) | hz | hw^q' | hz | hs | cells
```

出口（读头回 `hs`，带长不变）：

```
hz^(n+q+1) | ho^(q'+1) | hz | hs | cells
```

`q'` 只从带上的 `hw^q'` 块读；状态/δ 无参数。步数 `2q' + 2q + 12`
（其中 1 步是停机后的填充；`q' = 0` 的退化块见 `setStateFrom_run_zero`）。 -/
theorem setStateFrom_run (n q q' : ℕ) (hn : 1 ≤ n) (hq' : 1 ≤ q') (cells : List ΓH) :
    setStateFrom.run (2*q' + 2*q + 12)
      ⟨SSt.s0, List.reverse (List.replicate n hz ++ List.replicate (q+1) ho ++ [hz]
        ++ List.replicate q' hw ++ [hz]), hs, cells⟩
    = ⟨SSt.done, List.reverse (List.replicate n hz ++ List.replicate (q+1) hz
        ++ List.replicate (q'+1) ho ++ [hz]), hs, cells⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, q' = k + 1 := ⟨q' - 1, by omega⟩
  -- 输入左带展开成近邻优先
  have hL0 : List.reverse (List.replicate n hz ++ List.replicate (q + 1) ho ++ [hz]
        ++ List.replicate (k + 1) hw ++ [hz])
      = hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)) := by
    simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
  -- P1：`.s0` 在 `hs` 上左移
  have hs1 : setStateFrom.run 1
      ⟨SSt.s0, hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)), hs, cells⟩
      = ⟨SSt.cr, List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz), hz, hs :: cells⟩ := by
    rw [stepOf setStateFrom SSt.s0 SSt.cr hs hs Dir.left s0_ne s0_ne' (dS0 hs)
      (hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
        ++ List.replicate n hz))) cells, mvLeft]
  -- P2：`.cr` 跨过块尾 `hz`
  have hcr : setStateFrom.run 1
      ⟨SSt.cr, List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
        ++ List.replicate n hz), hz, hs :: cells⟩
      = ⟨SSt.bw, List.replicate k hw ++ hz :: (List.replicate (q + 1) ho
        ++ List.replicate n hz), hw, hz :: hs :: cells⟩ := by
    rw [show List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)
        = hw :: (List.replicate k hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)) from by
      rw [List.replicate_succ, List.cons_append],
      stepOf setStateFrom SSt.cr SSt.bw hz hz Dir.left cr_ne cr_ne' (dCr hz)
        (hw :: (List.replicate k hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz))) (hs :: cells), mvLeft]
  rw [hL0,
    show 2*(k + 1) + 2*q + 12
        = 1 + (1 + ((k + 2) + (((q + 2) + (q + 3) + ((k + 1) + 3)) + 1))) from by omega,
    TM.run_add (M := setStateFrom) 1
      (1 + ((k + 2) + (((q + 2) + (q + 3) + ((k + 1) + 3)) + 1))),
    hs1,
    TM.run_add (M := setStateFrom) 1
      ((k + 2) + (((q + 2) + (q + 3) + ((k + 1) + 3)) + 1)),
    hcr,
    TM.run_add (M := setStateFrom) (k + 2)
      (((q + 2) + (q + 3) + ((k + 1) + 3)) + 1),
    show List.replicate (q + 1) ho ++ List.replicate n hz
        = ho :: (List.replicate q ho ++ List.replicate n hz) from by
      rw [List.replicate_succ, List.cons_append],
    bwWalk k (List.replicate q ho ++ List.replicate n hz) (hz :: hs :: cells)
      hz ho hz_ne_hw,
    TM.run_add (M := setStateFrom) ((q + 2) + (q + 3) + ((k + 1) + 3)) 1,
    tail_run n q (k + 1) hn cells,
    donePad 1 (hz :: (List.replicate ((k + 1) + 1) ho
      ++ List.replicate (n + q + 1) hz)) hs cells]
  congr 1
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [show n + q + 1 = (q + 1) + n from by omega, List.replicate_add]
  simp

/-! ## 5. `q' = 0` 退化（块为空） -/

/-- **`q' = 0`**：新状态块为空，只需擦旧段并把段尾 `hz` 改写成唯一那格 `ho`。 -/
theorem setStateFrom_run_zero (n q : ℕ) (hn : 1 ≤ n) (cells : List ΓH) :
    setStateFrom.run (2*q + 12)
      ⟨SSt.s0, List.reverse (List.replicate n hz ++ List.replicate (q+1) ho ++ [hz]
        ++ [hz]), hs, cells⟩
    = ⟨SSt.done, List.reverse (List.replicate n hz ++ List.replicate (q+1) hz
        ++ List.replicate 1 ho ++ [hz]), hs, cells⟩ := by
  have hL0 : List.reverse (List.replicate n hz ++ List.replicate (q + 1) ho ++ [hz]
        ++ [hz])
      = hz :: (hz :: (List.replicate (q + 1) ho ++ List.replicate n hz)) := by
    simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
  have hs1 : setStateFrom.run 1
      ⟨SSt.s0, hz :: (hz :: (List.replicate (q + 1) ho ++ List.replicate n hz)),
        hs, cells⟩
      = ⟨SSt.cr, hz :: (List.replicate (q + 1) ho ++ List.replicate n hz), hz,
          hs :: cells⟩ := by
    rw [stepOf setStateFrom SSt.s0 SSt.cr hs hs Dir.left s0_ne s0_ne' (dS0 hs)
      (hz :: (hz :: (List.replicate (q + 1) ho ++ List.replicate n hz))) cells, mvLeft]
  have hcr : setStateFrom.run 1
      ⟨SSt.cr, hz :: (List.replicate (q + 1) ho ++ List.replicate n hz), hz,
        hs :: cells⟩
      = ⟨SSt.bw, List.replicate (q + 1) ho ++ List.replicate n hz, hz,
          hz :: hs :: cells⟩ := by
    rw [stepOf setStateFrom SSt.cr SSt.bw hz hz Dir.left cr_ne cr_ne' (dCr hz)
      (hz :: (List.replicate (q + 1) ho ++ List.replicate n hz)) (hs :: cells), mvLeft]
  have hz1 : setStateFrom.run 1
      ⟨SSt.bw, List.replicate (q + 1) ho ++ List.replicate n hz, hz,
        hz :: hs :: cells⟩
      = ⟨SSt.er, List.replicate q ho ++ List.replicate n hz, ho,
          ho :: (hz :: hs :: cells)⟩ := by
    rw [show List.replicate (q + 1) ho ++ List.replicate n hz
        = ho :: (List.replicate q ho ++ List.replicate n hz) from by
      rw [List.replicate_succ, List.cons_append],
      z1Step (List.replicate q ho ++ List.replicate n hz) (hz :: hs :: cells)
        hz ho hz hz_ne_hw]
  rw [hL0,
    show 2*q + 12 = 1 + (1 + (1 + (((q + 2) + (q + 3) + (0 + 3)) + 1))) from by omega,
    TM.run_add (M := setStateFrom) 1
      (1 + (1 + (((q + 2) + (q + 3) + (0 + 3)) + 1))),
    hs1,
    TM.run_add (M := setStateFrom) 1 (1 + (((q + 2) + (q + 3) + (0 + 3)) + 1)),
    hcr,
    TM.run_add (M := setStateFrom) 1 (((q + 2) + (q + 3) + (0 + 3)) + 1),
    hz1,
    show (⟨SSt.er, List.replicate q ho ++ List.replicate n hz, ho,
        ho :: (hz :: hs :: cells)⟩ : Cfg SSt ΓH)
      = ⟨SSt.er, List.replicate q ho ++ List.replicate n hz, ho,
        ho :: (List.replicate 0 hw ++ hz :: hs :: cells)⟩ from rfl,
    TM.run_add (M := setStateFrom) ((q + 2) + (q + 3) + (0 + 3)) 1,
    tail_run n q 0 hn cells,
    donePad 1 (hz :: (List.replicate (0 + 1) ho
      ++ List.replicate (n + q + 1) hz)) hs cells]
  congr 1
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [show n + q + 1 = (q + 1) + n from by omega, List.replicate_add]
  simp

/-! ## 6. 空间账：带长不增长 -/

/-- 带长（左带 + 读头格 + 右带）。 -/
def tsize (c : Cfg SSt ΓH) : ℕ := c.left.length + 1 + c.right.length

/-- **空间：`setStateFrom` 带长完全不变**（`≤ C*(q+q')` 取 `C = 2`）。 -/
theorem setStateFrom_space (n q q' : ℕ) (hn : 1 ≤ n) (hq' : 1 ≤ q') (cells : List ΓH) :
    tsize (setStateFrom.run (2*q' + 2*q + 12)
      ⟨SSt.s0, List.reverse (List.replicate n hz ++ List.replicate (q+1) ho ++ [hz]
        ++ List.replicate q' hw ++ [hz]), hs, cells⟩)
      ≤ tsize ⟨SSt.s0, List.reverse (List.replicate n hz ++ List.replicate (q+1) ho
          ++ [hz] ++ List.replicate q' hw ++ [hz]), hs, cells⟩
        + 2 * (q + q') := by
  rw [setStateFrom_run n q q' hn hq' cells]
  simp [tsize, List.length_append, List.length_replicate]
  omega

/-! ## 7. 两例 `decide` -/

/-- 例 1：`q' = 1`、`q = 1`、`n = 1`：`hz | ho ho hz | hw hz | hs` ⇒ `hz hz hz | ho ho hz | hs`。 -/
example : setStateFrom.run (2*1 + 2*1 + 12)
    ⟨SSt.s0, List.reverse ([hz] ++ [ho, ho] ++ [hz] ++ [hw] ++ [hz]), hs, []⟩
    = ⟨SSt.done, List.reverse ([hz] ++ [hz, hz] ++ [ho, ho] ++ [hz]), hs, []⟩ := by
  decide

/-- 例 2：`q' = 3`、`q = 1`、`n = 2`：`hz hz | ho ho hz | hw hw hw hz | hs`
⇒ `hz hz hz hz hz | ho ho ho ho hz | hs`。 -/
example : setStateFrom.run (2*3 + 2*1 + 12)
    ⟨SSt.s0, List.reverse ([hz, hz] ++ [ho, ho] ++ [hz] ++ [hw, hw, hw] ++ [hz]), hs, []⟩
    = ⟨SSt.done, List.reverse ([hz, hz] ++ [hz, hz] ++ [ho, ho, ho, ho] ++ [hz]), hs, []⟩ := by
  decide

end SetStateFrom

end UniformState
end PvsNP

#print axioms PvsNP.UniformState.DirDecode.dirDecode_run_left
#print axioms PvsNP.UniformState.DirDecode.dirDecode_run_right
#print axioms PvsNP.UniformState.SetStateFrom.bwWalk
#print axioms PvsNP.UniformState.SetStateFrom.convRun
#print axioms PvsNP.UniformState.SetStateFrom.tail_run
#print axioms PvsNP.UniformState.SetStateFrom.setStateFrom_run
#print axioms PvsNP.UniformState.SetStateFrom.setStateFrom_run_zero
#print axioms PvsNP.UniformState.SetStateFrom.setStateFrom_space
