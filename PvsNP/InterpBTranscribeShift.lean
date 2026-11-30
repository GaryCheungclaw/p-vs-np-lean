import PvsNP.InterpBTranscribeExpand

/-!
# L206 · 展开相第三段：`qback` 起的移位相（`qcar0/1/2` 进位链）—— 骨架 + 接缝

**不改任何已存在的 `.lean`。** 详见 `NOTES_L206_SHIFT.md`。

## 本文件交什么

L204（`InterpBTranscribeExpand.lean`）交展开相**第一半**（`qex → qseek` 右扫到右端哨兵，
`tr_expand_seek`），并把 `qback` 起的「每符号 4 格 + 右推剩余 3」移位相留作占位。

本文件在**同一台机**（同状态空间 `Q k P ki ctrl`、同字母表 `G m B`）上：

| 名字 | 内容 |
|---|---|
| `shiftTM` | `expandTM` 的扩展：`qback` / `qcar0` / `qcar1` / `qcar2` / `qret` 有**明确 δ**（三相位进位链，向左扫） |
| `shift_step_back_blank_cons` / `_back_sym_cons` | `qback` 单步（空 / 符号分支） |
| `shift_step_car0_blank_cons` / `_car0_sym_cons` / `_car1_sym_cons` / `_car2_sym_cons` | 进位链单步（代表格） |
| `shift_car0_noHalt` / `_car1_noHalt` / `_car2_noHalt` | 进位态不停机（`qcar* ∉ {qacc,qrej}`） |
| `SeekPhaseSpec` | 展开相**第一半**的接缝（对 `shiftTM` 逐字：L204 已对 `expandTM` 真证，此处只作假设） |
| `ShiftPhaseSpec` | 展开相**第三段**的接缝：`∃ T ≤ transcribeCost \|hs\|`，移位相一步不差走到 `landed target` |
| `tr_shift_run` | **移位相运行等式**（由 `ShiftPhaseSpec` 兑现，步数 `≤ transcribeCost \|hs\|`） |
| `tr_expand_full` | **三段串接**：`\|hs\|+2+T` 步从 `⟨qex,…⟩` 到 `landed target`（`T ≤ transcribeCost \|hs\|`） |

## 诚实边界（本文件**不**声称移位相 δ 的语义正确）

`qcar0/1/2` 的 δ 只给出**骨架**（三相位循环 + 向左扫），**写格语义**（把符号摊成 4 格、把剩余右段右推 3）
才是缺的内容；而 NOTES_L206_SHIFT.md §4 给出论证：**该内容在本状态空间下不可实现**
（`stateCount k P ki ctrl = k*P + ki + ctrl` 与字母表 `altCount m B = m + 2 + B` 无关 ⇒
状态无法携带任何带符号 ⇒ 不能复制/搬运一个符号）。因此 `ShiftPhaseSpec` 是一个**显式 Prop 接缝**，
`tr_shift_run` / `tr_expand_full` 都以它为假设条件给出，不作无根据的断言。
-/

namespace PvsNP
namespace InterpBTranscribeShift

open PvsNP.InterpBSeg2
open PvsNP.InterpBMachineInit
open PvsNP.InterpBTranscribeRun
open PvsNP.InterpBTranscribeExpand
open PvsNP.InterpBTranscribe
open PvsNP.BlockSim (Blk4)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k m P ki ctrl B : ℕ}

/-! ## §1 移位相机（`expandTM` 的扩展）：进位链 δ

状态参数：

* `scanState p M` / `qrw0` / `qrw` / `qex` / `qseek` / `qfin`：与 `expandTM` 逐字相同；
* `qback`：移位相入口（头在右端哨兵空白上）⇒ 左移（空白）或转入进位链（符号）；
* `qcar0` / `qcar1` / `qcar2`：三相位进位链（向左扫时轮转，命中左端空白转 `qret`）；
* `qret`：回位态（骨架：不再移动，`else ⇒ stay`）；
* `qacc` / `qrej`：停机态（外部指定）。 -/

/-- **移位相机**。前六段与 `expandTM` 逐字相同；扩展段为 `qback` 起的进位链。

注意：`qcar*` 的 δ 只是**骨架**（相位循环 + 左行），其「写格」语义是本文件**不**兑现的内容，
见文件头与 NOTES §4。 -/
def shiftTM (p : Fin P) (M : OTM (Fin k) (Fin m)) (sep cnt : Fin B) (qc : Fin ctrl)
    (qrw0 qrw qex qseek qback qcar0 qcar1 qcar2 qret qfin qacc qrej : Q k P ki ctrl) :
    TM (Q k P ki ctrl) (G m B) where
  start := scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M
  accept := qacc
  reject := qrej
  blank := symEmbed (m := m) (B := B) M.toTM.blank
  inp := fun b => symEmbed (m := m) (B := B) (M.toTM.inp b)
  δ := fun q g =>
    if q = scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M then
      (if g = blankSym (B := B) M then (qrw0, g, Dir.stay) else (q, g, Dir.right))
    else if q = qrw0 then (qrw, g, Dir.left)
    else if q = qrw then
      (if g = blankSym (B := B) M then (qex, g, Dir.stay) else (qrw, g, Dir.left))
    else if q = qex then (qseek, g, Dir.right)
    else if q = qseek then
      (if g = blankSym (B := B) M then (qback, g, Dir.stay) else (qseek, g, Dir.right))
    else if q = qback then
      (if g = blankSym (B := B) M then (qback, g, Dir.left) else (qcar0, g, Dir.left))
    else if q = qcar0 then
      (if g = blankSym (B := B) M then (qret, g, Dir.right) else (qcar1, g, Dir.left))
    else if q = qcar1 then
      (if g = blankSym (B := B) M then (qret, g, Dir.right) else (qcar2, g, Dir.left))
    else if q = qcar2 then
      (if g = blankSym (B := B) M then (qret, g, Dir.right) else (qcar0, g, Dir.left))
    else if q = qfin then
      (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) qc, g, Dir.stay)
    else (q, g, Dir.stay)

/-! ## §2 单步语义（代表格） -/

section Steps

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B} {qc : Fin ctrl}
variable {qrw0 qrw qex qseek qback qcar0 qcar1 qcar2 qret qfin qacc qrej : Q k P ki ctrl}

local notation "S" => shiftTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qcar0 qcar1 qcar2 qret
  qfin qacc qrej

/-- `qback` 站在空白上 ⇒ 左移、留在 `qback`（左栈非空）。 -/
theorem shift_step_back_blank_cons
    (hq : qback ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qback ≠ qrw0) (hr : qback ≠ qrw) (hqe : qback ≠ qex) (hqs : qback ≠ qseek)
    (hA : qback ≠ qacc) (hR : qback ≠ qrej)
    (b : G m B) (L r : List (G m B)) :
    (S).step ⟨qback, b :: L, blankSym (B := B) M, r⟩ = ⟨qback, L, b, blankSym (B := B) M :: r⟩ := by
  have hnh : ¬ (S).halted ⟨qback, b :: L, blankSym (B := B) M, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (S).δ qback (blankSym (B := B) M) = (qback, blankSym (B := B) M, Dir.left) := by
    simp [shiftTM, hq, hq0, hr, hqe, hqs]
  rw [hδ]
  rfl

/-- `qback` 站在符号上 ⇒ 转入进位链 `qcar0`、左移（左栈非空）。 -/
theorem shift_step_back_sym_cons
    (hq : qback ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qback ≠ qrw0) (hr : qback ≠ qrw) (hqe : qback ≠ qex) (hqs : qback ≠ qseek)
    (hA : qback ≠ qacc) (hR : qback ≠ qrej)
    (a : G m B) (ha : a ≠ blankSym (B := B) M) (b : G m B) (L r : List (G m B)) :
    (S).step ⟨qback, b :: L, a, r⟩ = ⟨qcar0, L, b, a :: r⟩ := by
  have hnh : ¬ (S).halted ⟨qback, b :: L, a, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (S).δ qback a = (qcar0, a, Dir.left) := by
    simp [shiftTM, hq, hq0, hr, hqe, hqs, ha]
  rw [hδ]
  rfl

/-- `qcar0` 站在空白上（左端）⇒ 转 `qret`、右移回位。 -/
theorem shift_step_car0_blank_cons
    (hq : qcar0 ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qcar0 ≠ qrw0) (hr : qcar0 ≠ qrw) (hqe : qcar0 ≠ qex) (hqs : qcar0 ≠ qseek)
    (hqb : qcar0 ≠ qback) (hA : qcar0 ≠ qacc) (hR : qcar0 ≠ qrej)
    (b : G m B) (L : List (G m B)) :
    (S).step ⟨qcar0, b :: L, blankSym (B := B) M, []⟩
      = ⟨qret, blankSym (B := B) M :: b :: L, blankSym (B := B) M, []⟩ := by
  have hnh : ¬ (S).halted ⟨qcar0, b :: L, blankSym (B := B) M, []⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (S).δ qcar0 (blankSym (B := B) M) = (qret, blankSym (B := B) M, Dir.right) := by
    simp [shiftTM, hq, hq0, hr, hqe, hqs, hqb]
  rw [hδ]
  rfl

/-- `qcar0` 站在符号上 ⇒ 转 `qcar1`、左移。 -/
theorem shift_step_car0_sym_cons
    (hq : qcar0 ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qcar0 ≠ qrw0) (hr : qcar0 ≠ qrw) (hqe : qcar0 ≠ qex) (hqs : qcar0 ≠ qseek)
    (hqb : qcar0 ≠ qback) (hA : qcar0 ≠ qacc) (hR : qcar0 ≠ qrej)
    (a : G m B) (ha : a ≠ blankSym (B := B) M) (b : G m B) (L r : List (G m B)) :
    (S).step ⟨qcar0, b :: L, a, r⟩ = ⟨qcar1, L, b, a :: r⟩ := by
  have hnh : ¬ (S).halted ⟨qcar0, b :: L, a, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (S).δ qcar0 a = (qcar1, a, Dir.left) := by
    simp [shiftTM, hq, hq0, hr, hqe, hqs, hqb, ha]
  rw [hδ]
  rfl

/-- `qcar1` 站在符号上 ⇒ 转 `qcar2`、左移。 -/
theorem shift_step_car1_sym_cons
    (hq : qcar1 ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qcar1 ≠ qrw0) (hr : qcar1 ≠ qrw) (hqe : qcar1 ≠ qex) (hqs : qcar1 ≠ qseek)
    (hqb : qcar1 ≠ qback) (hc0 : qcar1 ≠ qcar0) (hA : qcar1 ≠ qacc) (hR : qcar1 ≠ qrej)
    (a : G m B) (ha : a ≠ blankSym (B := B) M) (b : G m B) (L r : List (G m B)) :
    (S).step ⟨qcar1, b :: L, a, r⟩ = ⟨qcar2, L, b, a :: r⟩ := by
  have hnh : ¬ (S).halted ⟨qcar1, b :: L, a, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (S).δ qcar1 a = (qcar2, a, Dir.left) := by
    simp [shiftTM, hq, hq0, hr, hqe, hqs, hqb, hc0, ha]
  rw [hδ]
  rfl

/-- `qcar2` 站在符号上 ⇒ 转回 `qcar0`、左移（相位循环）。 -/
theorem shift_step_car2_sym_cons
    (hq : qcar2 ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qcar2 ≠ qrw0) (hr : qcar2 ≠ qrw) (hqe : qcar2 ≠ qex) (hqs : qcar2 ≠ qseek)
    (hqb : qcar2 ≠ qback) (hc0 : qcar2 ≠ qcar0) (hc1 : qcar2 ≠ qcar1)
    (hA : qcar2 ≠ qacc) (hR : qcar2 ≠ qrej)
    (a : G m B) (ha : a ≠ blankSym (B := B) M) (b : G m B) (L r : List (G m B)) :
    (S).step ⟨qcar2, b :: L, a, r⟩ = ⟨qcar0, L, b, a :: r⟩ := by
  have hnh : ¬ (S).halted ⟨qcar2, b :: L, a, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (S).δ qcar2 a = (qcar0, a, Dir.left) := by
    simp [shiftTM, hq, hq0, hr, hqe, hqs, hqb, hc0, hc1, ha]
  rw [hδ]
  rfl

end Steps

/-! ## §3 进位态不停机（`qcar* ∉ {qacc,qrej}`） -/

section NoHalt

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B} {qc : Fin ctrl}
variable {qrw0 qrw qex qseek qback qcar0 qcar1 qcar2 qret qfin qacc qrej : Q k P ki ctrl}

local notation "S" => shiftTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qcar0 qcar1 qcar2 qret
  qfin qacc qrej

/-- 进位态 `qcar0` 不停机。 -/
theorem shift_car0_noHalt (hA : qcar0 ≠ qacc) (hR : qcar0 ≠ qrej)
    (L : List (G m B)) (a : G m B) (r : List (G m B)) :
    ¬ (S).halted ⟨qcar0, L, a, r⟩ := by
  rintro (h | h)
  · exact hA h
  · exact hR h

/-- 进位态 `qcar1` 不停机。 -/
theorem shift_car1_noHalt (hA : qcar1 ≠ qacc) (hR : qcar1 ≠ qrej)
    (L : List (G m B)) (a : G m B) (r : List (G m B)) :
    ¬ (S).halted ⟨qcar1, L, a, r⟩ := by
  rintro (h | h)
  · exact hA h
  · exact hR h

/-- 进位态 `qcar2` 不停机。 -/
theorem shift_car2_noHalt (hA : qcar2 ≠ qacc) (hR : qcar2 ≠ qrej)
    (L : List (G m B)) (a : G m B) (r : List (G m B)) :
    ¬ (S).halted ⟨qcar2, L, a, r⟩ := by
  rintro (h | h)
  · exact hA h
  · exact hR h

end NoHalt

/-! ## §4 落点形状 + 两个接缝 + 三段串接

「展开完成」配置的**形状**：左栈空、头在最左格、右带 = `target.tail`。 -/

section Spec

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B} {qc : Fin ctrl}
variable {qrw0 qrw qex qseek qback qcar0 qcar1 qcar2 qret qfin qacc qrej : Q k P ki ctrl}

local notation "S" => shiftTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qcar0 qcar1 qcar2 qret
  qfin qacc qrej

/-- 展开完成配置的字面形状：状态 `q`、左栈空、整带正序 = `target`（空则头在空白上）。 -/
def landed (q : Q k P ki ctrl) (b : G m B) (target : List (G m B)) : Cfg (Q k P ki ctrl) (G m B) :=
  match target with
  | [] => ⟨q, [], b, []⟩
  | a :: r => ⟨q, [], a, r⟩

/-- **接缝一（展开相第一半，L204 已对 `expandTM` 真证）**：对 `shiftTM` 的逐字说法，
`|hs|+2` 步从 `⟨qex,…⟩` 到右端哨兵。此处**只作假设**（`shiftTM` 与 `expandTM` 在
`scan/qrw0/qrw/qex/qseek` 上 δ 逐字相同，但跨机器搬运行等式不在本卡范围内）。 -/
def SeekPhaseSpec (hs : List (G m B)) : Prop :=
  (S).run (hs.length + 2) ⟨qex, [], blankSym (B := B) M, hs ++ [blankSym (B := B) M]⟩
    = ⟨qback, hs.reverse ++ [blankSym (B := B) M], blankSym (B := B) M, []⟩

/-- **接缝二（展开相第三段，移位相）**：存在 `T ≤ transcribeCost |hs|`，`shiftTM` 从右端哨兵
一步不差走到 `landed qfin blank target`。这是本卡**未兑现**的真内容（见 NOTES §4 的障碍论证）。 -/
def ShiftPhaseSpec (hs target : List (G m B)) : Prop :=
  ∃ T, T ≤ transcribeCost hs.length ∧
    (S).run T ⟨qback, hs.reverse ++ [blankSym (B := B) M], blankSym (B := B) M, []⟩
      = landed (B := B) qfin (blankSym (B := B) M) target

/-- **移位相运行等式**（由 `ShiftPhaseSpec` 兑现）：步数 `≤ transcribeCost |hs|`。 -/
theorem tr_shift_run {hs target : List (G m B)}
    (hspec : ShiftPhaseSpec (B := B) (p := p) (M := M) (sep := sep) (cnt := cnt) (qc := qc) (qrw0 := qrw0) (qrw := qrw) (qex := qex) (qseek := qseek) (qback := qback) (qcar0 := qcar0) (qcar1 := qcar1) (qcar2 := qcar2) (qret := qret) (qfin := qfin) (qacc := qacc) (qrej := qrej) (hs := hs) (target := target)) :
    ∃ T, T ≤ transcribeCost hs.length ∧
      (S).run T ⟨qback, hs.reverse ++ [blankSym (B := B) M], blankSym (B := B) M, []⟩
        = landed (B := B) qfin (blankSym (B := B) M) target :=
  hspec

/-- **展开相三段串接**：`SeekPhaseSpec` + `ShiftPhaseSpec` ⇒ 整段 `|hs|+2+T` 步从
`⟨qex,[],blank,hs++[blank]⟩` 落到 `landed target`，且 `T ≤ transcribeCost |hs|`。 -/
theorem tr_expand_full {hs target : List (G m B)}
    (hseek : SeekPhaseSpec (B := B) (p := p) (M := M) (sep := sep) (cnt := cnt) (qc := qc) (qrw0 := qrw0) (qrw := qrw) (qex := qex) (qseek := qseek) (qback := qback) (qcar0 := qcar0) (qcar1 := qcar1) (qcar2 := qcar2) (qret := qret) (qfin := qfin) (qacc := qacc) (qrej := qrej) (hs := hs))
    (hspec : ShiftPhaseSpec (B := B) (p := p) (M := M) (sep := sep) (cnt := cnt) (qc := qc) (qrw0 := qrw0) (qrw := qrw) (qex := qex) (qseek := qseek) (qback := qback) (qcar0 := qcar0) (qcar1 := qcar1) (qcar2 := qcar2) (qret := qret) (qfin := qfin) (qacc := qacc) (qrej := qrej) (hs := hs) (target := target)) :
    ∃ T, T ≤ transcribeCost hs.length ∧
      (S).run (hs.length + 2 + T)
          ⟨qex, [], blankSym (B := B) M, hs ++ [blankSym (B := B) M]⟩
        = landed (B := B) qfin (blankSym (B := B) M) target := by
  obtain ⟨T, hTle, hT⟩ := hspec
  refine ⟨T, hTle, ?_⟩
  rw [show hs.length + 2 + T = (hs.length + 2) + T from by omega, TM.run_add]
  rw [hseek, hT]

/-- 成本闭式（与 L200 口径一致）。 -/
theorem transcribeCost_eq (L : ℕ) : transcribeCost L = 4 * L * (4 * L + 4) := rfl

end Spec

end InterpBTranscribeShift
end PvsNP

#print axioms PvsNP.InterpBTranscribeShift.shift_step_back_blank_cons
#print axioms PvsNP.InterpBTranscribeShift.shift_step_back_sym_cons
#print axioms PvsNP.InterpBTranscribeShift.shift_step_car0_blank_cons
#print axioms PvsNP.InterpBTranscribeShift.shift_step_car0_sym_cons
#print axioms PvsNP.InterpBTranscribeShift.shift_step_car1_sym_cons
#print axioms PvsNP.InterpBTranscribeShift.shift_step_car2_sym_cons
#print axioms PvsNP.InterpBTranscribeShift.shift_car0_noHalt
#print axioms PvsNP.InterpBTranscribeShift.shift_car1_noHalt
#print axioms PvsNP.InterpBTranscribeShift.shift_car2_noHalt
#print axioms PvsNP.InterpBTranscribeShift.tr_shift_run
#print axioms PvsNP.InterpBTranscribeShift.tr_expand_full
