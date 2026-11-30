import PvsNP.MulVarStationWire
import PvsNP.MulVarErase
import PvsNP.MulVarHornerPoly
import PvsNP.Seq

/-!
# L193 · `mulVar` 总装：多项式机 ▸ 抹模板 ▸ `Station`

把 L186 的多项式求值机 `hornerPolyTM` 与 L183 的末轮抹模板机 `mvErase`
**串成一台**，并交三件东西：

| 定理 / 定义 | 内容 |
|---|---|
| `mulPolyTM` | 段复合器：`(blockSimFin M e dec).seq (blockSimFin N e dec)`（两端同一编码） |
| `mulPoly_station` | 段 `Station` + 段 `Station` ⇒ 复合机 `Station`（步数 `p n + 1 + q n`，出口不停机） |
| `mulPoly_run` | 复合机的**整条 `run` 等式**：`p n + 1 + q n` 步落到接受态，落带 = `Out n` 的空白加宽版 |
| `mulPolyPolyErase` | 具体实例：`hornerPolyTM cs b` ▸ `mvErase b`（`encBlk / decBlk`） |
| `meSteps_le_four` | 抹模板段步数 `2m+2b+4 ≤ 39 (m+1)² (b+1)²`（**四次**） |
| `mulPolySteps_le` | 总步数 = 两段之和，两段各自四次界（引 `mvSteps_le`，L179） |
| `mulPolySteps_cubic_false` | 总步数**没有**三次界（沿用 `cubic_bound_false` 的反例族） |

**为什么不写三次界**：`mvSteps` 本身已是四次（`mvSteps_le`），且
`PvsNP.MulVarStationWire.cubic_bound_false` 已证 `κ(a+1)(b+1)²` 型三次界为假命题。
本文件只把四次界**按段相加**，绝不写回三次。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace MulVarPolyAssemble

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.MulVarBlockFin
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape run_padded)
open PvsNP.SliceFamilyFront (Station pad_trans run_padded_safe)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 段复合器 `mulPolyTM` -/

/-- **段复合器**：先跑前段（块编码机 `blockSimFin M e dec`），接受后把同一条带子
交给后段（块编码机 `blockSimFin N e dec`）。两端共用**同一编码** `e / dec`，
因此交接带形状一致（这是 `mulVar` 路线里「多项式机 ▸ 抹模板」的接线点）。 -/
def mulPolyTM {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Γ]
    (M : TM Q₁ Γ) (N : TM Q₂ Γ) (e : Γ → Blk4) (dec : Blk4 → Γ) :
    TM (BState Q₁ Γ ⊕ BState Q₂ Γ) (Option Bool) :=
  (blockSimFin M e dec).seq (blockSimFin N e dec)

/-- 复合机的起始态 = 前段起始态（`Sum.inl` 半边）。 -/
@[simp] theorem mulPolyTM_start {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    [DecidableEq Γ] (M : TM Q₁ Γ) (N : TM Q₂ Γ) (e : Γ → Blk4) (dec : Blk4 → Γ) :
    (mulPolyTM M N e dec).start = Sum.inl (blockSimFin M e dec).start := rfl

/-- 复合机的接受态 = 后段接受态（`Sum.inr` 半边）⇒ 前段任何状态都撞不上它。 -/
@[simp] theorem mulPolyTM_accept {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    [DecidableEq Γ] (M : TM Q₁ Γ) (N : TM Q₂ Γ) (e : Γ → Blk4) (dec : Blk4 → Γ) :
    (mulPolyTM M N e dec).accept = Sum.inr (blockSimFin N e dec).accept := rfl

/-- 复合机的空白 = `none`（两段都是 `blockSimFin`，空白都是 `none`）。 -/
@[simp] theorem mulPolyTM_blank {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    [DecidableEq Γ] (M : TM Q₁ Γ) (N : TM Q₂ Γ) (e : Γ → Blk4) (dec : Blk4 → Γ) :
    (mulPolyTM M N e dec).blank = none := rfl

/-! ## 2. 具体实例：多项式机 ▸ 抹模板 -/

/-- **`mulVar` 总装机**：`hornerPolyTM cs b`（多项式求值）▸ `mvErase b`（末轮抹模板），
两端用 `BlankNorm.Enc10` 的 `encBlk / decBlk` 抬上块编码带。 -/
def mulPolyPolyErase (cs : List ℕ) (b : ℕ) :
    TM (BState PvsNP.MulVarHornerTM.HSt PvsNP.HeadTM3.ΓH ⊕
        BState ℕ PvsNP.HeadTM3.ΓH) (Option Bool) :=
  mulPolyTM (PvsNP.MulVarHornerPoly.hornerPolyTM cs b) (PvsNP.MulVarErase.mvErase b)
    PvsNP.BlankNorm.Enc10.encBlk PvsNP.BlankNorm.Enc10.decBlk

/-! ## 3. 段 `Station` ⇒ 复合 `Station` -/

section Assemble

variable {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
  {M : TM Q₁ (Option Bool)} {N : TM Q₂ (Option Bool)}
  {In Mid Out : ℕ → Triple} {p q : ℕ → ℕ}

/-- **总装（契约层）**：前段 `Station` + 后段 `Station` ⇒ 复合机 `Station`。
步数 `p n + 1 + q n`；**交接后复合机不停机**（`Station.comp` 内部证的正是这件事：
前段状态在 `Sum.inl`、停机态在 `Sum.inr`，构造子不同 ⇒ 前段永远撞不上）。 -/
theorem mulPoly_station (hM : Station M In Mid p) (hN : Station N Mid Out q) :
    Station (M.seq N) In Out (fun n => p n + 1 + q n) :=
  PvsNP.MulVarStationWire.mulVar_comp_station hM hN

/-- **总装（块编码层）**：两段块编码机的 `Station` ⇒ 复合机 `mulPolyTM M N e dec` 的 `Station`。 -/
theorem mulPoly_station_block {Γ : Type} [DecidableEq Γ]
    {M : TM Q₁ Γ} {N : TM Q₂ Γ} (e : Γ → Blk4) (dec : Blk4 → Γ)
    {In Mid Out : ℕ → Triple} {p q : ℕ → ℕ}
    (hM : Station (blockSimFin M e dec) In Mid p)
    (hN : Station (blockSimFin N e dec) Mid Out q) :
    Station (mulPolyTM M N e dec) In Out (fun n => p n + 1 + q n) :=
  PvsNP.MulVarStationWire.mulVar_comp_station hM hN

/-- **整条 `run` 等式**：前段跑 `p n` 步落到 `Mid n`，后段从交接带跑 `q n` 步落到 `Out n`，
则复合机跑 `p n + 1 + q n` 步落到**接受态**，落带是 `Out n` 的空白加宽版。

证明走 `TM.seq_run_accept_from'`：前段 `Station.safe` 给「沿途不停机」，
后段经 `run_padded`（交接带只差远端空白）搬到理想入口再用 `Station.safe`，
落地后用 `pad_trans` 把 `Out n` 的 `PaddedTape` 传过去。 -/
theorem mulPoly_run (hM : Station M In Mid p) (hN : Station N Mid Out q) (n : ℕ) :
    ∃ L : List (Option Bool), ∃ a : Option Bool, ∃ R : List (Option Bool),
      (M.seq N).run (p n + 1 + q n) (ofTap (M.seq N).start (In n))
        = ⟨(M.seq N).accept, L, a, R⟩ ∧ PaddedTape (Out n) ⟨L, a, R⟩ := by
  obtain ⟨L₁, a₁, R₁, hMrun, hpad⟩ := hM.exit n
  obtain ⟨L₂, a₂, R₂, hNrun, hpadOut⟩ := hN.exit n
  have hbl : M.blank = N.blank := by rw [hM.blank_none, hN.blank_none]
  have hNsafe := PvsNP.SliceFamilyFront.comp_N_safe hM hN n
  rw [hMrun] at hNsafe
  have hseq := TM.seq_run_accept_from' (M := M) (N := N) hbl
    (ofTap M.start (In n)) ⟨M.accept, L₁, a₁, R₁⟩ hMrun
    (fun i hi => hM.safe n i hi) rfl (q n) hNsafe
  obtain ⟨hpadt, hstate⟩ := run_padded N hN.blank_none (q n) N.start hpad
  refine ⟨(N.run (q n) ⟨N.start, L₁, a₁, R₁⟩).left,
    (N.run (q n) ⟨N.start, L₁, a₁, R₁⟩).head,
    (N.run (q n) ⟨N.start, L₁, a₁, R₁⟩).right, ?_, ?_⟩
  · rw [show ofTap (M.seq N).start (In n)
        = ⟨Sum.inl (ofTap M.start (In n)).state, (ofTap M.start (In n)).left,
           (ofTap M.start (In n)).head, (ofTap M.start (In n)).right⟩ from rfl, hseq]
    have hst : (N.run (q n) ⟨N.start, L₁, a₁, R₁⟩).state = N.accept := by
      have h := hstate
      rw [hNrun] at h
      simpa [ofTap] using h.symm
    rw [hst]
    rfl
  · have hp2 : PaddedTape ⟨L₂, a₂, R₂⟩ (tap (N.run (q n) ⟨N.start, L₁, a₁, R₁⟩)) := by
      have h1 := hpadt
      rw [hNrun] at h1
      simpa [ofTap, tap] using h1
    exact pad_trans hpadOut hp2

end Assemble

/-! ## 4. 步数：两段各自四次界，合成总步数 -/

/-- **抹模板段步数 ≤ 四次界**：`2m+2b+4 ≤ 39 (m+1)² (b+1)²`。
（同一常数 `39` 与 `mvSteps_le` 对齐，方便总账时直接相加。） -/
theorem meSteps_le_four (m b : ℕ) :
    PvsNP.MulVarErase.mvEraseSteps m b ≤ 39 * (m + 1) ^ 2 * (b + 1) ^ 2 := by
  have hstep : PvsNP.MulVarErase.mvEraseSteps m b = 2 * m + 2 * b + 4 := rfl
  rw [hstep]
  have hm1 : 1 ≤ m + 1 := by omega
  have hb1 : 1 ≤ b + 1 := by omega
  have hP : 1 ≤ (m + 1) * (b + 1) := Nat.mul_pos (by omega) (by omega)
  have hlin : 2 * m + 2 * b + 4 ≤ 4 * ((m + 1) * (b + 1)) := by nlinarith
  have hA : (4 : ℕ) ≤ 39 * ((m + 1) * (b + 1)) := by nlinarith
  have hmul := Nat.mul_le_mul_right ((m + 1) * (b + 1)) hA
  have hfin : 4 * ((m + 1) * (b + 1)) ≤ 39 * (m + 1) ^ 2 * (b + 1) ^ 2 := by
    have h : (39 * ((m + 1) * (b + 1))) * ((m + 1) * (b + 1))
        = 39 * (m + 1) ^ 2 * (b + 1) ^ 2 := by ring
    rw [← h]
    exact hmul
  omega

/-- **总步数四次界**：复合机步数 = 后段（抹模板）`2m+2b+4` + 1 + 前段（多项式）`mvSteps a b`，
两段各自四次 ⇒ 总账 `39 (m+1)²(b+1)² + 1 + 39 (a+1)²(b+1)²`。
（前段的四次界直接引 L179 `mvSteps_le`。） -/
theorem mulPolySteps_le (a b m : ℕ) :
    PvsNP.MulVarErase.mvEraseSteps m b + 1 + PvsNP.MulVarStationWire.mvSteps a b
      ≤ 39 * (m + 1) ^ 2 * (b + 1) ^ 2 + 1
        + 39 * (a + 1) ^ 2 * (b + 1) ^ 2 := by
  have h1 := PvsNP.MulVarStationWire.mvSteps_le a b
  have h2 := meSteps_le_four m b
  linarith

/-- **总步数没有三次界**（沿用 L179 的反例族）：不存在 `κ` 使
「多项式段 + 1 ≥ mvSteps」能被 `κ (a+1)(b+1)²` 压住。故任何含 `mvSteps` 和项的总账
都**不能**写成三次界——这正是本文件只交四次界的原因。 -/
theorem mulPolySteps_cubic_false :
    ¬ ∃ κ : ℕ, ∀ a b : ℕ,
        PvsNP.MulVarStationWire.mvSteps a b + 1 ≤ κ * (a + 1) * (b + 1) ^ 2 := by
  rintro ⟨κ, hκ⟩
  refine PvsNP.MulVarStationWire.cubic_bound_false ⟨κ, fun a b => ?_⟩
  have h := hκ a b
  omega

/-! ## 5. 摘要 -/

/-- 常数自检：`mvEraseSteps 0 0 = 4`（干净起步的最短抹模板轮）。 -/
theorem meSteps_zero_zero : PvsNP.MulVarErase.mvEraseSteps 0 0 = 4 := rfl

end MulVarPolyAssemble
end PvsNP

#print axioms PvsNP.MulVarPolyAssemble.mulPoly_run
#print axioms PvsNP.MulVarPolyAssemble.mulPoly_station
#print axioms PvsNP.MulVarPolyAssemble.meSteps_le_four
#print axioms PvsNP.MulVarPolyAssemble.mulPolySteps_le
#print axioms PvsNP.MulVarPolyAssemble.mulPolySteps_cubic_false
