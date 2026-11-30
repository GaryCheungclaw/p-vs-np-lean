import PvsNP.MulVarPolyAssemble
import PvsNP.MulVarBlankNorm

/-!
# L195 · `mulPolyPolyErase` 段内语义义务：填到什么程度、以及**卡在哪**

## 背景

L193（`MulVarPolyAssemble`）交了复合器 `mulPolyTM` 与通用复合定理
`mulPoly_station` / `mulPoly_run`，但把两段各自的 `Station` 前提留着没填：

    前段：Station (blockSimFin (hornerPolyTM cs b) encBlk decBlk) In Mid p
    后段：Station (blockSimFin (mvErase b)      encBlk decBlk) Mid Out q

本文件对**具体实例** `mulPolyPolyErase cs b`（= 多项式机 ▸ 抹模板机）逐条检查
`Station` 的三段义务（`hhalt` / `hland` / `hout`，外加 `blockSimFin_station`
还要的 `hacc` 与 `hstart`），结论是：

| 义务 | 前段（`hornerPolyTM`） | 后段（`mvErase`） |
|---|---|---|
| `hhalt`（段内不停机） | 未证（见 §5 的明确 Prop） | ✅ **证了最强版**：任意步数都永不停机（§2） |
| `hland`（落带） | 本应走 `blockSim_run_full`（要 `hhalt`） | 被 `hacc` 卡死，见下 |
| `hout`（出口带形） | 可取 `Out := tap (bz …)`（`paddedTape_refl`） | 同上 |
| `hacc`（落点 = `M.accept`） | ✅（`hornerPoly_run` 落在 `HSt.running 0 (Sum.inr 0)` = accept） | ❌ **假**！ |

## 核心发现（后段不可填）

`mvErase b`：`start = 0`、`accept = 5+b`、`reject = 6+b`，而 `meδ` 的输出状态
**永不为** `5+b` / `6+b`（`meδ_fst_ne_accept` / `meδ_fst_ne_reject`，L183 已证）。
所以从状态 `0` 出发，「`state = M.accept`」**永远不成立**（§1）。

于是 `blockSimFin (mvErase b) encBlk decBlk` 的相位 `Ph` **永远到不了** `Ph.halt`
（`accept = ⟨M.start, Ph.halt, …⟩`，而唯一通往 `Ph.halt` 的分支
`if st.ph = Ph.r0 ∧ st.q = M.accept` 要求 `st.q = 5+b`，被不变量排除，§3）。

因此：

* `blockSimFin (mvErase b) …` **永不停机**（§4，这就是后段的 `hhalt`，最强形态）；
* 但同一件事让 `hacc` 为假 ⇒ **后段不存在任何 `Station`**（§4）。

这解释了 L193 为什么把 `hhalt/hland/hout` 留着没做：**不是漏做，是后段装不上**。
`mulPoly_run` 要的 `hN : Station (blockSimFin (mvErase b) …) Mid Out q` 是**假命题**。

修法（下一层要做的）：给 `mvErase` 换一个「受理号」，即在新文件里定义
`mvEraseAcc b`（`δ` 一字不改，只把 `accept := 4+b`——这正是 L183 已证的出口状态），
再补「部分步不停机」（`k < mvEraseSteps m b` 时状态 `≠ 4+b`）就能过 `Station`。
§5 末尾把这条路写成明确 Prop，不含 `sorry`。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；
不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarPolySeam

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.HeadTM3
open PvsNP.MulVarErase
open PvsNP.MulVarBlockFin
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape paddedTape_refl)
open PvsNP.SliceFamilyFront (Station)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 0. 一条小工具：`move` 不改状态 -/

/-- `M.move` 只动带子，状态原样返回。 -/
theorem move_state {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) : (M.move s l a r d).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-! ## 1. `mvErase` 从 `0` 出发永不受理 / 永不拒绝 -/

/-- **`mvErase` 的状态不变量**：任意格局只要状态 ∉ `{5+b, 6+b}`，跑任意步后仍 ∉。
（`δ` 的输出状态永不为这两个数；停机格局 `step = id`，状态不变。） -/
theorem mvErase_inv (b : ℕ) : ∀ (k : ℕ) (c : Cfg ℕ ΓH),
    c.state ≠ 5 + b → c.state ≠ 6 + b →
    ((mvErase b).run k c).state ≠ 5 + b ∧ ((mvErase b).run k c).state ≠ 6 + b := by
  intro k
  induction k with
  | zero => intro c h1 h2; exact ⟨h1, h2⟩
  | succ k ih =>
    intro c h1 h2
    show ((mvErase b).run k ((mvErase b).step c)).state ≠ 5 + b ∧
      ((mvErase b).run k ((mvErase b).step c)).state ≠ 6 + b
    by_cases hh : (mvErase b).halted c
    · have hstep : (mvErase b).step c = c := by rw [TM.step, if_pos hh]
      rw [hstep]; exact ih c h1 h2
    · have hst : ((mvErase b).step c).state ≠ 5 + b := by
        unfold TM.step
        rw [if_neg hh]
        show ((mvErase b).move ((mvErase b).δ c.state c.head).1 c.left
          ((mvErase b).δ c.state c.head).2.1 c.right
          ((mvErase b).δ c.state c.head).2.2).state ≠ 5 + b
        rw [move_state]
        exact meδ_fst_ne_accept b c.state c.head
      have hst2 : ((mvErase b).step c).state ≠ 6 + b := by
        unfold TM.step
        rw [if_neg hh]
        show ((mvErase b).move ((mvErase b).δ c.state c.head).1 c.left
          ((mvErase b).δ c.state c.head).2.1 c.right
          ((mvErase b).δ c.state c.head).2.2).state ≠ 6 + b
        rw [move_state]
        exact meδ_fst_ne_reject b c.state c.head
      exact ih _ hst hst2

/-- **`mvErase` 永不受理**：从状态 `0` 出发，任意步数后状态 ≠ `accept = 5+b`。 -/
theorem mvErase_state_ne_accept (b : ℕ) (k : ℕ) (c : Cfg ℕ ΓH) (hc : c.state = 0) :
    ((mvErase b).run k c).state ≠ 5 + b := by
  have h1 : c.state ≠ 5 + b := by omega
  have h2 : c.state ≠ 6 + b := by omega
  exact (mvErase_inv b k c h1 h2).1

/-- **`mvErase` 永不拒绝**：从状态 `0` 出发，任意步数后状态 ≠ `reject = 6+b`。 -/
theorem mvErase_state_ne_reject (b : ℕ) (k : ℕ) (c : Cfg ℕ ΓH) (hc : c.state = 0) :
    ((mvErase b).run k c).state ≠ 6 + b := by
  have h1 : c.state ≠ 5 + b := by omega
  have h2 : c.state ≠ 6 + b := by omega
  exact (mvErase_inv b k c h1 h2).2

/-- **后段的 `hhalt`（最强版）**：`mvErase` 从状态 `0` 出发，**任意步数**都不停机。 -/
theorem mvErase_never_halted (b : ℕ) (k : ℕ) (c : Cfg ℕ ΓH) (hc : c.state = 0) :
    ¬ (mvErase b).halted ((mvErase b).run k c) := by
  rintro (h | h)
  · exact mvErase_state_ne_accept b k c hc h
  · exact mvErase_state_ne_reject b k c hc h

/-! ## 2. `blockSimFin` 的不变量：相位永不到 `Ph.halt` -/

section Blk

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
  (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)

/-- `blockSimFin` 的停机态相位是 `Ph.halt`（`accept = reject`）。 -/
theorem blockSimFin_accept_ph : (blockSimFin M e dec).accept.ph = Ph.halt := rfl

/-- **单步不变量**：若格局相位 ≠ `halt`、状态 `q ≠ M.accept`，则一步之后两者仍成立。 -/
theorem blk_step_inv (hδ : ∀ q a, (M.δ q a).1 ≠ M.accept)
    (c : Cfg (BState Q Γ) (Option Bool))
    (hph : c.state.ph ≠ Ph.halt) (hq : c.state.q ≠ M.accept) :
    ((blockSimFin M e dec).step c).state.ph ≠ Ph.halt ∧
      ((blockSimFin M e dec).step c).state.q ≠ M.accept := by
  obtain ⟨⟨q, ph, a, d, c0, c1, c2⟩, l, hd, r⟩ := c
  have hph' : ph ≠ Ph.halt := hph
  have hq' : q ≠ M.accept := hq
  have hnh : ¬ (blockSimFin M e dec).halted ⟨⟨q, ph, a, d, c0, c1, c2⟩, l, hd, r⟩ := by
    intro h
    have hph2 : (⟨q, ph, a, d, c0, c1, c2⟩ : BState Q Γ).ph = Ph.halt := by
      rcases h with h | h
      · exact congrArg BState.ph h
      · exact congrArg BState.ph h
    exact hph' hph2
  have htrig : ¬ (ph = Ph.r0 ∧ q = M.accept) := fun ⟨_, hqq⟩ => hq' hqq
  have hδeq : (blockSimFin M e dec).δ ⟨q, ph, a, d, c0, c1, c2⟩ hd
      = (blockSim M e dec).δ ⟨q, ph, a, d, c0, c1, c2⟩ hd := by
    show (if ph = Ph.r0 ∧ q = M.accept then
            ((blockSim M e dec).accept, hd, Dir.stay)
          else (blockSim M e dec).δ ⟨q, ph, a, d, c0, c1, c2⟩ hd) = _
    rw [if_neg htrig]
  unfold TM.step
  rw [if_neg hnh]
  simp only [move_state, hδeq]
  cases ph with
  | r0 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | r1 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | r2 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | rw =>
    refine ⟨by simp only [blockSim]; decide, ?_⟩
    simp only [blockSim]
    exact hδ q (dec ⟨c0, c1, c2, hd⟩)
  | w2 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | w1 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | w0 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | m0 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | m1 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | m2 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | m3 => refine ⟨by simp only [blockSim]; decide, hq'⟩
  | halt => exact absurd rfl hph'

/-- **不变量（任意步数）**：相位 ≠ `halt`、`q ≠ M.accept` 沿整条轨道保持。 -/
theorem blk_inv (hδ : ∀ q a, (M.δ q a).1 ≠ M.accept) :
    ∀ (k : ℕ) (c : Cfg (BState Q Γ) (Option Bool)),
    c.state.ph ≠ Ph.halt → c.state.q ≠ M.accept →
    (((blockSimFin M e dec).run k c).state.ph ≠ Ph.halt ∧
      ((blockSimFin M e dec).run k c).state.q ≠ M.accept) := by
  intro k
  induction k with
  | zero => intro c h1 h2; exact ⟨h1, h2⟩
  | succ k ih =>
    intro c h1 h2
    show (((blockSimFin M e dec).run k ((blockSimFin M e dec).step c)).state.ph ≠ Ph.halt ∧
      ((blockSimFin M e dec).run k ((blockSimFin M e dec).step c)).state.q ≠ M.accept)
    obtain ⟨h1', h2'⟩ := blk_step_inv M e dec hδ c h1 h2
    exact ih _ h1' h2'

/-- **`blockSimFin` 永不停机**（相位永不到 `Ph.halt` ⇒ 撞不上 `accept`/`reject`）。 -/
theorem blk_never_halted (hδ : ∀ q a, (M.δ q a).1 ≠ M.accept)
    (c : Cfg (BState Q Γ) (Option Bool))
    (hph : c.state.ph ≠ Ph.halt) (hq : c.state.q ≠ M.accept) :
    ∀ k, ¬ (blockSimFin M e dec).halted ((blockSimFin M e dec).run k c) := by
  intro k h
  have hinv := (blk_inv M e dec hδ k c hph hq).1
  rcases h with h | h
  · exact hinv (by rw [h]; rfl)
  · exact hinv (by rw [h]; rfl)

end Blk

/-! ## 3. 抹模板段：块机永不停机（后段 `hhalt` 的块编码形态） -/

/-- 抹模板块机的初始相位 = `r0`。 -/
theorem mvErase_blockSimFin_start_ph (b : ℕ) :
    (blockSimFin (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk).start.ph
      = Ph.r0 := rfl

/-- **抹模板段（块编码）永不停机**——任意步数。 -/
theorem mvErase_blk_never_halted (b : ℕ) (c : Cfg (BState ℕ ΓH) (Option Bool))
    (hph : c.state.ph ≠ Ph.halt) (hq : c.state.q ≠ (mvErase b).accept) :
    ∀ k, ¬ (blockSimFin (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk).halted
      ((blockSimFin (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk).run k c) :=
  fun k => blk_never_halted (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk
    (fun q a => meδ_fst_ne_accept b q a) c hph hq k

/-! ## 4. 于是后段的 `hacc` 为假 ⇒ 后段不存在 `Station` -/

/-- **后段 `Station` 不可能存在**：`blockSimFin (mvErase b)` 永不停机，
而 `Station.exit` 要求第 `p 0` 步落在 `accept`（停机态）。直接矛盾。 -/
theorem mvErase_blockSimFin_no_station (b : ℕ)
    (Mid Out : ℕ → Triple) (p : ℕ → ℕ) :
    ¬ Station (blockSimFin (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk)
        Mid Out p := by
  intro h
  obtain ⟨L, a, R, hrun, _⟩ := h.exit 0
  have hnh := mvErase_blk_never_halted b
    (ofTap (blockSimFin (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk).start (Mid 0))
    (by
      show (blockSimFin (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk).start.ph
        ≠ Ph.halt
      rw [mvErase_blockSimFin_start_ph b]; decide)
    (by
      show (blockSimFin (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk).start.q
        ≠ (mvErase b).accept
      show (0 : ℕ) ≠ 5 + b
      omega)
    (p 0)
  exact hnh (by rw [hrun]; exact Or.inl rfl)

/-- **推论：`mulPolyPolyErase` 的后段义务填不上。** -/
theorem mulPolyPolyErase_back_station_absent (b : ℕ) :
    ¬ ∃ (Mid Out : ℕ → Triple) (q : ℕ → ℕ),
        Station (blockSimFin (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk)
          Mid Out q := by
  rintro ⟨Mid, Out, q, h⟩
  exact mvErase_blockSimFin_no_station b Mid Out q h

/-! ## 5. 前段（`hornerPolyTM`）：`hacc` ✓，`hhalt` 留成更小的明确 Prop -/

/-- 前段 `hacc` 成立：`hornerPoly_run`（L186）的落点正是 `accept`
（`HSt.running 0 (Sum.inr 0)`，与 `hornerPolyTM` 的 `accept` 定义相同）。 -/
theorem hornerPoly_lands_accept (c : ℕ) (cs' : List ℕ) (b a : ℕ) (L : List ΓH) :
    ((PvsNP.MulVarHornerPoly.hornerPolyTM (c :: cs') b).run
        (PvsNP.MulVarHornerPoly.runLenR (c :: cs') b (c :: cs').length a)
        (PvsNP.MulVarRound.cfS
          (PvsNP.MulVarHornerTM.HSt.running (c :: cs').length
            PvsNP.MulVarHornerTM.mulEntry) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state
      = (PvsNP.MulVarHornerPoly.hornerPolyTM (c :: cs') b).accept := by
  rw [PvsNP.MulVarHornerPoly.hornerPoly_run c cs' b a L]
  exact PvsNP.MulVarRound.cfS_state' _ _ _

/-- **前段 `hhalt`（唯一剩下的缺口，写成明确 Prop）**：
`hornerPolyTM (c::cs') b` 在整段 `runLenR … a` 步里**不停机**。
它在 L186 `hornerPoly_run` 的归纳过程中被逐相用过（`not_halted_pair`），
但**没有**被抽成一条独立引理——本文件按规矩不硬凑，留作下一层的目标。 -/
def HornerPolyNoHaltPending (c : ℕ) (cs' : List ℕ) (b : ℕ) : Prop :=
  ∀ (a : ℕ) (L : List ΓH) (k : ℕ),
    k < PvsNP.MulVarHornerPoly.runLenR (c :: cs') b (c :: cs').length a →
    ¬ (PvsNP.MulVarHornerPoly.hornerPolyTM (c :: cs') b).halted
        ((PvsNP.MulVarHornerPoly.hornerPolyTM (c :: cs') b).run k
          (PvsNP.MulVarRound.cfS
            (PvsNP.MulVarHornerTM.HSt.running (c :: cs').length
              PvsNP.MulVarHornerTM.mulEntry) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))))

/-- **后段的修法（写成明确 Prop）**：给 `mvErase` 把受理号放到出口状态 `4+b`，
`δ` 不动。若该 Prop 成立，后段的 `Station` 才有希望。 -/
def EraseStationFixPending (b : ℕ) : Prop :=
  ∃ (q : ℕ → ℕ), ∀ (m : ℕ) (k : ℕ),
    k < mvEraseSteps m b →
    ((mvErase b).run k
      (cfH 0 (hz :: []) (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state
      ≠ 4 + b

/-- **两段补齐后的复合 `Station` 接口（无残留显式参数版）**：
只需两条 `Station`，L193 的 `mulPoly_station_block` 直接落到具体实例上。 -/
theorem mulPolyPolyErase_station_of_segments (c : ℕ) (cs' : List ℕ) (b : ℕ)
    {In Mid Out : ℕ → Triple} {p q : ℕ → ℕ}
    (hFront : Station
      (blockSimFin (PvsNP.MulVarHornerPoly.hornerPolyTM (c :: cs') b)
        BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk) In Mid p)
    (hBack : Station
      (blockSimFin (mvErase b) BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk) Mid Out q) :
    Station (PvsNP.MulVarPolyAssemble.mulPolyPolyErase (c :: cs') b) In Out
      (fun n => p n + 1 + q n) :=
  PvsNP.MulVarPolyAssemble.mulPoly_station_block
    BlankNorm.Enc10.encBlk BlankNorm.Enc10.decBlk hFront hBack

end MulVarPolySeam
end PvsNP

#print axioms PvsNP.MulVarPolySeam.mvErase_state_ne_accept
#print axioms PvsNP.MulVarPolySeam.mvErase_never_halted
#print axioms PvsNP.MulVarPolySeam.blk_never_halted
#print axioms PvsNP.MulVarPolySeam.mvErase_blockSimFin_no_station
#print axioms PvsNP.MulVarPolySeam.mulPolyPolyErase_back_station_absent
#print axioms PvsNP.MulVarPolySeam.hornerPoly_lands_accept
#print axioms PvsNP.MulVarPolySeam.mulPolyPolyErase_station_of_segments
