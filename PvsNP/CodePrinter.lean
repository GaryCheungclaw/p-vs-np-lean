import PvsNP.CodeEmit
import PvsNP.CountedChain

/-!
# `codeOracle` 路线 · 第三块：打印机（`PSPACE ⊆ P^codeOracle2`）

把 §3 的常数尾发射器接到八段查询链后面：

    queryChainOTM (s.d+1)   ──►   codeEmitOTM (codeTail s)

链停在询问态时缓冲 = `unary |x| ++ x ++ unary S`（`S = blkL.length ≥ |x|^(s.d+1)`），
发射器续上 `codeTail s` —— 正好是 `codeQuery s x S`。空输入（`x = []`）走守卫态：
链要求非空块，所以空串直接按 `acceptsInSpace s.M [] (0^d + d)` 的真值落接受/拒绝
（这个值只依赖 `s`，是常数）。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

namespace PvsNP

open Polynomial

/-! ## 5. 复合机（链 + 常数尾） -/

/-- 复合机的状态：`QsC d ⊕ Fin (|tail|+3)`。 -/
abbrev QI (s : SpaceDecider) : Type :=
  QsC (s.d + 1) ⊕ Fin ((codeTail s).length + 3)

/-- 守卫后整台机的状态：`PUnit ⊕ QI`。 -/
abbrev QP (s : SpaceDecider) : Type :=
  PUnit ⊕ QI s

instance (s : SpaceDecider) : DecidableEq (QI s) := by
  unfold QI QsC QsB QsA QsSQ; infer_instance
instance (s : SpaceDecider) : DecidableEq (QP s) := by
  unfold QP QI QsC QsB QsA QsSQ; infer_instance
instance (s : SpaceDecider) : Fintype (QI s) := by
  unfold QI QsC QsB QsA QsSQ; infer_instance
instance (s : SpaceDecider) : Fintype (QP s) := by
  unfold QP QI QsC QsB QsA QsSQ; infer_instance

/-- 链 ▸ 常数尾。`ask` 取后一半的 `ask`（`oseq` 的口径）。 -/
def codePrinterInner (s : SpaceDecider) : OTM (QI s) Γ₅ :=
  { OTM.oseq (queryChainOTM (s.d + 1)) (codeEmitOTM (codeTail s)) with
    inp := fun b => if b then c1 else cX }

/-- **打印机**：守卫态（空输入直接判定）▸ 上面的复合机。 -/
def codePrinterOTM (s : SpaceDecider) : OTM (QP s) Γ₅ where
  start := Sum.inl ⟨⟩
  accept := Sum.inr (codePrinterInner s).accept
  reject := Sum.inr (codePrinterInner s).reject
  blank := 0
  inp := fun b => if b then c1 else cX
  ask := Sum.inr (codePrinterInner s).ask
  yes := Sum.inr (codePrinterInner s).yes
  no := Sum.inr (codePrinterInner s).no
  wr := fun q g =>
    match q with
    | Sum.inl _ => none
    | Sum.inr q' => (codePrinterInner s).wr q' g
  δ := fun q g =>
    match q with
    | Sum.inl _ =>
      if g = (0 : Γ₅) then
        (Sum.inr (if acceptsInSpace s.M [] (0 ^ s.d + s.d)
          then (codePrinterInner s).accept else (codePrinterInner s).reject), g, Dir.stay)
      else (Sum.inr (codePrinterInner s).start, g, Dir.stay)
    | Sum.inr q' =>
      let t := (codePrinterInner s).δ q' g
      (Sum.inr t.1, t.2.1, t.2.2)

/-- 把 `QI` 的配置抬进 `QP`。 -/
def cfgInr {s : SpaceDecider} (c : OCfg (QI s) Γ₅) : OCfg (QP s) Γ₅ :=
  ⟨⟨Sum.inr c.cfg.state, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf⟩

/-- 配置的「状态半边」：`Cfg` 版 `cfgInr`。 -/
def cfgInrCfg {s : SpaceDecider} (c : Cfg (QI s) Γ₅) : Cfg (QP s) Γ₅ :=
  ⟨Sum.inr c.state, c.left, c.head, c.right⟩

theorem cfgInr_mk {s : SpaceDecider} (c : Cfg (QI s) Γ₅) (buf : List Bool) :
    cfgInr (⟨c, buf⟩ : OCfg (QI s) Γ₅) = ⟨cfgInrCfg c, buf⟩ := rfl

/-- 带子动作与状态嵌入可交换（两台机的空白符都是 `0`）。 -/
theorem move_inr (s : SpaceDecider) (q : QI s) (l : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (d : Dir) :
    (codePrinterOTM s).toTM.move (Sum.inr q) l a r d
      = cfgInrCfg ((codePrinterInner s).toTM.move q l a r d) := by
  cases d <;>
    (first
      | rfl
      | (cases l <;> cases r <;> rfl)
      | (simp only [TM.move, codePrinterInner, codePrinterOTM, OTM.oseq]))

/-- 停机态一致性（`Sum.inr` 半边）。 -/
theorem codePrinter_halted_inr (s : SpaceDecider) (c : Cfg (QI s) Γ₅) :
    (codePrinterOTM s).halted (cfgInrCfg c) ↔ (codePrinterInner s).halted c := by
  constructor
  · rintro (h | h)
    · exact Or.inl (Sum.inr_injective h)
    · exact Or.inr (Sum.inr_injective h)
  · rintro (h | h)
    · exact Or.inl (congrArg Sum.inr h)
    · exact Or.inr (congrArg Sum.inr h)

/-- **单步（配置层）**：`inr` 半边与复合机逐字一致。 -/
theorem codePrinter_step_inr (s : SpaceDecider) (q : QI s) (l : List Γ₅) (a : Γ₅)
    (r : List Γ₅) :
    (codePrinterOTM s).toTM.step (⟨Sum.inr q, l, a, r⟩ : Cfg (QP s) Γ₅)
      = cfgInrCfg ((codePrinterInner s).toTM.step (⟨q, l, a, r⟩ : Cfg (QI s) Γ₅)) := by
  simp only [TM.step]
  by_cases hh : (codePrinterInner s).halted (⟨q, l, a, r⟩ : Cfg (QI s) Γ₅)
  · have hh' : (codePrinterOTM s).halted (⟨Sum.inr q, l, a, r⟩ : Cfg (QP s) Γ₅) :=
      (codePrinter_halted_inr s _).2 hh
    rw [if_pos hh', if_pos hh]
    rfl
  · have hh' : ¬ (codePrinterOTM s).halted (⟨Sum.inr q, l, a, r⟩ : Cfg (QP s) Γ₅) :=
      fun h => hh ((codePrinter_halted_inr s _).1 h)
    rw [if_neg hh', if_neg hh]
    cases h1 : (codePrinterInner s).δ q a with
    | mk q' p =>
      cases hp : p with
      | mk gg d =>
        have h2 : (codePrinterOTM s).δ (Sum.inr q) a = (Sum.inr q', gg, d) := by
          simp only [codePrinterOTM]
          rw [h1, hp]
        simp only [h2, h1, hp]
        exact move_inr s q' l gg r d

/-- **`inr` 半边语义一致**：守卫机在 `Sum.inr` 状态上的 `ostep` 就是复合机的 `ostep`。 -/
theorem codePrinterOTM_ostep_inr (s : SpaceDecider) (A : List Bool → Bool)
    (c : OCfg (QI s) Γ₅) :
    (codePrinterOTM s).ostep A (cfgInr c) = cfgInr ((codePrinterInner s).ostep A c) := by
  have hH : (codePrinterOTM s).halted (cfgInr c).cfg
      ↔ (codePrinterInner s).halted c.cfg := codePrinter_halted_inr s c.cfg
  have hA : (cfgInr c).cfg.state = (codePrinterOTM s).ask
      ↔ c.cfg.state = (codePrinterInner s).ask :=
    ⟨fun h => Sum.inr_injective h, fun h => congrArg Sum.inr h⟩
  unfold OTM.ostep OTM.plain OTM.answer
  by_cases hh : (codePrinterInner s).halted c.cfg
  · rw [if_pos (hH.2 hh), if_pos hh]
  · rw [if_neg (fun h => hh (hH.1 h)), if_neg hh]
    by_cases ha : c.cfg.state = (codePrinterInner s).ask
    · rw [if_pos (hA.2 ha), if_pos ha]
      by_cases hb : A c.buf = true
      · simp only [hb, if_true, cfgInr, codePrinterOTM, codePrinterInner] <;> rfl
      · simp only [hb, if_false, cfgInr, codePrinterOTM, codePrinterInner] <;> rfl
    · rw [if_neg (fun h => ha (hA.1 h)), if_neg ha]
      show (⟨(codePrinterOTM s).step
              (⟨Sum.inr c.cfg.state, c.cfg.left, c.cfg.head, c.cfg.right⟩ : Cfg (QP s) Γ₅),
            c.buf ++ ((codePrinterOTM s).wr (Sum.inr c.cfg.state) c.cfg.head).toList⟩ :
          OCfg (QP s) Γ₅)
        = cfgInr (⟨(codePrinterInner s).step c.cfg,
            c.buf ++ ((codePrinterInner s).wr c.cfg.state c.cfg.head).toList⟩ : OCfg (QI s) Γ₅)
      rw [codePrinter_step_inr]
      rfl

/-- **`orun` 半边一致**。 -/
theorem codePrinterOTM_orun_inr (s : SpaceDecider) (A : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg (QI s) Γ₅),
      (codePrinterOTM s).orun A t (cfgInr c) = cfgInr ((codePrinterInner s).orun A t c)
  | 0, c => rfl
  | t + 1, c => by
    show (codePrinterOTM s).orun A t ((codePrinterOTM s).ostep A (cfgInr c)) = _
    rw [codePrinterOTM_ostep_inr]
    show (codePrinterOTM s).orun A t (cfgInr ((codePrinterInner s).ostep A c)) = _
    rw [codePrinterOTM_orun_inr s A t ((codePrinterInner s).ostep A c)]
    rfl

end PvsNP
