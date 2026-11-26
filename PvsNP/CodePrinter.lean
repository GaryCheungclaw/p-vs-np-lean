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
set_option maxRecDepth 4000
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

/-! ## 6. 通用小引理：不停机时 `step` / `ostep` 的形状 -/

/-- 没停机时 `step` 就是按 `δ` 走一步。 -/
theorem codePrinter_step_of_not_halted {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    {c : Cfg Q Γ} (h : ¬ M.halted c) :
    M.step c = M.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
      (M.δ c.state c.head).2.2 := by
  unfold TM.step
  rw [if_neg h]

/-- 没停机、也没到询问态时 `ostep` 就是 `plain`。 -/
theorem codePrinter_ostep_plain {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) {c : OCfg Q Γ} (hh : ¬ M.halted c.cfg)
    (ha : c.cfg.state ≠ M.ask) : M.ostep O c = M.plain c := by
  unfold OTM.ostep
  rw [if_neg hh, if_neg ha]

/-! ## 7. 内层复合机的总装定理 -/

/-- **链 + 常数尾**：非空位块 ⇒ 停在询问态，缓冲 = `pre ++ codeQuery s x blkL.length`。 -/
theorem codePrinterInner_run (s : SpaceDecider) (ys : List Γ₅) (hne : ys ≠ [])
    (hnz : ∀ g ∈ ys, g ≠ 0) (pre : List Bool) :
    ∃ K ≤ chainQueryBudget (s.d + 1) ys.length + (codeTail s).length + 1, ∃ blkL : List Γ₅,
      (codePrinterInner s).orun (fun _ => false) K
          (OSeq.embL (Q₂ := Fin ((codeTail s).length + 3)) (start7 ys pre (s.d + 1))) =
        OSeq.embR (Q₁ := QsC (s.d + 1)) (Q₂ := Fin ((codeTail s).length + 3))
          (⟨⟨(codeEmitOTM (codeTail s)).ask, blkL.reverse ++ [0], 0, []⟩,
            pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf
              ++ List.replicate blkL.length true ++ [false] ++ codeTail s⟩ :
            OCfg (Fin ((codeTail s).length + 3)) Γ₅) ∧
      (∀ h ∈ blkL, h ≠ 0) ∧ ys.length ^ (s.d + 1) ≤ blkL.length := by
  classical
  set O : List Bool → Bool := fun _ => false with hO
  set d := s.d + 1 with hd
  set C := codeTail s with hC
  set E8 : OCfg (QsC d) Γ₅ := start7 ys pre d with hE8
  set buf2 : List Bool :=
    pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf with hbuf2
  have hd1 : 1 ≤ d := by omega
  have hstep : ∀ c : OCfg (QI s) Γ₅,
      (codePrinterInner s).ostep O c
        = (OTM.oseq (queryChainOTM d) (codeEmitOTM C)).ostep O c := fun c => rfl
  have horun : ∀ (K : ℕ) (c : OCfg (QI s) Γ₅),
      (codePrinterInner s).orun O K c
        = (OTM.oseq (queryChainOTM d) (codeEmitOTM C)).orun O K c := by
    intro K
    induction K with
    | zero => intro c; rfl
    | succ k ih =>
      intro c
      show (codePrinterInner s).orun O k ((codePrinterInner s).ostep O c)
        = (OTM.oseq (queryChainOTM d) (codeEmitOTM C)).orun O k
            ((OTM.oseq (queryChainOTM d) (codeEmitOTM C)).ostep O c)
      rw [hstep]
      exact ih _
  obtain ⟨K8, hK8, blkL, h8, hnb, hge, hge2⟩ :=
    ChainProof.chain_to_query_bounded ys hne hnz pre d hd1
  have hB8 : (queryChainOTM d).orun O K8 E8 =
      OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)
        (⟨⟨⟨4, by decide⟩, blkL.reverse ++ [0], 0, []⟩,
          buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin 7) Γ₅) := by
    rw [hE8]
    exact h8
  have hGood8 : OTM.Good O (queryChainOTM d) E8 K8 := by
    refine OTM.good_of_endpoint_ask (M := queryChainOTM d) (O := O) ?_ ?_ rfl rfl ?_
    · intro h
      have h4 : (⟨4, by decide⟩ : Fin 7) = ⟨5, by decide⟩ := Sum.inr.inj h
      exact absurd (congrArg Fin.val h4) (by simp)
    · intro h
      have h6 : (⟨4, by decide⟩ : Fin 7) = ⟨6, by decide⟩ := Sum.inr.inj h
      exact absurd (congrArg Fin.val h6) (by simp)
    · rw [hB8]; rfl
  have h9 := OSeqProof.run_oseq (M := queryChainOTM d) (N := codeEmitOTM C) (hbl := rfl) O E8 K8
    hGood8 (by rw [hB8]; rfl) C.length
  have hemit : (codeEmitOTM C).orun O C.length
      (⟨⟨(codeEmitOTM C).start, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin (C.length + 3)) Γ₅) =
      (⟨⟨(codeEmitOTM C).ask, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false] ++ C⟩ :
        OCfg (Fin (C.length + 3)) Γ₅) :=
    codeEmit_run C O (buf2 ++ List.replicate blkL.length true ++ [false])
      (blkL.reverse ++ [0]) 0 []
  refine ⟨K8 + 1 + C.length, by
    show K8 + 1 + C.length ≤ chainQueryBudget d ys.length + C.length + 1
    omega, blkL, ?_, hnb, hge2⟩
  calc (codePrinterInner s).orun O (K8 + 1 + C.length)
        (OSeq.embL (Q₂ := Fin (C.length + 3)) E8)
      = (OTM.oseq (queryChainOTM d) (codeEmitOTM C)).orun O (K8 + 1 + C.length)
          (OSeq.embL (Q₂ := Fin (C.length + 3)) E8) := horun _ _
    _ = OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (C.length + 3))
          (⟨⟨(codeEmitOTM C).ask, blkL.reverse ++ [0], 0, []⟩,
            buf2 ++ List.replicate blkL.length true ++ [false] ++ C⟩ :
            OCfg (Fin (C.length + 3)) Γ₅) := by
          rw [h9, hB8]
          show OSeq.embR (Q₁ := QsC d)
              ((codeEmitOTM C).orun O C.length
                (⟨⟨(codeEmitOTM C).start, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
                  buf2 ++ List.replicate blkL.length true ++ [false]⟩ :
                  OCfg (Fin (C.length + 3)) Γ₅)) = _
          rw [hemit]

/-! ## 8. 输入对齐与守卫一步 -/

/-- 守卫起点（非空输入）：读头是输入第一位。 -/
theorem codePrinterOTM_oinit_cons (s : SpaceDecider) (b : Bool) (bs : List Bool) :
    (codePrinterOTM s).oinit (b :: bs) =
      (⟨⟨Sum.inl ⟨⟩, [], (if b then c1 else cX),
        bs.map (fun b => if b then c1 else cX)⟩, []⟩ : OCfg (QP s) Γ₅) := by
  simp only [codePrinterOTM, OTM.oinit, TM.init]

/-- 守卫起点（空输入）：读头落在空白格。 -/
theorem codePrinterOTM_oinit_nil (s : SpaceDecider) :
    (codePrinterOTM s).oinit [] = (⟨⟨Sum.inl ⟨⟩, [], (0 : Γ₅), []⟩, []⟩ : OCfg (QP s) Γ₅) := by
  simp only [codePrinterOTM, OTM.oinit, TM.init]

/-- `if b then` 与 `if b = true then` 是同一个东西。 -/
theorem ite_bool_eq (b : Bool) (x y : Γ₅) :
    (if b then x else y) = (if b = true then x else y) := by
  cases b <;> rfl

/-- `TM.init` 的字母映射与 `blkOf` 是同一个函数（`if b = true` vs `if b`）。 -/
theorem map_inp_blkOf (l : List Bool) :
    l.map (fun b => if b = true then c1 else cX) = blkOf l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      show (if (false = true) then c1 else cX)
          :: (bs.map fun b => if b = true then c1 else cX)
        = (if false then c1 else cX) :: blkOf bs
      rw [ih]
    | true =>
      show (if (true = true) then c1 else cX)
          :: (bs.map fun b => if b = true then c1 else cX)
        = (if true then c1 else cX) :: blkOf bs
      rw [ih]

/-- `blkOf` 的 cons 展开。 -/
theorem blkOf_cons (b : Bool) (bs : List Bool) :
    blkOf (b :: bs) = (if b then c1 else cX) :: blkOf bs := rfl

/-- 内层起点 = 链的起点（非空输入）。 -/
theorem codePrinterInner_oinit_cons (s : SpaceDecider) (b : Bool) (bs : List Bool) :
    (codePrinterInner s).oinit (b :: bs)
      = OSeq.embL (Q₂ := Fin ((codeTail s).length + 3))
          (start7 (blkOf (b :: bs)) [] (s.d + 1)) := by
  simp only [codePrinterInner, OTM.oseq, start7, OTM.oinit, TM.init, queryChainOTM]
  rw [map_inp_blkOf, blkOf_cons, ite_bool_eq, List.headD_cons, List.tail_cons]
  simp only [OSeq.embL, emitOTM]

/-- **守卫一步（非空输入）**：交棒给内层机。 -/
theorem codePrinterOTM_guard_nonempty (s : SpaceDecider) (A : List Bool → Bool)
    (l : List Γ₅) (g : Γ₅) (r : List Γ₅) (hg : g ≠ 0) :
    (codePrinterOTM s).ostep A (⟨⟨Sum.inl ⟨⟩, l, g, r⟩, []⟩ : OCfg (QP s) Γ₅)
      = cfgInr (⟨⟨(codePrinterInner s).start, l, g, r⟩, []⟩ : OCfg (QI s) Γ₅) := by
  have hnh : ¬ (codePrinterOTM s).halted (⟨Sum.inl ⟨⟩, l, g, r⟩ : Cfg (QP s) Γ₅) := by
    rintro (h | h) <;> exact absurd h (by simp [codePrinterOTM])
  have hne : (⟨Sum.inl ⟨⟩, l, g, r⟩ : Cfg (QP s) Γ₅).state ≠ (codePrinterOTM s).ask := by
    intro h; exact absurd h (by simp [codePrinterOTM])
  rw [codePrinter_ostep_plain _ A hnh hne]
  simp only [OTM.plain]
  rw [codePrinter_step_of_not_halted _ hnh]
  simp only [codePrinterOTM, TM.move, if_neg hg, Option.toList_none, List.nil_append]
  rfl

/-- **守卫一步（空输入）**：按 `s` 在空串上的真值直接落接受/拒绝。 -/
theorem codePrinterOTM_guard_empty (s : SpaceDecider) (A : List Bool → Bool)
    (l r : List Γ₅) :
    (codePrinterOTM s).ostep A (⟨⟨Sum.inl ⟨⟩, l, (0 : Γ₅), r⟩, []⟩ : OCfg (QP s) Γ₅)
      = (⟨⟨Sum.inr (if acceptsInSpace s.M [] (0 ^ s.d + s.d)
            then (codePrinterInner s).accept else (codePrinterInner s).reject), l, 0, r⟩, []⟩ :
          OCfg (QP s) Γ₅) := by
  have hnh : ¬ (codePrinterOTM s).halted (⟨Sum.inl ⟨⟩, l, (0 : Γ₅), r⟩ : Cfg (QP s) Γ₅) := by
    rintro (h | h) <;> exact absurd h (by simp [codePrinterOTM])
  have hne : (⟨Sum.inl ⟨⟩, l, (0 : Γ₅), r⟩ : Cfg (QP s) Γ₅).state ≠ (codePrinterOTM s).ask := by
    intro h; exact absurd h (by simp [codePrinterOTM])
  rw [codePrinter_ostep_plain _ A hnh hne]
  simp only [OTM.plain]
  rw [codePrinter_step_of_not_halted _ hnh]
  simp only [codePrinterOTM, TM.move, Option.toList_none, List.nil_append]
  cases l <;> cases r <;> (simp only [ite_true, ite_false] <;> rfl)

end PvsNP

#print axioms PvsNP.codePrinterInner_run
#print axioms PvsNP.codePrinterOTM_guard_nonempty
#print axioms PvsNP.codePrinterOTM_guard_empty
