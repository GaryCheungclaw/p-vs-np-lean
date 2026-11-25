import PvsNP.PrepTM
import PvsNP.Seq

/-!
# OTM 顺序复合（`oseq`）：带子和缓冲一起交接

A 路线的六块砖各自只干一段活，最后要串成一整台机器。TM 版已经有 `TM.seq`
（`PvsNP/Seq.lean`），但那个不管**查询缓冲**：`seq` 只搬带子。

这台 `oseq` 的关键差别：

* 交接点是 **`M.ask`**（不是 `M.accept`）：砖们的出口全是「询问态」，缓冲刚攒好一段、
  **还没真的去问 oracle**。复合机在 `inl M.ask` 处把状态换成 `inr N.start`，
  `wr` 在这一态返回 `none` → **缓冲原样保留**，于是六段查询串在同一个缓冲里接起来；
* 只有 `N` 那半边的 `ask` 才是复合机的 `ask`（`inr N.ask`），中间段的「询问态」被吃掉；
* 纯 `TM` 的砖（`prepTM` / `padChainTM`）先用 `TM.toOTM` 抬成 OTM：`ask := accept`、
  `wr := none`，于是同样走「到 `ask` 就交接」。

本文件证明三条：

* `run_embL`：`M` 还没到交接态的那些步，复合机在 `inl` 半边与 `M` 完全同步；
* `run_embR`：交接之后，复合机按 `N` 的规则跑（含询问 / 停机）；
* `run_oseq`：把两段拼起来（`M` 跑 `t` 步到 `ask`，再让 `N` 跑 `j` 步）；
* `TM.toOTM_run`：纯 TM 在 OTM 语义下的运行轨迹（`wr = none` 不污染缓冲）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

variable {Q₁ Q₂ Γ : Type}

/-- 复合配置的左嵌入（`M` 那半边）。 -/
def OSeq.embL (c : OCfg Q₁ Γ) : OCfg (Q₁ ⊕ Q₂) Γ :=
  ⟨⟨Sum.inl c.cfg.state, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf⟩

/-- 复合配置的右嵌入（`N` 那半边）。 -/
def OSeq.embR (c : OCfg Q₂ Γ) : OCfg (Q₁ ⊕ Q₂) Γ :=
  ⟨⟨Sum.inr c.cfg.state, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf⟩

/-- **顺序复合 `M ▸ N`**：`M` 一到询问态就把带子和缓冲交给 `N`。
`M` 的 `accept` / `reject` 不再是复合机的停机态（停机态只在 `N` 那半边）。 -/
def OTM.oseq [DecidableEq Q₁] [DecidableEq Q₂] (M : OTM Q₁ Γ) (N : OTM Q₂ Γ) :
    OTM (Q₁ ⊕ Q₂) Γ where
  start := Sum.inl M.start
  accept := Sum.inr N.accept
  reject := Sum.inr N.reject
  blank := M.blank
  inp := M.inp
  δ := fun q g =>
    match q with
    | Sum.inl a =>
        if a = M.ask then (Sum.inr N.start, g, Dir.stay)
        else (Sum.inl (M.δ a g).1, (M.δ a g).2.1, (M.δ a g).2.2)
    | Sum.inr b => (Sum.inr (N.δ b g).1, (N.δ b g).2.1, (N.δ b g).2.2)
  ask := Sum.inr N.ask
  yes := Sum.inr N.yes
  no := Sum.inr N.no
  wr := fun q g =>
    match q with
    | Sum.inl a => if a = M.ask then none else M.wr a g
    | Sum.inr b => N.wr b g

/-- `run (n+1) = step ∘ run n`（`orun` 版）。 -/
theorem OTM.orun_succ {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (n : ℕ) (c : OCfg Q Γ) : M.orun O (n + 1) c = M.ostep O (M.orun O n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show M.orun O (n + 1) (M.ostep O c) = M.ostep O (M.orun O (n + 1) c)
    rw [ih (M.ostep O c)]
    rfl

namespace TM

/-- 把纯 `TM` 抬成 OTM：`ask := accept`（于是「到 accept 就交接」）、`wr := none`（不碰缓冲）。 -/
def toOTM (M : TM Q Γ) : OTM Q Γ where
  toTM := M
  ask := M.accept
  yes := M.accept
  no := M.reject
  wr := fun _ _ => none

/-- 抬升后：没停机时一步就是 `K` 的一步，缓冲不动。 -/
theorem toOTM_ostep {Q Γ : Type} [DecidableEq Q] (K : TM Q Γ) (O : List Bool → Bool)
    {c : OCfg Q Γ} (hhal : ¬ K.halted c.cfg) :
    K.toOTM.ostep O c = ⟨K.step c.cfg, c.buf⟩ := by
  have hnh : ¬ K.toOTM.toTM.halted c.cfg := hhal
  have hne : c.cfg.state ≠ K.toOTM.ask := by
    intro h
    exact hhal (Or.inl h)
  rw [OTM.ostep, if_neg hnh, if_neg hne, OTM.plain]
  simp [TM.toOTM]

/-- 抬升后的运行轨迹：`t` 步内不停机 → 轨迹就是 `K.run`，缓冲纹丝不动。 -/
theorem toOTM_run {Q Γ : Type} [DecidableEq Q] (K : TM Q Γ) (O : List Bool → Bool)
    (c : OCfg Q Γ) :
    ∀ t : ℕ, (∀ i < t, ¬ K.halted (K.run i c.cfg)) →
      K.toOTM.orun O t c = ⟨K.run t c.cfg, c.buf⟩
  | 0, _ => rfl
  | t + 1, h => by
    have hprev := toOTM_run K O c t (fun i hi => h i (by omega))
    rw [OTM.orun_succ, hprev, toOTM_ostep K O (h t (by omega))]
    simp only [TM.run_succ]

end TM

namespace OSeqProof

variable [DecidableEq Q₁] [DecidableEq Q₂] (M : OTM Q₁ Γ) (N : OTM Q₂ Γ)

/-! ### 基本事实 -/

/-- 复合机在 `inl` 半边永远不停机。 -/
theorem not_halted_inl (a : Q₁) (l : List Γ) (g : Γ) (r : List Γ) :
    ¬(M.oseq N).toTM.halted ⟨Sum.inl a, l, g, r⟩ := by
  rintro (h | h) <;> exact Sum.inl_ne_inr h

/-- 复合机在 `inl` 半边永远不是询问态。 -/
theorem not_ask_inl (a : Q₁) :
    (Sum.inl a : Q₁ ⊕ Q₂) ≠ (M.oseq N).ask := by
  intro h; exact Sum.inl_ne_inr h

/-- `inl` 半边的 `wr` 与 `M` 一致（不在交接态时）。 -/
theorem wr_embL {a : Q₁} (ha : a ≠ M.ask) (g : Γ) :
    (M.oseq N).wr (Sum.inl a) g = M.wr a g := by
  simp [OTM.oseq, ha]

/-- 交接态上 `wr = none`：不污染缓冲。 -/
theorem wr_embL_ask (a : Q₁) (ha : a = M.ask) (g : Γ) :
    (M.oseq N).wr (Sum.inl a) g = none := by
  simp [OTM.oseq, ha]

/-- `inl` 半边的单步（`M` 没停、不在交接态）：带子演化与 `M` 一致。 -/
theorem step_embL' (c : Cfg Q₁ Γ) (ha : c.state ≠ M.ask) (hhal : ¬ M.toTM.halted c) :
    (M.oseq N).toTM.step
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inl (M.toTM.step c).state, (M.toTM.step c).left,
        (M.toTM.step c).head, (M.toTM.step c).right⟩ := by
  obtain ⟨s, l, a, r⟩ := c
  have hnh : ¬(M.oseq N).toTM.halted ⟨Sum.inl s, l, a, r⟩ := not_halted_inl M N s l a r
  rw [TM.step, if_neg hnh, TM.step, if_neg hhal]
  rcases hd : M.δ s a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, OTM.oseq, hd, ha]

/-- `inl` 半边在交接态上的单步：换成 `inr N.start`，带子和缓冲都不动。 -/
theorem step_embL_ask (c : Cfg Q₁ Γ) (ha : c.state = M.ask) :
    (M.oseq N).toTM.step
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inr N.start, c.left, c.head, c.right⟩ := by
  obtain ⟨s, l, a, r⟩ := c
  have ha' : s = M.ask := ha
  have hnh : ¬(M.oseq N).toTM.halted ⟨Sum.inl s, l, a, r⟩ := not_halted_inl M N s l a r
  rw [TM.step, if_neg hnh]
  simp [OTM.oseq, ha', TM.move]

/-- `inr` 半边的单步（`N` 没停）：与 `N` 一致（需要两边空白符号相同）。 -/
theorem step_embR (hbl : M.blank = N.blank) (c : Cfg Q₂ Γ) (hhal : ¬ N.toTM.halted c) :
    (M.oseq N).toTM.step
        ⟨Sum.inr c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inr (N.toTM.step c).state, (N.toTM.step c).left,
        (N.toTM.step c).head, (N.toTM.step c).right⟩ := by
  obtain ⟨s, l, a, r⟩ := c
  have hnh : ¬(M.oseq N).toTM.halted ⟨Sum.inr s, l, a, r⟩ := by
    rintro (h | h)
    · exact hhal (Or.inl (Sum.inr.inj h))
    · exact hhal (Or.inr (Sum.inr.inj h))
  rw [TM.step, if_neg hnh, TM.step, if_neg hhal]
  rcases hd : N.δ s a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, OTM.oseq, hd, hbl]

/-! ### 单步：`ostep` 层面 -/

/-- `inl` 半边（`M` 没停、不在交接态）：`ostep` 与 `M.ostep` 一致（缓冲一起搬）。 -/
theorem ostep_embL (O : List Bool → Bool) (c : OCfg Q₁ Γ)
    (hhal : ¬ M.toTM.halted c.cfg) (ha : c.cfg.state ≠ M.ask) :
    (M.oseq N).ostep O (OSeq.embL (Q₂ := Q₂) c) = OSeq.embL (Q₂ := Q₂) (M.ostep O c) := by
  have hnh : ¬(M.oseq N).toTM.halted (OSeq.embL (Q₂ := Q₂) c).cfg :=
    not_halted_inl M N c.cfg.state c.cfg.left c.cfg.head c.cfg.right
  have hne : (OSeq.embL (Q₂ := Q₂) c).cfg.state ≠ (M.oseq N).ask :=
    not_ask_inl M N c.cfg.state
  have hM : M.ostep O c = M.plain c := by
    rw [OTM.ostep, if_neg hhal, if_neg ha]
  rw [hM]
  rw [OTM.ostep, if_neg hnh, if_neg hne]
  simp only [OTM.plain, OSeq.embL]
  rw [step_embL' M N c.cfg ha hhal, wr_embL M N ha c.cfg.head]

/-- 交接态上的单步：`inl M.ask → inr N.start`，缓冲原样。 -/
theorem ostep_embL_ask (O : List Bool → Bool) (c : OCfg Q₁ Γ) (ha : c.cfg.state = M.ask) :
    (M.oseq N).ostep O (OSeq.embL (Q₂ := Q₂) c) =
      OSeq.embR (Q₁ := Q₁) ⟨⟨N.start, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf⟩ := by
  have hnh : ¬(M.oseq N).toTM.halted (OSeq.embL (Q₂ := Q₂) c).cfg :=
    not_halted_inl M N c.cfg.state c.cfg.left c.cfg.head c.cfg.right
  have hne : (OSeq.embL (Q₂ := Q₂) c).cfg.state ≠ (M.oseq N).ask :=
    not_ask_inl M N c.cfg.state
  rw [OTM.ostep, if_neg hnh, if_neg hne]
  simp only [OTM.plain, OSeq.embL, OSeq.embR]
  rw [step_embL_ask M N c.cfg ha, wr_embL_ask M N c.cfg.state ha c.cfg.head]
  simp

/-- `inr` 半边：`ostep` 与 `N.ostep` 完全一致（含询问和停机）。 -/
theorem ostep_embR (hbl : M.blank = N.blank) (O : List Bool → Bool) (c : OCfg Q₂ Γ) :
    (M.oseq N).ostep O (OSeq.embR (Q₁ := Q₁) c) = OSeq.embR (Q₁ := Q₁) (N.ostep O c) := by
  by_cases hh : N.toTM.halted c.cfg
  · have hnh : (M.oseq N).toTM.halted (OSeq.embR (Q₁ := Q₁) c).cfg := by
      rcases hh with h | h
      · exact Or.inl (congrArg Sum.inr h)
      · exact Or.inr (congrArg Sum.inr h)
    rw [OTM.ostep, if_pos hnh, OTM.ostep, if_pos hh]
  · by_cases ha : c.cfg.state = N.ask
    · have hna : (OSeq.embR (Q₁ := Q₁) c).cfg.state = (M.oseq N).ask :=
        congrArg Sum.inr ha
      have hnh : ¬(M.oseq N).toTM.halted (OSeq.embR (Q₁ := Q₁) c).cfg := by
        rintro (h | h)
        · exact hh (Or.inl (Sum.inr.inj h))
        · exact hh (Or.inr (Sum.inr.inj h))
      rw [OTM.ostep, if_neg hnh, if_pos hna, OTM.ostep, if_neg hh, if_pos ha]
      simp only [OTM.answer, OSeq.embR]
      by_cases hx : O c.buf <;> simp [hx, OTM.oseq]
    · have hnh : ¬(M.oseq N).toTM.halted (OSeq.embR (Q₁ := Q₁) c).cfg := by
        rintro (h | h)
        · exact hh (Or.inl (Sum.inr.inj h))
        · exact hh (Or.inr (Sum.inr.inj h))
      have hne : (OSeq.embR (Q₁ := Q₁) c).cfg.state ≠ (M.oseq N).ask := by
        intro h; exact ha (Sum.inr.inj h)
      have hN : N.ostep O c = N.plain c := by
        rw [OTM.ostep, if_neg hh, if_neg ha]
      rw [hN, OTM.ostep, if_neg hnh, if_neg hne]
      simp only [OTM.plain, OSeq.embR]
      rw [step_embR M N hbl c.cfg hh]
      simp [OTM.oseq]

/-! ### 多步：运行轨迹 -/

/-- **第一阶段**：`M` 还没到交接态的那些步，复合机与 `M` 同步（缓冲也一样）。 -/
theorem run_embL (O : List Bool → Bool) (c : OCfg Q₁ Γ) :
    ∀ t : ℕ, (∀ i < t, ¬ M.toTM.halted (M.orun O i c).cfg ∧
        (M.orun O i c).cfg.state ≠ M.ask) →
      (M.oseq N).orun O t (OSeq.embL (Q₂ := Q₂) c) =
        OSeq.embL (Q₂ := Q₂) (M.orun O t c)
  | 0, _ => rfl
  | t + 1, h => by
    have hprev := run_embL O c t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [OTM.orun_succ (M := M.oseq N) O t, hprev,
      ostep_embL M N O (M.orun O t c) ht.1 ht.2, OTM.orun_succ (M := M) O t]

/-- **第二阶段**：交接之后复合机按 `N` 的规则跑（无条件成立，含询问与停机）。 -/
theorem run_embR (hbl : M.blank = N.blank) (O : List Bool → Bool) (c : OCfg Q₂ Γ) :
    ∀ j : ℕ, (M.oseq N).orun O j (OSeq.embR (Q₁ := Q₁) c) =
      OSeq.embR (Q₁ := Q₁) (N.orun O j c)
  | 0 => rfl
  | j + 1 => by
    rw [OTM.orun_succ (M := M.oseq N) O j, run_embR hbl O c j,
      ostep_embR M N hbl O (N.orun O j c), OTM.orun_succ (M := N) O j]

/-- **拼起来**：`M` 跑 `t` 步到询问态，交接一步，再让 `N` 跑 `j` 步。 -/
theorem run_oseq (hbl : M.blank = N.blank) (O : List Bool → Bool) (c : OCfg Q₁ Γ)
    (t : ℕ)
    (hpre : ∀ i < t, ¬ M.toTM.halted (M.orun O i c).cfg ∧
      (M.orun O i c).cfg.state ≠ M.ask)
    (hc : (M.orun O t c).cfg.state = M.ask) (j : ℕ) :
    (M.oseq N).orun O (t + 1 + j) (OSeq.embL (Q₂ := Q₂) c) =
      OSeq.embR (Q₁ := Q₁) (N.orun O j
        ⟨⟨N.start, (M.orun O t c).cfg.left, (M.orun O t c).cfg.head,
          (M.orun O t c).cfg.right⟩, (M.orun O t c).buf⟩) := by
  have h1 : (M.oseq N).orun O (t + 1) (OSeq.embL (Q₂ := Q₂) c) =
      OSeq.embR (Q₁ := Q₁) ⟨⟨N.start, (M.orun O t c).cfg.left,
        (M.orun O t c).cfg.head, (M.orun O t c).cfg.right⟩, (M.orun O t c).buf⟩ := by
    rw [OTM.orun_succ (M := M.oseq N) O t, run_embL M N O c t hpre]
    exact ostep_embL_ask M N O (M.orun O t c) hc
  rw [show t + 1 + j = (t + 1) + j from by omega, OTM.orun_add, h1]
  exact run_embR M N hbl O _ j

/-! ### 纯 `TM` 抬成 OTM（`prepTM` / `padChainTM` 用） -/



end OSeqProof

end PvsNP

#print axioms PvsNP.OTM.orun_succ
#print axioms PvsNP.OSeqProof.run_embL
#print axioms PvsNP.OSeqProof.run_embR
#print axioms PvsNP.OSeqProof.run_oseq
#print axioms PvsNP.TM.toOTM_run
