import PvsNP.RewindTM

/-!
# L6f · 第一次相位串接：`shiftLTM` → `rewindTM`（`seqTM` 实战）

交接卡：`CARD_L6f_相位串接.md`。本文件把 `ShiftV2TM.shiftLTM`（挪头）与
`RewindTM.rewindTM`（回首页）用 `SeqTM.seqTM` 串成一台复合机，并证明：

* 复合机从 `encodeV2 ⟨x :: A, h, R, s⟩` 形态的带子起跑，`|A| + 5 + 1 + (|A| + 2)` 步后
  **状态 = `inr .done`（第二台的 accept）、读头压在 `start` 上、带子仍是挪头后的内容**
  `encodeV2 ⟨A, x, h :: R, s⟩`（回首页只搬读头、不改符号）；
* 恰在此步首次 accept（步数账 = 两段之和 + 1 个交接步）。

## `seqTM` 前提逐条核对（对着 `PvsNP/SeqTM.lean` §5 主定理）

`SeqTM.seqTM_run` 需要四个假设，本卡两台机器逐条对账：

1. `hb : M₁.blank = M₂.blank` —— `shiftLTM.blank = none`，`rewindTM.blank = none`。
   **满足**，`rfl`（见 `blank_eq`）。
2. `hwf : SeqTM.WF M₂` —— 只对第二台要求「停机态 δ 是 `stay` 自环」。`rewindTM` 的
   `done` / `bad` 两态 δ 都是 `stay` 原样回写。**满足**，直接引用 `RewindTM.rewind_wf`
   （见 `wf_rewindTM`）。第一台 `shiftLTM` 不需要 `WF`：它的 accept 被交接拦截、
   reject 直接停机。
3. `hne : M₁.accept ≠ M₁.reject` —— `shiftLTM.accept = .done`、`reject = .bad`。
   **满足**，`decide`（见 `accept_ne_reject`）。
4. `hinp : M₁.inp = M₂.inp` —— 两台都是 `fun _ => none`。**满足**，`rfl`（见 `inp_eq`）。
   只在 `init` 对齐（`seqTM_init` / `seqTM_steps_le`）时才用得上。

另需运行前提 `hfirst`：`shiftLTM` 在 `t₁` 步之前**没**进过 accept。由
`shiftL_run_both` 给出「倒数第二步状态 = `swapL`」，再用「`done` 是吸收态」反推
（见 `shiftL_first_accept`）。

## 口径提醒（写清，便于审计）

`TM.init` 只能铺 `inp` 的像（这里 `inp = fun _ => none`），**铺不出 `encodeV2` 带子**。
所以本文件的定理以「`encodeV2` 形态的显式配置」起跑（`seqTM_run` 的 `c` 就是它），
而不走 `init` / `haltsWithin` 那条（那条在本例上会是空洞的真命题）。

@公理：本文件不引入新 `axiom`，不用 `native_decide`；
公理应 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace PhaseDemo

open PvsNP.TapeV2

set_option autoImplicit false

/-- 组合机：先挪头（`shiftLTM`），再回首页（`rewindTM`）。 -/
def shiftThenRewind : TM (ShiftV2TM.St ⊕ RewindTM.St) ShiftV2TM.Γ :=
  SeqTM.seqTM ShiftV2TM.shiftLTM RewindTM.rewindTM

/-! ## 1. `seqTM` 前提逐条对账 -/

theorem blank_eq : ShiftV2TM.shiftLTM.blank = RewindTM.rewindTM.blank := rfl

theorem inp_eq : ShiftV2TM.shiftLTM.inp = RewindTM.rewindTM.inp := rfl

theorem accept_ne_reject :
    ShiftV2TM.shiftLTM.accept ≠ ShiftV2TM.shiftLTM.reject := by decide

theorem wf_rewindTM : SeqTM.WF RewindTM.rewindTM := RewindTM.rewind_wf

/-- `mapState` 只换状态，不动带子 ⇒ `tapeΓ` 不变。 -/
@[simp] theorem tapeΓ_mapState {Q Q' : Type} (f : Q → Q')
    (c : Cfg Q (Option V2Sym)) :
    ShiftV2TM.tapeΓ (SeqTM.mapState f c) = ShiftV2TM.tapeΓ c := rfl

/-! ## 2. 起跑配置与尾部 -/

/-- `encodeV2` 的尾部（`d` 数据段之后的 `[endCfg, st s, endSt]` 收尾）。 -/
abbrev tailE (R : List ℕ) (s : ℕ) : List (Option V2Sym) :=
  ShiftV2TM.emb (R.map V2Sym.d) ++
    [some V2Sym.endCfg, some (V2Sym.st s), some V2Sym.endSt]

/-- 挪头机的规范起跑配置：`start · (A 反序的数据) · d x · hd h · 尾部`。 -/
abbrev startCfg (x : ℕ) (A R : List ℕ) (h s : ℕ) : Cfg ShiftV2TM.St ShiftV2TM.Γ :=
  ⟨.go, [], some V2Sym.start,
    ShiftV2TM.embD A.reverse ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: tailE R s⟩

/-- 复合机的起跑配置：`startCfg` 包一层 `Sum.inl`（`seqTM_run` 的入口形态）。 -/
abbrev initPair (x : ℕ) (A R : List ℕ) (h s : ℕ) :
    Cfg (ShiftV2TM.St ⊕ RewindTM.St) ShiftV2TM.Γ :=
  SeqTM.mapState Sum.inl (startCfg x A R h s)

/-- `startCfg` 正是 `mkCfg .go (encodeV2 ⟨x::A, h, R, s⟩)`（对齐 `shiftLTM_run` 的入口）。 -/
theorem startCfg_eq_mkCfg (x : ℕ) (A R : List ℕ) (h s : ℕ) :
    startCfg x A R h s
      = ShiftV2TM.mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩) := by
  rw [TapeV2.encodeV2_def]
  simp [startCfg, tailE, ShiftV2TM.mkCfg, ShiftV2TM.emb, ShiftV2TM.embD,
    List.map_append, List.reverse_cons]

/-! ## 3. `shiftLTM` 的整配置版本（带子 + 状态都定死） -/

/-- `embD` 的每个元素都是 `some (.d n)`，故既不是 `start` 也不是空白。 -/
theorem embD_mem_ne (D : List ℕ) :
    ∀ y ∈ ShiftV2TM.embD D, y ≠ some V2Sym.start ∧ y ≠ none := by
  intro y hy
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 hy
  exact ⟨by simp, by simp⟩

/-- `embRev D`（= `embD D` 的反序）的每个元素同样不是 `start`、不是空白。 -/
theorem embRev_mem_ne (D : List ℕ) :
    ∀ y ∈ ShiftV2TM.embRev D, y ≠ some V2Sym.start ∧ y ≠ none := by
  intro y hy
  have hy' : y ∈ ShiftV2TM.embD D := by
    simpa [ShiftV2TM.embRev] using hy
  exact embD_mem_ne D y hy'

/-- `embRev (A.reverse) = embD A`（反序两次回正）。 -/
theorem embRev_reverse_eq (A : List ℕ) :
    ShiftV2TM.embRev A.reverse = ShiftV2TM.embD A := by
  simp [ShiftV2TM.embRev, ShiftV2TM.embD, List.map_reverse]

/-- **最弱前提下 `shiftL_core` 的整配置版**：`Ds.length + 5` 步后状态 `done`、带子
`start · Ds · hd x · d h · E`；且**倒数第二步（`Ds.length + 4` 步）状态是 `swapL`**
（用来排除更早 accept）。 -/
theorem shiftL_run_both (Ds : List ℕ) (x h : ℕ) (E : List (Option V2Sym)) :
    (ShiftV2TM.shiftLTM.run (Ds.length + 4)
        ⟨.go, [], some V2Sym.start,
          ShiftV2TM.embD Ds ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩).state
      = ShiftV2TM.St.swapL ∧
    ShiftV2TM.shiftLTM.run (Ds.length + 5)
        ⟨.go, [], some V2Sym.start,
          ShiftV2TM.embD Ds ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩
      = ⟨ShiftV2TM.St.done, ShiftV2TM.embRev Ds ++ [some V2Sym.start],
          some (V2Sym.hd x), some (V2Sym.d h) :: E⟩ := by
  cases Ds with
  | nil =>
    have h1 : ShiftV2TM.shiftLTM.run 1
        ⟨.go, [], some V2Sym.start, some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩
        = ⟨.first, [some V2Sym.start], some (V2Sym.d x), some (V2Sym.hd h) :: E⟩ := by
      rw [ShiftV2TM.run_one]
      exact ShiftV2TM.step_go_L [] (some (V2Sym.d x) :: some (V2Sym.hd h) :: E)
    have h2 : ShiftV2TM.shiftLTM.run 1
        ⟨.first, [some V2Sym.start], some (V2Sym.d x), some (V2Sym.hd h) :: E⟩
        = ⟨.scan, [some V2Sym.start], some (V2Sym.d x), some (V2Sym.hd h) :: E⟩ := by
      rw [ShiftV2TM.run_one]
      exact ShiftV2TM.step_first_d [some V2Sym.start] x (some (V2Sym.hd h) :: E)
    have h3 : ShiftV2TM.shiftLTM.run 1
        ⟨.scan, [some V2Sym.start], some (V2Sym.d x), some (V2Sym.hd h) :: E⟩
        = ⟨.scan, some (V2Sym.d x) :: [some V2Sym.start], some (V2Sym.hd h), E⟩ := by
      rw [ShiftV2TM.run_one]
      exact ShiftV2TM.step_scan_d [some V2Sym.start] x (some (V2Sym.hd h) :: E)
    have h4 : ShiftV2TM.shiftLTM.run 1
        ⟨.scan, some (V2Sym.d x) :: [some V2Sym.start], some (V2Sym.hd h), E⟩
        = ⟨.swapL, [some V2Sym.start], some (V2Sym.d x), some (V2Sym.d h) :: E⟩ := by
      rw [ShiftV2TM.run_one]
      exact ShiftV2TM.step_scan_hd (some (V2Sym.d x)) [some V2Sym.start] h E
    have h5 : ShiftV2TM.shiftLTM.run 1
        ⟨.swapL, [some V2Sym.start], some (V2Sym.d x), some (V2Sym.d h) :: E⟩
        = ⟨.done, [some V2Sym.start], some (V2Sym.hd x), some (V2Sym.d h) :: E⟩ := by
      rw [ShiftV2TM.run_one]
      exact ShiftV2TM.step_swapL_d [some V2Sym.start] x (some (V2Sym.d h) :: E)
    have hpre : ShiftV2TM.shiftLTM.run 4
        ⟨.go, [], some V2Sym.start, some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩
        = ⟨.swapL, [some V2Sym.start], some (V2Sym.d x), some (V2Sym.d h) :: E⟩ := by
      rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl]
      rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h4]
    have hfin : ShiftV2TM.shiftLTM.run 5
        ⟨.go, [], some V2Sym.start, some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩
        = ⟨.done, [some V2Sym.start], some (V2Sym.hd x), some (V2Sym.d h) :: E⟩ := by
      rw [show (5 : ℕ) = 1 + (1 + (1 + (1 + 1))) from rfl]
      rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, h5]
    refine ⟨?_, ?_⟩
    · simp only [ShiftV2TM.embD_nil, List.nil_append]
      rw [show ([] : List ℕ).length + 4 = 4 from rfl, hpre]
    · simp only [ShiftV2TM.embD_nil, List.nil_append]
      rw [show ([] : List ℕ).length + 5 = 5 from rfl, hfin]
      simp [ShiftV2TM.embRev]
  | cons d₁ Ds =>
    have h1 : ShiftV2TM.shiftLTM.run 1
        ⟨.go, [], some V2Sym.start,
          ShiftV2TM.embD (d₁ :: Ds) ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩
        = ⟨.first, [some V2Sym.start], some (V2Sym.d d₁),
            ShiftV2TM.embD Ds ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩ := by
      rw [ShiftV2TM.run_one]
      simp only [ShiftV2TM.embD_cons, List.cons_append]
      exact ShiftV2TM.step_go_L [] (some (V2Sym.d d₁) ::
        (ShiftV2TM.embD Ds ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E))
    have h2 : ShiftV2TM.shiftLTM.run 1
        ⟨.first, [some V2Sym.start], some (V2Sym.d d₁),
          ShiftV2TM.embD Ds ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩
        = ⟨.scan, [some V2Sym.start], some (V2Sym.d d₁),
            ShiftV2TM.embD (Ds ++ [x]) ++ some (V2Sym.hd h) :: E⟩ := by
      rw [ShiftV2TM.run_one, ShiftV2TM.step_first_d]
      simp [ShiftV2TM.embD_append]
    have h3 : ShiftV2TM.shiftLTM.run ((Ds ++ [x]).length + 1)
        ⟨.scan, [some V2Sym.start], some (V2Sym.d d₁),
          ShiftV2TM.embD (Ds ++ [x]) ++ some (V2Sym.hd h) :: E⟩
        = ⟨.scan, ShiftV2TM.embRev (Ds ++ [x]) ++ some (V2Sym.d d₁) :: [some V2Sym.start],
            some (V2Sym.hd h), E⟩ :=
      ShiftV2TM.scan_ds (Ds ++ [x]) d₁ [some V2Sym.start] h E
    have h4 : ShiftV2TM.shiftLTM.run 1
        ⟨.scan, ShiftV2TM.embRev (Ds ++ [x]) ++ some (V2Sym.d d₁) :: [some V2Sym.start],
          some (V2Sym.hd h), E⟩
        = ⟨.swapL, ShiftV2TM.embRev Ds ++ some (V2Sym.d d₁) :: [some V2Sym.start],
            some (V2Sym.d x), some (V2Sym.d h) :: E⟩ := by
      rw [ShiftV2TM.run_one]
      rw [show ShiftV2TM.embRev (Ds ++ [x]) = some (V2Sym.d x) :: ShiftV2TM.embRev Ds from by
        simp [ShiftV2TM.embRev, ShiftV2TM.embD]]
      exact ShiftV2TM.step_scan_hd (some (V2Sym.d x))
        (ShiftV2TM.embRev Ds ++ some (V2Sym.d d₁) :: [some V2Sym.start]) h E
    have h5 : ShiftV2TM.shiftLTM.run 1
        ⟨.swapL, ShiftV2TM.embRev Ds ++ some (V2Sym.d d₁) :: [some V2Sym.start],
          some (V2Sym.d x), some (V2Sym.d h) :: E⟩
        = ⟨.done, ShiftV2TM.embRev Ds ++ some (V2Sym.d d₁) :: [some V2Sym.start],
            some (V2Sym.hd x), some (V2Sym.d h) :: E⟩ := by
      rw [ShiftV2TM.run_one]
      exact ShiftV2TM.step_swapL_d _ x _
    have hpre : ShiftV2TM.shiftLTM.run ((d₁ :: Ds).length + 4)
        ⟨.go, [], some V2Sym.start,
          ShiftV2TM.embD (d₁ :: Ds) ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩
        = ⟨.swapL, ShiftV2TM.embRev Ds ++ some (V2Sym.d d₁) :: [some V2Sym.start],
            some (V2Sym.d x), some (V2Sym.d h) :: E⟩ := by
      rw [show (d₁ :: Ds).length + 4
            = 1 + (1 + ((Ds ++ [x]).length + 1 + 1)) from by
        simp only [List.length_cons, List.length_append, List.length_nil]; omega]
      rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h4]
    have hfin : ShiftV2TM.shiftLTM.run ((d₁ :: Ds).length + 5)
        ⟨.go, [], some V2Sym.start,
          ShiftV2TM.embD (d₁ :: Ds) ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩
        = ⟨.done, ShiftV2TM.embRev Ds ++ some (V2Sym.d d₁) :: [some V2Sym.start],
            some (V2Sym.hd x), some (V2Sym.d h) :: E⟩ := by
      rw [show (d₁ :: Ds).length + 5
            = 1 + (1 + ((Ds ++ [x]).length + 1 + (1 + 1))) from by
        simp only [List.length_cons, List.length_append, List.length_nil]; omega]
      rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, h5]
    refine ⟨?_, ?_⟩
    · rw [hpre]
    · rw [hfin]
      have : ShiftV2TM.embRev Ds ++ some (V2Sym.d d₁) :: [some V2Sym.start]
          = ShiftV2TM.embRev (d₁ :: Ds) ++ [some V2Sym.start] := by
        simp [ShiftV2TM.embRev, ShiftV2TM.embD, List.append_assoc]
      rw [this]

/-- **`shiftLTM` 首次 accept 恰在 `Ds.length + 5` 步**（`hfirst`）：更早的步都还没进
`done`。用「倒数第二步是 `swapL`」+「`done` 是吸收态」反推。 -/
theorem shiftL_first_accept (Ds : List ℕ) (x h : ℕ) (E : List (Option V2Sym)) :
    ∀ k < Ds.length + 5,
      (ShiftV2TM.shiftLTM.run k
        ⟨.go, [], some V2Sym.start,
          ShiftV2TM.embD Ds ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩).state
        ≠ ShiftV2TM.St.done := by
  intro k hk hdone
  have hpre := (shiftL_run_both Ds x h E).1
  have hhalt : ShiftV2TM.shiftLTM.halted (ShiftV2TM.shiftLTM.run k
      ⟨.go, [], some V2Sym.start,
        ShiftV2TM.embD Ds ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩) := Or.inl hdone
  obtain ⟨j, hj⟩ : ∃ j, Ds.length + 4 = k + j := ⟨Ds.length + 4 - k, by omega⟩
  have hstable : ShiftV2TM.shiftLTM.run (Ds.length + 4)
      ⟨.go, [], some V2Sym.start,
        ShiftV2TM.embD Ds ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩
      = ShiftV2TM.shiftLTM.run k
        ⟨.go, [], some V2Sym.start,
          ShiftV2TM.embD Ds ++ some (V2Sym.d x) :: some (V2Sym.hd h) :: E⟩ := by
    rw [hj, TM.run_add]
    exact TM.run_of_halted ShiftV2TM.shiftLTM hhalt j
  rw [hstable] at hpre
  rw [hdone] at hpre
  exact absurd hpre (by decide)


/-! ## 4. 主定理：复合机挪头后回到 `start` -/

/-- **`shiftThenRewind_run`**：从 `encodeV2 ⟨x :: A, h, R, s⟩` 形态的带子起跑，
`(|A| + 5) + 1 + (|A| + 2)` 步后：状态是第二台的 accept、读头压在 `start`、
带子仍是挪头后的内容 `encodeV2 ⟨A, x, h :: R, s⟩`。 -/
theorem shiftThenRewind_run (x : ℕ) (A R : List ℕ) (h s : ℕ) :
    (shiftThenRewind.run ((A.length + 5) + 1 + (A.length + 2))
        (initPair x A R h s)).state = shiftThenRewind.accept ∧
    (shiftThenRewind.run ((A.length + 5) + 1 + (A.length + 2))
        (initPair x A R h s)).head = some V2Sym.start ∧
    ShiftV2TM.tapeΓ (shiftThenRewind.run ((A.length + 5) + 1 + (A.length + 2))
        (initPair x A R h s)) = ShiftV2TM.emb (encodeV2 ⟨A, x, h :: R, s⟩) := by
  simp only [initPair, shiftThenRewind]
  -- 第一段：挪头，`|A.reverse| + 5 = |A| + 5` 步进 `done`
  have hshift := (shiftL_run_both A.reverse x h (tailE R s)).2
  have hfirst := shiftL_first_accept A.reverse x h (tailE R s)
  -- 第二段：回首页，`|embRev A.reverse| + 2 = |A| + 2` 步回 `start`
  have hrew := RewindTM.rewind_run (ShiftV2TM.embRev A.reverse) (some (V2Sym.hd x)) []
    (some (V2Sym.d h) :: tailE R s)
    (embRev_mem_ne A.reverse) (by simp) (by simp)
  have hseq := SeqTM.seqTM_run (M₁ := ShiftV2TM.shiftLTM) (M₂ := RewindTM.rewindTM)
    blank_eq wf_rewindTM accept_ne_reject (startCfg x A R h s)
    (A.reverse.length + 5) (A.length + 2)
    ⟨ShiftV2TM.St.done, ShiftV2TM.embRev A.reverse ++ [some V2Sym.start],
      some (V2Sym.hd x), some (V2Sym.d h) :: tailE R s⟩
    hshift rfl hfirst
  rw [show A.reverse.length = A.length from by simp] at hseq
  -- 把 `hrew` 调成复合机侧的写法（`start` 与长度对齐）
  have hrew' : RewindTM.rewindTM.run (A.length + 2)
      ⟨RewindTM.rewindTM.start, ShiftV2TM.embRev A.reverse ++ [some V2Sym.start],
        some (V2Sym.hd x), some (V2Sym.d h) :: tailE R s⟩
      = ⟨RewindTM.St.done, [], some V2Sym.start,
          (ShiftV2TM.embRev A.reverse).reverse ++ some (V2Sym.hd x) ::
            (some (V2Sym.d h) :: tailE R s)⟩ := by
    rw [show A.length + 2 = (ShiftV2TM.embRev A.reverse).length + 2 from by
      simp [ShiftV2TM.embRev, ShiftV2TM.embD]]
    exact hrew
  rw [hseq]
  dsimp only
  rw [hrew']
  refine ⟨rfl, rfl, ?_⟩
  rw [tapeΓ_mapState, ShiftV2TM.tapeΓ_eq]
  rw [ShiftV2TM.embRev_reverse, ShiftV2TM.emb_encodeV2]
  simp [tailE, ShiftV2TM.emb]

/-! ## 5. 步数账：恰在 `t₁ + 1 + t₂` 步首次 accept -/

/-- 第二段在倒数步之前没进 `done`（`done` 吸收 + `rewind_not_accept`）。 -/
theorem rewind_run_ne_done (xs : List (Option V2Sym)) (a : Option V2Sym)
    (M R : List (Option V2Sym))
    (hxs : ∀ y ∈ xs, y ≠ some V2Sym.start ∧ y ≠ none)
    (ha : a ≠ some V2Sym.start) (han : a ≠ none) {m : ℕ} (hm : m < xs.length + 2) :
    (RewindTM.rewindTM.run m
        ⟨.go, xs ++ some V2Sym.start :: M, a, R⟩).state ≠ RewindTM.St.done := by
  intro hdone
  have hna := RewindTM.rewind_not_accept xs a M R hxs ha han
  have hhalt : RewindTM.rewindTM.halted
      (RewindTM.rewindTM.run m ⟨.go, xs ++ some V2Sym.start :: M, a, R⟩) := Or.inl hdone
  have hle : m ≤ xs.length + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, xs.length + 1 = m + j := ⟨xs.length + 1 - m, by omega⟩
  have hstable : RewindTM.rewindTM.run (xs.length + 1)
      ⟨.go, xs ++ some V2Sym.start :: M, a, R⟩
      = RewindTM.rewindTM.run m ⟨.go, xs ++ some V2Sym.start :: M, a, R⟩ := by
    rw [hj, TM.run_add]
    exact TM.run_of_halted RewindTM.rewindTM hhalt j
  rw [hstable] at hna
  exact hna hdone

/-- **`shiftThenRewind_steps`**：步数账。复合机恰在
`(|A| + 5) + 1 + (|A| + 2)` 步首次 accept（= 挪头 `|A|+5` + 交接 `1` + 回首页
`|A|+2`）；更早的任一步都不是 accept。 -/
theorem shiftThenRewind_steps (x : ℕ) (A R : List ℕ) (h s : ℕ) :
    (shiftThenRewind.run ((A.length + 5) + 1 + (A.length + 2))
        (initPair x A R h s)).state = shiftThenRewind.accept ∧
    ∀ k < (A.length + 5) + 1 + (A.length + 2),
      (shiftThenRewind.run k (initPair x A R h s)).state ≠ shiftThenRewind.accept := by
  refine ⟨(shiftThenRewind_run x A R h s).1, ?_⟩
  intro k hk
  simp only [initPair, shiftThenRewind]
  have hshift := (shiftL_run_both A.reverse x h (tailE R s)).2
  have hfirst := shiftL_first_accept A.reverse x h (tailE R s)
  have hlen : A.reverse.length = A.length := by simp
  by_cases hle : k ≤ A.length + 5
  · -- 相位一：`inl` 包装，永不是 `inr .done`
    have hrun := SeqTM.run_inl (M₁ := ShiftV2TM.shiftLTM) (M₂ := RewindTM.rewindTM)
      blank_eq k (startCfg x A R h s)
      (fun j hj => hfirst j (by
        have := lt_of_lt_of_le hj hle
        simpa [hlen] using this))
    rw [hrun]
    intro hh
    cases hh
  · -- 相位二：`inr` 包装的 `rewind`，`m < |A| + 2` 步内不会 `done`
    have hgt : A.length + 5 < k := Nat.lt_of_not_le hle
    obtain ⟨m, hm⟩ : ∃ m, k = ((A.length + 5) + 1) + m :=
      ⟨k - ((A.length + 5) + 1), by omega⟩
    have hm2 : m < A.length + 2 := by omega
    have hhand := SeqTM.run_handoff (M₁ := ShiftV2TM.shiftLTM) (M₂ := RewindTM.rewindTM)
      blank_eq accept_ne_reject (startCfg x A R h s) (A.reverse.length + 5)
      ⟨ShiftV2TM.St.done, ShiftV2TM.embRev A.reverse ++ [some V2Sym.start],
        some (V2Sym.hd x), some (V2Sym.d h) :: tailE R s⟩
      hshift rfl hfirst

    have hrinr := SeqTM.run_inr (M₁ := ShiftV2TM.shiftLTM) (M₂ := RewindTM.rewindTM)
      wf_rewindTM m ⟨RewindTM.St.go, ShiftV2TM.embRev A.reverse ++ [some V2Sym.start],
        some (V2Sym.hd x), some (V2Sym.d h) :: tailE R s⟩
    rw [hlen] at hhand
    rw [hm, TM.run_add, hhand]
    dsimp only
    rw [show RewindTM.rewindTM.start = RewindTM.St.go from rfl]
    rw [hrinr]
    intro hh
    have hne := rewind_run_ne_done (ShiftV2TM.embRev A.reverse) (some (V2Sym.hd x)) []
      (some (V2Sym.d h) :: tailE R s) (embRev_mem_ne A.reverse) (by simp) (by simp)
      (m := m) (by
        rw [show (ShiftV2TM.embRev A.reverse).length = A.length from by
          simp [ShiftV2TM.embRev, ShiftV2TM.embD]]
        exact hm2)
    have hh' : (RewindTM.rewindTM.run m
        ⟨RewindTM.St.go, ShiftV2TM.embRev A.reverse ++ [some V2Sym.start],
          some (V2Sym.hd x), some (V2Sym.d h) :: tailE R s⟩).state = RewindTM.St.done := by
      have := hh
      rw [SeqTM.mapState_state] at this
      simpa [shiftThenRewind, SeqTM.seqTM_accept, RewindTM.rewindTM, ShiftV2TM.embRev]
        using this
    exact hne hh'

/-! ## 6. 小测（`decide`，非 `native_decide`） -/

-- 空 `A`：挪头 5 步 + 交接 1 步 + 回首页 2 步 = 8 步，状态 accept、读头在 `start`
example : (shiftThenRewind.run 8 (initPair 1 [] [2] 3 0)).state = shiftThenRewind.accept := by
  decide

example : (shiftThenRewind.run 8 (initPair 1 [] [2] 3 0)).head = some V2Sym.start := by decide

-- 7 步（少一步）还没 accept
example : (shiftThenRewind.run 7 (initPair 1 [] [2] 3 0)).state ≠ shiftThenRewind.accept := by
  decide

end PhaseDemo
end PvsNP
