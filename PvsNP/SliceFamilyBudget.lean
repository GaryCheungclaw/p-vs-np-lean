/-
# L41 · 切片机的预算半：`BufBudgetRun`（终稿第 3 条前提的机器级形态）

（对应 `NOTES_L41_SLICEBUDGET.md`）

## 要证什么

终稿第 3 条前提（L24 证否类级 `hB` 之后改成的机器级口径）：

`∀ W q, W ∈ OracleP A → BufBudgetRun (sel W q).M A (sel W q).d`

即对**具体见证机**（`sliceMachineOracle` = 前缀三段 ▸ `loopOTM` 枚举），
全程 `space + buf.length ≤ |x|^d + d`。

L37 NOTES §5 把缺口列成三块：①前缀逐时刻空间；②枚举段缓冲账；③步数 ↔ `configCount` 对齐。
本文件交付的正是把三块**组装成一条 `BufBudgetRun` 的定理**，并把每块的状态写清楚：

| # | 名字 | 内容 | 状态 |
|---|---|---|---|
| 1 | `ostep_buf_len_le` / `orun_buf_len_le` | 单步缓冲增量 ≤ 1（`BufMon.wrBits_le_one`）；整跑 `buf ≤ 初缓冲 + 步数` | ✅ 无条件 |
| 2 | `chainOTM_bufBdd` | 整链 `buf.length ≤ T`（初缓冲空 + 增量 1/步） | ✅ 无条件 |
| 3 | `chainOTMRaw_bufBdd_prefix` | 前缀之后：`buf.length ≤ T - prefixTime`（前缀不产查询，缓冲空） | ✅ 无条件 |
| 4 | `toOTM_buf_eq` | 纯 `TM` 抬成 `OTM` 的**整跑缓冲恒等于入口缓冲**（打印机/剥段/补白段缓冲恒空） | ✅ 无条件 |
| 5 | `loopOTM_buf_nil_of_noWrite` | 内层验证器不写缓冲（`B.wr ≡ none`）⟹ 枚举段缓冲恒空 | ✅ 无条件 |
| 6 | `chainOTMRaw_space_add_buf_le` | **组装**：前缀空间 `≤ Spre` + 枚举段空间 `≤ S` + 枚举段缓冲 `≤ Bb` ⟹ 整链 `space+buf ≤ max (Spre+prefixTime) (max Spre S + Bb)` | ✅ 无条件 |
| 7 | `sliceMachineOracle_bufBudget` | 整链界 ⟹ `BufBudgetRun (sliceMachineOracle …).M A D`（穿 `reindex` / `mapSym`，`d` 显式） | ✅ 无条件 |
| 8 | `sliceMachineOracle_bufBudget_of_segments` | 上面 6+7 打包：三段界 + 一条算术 `hD` ⟹ `BufBudgetRun … D` | ✅ 无条件 |

**诚实的边界**：条目 7 的核心（`BufBudgetRun` 的搬运）与条目 6 的记账都无条件；
剩下的唯一实质前提是**枚举段缓冲 `≤ Bb`**（`hloopB`）。它不能由「空间有界」推出
（`BufMon.not_bufBudgetRun_spamOTM` 的见证），`oreInv` 也只记到「查询长度 `≤ b`」。
本文件给出两条真·下界（条目 3/5），并把剩下的前提**显式写成 `Bb`**、把 `d` 的下界写成
`hD` 的算术不等式 —— 这是 L37 §5 那块「②枚举段缓冲账」能诚实落地的最大形式。

零 sorry / 零假定理；不改任何已存在 `.lean`。
-/
import PvsNP.BufMon
import PvsNP.SliceFamilyOracle

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial
open SliceFamilyOracle
open SliceFamilyFin

/-! ## §1 单步缓冲增量（`BufMon` 单步规格的推论）

`OTM.plain` 往 `buf` 追 `(wr …).toList`，长度 `≤ 1`（`BufMon.wrBits_le_one`）；
`ask` 分支把 `buf` 清空；停机分支不动。所以**任意** `OTM` 单步缓冲涨不超过 1 位。 -/

/-- 写入位数 ≤ 1（任意状态 / 字母表）。 -/
theorem wr_len_le_one {Q Γ : Type} (M : OTM Q Γ) (c : OCfg Q Γ) :
    (M.wr c.cfg.state c.cfg.head).toList.length ≤ 1 := by
  cases M.wr c.cfg.state c.cfg.head <;> simp

/-- `plain` 之后缓冲长度 = 之前 + 写入位数。 -/
theorem plain_buf_len {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (c : OCfg Q Γ) :
    (M.plain c).buf.length = c.buf.length + (M.wr c.cfg.state c.cfg.head).toList.length := by
  simp [OTM.plain, List.length_append]

/-- 单步缓冲增量 ≤ 1。 -/
theorem ostep_buf_len_le {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (A : List Bool → Bool)
    (c : OCfg Q Γ) :
    (M.ostep A c).buf.length ≤ c.buf.length + 1 := by
  unfold OTM.ostep
  by_cases h : M.toTM.halted c.cfg
  · rw [if_pos h]; omega
  · rw [if_neg h]
    by_cases ha : c.cfg.state = M.ask
    · rw [if_pos ha]
      simp [OTM.answer]
    · rw [if_neg ha]
      rw [plain_buf_len M c]
      have := wr_len_le_one M c
      omega

/-- 整跑缓冲增量 ≤ 步数：`buf.length ≤ 初缓冲长度 + t`。 -/
theorem orun_buf_len_le {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (A : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg Q Γ), (M.orun A t c).buf.length ≤ c.buf.length + t
  | 0, c => by
      show c.buf.length ≤ c.buf.length
      omega
  | t + 1, c => by
      have h1 : (M.orun A (t + 1) c).buf.length = (M.orun A t (M.ostep A c)).buf.length := rfl
      rw [h1]
      have h2 := orun_buf_len_le M A t (M.ostep A c)
      have h3 := ostep_buf_len_le M A c
      omega

/-! ## §1b 三层 `embR` 不动空间 / 缓冲（整链的枚举段嵌入） -/

/-- 三层 `embR` 不改空间。 -/
theorem emb3_space {Q₁ Q₂ Q₃ Q₄ : Type} (c : OCfg Q₄ (Option Bool)) :
    (OSeq.embR (Q₁ := Q₁) (OSeq.embR (Q₁ := Q₂) (OSeq.embR (Q₁ := Q₃) c))).cfg.space
      = c.cfg.space := rfl

/-- 三层 `embR` 不改缓冲。 -/
theorem emb3_buf {Q₁ Q₂ Q₃ Q₄ : Type} (c : OCfg Q₄ (Option Bool)) :
    (OSeq.embR (Q₁ := Q₁) (OSeq.embR (Q₁ := Q₂) (OSeq.embR (Q₁ := Q₃) c))).buf = c.buf := rfl

/-- 枚举段入口格局：`loopOTM` 在 `inl B.start`、带子 `PL/PH/PR`、**空缓冲**。 -/
abbrev loopEntry {Qb : Type} (B : OTM Qb (Option Bool))
    (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool)) :
    OCfg (Qb ⊕ Fin 6) (Option Bool) :=
  ⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩

/-! ## §2 条目 1：整链缓冲增量界

`chainOTMRaw` 的初缓冲空（`oinit`），所以整跑 `buf.length ≤ T`；
前缀 `prefixTime` 步之后缓冲也是空（`chainOTMRaw_orun_prefix`），
所以更紧地 `buf.length ≤ T - prefixTime` —— 整条链的缓冲增长**全部**发生在枚举段。 -/

/-- **条目 1（`chainOTM_bufBdd` 的 `⊕` 形母版）**：整链缓冲 ≤ 步数。 -/
theorem chainOTMRaw_bufBdd {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (A : List Bool → Bool) (x : List Bool) :
    ∀ T : ℕ,
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).buf.length ≤ T := by
  intro T
  have h := orun_buf_len_le (chainOTMRaw B l m) A T ((chainOTMRaw B l m).oinit x)
  have h0 : ((chainOTMRaw B l m).oinit x).buf.length = 0 := rfl
  rw [h0] at h
  omega

/-- **条目 1（前半段更紧的形态）**：前缀之后，整链缓冲 ≤ 枚举段步数。 -/
theorem chainOTMRaw_bufBdd_prefix {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (hm : 1 ≤ m) (hl : l ≠ []) (A : List Bool → Bool) (x : List Bool) :
    ∀ t : ℕ,
      ((chainOTMRaw B l m).orun A (prefixTime l m x + t)
        ((chainOTMRaw B l m).oinit x)).buf.length ≤ t := by
  intro t
  obtain ⟨PL, PH, PR, hdec⟩ := chainOTMRaw_orun_decomp B l m hm hl A x
  have h := orun_buf_len_le (EnumLoopOracle.loopOTM B) A t (loopEntry B PL PH PR)
  rw [hdec t, emb3_buf]
  simp only [loopEntry, List.length_nil, Nat.zero_add] at h
  exact h

/-- **条目 1（`Fin K` 形，即 `chainOTM_bufBdd`）**：`chainOTM` 整跑缓冲 ≤ 步数。 -/
theorem chainOTM_bufBdd {Qb : Type} [DecidableEq Qb] [Fintype Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (A : List Bool → Bool) (x : List Bool) :
    ∀ T : ℕ,
      ((chainOTM B l m).orun A T ((chainOTM B l m).oinit x)).buf.length ≤ T := by
  intro T
  have h := orun_buf_len_le (chainOTM B l m) A T ((chainOTM B l m).oinit x)
  have h0 : ((chainOTM B l m).oinit x).buf.length = 0 := rfl
  rw [h0] at h
  omega

/-! ## §3 条目 2：三段子机的缓冲恒空（打印机 / 剥段 / 补白）

三段都是 `TM.toOTM` 抬上来的纯 `TM`：`ask := accept`（是停机态，先被 `halted` 分支截住），
`wr := none`。所以它们的**整跑缓冲恒等于入口缓冲**，即入口空则全程空。 -/

/-- 纯 `TM` 抬成 `OTM`：整跑缓冲恒等于入口缓冲。 -/
theorem toOTM_buf_eq {Q : Type} [DecidableEq Q] (Γ : Type) (K : TM Q Γ) (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg Q Γ), (K.toOTM.orun O t c).buf = c.buf
  | 0, c => rfl
  | t + 1, c => by
      have h1 : K.toOTM.orun O (t + 1) c = K.toOTM.orun O t (K.toOTM.ostep O c) := rfl
      rw [h1, toOTM_buf_eq Γ K O t (K.toOTM.ostep O c)]
      unfold OTM.ostep
      split
      · rfl
      · rename_i hnh
        split
        · rename_i ha
          exact absurd ha (fun hc => hnh (Or.inl hc))
        · rename_i ha
          simp [OTM.plain, TM.toOTM]

/-- **条目 2（枚举段）**：内层验证器不写缓冲（`B.wr ≡ none`）⟹ 从空缓冲出发，
`loopOTM` 全程缓冲空。（计数器半边 `wr` 本就 `none`；`ask` 分支把缓冲清空。）

这样 `Bb = 0`，「不查询 oracle 的验证器」这一类见证机的枚举段缓冲账**免费**成立。 -/
theorem loopOTM_buf_nil_of_noWrite {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (hw : ∀ (q : Qb) (g : Option Bool), B.wr q g = none) (A : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg (Qb ⊕ Fin 6) (Option Bool)), c.buf = [] →
      ((EnumLoopOracle.loopOTM B).orun A t c).buf = []
  | 0, c, h => h
  | t + 1, c, h => by
      have h1 : (EnumLoopOracle.loopOTM B).orun A (t + 1) c
          = (EnumLoopOracle.loopOTM B).orun A t ((EnumLoopOracle.loopOTM B).ostep A c) := rfl
      rw [h1]
      refine loopOTM_buf_nil_of_noWrite B hw A t ((EnumLoopOracle.loopOTM B).ostep A c) ?_
      obtain ⟨cfg, buf⟩ := c
      unfold OTM.ostep
      by_cases hh : (EnumLoopOracle.loopOTM B).toTM.halted cfg
      · rw [if_pos hh]; exact h
      · by_cases ha : cfg.state = (EnumLoopOracle.loopOTM B).ask
        · rw [if_neg hh, if_pos ha]; rfl
        · rw [if_neg hh, if_neg ha]
          have hwr : (EnumLoopOracle.loopOTM B).wr cfg.state cfg.head = none := by
            cases hst : cfg.state with
            | inl qb => exact hw qb cfg.head
            | inr qc => exact EnumLoopOracle.loopOTM_wr_inr B qc cfg.head
          simp [OTM.plain, hwr, h]

/-! ## §4 条目 3：组装（前缀空间 + 枚举段空间 + 枚举段缓冲 ⟹ 整链 `space + buf`）

对应 L37 NOTES §5 的三块里的 ①（前缀逐时刻空间，作假设 `Spre`）与 ②（枚举段缓冲，作假设 `Bb`）；
③（步数 ↔ `configCount`）在这里**不需要**：下面给的界对**所有** `T` 成立，
而 `BufBudgetRun` 只查 `t ≤ configCount`，所以对齐是空的。 -/

/-- **条目 3（核心组装）**：给定前缀逐时刻空间 `≤ Spre`、枚举段逐时刻空间 `≤ S`、
枚举段逐时刻缓冲 `≤ Bb`，则整链全程 `space + buf ≤ max (Spre + prefixTime) (max Spre S + Bb)`。 -/
theorem chainOTMRaw_space_add_buf_le {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (hm : 1 ≤ m) (hl : l ≠ []) (A : List Bool → Bool)
    (Spre S Bb : ℕ) (x : List Bool)
    (hpre : ∀ T : ℕ, T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre)
    (hloopS : ∀ (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool)) (t : ℕ),
      ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).cfg.space ≤ S)
    (hloopB : ∀ (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool)) (t : ℕ),
      ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).buf.length ≤ Bb) :
    ∀ T : ℕ,
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space
        + ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).buf.length
        ≤ max (Spre + prefixTime l m x) (max Spre S + Bb) := by
  intro T
  obtain ⟨PL, PH, PR, hdec⟩ := chainOTMRaw_orun_decomp B l m hm hl A x
  rcases Nat.lt_or_ge T (prefixTime l m x) with hlt | hge
  · -- 前缀段：空间 ≤ Spre，缓冲 ≤ T ≤ prefixTime
    have hsp : ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre :=
      hpre T (Nat.le_of_lt hlt)
    have hlen := orun_buf_len_le (chainOTMRaw B l m) A T ((chainOTMRaw B l m).oinit x)
    have h0 : ((chainOTMRaw B l m).oinit x).buf.length = 0 := rfl
    rw [h0] at hlen
    refine le_trans (by omega) (le_max_left _ _)
  · -- 枚举段：三层 `embR` 后就是 `loopOTM` 的空间 + 缓冲
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
    have hEq : ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x))
        = OSeq.embR (OSeq.embR (OSeq.embR
            ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)))) := by
      rw [ht]; exact hdec t
    rw [hEq, emb3_space, emb3_buf]
    have hsp := hloopS PL PH PR t
    have hb := hloopB PL PH PR t
    have hS : S ≤ max Spre S := le_max_right _ _
    refine le_trans (by omega) (le_max_right _ _)

/-! ## §5 穿 `reindex` / `mapSym`：整链界 ⟹ `BufBudgetRun (sliceMachineOracle …)`

`sliceMachineOracle … .M = (chainOTM …).mapSym gammaEquiv`，`chainOTM … = chainOTMRaw …` 的
状态重标。两者都**不动缓冲**（`OCfg.mapSym` / `OCfg.reindex` 逐字保留 `buf`），
也不动 `Cfg.space`（只重标状态名 / 换字母表）。所以整链的 `space + buf` 直接搬过来。 -/

/-- 状态重标：`space` 与缓冲长度都不变。 -/
theorem reindex_space_buf {Q Q' Γ : Type} [DecidableEq Q] [DecidableEq Q']
    (e : Q ≃ Q') (M : OTM Q Γ) (A : List Bool → Bool) (t : ℕ) (x : List Bool) :
    ((M.reindex e).orun A t ((M.reindex e).oinit x)).cfg.space
        = (M.orun A t (M.oinit x)).cfg.space
      ∧ ((M.reindex e).orun A t ((M.reindex e).oinit x)).buf.length
        = (M.orun A t (M.oinit x)).buf.length := by
  rw [OTMProof.reindex_oinit e M x, OTMProof.reindex_orun e M A]
  exact ⟨rfl, rfl⟩

/-- 换字母表不改 `space`。 -/
theorem mapSym_space_eq {Q Γ Γ' : Type} [DecidableEq Q] [Nonempty Γ] [Nonempty Γ']
    (e : Γ → Γ') (c : OCfg Q Γ) : (OCfg.mapSym e c).cfg.space = c.cfg.space := by
  simp [OCfg.mapSym, Cfg.mapSym, Cfg.space]

/-- 换字母表：`space` 与缓冲长度都不变。 -/
theorem mapSym_space_buf {Q Γ Γ' : Type} [DecidableEq Q] [Nonempty Γ] [Nonempty Γ']
    (e : Γ → Γ') (he : Function.Injective e) (M : OTM Q Γ) (A : List Bool → Bool)
    (t : ℕ) (x : List Bool) :
    ((M.mapSym e).orun A t ((M.mapSym e).oinit x)).cfg.space
        = (M.orun A t (M.oinit x)).cfg.space
      ∧ ((M.mapSym e).orun A t ((M.mapSym e).oinit x)).buf.length
        = (M.orun A t (M.oinit x)).buf.length := by
  rw [OTMProof.mapSym_oinit e M x, OTMProof.mapSym_orun e M he A]
  exact ⟨mapSym_space_eq e _, rfl⟩

/-- **条目 4（`BufBudgetRun` 搬运，`Fin K → Fin 3` 形）**：整链 `space + buf ≤ |x|^D + D`
（对所有步数）⟹ `BufBudgetRun (sliceChainOracle B l m) A D`。`d` 取 `D`，显式。 -/
theorem sliceChainOracle_bufBudget {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m D : ℕ) (A : List Bool → Bool)
    (hchain : ∀ (x : List Bool) (T : ℕ),
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space
        + ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).buf.length
          ≤ x.length ^ D + D) :
    BufBudgetRun (sliceChainOracle B l m) A D := by
  intro x t _ht
  simp only [sliceChainOracle, chainOTM]
  obtain ⟨hms, hmb⟩ := mapSym_space_buf gammaEquiv gammaEquiv.injective
    (OTM.reindex (stateEquiv (Qb := Qb) m (l.flatMap CodeBits.unary) l.length)
      (chainOTMRaw B l m)) A t x
  obtain ⟨hrs, hrb⟩ := reindex_space_buf
    (stateEquiv (Qb := Qb) m (l.flatMap CodeBits.unary) l.length) (chainOTMRaw B l m) A t x
  rw [hms, hmb, hrs, hrb]
  exact hchain x t

/-- **条目 4（`sliceMachineOracle` 形）**：同上的结论。 -/
theorem sliceMachineOracle_bufBudget {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m D : ℕ) (A : List Bool → Bool)
    (hchain : ∀ (x : List Bool) (T : ℕ),
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space
        + ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).buf.length
          ≤ x.length ^ D + D) :
    BufBudgetRun (sliceMachineOracle B l m D).M A D :=
  sliceChainOracle_bufBudget B l m D A hchain

/-- **条目 5（打包）**：三段界（前缀空间 `Spre`、枚举段空间 `S`、枚举段缓冲 `Bb`）
+ 一条算术 `hD` ⟹ `BufBudgetRun (sliceMachineOracle B l m D).M A D`。

`d` 的显式下界就写在 `hD` 里：`max (Spre + prefixTime l m x) (max Spre S + Bb) ≤ |x|^D + D`。 -/
theorem sliceMachineOracle_bufBudget_of_segments {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m D : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (Spre S Bb : ℕ)
    (hpre : ∀ (x : List Bool) T, T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre)
    (hloopS : ∀ (x : List Bool) (PL : List (Option Bool)) (PH : Option Bool)
      (PR : List (Option Bool)) (t : ℕ),
      ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).cfg.space ≤ S)
    (hloopB : ∀ (x : List Bool) (PL : List (Option Bool)) (PH : Option Bool)
      (PR : List (Option Bool)) (t : ℕ),
      ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).buf.length ≤ Bb)
    (hD : ∀ x : List Bool,
      max (Spre + prefixTime l m x) (max Spre S + Bb) ≤ x.length ^ D + D) :
    BufBudgetRun (sliceMachineOracle B l m D).M A D :=
  sliceMachineOracle_bufBudget B l m D A (fun x T =>
    le_trans (chainOTMRaw_space_add_buf_le B l m hm hl A Spre S Bb x
      (hpre x) (hloopS x) (hloopB x) T) (hD x))

/-- **条目 5b（`Bb = 0` 的完全形态）**：内层验证器不写缓冲（`B.wr ≡ none`）时，
枚举段缓冲恒空（`Bb = 0` 自动成立），于是只剩两段空间界 + 一条算术 `hD`。 -/
theorem sliceMachineOracle_bufBudget_of_segments_noWrite {Qb : Type} [DecidableEq Qb]
    [Fintype Qb] (B : OTM Qb (Option Bool)) (l : List ℕ) (m D : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (Spre S : ℕ)
    (hw : ∀ (q : Qb) (g : Option Bool), B.wr q g = none)
    (hpre : ∀ (x : List Bool) T, T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre)
    (hloopS : ∀ (x : List Bool) (PL : List (Option Bool)) (PH : Option Bool)
      (PR : List (Option Bool)) (t : ℕ),
      ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).cfg.space ≤ S)
    (hD : ∀ x : List Bool,
      max (Spre + prefixTime l m x) (max Spre S + 0) ≤ x.length ^ D + D) :
    BufBudgetRun (sliceMachineOracle B l m D).M A D :=
  sliceMachineOracle_bufBudget_of_segments B l m D hm hl A Spre S 0 hpre hloopS
    (fun x PL PH PR t => by
      have hz := loopOTM_buf_nil_of_noWrite B hw A t (loopEntry B PL PH PR) rfl
      rw [hz]
      exact Nat.zero_le _)
    hD

end PvsNP

#print axioms PvsNP.ostep_buf_len_le
#print axioms PvsNP.orun_buf_len_le
#print axioms PvsNP.chainOTMRaw_bufBdd
#print axioms PvsNP.chainOTMRaw_bufBdd_prefix
#print axioms PvsNP.chainOTM_bufBdd
#print axioms PvsNP.toOTM_buf_eq
#print axioms PvsNP.loopOTM_buf_nil_of_noWrite
#print axioms PvsNP.chainOTMRaw_space_add_buf_le
#print axioms PvsNP.reindex_space_buf
#print axioms PvsNP.mapSym_space_buf
#print axioms PvsNP.sliceChainOracle_bufBudget
#print axioms PvsNP.sliceMachineOracle_bufBudget
#print axioms PvsNP.sliceMachineOracle_bufBudget_of_segments
#print axioms PvsNP.sliceMachineOracle_bufBudget_of_segments_noWrite
