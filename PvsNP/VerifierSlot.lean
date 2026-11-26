import PvsNP.SpaceDeciderInst
import PvsNP.EnumCandLen
import PvsNP.OracleAsk

/-!
# 内层槽位参数化：把 `chainDecider` 的 `Bpar` 换成一个参数

`PvsNP/SpaceDeciderInst.lean` 把整链包成了 `SpaceDecider`，但内层机是写死的 `Bpar`
（奇偶玩具）。本文件做两件事：

1. **把差距钉死**（§1）：`sliceLang j q` 的判定器需要内层机交出什么，逐条写成
   `def` / `Prop`（不证）；
2. **把内层机变成参数**（§2–§4）：`chainDeciderGen B T slot : SpaceDecider`，其中
   `B` 任意、`slot : InnerSlot` 是它的接口数据。证明：

   * 状态数 `k` 只依赖 `Fintype.card Qb`（内层机的**状态数**这一个数）；
   * 整链空间界 `2·(|x|+1)` **完全不依赖内层机**（连它的状态数都不用）——
     因为单带 TM 空间沿 run 单调（`run_space_le_of_final`），终点格局是
     `homeBlanks B.accept s₀ 1`，格数只由候选长 `m` 定；内层机「出口带子 = 入口带子」
     这条接口已经隐含「它中途不可能长带子」；
   * 步数账只经**每轮步数 `b`** 依赖内层机。

于是「换内层机」= 填 `Fintype.card Qb`、`b` 两个数 + 交给 `RoundDecides`，
不用重造整条链。

判据：零 sorry / 零 admit；公理只有 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP
namespace VerifierSlot

open PvsNP.EnumChain PvsNP.EnumLoop PvsNP.Count PvsNP.SDInst

variable {Qb : Type} [Fintype Qb] [DecidableEq Qb]

/-! ## 1. 差距：`sliceLang` 的内层机 vs `Bpar`（逐条，不证）

`sliceLang j q = {x | ∃ y, |y| = q.eval |x| ∧ y ∈ relativeLang j}`，
`relativeLang j` = `enumDecider j` 在 `upspaceOracle` 下接受的那些串。 -/

/-- **(V1) 「候选判定集」**：`B` 在长度 `m` 的候选上逐字判定集合 `R`。

这是内层机唯一需要的**语义**接口：每个候选干净停机（出口带子与入口逐字相同）、
停机前不碰 accept/reject、且停在哪一侧由 `s ∈ R` 决定。`Bpar` 填的是
「`R` = 偶候（`parFrom false s = false`）」，真验证器要填
「`R` = `{y | |y| = m ∧ y ∈ relativeLang j}`」。 -/
def RoundDecides (B : TM Qb (Option Bool)) (R : Set (List Bool)) (b : ℕ) : Prop :=
  ∀ s : List Bool,
    (∃ t, t ≤ b ∧ B.run t (homeBlanks B.start s 1) = homeBlanks B.accept s 1 ∧ s ∈ R ∧
      ∀ i < t, (B.run i (homeBlanks B.start s 1)).state ≠ B.accept ∧
               (B.run i (homeBlanks B.start s 1)).state ≠ B.reject) ∨
    (∃ t, t ≤ b ∧ B.run t (homeBlanks B.start s 1) = homeBlanks B.reject s 1 ∧ s ∉ R ∧
      ∀ i < t, (B.run i (homeBlanks B.start s 1)).state ≠ B.accept ∧
               (B.run i (homeBlanks B.start s 1)).state ≠ B.reject)

/-- **(V2) oracle 应答**（自指那一格）：`enumDecider j` 是带 `ask` 的 OTM，
它的转移依赖 `upspaceOracle` 的答案。所以真内层机必须在收到查询缓冲 `w` 时
自己算出 `upspaceOracle w` —— 而 `upspaceOracle (tagEncode i z)` 是「第 `i` 台
space 机在 `z` 上的接受性」，即要**跑子 `SpaceDecider`**。

`Bpar` 是纯 `TM`，没有 `ask` 通道，所以它不是、也不可能是这台机器。
这一条写成 `Prop`（不证）：存在一台不带 oracle 的机器，逐点复现 `upspaceOracle`。 -/
def AnswersOracleSlot : Prop :=
  ∃ (k m : ℕ) (N : TM (Fin k) (Fin m)) (D : ℕ),
    ∀ w : List Bool, ∃ c, N.runInSpace (w.length ^ D + D) (configCount k m (w.length ^ D + D))
        (N.init w) = some c ∧
      ((c.state = N.accept ∧ upspaceOracle w = true) ∨
       (c.state = N.reject ∧ upspaceOracle w = false))

/-- **(V3) 候选枚举对齐**：`sliceLang` 的 `∃ y` 只在长度 `m = q.eval |x|` 的串上；
`loopTM` 经 `incN` 枚举的正是 `2^m` 个长度 `m` 的位串。所以「候选集合 = `{0,1}^m`」
这一条是**已证**的（`incN` 的长度账 `incN_length`、枚举完全性），不是缺口。 -/
theorem candidate_enum_aligned (m : ℕ) (s : List Bool) (k : ℕ)
    (hk : incN k (List.replicate m false) = some s) : s.length = m := by
  have := incN_length k (List.replicate m false) s hk
  simpa using this

/-- **(V4) 铺带**（已知缺口，`NOTES_CHAIN_TM.md` §5 第 3 条）：本文件的
`chainDeciderGen` 只对 `encInput m tab 0^m` 形的输入有语义；`∃ s : SpaceDecider` 要判
**任意** `x`，`m := q.eval |x|` 得现算、带子得现铺。这里只把「铺成的带子长度对」写成形状
（占用的格数 = 目标编码的长度），不碰机器本身。这一条与内层机无关。 -/
def PadsTo (l : List ℕ) (mOf : List Bool → ℕ) : Prop :=
  ∃ (k m : ℕ) (N : TM (Fin k) (Fin m)) (D : ℕ),
    ∀ x : List Bool, ∃ c,
      N.runInSpace (x.length ^ D + D) (configCount k m (x.length ^ D + D)) (N.init x) = some c ∧
      c.state = N.accept ∧
      c.space = (encInput (mOf x) (l.flatMap CodeBits.unary)
        (List.replicate (mOf x) false)).length

/-- **`Bpar` 与 (V1) 的真值不是一回事**（可证的分离）：`Bpar` 的候选判定集是
「偶候」，而它跟 `relativeLang j` 无关。这里只把「`Bpar` 接受集 = 偶候」写成
一条**判据**，指出它跟 `sliceLang` 的集合不是同一个。 -/
def BparSet : Set (List Bool) := {s | parFrom false s = false}

/-- (V1)+(V2)+(V4) 三条合起来才是 109 行要的机器；`Bpar` 只满足 (V1) 的一个**特例**。 -/
def SliceInnerSpec (j : ℕ) (b : ℕ) : Prop :=
  ∃ (Qb' : Type) (_ : Fintype Qb') (_ : DecidableEq Qb') (B : TM Qb' (Option Bool)),
    B.blank = none ∧ B.reject ≠ B.accept ∧ B.start ≠ B.accept ∧ B.start ≠ B.reject ∧
    RoundDecides B {s | s ∈ relativeLang j} b

/-! ## 2. 状态数只依赖内层机的**状态数** -/

/-- **状态数公式**：`chainTM B T` 的状态集是 `Fin (T+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))`，
其基数 = `T + 16 + Fintype.card Qb`。只依赖内层机的状态数 `Fintype.card Qb`（外加外层
段长 `T`）。 -/
theorem chainStateCardGen (T : ℕ) :
    Fintype.card (Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) = T + 16 + Fintype.card Qb := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  simp only [Fintype.card_fin]
  omega

/-- 换标签：链机状态集 → `Fin (T + 16 + card Qb)`（`Fintype.equivFinOfCardEq`，不自造编号）。 -/
noncomputable def chainStateEquivGen (T : ℕ) :
    (Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) ≃ Fin (T + 16 + Fintype.card Qb) :=
  Fintype.equivFinOfCardEq (chainStateCardGen (Qb := Qb) T)

/-- **参数化的 `Fin 3` 链机**：`reindex` 换状态标签 + `mapSym` 换符号。`B` 任意。 -/
noncomputable def chainFinTMGen (B : TM Qb (Option Bool)) (T : ℕ) :
    TM (Fin (T + 16 + Fintype.card Qb)) (Fin 3) :=
  ((EnumChain.chainTM B T).reindex (chainStateEquivGen T)).mapSym (optBoolToFin (le_refl 3))

/-- **换字母表不改判定**（同一个 `S`、同一个 `configCount (T+16+card Qb) 3 S`）。 -/
theorem chainFinTMGen_acceptsInSpaceBound (B : TM Qb (Option Bool)) (T : ℕ)
    (x : List Bool) (S : ℕ) :
    (chainFinTMGen B T).acceptsInSpaceBound x S
        (configCount (T + 16 + Fintype.card Qb) 3 S)
      = (EnumChain.chainTM B T).acceptsInSpaceBound x S
          (configCount (T + 16 + Fintype.card Qb) 3 S) := by
  unfold chainFinTMGen
  rw [acceptsInSpaceBound_toFin (le_refl 3)
    ((EnumChain.chainTM B T).reindex (chainStateEquivGen T)) x S
    (configCount (T + 16 + Fintype.card Qb) 3 S)]
  exact TM.acceptsInSpaceBound_reindex (chainStateEquivGen T) (EnumChain.chainTM B T)
    x S (configCount (T + 16 + Fintype.card Qb) 3 S)

/-! ## 3. 内层槽位 + 参数化的 `SpaceDecider` -/

/-- **内层槽位**：整链唯一要求内层机交出的**接口数据**（全是内层机自己的停机/地带约定，
没有一条是「真机存在」的假设）。语义（`RoundDecides`）与步数（`b`）在用的地方单独传入。 -/
structure InnerSlot (B : TM Qb (Option Bool)) where
  hblank : B.blank = none
  hne : B.reject ≠ B.accept
  hsA : B.start ≠ B.accept
  hsR : B.start ≠ B.reject

/-- **参数化的 `SpaceDecider`**：`k = T+16+card Qb`、`m = 3`、`M = chainFinTMGen B T`、
`d = 3`。四个字段里**只有 `k` 依赖内层机**（经 `Fintype.card Qb`），`d = 3` 是空间账
`2(|x|+1) ≤ |x|³+3` 给的（`two_mul_add_le`），**与内层机无关**。 -/
noncomputable def chainDeciderGen (B : TM Qb (Option Bool)) (T : ℕ) : SpaceDecider where
  k := T + 16 + Fintype.card Qb
  m := 3
  M := chainFinTMGen B T
  d := 3

@[simp] theorem chainDeciderGen_k (B : TM Qb (Option Bool)) (T : ℕ) :
    (chainDeciderGen B T).k = T + 16 + Fintype.card Qb := rfl
@[simp] theorem chainDeciderGen_m (B : TM Qb (Option Bool)) (T : ℕ) :
    (chainDeciderGen B T).m = 3 := rfl
@[simp] theorem chainDeciderGen_d (B : TM Qb (Option Bool)) (T : ℕ) :
    (chainDeciderGen B T).d = 3 := rfl
@[simp] theorem chainDeciderGen_M (B : TM Qb (Option Bool)) (T : ℕ) :
    (chainDeciderGen B T).M = chainFinTMGen B T := rfl

/-- 语义（一般形式）：`chainDeciderGen B T` 的 `acceptsInSpace` = 整链在同一个 `S`、
`configCount (T+16+card Qb) 3 S` 步上的判定。对**任意** `B`。 -/
theorem chainDeciderGen_acceptsInSpace_eq (B : TM Qb (Option Bool)) (T : ℕ)
    (x : List Bool) (S : ℕ) :
    acceptsInSpace (chainDeciderGen B T).M x S
      = (EnumChain.chainTM B T).acceptsInSpaceBound x S
          (configCount (T + 16 + Fintype.card Qb) 3 S) :=
  chainFinTMGen_acceptsInSpaceBound B T x S

/-! ## 4. 走到接受态（`B` 任意，前提全是内层机的逐轮数据） -/

/-- **整链在 `shift + 1 + (2m+2)+1+K` 步停在接受态**。与 `SDInst.chainTM_run_accept_at_halt`
同构，但把 `Bpar` 的停机定理换成逐轮的 `AcceptRound` / `RejectRound` 数据。 -/
theorem chainTM_run_accept_of_rounds (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (slot : InnerSlot B) {b k₀ : ℕ} {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    (hacc : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      AcceptRound B b 1 sj)
    (hrej : RejectRound B b 1 s₀) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      ((EnumChain.chainTM B l.length).run
        (((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1 + K))
        ((EnumChain.chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
      = (EnumChain.chainTM B l.length).accept := by
  obtain ⟨K, hK, -, hrun, hnh⟩ :=
    loop_found_blanks_rounds B slot.hblank slot.hne slot.hsA slot.hsR hs₀ hacc hrej
  refine ⟨K, hK, ?_⟩
  have hbl : (closeTM B).blank = none := by simp [closeTM, TM.seq, padBlankTM]
  have hrep : List.replicate m false = false :: List.replicate (m - 1) false :=
    replicate_false_cons hm
  -- ① `closeTM` 从理想入口跑到 `seqWrap (homeBlanks (Sum.inr 4) s₀ 1)`
  have hclose0 : (closeTM B).run ((2 * m + 2) + 1 + K)
      ((closeTM B).init (List.replicate m false)) =
        seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inr 4) s₀ 1) :=
    closeTM_run_from_handoff B hm (homeBlanks (Sum.inr 4) s₀ 1) hrun
      (fun i hi => by
        have h := hnh i hi
        intro hc
        exact h (Or.inr hc))
  have hclose : (closeTM B).run ((2 * m + 2) + 1 + K)
      ((closeTM B).init (false :: List.replicate (m - 1) false)) =
        seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inr 4) s₀ 1) := by
    rw [← hrep]
    exact hclose0
  -- ② 那一步的状态就是 `(closeTM B).accept`
  have hcst : (seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inr 4) s₀ 1) :
      Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)).state =
        (Sum.inr (Sum.inr (4 : Fin 6)) : Fin 4 ⊕ (Qb ⊕ Fin 6)) := by
    rw [seqWrap_state]
    rfl
  -- ③ 剥段 ▸ 交接的逐字格局，再换成真入口，再接 `closeTM` 那段
  have hstrip := stripClose_run B m hm l hl a as false (List.replicate (m - 1) false) htab
    ((2 * m + 2) + 1 + K)
  rw [hrep]
  rw [show EnumChain.chainTM B l.length = stripCloseTM B l.length from rfl]
  rw [hstrip]
  rw [strip_exit_run_state B hbl m l false (List.replicate (m - 1) false)
    ((2 * m + 2) + 1 + K)]
  rw [hclose, hcst]
  exact (chainTM_accept B l.length).symm

/-! ## 5. 空间账 ⇒ 「接受 + 全程 `2(|x|+1)`」一束（`B` 任意） -/

/-- **接受 + 全程空间一束**：整链跑到接受那个时刻，同时给出全程格数 `≤ 2·(|x|+1)`。
前提全是内层机的逐轮数据（`AcceptRound` / `RejectRound`），`B` 任意。 -/
theorem chainGen_accept_and_space (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (slot : InnerSlot B) {b k₀ : ℕ} {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    (hacc : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      AcceptRound B b 1 sj)
    (hrej : RejectRound B b 1 s₀) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      ((EnumChain.chainTM B l.length).run
        (((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1 + K))
        ((EnumChain.chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
      = (EnumChain.chainTM B l.length).accept ∧
      ∀ i ≤ ((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1 + K),
        ((EnumChain.chainTM B l.length).run i
          ((EnumChain.chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  obtain ⟨K, hK, -, hrun, hnh⟩ :=
    loop_found_blanks_rounds B slot.hblank slot.hne slot.hsA slot.hsR hs₀ hacc hrej
  refine ⟨K, hK, ?_⟩
  have hbl : (closeTM B).blank = none := by simp [closeTM, TM.seq, padBlankTM]
  have hrep : List.replicate m false = false :: List.replicate (m - 1) false :=
    replicate_false_cons hm
  -- ### 空间：枚举段终点 `≤ m+2`，再由 `closeTM_loop_phase_space_le` + §4 的 `chainTM_space_le`
  have hlen : s₀.length = m := by
    have := incN_length k₀ (List.replicate m false) s₀ hs₀
    simpa using this
  have hsne : s₀ ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen; omega
  have hsp : ∀ i ≤ K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 2 := by
    have hfin : ((loopTM B).run K
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 2 := by
      rw [hrun, homeBlanks_space_any _ hsne, hlen]
    exact run_space_le_of_final (loopTM B) _ hfin
  have hstate : ((EnumChain.chainTM B l.length).run
      (((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1 + K))
      ((EnumChain.chainTM B l.length).init
        (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
      = (EnumChain.chainTM B l.length).accept := by
    have hclose0 : (closeTM B).run ((2 * m + 2) + 1 + K)
        ((closeTM B).init (List.replicate m false)) =
          seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inr 4) s₀ 1) :=
      closeTM_run_from_handoff B hm (homeBlanks (Sum.inr 4) s₀ 1) hrun
        (fun i hi => by
          have h := hnh i hi
          intro hc
          exact h (Or.inr hc))
    have hclose : (closeTM B).run ((2 * m + 2) + 1 + K)
        ((closeTM B).init (false :: List.replicate (m - 1) false)) =
          seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inr 4) s₀ 1) := by
      rw [← hrep]
      exact hclose0
    have hcst : (seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inr 4) s₀ 1) :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)).state =
          (Sum.inr (Sum.inr (4 : Fin 6)) : Fin 4 ⊕ (Qb ⊕ Fin 6)) := by
      rw [seqWrap_state]
      rfl
    have hstrip := stripClose_run B m hm l hl a as false (List.replicate (m - 1) false) htab
      ((2 * m + 2) + 1 + K)
    rw [hrep]
    rw [show EnumChain.chainTM B l.length = stripCloseTM B l.length from rfl]
    rw [hstrip]
    rw [strip_exit_run_state B hbl m l false (List.replicate (m - 1) false)
      ((2 * m + 2) + 1 + K)]
    rw [hclose, hcst]
    exact (chainTM_accept B l.length).symm
  have hspace : ∀ i ≤ ((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1 + K),
      ((EnumChain.chainTM B l.length).run i
        ((EnumChain.chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
    have hmain := chainTM_space_le_accept B m hm l hl a as htab (K := K)
      (fun i hi => by have := hsp i hi; omega) hnh
    intro i hi
    exact hmain i hi
  exact ⟨hstate, hspace⟩

/-! ## 6. 步数预算：只经每轮步数 `b` 依赖内层机 -/

/-- `4·n ≤ 4^n`（`n ≥ 1`）。 -/
theorem four_mul_le_four_pow : ∀ n : ℕ, 1 ≤ n → 4 * n ≤ 4 ^ n
  | 0, h => absurd h (by omega)
  | 1, _ => by norm_num
  | (k + 2), _ => by
    have ih : 4 * (k + 1) ≤ 4 ^ (k + 1) := four_mul_le_four_pow (k + 1) (by omega)
    have hstep : 4 ^ (k + 2) = 4 ^ (k + 1) * 4 := by ring
    have h4 : 4 ≤ 4 ^ (k + 1) := by
      calc 4 = 4 ^ 1 := rfl
        _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hgoal : 4 * (k + 2) = 4 * (k + 1) + 4 := by ring
    rw [hgoal, hstep]
    nlinarith [ih, h4]

/-- `n + 2 ≤ 2^n`（`n ≥ 2`）。 -/
theorem n_add_two_le_two_pow : ∀ n : ℕ, 2 ≤ n → n + 2 ≤ 2 ^ n
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by norm_num
  | (k + 3), _ => by
    have ih : k + 2 + 2 ≤ 2 ^ (k + 2) := n_add_two_le_two_pow (k + 2) (by omega)
    have hstep : 2 ^ (k + 3) = 2 ^ (k + 2) * 2 := by ring
    rw [hstep]
    nlinarith [ih]

/-- **步数预算（与内层机无关的纯算术）**：若每轮步数 `b + 2m + 7 ≤ 2^n`，则整链跑到
接受那个时刻 `≤ configCount k 3 (n³+3)`。这里 `k` 只需 `≥ 1`，`b` 是内层机的唯一入口。 -/
theorem budget_gen {m n b Kc k₀ k L : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hL : (m + 1) + L + m = n) (hk₀ : k₀ < 2 ^ m)
    (hb : b + 2 * m + 7 ≤ 2 ^ n)
    (hK : Kc ≤ k₀ * (b + 2 * m + 7) + b + 1) :
    ((m + 1) + L) + 1 + ((2 * m + 2) + 1 + Kc) ≤ configCount k 3 (n ^ 3 + 3) := by
  have hn : 3 ≤ n := by
    have h : n = m + 1 + L + m := hL.symm
    omega
  unfold configCount
  have hmn : m ≤ n := by omega
  -- 左边化成 n + m + 4 + Kc
  have hleft : ((m + 1) + L) + 1 + ((2 * m + 2) + 1 + Kc) = n + m + 4 + Kc := by omega
  rw [hleft]
  -- `k₀·(b+2m+7) ≤ 2^m·2^n ≤ 4^n`，`b+1 ≤ 2^n`
  have h4n : 2 ^ m * 2 ^ n ≤ 4 ^ n := by
    calc 2 ^ m * 2 ^ n = 2 ^ (m + n) := (pow_add 2 m n).symm
      _ ≤ 2 ^ (n + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 ^ n := by
          calc 2 ^ (n + n) = 2 ^ n * 2 ^ n := pow_add 2 n n
            _ = (2 * 2) ^ n := (mul_pow 2 2 n).symm
            _ = 4 ^ n := by norm_num
  have hKe : k₀ * (b + 2 * m + 7) ≤ 4 ^ n :=
    le_trans (Nat.mul_le_mul (by omega : k₀ ≤ 2 ^ m) hb) h4n
  have hbe : b + 1 ≤ 2 ^ n := by omega
  have hpow2 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (show (2:ℕ) ≤ 4 by norm_num) n
  have hKc : Kc ≤ 2 * 4 ^ n := by omega
  -- `n + m + 4 ≤ 2·4^n`
  have hnm : n + m + 4 ≤ 2 * 4 ^ n := by
    have h1 : n + 2 ≤ 2 ^ n := n_add_two_le_two_pow n (by omega)
    nlinarith
  -- 汇总
  have hS : n ≤ n ^ 3 + 3 := by
    have h : n ≤ n ^ 3 := by
      have h2 := Nat.pow_le_pow_right (show 1 ≤ n by omega) (show 1 ≤ 3 by norm_num)
      simpa using h2
    exact Nat.le_trans h (Nat.le_add_right _ 3)
  have h4S : 4 ^ n ≤ 4 ^ (n ^ 3 + 3) := Nat.pow_le_pow_right (by norm_num) hS
  have hcoef : 4 ≤ k * (n ^ 3 + 3 + 1) := by
    have h1 : 4 ≤ n ^ 3 + 3 + 1 := by
      have := Nat.one_le_pow 3 n (by omega)
      omega
    nlinarith
  have hstep1 : n + m + 4 + Kc ≤ 4 * 4 ^ n := by omega
  have hstep2 : 4 * 4 ^ n ≤ 4 * 4 ^ (n ^ 3 + 3) := Nat.mul_le_mul_left 4 h4S
  have hstep3 : 4 * 4 ^ (n ^ 3 + 3) ≤ k * (n ^ 3 + 3 + 1) * 4 ^ (n ^ 3 + 3) :=
    Nat.mul_le_mul_right _ hcoef
  have hcomb : n + m + 4 + Kc ≤ k * (n ^ 3 + 3 + 1) * 4 ^ (n ^ 3 + 3) :=
    le_trans hstep1 (le_trans hstep2 hstep3)
  have h4eq : (3 + 1 : ℕ) ^ (n ^ 3 + 3) = 4 ^ (n ^ 3 + 3) := by norm_num
  rw [h4eq]
  omega

/-! ## 7. 落地：`chainDeciderGen` 在 `|x|³+3` 空间内接受（`B` 任意） -/

/-- **主定理（参数化）**：对**任意**内层机 `B`，只要它交出 `InnerSlot` + 逐轮数据
（`AcceptRound` / `RejectRound`）+ 每轮步数 `b + 2m + 7 ≤ 2^|x|`，
`chainDeciderGen B l.length` 就在 `|x|³+3` 空间内接受真输入 `encInput m tab 0^m`。

**这里没有一条「真内层机存在」的假设**：`b`、`k₀`、`s₀` 都是数据；
`k = l.length + 16 + card Qb`。 -/
theorem chainDeciderGen_acceptsInSpace (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (slot : InnerSlot B) {b k₀ : ℕ} {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    (hacc : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      AcceptRound B b 1 sj)
    (hrej : RejectRound B b 1 s₀)
    (hb : b + 2 * m + 7 ≤
      2 ^ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length) :
    acceptsInSpace (chainDeciderGen B l.length).M
      (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))
      ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ 3 + 3) = true := by
  set x := encInput m (l.flatMap CodeBits.unary) (List.replicate m false) with hx
  obtain ⟨K, hK, hstate, hspace⟩ := chainGen_accept_and_space B m hm l hl a as htab slot hs₀ hacc hrej
  -- ### 长度 + `k ≥ 1`
  have hxl : x.length = ((m + 1) + (l.sum + l.length)) + m := by
    rw [hx, encInput_length]
    have htab' : (l.flatMap CodeBits.unary).length = l.sum + l.length := by
      rw [← encNats_eq_flatMap]
      exact encNats_length l
    rw [htab']
    simp only [List.length_replicate]
  have hk : 1 ≤ l.length + 16 + Fintype.card Qb := by omega
  -- ### `k₀ < 2^m`（从 `incN` 的数值账推）
  have hlen : s₀.length = m := by
    have := incN_length k₀ (List.replicate m false) s₀ hs₀
    simpa using this
  have hk₀ : k₀ < 2 ^ m := by
    have h1 : b2n s₀ = b2n (List.replicate m false) + k₀ := b2n_incN k₀ _ _ hs₀
    rw [b2n_replicate_false] at h1
    have h2 : b2n s₀ < 2 ^ s₀.length := b2n_lt s₀
    rw [hlen] at h2
    omega
  -- ### 步数预算
  have hbudget : ((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1 + K) ≤
      configCount (l.length + 16 + Fintype.card Qb) 3 (x.length ^ 3 + 3) :=
    budget_gen (m := m) (n := x.length) (b := b) (Kc := K) (k₀ := k₀)
      (k := l.length + 16 + Fintype.card Qb) (L := l.sum + l.length)
      hm hk (by rw [hxl]) hk₀ (show b + 2 * m + 7 ≤ 2 ^ x.length from hb) hK
  -- ### 空间：`2(|x|+1) ≤ |x|³+3`
  have hsp2 : ∀ i ≤ ((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1 + K),
      ((EnumChain.chainTM B l.length).run i
        ((EnumChain.chainTM B l.length).init x)).space ≤ x.length ^ 3 + 3 := by
    intro i hi
    have h1 : ((EnumChain.chainTM B l.length).run i
        ((EnumChain.chainTM B l.length).init x)).space ≤ 2 * (x.length + 1) := by
      have h := hspace i hi
      rw [pow_one] at h
      exact h
    have h2 : 2 * (x.length + 1) ≤ x.length ^ 3 + 3 := two_mul_add_le x.length
    omega
  -- ### 外推到 `configCount` 步
  have hhalt : (EnumChain.chainTM B l.length).halted
      ((EnumChain.chainTM B l.length).run
        (((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1 + K))
        ((EnumChain.chainTM B l.length).init x)) := Or.inl hstate
  have hspT : ∀ i ≤ configCount (l.length + 16 + Fintype.card Qb) 3 (x.length ^ 3 + 3),
      ((EnumChain.chainTM B l.length).run i ((EnumChain.chainTM B l.length).init x)).space
        ≤ x.length ^ 3 + 3 :=
    HaltBound.space_le_of_halted_run (EnumChain.chainTM B l.length) hhalt
      (hsp2 _ le_rfl)
  have hstT : ((EnumChain.chainTM B l.length).run
      (configCount (l.length + 16 + Fintype.card Qb) 3 (x.length ^ 3 + 3))
      ((EnumChain.chainTM B l.length).init x)).state = (EnumChain.chainTM B l.length).accept := by
    rw [HaltBound.run_eq_of_halted_run (EnumChain.chainTM B l.length) hhalt hbudget]
    exact hstate
  -- ### 收口
  rw [chainDeciderGen_acceptsInSpace_eq]
  exact acceptsInSpaceBound_of_run (EnumChain.chainTM B l.length) x _ _ hspT hstT

/-! ## 8. 自检：`B := Bpar` 时参数化版退化成 §9 那台玩具机 -/

/-- **一致性自检**：`Bpar : TM (Fin 7) (Option Bool)`，所以
`chainDeciderGen Bpar l.length` 的 `k = l.length + 16 + 7 = l.length + 23`，与
`SDInst.chainDecider l` 的 `k` **逐字相同**。即：参数化版确实包含了原来那台写死的玩具机。 -/
theorem chainDeciderGen_Bpar_k (l : List ℕ) :
    (chainDeciderGen (Qb := Fin 7) Bpar l.length).k = (SDInst.chainDecider l).k := by
  simp [chainDeciderGen, SDInst.chainDecider]

/-! ## 9. 公理审计 -/

#print axioms PvsNP.VerifierSlot.chainStateCardGen
#print axioms PvsNP.VerifierSlot.chainFinTMGen_acceptsInSpaceBound
#print axioms PvsNP.VerifierSlot.chainDeciderGen
#print axioms PvsNP.VerifierSlot.chainTM_run_accept_of_rounds
#print axioms PvsNP.VerifierSlot.chainGen_accept_and_space
#print axioms PvsNP.VerifierSlot.four_mul_le_four_pow
#print axioms PvsNP.VerifierSlot.n_add_two_le_two_pow
#print axioms PvsNP.VerifierSlot.budget_gen
#print axioms PvsNP.VerifierSlot.chainDeciderGen_acceptsInSpace
#print axioms PvsNP.VerifierSlot.chainDeciderGen_Bpar_k

end VerifierSlot
end PvsNP

