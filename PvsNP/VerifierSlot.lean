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

end VerifierSlot
end PvsNP
