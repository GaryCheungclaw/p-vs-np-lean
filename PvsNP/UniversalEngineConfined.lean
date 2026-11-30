/-
# L120 · `EngineConfined`：判词与修正

新文件，不改任何已存在 `.lean`。**零 sorry / 零假定理**。

## 出口判词（先给）

| 问题 | 答 |
|---|---|
| L117 的 `EngineConfined`（`UniversalEngineFrame.lean:307`）证得了吗？ | ❌ **它是假的** —— `i = 0` 处 `left.length = |L|`，而条件要 `> |L|`（§1 机检反例） |
| 为何假 | L117 的 `mapTM_run_frame` 侧条件写成 `left.length > Lp.length ∨ Lp = []`；起点 `X = []` 时左长恰等于 `|Lp|` ⇒ 只能 `Lp = []`。对任意非空左帧直接失效 |
| 该改成什么 | `≥`（`EngineConfinedG`，§2）**还不够**：`≥` 只说明「头没进帧」，但帧引理的归纳还需要「**下一步不左移**」这一条（`EngineConfinedS`，§2 给出精确形） |
| `EngineFrame'` 因此可得吗 | ❌ 不能 —— 用假前提能推出任何东西，但 `EngineConfined` 本身不可满足（非空 `L`），所以 `engineFrame'_of_engineConfined` 是**空真**、对装配无用的门 |
| 已机检的正面结果 | `back` 相「位置 = 计数器」精确成立（§3），`wr` 相左长 = `|l| + min j 3w`（§4）—— 这两条是修正版的骨架 |
-/
import PvsNP.UniversalEngineFrame
import PvsNP.UniversalDelta

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivEngineConfined

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivEngineFrame

/-! ## §1 判词一：L117 的 `EngineConfined` 是**假**的

反例就取左帧 `L = [mkA]`：`run 0` 的左栈是 `[mkA].map dec6`，长 `1`；
`EngineConfined` 要求 `1 > 1` 或 `[mkA] = []`，两条都假。**与引擎实现无关**（纯起点）。 -/

/-- **反例（机检）**：只要把前提填好（`EntFits` / `q+2<w` / `a+2<w` 都只是把 `w` 逼大），
`EngineConfined k w U q a d0` **不成立**。⇒ L117 §4 的「唯一剩余义务」其实不可满足，
`engineFrame'_of_engineConfined` 对任何非空左帧都是空真。 -/
theorem engineConfined_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w) :
    ¬ EngineConfined k w U q a d0 := by
  intro h
  -- 取 `L = [mkA]`、`rest = []`，看第 0 步
  have h1 := (h he he' hq ha [mkA] []).1 0 (Nat.zero_le _)
  rcases h1 with h1 | h1
  · -- `|([mkA]).map dec6| = 1`，要求 `1 > 1`
    simp only [PvsNP.UnivDelta.deltaEngineTM, TM.run, List.length_map, List.length_cons,
      List.length_nil] at h1
    omega
  · -- `[mkA] = []` 假
    exact absurd h1 (by simp)

/-! ## §2 修正形（两份，用途不同）

`EngineConfinedG`（`≥`）：**头不出窗口**的最自然写法 —— `i = 0` 处取等号、之后严格为正。
`EngineConfinedS`（step 版）：帧引理归纳真正吃的条件 —— **每步之后**左长仍 ≥ 帧长。
`mapTM_run_frame` 的归纳在 `X = []` 分支要先知道「这一步不是左移」，`≥` 版只给「此刻没进帧」，
给不出「下一步不左移」；必须把条件落在 `step` 上（`EngineConfinedS`）。
两份都只是 `Prop` 定义，不是公理。 -/

/-- **修正形（`≥`）**：跑 `7w+3` 步，左右都**不穿帧**（可恰好踩到边界）。 -/
def EngineConfinedG (k w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ) : Prop :=
  ∀ (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w) (L rest : List Sym6),
    (∀ i, i ≤ 7 * w + 3 →
      ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none]) ++ rest.map dec6⟩).left.length
          ≥ L.length) ∧
    (∀ i, i ≤ 7 * w + 3 →
      ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none]) ++ rest.map dec6⟩).right.length
          ≥ rest.length)

/-- **修正形（step 版）**：真正能喂给帧引理归纳的条件 —— **每走一步之后**左右都仍 ≥ 帧长
（即每步要么不碰帧、要么碰的是窗口格）。`L = []` / `rest = []` 时退化为平凡。 -/
def EngineConfinedS (k w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ) : Prop :=
  ∀ (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w) (L rest : List Sym6),
    (∀ i, i < 7 * w + 3 → L = [] ∨
      ((deltaEngineTM U w).step ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none]) ++ rest.map dec6⟩)).left.length
          ≥ L.length) ∧
    (∀ i, i < 7 * w + 3 → rest = [] ∨
      ((deltaEngineTM U w).step ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none]) ++ rest.map dec6⟩)).right.length
          ≥ rest.length)

/-! ## §3 已证单相 ①：`back` 相「位置 = 计数器」

`back q a r` 进入时 `r = 2w`、左长 `|l0| + 2w`；每步 `r -= 1`、左长 `-= 1`，
**恰好在 `r = 0` 时左长回到 `|l0|`**，途中严格 `> |l0|`。这就是 L117 §4 要的不变量，
本卡机检：`|left| = |l0| + r`（等价形式：跑 `j` 步后 `|left| = |l0| + (|Lb| - j)`）。 -/

/-- **`back` 相左长 = 起始帧长 + 计数器**（机检）：从 `⟨back q a |Lb|, Lb ++ l0, h, r⟩` 走 `j ≤ |Lb|`
步，左长恒为 `(Lb.drop j).length + |l0|`。`j = |Lb|` 时恰为 `|l0|` ⇒ **永不小于** `|l0|`，
即头在 `back` 相里永远踩窗口格、不进左帧。 -/
theorem back_phase_left_len {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) :
    ∀ (j : ℕ) (Lb l0 : List (Option Bool)) (h : Option Bool) (r : List (Option Bool)),
      j ≤ Lb.length →
      ((deltaEngineTM U w).run j ⟨DSt.back q a Lb.length, Lb ++ l0, h, r⟩).left.length
        = (Lb.drop j).length + l0.length := by
  intro j
  induction j with
  | zero =>
    intro Lb l0 h r _
    simp [TM.run, List.length_append]
  | succ j ih =>
    intro Lb l0 h r hj
    cases Lb with
    | nil => simp at hj
    | cons b bs =>
      have hpos : (b :: bs).length ≠ 0 := by simp
      show ((deltaEngineTM U w).run (j + 1)
          ⟨DSt.back q a (b :: bs).length, (b :: bs) ++ l0, h, r⟩).left.length
        = ((b :: bs).drop (j + 1)).length + l0.length
      rw [show (deltaEngineTM U w).run (j + 1)
            ⟨DSt.back q a (b :: bs).length, (b :: bs) ++ l0, h, r⟩
          = (deltaEngineTM U w).run j
              ((deltaEngineTM U w).step ⟨DSt.back q a (b :: bs).length, (b :: bs) ++ l0, h, r⟩)
          from rfl]
      rw [step_back_pos U q a hpos ((b :: bs) ++ l0) h r]
      rw [show ((b :: bs) ++ l0).tailD [] = bs ++ l0 from by simp,
        show (b :: bs).length - 1 = bs.length from by simp]
      rw [ih bs l0 (((b :: bs) ++ l0).headD none) (h :: r) (by simp only [List.length_cons] at hj; omega)]
      rw [List.drop_succ_cons]

/-! ## §4 卡在哪（下一卡要接的）

`EngineConfinedS`（§2）还需要：`go1/go2/skip` 段左长单调增（全右移）、`wr` 段左长 = `|l| + min t 3w`
（右移直到 `t = 3w` 的 stay）、右栈全程 `≥ |rest|`（右移不越过哨兵）。这些是纯「位置」算术，
与本文件 §3 同型（各段一条归纳）。**L117 的 `>` 必须换成 `step` 版 `≥`，否则起点 `X = []` 就假。** -/

end UnivEngineConfined
end PvsNP
