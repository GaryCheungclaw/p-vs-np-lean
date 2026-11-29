/-
# L36 · 切片链换成有限状态打印机（`Fin K` 形态）

## 要解决的问题（L26 机检发现）

`PvsNP/SliceFamilyAssembly.lean` 的 `sliceChainTM` 用的是
`UnaryPrinter.encInputTM`（状态集 `UnaryPrinter.St`），而 `St` 带
`writeR (r : List Bool)`，**无限**（`St_infinite`），所以这条链搬不进
`OracleP` / `SliceMachine.M : OTM (Fin k) (Fin m)`。

L35（`UnaryPrinterFin2.lean`）已把打印机换成 `encInputTMF m tab`：
`TM (StFin (encWord m tab).length) (Option Bool)`，状态集 `Fin K`，
`K = 4m + 2|tab| + 8`，出口带形 / 空间界 / 首次接受时刻与旧机逐字同形。

本文件把**整条切片链**换成有限状态版，且**不改任何已存在 `.lean`**：

| 名字 | 内容 |
|---|---|
| `stateCard` / `stateCard_eq` | 整链状态数 `K` 的显式值 |
| `stateEquiv` | `Fin A ⊕ (Fin (T+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) ≃ Fin K` |
| `sliceChainTMRaw` | 有限打印机的复合机（`Fin K` 之前的中间形态）|
| `sliceChainTMF` | **状态集 `Fin K`** 的整链 |
| `sliceChainTMF_accepts_iff` | 与 `sliceChain_accepts_iff` **逐字**同一条 |
| `sliceChainTMF_run` / `_space` | 步数 `= firstTime + 1 + s`、空间 `≤ |encWord|+|x|+2+(B 的空间)` |
| `otmOfTM` + `otmOfTM_OAcceptsInSpace` | 把纯 `TM` 包成「永不问 oracle」的 `OTM` |
| `sliceMachineFin` | `FinalBGS.SliceMachine` 的实例（`k = K+1`、`m = 3`、`M` 显式）|
| `sliceMachineFin_OAccepts_iff` | `M` 的 `OAcceptsInSpace` 摊回整链的「跑 + 空间」 |

## `K` 的显式值

`tab = l.flatMap CodeBits.unary`，`T = l.length`，`Qb` 是内层验证器 `B` 的状态型：

```
|encWord m tab| = 2m + 1 + |tab|          (encWord_length)
打印半          = 2|encWord| + 6          (encInputTMF_card)
剥段半          = T + 6
桥接半          = 4                       (Fin 4)
验证器半        = |Qb| + 6                (Qb ⊕ Fin 6)
K = 4m + 2|tab| + T + 24 + |Qb|           (stateCard_eq)
```

## 与 `certChainTMF`（L35）的关系

L35 的 `certChainTMF B m tab = encInputTMF m tab ▸ EnumLoop.loopTM B` 是
「打印机 ▸ 枚举循环」两段；本文件要的是 `SliceFamilyAssembly.sliceChainTM` 的
**同一个第二段**（`EnumChain.chainTM B l.length = 剥段 ▸ 补空白 ▸ 枚举循环`），
否则 `sliceChainTMF_accepts_iff` 就不能与 `sliceChain_accepts_iff` 逐字对齐。
`sliceChainTMRaw` 的第二段就是 `chainTM`，第一段是 L35 的 `encInputTMF`；
`stateCard` 比 `certChainTMF` 多出来的 `T + 10` 格全在第二段（剥段 `T+6` 与 `Fin 4`
被 `loopTM` 省掉的部分）。→ 见 `NOTES_L36_SLICEFIN.md` §1。

判据：零 sorry / 零 admit；`#print axioms` 见文件末尾。
-/

import PvsNP.SliceFamilyAssembly
import PvsNP.UnaryPrinterFin2
import PvsNP.SumFin
import PvsNP.Reindex
import PvsNP.CountedChainFin
import PvsNP.SymMap

namespace PvsNP
namespace SliceFamilyFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open PvsNP.UnaryPrinter (hdOf encWord)
open PvsNP.UnaryPrinterFin2 (padQ firstTime encInputTMF encWord_pos)

/-! ## 1. 状态数 `K`（显式、只依赖 `m`、`tab`、`T`、`|Qb|`） -/

/-- 整链状态数：打印半 + (剥段半 + (桥接半 + (验证器半)))。 -/
def stateCard {Qb : Type} [Fintype Qb] (m : ℕ) (tab : List Bool) (T : ℕ) : ℕ :=
  (2 * (encWord m tab).length + 6) + ((T + 6) + (4 + (Fintype.card Qb + 6)))

/-- **`K` 的闭式**：`4m + 2|tab| + T + 24 + |Qb|`。 -/
theorem stateCard_eq {Qb : Type} [Fintype Qb] (m : ℕ) (tab : List Bool) (T : ℕ) :
    stateCard (Qb := Qb) m tab T
      = 4 * m + 2 * tab.length + T + 24 + Fintype.card Qb := by
  unfold stateCard
  rw [UnaryPrinterFin2.encWord_length]
  omega

/-! ## 2. 状态重标：`Fin A ⊕ (Fin (T+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) ≃ Fin K` -/

/-- 第一层：`Qb ⊕ Fin 6 ≃ Fin (|Qb| + 6)`。 -/
noncomputable def stateEquivIn1 {Qb : Type} [Fintype Qb] :
    (Qb ⊕ Fin 6) ≃ Fin (Fintype.card Qb + 6) :=
  ((Fintype.equivFin Qb).sumCongr (Equiv.refl (Fin 6))).trans
    (sumFinEquiv (Fintype.card Qb) 6)

/-- 第二层：`Fin 4 ⊕ (Qb ⊕ Fin 6) ≃ Fin (4 + (|Qb| + 6))`。 -/
noncomputable def stateEquivIn2 {Qb : Type} [Fintype Qb] :
    (Fin 4 ⊕ (Qb ⊕ Fin 6)) ≃ Fin (4 + (Fintype.card Qb + 6)) :=
  ((Equiv.refl (Fin 4)).sumCongr (stateEquivIn1 (Qb := Qb))).trans
    (sumFinEquiv 4 (Fintype.card Qb + 6))

/-- 第三层：`Fin (T+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)) ≃ Fin ((T+6) + (4 + (|Qb|+6)))`。 -/
noncomputable def stateEquivIn3 {Qb : Type} [Fintype Qb] (T : ℕ) :
    (Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))
      ≃ Fin ((T + 6) + (4 + (Fintype.card Qb + 6))) :=
  ((Equiv.refl (Fin (T + 6))).sumCongr (stateEquivIn2 (Qb := Qb))).trans
    (sumFinEquiv (T + 6) (4 + (Fintype.card Qb + 6)))

/-- **整链状态重标**：逐层 `sumCongr` + `sumFinEquiv`（`Fin a ⊕ Fin b ≃ Fin (a+b)`）。 -/
noncomputable def stateEquiv {Qb : Type} [Fintype Qb] (m : ℕ) (tab : List Bool) (T : ℕ) :
    (Fin (2 * (encWord m tab).length + 6) ⊕
        (Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) ≃
      Fin (stateCard (Qb := Qb) m tab T) :=
  ((Equiv.refl (Fin (2 * (encWord m tab).length + 6))).sumCongr
      (stateEquivIn3 (Qb := Qb) T)).trans
    (sumFinEquiv (2 * (encWord m tab).length + 6)
      ((T + 6) + (4 + (Fintype.card Qb + 6))))

/-! ## 3. 整链：有限打印机 ▸ 枚举整链 -/

/-- **整链（中间形态）**：`encInputTMF ▸ EnumChain.chainTM`，状态集是 `⊕` 形。 -/
noncomputable abbrev sliceChainTMRaw {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    TM (Fin (2 * (encWord m (l.flatMap CodeBits.unary)).length + 6) ⊕
        (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool) :=
  (encInputTMF m (l.flatMap CodeBits.unary)).seq (EnumChain.chainTM B l.length)

/-- **整链（`Fin K` 形态）**：状态集 `Fin (stateCard Qb m tab l.length)`，显式有限。 -/
noncomputable abbrev sliceChainTMF {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ) :
    TM (Fin (stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length)) (Option Bool) :=
  (sliceChainTMRaw B l m).reindex
    (stateEquiv (Qb := Qb) m (l.flatMap CodeBits.unary) l.length)

/-! ## 4. 接受条件（第 2 条）：与 `sliceChain_accepts_iff` 逐字同一条 -/

/-- **状态重标不改「能否到接受态」**：`M.reindex e` 到接受态 ⟺ `M` 到接受态。 -/
theorem reindex_run_accept_iff {Q Q' Γ : Type} [DecidableEq Q] [DecidableEq Q']
    (M : TM Q Γ) (e : Q ≃ Q') (x : List Bool) :
    (∃ T, ((M.reindex e).run T ((M.reindex e).init x)).state = (M.reindex e).accept)
      ↔ (∃ T, (M.run T (M.init x)).state = M.accept) := by
  have hacc : (M.reindex e).accept = e M.accept := rfl
  constructor
  · rintro ⟨t, ht⟩
    rw [TM.reindex_init, TM.reindex_run, Cfg.reindex_state, hacc] at ht
    exact ⟨t, e.injective ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [TM.reindex_init, TM.reindex_run, Cfg.reindex_state, hacc, ht]⟩

/-- **整链判定（`Fin K` 形态）**：逐字等于 `sliceChain_accepts_iff` 的语言陈述
（右端 `rejectedCandLang` 与 `x` 无关，来自 L35 的 `unaryPrinterFin_chain_accept_iff`）。 -/
theorem sliceChainTMF_accepts_iff {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) (hm : 1 ≤ m) {b : ℕ} (hclean : PvsNP.EnumLoop.CleanHaltsPTB B m b 1)
    (x : List Bool) :
    (∃ T, ((sliceChainTMF B l m).run T ((sliceChainTMF B l m).init x)).state
        = (sliceChainTMF B l m).accept)
      ↔ x ∈ rejectedCandLang B m := by
  have h := UnaryPrinterFin2.unaryPrinterFin_chain_accept_iff B l m hblank hne hsA hsR hl (x := x) hm hclean
  have hmem : (x ∈ rejectedCandLang B m) ↔
      (∃ (t : ℕ) (s : List Bool), s.length = m ∧
        B.run t (PvsNP.EnumLoop.homeBlanks B.start s 1)
          = PvsNP.EnumLoop.homeBlanks B.reject s 1) := by
    simp only [rejectedCandLang, Set.mem_ofPred_eq]
  exact (reindex_run_accept_iff (sliceChainTMRaw B l m)
    (stateEquiv (Qb := Qb) m (l.flatMap CodeBits.unary) l.length) x).trans
    (h.trans hmem.symm)


/-! ## 5. 跑表与空间（第 3 条）

打印机跑 `firstTime` 步停在接受态、`1` 步交接、枚举整链再跑 `s` 步 ——
所以整链在第 `firstTime + 1 + s` 步正好是「枚举整链的第 `s` 步」。
空间上两段**共用同一条带子**（`TM.seq` 不拷贝），所以整链空间
`= max(打印段, 枚举段)`，从而 `≤ (|encWord| + |x| + 2) + (B 的空间)`。 -/

/-- `run 0` 是恒等（`TM.run` 的零步方程，给 `simp` 用）。 -/
@[simp] theorem run_zero {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 0 c = c := rfl

/-- 打印机 `firstTime` 步之后交出的三元组：`(左 [], 头 hdOf W, 右 W.tail ++ 0^padQ)`。 -/
def handoff (m : ℕ) (tab : List Bool) (x : List Bool) : EnumChainFull.Triple :=
  ⟨[none], hdOf (encWord m tab),
    (encWord m tab).tail.map some ++ List.replicate (padQ (encWord m tab) x) none⟩

/-- **整链跑表（`raw` 形）**：步数 `firstTime + 1 + s`。 -/
theorem sliceChainTMRaw_run {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (x : List Bool) {s : ℕ}
    (hN : ∀ i < s,
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).state
          ≠ (EnumChain.chainTM B l.length).accept ∧
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).state
          ≠ (EnumChain.chainTM B l.length).reject) :
    (sliceChainTMRaw B l m).run
        (firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1 + s)
        ((sliceChainTMRaw B l m).init x)
      = ⟨Sum.inr ((EnumChain.chainTM B l.length).run s
            ⟨(EnumChain.chainTM B l.length).start,
              (handoff m (l.flatMap CodeBits.unary) x).left,
              (handoff m (l.flatMap CodeBits.unary) x).head,
              (handoff m (l.flatMap CodeBits.unary) x).right⟩).state,
          ((EnumChain.chainTM B l.length).run s
            ⟨(EnumChain.chainTM B l.length).start,
              (handoff m (l.flatMap CodeBits.unary) x).left,
              (handoff m (l.flatMap CodeBits.unary) x).head,
              (handoff m (l.flatMap CodeBits.unary) x).right⟩).left,
          ((EnumChain.chainTM B l.length).run s
            ⟨(EnumChain.chainTM B l.length).start,
              (handoff m (l.flatMap CodeBits.unary) x).left,
              (handoff m (l.flatMap CodeBits.unary) x).head,
              (handoff m (l.flatMap CodeBits.unary) x).right⟩).head,
          ((EnumChain.chainTM B l.length).run s
            ⟨(EnumChain.chainTM B l.length).start,
              (handoff m (l.flatMap CodeBits.unary) x).left,
              (handoff m (l.flatMap CodeBits.unary) x).head,
              (handoff m (l.flatMap CodeBits.unary) x).right⟩).right⟩ := by
  have hex := UnaryPrinterFin2.encInputTMF_run m (l.flatMap CodeBits.unary) x
  have hM := UnaryPrinterFin2.encInputTMF_noHalt m (l.flatMap CodeBits.unary) x
  have hacc : ((encInputTMF m (l.flatMap CodeBits.unary)).run
      (firstTime (encWord m (l.flatMap CodeBits.unary)) x)
      ((encInputTMF m (l.flatMap CodeBits.unary)).init x)).state
      = (encInputTMF m (l.flatMap CodeBits.unary)).accept := by rw [hex]
  have hbl' : (encInputTMF m (l.flatMap CodeBits.unary)).blank
      = (EnumChain.chainTM B l.length).blank := by
    rw [EnumChain.chainTM_blank]; rfl
  have hN' : ∀ i < s,
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        ((encInputTMF m (l.flatMap CodeBits.unary)).run
          (firstTime (encWord m (l.flatMap CodeBits.unary)) x)
          ((encInputTMF m (l.flatMap CodeBits.unary)).init x)).left,
        ((encInputTMF m (l.flatMap CodeBits.unary)).run
          (firstTime (encWord m (l.flatMap CodeBits.unary)) x)
          ((encInputTMF m (l.flatMap CodeBits.unary)).init x)).head,
        ((encInputTMF m (l.flatMap CodeBits.unary)).run
          (firstTime (encWord m (l.flatMap CodeBits.unary)) x)
          ((encInputTMF m (l.flatMap CodeBits.unary)).init x)).right⟩).state
          ≠ (EnumChain.chainTM B l.length).accept ∧
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        ((encInputTMF m (l.flatMap CodeBits.unary)).run
          (firstTime (encWord m (l.flatMap CodeBits.unary)) x)
          ((encInputTMF m (l.flatMap CodeBits.unary)).init x)).left,
        ((encInputTMF m (l.flatMap CodeBits.unary)).run
          (firstTime (encWord m (l.flatMap CodeBits.unary)) x)
          ((encInputTMF m (l.flatMap CodeBits.unary)).init x)).head,
        ((encInputTMF m (l.flatMap CodeBits.unary)).run
          (firstTime (encWord m (l.flatMap CodeBits.unary)) x)
          ((encInputTMF m (l.flatMap CodeBits.unary)).init x)).right⟩).state
          ≠ (EnumChain.chainTM B l.length).reject := by
    intro i hi
    simpa only [hex, handoff] using hN i hi
  have hres := TM.seq_run_accept (M := encInputTMF m (l.flatMap CodeBits.unary))
    (N := EnumChain.chainTM B l.length) hbl' x hM hacc s hN'
  simpa only [hex, handoff] using hres

/-- **整链跑表（`Fin K` 形）**：状态经 `stateEquiv` 换名，带子与步数一字不差。 -/
theorem sliceChainTMF_run {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ) (x : List Bool) {s : ℕ}
    (hN : ∀ i < s,
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).state
          ≠ (EnumChain.chainTM B l.length).accept ∧
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).state
          ≠ (EnumChain.chainTM B l.length).reject) :
    (sliceChainTMF B l m).run
        (firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1 + s)
        ((sliceChainTMF B l m).init x)
      = ⟨(stateEquiv (Qb := Qb) m (l.flatMap CodeBits.unary) l.length)
            (Sum.inr ((EnumChain.chainTM B l.length).run s
              ⟨(EnumChain.chainTM B l.length).start,
                (handoff m (l.flatMap CodeBits.unary) x).left,
                (handoff m (l.flatMap CodeBits.unary) x).head,
                (handoff m (l.flatMap CodeBits.unary) x).right⟩).state),
          ((EnumChain.chainTM B l.length).run s
            ⟨(EnumChain.chainTM B l.length).start,
              (handoff m (l.flatMap CodeBits.unary) x).left,
              (handoff m (l.flatMap CodeBits.unary) x).head,
              (handoff m (l.flatMap CodeBits.unary) x).right⟩).left,
          ((EnumChain.chainTM B l.length).run s
            ⟨(EnumChain.chainTM B l.length).start,
              (handoff m (l.flatMap CodeBits.unary) x).left,
              (handoff m (l.flatMap CodeBits.unary) x).head,
              (handoff m (l.flatMap CodeBits.unary) x).right⟩).head,
          ((EnumChain.chainTM B l.length).run s
            ⟨(EnumChain.chainTM B l.length).start,
              (handoff m (l.flatMap CodeBits.unary) x).left,
              (handoff m (l.flatMap CodeBits.unary) x).head,
              (handoff m (l.flatMap CodeBits.unary) x).right⟩).right⟩ := by
  rw [sliceChainTMF, TM.reindex_init, TM.reindex_run, sliceChainTMRaw_run B l m x hN]
  rfl

/-- **整链空间（`raw` 形）**：`≤ |encWord m tab| + |x| + 2 + (B 的空间)`。
`hsp` 是枚举整链从交接带子起步全程的空间界（就是「`B` 的空间」那一项）。 -/
theorem sliceChainTMRaw_space {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (x : List Bool) {s Bspace : ℕ}
    (hN : ∀ i < s,
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).state
          ≠ (EnumChain.chainTM B l.length).accept ∧
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).state
          ≠ (EnumChain.chainTM B l.length).reject)
    (hsp : ∀ j ≤ s,
      ((EnumChain.chainTM B l.length).run j ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).space ≤ Bspace) :
    ∀ i ≤ firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1 + s,
      ((sliceChainTMRaw B l m).run i ((sliceChainTMRaw B l m).init x)).space
        ≤ (encWord m (l.flatMap CodeBits.unary)).length + x.length + 2 + Bspace := by
  have hbl' : (encInputTMF m (l.flatMap CodeBits.unary)).blank
      = (EnumChain.chainTM B l.length).blank := by
    rw [EnumChain.chainTM_blank]; rfl
  intro i hi
  by_cases hle : i ≤ firstTime (encWord m (l.flatMap CodeBits.unary)) x
  · rw [TM.seq_space_run_inl (M := encInputTMF m (l.flatMap CodeBits.unary))
      (N := EnumChain.chainTM B l.length) x i
      (fun j hj => UnaryPrinterFin2.encInputTMF_noHalt m (l.flatMap CodeBits.unary) x j
        (lt_of_lt_of_le hj hle))]
    exact le_trans (UnaryPrinterFin2.encInputTMF_space m (l.flatMap CodeBits.unary) x i hle)
      (by omega)
  · push Not at hle
    obtain ⟨s', rfl⟩ :
        ∃ s', i = firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1 + s' :=
      ⟨i - (firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1), by omega⟩
    have hs' : s' ≤ s := by omega
    have h1 : (sliceChainTMRaw B l m).run
        (firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1)
        ((sliceChainTMRaw B l m).init x)
        = ⟨Sum.inr (EnumChain.chainTM B l.length).start,
            (handoff m (l.flatMap CodeBits.unary) x).left,
            (handoff m (l.flatMap CodeBits.unary) x).head,
            (handoff m (l.flatMap CodeBits.unary) x).right⟩ := by
      have hex := UnaryPrinterFin2.encInputTMF_run m (l.flatMap CodeBits.unary) x
      have hM := UnaryPrinterFin2.encInputTMF_noHalt m (l.flatMap CodeBits.unary) x
      have hacc : ((encInputTMF m (l.flatMap CodeBits.unary)).run
          (firstTime (encWord m (l.flatMap CodeBits.unary)) x)
          ((encInputTMF m (l.flatMap CodeBits.unary)).init x)).state
          = (encInputTMF m (l.flatMap CodeBits.unary)).accept := by rw [hex]
      have hres := TM.seq_run_accept (M := encInputTMF m (l.flatMap CodeBits.unary))
        (N := EnumChain.chainTM B l.length) hbl' x hM hacc 0
        (fun i hi => absurd hi (by omega))
      simpa only [Nat.add_zero, hex, handoff, run_zero] using hres
    rw [show firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1 + s'
          = (firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1) + s' by omega,
        TM.run_add, h1]
    rw [TM.seq_space_run_inr (M := encInputTMF m (l.flatMap CodeBits.unary))
      (N := EnumChain.chainTM B l.length) hbl' _ _ _ s'
      (fun j hj => hN j (by omega))]
    exact le_trans (hsp s' hs') (by omega)

/-- **整链空间（`Fin K` 形）**：重标不涨不缩空间（`Cfg.reindex_space`）。 -/
theorem sliceChainTMF_space {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ) (x : List Bool) {s Bspace : ℕ}
    (hN : ∀ i < s,
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).state
          ≠ (EnumChain.chainTM B l.length).accept ∧
      ((EnumChain.chainTM B l.length).run i ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).state
          ≠ (EnumChain.chainTM B l.length).reject)
    (hsp : ∀ j ≤ s,
      ((EnumChain.chainTM B l.length).run j ⟨(EnumChain.chainTM B l.length).start,
        (handoff m (l.flatMap CodeBits.unary) x).left,
        (handoff m (l.flatMap CodeBits.unary) x).head,
        (handoff m (l.flatMap CodeBits.unary) x).right⟩).space ≤ Bspace) :
    ∀ i ≤ firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1 + s,
      ((sliceChainTMF B l m).run i ((sliceChainTMF B l m).init x)).space
        ≤ (encWord m (l.flatMap CodeBits.unary)).length + x.length + 2 + Bspace := by
  intro i hi
  rw [sliceChainTMF, TM.reindex_init, TM.reindex_run, Cfg.reindex_space]
  exact sliceChainTMRaw_space B l m x hN hsp i hi


/-! ## 6. 纯 `TM` → 永不问 oracle 的 `OTM`

`SliceMachine.M` 要 `OTM (Fin k) (Fin m)`；本文件造出来的整链是纯 `TM`（口径
`Option Bool`）。这一节把纯 `TM` 包成「永不问 oracle」的 `OTM`：状态 `Q ⊕ Fin 1`，
唯一的 `Sum.inr 0` 是问态且**从起点不可达**，`wr` 恒 `none`（缓冲区永远空）。
于是 `orun = run`（带子逐字同步）。 -/

/-- 纯 `TM` 的「不问 oracle」`OTM` 包装。 -/
def otmOfTM {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) : OTM (Q ⊕ Fin 1) Γ where
  toTM :=
    { start := Sum.inl M.start
      accept := Sum.inl M.accept
      reject := Sum.inl M.reject
      blank := M.blank
      inp := M.inp
      δ := fun q a =>
        match q with
        | Sum.inl q0 => (Sum.inl (M.δ q0 a).1, (M.δ q0 a).2.1, (M.δ q0 a).2.2)
        | Sum.inr _ => (Sum.inr 0, a, Dir.stay) }
  ask := Sum.inr 0
  yes := Sum.inl M.start
  no := Sum.inl M.start
  wr := fun _ _ => none

/-- 包装机的 `wr` 恒 `none`（缓冲区永远空）。 -/
@[simp] theorem otmOfTM_wr {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (q : Q ⊕ Fin 1) (g : Γ) : (otmOfTM M).wr q g = none := rfl

/-- 停机与否在 `Sum.inl` 那半边与 `M` 完全一致。 -/
theorem otmOfTM_halted_iff {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (q : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    (otmOfTM M).toTM.halted (Cfg.mk (Sum.inl q) l a r) ↔ M.halted (Cfg.mk q l a r) := by
  simp [TM.halted, otmOfTM]

/-- `Sum.inl` 那半边的单步与 `M` 逐字同步（只多包一层 `Sum.inl`）。 -/
theorem otmOfTM_step_inl {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (q : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    (otmOfTM M).toTM.step (Cfg.mk (Sum.inl q) l a r)
      = Cfg.mk (Sum.inl (M.step (Cfg.mk q l a r)).state) (M.step (Cfg.mk q l a r)).left
          (M.step (Cfg.mk q l a r)).head (M.step (Cfg.mk q l a r)).right := by
  by_cases h : M.halted (Cfg.mk q l a r)
  · have h' : (otmOfTM M).toTM.halted (Cfg.mk (Sum.inl q) l a r) :=
      (otmOfTM_halted_iff M q l a r).2 h
    rw [TM.step_of_halted _ h', TM.step_of_halted M h]
  · have h' : ¬ (otmOfTM M).toTM.halted (Cfg.mk (Sum.inl q) l a r) :=
      fun hh => h ((otmOfTM_halted_iff M q l a r).1 hh)
    rw [TM.step, ite_eq_right h', TM.step, ite_eq_right h]
    rcases hδ : M.δ q a with ⟨q', g', d'⟩
    cases d' <;> cases l <;> cases r <;> simp [TM.move, otmOfTM, hδ]

/-- **整条轨迹（`Sum.inl` 半边）**：`orun` 就是 `run`，缓冲区始终空。 -/
theorem otmOfTM_orun {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (A : List Bool → Bool) :
    ∀ (t : ℕ) (c : Cfg Q Γ),
      (otmOfTM M).orun A t (OCfg.mk (Cfg.mk (Sum.inl c.state) c.left c.head c.right) [])
        = OCfg.mk (Cfg.mk (Sum.inl (M.run t c).state) (M.run t c).left (M.run t c).head
            (M.run t c).right) []
  | 0, _ => rfl
  | t + 1, c => by
    rw [show (otmOfTM M).orun A (t + 1)
          (OCfg.mk (Cfg.mk (Sum.inl c.state) c.left c.head c.right) [])
        = (otmOfTM M).orun A t ((otmOfTM M).ostep A
            (OCfg.mk (Cfg.mk (Sum.inl c.state) c.left c.head c.right) [])) from rfl]
    by_cases h : M.halted c
    · have h' : (otmOfTM M).toTM.halted (Cfg.mk (Sum.inl c.state) c.left c.head c.right) :=
        (otmOfTM_halted_iff M c.state c.left c.head c.right).2 h
      rw [OTM.ostep, ite_eq_left h']
      have hrun : M.run (t + 1) c = M.run t c := by
        show M.run t (M.step c) = M.run t c
        rw [TM.step_of_halted M h]
      refine (otmOfTM_orun M A t c).trans ?_
      rw [hrun]
    · have h' : ¬ (otmOfTM M).toTM.halted
          (Cfg.mk (Sum.inl c.state) c.left c.head c.right) :=
        fun hh => h ((otmOfTM_halted_iff M c.state c.left c.head c.right).1 hh)
      have hnotask : (Cfg.mk (Sum.inl c.state) c.left c.head c.right :
          Cfg (Q ⊕ Fin 1) Γ).state ≠ (otmOfTM M).ask := by
        simp [otmOfTM]
      rw [OTM.ostep, ite_eq_right h', ite_eq_right hnotask]
      simp only [OTM.plain, otmOfTM_wr, otmOfTM_step_inl, List.nil_append]
      exact otmOfTM_orun M A t (M.step c)

/-- 初始格局同样只多包一层 `Sum.inl`。 -/
theorem otmOfTM_oinit {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) :
    (otmOfTM M).oinit x
      = OCfg.mk (Cfg.mk (Sum.inl (M.init x).state) (M.init x).left (M.init x).head
          (M.init x).right) [] := by
  cases x <;> rfl

/-! ## 7. `SliceMachine` 实例（第 4 条） -/

/-- `Option Bool`（3 个符号：空白 / `false` / `true`）与 `Fin 3` 的显式等价。 -/
noncomputable def gammaEquiv : Option Bool ≃ Fin 3 :=
  (Fintype.equivFin (Option Bool)).trans (finCongr (by simp))

/-- **整链的 `Fin 3` 形态**：换字母表（状态集仍是 `Fin K`；判定/空间逐字不变）。 -/
noncomputable abbrev sliceChainGamma {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ) :
    TM (Fin (stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length)) (Fin 3) :=
  (sliceChainTMF B l m).mapSym gammaEquiv

/-- `Fin a ≃ Fin b` 重标不改 `OAcceptsInSpace`（带子与状态一一对应）。 -/
theorem reindexFin_OAccepts_iff {a b m : ℕ} (e : Fin a ≃ Fin b)
    (M : OTM (Fin a) (Fin m)) (A : List Bool → Bool) (x : List Bool) (S T : ℕ) :
    OAcceptsInSpace (M.reindex e) A x S T ↔ OAcceptsInSpace M A x S T := by
  have key : ∀ t : ℕ, (M.reindex e).orun A t ((M.reindex e).oinit x)
      = OCfg.reindex e (M.orun A t (M.oinit x)) := by
    intro t
    rw [OTMProof.reindex_oinit, OTMProof.reindex_orun]
  unfold OAcceptsInSpace
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : e ((M.orun A T (M.oinit x)).cfg.state) = e M.accept := by
      rw [key T] at h1; exact h1
    refine ⟨e.injective h1', fun t ht => ?_⟩
    have h := h2 t ht
    rw [key t] at h
    exact h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun t ht => ?_⟩
    · rw [key T]; exact congrArg e h1
    · rw [key t]; exact h2 t ht

/-- **包装机（`Fin` 形）的 `OAcceptsInSpace` 摊平**。 -/
theorem otmOfTM_fin_OAccepts_iff {k m : ℕ} (M : TM (Fin k) (Fin m))
    (A : List Bool → Bool) (x : List Bool) (S T : ℕ) :
    OAcceptsInSpace ((otmOfTM M).reindex (sumFinEquiv k 1)) A x S T ↔
      ((M.run T (M.init x)).state = M.accept ∧
        ∀ t ≤ T, (M.run t (M.init x)).space ≤ S) := by
  have key : ∀ t : ℕ, ((otmOfTM M).reindex (sumFinEquiv k 1)).orun A t
      (((otmOfTM M).reindex (sumFinEquiv k 1)).oinit x)
      = OCfg.reindex (sumFinEquiv k 1) ((otmOfTM M).orun A t ((otmOfTM M).oinit x)) := by
    intro t
    rw [OTMProof.reindex_oinit, OTMProof.reindex_orun]
  unfold OAcceptsInSpace
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (sumFinEquiv k 1) ((otmOfTM M).orun A T ((otmOfTM M).oinit x)).cfg.state
        = (sumFinEquiv k 1) (otmOfTM M).accept := by
      rw [key T] at h1; exact h1
    have h1'' : ((otmOfTM M).orun A T ((otmOfTM M).oinit x)).cfg.state
        = (otmOfTM M).accept := (sumFinEquiv k 1).injective h1'
    rw [otmOfTM_oinit, otmOfTM_orun] at h1''
    refine ⟨Sum.inl.inj h1'', fun t ht => ?_⟩
    have h := h2 t ht
    rw [key t] at h
    rw [otmOfTM_oinit, otmOfTM_orun] at h
    exact h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun t ht => ?_⟩
    · rw [key T]
      have hst : ((otmOfTM M).orun A T ((otmOfTM M).oinit x)).cfg.state
          = (otmOfTM M).accept := by
        rw [otmOfTM_oinit, otmOfTM_orun]
        exact congrArg Sum.inl h1
      exact congrArg (sumFinEquiv k 1) hst
    · rw [key t]
      have hsp : ((otmOfTM M).orun A t ((otmOfTM M).oinit x)).cfg.space ≤ S := by
        rw [otmOfTM_oinit, otmOfTM_orun]
        exact h2 t ht
      exact hsp

/-- **`SliceMachine` 实例**：`k = K + 1`（多一个问态，永不进）、`m = 3`、
`M` = 整链（`Fin K`）→ 换字母表 `Fin 3` → 包成不问 oracle 的 `OTM` → `Fin (K+1)`。
`d` 由调用方给；存在性见 `NOTES_L36_SLICEFIN.md` §3（`enum_budget_fits`）。 -/
noncomputable def sliceMachineFin {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m d : ℕ) : SliceMachine where
  k := stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length + 1
  m := 3
  M := (otmOfTM (sliceChainGamma B l m)).reindex
    (sumFinEquiv (stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length) 1)
  d := d

@[simp] theorem sliceMachineFin_k {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m d : ℕ) :
    (sliceMachineFin B l m d).k
      = stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length + 1 := rfl

@[simp] theorem sliceMachineFin_alph {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m d : ℕ) :
    (sliceMachineFin B l m d).m = 3 := rfl

@[simp] theorem sliceMachineFin_d {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m d : ℕ) :
    (sliceMachineFin B l m d).d = d := rfl

/-- **`M` 的 `OAcceptsInSpace` 摊回整链**：等价于「整链跑 `T` 步到接受态 ∧ 全程空间 ≤ `S`」。
（`S`/`T` 与 `SliceMachine.S`/`T` 的对接见 `NOTES_L36_SLICEFIN.md` §3。） -/
theorem sliceMachineFin_OAccepts_iff {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m d : ℕ)
    (A : List Bool → Bool) (x : List Bool) (S T : ℕ) :
    OAcceptsInSpace (sliceMachineFin B l m d).M A x S T ↔
      (((sliceChainTMF B l m).run T ((sliceChainTMF B l m).init x)).state
          = (sliceChainTMF B l m).accept ∧
        ∀ t ≤ T, ((sliceChainTMF B l m).run t ((sliceChainTMF B l m).init x)).space ≤ S) := by
  have h := otmOfTM_fin_OAccepts_iff (sliceChainGamma B l m) A x S T
  refine (show OAcceptsInSpace (sliceMachineFin B l m d).M A x S T
      ↔ OAcceptsInSpace ((otmOfTM (sliceChainGamma B l m)).reindex
          (sumFinEquiv (stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length) 1))
          A x S T from Iff.rfl).trans ?_
  refine h.trans ?_
  constructor
  · rintro ⟨ha, hs⟩
    refine ⟨?_, fun t ht => ?_⟩
    · rw [mapSym_init, mapSym_run gammaEquiv gammaEquiv.injective] at ha
      exact ha
    · have := hs t ht
      rw [mapSym_init, mapSym_run gammaEquiv gammaEquiv.injective] at this
      simpa [Cfg.mapSym, Cfg.space] using this
  · rintro ⟨ha, hs⟩
    refine ⟨?_, fun t ht => ?_⟩
    · rw [mapSym_init, mapSym_run gammaEquiv gammaEquiv.injective]
      exact ha
    · rw [mapSym_init, mapSym_run gammaEquiv gammaEquiv.injective]
      simpa [Cfg.mapSym, Cfg.space] using hs t ht

end SliceFamilyFin
end PvsNP

#print axioms PvsNP.SliceFamilyFin.sliceChainTMF_accepts_iff
#print axioms PvsNP.SliceFamilyFin.sliceChainTMF_run
#print axioms PvsNP.SliceFamilyFin.sliceChainTMF_space
#print axioms PvsNP.SliceFamilyFin.otmOfTM_orun
#print axioms PvsNP.SliceFamilyFin.sliceMachineFin_OAccepts_iff
