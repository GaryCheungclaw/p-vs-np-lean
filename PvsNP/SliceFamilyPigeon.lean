import PvsNP.TimeBridge
import PvsNP.SliceFamilySpace
import PvsNP.SliceFamilyCoeffs

/-!
# L60 · 鸽笼计数：`PigeonholeAccept` 与它的 `hT0` 实例

L54（`NOTES_L54_SPACE.md` §2.2）把 `PigeonholeAccept` 逐字摆出来当缺口：

```lean
def PigeonholeAccept (k m : ℕ) : Prop :=
  ∀ (M : TM (Fin k) (Fin m)) (x) (S),
    (∃ t, (M.run t (M.init x)).state = M.accept) →
    (∀ t, (M.run t (M.init x)).space ≤ S) →
    ∃ t ≤ configCount k m S, (M.run t (M.init x)).state = M.accept
```

本文件把它**证成**（不是再当前提），并且把它**用到一般有限状态/字母表**上
（`sliceMachineForAll` 的裸机 `rawChain` 状态是 `FrontState`、字母表是 `Option Bool`，
都不是 `Fin k / Fin m`，所以必须走一般版）。

## 交付

| 名字 | 内容 |
|---|---|
| `tapeOfG` / `padG` / `eq_of_padG` / `cfg_extG` / `encodeG` | 一般 `Q, Γ` 的配置编码（`Pigeonhole.lean` 的 `Fin` 版重写为一般版）|
| `encodeG_inj` | 编码单射 |
| `exists_repeat_of_spaceG` | **鸽笼**：空间 ≤ `S`、跑超过 `configCount k m S` 步 ⇒ 轨迹重复（`card Q ≤ k`、`card Γ ≤ m`）|
| `exists_accept_le_of_space` | 接受见证压进 `configCount`（空间只在 `[0, configCount]` 上要求，最弱可用形式）|
| `exists_accept_le_of_space_all` | 同上，前提换成「全程 `space ≤ S`」（= `PigeonholeAccept` 的形状）|
| **`pigeonholeAccept`** | **`SliceFamilySpace.PigeonholeAccept k m` 的证明** |
| `chain_accept_within_configCount` | `hT0` 的机器版：`rawChain` 的接受见证 ≤ `T` |
| `hT0_of_mem_slice` | `hT0` 的**语言半版**：`x ∈ sliceOf W q` ⇒ 接受见证 ≤ `T`（`sliceFamilyCorrect_all` 的 `hT0` 前提直接可用）|

## 一条重要发现（写进 NOTES）

`hT0` **不需要**前端步数界（`frontSteps_le_configCount`）。语言半给的是
「**存在**某步接受」，鸽笼再把它压到 `configCount`；`d` 取多大都不影响这两步。
所以 L54 表里 `hT0` 那句「`PigeonholeAccept` + 前端步数界实例」的**第二半是多余的**
（`frontSteps` 的账只对「不靠鸽笼、直接数步数」的路线有用）。

判据：`lake env lean PvsNP/SliceFamilyPigeon.lean` 零报错、无 sorryAx。
-/

set_option linter.unusedSectionVars false

namespace PvsNP

open Polynomial

/-! ## 1. 一般 `Q, Γ` 的配置编码（`Pigeonhole.lean` 的 `Fin` 版一般化） -/

section Encode

variable {Q Γ : Type} [Fintype Q] [Fintype Γ] {S : ℕ}

/-- 左半倒过来 + 头 + 右半 = 一条带子。 -/
def tapeOfG (c : Cfg Q Γ) : List Γ :=
  c.left.reverse ++ c.head :: c.right

/-- 带子长度正好是空间。 -/
@[simp] theorem tapeOfG_length (c : Cfg Q Γ) : (tapeOfG c).length = c.space := by
  simp only [tapeOfG, Cfg.space, List.length_append, List.length_reverse, List.length_cons]
  omega

/-- 补位编码：第 `i` 格取第 `i` 个符号，超界给 `none`。 -/
def padG (l : List Γ) (n : ℕ) : Fin n → Option Γ :=
  fun i => l[i.val]?

/-- **`padG` 单射**：两条长度不超过 `n` 的带子，补位函数相同 ⇒ 列表相同。 -/
theorem eq_of_padG {l₁ l₂ : List Γ} {n : ℕ}
    (h1 : l₁.length ≤ n) (h2 : l₂.length ≤ n) (hp : padG l₁ n = padG l₂ n) : l₁ = l₂ := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have h := congrFun hp ⟨i, hi⟩
    simpa [padG] using h
  · rw [List.getElem?_eq_none (le_trans h1 (by omega)),
      List.getElem?_eq_none (le_trans h2 (by omega))]

/-- **配置还原**：状态 + `left` 长度 + 带子 ⇒ 整个配置（分割位置由长度定死）。 -/
theorem cfg_extG {c c' : Cfg Q Γ} (hst : c.state = c'.state)
    (hlen : c.left.length = c'.left.length) (htape : tapeOfG c = tapeOfG c') : c = c' := by
  obtain ⟨s, l, a, r⟩ := c
  obtain ⟨s', l', a', r'⟩ := c'
  simp only at hst hlen htape
  subst hst
  have hrev : l.reverse = l'.reverse := by
    have h := congrArg (List.take l.length) htape
    simpa [tapeOfG, List.take_left, hlen] using h
  have hl : l = l' := by
    have := congrArg List.reverse hrev
    simpa using this
  have hrest : a :: r = a' :: r' := by
    have h := htape
    simp only [tapeOfG] at h
    rw [hrev] at h
    exact List.append_cancel_left h
  simp only [List.cons.injEq] at hrest
  obtain ⟨ha, hr⟩ := hrest
  rw [hl, ha, hr]

/-- **配置编码**：状态 + (`left` 长度，补位后的带子)。 -/
def encodeG (c : Cfg Q Γ) (h : c.space ≤ S) :
    Q × (Fin (S + 1) × (Fin S → Option Γ)) :=
  (c.state, ⟨c.left.length, by
    have : c.left.length ≤ c.space := by simp [Cfg.space]; omega
    omega⟩, padG (tapeOfG c) S)

/-- 编码单射：空间够的配置一个不丢地塞进有限元组。 -/
theorem encodeG_inj {c c' : Cfg Q Γ} {hc : c.space ≤ S} {hc' : c'.space ≤ S}
    (h : encodeG c hc = encodeG c' hc') : c = c' := by
  simp only [encodeG, Prod.mk.injEq] at h
  obtain ⟨hst, hleft, hpad⟩ := h
  have hlen : c.left.length = c'.left.length := congrArg Fin.val hleft
  have htape : tapeOfG c = tapeOfG c' := by
    refine eq_of_padG ?_ ?_ hpad
    · rw [tapeOfG_length]; exact hc
    · rw [tapeOfG_length]; exact hc'
  exact cfg_extG hst hlen htape

end Encode

/-! ## 2. 鸽笼：一般 `Q, Γ` 的轨迹重复 -/

section Pigeon

variable {Q Γ : Type} [DecidableEq Q] [Fintype Q] [DecidableEq Γ] [Fintype Γ]

/-- **鸽笼（一般版）**：`card Q ≤ k`、`card Γ ≤ m`、空间压在 `S` 内、步数超过
`configCount k m S` ⇒ 轨迹出现重复格局。

证明直接对编码 `encodeG` 用有限型鸽笼，**不建 `{c // space ≤ S}` 的 `Fintype` 实例**
（那个实例在 `Fin` 与一般类型同时可用时会有实例选择的口径问题，见 NOTES）。 -/
theorem exists_repeat_of_spaceG (M : TM Q Γ) (c0 : Cfg Q Γ) {k m S : ℕ}
    (hk : Fintype.card Q ≤ k) (hm : Fintype.card Γ ≤ m)
    (hspace : ∀ i, i ≤ configCount k m S → (M.run i c0).space ≤ S) :
    ∃ i j, i < j ∧ j ≤ configCount k m S ∧ M.run i c0 = M.run j c0 := by
  classical
  set N := configCount k m S with hN
  let f : Fin (N + 1) → Q × (Fin (S + 1) × (Fin S → Option Γ)) :=
    fun i => encodeG (M.run i.val c0) (hspace i.val (by omega))
  have hcard : Fintype.card (Q × (Fin (S + 1) × (Fin S → Option Γ))) ≤ N := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_option]
    calc Fintype.card Q * ((S + 1) * (Fintype.card Γ + 1) ^ S)
        = Fintype.card Q * (S + 1) * (Fintype.card Γ + 1) ^ S := by ring
      _ ≤ k * (S + 1) * (m + 1) ^ S := by
          refine Nat.mul_le_mul ?_ ?_
          · exact Nat.mul_le_mul hk le_rfl
          · exact Nat.pow_le_pow_left (by omega) S
      _ ≤ N := by
          rw [hN]; unfold configCount; omega
  have hlt : Fintype.card (Q × (Fin (S + 1) × (Fin S → Option Γ))) <
      Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have hrun : M.run a.val c0 = M.run b.val c0 := encodeG_inj heq
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · exact ⟨a.val, b.val, h, by have := b.isLt; omega, hrun⟩
  · exact ⟨b.val, a.val, h, by have := a.isLt; omega, hrun.symm⟩

/-- **接受见证压进 `configCount`（最弱空间前提）**：空间只需在 `[0, configCount]` 上成立。 -/
theorem exists_accept_le_of_space (M : TM Q Γ) (c0 : Cfg Q Γ) {k m S : ℕ}
    (hk : Fintype.card Q ≤ k) (hm : Fintype.card Γ ≤ m)
    (hspace : ∀ i, i ≤ configCount k m S → (M.run i c0).space ≤ S)
    (hacc : ∃ t, (M.run t c0).state = M.accept) :
    ∃ t ≤ configCount k m S, (M.run t c0).state = M.accept := by
  obtain ⟨i, j, hij, hj, hrep⟩ := exists_repeat_of_spaceG M c0 hk hm hspace
  obtain ⟨t, ht⟩ := hacc
  have hp : 0 < j - i := by omega
  have hrep' : M.run i c0 = M.run (i + (j - i)) c0 := by
    rw [Nat.add_sub_cancel' (le_of_lt hij)]; exact hrep
  obtain ⟨t', ht', -, heq⟩ :=
    halts_within_budget M (c0 := c0) (i := i) (p := j - i) (N := configCount k m S)
      hp (by omega) hrep' (t := t) (h := Or.inl ht)
  exact ⟨t', ht', by rw [heq]; exact ht⟩

/-- 同上，前提换成「全程 `space ≤ S`」（= `PigeonholeAccept` 的形状）。 -/
theorem exists_accept_le_of_space_all (M : TM Q Γ) (c0 : Cfg Q Γ) (k m S : ℕ)
    (hk : Fintype.card Q ≤ k) (hm : Fintype.card Γ ≤ m)
    (hspace : ∀ i, (M.run i c0).space ≤ S)
    (hacc : ∃ t, (M.run t c0).state = M.accept) :
    ∃ t ≤ configCount k m S, (M.run t c0).state = M.accept :=
  exists_accept_le_of_space M c0 hk hm (fun i _ => hspace i) hacc

/-- **`PigeonholeAccept` 证成**：L54 §2.2 摆出来的那条缺口，现在是定理。 -/
theorem pigeonholeAccept (k m : ℕ) : SliceFamilySpace.PigeonholeAccept k m := by
  intro M x S hacc hspace
  exact exists_accept_le_of_space_all M (M.init x) k m S (by simp) (by simp) hspace hacc

end Pigeon

/-! ## 3. `hT0` 实例：`rawChain` 的接受见证 ≤ `T` -/

section HT0

open PvsNP.EnumChainFull (entryTape)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM FrontState)
open PvsNP.SliceFamilyCoeffs (coeffsOf sliceMachineForAll sliceMachineForAll_T
  sliceMachineForAll_accepts_iff)

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

/-- 裸机（前端 ▸ 枚举链），与 `SliceFamilySpace.rawChain` 定义等价（只是省字）。 -/
noncomputable abbrev chainOf (B : TM Qb (Option Bool)) (l : List ℕ)
    (H : TM QH (Option Bool)) (CT : TM QCT (Option Bool)) :
    TM (FrontState QH QCT Qb l) (Option Bool) :=
  (frontTM H CT).seq (PvsNP.EnumChain.chainTM B l.length)

/-- **`hT0` 的机器版**：`rawChain` 若在某步接受、且全程空间 ≤ `|x|^d + d`
（只需到预算 `T` 为止），则 `T` 步内就有接受见证。

不需要前端步数界：`T` 的 `k = |FrontState| + 1`、`m = 3` 直接吃鸽笼。 -/
theorem chain_accept_within_configCount
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (q : ℕ[X]) (x : List Bool)
    (hspace : ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
      ((chainOf B l (Hof (coeffsOf q)) CT).run t
          ((chainOf B l (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ d + d)
    (hacc : ∃ t, ((chainOf B l (Hof (coeffsOf q)) CT).run t
          ((chainOf B l (Hof (coeffsOf q)) CT).init x)).state
        = (chainOf B l (Hof (coeffsOf q)) CT).accept) :
    ∃ T0 ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
      ((chainOf B l (Hof (coeffsOf q)) CT).run T0
          ((chainOf B l (Hof (coeffsOf q)) CT).init x)).state
        = (chainOf B l (Hof (coeffsOf q)) CT).accept := by
  rw [sliceMachineForAll_T]
  exact exists_accept_le_of_space (chainOf B l (Hof (coeffsOf q)) CT)
    ((chainOf B l (Hof (coeffsOf q)) CT).init x) (by omega) (by simp) hspace hacc

/-- **`hT0` 的语言半版**：`x ∈ sliceOf W q` ⇒ `rawChain` 在 `T` 步内有接受见证。

这就是 `sliceFamilyCorrect_all` 的 `hT0` 前提，**前提清单与它逐字对齐**：
语言半的五条机器事实 + `hbr` + `hclean`（都是 `sliceFamilyCorrect_all` 已有的输入），
再加上空间半 `hspace`（那份文件的 `hspace` 前提逐字相同），
`hT0` 本身不再是前提。 -/
theorem hT0_of_mem_slice
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ)
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCTs : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {W : Language}
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    (hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
        ((chainOf B l (Hof (coeffsOf q)) CT).run t
            ((chainOf B l (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ d + d)
    (q : ℕ[X]) (x : List Bool) (hm : 1 ≤ q.eval x.length) (hx : x ∈ sliceOf W q) :
    ∃ T0 ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
      ((chainOf B l (Hof (coeffsOf q)) CT).run T0
          ((chainOf B l (Hof (coeffsOf q)) CT).init x)).state
        = (chainOf B l (Hof (coeffsOf q)) CT).accept := by
  have hacc := (sliceMachineForAll_accepts_iff (hsteps := hsteps) (ctsteps := ctsteps)
    B l Hof CT hH hCTs hblank hne hsA hsR hl hbr b hclean q x hm).2 hx
  exact chain_accept_within_configCount B l Hof CT d q x (hspace q x hm) hacc

end HT0

/-! ## 4. `sliceFamilyCorrect_all` 去掉 `hT0` 前提（修正版）

L54 §3 的 `sliceFamilyCorrect_all` 把 `hT0` 写成**无条件**：

```lean
(hT0 : ∀ q x, 1 ≤ q.eval |x| → ∃ T0 ≤ T, run T0 init = accept)
```

这条**恒假**（只要有一个非成员 `x` 使 `q.eval |x| ≥ 1`，语言半 `sliceMachineForAll_accepts_iff`
就说它不接受，于是 `∃ T0` 不成立）——所以那份定理的前提在一般 `W` 上不可满足
（定理本身**真空成立**）。正确形状是把 `hT0` 挂在 `x ∈ sliceOf W q` 上；
而挂了之后 `hT0_of_mem_slice` 直接给证。本节的
`sliceFamilyCorrect_all_pigeon` 就是**去掉 `hT0` 前提**的装配：只剩空间半 `hspace`
与退化格 `hzero` 两条真前提。 -/

section Correct

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

open PvsNP (OAcceptsInSpace)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM FrontState)
open PvsNP.EnumChainFull (entryTape)
open PvsNP.SliceFamilyCoeffs (coeffsOf sliceMachineForAll sliceMachineForAll_OAccepts_iff
  mem_sliceOf_of_OAccepts)

/-- **`sliceFamilyCorrect_all`（`hT0` 已消掉）**：除空间半与退化格外，全部由语言半 + 鸽笼给出。 -/
theorem sliceFamilyCorrect_all_pigeon
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool) {W : Language}
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCTs : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    (hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
        ((chainOf B l (Hof (coeffsOf q)) CT).run t
            ((chainOf B l (Hof (coeffsOf q)) CT).init x)).space
          ≤ (sliceMachineForAll B l Hof CT d q).S x.length)
    (hzero : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
      x ∉ sliceOf W q ∧
        ¬ ∃ T0, ((chainOf B l (Hof (coeffsOf q)) CT).run T0
          ((chainOf B l (Hof (coeffsOf q)) CT).init x)).state
            = (chainOf B l (Hof (coeffsOf q)) CT).accept) :
    ∀ (q : ℕ[X]) (x : List Bool),
      (x ∈ sliceOf W q ↔
        OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x
          ((sliceMachineForAll B l Hof CT d q).S x.length)
          ((sliceMachineForAll B l Hof CT d q).T x.length)) := by
  intro q x
  by_cases hm : 1 ≤ q.eval x.length
  · constructor
    · intro hx
      obtain ⟨T0, hT0, hacc0⟩ :=
        hT0_of_mem_slice B l Hof CT d hH hCTs hblank hne hsA hsR hl hbr b hclean
          hspace q x hm hx
      have hstab : (chainOf B l (Hof (coeffsOf q)) CT).run
            ((sliceMachineForAll B l Hof CT d q).T x.length)
            ((chainOf B l (Hof (coeffsOf q)) CT).init x)
          = (chainOf B l (Hof (coeffsOf q)) CT).run T0
            ((chainOf B l (Hof (coeffsOf q)) CT).init x) :=
        TM.run_stable (M := chainOf B l (Hof (coeffsOf q)) CT) (Or.inl hacc0) hT0
      refine (sliceMachineForAll_OAccepts_iff B l Hof CT d q A x
        ((sliceMachineForAll B l Hof CT d q).S x.length)
        ((sliceMachineForAll B l Hof CT d q).T x.length)).mpr ⟨?_, ?_⟩
      · rw [hstab]; exact hacc0
      · intro t ht
        rcases Nat.lt_or_ge T0 t with hlt | hle
        · obtain ⟨e, he⟩ : ∃ e, t = T0 + e := ⟨t - T0, by omega⟩
          subst he
          rw [TM.run_add, TM.run_of_halted (M := chainOf B l (Hof (coeffsOf q)) CT)
            (Or.inl hacc0) e]
          exact hspace q x hm T0 hT0
        · exact hspace q x hm t (le_trans hle hT0)
    · intro hO
      exact PvsNP.SliceFamilyCoeffs.mem_sliceOf_of_OAccepts (hsteps := hsteps) (ctsteps := ctsteps)
        B l Hof CT d hH hCTs hblank hne hsA hsR hl hbr b hclean q x hm A _ _ hO
  · have h0 : q.eval x.length = 0 := by omega
    obtain ⟨hnmem, hnacc⟩ := hzero q x h0
    constructor
    · intro hx; exact absurd hx hnmem
    · intro hO
      have hraw := ((sliceMachineForAll_OAccepts_iff B l Hof CT d q A x
        ((sliceMachineForAll B l Hof CT d q).S x.length)
        ((sliceMachineForAll B l Hof CT d q).T x.length)).mp hO).1
      exact absurd ⟨_, hraw⟩ hnacc

end Correct

/-! ## 5. `hfront` 实例：前端步数账 ⇒ `configCount` 形状

任务书要求的「把前端机（`Hof ▸ CT`，步数 `frontSteps`）塞进 `configCount`」那条：
这里给逐点版与 `∃d` 版的**包装**（引擎是 L50 `frontSteps_le_configCount` / L52
`exists_d_frontSteps_coeffsOf`）。

⚠️ 与 §4 的发现对照：**`hT0` 用不上这一节**——鸽笼已经把接受见证压进 `configCount`，
与前端步数无关。这条只对「不靠鸽笼、直接数步数」的路线有用。
而且它离可用还差一步：`hfront` 的**数值内容**（`hsteps n`、`ctsteps n` 的具体值，
由 `EvalPolyTM`/`CT` 真机的步数给出）不在本文件范围。 -/

section HFront

open PvsNP.EvalPolyTM (polyEval)

/-- 逐点版 `hfront` 实例：前端步数账 + 指数预算 ⇒ `frontSteps ≤ configCount`。 -/
theorem hfront_le_configCount {k mw : ℕ} (hk : 1 ≤ k) (hmw : 1 ≤ mw)
    (coeffs : List ℕ) (hsteps ctsteps : ℕ → ℕ) (b d : ℕ)
    (hfront : ∀ x : List Bool,
      2 * x.length + 6 + hsteps x.length + ctsteps (polyEval coeffs x.length)
      ≤ 2 ^ (polyEval coeffs x.length) * (b + 2 * polyEval coeffs x.length + 7)
        + (b + polyEval coeffs x.length + 2))
    (hS : ∀ x : List Bool, 3 * polyEval coeffs x.length + b + 8 ≤ x.length ^ d + d) :
    ∀ x : List Bool,
      SliceFamilyFront.frontSteps coeffs hsteps ctsteps x ≤ configCount k mw (x.length ^ d + d) :=
  fun x => SliceFamilyHalt.frontSteps_le_configCount hk hmw coeffs hsteps ctsteps x b d
    (hfront x) (hS x)

/-- `∃d` 版（`d` 由 `q` 的多项式增长给，与 `d` 的显式下界无关）。 -/
theorem exists_d_hfront_le_configCount {k mw : ℕ} (hk : 1 ≤ k) (hmw : 1 ≤ mw)
    (coeffs : List ℕ) (hsteps ctsteps : ℕ → ℕ) (b : ℕ)
    (hfront : ∀ n : ℕ, 2 * n + 6 + hsteps n + ctsteps (polyEval coeffs n)
      ≤ 2 ^ (polyEval coeffs n) * (b + 2 * polyEval coeffs n + 7)
        + (b + polyEval coeffs n + 2))
    (hpe : PolyStep (fun n => polyEval coeffs n)) :
    ∃ d : ℕ, ∀ x : List Bool,
      SliceFamilyFront.frontSteps coeffs hsteps ctsteps x ≤ configCount k mw (x.length ^ d + d) :=
  SliceFamilyHalt.exists_d_frontSteps_bound b k mw hk hmw coeffs hpe hsteps ctsteps hfront

end HFront

end PvsNP

#print axioms PvsNP.eq_of_padG
#print axioms PvsNP.cfg_extG
#print axioms PvsNP.encodeG_inj
#print axioms PvsNP.exists_repeat_of_spaceG
#print axioms PvsNP.exists_accept_le_of_space
#print axioms PvsNP.exists_accept_le_of_space_all
#print axioms PvsNP.pigeonholeAccept
#print axioms PvsNP.chain_accept_within_configCount
#print axioms PvsNP.hT0_of_mem_slice
#print axioms PvsNP.sliceFamilyCorrect_all_pigeon
#print axioms PvsNP.hfront_le_configCount
#print axioms PvsNP.exists_d_hfront_le_configCount
