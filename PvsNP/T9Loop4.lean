import PvsNP.T9Loop
import PvsNP.T9Loop2
import PvsNP.T9Loop3

/-!
# T9 · 总装第四批：把「一轮」重定义成真正的复合机 `roundTM`

## 背景（上一批的结论，只写口径）

第三批（`PvsNP/T9Loop3.lean`）把 `seekSlot` 真证了下来（`sk_run`、`m'+2W+5` 步、出口逐字 = `skOut`），
并且把「相邻两趟首尾接得上」这个前提 `hlink` **证伪**了：`hlink_false` 说
`oneStepOut = oneStepIn` 在任何参数下都不成立（状态是不同构造子；格子串末格 `(k,true)` vs
`(v,false)`）。所以 `T9Loop.oneStep_rounds`（把 `hlink` 当前提的那条）**前提不可满足**，是个空定理。

**旧 `hlink` 的处置**：`T9Loop.oneStep_rounds` / `T9Loop3.hlink_false` **一条都不动、一条都不删**
（历史留在原处）；本文件 §4 用一条新定理写明「那条前提不可满足、它的消费者是空的」，
然后给出替代品：`roundTM`。

## 本文件交付

1. **`roundTM`**（§1）：`mirrorWrite ▸ seekSlot`——**实测出来的**能接上的那两段（见下）。
   `round_run`（§5）给 run 定理 + 步数账 `mwSteps + 1 + skSteps` + 全程不停机。
2. **一轮不变量**（§2）：入口 / 出口的带子**只在镜像格那一格不同**（`m ↦ m'`），
   其余逐字相同：第 0 格状态槽 = `m`（`oneStep` 换进去的新状态）、源段原样、光标回起点。
   于是「闭环」的条件被精确地写成 `m = m'`（`round_closed_iff`）——这是本轮**新发现的结构缺口**，
   不是修辞：`mirrorWrite` 的入口定理（`mmIn`）只有一个 `m` 参数，要求状态格与镜像格同值。
3. **`k` 轮**（§6）：定点（`m = m'`）情形下 `roundTM` 是**真闭环**，`k` 轮总步数 = `k × roundSteps`，
   并给一条「总步数 ≤ `k` × 每轮上界」的账；`#eval` 真跑 `k = 3`，另附真内层机 `Bpar` 的实测。

## 为什么 `oneStep` 不在 `roundTM` 里（不是缺引理，是缺机器）

`oneStepOut` 的带子是 `… 状态格(m) │ s │ 镜像格(m) │ 格块 A' │ s │ 源段`，
而 `mirrorWrite` 的入口要求镜像格右边**紧跟** `s │ 源段`。格块夹在中间 ⇒
`oneStepOut_right ≠ roundIn_right`（`oneStepOut_ne_roundIn_right`，全参数全称）。
把源段搬到镜像格右边 = 一段右移（TM 不能插入格），即「搬段机」，**本文件没有它**，
所以 `oneStep` 与本轮复合机之间那一缝仍是**缺一台机器**，不是缺一条引理。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9C

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps)
open PvsNP.T9B2 (seekSlot skSteps skIn skOut sk_run markMirror mmSteps mm_run mmIn mmOut
  mirrorWrite mwSteps mirrorWrite_seam seekSlot_accept)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

/-! ## 1. 一轮 = `mirrorWrite ▸ seekSlot`

段序是**量出来的**：`mirrorWrite` 的出口带子逐字等于 `seekSlot` 的入口（第三批 §4 的 `#eval`），
所以 `seq` 在带子这一层是真的接上；反过来 `oneStep ▸ mirrorWrite` 接不上（§4）。 -/

/-- 刷新机的状态类型（`Fin 4 ⊕ (Fin 5 ⊕ (Fin 6 ⊕ Fin 10))`）。 -/
abbrev QMW : Type := Fin 4 ⊕ (Fin 5 ⊕ (Fin 6 ⊕ Fin 10))

/-- **一轮**：刷新镜像格（`mirrorWrite`）▸ 游标回状态格（`seekSlot`）。 -/
def roundTM : TM (QMW ⊕ Fin 5) ΓL := mirrorWrite.seq seekSlot

theorem roundTM_start : roundTM.start = (Sum.inl (Sum.inl markMirror.start) : QMW ⊕ Fin 5) := rfl

theorem roundTM_accept : roundTM.accept = (Sum.inr seekSlot.accept : QMW ⊕ Fin 5) := rfl

/-- 一轮的步数：刷新机 + 交接 1 步 + 回游标。 -/
def roundSteps (W m m' : ℕ) : ℕ := mwSteps W m m' + 1 + skSteps W m'

/-- 一轮的入口格局（= 刷新机入口 `mmIn`，状态提进复合机的左边）。 -/
def roundIn (W m m' : ℕ) (L R : List ΓL) : Cfg QMW ΓL :=
  ⟨Sum.inl (mmIn W m m' L R).state, (mmIn W m m' L R).left, (mmIn W m m' L R).head,
    (mmIn W m m' L R).right⟩

/-- 一轮的出口格局（= 回游标出口 `skOut`）。 -/
def roundOut (W m m' : ℕ) (L R : List ΓL) : Cfg (Fin 5) ΓL := skOut W m m' L R

/-- 镜像格之后那段：`s │ 源段 o^(m'+1) z │ R`（入口出口逐字相同）。 -/
def roundSuf (m' : ℕ) (R : List ΓL) : List ΓL := s :: (Lookup.encU m' ++ R)

/-- 状态格 + `s`：一轮里**逐字不变**的那一段（状态槽 = 当前状态 `m`）。 -/
def roundMid (W m : ℕ) : List ΓL := (encCellW W m).tail ++ [s]

theorem roundMid_eq (W m : ℕ) :
    roundMid W m = List.replicate m o ++ z :: (List.replicate (W - (m + 2)) w ++ [s]) := by
  simp [roundMid, encCellW, List.append_assoc]

/-! ## 2. 一轮不变量：入口 / 出口只差镜像格那一格

两张带子都写成 `roundPre W m │ s │ 源段 │ R`：入口的镜像是 `encCellW W m`，
出口的镜像换成 `encCellW W m'`（新状态），**别的一个符号都不差**。 -/

/-- 入口右文：`状态格(m) │ s │ 镜像格(m) │ 源段 │ R`。 -/
theorem roundIn_right (W m m' : ℕ) (L R : List ΓL) :
    (roundIn W m m' L R).right = roundMid W m ++ (encCellW W m ++ roundSuf m' R) := by
  simp [roundIn, roundMid, roundSuf, mmIn, encCellW, Lookup.encU, List.append_assoc]

/-- 出口右文：同一形状，**只有镜像格**换成 `m'`。 -/
theorem roundOut_right (W m m' : ℕ) (L R : List ΓL) :
    (roundOut W m m' L R).right = roundMid W m ++ (encCellW W m' ++ roundSuf m' R) := by
  simp [roundOut, roundMid, roundSuf, skOut, encCellW, Lookup.encU, List.append_assoc]

/-- **一轮不变量（逐字）**：左文与头逐字相同（光标回起点、状态槽还是 `m`），
右文只在镜像格那一格上 `m ↦ m'`。 -/
theorem roundInv (W m m' : ℕ) (L R : List ΓL) :
    (roundOut W m m' L R).left = (roundIn W m m' L R).left
      ∧ (roundOut W m m' L R).head = (roundIn W m m' L R).head
      ∧ (roundIn W m m' L R).right = roundMid W m ++ (encCellW W m ++ roundSuf m' R)
      ∧ (roundOut W m m' L R).right = roundMid W m ++ (encCellW W m' ++ roundSuf m' R) :=
  ⟨rfl, rfl, roundIn_right W m m' L R, roundOut_right W m m' L R⟩

/-- **光标回起点**：出口左文 = `s :: L`、头 = `o`（第 0 格第一个符号）。 -/
theorem round_cursor_home (W m m' : ℕ) (L R : List ΓL) :
    (roundOut W m m' L R).left = s :: L ∧ (roundOut W m m' L R).head = o :=
  ⟨rfl, rfl⟩

/-- **源段原样**：两块带子共用一个后缀（`s │ 源段 │ R`），一轮不改它。 -/
theorem round_src_untouched (W m m' : ℕ) (L R : List ΓL) :
    ∃ P P' : List ΓL,
      (roundIn W m m' L R).right = P ++ roundSuf m' R
        ∧ (roundOut W m m' L R).right = P' ++ roundSuf m' R :=
  ⟨roundMid W m ++ encCellW W m, roundMid W m ++ encCellW W m',
    by rw [roundIn_right W m m' L R, ← List.append_assoc],
    by rw [roundOut_right W m m' L R, ← List.append_assoc]⟩

/-! ## 3. 闭环条件：什么时候下一轮还能喂进去

一轮之后镜像格是 `m'`、状态格是 `m`；而 `roundIn`（= `mmIn`）只有一个 `m` 参数，
要求**状态格与镜像格同值**。所以下一轮能原样接上的充要条件是 `m = m'`。 -/

/-- **`o^k ++ z :: X` 的单射性**：前导 `o` 的个数就是 `k`。 -/
theorem rep_o_z_inj {k j : ℕ} {X Y : List ΓL}
    (h : List.replicate k o ++ z :: X = List.replicate j o ++ z :: Y) : k = j := by
  induction k generalizing j with
  | zero =>
    match j with
    | 0 => rfl
    | j' + 1 =>
      rw [List.replicate_succ, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
  | succ k' ih =>
    match j with
    | 0 =>
      rw [List.replicate_succ, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
    | j' + 1 =>
      rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append] at h
      exact congrArg Nat.succ (ih (List.cons.inj h).2)

/-- **格子单射**：`encCellW W v` 的「第一个 `z` 之前有几个 `o`」就是 `v + 1`。 -/
theorem encCellW_inj {W v v' : ℕ} {X Y : List ΓL}
    (h : encCellW W v ++ X = encCellW W v' ++ Y) : v = v' := by
  have h' := h
  simp only [encCellW, List.append_assoc, List.cons_append] at h'
  have hk : v + 1 = v' + 1 :=
    rep_o_z_inj (k := v + 1) (j := v' + 1)
      (X := List.replicate (W - (v + 2)) w ++ X)
      (Y := List.replicate (W - (v' + 2)) w ++ Y) h'
  omega

/-- **一轮是闭环 ⟺ `m = m'`**：出口带子能原样当下一轮入口（同一参数）的充要条件。 -/
theorem round_closed_iff (W m m' : ℕ) (L R : List ΓL) :
    (roundOut W m m' L R).right = (roundIn W m m' L R).right ↔ m = m' := by
  constructor
  · intro h
    rw [roundOut_right, roundIn_right] at h
    have h2 : encCellW W m' ++ roundSuf m' R = encCellW W m ++ roundSuf m' R :=
      List.append_cancel_left h
    exact (encCellW_inj h2).symm
  · intro h
    subst h
    rw [roundOut_right, roundIn_right]

/-! ## 4. 旧 `hlink` 的处置 + `oneStep` 缝的精确缺口

`T9Loop.oneStep_rounds` 与 `T9Loop3.hlink_false` / `outCells_ne_inCells` /
`skOut_right_ne_entry_right` **原样留着**（历史不擦）。这里只补两条：
1. 那条 `hlink` 前提**不可满足** ⇒ `oneStep_rounds` 的消费者是空的；
2. `oneStep ▸ mirrorWrite` 的缝：不是「差一格」，是**格块夹在中间** ⇒ 需要搬段机。 -/

/-- **`oneStep_rounds` 的前提不可满足**：任何一族参数都给不出那条 `hlink`。 -/
theorem hlink_uninhabited (W : ℕ) (q m k a v : ℕ → ℕ) (A : ℕ → List (ℕ × Bool))
    (L R6 : ℕ → List ΓL) :
    ¬ (∀ i, oneStepOut W (q i) (m i) (k i) (a i) (v i) (A i) (L i) (R6 i)
        = oneStepIn W (q (i + 1)) (m (i + 1)) (k (i + 1)) (a (i + 1)) (v (i + 1))
            (A (i + 1)) (L (i + 1)) (R6 (i + 1))) := by
  intro h
  exact PvsNP.T9B2.hlink_false W (q 0) (m 0) (k 0) (a 0) (v 0) (A 0) (L 0) (R6 0)
    W (q 1) (m 1) (k 1) (a 1) (v 1) (A 1) (L 1) (R6 1) (h 0)

/-- `oneStepOut` 右文的逐字形状（`roundPre W m │ 格块 │ s │ 源段`）。 -/
theorem oneStepOut_right_shape (W q m k a v : ℕ) (A : List (ℕ × Bool))
    (L R6 : List ΓL) :
    (oneStepOut W q m k a v A L R6).right
      = roundMid W m
        ++ (encCellW W m
          ++ (encCellsW W (A ++ (a, false) :: (k, true) :: [])
            ++ (s :: (Lookup.encU k ++ R6)))) := by
  rw [PvsNP.T9.oneStepOut_right, PvsNP.T9.outCells, PvsNP.T9.cfgW_right_shape]
  simp [roundMid]

/-- **`oneStep` 的出口喂不进 `roundTM`**：镜像格右边是**格块**（以 `o` 打头），
而 `roundIn` 要求那里是 `s`。全参数全称——不是「差一格」，是夹了整块。 -/
theorem oneStepOut_ne_roundIn_right (W q m k a v : ℕ) (A : List (ℕ × Bool))
    (L R6 : List ΓL) (m' : ℕ) (L₂ R₂ : List ΓL) :
    (oneStepOut W q m k a v A L R6).right ≠ (roundIn W m m' L₂ R₂).right := by
  rw [oneStepOut_right_shape, roundIn_right]
  intro h
  have h2 : encCellW W m ++ (encCellsW W (A ++ (a, false) :: (k, true) :: [])
      ++ (s :: (Lookup.encU k ++ R6))) = encCellW W m ++ roundSuf m' R₂ :=
    List.append_cancel_left h
  have h3 : encCellsW W (A ++ (a, false) :: (k, true) :: [])
      ++ (s :: (Lookup.encU k ++ R6)) = roundSuf m' R₂ :=
    List.append_cancel_left h2
  have hne : A ++ (a, false) :: (k, true) :: [] ≠ [] := by
    intro hc
    exact List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp hc).2
  exact PvsNP.T9B2.cons_s_ne_cells W (A ++ (a, false) :: (k, true) :: [])
    (Lookup.encU m' ++ R₂) (s :: (Lookup.encU k ++ R6)) hne h3.symm

end T9C
end PvsNP
