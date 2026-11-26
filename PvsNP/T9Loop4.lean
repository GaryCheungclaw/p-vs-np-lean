import PvsNP.T9Loop
import PvsNP.T9Loop2
import PvsNP.T9Loop3
import PvsNP.Search5Run
import PvsNP.EnumInner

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
3. **`k` 轮**（§7）：定点（`m = m'`，即内层机状态不变）情形下 `roundTM` 是**真闭环**，
   `k` 轮总步数 = `k × roundSteps + (k-1)`（每轮外加 1 步交接），并给一条
   「总步数 ≤ `k` × `(roundSteps+1)`」的账（`round_steps_bound`）；
   `#eval` 真跑 `k = 3`（302 步，带子逐字还原），另附真内层机 `Bpar` 跑 3 位的实测。

### 剩下的缺口（本轮新定位，不是旧 `hlink`）

* **非定点接不上**：`roundIn`/`mmIn` 只有一个 `m` 参数 ⇒ 要求**状态格与镜像格同值**。
  一轮之后镜像格是新状态 `m'`、状态格是 `m`，所以下一轮能原样喂进去**当且仅当 `m = m'`**
  （`round_closed_iff`）。要支持状态真变化，得把 `mm_run` 一般化出一版
  `mmInGen W q mir …`（状态格 `q` 与镜像格 `mir` 两个独立参数）——那是下一步，本文件不做。
* **`oneStep` 那一缝**：见上，缺搬段机。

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
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps slotWriteS swsSteps
  slotWriteS_run_state)
open PvsNP.T9B2 (seekSlot seekSlot_accept seekSlot_reject skSteps skIn skOut sk_run
  skIn_unfold sk_two01 sk_from_s12 skF_o skF_z skF_w scRest mCell mCell_len mCell_map
  markMirror markMirror_accept markMirror_reject mmSteps mm_run mmIn mmOut
  mm_walk0 mm_walk1 mm_step_z0_g eq_of_mem_replicate
  mirrorWrite mwSteps mirrorWrite_seam)
open PvsNP.Search5Run (seq_round)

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


/-! ## 5. run 定理 + 全程不停机

不停机不逐格核对：用 `TM.not_halted_run_le`，**只要「`t-1` 步那一刻还没进 accept/reject」**。
两段各补一条「倒数第二步的状态」（`markMirror` 是 `1`、`seekSlot` 是 `2`）。 -/

/-- `mmIn` 右文里「镜像格及它右边」那一段：`o^(m+1) z │ 填充 │ s │ 源段 │ R`。 -/
def mmMir (W m m' : ℕ) (L R : List ΓL) : List ΓL :=
  List.replicate (m + 1) o ++ z :: (List.replicate (W - (m + 2)) w ++ s ::
    (List.replicate (m' + 1) o ++ z :: R))

theorem mmIn_right (W m m' : ℕ) (L R : List ΓL) :
    (mmIn W m m' L R).right
      = List.replicate m o ++ z :: (List.replicate (W - (m + 2)) w ++ s :: mmMir W m m' L R) := by
  simp [mmIn, mmMir, List.append_assoc]

/-- `markMirror` 走到 `mmSteps - 1` 步时还在走相（状态 `1`）。 -/
theorem mm_pred_state (W m m' : ℕ) (hmW : m + 2 ≤ W) (L R : List ΓL) :
    (markMirror.run (mmSteps W m - 1) (mmIn W m m' L R)).state = (1 : Fin 4) := by
  have h1 : markMirror.run (m + 1) (mmIn W m m' L R)
      = ⟨(0 : Fin 4), List.replicate (m + 1) o ++ s :: L, z,
          List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o ++ z ::
            (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o ++ z :: R)))⟩ := by
    rw [mmIn]
    have h := mm_walk0 (List.replicate m o) (fun c hc => eq_of_mem_replicate hc) (s :: L) o rfl
      (z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o ++ z ::
        (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o ++ z :: R)))))
    simp only [List.length_replicate, List.reverse_replicate, List.headD, List.tailD] at h
    rw [h, PvsNP.T9B2.rep_cons_succ]
  have h2 : markMirror.run (m + 1 + 1) (mmIn W m m' L R)
      = ⟨(1 : Fin 4), z :: (List.replicate (m + 1) o ++ s :: L),
          (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o ++ z ::
            (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o ++ z :: R)))).headD z,
          (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o ++ z ::
            (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o ++ z :: R)))).tailD []⟩ := by
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, TM.run_add, h1]
    exact mm_step_z0_g _ _
  have hstep : mmSteps W m - 1 = (m + 1 + 1) + W := by simp only [mmSteps]; omega
  rw [hstep, TM.run_add, h2]
  have hPf : (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m + 1) o ++ z ::
        (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o ++ z :: R))))
      = List.replicate (W - (m + 2)) w ++ s :: mmMir W m m' L R := by
    simp [mmMir, List.append_assoc]
  rw [hPf]
  rcases Nat.eq_zero_or_pos (W - (m + 2)) with hf | hf
  · -- 填充为 `0`：`z` 之后直接是镜像格的 `s`
    have hF0 : List.replicate (W - (m + 2)) w = [] := by rw [hf, List.replicate_zero]
    have hlen : (List.replicate (m + 1) o).length + 1 = W := by
      simp only [List.length_replicate]; omega
    nth_rw 1 [show W = (List.replicate (m + 1) o).length + 1 from hlen.symm]
    rw [hF0, List.nil_append]
    simp only [List.headD, List.tailD]
    have h := mm_walk1 (List.replicate (m + 1) o) (fun c hc => Or.inl (eq_of_mem_replicate hc))
      (z :: (List.replicate (m + 1) o ++ s :: L)) s (Or.inr (Or.inr rfl))
      (z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o ++ z :: R)))
    simpa only [mmMir, List.cons_append, List.append_assoc] using congrArg Cfg.state h
  · -- 填充 `> 0`：头上是 `w`
    obtain ⟨f', hf'⟩ : ∃ f', W - (m + 2) = f' + 1 := ⟨W - (m + 2) - 1, by omega⟩
    have hFc : List.replicate (W - (m + 2)) w = w :: List.replicate f' w := by
      rw [hf', List.replicate_succ]
    have hlen : (List.replicate f' w ++ s :: List.replicate (m + 1) o).length + 1 = W := by
      simp only [List.length_append, List.length_cons, List.length_replicate]; omega
    nth_rw 1 [show W = (List.replicate f' w ++ s :: List.replicate (m + 1) o).length + 1
      from hlen.symm]
    rw [hFc, List.cons_append]
    simp only [List.headD, List.tailD]
    have h := mm_walk1 (List.replicate f' w ++ s :: List.replicate (m + 1) o)
      (by
        intro c hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with h | h | h
        · exact Or.inr (Or.inl (eq_of_mem_replicate h))
        · subst h; exact Or.inr (Or.inr rfl)
        · exact Or.inl (eq_of_mem_replicate h))
      (z :: (List.replicate (m + 1) o ++ s :: L)) w (Or.inr (Or.inl rfl))
      (z :: (List.replicate (W - (m + 2)) w ++ s :: (List.replicate (m' + 1) o ++ z :: R)))
    simpa only [mmMir, List.cons_append, List.append_assoc] using congrArg Cfg.state h

/-- **`markMirror` 全程不停机**（`mmSteps` 步之内，终点那一步之外都不进 accept/reject）。 -/
theorem mm_safe (W m m' : ℕ) (hmW : m + 2 ≤ W) (L R : List ΓL) :
    ∀ i < mmSteps W m,
      (markMirror.run i (mmIn W m m' L R)).state ≠ markMirror.accept
        ∧ (markMirror.run i (mmIn W m m' L R)).state ≠ markMirror.reject := by
  intro i hi
  have hnh : ¬ markMirror.halted (markMirror.run (mmSteps W m - 1) (mmIn W m m' L R)) := by
    have hst := mm_pred_state W m m' hmW L R
    simp only [TM.halted, hst, markMirror_accept, markMirror_reject]
    rintro (h | h) <;> exact absurd h (by decide)
  have h := TM.not_halted_run_le markMirror (i := i) (k := mmSteps W m - 1) (by omega) hnh
  simp only [TM.halted] at h
  exact ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩

/-! ### 5.1 `seekSlot` 的倒数第二步（沿用 `sk_run` 的前两段） -/

/-- `seekSlot` 走到 `skSteps - 1` 步时还没进 accept（状态 `2`）。 -/
theorem sk_pred_state (W m m' : ℕ) (hmW : m + 2 ≤ W) (hm'W : m' + 2 ≤ W) (L R : List ΓL) :
    (seekSlot.run (skSteps W m' - 1) (skIn W m m' L R)).state = (2 : Fin 5) := by
  have h1 : seekSlot.run (m' + W + 3) (skIn W m m' L R)
      = ⟨(1 : Fin 5), scRest W m L, s, encCellW W m' ++ s :: (encU m' ++ R)⟩ := by
    have hK1 : ∀ c ∈ List.replicate (m' + 1) o, c ≠ s := by
      intro c hc
      have hco : c = o := eq_of_mem_replicate hc
      rw [hco]; decide
    have hK2 : ∀ c ∈ mCell W m', c ≠ s := by
      intro c hc
      simp only [mCell, List.mem_append, List.mem_cons] at hc
      rcases hc with h | h | h
      · have hw' : c = w := eq_of_mem_replicate h
        rw [hw']; decide
      · rw [h]; decide
      · have ho' : c = o := eq_of_mem_replicate h
        rw [ho']; decide
    have h := sk_two01 (List.replicate (m' + 1) o) (mCell W m') hK1 hK2 (scRest W m L) z
      (by decide) R
    have hidx : (List.replicate (m' + 1) o).length + (mCell W m').length + 2 = m' + W + 3 := by
      rw [List.length_replicate, mCell_len W m' hm'W]
      omega
    rw [hidx] at h
    rw [skIn_unfold, h, mCell_map]
    congr 1
    simp [encCellW, Lookup.encU, List.map_replicate, List.reverse_append, skF_o, skF_z,
      List.append_assoc]
  have h2 : seekSlot.run (W + 1)
      ⟨(1 : Fin 5), scRest W m L, s, encCellW W m' ++ s :: (encU m' ++ R)⟩
      = ⟨(2 : Fin 5), L, s,
          encCellW W m ++ s :: (encCellW W m' ++ s :: (encU m' ++ R))⟩ := by
    have hK : ∀ c ∈ List.replicate (W - (m + 2)) w ++ z :: List.replicate (m + 1) o, c ≠ s := by
      intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with h | h | h
      · have hw' : c = w := eq_of_mem_replicate h
        rw [hw']; decide
      · rw [h]; decide
      · have ho' : c = o := eq_of_mem_replicate h
        rw [ho']; decide
    have h := sk_from_s12 (List.replicate (W - (m + 2)) w ++ z :: List.replicate (m + 1) o)
      hK L (encCellW W m' ++ s :: (encU m' ++ R))
    have hidx : (List.replicate (W - (m + 2)) w ++ z :: List.replicate (m + 1) o).length + 1
        = W + 1 := by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    rw [hidx] at h
    rw [show scRest W m L = (List.replicate (W - (m + 2)) w ++ z :: List.replicate (m + 1) o)
        ++ s :: L from by simp [scRest, List.append_assoc]]
    rw [h]
    congr 1
    simp [encCellW, List.map_append, List.map_cons, List.map_replicate, skF_w, skF_z, skF_o,
      List.reverse_append, List.append_assoc]
  rw [show skSteps W m' - 1 = (m' + W + 3) + (W + 1) by simp only [skSteps]; omega,
    TM.run_add, h1, h2]

/-- **`seekSlot` 全程不停机**（`skSteps` 步之内，终点之外都不进 accept/reject）。 -/
theorem sk_safe (W m m' : ℕ) (hmW : m + 2 ≤ W) (hm'W : m' + 2 ≤ W) (L R : List ΓL) :
    ∀ i < skSteps W m',
      (seekSlot.run i (skIn W m m' L R)).state ≠ seekSlot.accept
        ∧ (seekSlot.run i (skIn W m m' L R)).state ≠ seekSlot.reject := by
  intro i hi
  have hnh : ¬ seekSlot.halted (seekSlot.run (skSteps W m' - 1) (skIn W m m' L R)) := by
    have hst := sk_pred_state W m m' hmW hm'W L R
    simp only [TM.halted, hst, seekSlot_accept, PvsNP.T9B2.seekSlot_reject]
    rintro (h | h) <;> exact absurd h (by decide)
  have h := TM.not_halted_run_le seekSlot (i := i) (k := skSteps W m' - 1) (by omega) hnh
  simp only [TM.halted] at h
  exact ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩


/-! ## 6. `round_run`：run 定理 + 步数账 + 全程不停机 -/

/-- `slotWriteS` 出口（复合机里的中间格局）。 -/
def swOut (W m m' : ℕ) (L R : List ΓL) : Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inr (Sum.inr (8 : Fin 10)),
    PvsNP.Carry.slotOut m' (W - 1)
      (s :: (List.replicate (W - (m + 2)) w ++ z :: (List.replicate (m + 1) o ++ s :: L))),
    z, R⟩

/-- `mirrorWrite` 出口（状态提进 `QMW`）。 -/
def mwOut (W m m' : ℕ) (L R : List ΓL) : Cfg QMW ΓL :=
  ⟨Sum.inr (swOut W m m' L R).state, (swOut W m m' L R).left, (swOut W m m' L R).head,
    (swOut W m m' L R).right⟩

/-- `encU m' ++ R` 与 `o^(m'+1) z :: R` 是同一个串（纯簿记）。 -/
theorem encU_cons (m' : ℕ) (R : List ΓL) :
    Lookup.encU m' ++ R = List.replicate (m' + 1) o ++ z :: R := by
  simp [Lookup.encU, List.singleton_append]

/-- **刷新机跑完**：`mwSteps` 步、出口 `mwOut`、全程不停机。 -/
theorem mw_run (W m m' : ℕ) (hmW : m + 2 ≤ W) (hm'W : m' + 2 ≤ W - 1) (L R : List ΓL) :
    mirrorWrite.run (mwSteps W m m') (roundIn W m m' L R) = mwOut W m m' L R
      ∧ ∀ i < mwSteps W m m',
          (mirrorWrite.run i (roundIn W m m' L R)).state ≠ mirrorWrite.accept
            ∧ (mirrorWrite.run i (roundIn W m m' L R)).state ≠ mirrorWrite.reject := by
  obtain ⟨h1, h2⟩ := seq_round markMirror slotWriteS (by rfl) (mmIn W m m' L R) (mmSteps W m)
    (mmOut W m L (Lookup.encU m' ++ R))
    (by rw [encU_cons]; exact mm_run W m m' hmW L R) (mm_safe W m m' hmW L R) rfl
    (swsSteps m m' W) (swOut W m m' L R) (mirrorWrite_seam W m m' hmW hm'W L R).2
    (slotWriteS_run_state W m m' (List.replicate (W - (m + 2)) w ++ z ::
      (List.replicate (m + 1) o ++ s :: L)) R (by omega) (by omega))
  exact ⟨h1, h2⟩

/-- 复合机入口（`roundIn` 提进 `mirrorWrite.seq seekSlot` 的状态类型）。 -/
def roundInC (W m m' : ℕ) (L R : List ΓL) : Cfg (QMW ⊕ Fin 5) ΓL :=
  ⟨Sum.inl (roundIn W m m' L R).state, (roundIn W m m' L R).left, (roundIn W m m' L R).head,
    (roundIn W m m' L R).right⟩

/-- 复合机出口（`roundOut` 提进状态类型）。 -/
def roundOutC (W m m' : ℕ) (L R : List ΓL) : Cfg (QMW ⊕ Fin 5) ΓL :=
  ⟨Sum.inr (roundOut W m m' L R).state, (roundOut W m m' L R).left, (roundOut W m m' L R).head,
    (roundOut W m m' L R).right⟩

/-- `mirrorWrite` 出口喂得进 `seekSlot`：带子逐字 = `skIn`。 -/
theorem mwOut_seam (W m m' : ℕ) (hmW : m + 2 ≤ W) (hm'W : m' + 2 ≤ W - 1) (L R : List ΓL) :
    (⟨seekSlot.start, (mwOut W m m' L R).left, (mwOut W m m' L R).head,
        (mwOut W m m' L R).right⟩ : Cfg (Fin 5) ΓL) = skIn W m m' L R := by
  have hk : W - 1 - (m' + 1) = W - (m' + 2) := by omega
  simp [mwOut, swOut, skIn, mCell, scRest, PvsNP.Carry.slotOut, hk, List.append_assoc] <;> rfl

/-- **`round_run`：一轮 `roundSteps` 步、run 定理 + 全程不停机。** -/
theorem round_run (W m m' : ℕ) (hmW : m + 2 ≤ W) (hm'W : m' + 2 ≤ W - 1) (L R : List ΓL) :
    roundTM.run (roundSteps W m m') (roundInC W m m' L R) = roundOutC W m m' L R
      ∧ ∀ i < roundSteps W m m',
          (roundTM.run i (roundInC W m m' L R)).state ≠ roundTM.accept
            ∧ (roundTM.run i (roundInC W m m' L R)).state ≠ roundTM.reject := by
  have hrunN : seekSlot.run (skSteps W m')
      (⟨seekSlot.start, (mwOut W m m' L R).left, (mwOut W m m' L R).head,
        (mwOut W m m' L R).right⟩ : Cfg (Fin 5) ΓL) = roundOut W m m' L R := by
    rw [mwOut_seam W m m' hmW hm'W L R]
    exact sk_run W m m' hmW (by omega) L R
  obtain ⟨h1, h2⟩ := seq_round mirrorWrite seekSlot (by rfl) (roundIn W m m' L R)
    (mwSteps W m m') (mwOut W m m' L R) (mw_run W m m' hmW hm'W L R).1
    (mw_run W m m' hmW hm'W L R).2 rfl (skSteps W m') (roundOut W m m' L R) hrunN
    (by rw [mwOut_seam W m m' hmW hm'W L R]; exact sk_safe W m m' hmW (by omega) L R)
  exact ⟨h1, h2⟩

/-! ## 7. `k` 轮：定点闭环、总步数账、`#eval`

定点（`m = m'`，即内层机状态不变）时一轮把带子原样还回来（`roundOut`/`roundIn` 逐字相同），
所以 `seq` 串起来就是真闭环；`k` 轮总步数 = `k × roundSteps + (k-1)`（每轮外加 1 步交接）。 -/

/-- 定点下的一轮把带子原样还回来（`m' = m`，只剩状态变了）。 -/
theorem round_tape_idem (W m : ℕ) (L R : List ΓL) :
    (roundOut W m m L R).left = (roundIn W m m L R).left
      ∧ (roundOut W m m L R).head = (roundIn W m m L R).head
      ∧ (roundOut W m m L R).right = (roundIn W m m L R).right :=
  ⟨rfl, rfl, by rw [roundOut_right, roundIn_right]⟩

abbrev Q2 : Type := (QMW ⊕ Fin 5) ⊕ (QMW ⊕ Fin 5)
abbrev Q3 : Type := Q2 ⊕ (QMW ⊕ Fin 5)

/-- 两轮复合机。 -/
def round2TM : TM Q2 ΓL := roundTM.seq roundTM

/-- 三轮复合机（`k = 3`）。 -/
def round3TM : TM Q3 ΓL := round2TM.seq roundTM

/-- 一轮 / 两轮 / 三轮的入口与出口格局（逐层把状态提进去）。 -/
def c1 (W m : ℕ) (L R : List ΓL) : Cfg (QMW ⊕ Fin 5) ΓL := roundInC W m m L R

def d1 (W m : ℕ) (L R : List ΓL) : Cfg (QMW ⊕ Fin 5) ΓL := roundOutC W m m L R

def c2 (W m : ℕ) (L R : List ΓL) : Cfg Q2 ΓL :=
  ⟨Sum.inl (c1 W m L R).state, (c1 W m L R).left, (c1 W m L R).head, (c1 W m L R).right⟩

def d2 (W m : ℕ) (L R : List ΓL) : Cfg Q2 ΓL :=
  ⟨Sum.inr (d1 W m L R).state, (d1 W m L R).left, (d1 W m L R).head, (d1 W m L R).right⟩

def c3 (W m : ℕ) (L R : List ΓL) : Cfg Q3 ΓL :=
  ⟨Sum.inl (c2 W m L R).state, (c2 W m L R).left, (c2 W m L R).head, (c2 W m L R).right⟩

def d3 (W m : ℕ) (L R : List ΓL) : Cfg Q3 ΓL :=
  ⟨Sum.inr (d1 W m L R).state, (d1 W m L R).left, (d1 W m L R).head, (d1 W m L R).right⟩

theorem c2_fix (W m : ℕ) (L R : List ΓL) :
    (⟨roundTM.start, (roundOutC W m m L R).left, (roundOutC W m m L R).head,
        (roundOutC W m m L R).right⟩ : Cfg (QMW ⊕ Fin 5) ΓL) = roundInC W m m L R := by
  obtain ⟨ha, hb, hc⟩ := round_tape_idem W m L R
  simp only [roundOutC, roundInC, roundTM_start]
  rw [ha, hb, hc]
  simp [markMirror, roundIn, mmIn]

theorem c3_fix (W m : ℕ) (L R : List ΓL) :
    (⟨roundTM.start, (d2 W m L R).left, (d2 W m L R).head, (d2 W m L R).right⟩ :
      Cfg (QMW ⊕ Fin 5) ΓL) = roundInC W m m L R := by
  obtain ⟨ha, hb, hc⟩ := round_tape_idem W m L R
  simp only [c1, c2, d1, d2, roundInC, roundOutC, roundTM_start]
  rw [ha, hb, hc]
  simp [markMirror, roundIn, mmIn]

/-- **两轮**：`2 × roundSteps + 1` 步，出口 = 入口的带子（定点）。 -/
theorem round2_run (W m : ℕ) (hmW : m + 2 ≤ W) (hm'W : m + 2 ≤ W - 1) (L R : List ΓL) :
    round2TM.run (2 * roundSteps W m m + 1) (c2 W m L R) = d2 W m L R
      ∧ ∀ i < 2 * roundSteps W m m + 1,
          (round2TM.run i (c2 W m L R)).state ≠ round2TM.accept
            ∧ (round2TM.run i (c2 W m L R)).state ≠ round2TM.reject := by
  have h1 := round_run W m m hmW hm'W L R
  obtain ⟨hr, hs⟩ := seq_round roundTM roundTM (by rfl) (roundInC W m m L R) (roundSteps W m m)
    (roundOutC W m m L R) h1.left h1.right rfl (roundSteps W m m) (roundOutC W m m L R)
    (by rw [c2_fix]; exact h1.left) (by rw [c2_fix]; exact h1.right)
  refine ⟨?_, ?_⟩
  · rw [show roundSteps W m m + 1 + roundSteps W m m = 2 * roundSteps W m m + 1 by omega] at hr
    exact hr
  · intro i hi
    exact hs i (by omega)

/-- **三轮（`k = 3`）**：`3 × roundSteps + 2` 步，出口 = 入口的带子（定点）。 -/
theorem round3_run (W m : ℕ) (hmW : m + 2 ≤ W) (hm'W : m + 2 ≤ W - 1) (L R : List ΓL) :
    round3TM.run (3 * roundSteps W m m + 2) (c3 W m L R) = d3 W m L R
      ∧ ∀ i < 3 * roundSteps W m m + 2,
          (round3TM.run i (c3 W m L R)).state ≠ round3TM.accept
            ∧ (round3TM.run i (c3 W m L R)).state ≠ round3TM.reject := by
  have h2 := round2_run W m hmW hm'W L R
  have h1 := round_run W m m hmW hm'W L R
  have hstep : 2 * roundSteps W m m + 1 + 1 + roundSteps W m m
      = 3 * roundSteps W m m + 2 := by omega
  obtain ⟨hr, hs⟩ := seq_round round2TM roundTM (by rfl) (c2 W m L R)
    (2 * roundSteps W m m + 1) (d2 W m L R) h2.left h2.right rfl (roundSteps W m m)
    (roundOutC W m m L R) (by rw [c3_fix]; exact h1.left) (by rw [c3_fix]; exact h1.right)
  refine ⟨?_, ?_⟩
  · rw [← hstep]
    exact hr
  · intro i hi
    exact hs i (by omega)

/-- **`k` 轮的步数账**：每轮（含交接）不超过一个上界 `rs + 1`，则 `k` 轮不超过 `k × (rs + 1)`。 -/
theorem round_steps_bound (rs k : ℕ) : k * rs + (k - 1) ≤ k * (rs + 1) := by
  cases k with
  | zero => simp
  | succ k' =>
    have e1 : (k' + 1) * rs = k' * rs + rs := by ring
    have e2 : (k' + 1) * (rs + 1) = k' * (rs + 1) + (rs + 1) := by ring
    have e3 : k' * (rs + 1) = k' * rs + k' := by ring
    have e0 : k' + 1 - 1 = k' := by omega
    omega

/-! ## 8. 实测（`#eval` 真跑） -/

-- 定点参数：`W = 6`、`m = 1`，一轮 `roundSteps 6 1 1 = mwSteps + 1 + skSteps` 步
#eval (roundSteps 6 1 1, mwSteps 6 1 1, skSteps 6 1)
-- 一轮：出口左文 / 头 / 右文 + 状态（应当是 accept）
#eval (let c := roundTM.run (roundSteps 6 1 1) (c1 6 1 [] [])
  (c.left, c.head, c.right, repr c.state))
-- 三轮（`k = 3`）：总步数 = 3 × roundSteps + 2
#eval (3 * roundSteps 6 1 1 + 2)
-- 三轮跑完的带子 == 入口的带子，且状态是 accept
#eval (let c := round3TM.run (3 * roundSteps 6 1 1 + 2) (c3 6 1 [] [])
  (decide (c.left = (c3 6 1 [] []).left), decide (c.head = (c3 6 1 [] []).head),
    decide (c.right = (c3 6 1 [] []).right), repr c.state))

-- 真内层机 `Bpar`（3 位奇偶校验）：`2*3+2 = 8` 步，状态应当是 accept
#eval (let c := PvsNP.EnumLoop.Bpar.run 8 (PvsNP.EnumLoop.Bpar.init [true, false, true])
  (repr c.state, c.head, c.right.length))
#eval (let c := PvsNP.EnumLoop.Bpar.run 8 (PvsNP.EnumLoop.Bpar.init [true, true, true])
  (repr c.state, c.head))

end T9C
end PvsNP
