import PvsNP.ChainJoin
import PvsNP.CountBits
import PvsNP.CountAll

/-!
# T9 · 总装：`oneStep ▸ phase12` 套成循环

## 本文件的实际结论（先看这个）

**这趟复合接不成循环。** 实测（`#eval`，见 §4）与定理（§2）都指向同一条：

| | 带子（左起，`<o>` 处是读头；`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`） |
|---|---|
| 一趟入口（26 格） | `s <o> o z w w \| s \| o o o z w \| o o o o x \| o o o z w \| s \| o o z` |
| 一趟出口（26 格） | `s x x x z w s \| <o> o o z w \| o o o o z \| o o x w w \| s \| o o z` |

段序（`roundOut_left` / `roundOut_right` / `roundIn_right`）：

* 入口 = `s` │ **状态格 `o^(q+1) z w^fill`（头压第一格）** │ `s` │ 镜像格 `o^(m+1) z w^fill` │
  `A` 的格 │ 头格 `o^(a+1) x w^fill` │ 被写格 `o^(v+1) z w^fill` │ `s` │ 源槽 `o^(k+1) z`；
* 出口 = `… s` │ **`x` 版状态格 `x^(m+1) z w^fill`（挪到头的**左**边）** │ `s` │
  **状态格（`= m`，头压第一格）** │ `A` 的格 │ 旧格 `o^(a+1) z w^fill` │ 新格 `o^(k+1) x w^fill` │ `s` │ 源槽。

两处硬缺口（都是**符号级**的，不是参数没调好）：

1. **状态格后面那个 `s` 不见了**（`roundOut_right_no_sep`）：出口的状态格一完就接格子串，
   入口的状态格一完必须是 `s`。形式化：右文「第一个 `s` 之前」那一段里 `z` 的个数，
   入口正好 1 个，出口 ≥ 2 个（状态格尾巴 + 至少一格），恒不相等。
2. **`x` 标记差一格**（`roundOut_cells_ne_inCells`）：出口的格子串是
   `… ++ [(a,false),(k,true)]`（`x` 在**末格**），入口要的是 `… ++ [(a',true),(v',false)]`
   （`x` 在**倒数第二格**，末格是一格待写的新格）。末格的 Bool 位直接矛盾。

所以 §1（一轮的 run / 步数 / 逐字段不变量）是真定理；结论「出口 = 下一轮入口」是
**假命题**，§2 把它证死（`roundOut_ne_roundIn`：任何参数分配都不行）；§3 给 k 轮的
步数账（真定理，斜率 `2W+11`）；§5 的计数层自己能跑（`#eval` 实测 m=1/2），但它要挂的
那个「每轮 263 步、出口接回入口」的循环不存在，所以那一层是**空转**（明确写出来，不假装）。

判据：零 sorry、零 admit、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9Total

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.ChainJoin
open PvsNP.StepB (oneStep oneStepIn oneStepOut oneStepSteps)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000

/-! ## 1. 一轮：`roundTM = oneStep ▸ phase12`

复用 `ChainJoin` 的整趟：`joinTM = oneStep.seq phase12`，整趟 `226 + 1 + 36 = 263` 步。 -/

/-- 接缝机类型可判定（`TM.run` 用）。 -/
instance : DecidableEq Qjoin := inferInstance

/-- 一轮的机器：`oneStep ▸ phase12`。 -/
abbrev roundTM : TM Qjoin ΓL := joinTM

/-- 一轮的步数：`oneStepSteps + 1（交接）+ phase12Steps`。 -/
def roundSteps (W q m k a v : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  oneStepSteps W q m k a v A + 1 + phase12Steps W k A

/-- 一轮的入口（接缝机类型里，`oneStep` 的入口）。 -/
abbrev roundIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Qjoin ΓL :=
  inject (oneStepIn W q m k a v A L R6)

/-- 一轮的出口。 -/
abbrev roundOut (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Qjoin ΓL :=
  oneStepThenPhase12Out W q m k a v A L R6

/-- **一轮的 run 定理**：入口 → 出口，`roundSteps` 步。 -/
theorem round_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    roundTM.run (roundSteps W q m k a v A) (roundIn W q m k a v A L R6)
      = roundOut W q m k a v A L R6 :=
  (oneStepThenPhase12 W q m k a v A L R6 hq haW hv hk hm hA).1

/-- **一轮的全程不停机**（两侧接受/拒绝态都不碰）。 -/
theorem round_run_state (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    ∀ i < roundSteps W q m k a v A,
      (roundTM.run i (roundIn W q m k a v A L R6)).state ≠ Sum.inr (Sum.inr (Sum.inr (1 : Fin 3)))
      ∧ (roundTM.run i (roundIn W q m k a v A L R6)).state
          ≠ Sum.inr (Sum.inr (Sum.inr (2 : Fin 3))) :=
  (oneStepThenPhase12 W q m k a v A L R6 hq haW hv hk hm hA).2

/-- 实测值：`W=5,q=1,m=2,k=1,a=3,v=2,A=[]` 时一轮 **263** 步。 -/
theorem roundSteps_test : roundSteps 5 1 2 1 3 2 [] = 263 := by decide

/-! ### 1.1 出口的段序（逐字符版，无解码器）

`roundOut` 的左右文摊成「一段一段」，这是下面所有结论的底座。 -/

/-- 出口左文：`s` │ `w^fill` `z` `x^(m+1)` │ `s` │ 旧左上下文（近端在前）。
即物理序：`L, s, x^(m+1), z, w^fill, s`。 -/
theorem roundOut_left (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundOut W q m k a v A L R6).left
      = s :: (List.replicate (W - (m + 2)) w ++ (z :: (List.replicate (m + 1) x ++ (s :: L)))) := by
  simp [roundOut, oneStepThenPhase12Out, phase12Out]

/-- 出口头。 -/
theorem roundOut_head (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundOut W q m k a v A L R6).head = o := rfl

/-- 出口状态 = `phase12` 的接受态（`backToSep.accept` 包两层）。 -/
theorem roundOut_state (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundOut W q m k a v A L R6).state = Sum.inr (Sum.inr (Sum.inr (1 : Fin 3))) := rfl

/-- `encCellW ++ Z` 的 `tail`：只吃掉第一格的头一个 `o`。 -/
theorem encCellW_tail_append (W q : ℕ) (Z : List ΓL) :
    (encCellW W q ++ Z).tail = (encCellW W q).tail ++ Z := by
  have h : encCellW W q = o :: (encCellW W q).tail := by
    simp [encCellW, List.replicate_succ, List.cons_append]
  rw [h, List.cons_append]
  rfl

/-- `encCellsW W ((m,false) :: rest) = encCellW W m ++ encCellsW W rest`（`head :: rest` 版）。 -/
theorem encCellsW_cons' (W m : ℕ) (rest : List (ℕ × Bool)) :
    encCellsW W ((m, false) :: rest) = encCellW W m ++ encCellsW W rest := by
  simp [encCellsW]

theorem encCellsW_nil' (W : ℕ) : encCellsW W [] = [] := rfl

/-- 单格格子串。 -/
theorem encCellsW_singleton (W a : ℕ) (h : Bool) : encCellsW W [(a, h)] = if h then encHeadW W a else encCellW W a := by
  simp [encCellsW]

/-- `phase12` 入口的格子串铺成「镜像格 `m` │ `A` 的格 │ 旧格 `a`」。 -/
theorem phase12Cells_eq_cells (W m a : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W (phase12Cells m a A) = encCellW W m ++ (encCellsW W A ++ encCellW W a) := by
  rw [phase12Cells, encCellsW_cons', StepPhase.encCellsW_append, encCellsW_singleton]
  simp

/-- 入口的格子串：镜像格 `m` │ `A` 的格 │ 头格 `a` │ 被写格 `v`。 -/
def inCells (a v m : ℕ) (A : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (m, false) :: (A ++ (a, true) :: (v, false) :: [])

/-- 入口的格子串铺开。 -/
theorem inCells_eq (W a v m : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W (inCells a v m A)
      = encCellW W m ++ (encCellsW W A ++ (encHeadW W a ++ encCellW W v)) := by
  rw [inCells, encCellsW_cons', StepPhase.encCellsW_append]
  simp [encCellsW]

/-- 出口右文的「段序」（逐字符）：**状态格尾巴 │ 格子串（`A` + 旧格 `a`）│ `s` │ 源槽**
—— 注意状态格和格子串之间**没有** `s`，而格子串末格是**新格（带 `x`）**。 -/
theorem roundOut_right (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundOut W q m k a v A L R6).right
      = (encCellW W m).tail
        ++ (encCellsW W A
          ++ (encCellW W a
            ++ (List.replicate (k + 1) o
              ++ (x :: (List.replicate (W - (k + 2)) w
                ++ (s :: (List.replicate (k + 1) o ++ (z :: R6)))))))) := by
  rw [show (roundOut W q m k a v A L R6).right
      = (encCellsW W (phase12Cells m a A) ++ List.replicate (k + 1) o).tail
        ++ x :: (List.replicate (W - (k + 2)) w
          ++ (s :: (List.replicate (k + 1) o ++ (z :: R6)))) from rfl]
  rw [phase12Cells_eq_cells, List.append_assoc, encCellW_tail_append]
  simp only [List.append_assoc]

/-- 入口右文的「段序」（对照用）：**状态格尾巴 │ `s` │ 镜像格 │ 其余** —— 状态格后**有** `s`。 -/
theorem roundIn_right (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundIn W q m k a v A L R6).right
      = (encCellW W q).tail
        ++ (s :: (encCellsW W (inCells a v m A)
          ++ (s :: (List.replicate (k + 1) o ++ (z :: R6))))) := by
  rw [roundIn, inject, oneStepIn, inCells, encCfgW, encCellsW_cons', encCellW_tail_append]
  simp [encCellsW]

/-! ## 2. 缠不上的两个理由（符号级）

上一节的 `roundOut_right` / `roundIn_right` 一对照就看出缺口：**出口的状态格后面直接接格子串
（少了 `s`）**，**格子串末格带 `x`（入口要的是倒数第二格带 `x`）**。下面把这两条证成定理。

### 2.1 第一个理由：状态格后面那个 `s` 不见了

`preS l` = 「`l` 里第一个 `s` 之前的那一段」。入口右文的 `preS` 是状态格的尾巴；
出口右文的 `preS` 还要多出**整条格子串**（`A` 的格 + 旧格 `a` + 新格 `k`）。
于是两边 `preS` 里 `z` 的个数：入口 **1**、出口 **≥ 2** —— 恒不相等。
-/

/-- 符号两两不等（`z=0 o=1 s=2 x=3 w=4`）。 -/
theorem g_o_ne_s : (o : ΓL) ≠ s := by decide
theorem g_o_ne_z : (o : ΓL) ≠ z := by decide
theorem g_w_ne_z : (w : ΓL) ≠ z := by decide
theorem g_x_ne_z : (x : ΓL) ≠ z := by decide

/-- `s` 之前的那一段（`sepPos` 的列表版）。 -/
def preS : List ΓL → List ΓL
  | [] => []
  | c :: l => if c = s then [] else c :: preS l

theorem preS_append_ns {A : List ΓL} (hA : ∀ c ∈ A, c ≠ s) (B : List ΓL) :
    preS (A ++ s :: B) = A := by
  induction A with
  | nil => simp [preS]
  | cons c t ih =>
    have hc : c ≠ s := hA c (by simp)
    have ht : ∀ d ∈ t, d ≠ s := fun d hd => hA d (by simp [hd])
    have hcons : (c :: t) ++ s :: B = c :: (t ++ s :: B) := rfl
    rw [hcons, preS]
    rw [if_neg hc, ih ht]

/-- `encCellW` 的尾巴（摊开）。 -/
theorem encCellW_tail_form (W q : ℕ) :
    (encCellW W q).tail = List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w) := by
  have h : encCellW W q = o :: (List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w)) := by
    simp [encCellW, List.replicate_succ, List.cons_append, List.append_assoc]
  rw [h, List.tail_cons]

/-- 状态格尾巴里正好一个 `z`。 -/
theorem cntZ_cellW_tail (W q : ℕ) : ((encCellW W q).tail).count (z : ΓL) = 1 := by
  rw [encCellW_tail_form]
  simp [List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z]

/-- 状态格尾巴里没有 `s`。 -/
theorem encCellW_tail_no_s (W q : ℕ) : ∀ c ∈ (encCellW W q).tail, c ≠ s := by
  rw [encCellW_tail_form]
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact StepB.rep_o_ne_s c h
  rcases List.mem_cons.mp h with rfl | h
  · exact StepB.g_z_ne_s
  exact StepB.rep_w_ne_s c h

/-- 头格里没有 `s`。 -/
theorem encHeadW_no_s (W v : ℕ) : ∀ c ∈ encHeadW W v, c ≠ s := by
  intro c hc
  simp only [encHeadW, List.mem_append, List.mem_replicate] at hc
  rcases hc with ⟨-, rfl⟩ | h
  · exact g_o_ne_s
  rcases List.mem_cons.mp h with rfl | h
  · exact StepB.g_x_ne_s
  exact StepB.rep_w_ne_s c h

/-- 每格**至多**一个 `z`（普通格 1 个、头格 0 个）。 -/
theorem cntZ_encCellsW_le (W : ℕ) :
    ∀ (vs : List (ℕ × Bool)), (encCellsW W vs).count (z : ΓL) ≤ vs.length
  | [] => by simp [encCellsW]
  | (v, false) :: t => by
    have hunf : encCellsW W ((v, false) :: t) = encCellW W v ++ encCellsW W t := by simp [encCellsW]
    rw [hunf, List.count_append, List.length_cons]
    have h1 : (encCellW W v).count (z : ΓL) = 1 := by
      simp [encCellW, List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z]
    have h2 := cntZ_encCellsW_le W t
    omega
  | (v, true) :: t => by
    have hunf : encCellsW W ((v, true) :: t) = encHeadW W v ++ encCellsW W t := by simp [encCellsW]
    rw [hunf, List.count_append, List.length_cons]
    have h1 : (encHeadW W v).count (z : ΓL) = 0 := by
      simp [encHeadW, List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z, g_x_ne_z]
    have h2 := cntZ_encCellsW_le W t
    omega

/-- **入口右文里第一个 `s` 之前 = 状态格的尾巴**（一条 `z`）。 -/
theorem roundInRight_preS (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    preS (roundIn W' q' m' k' a' v' A' L' R6').right = (encCellW W' q').tail := by
  rw [roundIn_right]
  exact preS_append_ns (encCellW_tail_no_s W' q') _

/-- 出口右文摊成 `P ++ s :: Q`（`P` = 状态格尾巴 + 整条格子串）。 -/
theorem roundOut_right_flat (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundOut W q m k a v A L R6).right
      = ((encCellW W m).tail ++ encCellsW W A ++ encCellW W a ++ encHeadW W k)
        ++ (s :: (List.replicate (k + 1) o ++ (z :: R6))) := by
  rw [roundOut_right]
  simp only [encHeadW, List.append_assoc, List.cons_append]

/-- **出口右文里第一个 `s` 之前 = 状态格尾巴 ++ 整条格子串**（`≥ 2` 个 `z`）。 -/
theorem roundOutRight_preS (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    preS (roundOut W q m k a v A L R6).right
      = ((encCellW W m).tail ++ encCellsW W A ++ encCellW W a ++ encHeadW W k) := by
  rw [roundOut_right_flat]
  refine preS_append_ns ?_ _
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact encCellW_tail_no_s W m c h
      · exact StepB.encCellsW_ne_s W A c h
    · exact StepB.encCellW_ne_s W a c h
  · exact encHeadW_no_s W k c h

/-- **理由 1（`z` 的个数）**：入口 `preS` 里 1 个 `z`，出口 `preS` 里 `≥ 2` 个。 -/
theorem roundOut_right_no_sep (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    (preS (roundIn W' q' m' k' a' v' A' L' R6').right).count (z : ΓL) = 1
    ∧ 2 ≤ (preS (roundOut W q m k a v A L R6).right).count (z : ΓL) := by
  constructor
  · have hpin : preS (roundIn W' q' m' k' a' v' A' L' R6').right = (encCellW W' q').tail :=
      roundInRight_preS W' q' m' k' a' v' A' L' R6' 
    rw [hpin, cntZ_cellW_tail]
  · rw [roundOutRight_preS, List.count_append, List.count_append, List.count_append]
    have h1 : ((encCellW W m).tail).count (z : ΓL) = 1 := cntZ_cellW_tail W m
    have h2 : (encCellW W a).count (z : ΓL) = 1 := by
      simp [encCellW, List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z]
    have h3 : (encHeadW W k).count (z : ΓL) = 0 := by
      simp [encHeadW, List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z, g_x_ne_z]
    have h4 := cntZ_encCellsW_le W A
    omega

/-- **一轮的出口 ≠ 任何下一轮的入口**（任何参数都不行）。

这就是今天要的报告：`oneStep ▸ phase12` **接不成循环**——出口右文里状态格与格子串之间
少一个 `s`（`preS` 的长度差一整条格子串），任何参数分配都救不回来。 -/
theorem roundOut_ne_roundIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    roundOut W q m k a v A L R6 ≠ roundIn W' q' m' k' a' v' A' L' R6' := by
  intro h
  have hright : (roundOut W q m k a v A L R6).right
      = (roundIn W' q' m' k' a' v' A' L' R6').right := by rw [h]
  have hp := congrArg preS hright
  have hcnt := congrArg (fun l => l.count (z : ΓL)) hp
  obtain ⟨h1, h2⟩ := roundOut_right_no_sep W q m k a v A L R6 W' q' m' k' a' v' A' L' R6'
  omega

/-! ### 2.2 第二个理由：`x` 标记差一格

出口的格子串是 `(m,false) :: (A ++ [(a,false)]) ++ [(k,true)]`（`x` 在**末格**）；
入口要的是 `(m',false) :: (A' ++ [(a',true)]) ++ [(v',false)]`（`x` 在**倒数第二格**，
末格是一格待写的普通格）。末格的 Bool 位直接矛盾 —— 这条与 `s` 无关，是**另一处**独立缺口。 -/

/-- 列表末元素。 -/
def lastE : List (ℕ × Bool) → Option (ℕ × Bool)
  | [] => none
  | [x] => some x
  | _ :: t => lastE t

theorem lastE_append_single (l : List (ℕ × Bool)) (x : ℕ × Bool) :
    lastE (l ++ [x]) = some x := by
  induction l with
  | nil => simp [lastE]
  | cons c t ih =>
    cases t with
    | nil => simp [lastE]
    | cons d t' => simpa [lastE] using ih

/-- **理由 2（`x` 的位置）**：出口的格子串末格带 `x`，入口的末格是普通格。 -/
theorem roundOut_cells_ne_inCells (m a k a' v' m' : ℕ) (A A' : List (ℕ × Bool)) :
    (phase12Cells m a A ++ [(k, true)]) ≠ inCells a' v' m' A' := by
  intro h
  have hlast := congrArg lastE h
  rw [lastE_append_single] at hlast
  have hshape : inCells a' v' m' A' = ((m', false) :: (A' ++ [(a', true)])) ++ [(v', false)] := by
    simp [inCells]
  rw [hshape, lastE_append_single] at hlast
  have h2 := Prod.mk.inj (Option.some.inj hlast)
  exact Bool.noConfusion h2.2

/-! ## 3. `k` 轮：步数账（真定理）

循环接不上（§2），但**每轮步数对候选序号 `k` 的依赖**是干净的：`stepAsteps` 的斜率
`2W + 8`、`oneStepSteps` 再 `+1`、`phase12Steps` 再 `+2`，合起来 `roundSteps` 的斜率
`2W + 11`（`W = 5` 时 21，实测 `k = 0,1,2,3 → 242,263,284,305`）。 -/

/-- `stepAsteps` 对 `k` 的斜率：`(k+1+1)·pad` 比 `(k+1)·pad` 多一个 `pad`，
`2(k+1)` 比 `2k` 多 2，`pad = 2(W-1)+8`。 -/
theorem stepAsteps_succ (W q k a v : ℕ) (A : List (ℕ × Bool)) (hW : 1 ≤ W) :
    StepA.stepAsteps W q (k + 1) a v A = StepA.stepAsteps W q k a v A + (2 * W + 8) := by
  simp only [StepA.stepAsteps]
  have h1 : (k + 1 + 1) * (2 * (W - 1) + 8)
      = (k + 1) * (2 * (W - 1) + 8) + (2 * (W - 1) + 8) := by ring
  rw [h1]
  omega

theorem oneStepSteps_succ (W q m a v : ℕ) (A : List (ℕ × Bool)) (k : ℕ) (hW : 1 ≤ W) :
    oneStepSteps W q m (k + 1) a v A = oneStepSteps W q m k a v A + (2 * W + 9) := by
  simp only [oneStepSteps]
  rw [stepAsteps_succ W q k a v ((m, false) :: A) hW]
  ring

theorem phase12Steps_succ (W k : ℕ) (A : List (ℕ × Bool)) :
    phase12Steps W (k + 1) A = phase12Steps W k A + 2 := by
  simp only [phase12Steps]; omega

/-- 一轮的步数对 `k` 的斜率 `2W + 11`。 -/
theorem roundSteps_succ (W q m a v : ℕ) (A : List (ℕ × Bool)) (k : ℕ) (hW : 1 ≤ W) :
    roundSteps W q m (k + 1) a v A = roundSteps W q m k a v A + (2 * W + 11) := by
  simp only [roundSteps]
  rw [oneStepSteps_succ W q m a v A k hW, phase12Steps_succ]
  ring

/-- **`k` 轮步数线性**：`roundSteps` 是 `k` 的一次函数。 -/
theorem roundSteps_linear (W q m a v : ℕ) (A : List (ℕ × Bool)) (k : ℕ) (hW : 1 ≤ W) :
    roundSteps W q m k a v A = roundSteps W q m 0 a v A + (2 * W + 11) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [roundSteps_succ W q m a v A k hW, ih]
    ring

/-- 实测：`W=5` 时 `k = 0,1,2,3` 的每轮步数（242 / 263 / 284 / 305），斜率 21。 -/
theorem roundSteps_test0 : roundSteps 5 1 2 0 3 2 [] = 242 := by decide
theorem roundSteps_test2 : roundSteps 5 1 2 2 3 2 [] = 284 := by decide
theorem roundSteps_slope_test : roundSteps 5 1 2 0 3 2 [] + 21 * 3 = roundSteps 5 1 2 3 3 2 [] := by
  decide

/-- `K` 轮累计步数（第 `i` 轮用候选序号 `i`）。 -/
def roundsSteps (W q m a v : ℕ) (A : List (ℕ × Bool)) : ℕ → ℕ
  | 0 => 0
  | K + 1 => roundsSteps W q m a v A K + roundSteps W q m K a v A

theorem roundsSteps_succ (W q m a v : ℕ) (A : List (ℕ × Bool)) (K : ℕ) :
    roundsSteps W q m a v A (K + 1) = roundsSteps W q m a v A K + roundSteps W q m K a v A :=
  rfl

/-! ## 4. 实测（`#eval` 真跑）

1. 一趟的入口 / 出口带子逐符号（和 §1.1 三条定理对得上）；
2. 出口再跑 3 步 —— 机器**已经停机**（出口状态正是 `TM.seq` 的交接态
   `inr(inr(inr 1))`），所以「原地接着跑」根本不动；
3. `joinTM ▸ joinTM`：把出口重新注入成下一轮的入口再跑一趟 —— 带子被读成垃圾。
   这就是 §2 那两处缺口在运行期的样子。
-/

/-- 符号名（`z=0 o=1 s=2 x=3 w=4 y=5 t=6`）。 -/
def sn : ΓL → String
  | 0 => "z" | 1 => "o" | 2 => "s" | 3 => "x" | 4 => "w" | 5 => "y" | _ => "t"

def tp (l : List ΓL) : String := String.intercalate " " (l.map sn)

def dumpCfg (name : String) (c : Cfg Qjoin ΓL) : IO Unit := do
  IO.println s!"{name} state = {joinStateName c.state}"
  IO.println s!"      tape = {tp c.left.reverse} <{tp [c.head]}> {tp c.right}"

/-- 两趟串机（`joinTM ▸ joinTM`）：第二轮从 `Sum.inr` 那半边起。 -/
abbrev twoRound : TM (Qjoin ⊕ Qjoin) ΓL := joinTM.seq joinTM

/-- 入口配置（`twoRound` 类型）。 -/
def twoRoundIn : Cfg (Qjoin ⊕ Qjoin) ΓL :=
  ⟨Sum.inl (roundIn 5 1 2 1 3 2 [] [] []).state, (roundIn 5 1 2 1 3 2 [] [] []).left,
    (roundIn 5 1 2 1 3 2 [] [] []).head, (roundIn 5 1 2 1 3 2 [] [] []).right⟩

theorem twoRoundIn_state : twoRoundIn.state = Sum.inl (roundIn 5 1 2 1 3 2 [] [] []).state := rfl

end T9Total
end PvsNP

namespace PvsNP
namespace T9Total

open PvsNP Lookup Lookup.CfgCodec ChainJoin

#eval dumpCfg "入口 t=0    " (roundIn 5 1 2 1 3 2 [] [] [])
#eval dumpCfg "出口 t=263  " (roundTM.run (roundSteps 5 1 2 1 3 2 []) (roundIn 5 1 2 1 3 2 [] [] []))
#eval dumpCfg "出口 t=266  " (roundTM.run (roundSteps 5 1 2 1 3 2 [] + 3) (roundIn 5 1 2 1 3 2 [] [] []))

/-- 第二轮真跑（`TM.seq` 交接 1 步 + 一整趟）。 -/
def twoRoundRun : Cfg (Qjoin ⊕ Qjoin) ΓL :=
  twoRound.run (roundSteps 5 1 2 1 3 2 [] + 1 + roundSteps 5 1 2 1 3 2 []) twoRoundIn

#eval s!"第二轮后 tape = {tp twoRoundRun.left.reverse} <{tp [twoRoundRun.head]}> {tp twoRoundRun.right}"
/-- `k` 轮累计步数 = 各轮之和（「段步数之和 = 整趟」的循环版）。 -/
theorem roundsSteps_eq_sum (W q m a v : ℕ) (A : List (ℕ × Bool)) (K : ℕ) :
    roundsSteps W q m a v A K = ∑ i ∈ Finset.range K, roundSteps W q m i a v A := by
  induction K with
  | zero => simp [roundsSteps]
  | succ K ih => rw [roundsSteps_succ, ih, Finset.sum_range_succ]

/-- **`K` 轮总步数的闭式**：`K · 第 0 轮 + (2W+11) · Σ_{i<K} i`。 -/
theorem roundsSteps_closed (W q m a v : ℕ) (A : List (ℕ × Bool)) (K : ℕ) (hW : 1 ≤ W) :
    roundsSteps W q m a v A K
      = K * roundSteps W q m 0 a v A + (2 * W + 11) * ∑ i ∈ Finset.range K, i := by
  rw [roundsSteps_eq_sum]
  rw [show (∑ i ∈ Finset.range K, roundSteps W q m i a v A)
      = ∑ i ∈ Finset.range K, (roundSteps W q m 0 a v A + (2 * W + 11) * i) from by
        apply Finset.sum_congr rfl
        intro i _
        exact roundSteps_linear W q m a v A i hW]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.mul_sum, smul_eq_mul]

/-! ### 5.2 计数层（`CountBits` / `CountAll`）—— 它能跑，但**挂不上** §2 断掉的循环

计数层自己的两半都是现成的定理：
* `Count.incN_zero_overflow`：走满 `2^m` 轮**一定溢出** ⇒ 终止判据；
* `CountAll.count_at`：每个 `k < 2^m` 都能在 `k(2m+6)` 步内走到（候选完整）。

下面 `#eval` 真跑 `m = 1, 2` 两组。**注意**：这只是「计数层」自转 —— 它要挂的那台
「每轮 263 步、出口接回入口」的循环在 §2 被证死，所以这里**没有**机器在跑轮；
轮数这边的账只能到 `roundsSteps` 这一层（纯算术）。
-/

/-- `m = 1`：`incN 1 false → true`（第 1 个候选），`incN 2` 溢出 ⇒ `2^1` 走满。 -/
theorem count_m1_incN : Count.incN 1 [false] = some [true] := by decide

/-- `m = 1`：走满 `2` 轮溢出（终止判据）。 -/
theorem count_m1_overflow : Count.incN 2 [false] = none := by decide

/-- `m = 2`：走满 `4` 轮溢出。 -/
theorem count_m2_overflow : Count.incN 4 [false, false] = none := by decide

/-- `m = 2`：3 轮之后还没溢出（`incN 3` 是 `some`）。 -/
theorem count_m2_not_overflow : (Count.incN 3 [false, false]).isSome = true := by decide

/-- 2^m 轮的步数（`W = 5`）：`m = 1 → 2` 轮 `505` 步，`m = 2 → 4` 轮 `1094` 步。 -/
theorem roundsSteps_m1 : roundsSteps 5 1 2 3 2 [] 2 = 505 := by decide
theorem roundsSteps_m2 : roundsSteps 5 1 2 3 2 [] 4 = 1094 := by decide

/-- 计数机真跑（`m = 1`：`st1 [some false]` 走 2 轮 = 溢出前的最后一格）。 -/
def cnt_m1 : Cfg (Fin 5) (Option Bool) := Count.countTM.run 8 (Count.st1 [some false])

/-- 计数机真跑（`m = 2`）。 -/
def cnt_m2 : Cfg (Fin 5) (Option Bool) := Count.countTM.run 30 (Count.st1 [some false, some false])

#eval s!"第二轮后 head = {tp [twoRoundRun.head]}   left 长 = {twoRoundRun.left.length}  right 长 = {twoRoundRun.right.length}"

-- 计数层真跑：`m = 1`（2 轮）、`m = 2`（4 轮）
#eval s!"m=1 incN 1/2 = {(Count.incN 1 [false], Count.incN 2 [false])}"
#eval s!"m=2 incN 3/4 = {((Count.incN 3 [false,false]).isSome, Count.incN 4 [false,false])}"
#eval s!"m=1 countTM 8 步后 state = {cnt_m1.state}  tape = {cnt_m1.left} ⟨{cnt_m1.head}⟩ {cnt_m1.right}"
#eval s!"m=2 countTM 30 步后 state = {cnt_m2.state}  tape = {cnt_m2.left} ⟨{cnt_m2.head}⟩ {cnt_m2.right}"
#eval s!"2^m 轮步数：m=1 → {roundsSteps 5 1 2 3 2 [] 2}   m=2 → {roundsSteps 5 1 2 3 2 [] 4}"

end T9Total
end PvsNP

#print axioms PvsNP.T9Total.round_run
#print axioms PvsNP.T9Total.round_run_state
#print axioms PvsNP.T9Total.roundSteps_test
#print axioms PvsNP.T9Total.roundOut_left
#print axioms PvsNP.T9Total.roundOut_right
#print axioms PvsNP.T9Total.roundIn_right
#print axioms PvsNP.T9Total.preS_append_ns
#print axioms PvsNP.T9Total.roundOutRight_preS
#print axioms PvsNP.T9Total.roundInRight_preS
#print axioms PvsNP.T9Total.roundOut_right_no_sep
#print axioms PvsNP.T9Total.roundOut_ne_roundIn
#print axioms PvsNP.T9Total.roundOut_cells_ne_inCells
#print axioms PvsNP.T9Total.roundSteps_linear
#print axioms PvsNP.T9Total.roundsSteps_eq_sum
#print axioms PvsNP.T9Total.roundsSteps_closed
#print axioms PvsNP.T9Total.count_m1_overflow
#print axioms PvsNP.T9Total.count_m2_overflow
#print axioms PvsNP.T9Total.roundsSteps_m1
#print axioms PvsNP.T9Total.roundsSteps_m2
