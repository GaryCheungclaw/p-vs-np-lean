import PvsNP.T9Loop8

/-!
# T9 · 第九批：`oneStep ▸ segSwap ▸ roundTM` 一整轮的闭环核账（G2）

## 这一批问的两个问题

1. **一整轮接得回下一轮 `oneStep` 入口吗？**（逐字）
2. **出口 `R` 区里那段旧源段 `s :: encU k` 的改写长度账。**

## 答（都是机器检查的，不照注释写）

* `loopTM = oneStep.seq (segSwap.seq roundTM)`，`loopSteps = oneStepSteps + 1 + (seamSteps + 1 + roundSteps)`；
  `loop_run`：入口 = `oneStepIn`，出口 = `roundOutC`，**全程不停机**。
* 出口带子（逐字）= `roundGenIn W m k k L (B ++ R6)` 的带子（`loopOut_tape_eq_roundGenIn`）——
  即「状态槽 = 新状态 `m`、镜像格 = 源值 `k`、源槽 = `s :: encU k`、格块 `B` 落到 `R` 区」。
  这正是 `roundGen_feeds_next` 的接口形状：**round 这一层是真闭环**。
* 但出口带子 **≠ 任何 `oneStepIn`**（`loopOut_right_ne_oneStepIn`，全参数全称，机器检查）：
  出口在「镜像格之后」紧跟 `s`，而 `oneStepIn` 那里必须是格块的第一格（以 `o` 打头）。
  差的就是「把格块搬回镜像格与源段之间」这一步 + 一个空格（新头格的备用格）。
* 长度账（§4）：整轮**带长逐字不变**（`loop_tapeLen`）；旧源段在出口里**逐字原样**、长 `k+3`
  （`loopOut_srcSeg`）；把它改写成 `k'` 的等长条件是 `k' = k`（`srcSeg_len_iff`），
  否则要让后缀吸收差额，而吸收后的确切形状是 `s :: encU k' ++ w^(k-k')`——正好是
  `advTM`/`srcShrink` 的出口形状（`loop_exit_rewrite_shrink`）。出口后缀此刻是格块 `B`（没有 `w`），
  所以「`k' ≠ k` 且带长不变」在出口上**不可能**（`loop_exit_len_forces_k`）。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9H

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps oneStep_run oneStep_run_state)
open PvsNP.T9C (QMW roundTM roundSteps roundIn roundOut roundOutC roundInC roundMid roundSuf
  roundIn_right roundOut_right round_run)
open PvsNP.T9D (roundGenIn roundGenIn_right roundGenInv roundGen_feeds_next)
open PvsNP.T9G (QSW segSwap segSwap_blank seamB seamN seamSteps segSwap_from_oneStep
  segSwap_seam_roundIn oneStepOut_right_eq_seam_entry seamB_length)
open PvsNP.T9 (srcSeg srcSeg_length srcSeg_rewrite_len srcSeg_len_iff srcSeg_len_absorb
  inCells tapeLen)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-! ## 1. 整轮 `oneStep ▸ segSwap ▸ roundTM` -/

/-- `segSwap` 的状态类型（搬过来命名，省得到处抄嵌套 `⊕`）。 -/
abbrev QSegC : Type := (((ℕ ⊕ Fin 2) ⊕ QSW) ⊕ (ℕ ⊕ Fin 2))

/-- 整轮的状态类型：`oneStep ⊕ (segSwap ⊕ roundTM)`。 -/
abbrev QLoop : Type := Qone ⊕ (QSegC ⊕ (QMW ⊕ Fin 5))

/-- **一整轮**：`oneStep` 走一步内层机 ▸ `segSwap` 原地对调格块与源段 ▸ `roundTM` 刷新镜像格。 -/
def loopTM (W n m : ℕ) : TM QLoop ΓL := oneStep.seq ((segSwap W n m).seq roundTM)

/-- 整轮的入口（= `oneStepIn` 抬进复合机的状态类型）。 -/
def loopIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QLoop ΓL :=
  ⟨Sum.inl (oneStepIn W q m k a v A L R6).state, (oneStepIn W q m k a v A L R6).left,
    (oneStepIn W q m k a v A L R6).head, (oneStepIn W q m k a v A L R6).right⟩

/-- 整轮的出口（= `roundOutC` 抬进复合机的状态类型）。 -/
def loopOut (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QLoop ΓL :=
  ⟨Sum.inr (Sum.inr (roundOutC W m k L (seamB W A a k ++ R6)).state),
    (roundOutC W m k L (seamB W A a k ++ R6)).left,
    (roundOutC W m k L (seamB W A a k ++ R6)).head,
    (roundOutC W m k L (seamB W A a k ++ R6)).right⟩

/-- 整轮步数：`oneStepSteps + 1 + (seamSteps + 1 + roundSteps)`（两次 `seq` 交接各 1 步）。 -/
def loopSteps (W q m k a v : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  oneStepSteps W q m k a v A + 1 + (seamSteps W A a k + 1 + roundSteps W m k)

theorem loopTM_blank (W n m : ℕ) : (loopTM W n m).blank = z := rfl

theorem loopTM_accept (W n m : ℕ) : (loopTM W n m).accept = Sum.inr (Sum.inr roundTM.accept) := rfl

theorem loopTM_reject (W n m : ℕ) : (loopTM W n m).reject = Sum.inr (Sum.inr roundTM.reject) := rfl

/-- **整轮跑完**：从 `oneStep` 入口（`oneStepIn`）跑 `loopSteps` 步落到 `roundOutC` 的带子上，
全程不停机。 -/
theorem loop_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    (loopTM W (seamN W A a k) (seamB W A a k).length).run (loopSteps W q m k a v A)
        (loopIn W q m k a v A L R6)
      = loopOut W q m k a v A L R6
    ∧ ∀ i < loopSteps W q m k a v A,
        ((loopTM W (seamN W A a k) (seamB W A a k).length).run i
          (loopIn W q m k a v A L R6)).state
          ≠ (loopTM W (seamN W A a k) (seamB W A a k).length).accept
        ∧ ((loopTM W (seamN W A a k) (seamB W A a k).length).run i
          (loopIn W q m k a v A L R6)).state
          ≠ (loopTM W (seamN W A a k) (seamB W A a k).length).reject := by
  have hA' : ∀ p ∈ A, p.1 + 2 ≤ W := fun p hp => (hA p hp).2
  have ha : a + 2 ≤ W := by omega
  have hk2 : k + 2 ≤ W := by omega
  have hmW : m + 2 ≤ W := by omega
  have hk1 : k + 2 ≤ W - 1 := hk
  obtain ⟨hseg, hsegsafe⟩ := segSwap_from_oneStep W q m k a v A L R6 hA' ha hk2 hmW
  have hround := round_run W m k hmW hk1 L (seamB W A a k ++ R6)
  -- 内层：`segSwap ▸ roundTM`
  have hentryN : (⟨roundTM.start, (roundIn W m k L (seamB W A a k ++ R6)).left,
      (roundIn W m k L (seamB W A a k ++ R6)).head,
      (roundIn W m k L (seamB W A a k ++ R6)).right⟩ : Cfg (QMW ⊕ Fin 5) ΓL)
      = roundInC W m k L (seamB W A a k ++ R6) := rfl
  obtain ⟨hinner, hinnersafe⟩ := seq_round
    (segSwap W (seamN W A a k) (seamB W A a k).length) roundTM (by rfl)
    (⟨(segSwap W (seamN W A a k) (seamB W A a k).length).start,
      (oneStepOut W q m k a v A L R6).left, (oneStepOut W q m k a v A L R6).head,
      (oneStepOut W q m k a v A L R6).right⟩ : Cfg QSegC ΓL)
    (seamSteps W A a k)
    (⟨(segSwap W (seamN W A a k) (seamB W A a k).length).accept,
      (roundIn W m k L (seamB W A a k ++ R6)).left,
      (roundIn W m k L (seamB W A a k ++ R6)).head,
      (roundIn W m k L (seamB W A a k ++ R6)).right⟩ : Cfg QSegC ΓL)
    hseg hsegsafe rfl
    (roundSteps W m k) (roundOutC W m k L (seamB W A a k ++ R6))
    (by rw [hentryN]; exact hround.1)
    (by rw [hentryN]; exact hround.2)
  -- 外层：`oneStep ▸ (segSwap ▸ roundTM)`
  obtain ⟨hfin, hsaf⟩ := seq_round oneStep
    ((segSwap W (seamN W A a k) (seamB W A a k).length).seq roundTM) (by rfl)
    (oneStepIn W q m k a v A L R6) (oneStepSteps W q m k a v A)
    (oneStepOut W q m k a v A L R6)
    (oneStep_run W q m k a v A L R6 hq haW hv hk hm hA)
    (oneStep_run_state W q m k a v A L R6 hq haW hv hk hm hA) rfl
    (seamSteps W A a k + 1 + roundSteps W m k)
    (⟨Sum.inr (roundOutC W m k L (seamB W A a k ++ R6)).state,
      (roundOutC W m k L (seamB W A a k ++ R6)).left,
      (roundOutC W m k L (seamB W A a k ++ R6)).head,
      (roundOutC W m k L (seamB W A a k ++ R6)).right⟩ :
        Cfg (QSegC ⊕ (QMW ⊕ Fin 5)) ΓL)
    hinner hinnersafe
  refine ⟨?_, ?_⟩
  · simpa [loopTM, loopIn, loopOut, loopSteps] using hfin
  · intro i hi
    exact hsaf i (by simpa [loopSteps] using hi)


/-- `encU k` 的长度。 -/
theorem encU_len (k : ℕ) : (Lookup.encU k).length = k + 2 := by
  simp [Lookup.encU]

/-! ## 2. 出口带子 = `roundGenIn` 的入口带子（round 这一层的闭环） -/

/-- **出口右文**（逐字）：`roundMid │ 镜像格(k) │ s │ 源段(k) │ R`。 -/
theorem loopOut_right_form (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (loopOut W q m k a v A L R6).right
      = (roundMid W m ++ encCellW W k)
        ++ (s :: (Lookup.encU k ++ (seamB W A a k ++ R6))) := by
  show (roundOut W m k L (seamB W A a k ++ R6)).right = _
  rw [roundOut_right]
  simp [roundSuf, List.append_assoc]

/-- **旧源段逐字原样**：出口 `R` 区里躺着 `s :: encU k`（= `srcSeg k`），一格不改。 -/
theorem loopOut_srcSeg (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (loopOut W q m k a v A L R6).right
      = roundMid W m ++ (encCellW W k ++ (srcSeg k ++ (seamB W A a k ++ R6))) := by
  rw [loopOut_right_form, T9.srcSeg]
  simp only [List.cons_append, List.append_assoc]

/-- **出口带子 = `roundGenIn W m k k` 的入口带子**（逐字，三件都相等）。
即：状态槽 = 新状态 `m`、镜像格 = 源值 `k`、源槽 = `s :: encU k`、格块 `B` 落进 `R` 区。 -/
theorem loopOut_tape_eq_roundGenIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (loopOut W q m k a v A L R6).left
        = (roundGenIn W m k k L (seamB W A a k ++ R6)).left
      ∧ (loopOut W q m k a v A L R6).head
        = (roundGenIn W m k k L (seamB W A a k ++ R6)).head
      ∧ (loopOut W q m k a v A L R6).right
        = (roundGenIn W m k k L (seamB W A a k ++ R6)).right := by
  refine ⟨rfl, rfl, ?_⟩
  show (roundOut W m k L (seamB W A a k ++ R6)).right = _
  rw [roundOut_right, roundGenIn_right]

/-! ## 3. 出口带子 **≠ 任何 `oneStepIn`**（全参数全称） -/

/-- `P ++ c :: X` 在第 `|P|` 位读出来是 `c`。 -/
theorem getElem?_append_cons {α : Type} (P : List α) (c : α) (X : List α) :
    (P ++ c :: X)[P.length]? = some c := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- **`oneStepIn` 右文的分段形**：`状态格尾 │ s │ 镜像格 │ 格子串（o 打头）│ s │ 源段 │ R6`。 -/
theorem oneStepIn_right_form (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (oneStepIn W q m k a v A L R6).right
      = ((encCellW W q).tail ++ s :: encCellW W m)
        ++ (encCellsW W (A ++ [(a, true), (v, false)]) ++ (s :: (Lookup.encU k ++ R6))) := by
  rw [T9.oneStepIn_right,
    show inCells a v m A = (m, false) :: (A ++ [(a, true), (v, false)]) from rfl,
    T9.cfgW_right_shape]
  simp only [Lookup.encU, List.append_assoc, List.cons_append]

/-- **出口带子不是任何 `oneStepIn` 的右文**（真结论，不是修辞）：
出口在「镜像格之后」紧跟 `s`（源段分隔符），而 `oneStepIn` 那里必须是格块的头一格 `o`。
**全参数全称**：换 `oneStepIn` 的任何参数都堵不上这个位。 -/
theorem loopOut_right_ne_oneStepIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hm : m + 2 ≤ W) (hk : k + 2 ≤ W) :
    ∀ (q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL),
      q' + 2 ≤ W → m' + 2 ≤ W →
      (loopOut W q m k a v A L R6).right ≠ (oneStepIn W q' m' k' a' v' A' L' R6').right := by
  intro q' m' k' a' v' A' L' R6' hq' hm' heq
  -- 出口：第 `2W` 位是 `s`
  have hl1 : (roundMid W m ++ encCellW W k).length = 2 * W := by
    rw [List.length_append, T9F.roundMid_length W m hm, encCellW_length W k hk]
    omega
  have h1 : (loopOut W q m k a v A L R6).right[2 * W]? = some s := by
    rw [loopOut_right_form, ← hl1]
    exact getElem?_append_cons _ s _
  -- 入口：第 `2W` 位是 `o`
  obtain ⟨rest, hrest⟩ := T9B2.encCellsW_head_o W (A' ++ [(a', true), (v', false)]) (by simp)
  have hl2 : ((encCellW W q').tail ++ s :: encCellW W m').length = 2 * W := by
    rw [List.length_append, List.length_cons, List.length_tail,
      encCellW_length W q' hq', encCellW_length W m' hm']
    omega
  have h2 : (oneStepIn W q' m' k' a' v' A' L' R6').right[
      ((encCellW W q').tail ++ s :: encCellW W m').length]? = some o := by
    rw [oneStepIn_right_form, hrest, List.cons_append]
    exact getElem?_append_cons _ o _
  rw [hl2] at h2
  rw [heq, h2] at h1
  exact absurd h1 (by decide)

/-! ## 4. 出口 `R` 区旧源段的改写长度账 -/

/-- 整轮**带长逐字不变**（入口 = `oneStepIn` 的带子，出口 = `roundOutC` 的带子）。 -/
theorem loop_tapeLen (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W)
    (hm : m + 2 ≤ W) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    tapeLen (loopOut W q m k a v A L R6) = tapeLen (loopIn W q m k a v A L R6) := by
  have hB : (seamB W A a k).length = W * (A.length + 2) :=
    seamB_length W A a k (fun p hp => (hA p hp).2) (by omega) hk
  have hcells : ∀ p ∈ A ++ [(a, true), (v, false)], p.1 + 2 ≤ W := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (hA p hp).2
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    rw [List.mem_singleton] at hp
    subst hp
    omega
  have hcellsLen : (encCellsW W (A ++ [(a, true), (v, false)])).length
      = W * (A.length + 2) := by
    rw [encCellsW_length W _ hcells]
    simp
  have hlM : (roundMid W m).length = W := T9F.roundMid_length W m hm
  have hlK : (encCellW W k).length = W := encCellW_length W k hk
  have hlM2 : (encCellW W m).length = W := encCellW_length W m hm
  have hlUk : (Lookup.encU k).length = k + 2 := encU_len k
  have hlQ : (encCellW W q).tail.length = W - 1 := by
    rw [List.length_tail, encCellW_length W q hq]
  have hexit : (loopOut W q m k a v A L R6).right.length
      = 2 * W + (1 + (k + 2 + ((seamB W A a k).length + R6.length))) := by
    rw [loopOut_right_form]
    simp only [List.length_append, List.length_cons, hlM, hlK, hlUk]
    omega
  have hentry : (loopIn W q m k a v A L R6).right.length
      = 2 * W + (W * (A.length + 2) + (1 + (k + 2 + R6.length))) := by
    rw [show (loopIn W q m k a v A L R6).right
        = ((encCellW W q).tail ++ s :: encCellW W m)
          ++ (encCellsW W (A ++ [(a, true), (v, false)])
            ++ (s :: (Lookup.encU k ++ R6))) from oneStepIn_right_form W q m k a v A L R6]
    simp only [List.length_append, List.length_cons, hlQ, hlM2, hcellsLen, hlUk]
    omega
  have hleft : (loopOut W q m k a v A L R6).left.length
      = (loopIn W q m k a v A L R6).left.length := rfl
  show tapeLen (loopOut W q m k a v A L R6) = tapeLen (loopIn W q m k a v A L R6)
  simp only [tapeLen]
  rw [hleft, hexit, hentry, hB]
  omega

/-- **出口改写源段的长度账（一般式）**：把 `s :: encU k` 改写成 `k'`、并在它和格块之间插入
`R'` 之后，带长不变 ⟺ `|R'| + k' = k`。即：**改写不改带长当且仅当差值被插在源段后面的缓冲吃掉**。 -/
theorem loop_exit_rewrite_len (W : ℕ) (A : List (ℕ × Bool)) (a k k' : ℕ) (R6 R' : List ΓL) :
    (srcSeg k' ++ (R' ++ (seamB W A a k ++ R6))).length
        = (srcSeg k ++ (seamB W A a k ++ R6)).length
      ↔ R'.length + k' = k := by
  simp only [List.length_append, srcSeg_length]
  constructor <;> intro h <;> omega

/-- **后缀原样时，等长 ⟺ 值不变**：出口那一格不动后缀、又要带长不变，只能 `k' = k`。 -/
theorem loop_exit_len_forces_k (W : ℕ) (A : List (ℕ × Bool)) (a k k' : ℕ) (R6 : List ΓL) :
    (srcSeg k' ++ (seamB W A a k ++ R6)).length = (srcSeg k ++ (seamB W A a k ++ R6)).length
      ↔ k' = k :=
  srcSeg_len_iff k k' _

/-- **缩小的那条路（`k' ≤ k`）**：把多出来的 `k − k'` 个 `o` 涂成 `w`、甩在源段与格块之间，
带长**逐字不变**——正好是 `srcShrink` / `advTM` 的出口形状（`adv_run` 的 `w^(src-c)` 缓冲）。 -/
theorem loop_exit_rewrite_shrink (W : ℕ) (A : List (ℕ × Bool)) (a k k' : ℕ) (R6 : List ΓL)
    (h : k' ≤ k) :
    (srcSeg k' ++ (List.replicate (k - k') w ++ (seamB W A a k ++ R6))).length
      = (srcSeg k ++ (seamB W A a k ++ R6)).length := by
  simp only [List.length_append, List.length_replicate, srcSeg_length]
  omega

/-! ## 5. `#eval`：真跑一整轮，逐字核出口 -/

section Eval

instance : DecidableEq QLoop := by
  unfold QLoop QSegC PvsNP.StepB.Qone; infer_instance

/-- W=5、q=1、m=2、k=1、a=3、v=2、A=[]。 -/
def eOut1 : Cfg QLoop ΓL :=
  (loopTM 5 (seamN 5 [] 3 1) (seamB 5 [] 3 1).length).run
    (loopSteps 5 1 2 1 3 2 []) (loopIn 5 1 2 1 3 2 [] [] [])
/-- W=6、q=3、m=1、k=1、a=4、v=2、A=[(1,false)]、L=[w,z]、R6=[y]。 -/
def eOut2 : Cfg QLoop ΓL :=
  (loopTM 6 (seamN 6 [(1, false)] 4 1) (seamB 6 [(1, false)] 4 1).length).run
    (loopSteps 6 3 1 1 4 2 [(1, false)]) (loopIn 6 3 1 1 4 2 [(1, false)] [w, z] [y])

#eval (loopSteps 5 1 2 1 3 2 [], seamN 5 [] 3 1, (seamB 5 [] 3 1).length)
#eval (loopSteps 6 3 1 1 4 2 [(1, false)], seamN 6 [(1, false)] 4 1,
  (seamB 6 [(1, false)] 4 1).length)
#eval eOut1.right
#eval (PvsNP.T9D.roundGenIn 5 2 1 1 [] (seamB 5 [] 3 1 ++ [])).right
-- 出口 = roundGenIn 入口（逐字）
#eval (eOut1.left == (PvsNP.T9D.roundGenIn 5 2 1 1 [] (seamB 5 [] 3 1 ++ [])).left
  && eOut1.head == (PvsNP.T9D.roundGenIn 5 2 1 1 [] (seamB 5 [] 3 1 ++ [])).head
  && eOut1.right == (PvsNP.T9D.roundGenIn 5 2 1 1 [] (seamB 5 [] 3 1 ++ [])).right)
#eval (eOut2.left == (PvsNP.T9D.roundGenIn 6 1 1 1 [w, z] (seamB 6 [(1, false)] 4 1 ++ [y])).left
  && eOut2.head == (PvsNP.T9D.roundGenIn 6 1 1 1 [w, z] (seamB 6 [(1, false)] 4 1 ++ [y])).head
  && eOut2.right == (PvsNP.T9D.roundGenIn 6 1 1 1 [w, z] (seamB 6 [(1, false)] 4 1 ++ [y])).right)
-- 出口 ≠ 各候选 `oneStepIn`（同前缀参数、以及把格块塞回去的形状）
#eval (eOut1.right == (PvsNP.StepB.oneStepIn 5 2 1 1 3 2 [] [] []).right)
#eval (eOut1.right == (PvsNP.StepB.oneStepIn 5 1 2 1 3 2 [] [] (seamB 5 [] 3 1)).right)
#eval (eOut1.right == (PvsNP.StepB.oneStepIn 5 2 1 1 3 2 [] [] (seamB 5 [] 3 1)).right)
-- 带长：入口 vs 出口（应相等）；`y` 个数（都 0）
#eval ((eOut1.left.length, eOut1.head, eOut1.right.length))
#eval ((loopIn 5 1 2 1 3 2 [] [] []).right.length)
#eval ((eOut2.left.length, eOut2.right.length, (loopIn 6 3 1 1 4 2 [(1, false)] [w, z] [y]).right.length))
#eval (eOut1.right.filter (fun c => c == y)).length
#eval (eOut2.right.filter (fun c => c == y)).length

end Eval

end T9H
end PvsNP
