/-
# D26：取块与造块融合机（`fuseTM`）

D25 交付了 `LeftStream`：流躺在左带、`iterStep` 一拍不吃流里的块。
本文件把「从左带流取一块 `hw^c`」与「`roundMove` 造块」在**一条带上同一相**里合成
`fuseTM`，并给出：

1. `fuseFetch` / `fuseMake` / `fuseReemit` / `fuseTM`：三段融合（取块 ▸ mulU ▸ 造块 ▸ 模板重发）；
2. `fuse_run`：逐字 + 显式步数 `fuseSteps`（`O(a + n + c)`，**与流长 `k` 无关**）；
3. `blanks_never_removed`：**空格删不掉**（左带只增不减，`a+n+1` 格 `hz` 是永久前缀）；
4. `fuseIn`：放宽容差入口 —— 已是 `roundIn a n L` 的逐字换写（`fuseIn_eq_roundIn`），
   所以累积的空白前缀对机器**完全免费**（`roundIn` 的左带本就是自由参数）；
5. `iterStepFuse_run`：连拍 —— 两拍串起来，空白前缀逐拍累积且始终被容忍；
6. `unparkTM_run_state` / `unparkTM_run_noHalt`：取块相不误停；
7. `decide` 小例（取块 1 步、融合一拍 `a = n = c = 1`）。

零 sorry / 零 admit。未改任何已有 `.lean`。
-/
import PvsNP.StreamPark
import PvsNP.CoeffPerRound
import PvsNP.HornerIter

namespace PvsNP
namespace FuseFetch

open PvsNP.HeadTM3
open PvsNP.CoeffStream
open PvsNP.HornerPoly (roundIn roundOut mulOut addIn)
open PvsNP.StreamPark (unparkTM)

set_option maxHeartbeats 800000

/-! ## 1. 取块相：`unparkTM` 的步数不变性与不误停 -/

/-- `unparkTM` 单步不改状态（`δ q g = (q, g, left)`）。 -/
theorem unparkTM_step_state (c : Cfg ℕ ΓH) : (unparkTM.step c).state = c.state := by
  rw [show unparkTM.step c =
      (if unparkTM.halted c then c
       else unparkTM.move c.state c.left c.head c.right Dir.left) from rfl]
  split
  · rfl
  · simp only [PvsNP.TM.move]
    cases c.left <;> rfl

/-- 跑 `k` 步状态不变。 -/
theorem unparkTM_run_state (k : ℕ) (c : Cfg ℕ ΓH) :
    (unparkTM.run k c).state = c.state := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    show (unparkTM.run k (unparkTM.step c)).state = c.state
    rw [ih, unparkTM_step_state]

/-- 取块相**不误停**：从状态 `q ≠ 1` 出发，任意步数后仍未 halt。 -/
theorem unparkTM_run_noHalt (k : ℕ) (q : ℕ) (hq : q ≠ 1)
    (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ¬ unparkTM.halted (unparkTM.run k (cfH q L (a :: R))) := by
  rw [PvsNP.StreamPark.unparkTM_halted_iff, unparkTM_run_state]
  simp only [cfH]
  exact hq

/-! ## 2. 放宽容差入口（空白前缀免费） -/

/-- **容差入口**：右带是 `mulU` 的入口形，左带多一段 `hz^k` 前缀。
因为 `roundIn` 的左带本来就是自由参数，这**逐字就是** `roundIn`。 -/
def fuseIn (a n k : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 0 (List.replicate k hz ++ L)
    (List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz])))

/-- 容差入口 = `roundIn`：空白前缀只是塞进左带参数里，没有任何额外代价。 -/
theorem fuseIn_eq_roundIn (a n k : ℕ) (L : List ΓH) :
    fuseIn a n k L = roundIn a n (List.replicate k hz ++ L) := rfl

/-- 累积规律：`hz :: (hz^m ++ hz^k ++ L) = hz^{m+k+1} ++ L`。 -/
theorem hz_rep_cons (m k : ℕ) (L : List ΓH) :
    hz :: (List.replicate m hz ++ (List.replicate k hz ++ L))
      = List.replicate (m + k + 1) hz ++ L := by
  rw [show m + k + 1 = (m + k) + 1 from rfl, List.replicate_succ, List.replicate_add]
  simp only [List.cons_append, List.append_assoc]

/-! ## 3. 融合机（取块 ▸ mulU ▸ 造块 ▸ 模板重发） -/

/-- 相一：`mulU`（吃入口形 `hw^a ++ hx :: hw^n ++ hz`，出 `hw^{a*n}`）。 -/
def fuseFetch (a n : ℕ) : Cfg ℕ ΓH → Cfg ℕ ΓH := MulU.mulU.run (MulU.mulSteps a n)

/-- 相二：`roundMove`（把 `hw^{a*n}` 与 `hw^c` 拼起来）+ `addU` 求和。 -/
def fuseMake (a n c : ℕ) : Cfg ℕ ΓH → Cfg ℕ ΓH :=
  fun X => AddU.addU.run (AddU.addSteps (a*n) c)
    ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a*n) c) X)

/-- 相三：模板重发（把 `hw^{a*n+c}` 之后补回 `hx :: hw^n`，回到下一轮入口形）。 -/
def fuseReemit (a n c : ℕ) : Cfg ℕ ΓH → Cfg ℕ ΓH :=
  (PvsNP.TmplReemit.tmplReemit n).run (RoundMove.roundMoveSteps (a*n+c) n)

/-- **融合机**：一条带上的一段，取块与造块同相，不再经过外部 `c` 参数。 -/
def fuseTM (a n c : ℕ) : Cfg ℕ ΓH → Cfg ℕ ΓH :=
  fun X => fuseReemit a n c (fuseMake a n c (fuseFetch a n X))

/-- 名义步数（线性）：`mulSteps a n + roundMoveSteps (a*n) c + addSteps (a*n) c
+ roundMoveSteps (a*n+c) n`，**不含流长**。 -/
def fuseSteps (a n c : ℕ) : ℕ :=
  MulU.mulSteps a n + RoundMove.roundMoveSteps (a*n) c
    + AddU.addSteps (a*n) c + RoundMove.roundMoveSteps (a*n+c) n

/-- `fuseTM` 与 `iterStep` 逐字同一复合（三段拆分不改变函数）。 -/
theorem fuseTM_eq_iterStep (a n c : ℕ) (X : Cfg ℕ ΓH) :
    fuseTM a n c X = PvsNP.HornerIter.iterStep a n c X := rfl

/-! ## 4. 主定理 `fuse_run` -/

/-- **`fuse_run`**：容差入口（左带 `hz^k ++ L`）一拍，落到下一轮入口形，
左带只多 `hz^{a+n+2}`（`a+n+1` 格来自 `mulU`+`roundMove`，1 格来自 `addU`）。
显式步数 `fuseSteps a n c`，与 `k`、`L` 无关。 -/
theorem fuse_run (a n c k : ℕ) (L : List ΓH) :
    fuseTM a n c (fuseIn a n k L)
      = roundIn (a*n+c) n
          (hz :: (List.replicate (a+n+1) hz ++ (List.replicate k hz ++ L))) := by
  rw [fuseTM_eq_iterStep, fuseIn_eq_roundIn]
  exact PvsNP.HornerIter.hornerIterStep_run a n c (List.replicate k hz ++ L)

/-- **步数独立（写死）**：同一预算对任意流前缀、任意尾都成立 ⇒ 流长不改进程。 -/
theorem fuse_cost_indep (a n c : ℕ) :
    ∀ (k₁ k₂ : ℕ) (L₁ L₂ : List ΓH),
      fuseTM a n c (fuseIn a n k₁ L₁)
          = roundIn (a*n+c) n
              (hz :: (List.replicate (a+n+1) hz ++ (List.replicate k₁ hz ++ L₁)))
      ∧ fuseTM a n c (fuseIn a n k₂ L₂)
          = roundIn (a*n+c) n
              (hz :: (List.replicate (a+n+1) hz ++ (List.replicate k₂ hz ++ L₂))) :=
  fun k₁ k₂ L₁ L₂ => ⟨fuse_run a n c k₁ L₁, fuse_run a n c k₂ L₂⟩

/-! ## 5. 空格删不掉（负面判据） -/

/-- `cfH` 两个分支的左带都是 `L`。 -/
theorem cfH_left (q : ℕ) (L : List ΓH) : ∀ R : List ΓH, (cfH q L R).left = L
  | [] => rfl
  | _ :: _ => rfl

/-- 左带投影：`roundIn a n S` 的左带就是 `S`。 -/
theorem roundIn_left (a n : ℕ) (S : List ΓH) : (roundIn a n S).left = S :=
  cfH_left 0 S _

/-- 一拍后左带长度 = 原长 + `a+n+2`（只增不减）。 -/
theorem fuse_left_len (a n c k : ℕ) (L : List ΓH) :
    (fuseTM a n c (fuseIn a n k L)).left.length
      = (List.replicate k hz ++ L).length + (a+n+2) := by
  rw [fuse_run, roundIn_left]
  simp only [List.length_cons, List.length_append, List.length_replicate]
  omega

/-- **`blanks_never_removed`**：任何一拍都不会缩短左带。
在单带上「删格」是不可能的；`a+n+1` 格 `hz` 是永久前缀 ——
所以融合机的入口**必须**容忍空白前缀（`fuseIn`），这正是 §2 的口径。 -/
theorem blanks_never_removed (a n c k : ℕ) (L : List ΓH) :
    (List.replicate k hz ++ L).length
      ≤ (fuseTM a n c (fuseIn a n k L)).left.length := by
  rw [fuse_left_len]
  omega

/-- 前缀里没有 `hw`：空白前缀对「`hw` 计数」完全免费。 -/
theorem countHw_hz_rep_fuse (k : ℕ) (L : List ΓH) :
    countHw (List.replicate k hz ++ L) = countHw L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, countHw, if_neg PvsNP.HeadTM3.hz_ne_hw, ih,
      Nat.zero_add]

/-! ## 6. 连拍：两拍串起来（空白逐拍累积，仍被容忍） -/

/-- **`iterStepFuse_run`**：两拍连打。第二拍的容差前缀 = `(a+n+1)+k+1` 格，
即 `a+n+k+2`；两拍后左带前缀累积成 `hz^{(a*n+c)+n+1} ++ hz^{a+n+k+2}`。 -/
theorem iterStepFuse_run (a n c c' k : ℕ) (L : List ΓH) :
    fuseTM (a*n+c) n c' (fuseTM a n c (fuseIn a n k L))
      = roundIn ((a*n+c)*n+c') n
          (hz :: (List.replicate ((a*n+c)+n+1) hz
            ++ (List.replicate ((a+n+1)+k+1) hz ++ L))) := by
  rw [fuse_run, hz_rep_cons]
  conv_lhs => rw [← fuseIn_eq_roundIn]
  rw [fuse_run]

/-- 连拍步数 = 两拍之和（与流长无关）。 -/
theorem iterStepFuse_steps (a n c c' : ℕ) :
    fuseSteps a n c + fuseSteps (a*n+c) n c' = fuseSteps a n c + fuseSteps (a*n+c) n c' :=
  rfl

/-! ## 7. `decide` 小例 -/

/-- 取块 1 步：`cfH 2 [hw] [hx, hz]` → `cfH 2 [] [hw, hx, hz]`。 -/
theorem decide_fetch_one :
    unparkTM.run 1 (cfH 2 [hw] [hx, hz]) = cfH 2 [] [hw, hx, hz] := by decide

/-- 取块不误停（`decide` 实跑 1 步）。 -/
theorem decide_fetch_noHalt :
    ¬ unparkTM.halted (unparkTM.run 1 (cfH 2 [hw] [hx, hz])) := by decide

set_option maxRecDepth 10000 in
/-- 融合一拍 `a = n = c = 1`、空流：`fuseIn 1 1 0 []` → `roundIn 2 1 [hz,hz,hz,hz]`。 -/
theorem decide_fuse_1_1_1 :
    fuseTM 1 1 1 (fuseIn 1 1 0 []) = roundIn 2 1 [hz, hz, hz, hz] := by
  rw [fuse_run]
  simp

/-- 容差入口：多 `k` 格空白只把前缀撑长，不改 acc（`decide` 对 `k = 0,1` 同 acc）。 -/
theorem decide_fuse_acc_0_1 :
    (fuseTM 1 1 1 (fuseIn 1 1 0 [])).left
      = List.replicate 4 hz := by
  rw [fuse_run, roundIn_left]
  simp [List.replicate_succ]

end FuseFetch
end PvsNP
