import PvsNP.StreamPark
import PvsNP.CoeffPerRound

/-!
# D25：左带流入口（路线 b 的第 5 项收口）

D24 `StreamPark` 给了「整条流一次性停到左带」：`parkTM` 出口
`cfH 2 (rest.reverse ++ hread :: hw^c ++ W) []`。本文件把「左带流」这条路线
接进迭代：

* §1 `unparkOne_run` / `unparkBlock_run` / `unparkBlockSep_run`：
  从左带流**近端**逐格（或整块 `hw^c`、或带分隔符的 `hw^c ++ [hs]`）取回右带，
  代价 `1` / `c` / `c+1` 步 —— `unparkTM` 的逐块特化（D24 §7 缺口的第 2 项）。
* §2 `iterStepL_run`：`iterStep` 对左带内容**完全无感**（左带前缀是参数 `S`），
  所以「流躺在左带」时一拍照跑，流一格不动、步数与 `|S|` 无关。
  同时给出「本轮块在流里」时它被原样携带（不消耗）——这就是**精确断点**：
  消耗必须与 `roundMove` 造块那一相**融合**，而 `mulU` 已先往左带插了
  `a+n+1` 格 `hz`，融合机的入口形与现成 `roundMove` 入口形差这 `a+n+1` 格。
* §3 `runFKL_run`：`K` 拍，系数逐拍从表里取（`accFK` / `hzPrefixFK`），
  出口与 D22 `runFK_run` 逐字一致；`runFKL_polyEval` 交卷 = `polyEval`；
  `runFKL_stream_count`：`K` 拍往左带**只加 `hz`**，流的 `hw` 数不增不减。
* §4 `decide` 小例（两张不同系数表 + 取块）。

零 sorry、零 admit；未改任何已有 `.lean`。
-/

namespace PvsNP
namespace LeftStream

open PvsNP.HeadTM3
open PvsNP.CoeffStream
open PvsNP.HornerPoly (roundIn)

set_option maxHeartbeats 800000

/-! ## 1. 从左带流取回：一格 / 一整块 / 带分隔符一整块 -/

/-- **取一格**：左带近端一格 `a` 搬到右带最前，`1` 步。 -/
theorem unparkOne_run (q : ℕ) (hq : q ≠ 1) (a : ΓH) (L : List ΓH) (hd : ΓH) (T : List ΓH) :
    PvsNP.StreamPark.unparkTM.run 1 (cfH q (a :: L) (hd :: T)) = cfH q L (a :: hd :: T) := by
  have h := PvsNP.StreamPark.unpark_aux q hq [a] L T hd
  simpa using h

/-- **取一块**：左带近端 `hw^c` 整块搬到右带最前，`c` 步（`c = 0` 时零步）。
这就是「每拍从流里取一块」的物理原语。 -/
theorem unparkBlock_run (q : ℕ) (hq : q ≠ 1) (c : ℕ) (L : List ΓH) (hd : ΓH) (T : List ΓH) :
    PvsNP.StreamPark.unparkTM.run c (cfH q (List.replicate c hw ++ L) (hd :: T))
      = cfH q L (List.replicate c hw ++ hd :: T) := by
  have h := PvsNP.StreamPark.unpark_aux q hq (List.replicate c hw) L T hd
  rw [List.length_replicate, List.reverse_replicate] at h
  exact h

/-- **取一块（带分隔符）**：左带近端 `hw^c ++ [hs]`（`hs` = `9`，块终止符）搬到右带，
`c+1` 步。这就是「流的块边界也一起搬」的版本（流被读成带界标）。 -/
theorem unparkBlockSep_run (q : ℕ) (hq : q ≠ 1) (c : ℕ) (S : List ΓH) (hd : ΓH) (T : List ΓH) :
    PvsNP.StreamPark.unparkTM.run (c + 1) (cfH q (List.replicate c hw ++ hs :: S) (hd :: T))
      = cfH q S (hs :: (List.replicate c hw ++ hd :: T)) := by
  have h := PvsNP.StreamPark.unpark_aux q hq (List.replicate c hw ++ [hs]) S T hd
  simpa using h

/-- 取一格与 D24 的「整条取回」对得上：`unparkTM_run` 是 `c = |rest|` 的全长版。 -/
theorem unparkBlock_eq_unparkTM (q : ℕ) (hq : q ≠ 1) (c : ℕ) (L : List ΓH) :
    PvsNP.StreamPark.unparkTM.run c (cfH q (List.replicate c hw ++ L) [])
      = cfH q L (List.replicate c hw ++ [hz]) := by
  have h := PvsNP.StreamPark.unpark_aux q hq (List.replicate c hw) L [] hz
  simpa [List.length_replicate, List.reverse_replicate,
    PvsNP.HeadTM3.cfH] using h

/-! ## 2. 接 `iterStep`：流躺在左带 -/

/-- 左带流版的一拍 = `HornerIter.iterStep`（左带是自由参数，流就是那个参数）。 -/
def iterStepL (a n c : ℕ) : Cfg ℕ ΓH → Cfg ℕ ΓH := PvsNP.HornerIter.iterStep a n c

/-- 名义步数：与 `HornerIter.iterStepSteps` 同值，**不含 `|S|`**。 -/
def iterStepLSteps (a n c : ℕ) : ℕ := PvsNP.HornerIter.iterStepSteps a n c

theorem iterStepL_run (a n c : ℕ) (S : List ΓH) :
    iterStepL a n c (roundIn a n S)
      = roundIn (a*n+c) n (hz :: (List.replicate (a+n+1) hz ++ S)) :=
  PvsNP.HornerIter.hornerIterStep_run a n c S

/-- **步数独立性（写死）**：同一个步数预算 `iterStepLSteps a n c` 对所有流都成立
—— 流有多长，一拍都不多花一步（流只是被带着走）。 -/
theorem iterStepL_cost_indep (a n c : ℕ) :
    ∀ S₁ S₂ : List ΓH,
      iterStepL a n c (roundIn a n S₁)
          = roundIn (a*n+c) n (hz :: (List.replicate (a+n+1) hz ++ S₁))
      ∧ iterStepL a n c (roundIn a n S₂)
          = roundIn (a*n+c) n (hz :: (List.replicate (a+n+1) hz ++ S₂)) :=
  fun S₁ S₂ => ⟨iterStepL_run a n c S₁, iterStepL_run a n c S₂⟩

/-- **本轮块被原样携带（不消耗）**：流首是 `hw^c`（本轮系数块）时，跑完一拍
它仍逐字在左带上（只多了 `hz` 前缀）。所以「每拍从流里吃掉一块」在现成
`iterStep` 上是做不到的 —— 需要把取块与 `roundMove` 造块融合（见 NOTES §3 断点）。 -/
theorem iterStepL_block_untouched (a n c : ℕ) (S : List ΓH) :
    iterStepL a n c (roundIn a n (List.replicate c hw ++ S))
      = roundIn (a*n+c) n
          (hz :: (List.replicate (a+n+1) hz ++ List.replicate c hw ++ S)) := by
  rw [iterStepL_run, List.append_assoc]

/-! ## 3. `K` 拍：系数逐拍从表里取 -/

/-- `K` 拍（左带流版）：与 D22 `CoeffPerRound.runFK` 逐字同一函数。 -/
def runFKL (n : ℕ) (cs : List ℕ) (a : ℕ) (X : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  PvsNP.CoeffPerRound.runFK n cs a X

/-- **`runFKL_run`**：`K` 拍从 `roundIn a n S` 出发，落在
`roundIn (accFK cs a) n (hzPrefixFK cs a ++ S)` —— 与 D22 `runFK_run` 逐字同形。 -/
theorem runFKL_run (cs : List ℕ) (a n : ℕ) (S : List ΓH) :
    runFKL n cs a (roundIn a n S)
      = roundIn (PvsNP.CoeffPerRound.accFK n cs a) n
          (PvsNP.CoeffPerRound.hzPrefixFK n cs a ++ S) :=
  PvsNP.CoeffPerRound.runFK_run cs a n S

/-- **交卷形**：`K` 拍后 acc 块 = `polyEval (cs.reverse ++ [a]) n`。 -/
theorem runFKL_polyEval (cs : List ℕ) (a n : ℕ) (S : List ΓH) :
    runFKL n cs a (roundIn a n S)
      = roundIn (PvsNP.EvalPolyTM.polyEval (cs.reverse ++ [a]) n) n
          (PvsNP.CoeffPerRound.hzPrefixFK n cs a ++ S) := by
  rw [runFKL_run, PvsNP.CoeffPerRound.accFK_eq_polyEval]

/-- 数 `hw` 对拼接可加。 -/
theorem countHw_append (x y : List ΓH) : countHw (x ++ y) = countHw x + countHw y := by
  induction x with
  | nil => simp [countHw]
  | cons g t ih => simp only [List.cons_append, countHw, ih]; omega

/-- 全 `hz` 的块没有 `hw`。 -/
theorem countHw_hz_rep (k : ℕ) : countHw (List.replicate k hz) = 0 := by
  induction k with
  | zero => simp [countHw]
  | succ k ih => rw [List.replicate_succ]; simp [countHw, PvsNP.HeadTM3.hz_ne_hw, ih]

/-- `hzPrefixFK` 全是 `hz`：`K` 拍的左带增长不伪造任何 `hw` 格。 -/
theorem hzPrefixFK_countHw (n : ℕ) (cs : List ℕ) (a : ℕ) :
    countHw (PvsNP.CoeffPerRound.hzPrefixFK n cs a) = 0 := by
  induction cs generalizing a with
  | nil => simp [PvsNP.CoeffPerRound.hzPrefixFK, countHw]
  | cons c cs ih =>
    rw [PvsNP.CoeffPerRound.hzPrefixFK_cons]
    simp [countHw_append, ih, countHw, PvsNP.HeadTM3.hz_ne_hw, countHw_hz_rep]

/-- **流的 `hw` 数守恒**：`K` 拍之后左带上的 `hw` 个数 = 流里原有的个数
（一拍只往左带加 `hz`，不写 `hw`）——流被完整携带，一格不丢、不与工作块混账。 -/
theorem runFKL_stream_count (cs : List ℕ) (a n : ℕ) (S : List ΓH) :
    countHw (PvsNP.CoeffPerRound.hzPrefixFK n cs a ++ S) = countHw S := by
  rw [countHw_append, hzPrefixFK_countHw, Nat.zero_add]

/-! ## 4. `decide` 小例 -/

/-- 取一格：`[hw, ho] | hx…` → `[ho] | hw, hx…`。 -/
theorem decide_unparkOne :
    PvsNP.StreamPark.unparkTM.run 1 (cfH 0 [hw, ho] [hx, hz]) = cfH 0 [ho] [hw, hx, hz] := by
  decide

/-- 取一块 `c = 2`：两格 `hw` 一起搬到右带最前。 -/
theorem decide_unparkBlock2 :
    PvsNP.StreamPark.unparkTM.run 2 (cfH 0 [hw, hw, ho] [hx, hz])
      = cfH 0 [ho] [hw, hw, hx, hz] := by
  decide

/-- 带分隔符取块 `c = 2`（3 步）：`hw, hw, hs` 一起过去。 -/
theorem decide_unparkBlockSep2 :
    PvsNP.StreamPark.unparkTM.run 3 (cfH 0 [hw, hw, hs, ho] [hx, hz])
      = cfH 0 [ho] [hs, hw, hw, hx, hz] := by
  decide

/-- 系数表 `[2,1]`、`n=3`、`a=1`：`1 → 5 → 16`。 -/
theorem decide_accFK_21 : PvsNP.CoeffPerRound.accFK 3 [2, 1] 1 = 16 := by decide

/-- 系数表 `[1,2]`（同一 `a`、`n`，次序换了）：`1 → 4 → 14`。 -/
theorem decide_accFK_12 : PvsNP.CoeffPerRound.accFK 3 [1, 2] 1 = 14 := by decide

/-- 两张表落到同一 `roundIn` 形、不同 acc（`runFKL_run` 的关闭式实例）。 -/
theorem decide_runFKL_21 :
    runFKL 3 [2, 1] 1 (roundIn 1 3 [])
      = roundIn 16 3 (PvsNP.CoeffPerRound.hzPrefixFK 3 [2, 1] 1) := by
  rw [runFKL_run]
  show roundIn (PvsNP.CoeffPerRound.accFK 3 [2, 1] 1) 3 _ = roundIn 16 3 _
  rw [decide_accFK_21]
  simp

/-- 两张表同一 `a`：交卷值 = `polyEval`（`[1,2,1]` 在 `3` 处 = 16）。 -/
theorem decide_polyEval_121 : PvsNP.EvalPolyTM.polyEval [1, 2, 1] 3 = 16 := by decide

/-- `roundIn` 的状态恒为 `0`（与左带、参数无关）。 -/
theorem roundIn_state (a n : ℕ) (L : List ΓH) :
    (roundIn a n L).state = 0 := by
  unfold PvsNP.HornerPoly.roundIn
  cases a with
  | zero => simp [PvsNP.HeadTM3.cfH]
  | succ k => rw [List.replicate_succ]; rfl

/-- 流 `hw^2 ++ [ho]` 上跑 `iterStepL` 的对账（用定理而非 decide：一拍步数大）。 -/
theorem decide_iterStepL_carry (a n c : ℕ) (S : List ΓH) :
    (iterStepL a n c (roundIn a n (List.replicate c hw ++ S))).state = 0 := by
  rw [iterStepL_block_untouched]
  exact roundIn_state (a*n+c) n _

end LeftStream
end PvsNP
