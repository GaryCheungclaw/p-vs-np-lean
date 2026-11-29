import PvsNP.TEntryD21
import PvsNP.CoeffStream

/-!
# D22：逐拍系数喂数（per-round coefficient feed）

D21 的总装 `polyEval_full_run` 里 `cycleKTM n c K a` 的 `c` 在 `K` 拍内**不变**
（落地的是 `polyEval (c^K ++ [a]) n`，见 `NOTES_D21_TOTAL.md` §4.1）。本文件把
「每拍从系数流读一个数」接进来：

* `iterStepF`：一拍复合机 —— 系数从**系数表头**取（不是外部固定参数）；
* `feed_run`：取数相位逐字（`coeffTM`，`c+1` 步，`o^c` → 左带 `hread :: hw^c`）；
* `iterStepF_run`：前提只有「流首块是 `c`」，出口 = 下一轮 `roundIn` 形；
* `runFK_run` / `runFK_polyEval`：`K` 拍，系数表 `cs` **逐拍消耗**（喂入顺序），
  出口 acc = `polyEval (cs.reverse ++ [a]) n`（顺序推导见 §3 注释）；
* `accFK_replicate`：系数表是常数表时退化成 D21 的 `accK`（口径一致）。

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`；
未改任何已有 `.lean`。

## 与 D21 §4.2 的接口（写清，不硬做）

`coeffTM` 出口左带是 `hread :: hw^c ++ W`。其中 `hw^c` 块正是 `addIn a n c L`
右带上要的那块（`hw^(a*n) ++ hx :: hw^c ++ [hz]`）。还差的是一台
「摘掉 `hread`、把 `hw^c` 挪到 `hx` 之后」的搬运/重编码机 —— 本文件不含它；
本文件在**调度层**把「读到的 `c`」接进 `iterStep a n c`（`iterStepF`），
所以语义缺口只剩那一台搬运机（`initBridge` 出口 `o/z` 流 → 本文件入口流）。
-/

namespace PvsNP
namespace CoeffPerRound

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn)

/-! ## 1. 取数相位（`coeffTM` 的逐字重述） -/

/-- 取数相的名义步数：读一块 `o^c` 要 `c+1` 步。 -/
def feedSteps (c : ℕ) : ℕ := c + 1

/-- 展开：`feedSteps c = c + 1`（定义即规格）。 -/
theorem feedSteps_eq (c : ℕ) : feedSteps c = c + 1 := rfl

/-- **`feed_run`**：取数相位逐字 —— 流首块 `o^c` 被读成左带 `hread :: hw^c`，
`c+1` 步，流余下部分一格未动。这就是「`c` 由流上读出」的物理实现。 -/
theorem feed_run (W : List ΓH) (c : ℕ) (rest : List ΓH) :
    PvsNP.CoeffStream.coeffTM.run (feedSteps c)
        (cfH 0 W (List.replicate c ho ++ hz :: rest))
      = cfH 2 (PvsNP.CoeffStream.hread :: (List.replicate c hw ++ W)) rest :=
  PvsNP.CoeffStream.coeffTM_run_steps W c rest

/-! ## 2. 一拍复合机：先取数，再跑一拍 -/

/-- **`iterStepF`**：系数表驱动的「一拍」。`cs` 是系数表（喂入顺序），
一拍用的系数是表头 `c` —— 不是外部固定参数。取数相位见 `feed_run`
（`coeffTM` 逐字入口/出口），本定义把它与 `iterStep a n c` 接起来。 -/
def iterStepF (a n : ℕ) : List ℕ → Cfg ℕ ΓH → Cfg ℕ ΓH
  | [], X => X
  | c :: _, X => PvsNP.HornerIter.iterStep a n c X

/-- 一拍复合机的名义步数 = 取数 `c+1` + 一拍 `iterStepSteps`。 -/
def iterStepFSteps (a n c : ℕ) : ℕ :=
  feedSteps c + PvsNP.HornerIter.iterStepSteps a n c

/-- 展开：`(c+1) + iterStepSteps`（定义即规格）。 -/
theorem iterStepFSteps_eq (a n c : ℕ) :
    iterStepFSteps a n c = (c + 1) + PvsNP.HornerIter.iterStepSteps a n c := rfl

/-- 取数相位就是 `iterStepF` 的第一步：`coeffTM` 把流首块读成 `hread :: hw^c`，
读到的 `c` 正是随后一拍 `iterStep a n c` 用的那个 `c`。 -/
theorem iterStepF_feed (_a _n : ℕ) (c : ℕ) (_cs : List ℕ) (W : List ΓH) (rest : List ΓH) :
    PvsNP.CoeffStream.coeffTM.run (feedSteps c)
        (cfH 0 W (List.replicate c ho ++ hz :: rest))
      = cfH 2 (PvsNP.CoeffStream.hread :: (List.replicate c hw ++ W)) rest :=
  feed_run W c rest

/-- **`iterStepF_run`**：前提只有「流首块是 `c`」（`cs = c :: cs'`）。
出口逐字 = 下一轮 `roundIn` 形。 -/
theorem iterStepF_run (a n c : ℕ) (cs : List ℕ) (L : List ΓH) :
    iterStepF a n (c :: cs) (roundIn a n L)
      = roundIn (a*n+c) n (hz :: (List.replicate (a+n+1) hz ++ L)) :=
  PvsNP.HornerIter.hornerIterStep_run a n c L

/-! ## 3. `K` 拍：系数表逐拍消耗

**顺序约定**：`cs = [c₁, c₂, …, c_K]`，第 `j` 拍用 `c_j`（先喂先用），
acc 递推 `a_{j+1} = a_j * n + c_j`，于是

`acc = a*n^K + c₁*n^{K-1} + … + c_K`

而 `polyEval` 的定义 `polyEval (c :: cs) n = polyEval cs n * n + c` 里**表头是最高次**，
故 `acc = polyEval (cs.reverse ++ [a]) n`。这与 D21 的 `accK_eq_polyEval`
（`c^K` 常数表 → `polyEval (c^K ++ [a]) n`）口径一致（`reverse (c^K) = c^K`）。
-/

/-- `K` 拍（系数表逐拍消耗）。 -/
def runFK (n : ℕ) : List ℕ → ℕ → Cfg ℕ ΓH → Cfg ℕ ΓH
  | [], _, X => X
  | c :: cs, a, X => runFK n cs (a*n+c) (PvsNP.HornerIter.iterStep a n c X)

/-- 累计 acc（逐拍系数）。 -/
def accFK (n : ℕ) : List ℕ → ℕ → ℕ
  | [], a => a
  | c :: cs, a => accFK n cs (a*n+c)

/-- 定义即一层：`accFK (c::cs) a = accFK cs (a*n+c)`。 -/
theorem accFK_cons (n c : ℕ) (cs : List ℕ) (a : ℕ) :
    accFK n (c :: cs) a = accFK n cs (a*n+c) := rfl

/-- 左带 `hz` 前缀（逐拍系数）：第一拍的层在**最里侧**（列表末尾），
所以递归是「先尾后接」—— 与 `HornerIter.hzPrefixK` 的层顺序一致。 -/
def hzPrefixFK (n : ℕ) : List ℕ → ℕ → List ΓH
  | [], _ => []
  | c :: cs, a => hzPrefixFK n cs (a*n+c) ++ (hz :: List.replicate (a+n+1) hz)

/-- 定义即分层：`hzPrefixFK (c::cs) a = hzPrefixFK cs (a*n+c) ++ [hz 层]`。 -/
theorem hzPrefixFK_cons (n c : ℕ) (cs : List ℕ) (a : ℕ) :
    hzPrefixFK n (c :: cs) a
      = hzPrefixFK n cs (a*n+c) ++ (hz :: List.replicate (a+n+1) hz) := rfl

/-- `K` 拍的名义总步数（逐拍 `(c+1) + iterStepSteps` 之和，D21 §4.3 同口径：名义式）。 -/
def iterStepsFK (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => iterStepFSteps a n c + iterStepsFK n cs (a*n+c)

/-- **`runFK_run`**：`K` 拍从 `roundIn a n L` 出发，落在
`roundIn (accFK cs a) n (hzPrefixFK cs a ++ L)` —— 前提只有入口形。 -/
theorem runFK_run (cs : List ℕ) (a n : ℕ) (L : List ΓH) :
    runFK n cs a (roundIn a n L)
      = roundIn (accFK n cs a) n (hzPrefixFK n cs a ++ L) := by
  induction cs generalizing a L with
  | nil => simp [runFK, accFK, hzPrefixFK]
  | cons c cs ih =>
    show runFK n cs (a*n+c) (PvsNP.HornerIter.iterStep a n c (roundIn a n L))
      = roundIn (accFK n (c :: cs) a) n (hzPrefixFK n (c :: cs) a ++ L)
    rw [PvsNP.HornerIter.hornerIterStep_run]
    rw [ih (a*n+c) (hz :: (List.replicate (a+n+1) hz ++ L)), hzPrefixFK_cons, accFK_cons]
    rw [List.append_assoc, List.cons_append]

/-! ## 4. 出口 acc = `polyEval`（顺序对账） -/

/-- 折叠核心：`polyEval (xs ++ [a*n+c]) n = polyEval (xs ++ [c, a]) n`
（Horner 里 `a*n+c` 与「先 `a` 后 `c`」等价）。 -/
theorem polyEval_fold_inner (n a c : ℕ) (xs : List ℕ) :
    PvsNP.EvalPolyTM.polyEval (xs ++ [a*n+c]) n
      = PvsNP.EvalPolyTM.polyEval (xs ++ [c, a]) n := by
  induction xs with
  | nil => simp [PvsNP.EvalPolyTM.polyEval]
  | cons r rs ih =>
    simp only [List.cons_append, PvsNP.EvalPolyTM.polyEval_cons]
    rw [ih]

/-- **`accFK_eq_polyEval`**：逐拍系数表的 acc 就是 `polyEval (cs.reverse ++ [a]) n`
（`cs` 按喂入顺序；表头系数进最低次）。 -/
theorem accFK_eq_polyEval (n : ℕ) (cs : List ℕ) (a : ℕ) :
    accFK n cs a = PvsNP.EvalPolyTM.polyEval (cs.reverse ++ [a]) n := by
  induction cs generalizing a with
  | nil => simp [accFK, PvsNP.EvalPolyTM.polyEval]
  | cons c cs ih =>
    show accFK n cs (a*n+c) = PvsNP.EvalPolyTM.polyEval ((c :: cs).reverse ++ [a]) n
    rw [ih (a*n+c), List.reverse_cons, List.append_assoc]
    exact polyEval_fold_inner n a c cs.reverse

/-- **`runFK_polyEval`**（交卷式）：`K` 拍跑完，出口 `roundIn` 里的 acc 块
= `polyEval (cs.reverse ++ [a]) n`，即多项式值。 -/
theorem runFK_polyEval (cs : List ℕ) (a n : ℕ) (L : List ΓH) :
    runFK n cs a (roundIn a n L)
      = roundIn (PvsNP.EvalPolyTM.polyEval (cs.reverse ++ [a]) n) n
          (hzPrefixFK n cs a ++ L) := by
  rw [runFK_run, accFK_eq_polyEval]

/-! ## 5. 口径对账：常数系数表退化成 D21 的 `accK`/`runK` -/

/-- 常数系数表 `c^K`：`accFK` 退化成 `HornerIter.accK`。 -/
theorem accFK_replicate (n c K a : ℕ) :
    accFK n (List.replicate K c) a = PvsNP.HornerIter.accK n c K a := by
  induction K generalizing a with
  | zero => simp [accFK, PvsNP.HornerIter.accK]
  | succ K ih =>
    rw [List.replicate_succ]
    show accFK n (List.replicate K c) (a*n+c)
      = PvsNP.HornerIter.accK n c K (a*n+c)
    exact ih (a*n+c)

/-- 常数系数表：`runFK` 退化成 `HornerIter.runK`（逐拍全同）。 -/
theorem runFK_replicate (n c K a : ℕ) (L : List ΓH) :
    runFK n (List.replicate K c) a (roundIn a n L)
      = PvsNP.HornerIter.runK n c K a (roundIn a n L) := by
  induction K generalizing a L with
  | zero => simp [runFK, PvsNP.HornerIter.runK]
  | succ K ih =>
    rw [List.replicate_succ]
    show runFK n (List.replicate K c) (a*n+c)
        (PvsNP.HornerIter.iterStep a n c (roundIn a n L))
      = PvsNP.HornerIter.runK n c K (a*n+c)
        (PvsNP.HornerIter.iterStep a n c (roundIn a n L))
    rw [PvsNP.HornerIter.hornerIterStep_run]
    exact ih (a*n+c) (hz :: (List.replicate (a+n+1) hz ++ L))

/-! ## 6. `decide` 小例（两张不同系数表） -/

/-- 表 `[1,0]`、`n=2`、`a=1`：`1 → 3 → 6`。 -/
example : accFK 2 [1, 0] 1 = 6 := by decide

/-- 表 `[0,1]`（同一 `a`、`n`，系数换了顺序）：`1 → 2 → 5`。 -/
example : accFK 2 [0, 1] 1 = 5 := by decide

/-- 与 `polyEval` 对账：`polyEval ([1,0,1]) 2 = 5`（= `accFK 2 [0,1] 1` 的 `reverse`）。 -/
example : PvsNP.EvalPolyTM.polyEval ([1, 0, 1]) 2 = 5 := by decide

/-- `iterStepF` 的定义即调度：系数取表头 `3`，与 `iterStep 1 2 3` 逐字相同。 -/
example : iterStepF 1 2 [3, 4] (roundIn 1 2 [])
    = PvsNP.HornerIter.iterStep 1 2 3 (roundIn 1 2 []) := rfl

/-- 步数账：`(c+1) + iterStepSteps`。 -/
example (a n c : ℕ) :
    iterStepFSteps a n c
      = (c + 1) + PvsNP.HornerIter.iterStepSteps a n c := rfl

end CoeffPerRound
end PvsNP
