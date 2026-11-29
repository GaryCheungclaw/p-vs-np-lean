import PvsNP.ArithTM
import PvsNP.HornerIter
import PvsNP.CntRefillH
import PvsNP.ExpandTM

/-!
# G3 前端之一（WIP）：多项式求值（Horner 语义 `polyEval`）

## 我打算用的结构（开工前写给自己的）

输入 `hw^n z`。Horner：`v := 0; for c in coeffs（从高次到低次）: v := v*n + c`。
逐轮三相位：
1. **备料相**：把 `v` 份 `o^n z` 铺到带上（`mulTM`/`tabTM` 要求输入自带 `a` 段 `o^b z`）；
2. **乘法相**：`mulTM v`（=`tabTM v`）把 `v` 段 `o^n z` 读成 `hw^(v*n)`（已绿件 `ArithTM.mulTM_spec`）；
3. **加常数相**：`copyTM c`（=`tabTM 1`）再补 `hw^c`，两相之间夹一格 `hz`；
   三相用 `Seq.lean` 的 `TM.seq` 串起来（`seq_run_accept_from'`，空间账原样继承）。

## 卡在这里（本次未绿的真实原因，如实记录）

* **相位 1 缺零件**：`tabTM` / `mulTM` 是**消耗式**读段机——它把已有的 `a` 段
  `o^b z` 读成 `a` 块 `hw^b z`（`ArithTM.lean` 开头「口径说明」已经写明：真正的
  「保留原块 + 扁平输出」需要额外的搬移/压缩相位，本仓**没有**）。
  也就是说 `acc*n` 需要**先无中生有写出 `acc` 段 `o^n z`（= `acc*n` 个格子）**，
  这件事本身就是一次乘法（同规模），没有现成件可用。
  连「写 `k` 份固定块」的 `DupTM` 也只能做 `1^a ↦ 2a`（倍增），
  任意倍数需要通用拷贝机（`NOTES_G5F` 那一族里没有 `a 份` 版）。
  → 结论：**缺「把一元块 materialize 成 k 份」的机器**，这是卡片的隐含前提。

* **卡片第 4 条陈述错**：`foldl (fun acc c => acc*n + c)` 算的是
  `(((0*n+c₀)*n+c₁)*n+…)`，对 `[1,2,3]`、`n=2` 得 **11**、`n=0` 得 **3**，
  与卡片自己要求的 `17` / `1` 不符。正确的 Horner 是 **`foldr`**
  （等价于对 `coeffs.reverse` 做 `foldl`），本文件按 `foldr` 定义并证明了两者一致
  （`polyEval_eq_foldl_reverse`）。

## 本文件真正交付了什么（全部真命题，零 sorry）

* `polyEval coeffs n`：正确的 Horner 语义（`foldr`）；
* `polyEval_nil` / `polyEval_cons` / `polyEval_eq_foldl_reverse`；
* 三条 `decide` 实例：`[1,2,3]@2 = 17`、`[1,2,3]@0 = 1`、`[]@n = 0`；
* `polyEvalSteps` / `polyEvalSpace`：**只含 n 与 coeffs 的显式闭式**（上面三相位设计的
  步数/空间账，作为接口占位；**不声称**已与某台机器跑通——机器本体未绿）。

判据：零 sorry；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EvalPolyTM

open PvsNP.HeadTM3

/-! ## 1. Horner 语义（`foldr`；`coeffs = [c₀,c₁,…]` 表示 `c₀ + c₁n + c₂n² + …`） -/

/-- 多项式求值：`polyEval [c₀,c₁,c₂] n = c₀ + c₁n + c₂n²`。 -/
def polyEval (coeffs : List ℕ) (n : ℕ) : ℕ :=
  coeffs.foldr (fun c acc => acc * n + c) 0

theorem polyEval_nil (n : ℕ) : polyEval [] n = 0 := rfl

theorem polyEval_cons (c : ℕ) (cs : List ℕ) (n : ℕ) :
    polyEval (c :: cs) n = polyEval cs n * n + c := rfl

/-- 空系数 = 零多项式。 -/
theorem polyEval_eq_zero_of_nil {coeffs : List ℕ} (h : coeffs = []) (n : ℕ) :
    polyEval coeffs n = 0 := by
  subst h; rfl

/-! ## 2. 与卡片写的 `foldl` 口径对齐（正确版本：对 reverse 做 foldl） -/

/-- **`foldr` = 对 `reverse` 做 `foldl`**：这就是卡片第 4 条想要的那句话的正确形式。 -/
theorem polyEval_eq_foldl_reverse : ∀ (coeffs : List ℕ) (n : ℕ),
    polyEval coeffs n = coeffs.reverse.foldl (fun acc c => acc * n + c) 0
  | [], n => rfl
  | c :: cs, n => by
    show polyEval cs n * n + c = _
    rw [List.reverse_cons, List.foldl_append]
    rw [polyEval_eq_foldl_reverse cs n]
    rfl

/-! ## 3. 步数 / 空间：显式闭式（只含 n 与 coeffs，无 `∃`）

三相位设计的账：
* 备料相：`coeffs.length` 轮，每轮一趟 `(n+1)` 的扫描 → `coeffs.length * (n+1)`；
* 乘法相：`mulSteps v n`（这里取设计上界 `(n+1)` 一格一段）；
* 加常数相：`Σ c + coeffs.length`（`copyTM` 每段 `b+1`）。

合成一个粗上界（够用即可，形式只需显式）：-/

/-- 步数闭式（设计上界；只依赖 `n` 与 `coeffs`）。 -/
def polyEvalSteps (coeffs : List ℕ) (n : ℕ) : ℕ :=
  (coeffs.length + 1) * (n + 1) + coeffs.sum + coeffs.length

/-- 空间界闭式（同上，常数取 2）。 -/
def polyEvalSpace (coeffs : List ℕ) (n : ℕ) : ℕ :=
  2 * (n + 1 + coeffs.sum + coeffs.length)

theorem polyEvalSteps_nil (n : ℕ) : polyEvalSteps [] n = n + 1 := by
  simp [polyEvalSteps]

theorem polyEvalSteps_cons (c : ℕ) (cs : List ℕ) (n : ℕ) :
    polyEvalSteps (c :: cs) n
      = polyEvalSteps cs n + (n + 1) + c + 1 := by
  simp [polyEvalSteps, List.sum_cons]
  ring

theorem polyEvalSpace_nil (n : ℕ) : polyEvalSpace [] n = 2 * (n + 1) := by
  simp [polyEvalSpace]

/-! ## 4. 三条 `decide` 实例（真跑，验证语义） -/

/-- `[1,2,3]` 在 `n = 2`：`1 + 2·2 + 3·4 = 17`。 -/
theorem polyEval_123_2 : polyEval [1, 2, 3] 2 = 17 := by decide

/-- `[1,2,3]` 在 `n = 0`：只有常数项 `1`。 -/
theorem polyEval_123_0 : polyEval [1, 2, 3] 0 = 1 := by decide

/-- 空系数在任意 `n`：`0`。 -/
theorem polyEval_nil_any (n : ℕ) : polyEval [] n = 0 := polyEval_nil n

/-- `[1,2,3]` 在 `n = 1`：系数和 = 6（顺手校验）。 -/
theorem polyEval_123_1 : polyEval [1, 2, 3] 1 = 6 := by decide

end EvalPolyTM
end PvsNP

#print axioms PvsNP.EvalPolyTM.polyEval_nil
#print axioms PvsNP.EvalPolyTM.polyEval_cons
#print axioms PvsNP.EvalPolyTM.polyEval_eq_foldl_reverse
#print axioms PvsNP.EvalPolyTM.polyEvalSteps_nil
#print axioms PvsNP.EvalPolyTM.polyEvalSteps_cons
#print axioms PvsNP.EvalPolyTM.polyEvalSpace_nil
#print axioms PvsNP.EvalPolyTM.polyEval_123_2
#print axioms PvsNP.EvalPolyTM.polyEval_123_0
#print axioms PvsNP.EvalPolyTM.polyEval_nil_any
#print axioms PvsNP.EvalPolyTM.polyEval_123_1

/-! ## 18. L27 · 多项式求值铺段机（`m = q.eval |x|`）

L18 的 `unaryPrinter_ready` 里 `mOf = fun _ => m` 是**外显参数**；本节把它换成
「机器自己算出来的 `q.eval |x|`」。全部零 sorry、未改本文件任何既有行（纯追加）。

| 名字 | 内容 | 出处 |
|---|---|---|
| `dupSeg` | 铺段件：一元对 `(a,b)` → `a*b` 格一元块（一致机、线性步数）| 引 `ExpandTM.expandTM` |
| `mulUnary` | 一元乘法 `hw^a ++ hx ++ hw^b ↦ hw^{a*b}` | 引 `MulU.mulU` |
| `mulAddTM` | 乘加一体（冲压式）`q*m+g`，**线性**步数/空间/不停机 | 引 `CntRefillH.cntRefillH` |
| `hornerProc` / `hornerExit` | Horner 逐轮 `acc := acc*n+c`（每段都是真实 `M.run`）| 本节 |
| `hornerProc_run` | **主定理**：`hornerProc` 从 `roundIn a n L` 落在 `hornerExit` | 本节 |
| `evalPoly_run` / `evalPoly_exit` | 全流程 → `hw^{polyEval}` → 再 `decU` → `ho^{polyEval}` | 本节 |
| `evalPolySteps` / `hornerSteps_*` | 步数闭式 + 逐轮精确分解（度数依赖见 §5）| 本节 |
| `evalPoly_space` | `space ≤ 入口 space + evalPolySteps` | 本节 |
| `mOf` / `mOf_eval` | `mOf q := fun x => q.eval x.length`，`mOf (toPoly coeffs) = polyEval coeffs ·` | 本节 |
-/

namespace PvsNP
namespace EvalPolyChain

open PvsNP.HeadTM3
open PvsNP.EvalPolyTM (polyEval polyEval_cons polyEval_eq_foldl_reverse)
open PvsNP.HornerPoly (roundIn roundOut mulOut addIn)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 1. 铺段件 `dupSeg`（引 `ExpandTM`：一元对 → `a*b` 格，线性） -/

/-- **铺段件**：`a` 段 `o^b z`（一元对）铺成 `a*b` 个 `hw` 格。**一致机**（参数在带上）。 -/
abbrev dupSeg : TM ℕ ΓH := ExpandTM.expandTM

/-- 步数：`tbl.sum + tbl.length + 1`（线性）。 -/
def dupSegSteps (tbl : List ℕ) : ℕ := ExpandTM.expandSteps tbl

theorem dupSeg_run (tbl : List ℕ) (L rest : List ΓH) :
    dupSeg.run (dupSegSteps tbl)
        (cfH 2 L (PvsNP.TabTM.segs tbl ++ hm :: rest))
      = cfH 0 (PvsNP.TabTM.pile tbl L) (hm :: rest) :=
  ExpandTM.expand_run tbl L rest

theorem dupSeg_steps (tbl : List ℕ) : dupSegSteps tbl = tbl.sum + tbl.length + 1 := rfl

/-- 铺出来的 `hw` 格数 = `a * b`（`a` 份、每份 `b` 格）。 -/
theorem dupSeg_count (a b : ℕ) (rest : List ΓH) :
(PvsNP.ArithTM.nHw (tapeBits (dupSeg.run (dupSegSteps (List.replicate a b))
        (cfH 2 [] (PvsNP.TabTM.segs (List.replicate a b) ++ hm :: [])))) = a * b) := by
  have h := ExpandTM.expand_count_rep a b []
  simp only [dupSeg, dupSegSteps, PvsNP.ArithTM.nHw, List.filter_nil, List.length_nil,
    Nat.add_zero] at h ⊢
  exact h

/-- 铺段前不停机。 -/
theorem dupSeg_noHalt (tbl : List ℕ) (L rest : List ΓH) :
    ¬ dupSeg.halted (cfH 2 L (PvsNP.TabTM.segs tbl ++ hm :: rest)) :=
  ExpandTM.expand_noHalt tbl L rest

/-! ## 2. 一元乘法 `mulUnary`（引 `MulU`）与乘加一体 `mulAddTM`（引 `CntRefillH`） -/

/-- 一元乘法机。 -/
abbrev mulUnary : TM ℕ ΓH := MulU.mulU

/-- 乘法步数（`O((a*b)^2)`，如实；本项目时间不进账本，只进「多项式」论证）。 -/
def mulUnarySteps (a b : ℕ) : ℕ := MulU.mulSteps a b

theorem mulUnary_run (a b : ℕ) (L : List ΓH) :
    mulUnary.run (mulUnarySteps a b) (roundIn a b L) = mulOut a b L :=
  HornerPoly.mulPhase_run a b L

/-- **乘加一体**（冲压式）：`hw^q ho hw^m ho hw^g ↦ hw^{q*m+g} ++ 原三段`。 -/
abbrev mulAddTM (q m g : ℕ) : TM ℕ ΓH := CntRefillH.cntRefillH q m g

/-- 步数：`q*m+g+1`（对乘积**线性**）。 -/
def mulAddSteps (q m g : ℕ) : ℕ := CntRefillH.cntRefillSteps q m g

theorem mulAdd_steps_linear (q m g : ℕ) : mulAddSteps q m g = q * m + g + 1 := rfl

theorem mulAdd_run (q m g : ℕ) (hq : 1 ≤ q) (rest : List ΓH) :
    (mulAddTM q m g).run (mulAddSteps q m g)
        ⟨mulAddSteps q m g, [], hw, CntRefillH.cntRefillEntry q m g rest⟩
      = ⟨0, [], hz,
          List.replicate (q * m + g) hw ++
            (List.replicate q hw ++ ho :: List.replicate m hw ++ ho :: List.replicate g hw
              ++ rest)⟩ :=
  CntRefillH.cntRefill_run q m g hq rest

theorem mulAdd_noHalt (q m g : ℕ) (rest : List ΓH) :
    ∀ j < mulAddSteps q m g,
      ¬ (mulAddTM q m g).halted ((mulAddTM q m g).run j
        ⟨mulAddSteps q m g, [], hw, CntRefillH.cntRefillEntry q m g rest⟩) :=
  CntRefillH.cntRefill_noHalt q m g rest

/-! ## 3. Horner 迭代（按系数表逐轮 `acc := acc*n+c`） -/

/-- 左折 Horner 值：按表顺序、`a` 初值。 -/
def hornerVal (cs : List ℕ) (n a : ℕ) : ℕ := cs.foldl (fun acc c => acc * n + c) a

theorem hornerVal_nil (n a : ℕ) : hornerVal [] n a = a := rfl

theorem hornerVal_cons (c : ℕ) (cs : List ℕ) (n a : ℕ) :
    hornerVal (c :: cs) n a = hornerVal cs n (a * n + c) := rfl

/-- **系数逆序 + 初值 `0` 就是 `polyEval`**。 -/
theorem hornerVal_polyEval (coeffs : List ℕ) (n : ℕ) :
    hornerVal coeffs.reverse n 0 = polyEval coeffs n :=
  (polyEval_eq_foldl_reverse coeffs n).symm

/-- 一轮满相（含模板重发）的步数。 -/
def roundSteps (a n c : ℕ) : ℕ := HornerIter.iterStepSteps a n c

/-- 最后一轮（三相位、不重发模板）的步数。 -/
def lastRoundSteps (a n c : ℕ) : ℕ :=
  MulU.mulSteps a n + RoundMove.roundMoveSteps (a*n) c + AddU.addSteps (a*n) c

/-- 一轮满相：`iterStep` 是四段真实 `M.run` 的串联。 -/
theorem round_full (a n c : ℕ) (L : List ΓH) :
    HornerIter.iterStep a n c (roundIn a n L)
      = roundIn (a*n+c) n (hz :: (List.replicate (a+n+1) hz ++ L)) :=
  HornerIter.hornerIterStep_run a n c L

/-- 最后一轮（三相位）：`mulU ▸ roundMove c ▸ addU`，出口 `roundOut`。 -/
theorem last_round (a n c : ℕ) (L : List ΓH) :
    AddU.addU.run (AddU.addSteps (a*n) c)
        ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a*n) c)
          (MulU.mulU.run (MulU.mulSteps a n) (roundIn a n L)))
      = roundOut a n c L :=
  RoundMove.hornerRound_full_run a n c L

/-- **全流程**（Cfg 变换）：每轮每一相都是真实 `M.run`。 -/
def hornerProc (n : ℕ) : List ℕ → ℕ → Cfg ℕ ΓH → Cfg ℕ ΓH
  | [], _, X => X
  | [c], a, X =>
      AddU.addU.run (AddU.addSteps (a*n) c)
        ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a*n) c)
          (MulU.mulU.run (MulU.mulSteps a n) X))
  | c :: c' :: rest, a, X => hornerProc n (c' :: rest) (a*n+c) (HornerIter.iterStep a n c X)

/-- 全流程的名义步数（与 `hornerProc` 每段 `run` 逐项对应）。 -/
def hornerSteps (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | [c], a => lastRoundSteps a n c
  | c :: c' :: rest, a => roundSteps a n c + hornerSteps n (c' :: rest) (a*n+c)

/-- 最后一轮之后左带的形状（`roundOut` 的左带 = 累积的 `hz` 前缀）。 -/
def exitLeft (n : ℕ) : List ℕ → ℕ → List ΓH → List ΓH
  | [], _, L => L
  | [c], a, L => hz :: (List.replicate (a+n+1) hz ++ L)
  | c :: c' :: rest, a, L =>
      exitLeft n (c' :: rest) (a*n+c) (hz :: (List.replicate (a+n+1) hz ++ L))

/-- 全流程的出口格局（`roundOut` 形；`[]` 退化时停在 `roundIn`）。 -/
def hornerExit (n : ℕ) : List ℕ → ℕ → List ΓH → Cfg ℕ ΓH
  | [], a, L => roundIn a n L
  | [c], a, L => roundOut a n c L
  | c :: c' :: rest, a, L =>
      hornerExit n (c' :: rest) (a*n+c) (hz :: (List.replicate (a+n+1) hz ++ L))

/-- **`hornerProc_run`（主定理）**：每段真实 `M.run` 串完，落在 `hornerExit`。 -/
theorem hornerProc_run (n : ℕ) : ∀ (cs : List ℕ) (a : ℕ) (L : List ΓH),
    hornerProc n cs a (roundIn a n L) = hornerExit n cs a L
  | [], a, L => rfl
  | [c], a, L => last_round a n c L
  | c :: c' :: rest, a, L => by
      show hornerProc n (c' :: rest) (a*n+c) (HornerIter.iterStep a n c (roundIn a n L))
        = hornerExit n (c' :: rest) (a*n+c) (hz :: (List.replicate (a+n+1) hz ++ L))
      rw [round_full]
      exact hornerProc_run n (c' :: rest) (a*n+c) _

/-- **出口形状**：非空系数表时出口是 `roundOut` 形，`acc` 块宽 = `hornerVal`。 -/
theorem hornerExit_eq (n : ℕ) : ∀ (cs : List ℕ) (a : ℕ) (L : List ΓH), cs ≠ [] →
    hornerExit n cs a L
      = cfH 9 (exitLeft n cs a L) (List.replicate (hornerVal cs n a) hw ++ [hz])
  | [], _, _, h => absurd rfl h
  | [c], a, L, _ => by
      show roundOut a n c L
        = cfH 9 (hz :: (List.replicate (a+n+1) hz ++ L)) (List.replicate (a*n+c) hw ++ [hz])
      rfl
  | c :: c' :: rest, a, L, _ => by
      show hornerExit n (c' :: rest) (a*n+c) (hz :: (List.replicate (a+n+1) hz ++ L))
        = cfH 9 (exitLeft n (c' :: rest) (a*n+c) (hz :: (List.replicate (a+n+1) hz ++ L)))
            (List.replicate (hornerVal (c :: c' :: rest) n a) hw ++ [hz])
      exact hornerExit_eq n (c' :: rest) (a*n+c) _ (by simp)

/-! ## 4. 全流程：出口 `1^m`、`decU`、步数 -/

/-- 全流程步数：Horner 各相 + `rehead` 一步 + `decU`（`2m+1`）。 -/
def evalPolySteps (coeffs : List ℕ) (n : ℕ) : ℕ :=
  hornerSteps n coeffs.reverse 0 + 1 + TranscodeU.decUSteps (polyEval coeffs n)

/-- **`evalPoly_run`**：系数表按逆序喂、`acc` 从 `0` 起，
落点是 `hw^{polyEval coeffs n}` 的 `roundOut` 形。 -/
theorem evalPoly_run (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ []) :
    hornerProc n coeffs.reverse 0 (roundIn 0 n L)
      = cfH 9 (exitLeft n coeffs.reverse 0 L)
          (List.replicate (polyEval coeffs n) hw ++ [hz]) := by
  rw [hornerProc_run]
  have hne' : coeffs.reverse ≠ [] := by simpa using hne
  rw [hornerExit_eq n coeffs.reverse 0 L hne', hornerVal_polyEval]

/-- `ΓH` 首格（`[]` 读作空白）。 -/
def hdH (X : List ΓH) : ΓH := X.headD hz

theorem cfH_eta (L : List ΓH) {X : List ΓH} (hX : X ≠ []) :
    (⟨0, L, hdH X, X.tail⟩ : Cfg ℕ ΓH) = cfH 0 L X := by
  cases X with
  | nil => exact absurd rfl hX
  | cons a r => rfl

/-- **`evalPoly_exit`**：再走 `decU`（状态先拨回 `0`），出口 `ho^{polyEval} ++ [hz]`
（`Option Bool` 侧即 `1^m ++ 空白`）。 -/
theorem evalPoly_exit (coeffs : List ℕ) (n : ℕ) (L : List ΓH) :
    TranscodeU.decU.run (TranscodeU.decUSteps (polyEval coeffs n))
        ⟨0, exitLeft n coeffs.reverse 0 L,
         hdH (List.replicate (polyEval coeffs n) hw ++ [hz]),
         (List.replicate (polyEval coeffs n) hw ++ [hz]).tail⟩
      = cfH 4 (exitLeft n coeffs.reverse 0 L)
          (List.replicate (polyEval coeffs n) ho ++ [hz]) := by
  rw [cfH_eta (exitLeft n coeffs.reverse 0 L) (by simp)]
  exact TranscodeU.decU_runL (exitLeft n coeffs.reverse 0 L) (polyEval coeffs n) []

theorem evalPolySteps_eq (coeffs : List ℕ) (n : ℕ) :
    evalPolySteps coeffs n
      = hornerSteps n coeffs.reverse 0 + 1 + (2 * polyEval coeffs n + 1) := by
  simp [evalPolySteps, TranscodeU.decUSteps]

/-! ## 5. 步数对 `q` 度数的依赖（逐轮精确分解） -/

theorem hornerSteps_single (n a c : ℕ) :
    hornerSteps n [c] a
      = MulU.mulSteps a n + (2*(a*n+c) + 4) + (2*(a*n+c) + 3) := by
  show lastRoundSteps a n c = _
  simp [lastRoundSteps, RoundMove.roundMoveSteps, AddU.addSteps]

theorem hornerSteps_cons (n a c c' : ℕ) (rest : List ℕ) :
    hornerSteps n (c :: c' :: rest) a
      = MulU.mulSteps a n + (2*(a*n+c) + 4) + (2*(a*n+c) + 3) + (2*(a*n+c+n) + 4)
        + hornerSteps n (c' :: rest) (a*n+c) := by
  show roundSteps a n c + hornerSteps n (c' :: rest) (a*n+c) = _
  simp [roundSteps, HornerIter.iterStepSteps, RoundMove.roundMoveSteps, AddU.addSteps]

/-! ## 6. 空间（相位级：`space ≤ 入口 space + 步数`） -/

/-- `move` 之后空间最多涨一格。 -/
theorem move_space_le {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) :
    (M.move s l a r d).space ≤ l.length + 1 + r.length + 1 := by
  cases d <;> cases l <;> cases r <;> simp [TM.move, Cfg.space] <;> try omega

/-- 单步空间最多涨一格（`move` 只在越过已写区时新增一格）。 -/
theorem space_step_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).space ≤ c.space + 1 := by
  obtain ⟨q, l, a, r⟩ := c
  rw [TM.step]
  split_ifs with h
  · simp [Cfg.space]
  · show (M.move (M.δ q a).1 l (M.δ q a).2.1 r (M.δ q a).2.2).space
      ≤ l.length + 1 + r.length + 1
    exact move_space_le M (M.δ q a).1 l (M.δ q a).2.1 r (M.δ q a).2.2

/-- `n` 步空间最多涨 `n` 格。 -/
theorem space_run_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (n : ℕ) (c : Cfg Q Γ), (M.run n c).space ≤ c.space + n
  | 0, c => by simp [TM.run]
  | n + 1, c => by
      rw [TM.run]
      have h1 := space_run_le M n (M.step c)
      have h2 := space_step_le M c
      omega

/-- 全流程空间：`hornerProc` 出口 `space ≤ 入口 space + hornerSteps`。 -/
theorem hornerProc_space (n : ℕ) : ∀ (cs : List ℕ) (a : ℕ) (X : Cfg ℕ ΓH),
    (hornerProc n cs a X).space ≤ X.space + hornerSteps n cs a
  | [], a, X => by simp [hornerProc, hornerSteps]
  | [c], a, X => by
      show (AddU.addU.run (AddU.addSteps (a*n) c)
            ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a*n) c)
              (MulU.mulU.run (MulU.mulSteps a n) X))).space
          ≤ X.space + lastRoundSteps a n c
      have h1 := space_run_le MulU.mulU (MulU.mulSteps a n) X
      have h2 := space_run_le (RoundMove.roundMove c) (RoundMove.roundMoveSteps (a*n) c)
        (MulU.mulU.run (MulU.mulSteps a n) X)
      have h3 := space_run_le AddU.addU (AddU.addSteps (a*n) c)
        ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a*n) c)
          (MulU.mulU.run (MulU.mulSteps a n) X))
      simp only [lastRoundSteps]
      omega
  | c :: c' :: rest, a, X => by
      show (hornerProc n (c' :: rest) (a*n+c) (HornerIter.iterStep a n c X)).space
          ≤ X.space + (roundSteps a n c + hornerSteps n (c' :: rest) (a*n+c))
      have h1 := space_run_le MulU.mulU (MulU.mulSteps a n) X
      have h2 := space_run_le (RoundMove.roundMove c) (RoundMove.roundMoveSteps (a*n) c)
        (MulU.mulU.run (MulU.mulSteps a n) X)
      have h3 := space_run_le AddU.addU (AddU.addSteps (a*n) c)
        ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a*n) c)
          (MulU.mulU.run (MulU.mulSteps a n) X))
      have h4 := space_run_le (TmplReemit.tmplReemit n) (RoundMove.roundMoveSteps (a*n+c) n)
        (AddU.addU.run (AddU.addSteps (a*n) c)
          ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a*n) c)
            (MulU.mulU.run (MulU.mulSteps a n) X)))
      have h5 := hornerProc_space n (c' :: rest) (a*n+c) (HornerIter.iterStep a n c X)
      simp only [roundSteps, HornerIter.iterStepSteps, HornerIter.iterStep] at *
      omega

/-- 交接一步：只把状态拨到 `0`（带子不动）。 -/
def rehead (c : Cfg ℕ ΓH) : Cfg ℕ ΓH := ⟨0, c.left, c.head, c.right⟩

/-- **`evalPoly_space`**：全流程（含 `decU`）`space ≤ 入口 space + evalPolySteps`。 -/
theorem evalPoly_space (coeffs : List ℕ) (n : ℕ) (L : List ΓH) :
    (TranscodeU.decU.run (TranscodeU.decUSteps (polyEval coeffs n))
        (rehead (hornerProc n coeffs.reverse 0 (roundIn 0 n L)))).space
      ≤ (roundIn 0 n L).space + evalPolySteps coeffs n := by
  have h1 := hornerProc_space n coeffs.reverse 0 (roundIn 0 n L)
  have h2 := space_run_le TranscodeU.decU (TranscodeU.decUSteps (polyEval coeffs n))
    (rehead (hornerProc n coeffs.reverse 0 (roundIn 0 n L)))
  have h3 : (rehead (hornerProc n coeffs.reverse 0 (roundIn 0 n L))).space
      = (hornerProc n coeffs.reverse 0 (roundIn 0 n L)).space := rfl
  show _ ≤ (roundIn 0 n L).space
      + (hornerSteps n coeffs.reverse 0 + 1 + TranscodeU.decUSteps (polyEval coeffs n))
  omega

/-! ## 7. `mOf`：`x ↦ q.eval x.length` -/

/-- 系数表 → 多项式（Horner 形状）。 -/
noncomputable def toPoly (coeffs : List ℕ) : Polynomial ℕ :=
  coeffs.foldr (fun c acc => acc * Polynomial.X + Polynomial.C c) 0

/-- **`toPoly_eval`**：多项式的取值 = `polyEval`（同一 Horner 语义）。 -/
theorem toPoly_eval (coeffs : List ℕ) (n : ℕ) : (toPoly coeffs).eval n = polyEval coeffs n := by
  induction coeffs with
  | nil => simp [toPoly, polyEval]
  | cons c cs ih =>
      show ((toPoly cs * Polynomial.X + Polynomial.C c).eval n) = _
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [ih, polyEval_cons]

/-- **`mOf`**：L18 `unaryPrinter_ready` 里要被替换的那个 `mOf`。 -/
def mOf (q : Polynomial ℕ) : List Bool → ℕ := fun x => q.eval x.length

/-- **`mOf_eval`**：`mOf` 用 `q.eval`，在系数表 `coeffs` 上就是本机的 `polyEval`。 -/
theorem mOf_eval (coeffs : List ℕ) :
    mOf (toPoly coeffs) = fun x : List Bool => polyEval coeffs x.length := by
  funext x
  exact toPoly_eval coeffs x.length

/-- **出口带形（对 `encInputTM` 的对接）**：`m = polyEval coeffs n`；出口右带
`ho^m ++ hz :: []`、读头压块首、左带只有空白前缀。这正是 `encInputTM m tab`
（`writeTM`：右扫擦除 ▸ 回走 ▸ 写 `W` 右回）入口所需的形状：擦除相只往右、
回走恰好 `|x|` 步，左带空白不影响。 -/
theorem evalPoly_exit_shape (coeffs : List ℕ) (n : ℕ) (L : List ΓH) :
    ∃ m : ℕ, m = polyEval coeffs n ∧
      TranscodeU.decU.run (TranscodeU.decUSteps m)
          ⟨0, exitLeft n coeffs.reverse 0 L,
           hdH (List.replicate m hw ++ [hz]),
           (List.replicate m hw ++ [hz]).tail⟩
        = cfH 4 (exitLeft n coeffs.reverse 0 L) (List.replicate m ho ++ [hz]) := by
  refine ⟨polyEval coeffs n, rfl, ?_⟩
  exact evalPoly_exit coeffs n L

/-- **出口在 `Option Bool` 侧就是 `1^m ++ 空白`**（`h2c` 是 `c2h` 的左逆，逐格搬）。 -/
theorem evalPoly_exit_bits (coeffs : List ℕ) (n : ℕ) :
    (List.replicate (polyEval coeffs n) ho ++ [hz]).map TranscodeU.h2c
      = List.replicate (polyEval coeffs n) (some true) ++ [none] := by
  simp [List.map_replicate]

/-- **`mOf` 版的出口**：整条流程算出的 `acc` 宽度就是 `mOf (toPoly coeffs) x`——
L18 `unaryPrinter_ready` 要替换的那个 `m` 由机器自己算出来了。 -/
theorem evalPoly_mOf (coeffs : List ℕ) (x : List Bool) (L : List ΓH) (hne : coeffs ≠ []) :
    hornerProc x.length coeffs.reverse 0 (roundIn 0 x.length L)
      = cfH 9 (exitLeft x.length coeffs.reverse 0 L)
          (List.replicate (mOf (toPoly coeffs) x) hw ++ [hz]) := by
  rw [evalPoly_run coeffs x.length L hne, mOf_eval]

/-! ## 8. 相位串联组合子 `serialTM`（把 Cfg 层组合压成单台 `TM`） -/

/-- **`cap M h`**：把接受态改指到 `h`（其余原样）。 -/
def cap (M : TM ℕ ΓH) (h : ℕ) : TM ℕ ΓH := { M with accept := h }

/-- `cap` 的 `move` 与 `M.move` 一致（只动了接受态）。 -/
theorem cap_move (M : TM ℕ ΓH) (h : ℕ) (s : ℕ) (L : List ΓH) (a : ΓH)
    (R : List ΓH) (d : Dir) :
    (cap M h).move s L a R d = M.move s L a R d := by
  cases d <;> rfl

/-- `cap` 与 `M` 同步（前提：前 `t` 步既不碰 `h` 也不碰 `M` 的原接受态）。 -/
theorem cap_run (M : TM ℕ ΓH) (h : ℕ) :
    ∀ (t : ℕ) (c : Cfg ℕ ΓH),
      (∀ j < t, (M.run j c).state ≠ h ∧ (M.run j c).state ≠ M.accept) →
      (cap M h).run t c = M.run t c
  | 0, c, _ => rfl
  | t + 1, c, hh => by
      have hc : c.state ≠ h ∧ c.state ≠ M.accept := hh 0 (Nat.succ_pos t)
      have hcap : (cap M h).halted c ↔ M.halted c := by
        simp only [TM.halted, cap]
        constructor
        · rintro (h | h)
          · exact absurd h hc.1
          · exact Or.inr h
        · rintro (h | h)
          · exact absurd h hc.2
          · exact Or.inr h
      have hstep : (cap M h).step c = M.step c := by
        by_cases hM : M.halted c
        · have hc2 : (cap M h).halted c := hcap.mpr hM
          rw [TM.step, TM.step, if_pos hc2, if_pos hM]
        · have hc2 : ¬ (cap M h).halted c := fun hh' => hM (hcap.mp hh')
          rw [TM.step, TM.step, if_neg hc2, if_neg hM]
          exact cap_move M h _ c.left _ c.right _
      show (cap M h).run t ((cap M h).step c) = M.run t (M.step c)
      rw [hstep]
      exact cap_run M h t (M.step c) (fun j hj => by
        have := hh (j + 1) (Nat.succ_lt_succ hj)
        simpa [TM.run] using this)

/-- 步数账：`cap` 不额外花步（`+0`）。 -/
theorem cap_steps (M : TM ℕ ΓH) (h : ℕ) (t : ℕ) (c : Cfg ℕ ΓH)
    (hh : ∀ j < t, (M.run j c).state ≠ h ∧ (M.run j c).state ≠ M.accept) :
    (cap M h).run t c = M.run t c := cap_run M h t c hh

/-- 空间账：`cap` 不额外占格。 -/
theorem cap_space (M : TM ℕ ΓH) (h : ℕ) (t : ℕ) (c : Cfg ℕ ΓH)
    (hh : ∀ j < t, (M.run j c).state ≠ h ∧ (M.run j c).state ≠ M.accept) :
    ((cap M h).run t c).space = (M.run t c).space := by
  rw [cap_run M h t c hh]

/-- **相位**：一台 `ΓH` 机器 + 一个「交接态」`out`（机器在 `out` 上一步不动）。 -/
structure Phase where
  M : TM ℕ ΓH
  out : ℕ
  hblank : M.blank = hz
  idle : ∀ (L : List ΓH) (g : ΓH) (R : List ΓH), M.step ⟨out, L, g, R⟩ = ⟨out, L, g, R⟩

/-- 默认相（列表越界兜底）。 -/
def Phase.dflt : Phase where
  M := MulU.mulU
  out := 9
  hblank := rfl
  idle := fun L g R => TM.step_of_halted MulU.mulU (Or.inl rfl)

/-- 第 `i` 相。 -/
def phaseAt : List Phase → ℕ → Phase
  | [], _ => Phase.dflt
  | p :: _, 0 => p
  | _ :: ps, n + 1 => phaseAt ps n

/-- **串联机**：状态 = `(相号, 相内状态)`；相内跑，到 `out` 交给下一相。 -/
def serialTM (ph : List Phase) : TM (ℕ × ℕ) ΓH where
  start := (0, (phaseAt ph 0).M.start)
  accept := (ph.length, 0)
  reject := (ph.length, 1)
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := fun s g =>
    let P := phaseAt ph s.1
    if s.2 = P.out then
      (if h : s.1 + 1 < ph.length then
        ((s.1 + 1, s.2), g, Dir.stay)
       else ((ph.length, 0), g, Dir.stay))
    else
      let r := P.M.δ s.2 g
      ((s.1, r.1), r.2.1, r.2.2)

/-- 把一格相内配置嵌进串联机。 -/
def emb (i : ℕ) (c : Cfg ℕ ΓH) : Cfg (ℕ × ℕ) ΓH :=
  ⟨(i, c.state), c.left, c.head, c.right⟩

theorem emb_space (i : ℕ) (c : Cfg ℕ ΓH) : (emb i c).space = c.space := rfl

theorem emb_state_fst (i : ℕ) (c : Cfg ℕ ΓH) : (emb i c).state.1 = i := rfl

theorem emb_inj {i j : ℕ} {c d : Cfg ℕ ΓH} (h : emb i c = emb j d) : i = j :=
  congrArg (fun x => x.state.1) h

/-- `move` 与嵌入交换（靠相机的 `blank = hz`）。 -/
theorem emb_move (ph : List Phase) (i : ℕ) (q : ℕ) (L : List ΓH) (a : ΓH)
    (R : List ΓH) (d : Dir) :
    (serialTM ph).move (i, q) L a R d = emb i ((phaseAt ph i).M.move q L a R d) := by
  cases d <;> cases L <;> cases R <;>
    simp [TM.move, emb, serialTM, (phaseAt ph i).hblank]

/-- 相内单步：串联机在相内与该相机器同步。 -/
theorem phase_step (ph : List Phase) (i : ℕ) (c : Cfg ℕ ΓH)
    (hi : i < ph.length)
    (hout : c.state ≠ (phaseAt ph i).out)
    (hnh : ¬ (phaseAt ph i).M.halted c) :
    (serialTM ph).step (emb i c) = emb i ((phaseAt ph i).M.step c) := by
  have hhalt : ¬ (serialTM ph).halted (emb i c) := by
    simp only [TM.halted, serialTM, emb]
    rintro (h | h) <;> (have := congrArg Prod.fst h; omega)
  rw [TM.step, if_neg hhalt, TM.step, if_neg hnh]
  simp only [serialTM, emb]
  rw [if_neg (by simpa using hout)]
  exact emb_move ph i ((phaseAt ph i).M.δ c.state c.head).1 c.left
    ((phaseAt ph i).M.δ c.state c.head).2.1 c.right ((phaseAt ph i).M.δ c.state c.head).2.2

/-- 相内 `t` 步归约（前提：前 `t` 步既不到交接态也不停机）。 -/
theorem phase_run (ph : List Phase) (i : ℕ) (hi : i < ph.length)
    (t : ℕ) (X : Cfg ℕ ΓH)
    (h : ∀ j < t, ((phaseAt ph i).M.run j X).state ≠ (phaseAt ph i).out
        ∧ ¬ (phaseAt ph i).M.halted ((phaseAt ph i).M.run j X)) :
    (serialTM ph).run t (emb i X) = emb i ((phaseAt ph i).M.run t X) := by
  induction t generalizing X with
  | zero => rfl
  | succ t ih =>
      show (serialTM ph).run t ((serialTM ph).step (emb i X))
        = emb i ((phaseAt ph i).M.run t ((phaseAt ph i).M.step X))
      rw [phase_step ph i X hi (h 0 (Nat.succ_pos t)).1 (h 0 (Nat.succ_pos t)).2]
      exact ih (X := (phaseAt ph i).M.step X) (fun j hj => by
        have hh := h (j + 1) (Nat.succ_lt_succ hj)
        simpa [TM.run] using hh)

/-- 列表越界时取默认相。 -/
theorem phaseAt_dflt : ∀ (ph : List Phase) (i : ℕ), ph.length ≤ i → phaseAt ph i = Phase.dflt
  | [], i, _ => rfl
  | p :: ps, 0, h => by simp at h
  | p :: ps, n + 1, h => phaseAt_dflt ps n (by simpa using h)

/-- `phaseAt` 与 `drop` 相容。 -/
theorem phaseAt_drop : ∀ (ph : List Phase) (i : ℕ), phaseAt ph i = phaseAt (ph.drop i) 0
  | [], i => by simp [phaseAt]
  | p :: ps, 0 => rfl
  | p :: ps, n + 1 => by
      show phaseAt ps n = phaseAt ((p :: ps).drop (n + 1)) 0
      rw [List.drop_succ_cons]
      exact phaseAt_drop ps n

/-- 交接一步（非末相）：状态搬到下一相，带上相位号，带子不动。 -/
theorem handoff_mid (ph : List Phase) (i : ℕ) (c : Cfg ℕ ΓH)
    (hout : c.state = (phaseAt ph i).out) (hnext : i + 1 < ph.length) :
    (serialTM ph).step (emb i c) = emb (i + 1) c := by
  have hhalt : ¬ (serialTM ph).halted (emb i c) := by
    simp only [TM.halted, serialTM, emb]
    rintro (h | h) <;> (have := congrArg Prod.fst h; omega)
  have hδ : (serialTM ph).δ (emb i c).state (emb i c).head
      = ((i + 1, c.state), c.head, Dir.stay) := by
    simp only [serialTM, emb]
    rw [if_pos hout]
    split
    · rfl
    · omega
  rw [TM.step, if_neg hhalt, hδ]
  simp [TM.move, emb]

/-- 交接一步（末相）：直接落到接受态 `(长度, 0)`。 -/
theorem handoff_last (ph : List Phase) (i : ℕ) (c : Cfg ℕ ΓH)
    (hout : c.state = (phaseAt ph i).out) (hlast : i + 1 = ph.length) :
    (serialTM ph).step (emb i c) = emb ph.length ⟨0, c.left, c.head, c.right⟩ := by
  have hhalt : ¬ (serialTM ph).halted (emb i c) := by
    simp only [TM.halted, serialTM, emb]
    rintro (h | h) <;> (have := congrArg Prod.fst h; omega)
  have hδ : (serialTM ph).δ (emb i c).state (emb i c).head
      = ((ph.length, 0), c.head, Dir.stay) := by
    simp only [serialTM, emb]
    rw [if_pos hout]
    split
    · omega
    · rfl
  rw [TM.step, if_neg hhalt, hδ]
  simp [TM.move, emb]

/-! ### 8.2 一相跑完的规格（首达交接态） -/

/-- 一相跑完：正好 `t` 步到 `Y`，且 `t` 是首次到达交接态。 -/
def PhaseRun (P : Phase) (X Y : Cfg ℕ ΓH) (t : ℕ) : Prop :=
  P.M.run t X = Y ∧ Y.state = P.out ∧
    ∀ j < t, ((P.M.run j X).state ≠ P.out ∧ ¬ P.M.halted (P.M.run j X))

/-- `out` 上空转：跑多少步都不动。 -/
theorem idle_run (P : Phase) : ∀ (k : ℕ) (c : Cfg ℕ ΓH), c.state = P.out → P.M.run k c = c
  | 0, c, _ => rfl
  | k + 1, c, hc => by
      obtain ⟨s, L, g, R⟩ := c
      simp only at hc
      subst hc
      show P.M.run k (P.M.step ⟨P.out, L, g, R⟩) = ⟨P.out, L, g, R⟩
      rw [P.idle L g R]
      exact idle_run P k ⟨P.out, L, g, R⟩ rfl

/-- 从「`T` 步到这个形状」抽出**首达**时刻（靠 `idle`，无需逐机单独证「不早停」）。 -/
theorem phaseRun_of (P : Phase) (X Y : Cfg ℕ ΓH) (T : ℕ)
    (h : P.M.run T X = Y) (hout : Y.state = P.out)
    (hnh : ∀ j, j ≤ T → (P.M.run j X).state ≠ P.out → ¬ P.M.halted (P.M.run j X)) :
    ∃ t ≤ T, PhaseRun P X Y t := by
  classical
  have hpT : (P.M.run T X).state = P.out := by rw [h]; exact hout
  have hex : ∃ n, (P.M.run n X).state = P.out := ⟨T, hpT⟩
  have hle : Nat.find hex ≤ T := Nat.find_min' hex hpT
  have hsplit : T = Nat.find hex + (T - Nat.find hex) := by omega
  have h1 : P.M.run T X
      = P.M.run (T - Nat.find hex) (P.M.run (Nat.find hex) X) := by
    conv_lhs => rw [hsplit]
    rw [TM.run_add]
  have hrun : P.M.run (Nat.find hex) X = Y := by
    rw [h1, idle_run P (T - Nat.find hex) (P.M.run (Nat.find hex) X)
      (Nat.find_spec hex)] at h
    exact h
  refine ⟨Nat.find hex, hle, hrun, ?_, ?_⟩
  · rw [← hrun]; exact Nat.find_spec hex
  · intro j hj
    exact ⟨Nat.find_min hex hj, hnh j (by omega) (Nat.find_min hex hj)⟩

/-! ### 8.3 相位链与串联机的总定理 -/

/-- 一串相跑完（递归规格）：交出 `Z` 后由下一相**接着**跑（状态即上一相 `out`）。 -/
def Chain : List Phase → Cfg ℕ ΓH → Cfg ℕ ΓH → ℕ → Prop
  | [], X, Y, T => X = Y ∧ T = 0
  | P :: Ps, X, Y, T => ∃ Z T1 T2, PhaseRun P X Z T1 ∧ Chain Ps Z Y T2 ∧ T = T1 + T2

/-- **`serialTM_run`（主定理）**：相位链跑完 ⇒ 串联机的真跑，
步数 = 各相之和 + 相数（每交棒一次 `+1`）。 -/
theorem serialTM_run (ph : List Phase) :
    ∀ (ps : List Phase), ps ≠ [] → ∀ (i : ℕ), ph.drop i = ps → i ≤ ph.length →
      ∀ (X Y : Cfg ℕ ΓH) (T : ℕ), Chain ps X Y T →
        ∃ T' ≤ T + ps.length,
          (serialTM ph).run T' (emb i X) = emb ph.length ⟨0, Y.left, Y.head, Y.right⟩
  | [], hne, i, hd, hi, X, Y, T, hc => absurd rfl hne
  | P :: Ps, hne, i, hd, hi, X, Y, T, hc => by
      obtain ⟨Z, T1, T2, hPR, hC, hT⟩ := hc
      have hP : phaseAt ph i = P := by rw [phaseAt_drop, hd]; rfl
      have hdne : ph.drop i ≠ [] := by rw [hd]; exact List.cons_ne_nil _ _
      have hil : i < ph.length := by
        have h : ¬ (ph.length ≤ i) := fun hh => hdne (List.drop_eq_nil_iff.mpr hh)
        omega
      have hZ : (serialTM ph).run T1 (emb i X) = emb i Z := by
        rw [phase_run ph i hil T1 X (fun j hj => by rw [hP]; exact hPR.2.2 j hj)]
        rw [hP, hPR.1]
      have hstepZ := handoff_mid ph i Z (by rw [hP]; exact hPR.2.1)
      subst hT
      by_cases hPs : Ps = []
      · subst hPs
        have hZY : Z = Y := hC.1
        have hT2 : T2 = 0 := hC.2
        have hlen : ph.length = i + 1 := by
          have h1 : (ph.drop i).length = 1 := by rw [hd]; rfl
          have h2 : (ph.drop i).length = ph.length - i := List.length_drop (l := ph) (i := i)
          omega
        have hstep := handoff_last ph i Z (by rw [hP]; exact hPR.2.1) hlen.symm
        have hlen1 : (P :: ([] : List Phase)).length = 1 := by simp
        refine ⟨T1 + 1, by rw [hlen1]; omega, ?_⟩
        rw [← hZY]
        rw [show (serialTM ph).run (T1 + 1) (emb i X)
            = emb ph.length ⟨0, Z.left, Z.head, Z.right⟩ from by
          rw [TM.run_add, hZ]
          rw [show (serialTM ph).run 1 (emb i Z) = (serialTM ph).step (emb i Z) from rfl]
          rw [hstep]]
      · have hd2 : ph.drop (i + 1) = Ps := by
          rw [show ph.drop (i + 1) = (ph.drop i).drop 1 from by rw [List.drop_drop], hd]
          rfl
        obtain ⟨T'', hT'', hrun⟩ :=
          serialTM_run ph Ps hPs (i + 1) hd2 (by omega) Z Y T2 hC
        refine ⟨T1 + 1 + T'', ?_, ?_⟩
        · have h1 : T1 + 1 + T'' ≤ T1 + 1 + (T2 + Ps.length) := Nat.add_le_add_left hT'' _
          have h2 : T1 + 1 + (T2 + Ps.length) = T1 + T2 + (P :: Ps).length := by
            rw [List.length_cons]; ac_rfl
          exact h1.trans_eq h2
        have hdne2 : ph.drop (i + 1) ≠ [] := by rw [hd2]; exact hPs
        have hil2 : i + 1 < ph.length := by
          by_contra h
          exact hdne2 (List.drop_eq_nil_iff.mpr (by omega))
        have h1 : (serialTM ph).run (T1 + (1 + T'')) (emb i X)
            = (serialTM ph).run T'' (emb (i + 1) Z) := by
          rw [TM.run_add, hZ]
          rw [TM.run_add]
          rw [show (serialTM ph).run 1 (emb i Z) = (serialTM ph).step (emb i Z) from rfl]
          rw [hstepZ hil2]
        rw [show T1 + 1 + T'' = T1 + (1 + T'') from by ac_rfl, h1, hrun]

/-! ### 8.4 具体相位：Horner 各段 + `decU` 与「不早停」不变量 -/

/-- `mulU` 的转移值域避开拒绝态 `99`。 -/
theorem mulU_state_ne_reject (q : ℕ) (g : ΓH) (hq : q ≠ 99) : (MulU.mulU.δ q g).1 ≠ 99 := by
  simp only [MulU.mulU]
  split <;> (try split_ifs) <;> simp_all <;> try omega

/-- `addU` 的转移值域避开拒绝态 `99`。 -/
theorem addU_state_ne_reject (q : ℕ) (g : ΓH) (hq : q ≠ 99) : (AddU.addU.δ q g).1 ≠ 99 := by
  simp only [AddU.addU]
  split <;> (try split_ifs) <;> simp_all <;> try omega

/-- `trTM s t` 的转移值域避开拒绝态 `5`。 -/
theorem trTM_state_ne_reject (s t : ΓH) (q : ℕ) (g : ΓH) (hq : q ≠ 5) :
    ((TranscodeU.trTM s t).δ q g).1 ≠ 5 := by
  simp only [TranscodeU.trTM]
  split <;> (try split_ifs) <;> simp_all <;> try omega

/-- `roundMove` 的转移值域在 `{0} ∪ [9,∞)` 里。 -/
theorem rmδ_state_range (c q : ℕ) (g : ΓH) :
    (RoundMove.rmδ c q g).1 = 0 ∨ 9 ≤ (RoundMove.rmδ c q g).1 := by
  simp only [RoundMove.rmδ]
  split <;> (try split_ifs) <;> simp_all <;> try omega

/-- `move` 不改状态。 -/
theorem move_state {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) : (M.move s l a r d).state = s := by
  cases d <;> cases l <;> cases r <;> rfl

/-- 状态不进 `bad`：一步的转移值域避开 `bad` 就够了。 -/
theorem run_state_ne {M : TM ℕ ΓH} {bad : ℕ} (hδ : ∀ q g, q ≠ bad → (M.δ q g).1 ≠ bad) :
    ∀ (t : ℕ) (X : Cfg ℕ ΓH), X.state ≠ bad → (M.run t X).state ≠ bad
  | 0, X, hX => hX
  | t + 1, X, hX => by
      show (M.run t (M.step X)).state ≠ bad
      refine run_state_ne hδ t (M.step X) ?_
      rw [TM.step]
      by_cases hh : M.halted X
      · rw [if_pos hh]; exact hX
      · rw [if_neg hh]
        rw [move_state]
        exact hδ X.state X.head hX

/-- 状态留在 `{0} ∪ [9,∞)`：专给 `roundMove`。 -/
theorem run_state_rm {M : TM ℕ ΓH}
    (hδ : ∀ q g, (M.δ q g).1 = 0 ∨ 9 ≤ (M.δ q g).1) :
    ∀ (t : ℕ) (X : Cfg ℕ ΓH), (X.state = 0 ∨ 9 ≤ X.state) →
      ((M.run t X).state = 0 ∨ 9 ≤ (M.run t X).state)
  | 0, X, hX => hX
  | t + 1, X, hX => by
      show (M.run t (M.step X)).state = 0 ∨ 9 ≤ (M.run t (M.step X)).state
      refine run_state_rm hδ t (M.step X) ?_
      rw [TM.step]
      by_cases hh : M.halted X
      · rw [if_pos hh]; exact hX
      · rw [if_neg hh]
        rw [move_state]
        exact hδ X.state X.head

/-- `mulU` 在非交接态（`9`）上不停机（`99` 不可达）。 -/
theorem mulU_not_halted (X : Cfg ℕ ΓH) (hX : X.state ≠ 99) (j : ℕ)
    (h9 : (MulU.mulU.run j X).state ≠ 9) : ¬ MulU.mulU.halted (MulU.mulU.run j X) := by
  simp only [TM.halted, MulU.mulU]
  rintro (h | h)
  · exact h9 h
  · exact run_state_ne (fun q g => mulU_state_ne_reject q g) j X hX h

/-- `addU` 在非交接态（`9`）上不停机。 -/
theorem addU_not_halted (X : Cfg ℕ ΓH) (hX : X.state ≠ 99) (j : ℕ)
    (h9 : (AddU.addU.run j X).state ≠ 9) : ¬ AddU.addU.halted (AddU.addU.run j X) := by
  simp only [TM.halted, AddU.addU]
  rintro (h | h)
  · exact h9 h
  · exact run_state_ne (fun q g => addU_state_ne_reject q g) j X hX h

/-- `decU` 在非交接态（`4`）上不停机（`5` 不可达）。 -/
theorem decU_not_halted (X : Cfg ℕ ΓH) (hX : X.state ≠ 5) (j : ℕ)
    (h4 : (TranscodeU.decU.run j X).state ≠ 4) : ¬ TranscodeU.decU.halted (TranscodeU.decU.run j X) := by
  simp only [TM.halted, TranscodeU.decU, TranscodeU.trTM]
  rintro (h | h)
  · exact h4 h
  · exact run_state_ne (fun q g => trTM_state_ne_reject hw ho q g) j X hX h

/-- `roundMove` 在非交接态（`0`）上不停机（状态留在 `{0} ∪ [9,∞)`）。 -/
theorem roundMove_not_halted (c : ℕ) (X : Cfg ℕ ΓH)
    (hX : X.state = 0 ∨ 9 ≤ X.state) (j : ℕ)
    (h0 : ((RoundMove.roundMove c).run j X).state ≠ 0) :
    ¬ (RoundMove.roundMove c).halted ((RoundMove.roundMove c).run j X) := by
  have hmem := run_state_rm (M := RoundMove.roundMove c) (rmδ_state_range c) j X hX
  simp only [TM.halted, RoundMove.roundMove]
  rcases hmem with h0' | h9
  · exact absurd h0' h0
  · have hh : ¬ (((RoundMove.roundMove c).run j X).state = 1
        ∨ ((RoundMove.roundMove c).run j X).state = 2) := by omega
    simpa only [TM.halted, RoundMove.roundMove] using hh

/-- `mulU` 相位（交接态 `9` = 接受态）。 -/
def phMul : Phase where
  M := MulU.mulU
  out := 9
  hblank := rfl
  idle := fun L g R => TM.step_of_halted MulU.mulU (Or.inl rfl)

/-- `roundMove c` 相位（交接态 `0`，在 `0` 上自旋）。 -/
def phMove (c : ℕ) : Phase where
  M := RoundMove.roundMove c
  out := 0
  hblank := rfl
  idle := fun L g R => by
    have hδ : (RoundMove.roundMove c).δ 0 g = (0, g, Dir.stay) := by
      have h1 : ¬ ((0 : ℕ) = 9) := by decide
      have h2 : (0 : ℕ) < 10 := by decide
      simp only [RoundMove.roundMove, RoundMove.rmδ, h1, h2, if_false, if_true]
    have hnh : ¬ (RoundMove.roundMove c).halted ⟨0, L, g, R⟩ := by
      simp only [TM.halted, RoundMove.roundMove]; omega
    rw [TM.step, if_neg hnh, hδ]
    show (RoundMove.roundMove c).move 0 L g R Dir.stay = ⟨0, L, g, R⟩
    simp [TM.move]

/-- `addU` 相位（交接态 `9` = 接受态）。 -/
def phAdd : Phase where
  M := AddU.addU
  out := 9
  hblank := rfl
  idle := fun L g R => TM.step_of_halted AddU.addU (Or.inl rfl)

/-- 模板重发相位（= `roundMove n`，交接态 `0`）。 -/
def phReemit (n : ℕ) : Phase := phMove n

/-- `decU` 相位（交接态 `4` = 接受态）。 -/
def phDec : Phase where
  M := TranscodeU.decU
  out := 4
  hblank := rfl
  idle := fun L g R => TM.step_of_halted TranscodeU.decU (Or.inl rfl)

/-! ### 8.5 一相一相的 `PhaseRun` 见证 -/

/-- `cfH` 的状态就是第一个参数。 -/
theorem cfH_state (q : ℕ) (L X : List ΓH) : (cfH q L X).state = q := by cases X <;> rfl

/-- 只改状态、其余照抄 ⇒ 状态相同时等于原配置（结构 eta）。 -/
theorem setSt_eta (q : ℕ) (c : Cfg ℕ ΓH) (h : q = c.state) :
    (⟨q, c.left, c.head, c.right⟩ : Cfg ℕ ΓH) = c := by
  rw [h]

/-- `cfH` 的三个投影。 -/
theorem cfH_left (q : ℕ) (L X : List ΓH) : (cfH q L X).left = L := by cases X <;> rfl
theorem cfH_head (q : ℕ) (L X : List ΓH) : (cfH q L X).head = hdH X := by cases X <;> rfl
theorem cfH_tail (q : ℕ) (L X : List ΓH) : (cfH q L X).right = X.tail := by cases X <;> rfl

/-- 乘法相跑完。 -/
theorem phaseRun_mul (a n : ℕ) (L : List ΓH) :
    ∃ t ≤ MulU.mulSteps a n, PhaseRun phMul (roundIn a n L) (mulOut a n L) t := by
  refine phaseRun_of phMul _ _ _ (HornerPoly.mulPhase_run a n L)
    (by show (mulOut a n L).state = 9; rw [mulOut, cfH_state]) ?_
  intro j hj h9
  exact mulU_not_halted (roundIn a n L) (by rw [roundIn, cfH_state]; decide) j h9

/-- 搬运相跑完。 -/
theorem phaseRun_move (a n c : ℕ) (L : List ΓH) :
    ∃ t ≤ RoundMove.roundMoveSteps (a * n) c,
      PhaseRun (phMove c) (mulOut a n L) (addIn a n c L) t := by
  have h : (RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c) (mulOut a n L)
      = addIn a n c L := by
    show ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
        (cfH 9 (hz :: (List.replicate (a + n) hz ++ L))
          (List.replicate (a * n) hw ++ [hz]))) = _
    rw [addIn]
    exact RoundMove.roundMove_run (a * n) c (List.replicate (a + n) hz ++ L)
  refine phaseRun_of (phMove c) _ _ _ h
    (by show (addIn a n c L).state = 0; rw [addIn, cfH_state]) ?_
  intro j hj h0
  exact roundMove_not_halted c (mulOut a n L) (Or.inr (by rw [mulOut, cfH_state])) j h0

/-- 加法相跑完。 -/
theorem phaseRun_add (a n c : ℕ) (L : List ΓH) :
    ∃ t ≤ AddU.addSteps (a * n) c, PhaseRun phAdd (addIn a n c L) (roundOut a n c L) t := by
  refine phaseRun_of phAdd _ _ _ (HornerPoly.addPhase_run a n c L)
    (by show (roundOut a n c L).state = 9; rw [roundOut, cfH_state]) ?_
  intro j hj h9
  exact addU_not_halted (addIn a n c L) (by rw [addIn, cfH_state]; decide) j h9

/-- 模板重发相跑完（`roundOut` → 下一轮 `roundIn`）。 -/
theorem phaseRun_reemit (a n c : ℕ) (L : List ΓH) :
    ∃ t ≤ RoundMove.roundMoveSteps (a * n + c) n,
      PhaseRun (phReemit n) (roundOut a n c L)
        (roundIn (a * n + c) n (hz :: (List.replicate (a + n + 1) hz ++ L))) t := by
  refine phaseRun_of (phReemit n) _ _ _ (TmplReemit.tmplReemit_roundOut a n c L)
    (by show (roundIn (a * n + c) n (hz :: (List.replicate (a + n + 1) hz ++ L))).state = 0
        rw [roundIn, cfH_state]) ?_
  intro j hj h0
  exact roundMove_not_halted n (roundOut a n c L) (Or.inr (by rw [roundOut, cfH_state])) j h0

/-- 交接机：任意状态一步到 `0`。 -/
def reheadM : TM ℕ ΓH where
  start := 9
  accept := 0
  reject := 0
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := fun _ g => (0, g, Dir.stay)

theorem reheadM_δ (q : ℕ) (g : ΓH) : reheadM.δ q g = (0, g, Dir.stay) := rfl

/-- 交接相位（`reheadM`，交接态 `0`）。 -/
def phRehead : Phase where
  M := reheadM
  out := 0
  hblank := rfl
  idle := fun L g R => TM.step_of_halted reheadM (Or.inl rfl)

/-- 交接相跑完：`roundOut`（状态 `9`）→ 同带、状态 `0`。 -/
theorem phaseRun_rehead (a n c : ℕ) (L : List ΓH) :
    ∃ t ≤ 1, PhaseRun phRehead (roundOut a n c L)
      ⟨0, (roundOut a n c L).left, (roundOut a n c L).head, (roundOut a n c L).right⟩ t := by
  have hst : (roundOut a n c L).state = 9 := by rw [roundOut, cfH_state]
  have hnh : ¬ reheadM.halted (roundOut a n c L) := by
    intro h
    rcases h with h | h
    · rw [hst] at h; simp only [reheadM] at h; omega
    · rw [hst] at h; simp only [reheadM] at h; omega
  refine ⟨1, le_refl 1, ?_, rfl, ?_⟩
  · change reheadM.run 1 (roundOut a n c L)
      = (⟨0, (roundOut a n c L).left, (roundOut a n c L).head,
          (roundOut a n c L).right⟩ : Cfg ℕ ΓH)
    rw [show reheadM.run 1 (roundOut a n c L) = reheadM.step (roundOut a n c L) from rfl]
    rw [TM.step, if_neg hnh, reheadM_δ]
    simp only [TM.move]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨?_, hnh⟩
    show (roundOut a n c L).state ≠ 0
    rw [hst]; decide

/-- `decU` 的出口形状。 -/
def decOut (m : ℕ) (L : List ΓH) : Cfg ℕ ΓH := cfH 4 L (List.replicate m ho ++ [hz])

/-- `decU` 相跑完（一元数 → `Option Bool` 串）。 -/
theorem phaseRun_dec (m : ℕ) (L : List ΓH) :
    ∃ t ≤ TranscodeU.decUSteps m,
      PhaseRun phDec
        ⟨0, L, hdH (List.replicate m hw ++ [hz]), (List.replicate m hw ++ [hz]).tail⟩
        (decOut m L) t := by
  refine phaseRun_of phDec _ _ _ ?_
    (by show (decOut m L).state = 4; rw [decOut, cfH_state]) ?_
  · rw [cfH_eta L (by simp : List.replicate m hw ++ [hz] ≠ [])]
    exact TranscodeU.decU_runL L m []
  · intro j hj h4
    exact decU_not_halted ⟨0, L, hdH (List.replicate m hw ++ [hz]),
      (List.replicate m hw ++ [hz]).tail⟩ (by simp) j h4

/-! ### 8.6 整条 Horner 流水线的相位链 -/

/-- 出口格局（与 `evalPoly_exit` 的入口一致）。 -/
def finalCfg (n : ℕ) : List ℕ → ℕ → List ΓH → Cfg ℕ ΓH
  | [], a, L => roundIn a n L
  | [c], a, L => decOut (a * n + c) (hz :: (List.replicate (a + n + 1) hz ++ L))
  | c :: c' :: rest, a, L =>
      finalCfg n (c' :: rest) (a * n + c) (hz :: (List.replicate (a + n + 1) hz ++ L))

/-- 相位表：每轮 `[乘, 搬, 加]`（+ 非末轮 `重发`），末轮后接 `decU`。 -/
def phasesOf (n : ℕ) : List ℕ → List Phase
  | [] => []
  | [c] => [phMul, phMove c, phAdd, phRehead, phDec]
  | c :: c' :: rest => phMul :: phMove c :: phAdd :: phReemit n :: phasesOf n (c' :: rest)

theorem phasesOf_ne_nil (n : ℕ) {cs : List ℕ} (h : cs ≠ []) : phasesOf n cs ≠ [] := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => cases cs <;> simp [phasesOf]

/-- `finalCfg` 的显式形状。 -/
theorem finalCfg_eq (n : ℕ) : ∀ (cs : List ℕ) (a : ℕ) (L : List ΓH), cs ≠ [] →
    finalCfg n cs a L = cfH 4 (exitLeft n cs a L) (List.replicate (hornerVal cs n a) ho ++ [hz])
  | [], _, _, h => absurd rfl h
  | [c], a, L, _ => rfl
  | c :: c' :: rest, a, L, _ => by
      show finalCfg n (c' :: rest) (a * n + c) (hz :: (List.replicate (a + n + 1) hz ++ L))
        = cfH 4 (exitLeft n (c' :: rest) (a * n + c) (hz :: (List.replicate (a + n + 1) hz ++ L)))
            (List.replicate (hornerVal (c' :: rest) n (a * n + c)) ho ++ [hz])
      exact finalCfg_eq n (c' :: rest) (a * n + c) _ (by simp)

/-- **`phases_chain`**：整条流水线的相位链，名义步数 = `hornerSteps + decUSteps`。 -/
theorem phases_chain (n : ℕ) :
    ∀ (cs : List ℕ) (a : ℕ) (L : List ΓH), cs ≠ [] →
      ∃ T ≤ hornerSteps n cs a + TranscodeU.decUSteps (hornerVal cs n a) + 1,
        Chain (phasesOf n cs) (roundIn a n L) (finalCfg n cs a L) T
  | [], a, L, h => absurd rfl h
  | [c], a, L, _ => by
      obtain ⟨t1, ht1, hp1⟩ := phaseRun_mul a n L
      obtain ⟨t2, ht2, hp2⟩ := phaseRun_move a n c L
      obtain ⟨t3, ht3, hp3⟩ := phaseRun_add a n c L
      obtain ⟨t4, ht4, hp4⟩ := phaseRun_rehead a n c L
      obtain ⟨t5, ht5, hp5⟩ := phaseRun_dec (a * n + c)
        (hz :: (List.replicate (a + n + 1) hz ++ L))
      refine ⟨t1 + t2 + t3 + t4 + t5,
        by simp [hornerSteps, lastRoundSteps, hornerVal]; omega, ?_⟩
      refine ⟨mulOut a n L, t1, t2 + t3 + t4 + t5, hp1, ?_, by omega⟩
      refine ⟨addIn a n c L, t2, t3 + t4 + t5, hp2, ?_, by omega⟩
      refine ⟨roundOut a n c L, t3, t4 + t5, hp3, ?_, by omega⟩
      have hZeq : (⟨0, (roundOut a n c L).left, (roundOut a n c L).head,
          (roundOut a n c L).right⟩ : Cfg ℕ ΓH)
          = ⟨0, hz :: (List.replicate (a + n + 1) hz ++ L),
              hdH (List.replicate (a * n + c) hw ++ [hz]),
              (List.replicate (a * n + c) hw ++ [hz]).tail⟩ := by
        rw [roundOut, cfH_left, cfH_head, cfH_tail]
      rw [← hZeq] at hp5
      exact ⟨⟨0, (roundOut a n c L).left, (roundOut a n c L).head,
          (roundOut a n c L).right⟩, t4, t5, hp4,
        ⟨decOut (a * n + c) (hz :: (List.replicate (a + n + 1) hz ++ L)), t5, 0, hp5,
          ⟨rfl, rfl⟩, by omega⟩, by omega⟩
  | c :: c' :: rest, a, L, _ => by
      obtain ⟨t1, ht1, hp1⟩ := phaseRun_mul a n L
      obtain ⟨t2, ht2, hp2⟩ := phaseRun_move a n c L
      obtain ⟨t3, ht3, hp3⟩ := phaseRun_add a n c L
      obtain ⟨t4, ht4, hp4⟩ := phaseRun_reemit a n c L
      obtain ⟨T5, hT5, hC5⟩ := phases_chain n (c' :: rest) (a * n + c)
        (hz :: (List.replicate (a + n + 1) hz ++ L)) (by simp)
      refine ⟨t1 + t2 + t3 + t4 + T5,
        by simp [hornerSteps, roundSteps, HornerIter.iterStepSteps, hornerVal] at hT5 ⊢; omega, ?_⟩
      refine ⟨mulOut a n L, t1, t2 + t3 + t4 + T5, hp1, ?_, by omega⟩
      refine ⟨addIn a n c L, t2, t3 + t4 + T5, hp2, ?_, by omega⟩
      refine ⟨roundOut a n c L, t3, t4 + T5, hp3, ?_, by omega⟩
      exact ⟨_, t4, T5, hp4, hC5, by omega⟩

/-- **`evalPolyTM`**：整条流水线压成的一台 `TM`。 -/
def evalPolyTM (coeffs : List ℕ) (n : ℕ) : TM (ℕ × ℕ) ΓH :=
  serialTM (phasesOf n coeffs.reverse)

/-- **`evalPolyTM_run`（第 4 条）**：从 `roundIn 0 n L` 进，停下来的带形 = `evalPoly_exit` 那条。 -/
theorem evalPolyTM_run (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ []) :
    ∃ T ≤ hornerSteps n coeffs.reverse 0 + TranscodeU.decUSteps (polyEval coeffs n) + 1
        + (phasesOf n coeffs.reverse).length,
      (evalPolyTM coeffs n).run T (emb 0 (roundIn 0 n L))
        = emb (phasesOf n coeffs.reverse).length
            ⟨0, exitLeft n coeffs.reverse 0 L,
             hdH (List.replicate (polyEval coeffs n) ho ++ [hz]),
             (List.replicate (polyEval coeffs n) ho ++ [hz]).tail⟩ := by
  have hne' : coeffs.reverse ≠ [] := by simpa using hne
  obtain ⟨T, hT, hCh⟩ := phases_chain n coeffs.reverse 0 L hne'
  rw [finalCfg_eq n coeffs.reverse 0 L hne', hornerVal_polyEval] at hCh
  obtain ⟨T', hT', hrun⟩ :=
    serialTM_run (phasesOf n coeffs.reverse) (phasesOf n coeffs.reverse)
      (phasesOf_ne_nil n hne') 0 rfl (Nat.zero_le _)
      (roundIn 0 n L) (cfH 4 (exitLeft n coeffs.reverse 0 L)
        (List.replicate (polyEval coeffs n) ho ++ [hz])) T hCh
  rw [cfH_left, cfH_head, cfH_tail] at hrun
  rw [hornerVal_polyEval] at hT
  exact ⟨T', by omega, hrun⟩

/-- **`evalPolyTM_steps`（第 5 条）**：步数 ≤ `evalPolySteps` + 相数（多项式，度数依赖见 §4）。 -/
theorem evalPolyTM_steps (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ []) :
    ∃ T ≤ evalPolySteps coeffs n + 1 + (phasesOf n coeffs.reverse).length,
      (evalPolyTM coeffs n).run T (emb 0 (roundIn 0 n L))
        = emb (phasesOf n coeffs.reverse).length
            ⟨0, exitLeft n coeffs.reverse 0 L,
             hdH (List.replicate (polyEval coeffs n) ho ++ [hz]),
             (List.replicate (polyEval coeffs n) ho ++ [hz]).tail⟩ := by
  obtain ⟨T, hT, hrun⟩ := evalPolyTM_run coeffs n L hne
  refine ⟨T, ?_, hrun⟩
  rw [evalPolySteps_eq, TranscodeU.decUSteps] at *
  omega

/-- **`serialTM_space`**：串联机 `k` 步空间 ≤ 入口 + `k`。 -/
theorem serialTM_space (ph : List Phase) (k : ℕ) (c : Cfg (ℕ × ℕ) ΓH) :
    ((serialTM ph).run k c).space ≤ c.space + k :=
  space_run_le (serialTM ph) k c

/-- **`evalPolyTM_space`（第 5 条的空间面）**：`≤ 入口 space + 步数`。 -/
theorem evalPolyTM_space (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ [])
    (T : ℕ)
    (hrun : (evalPolyTM coeffs n).run T (emb 0 (roundIn 0 n L))
      = emb (phasesOf n coeffs.reverse).length
          ⟨0, exitLeft n coeffs.reverse 0 L,
           hdH (List.replicate (polyEval coeffs n) ho ++ [hz]),
           (List.replicate (polyEval coeffs n) ho ++ [hz]).tail⟩) :
    ((evalPolyTM coeffs n).run T (emb 0 (roundIn 0 n L))).space
      ≤ (roundIn 0 n L).space + T := by
  have h := serialTM_space (phasesOf n coeffs.reverse) T (emb 0 (roundIn 0 n L))
  rw [emb_space] at h
  exact h

end EvalPolyChain
end PvsNP

#print axioms PvsNP.EvalPolyChain.dupSeg_run
#print axioms PvsNP.EvalPolyChain.dupSeg_count
#print axioms PvsNP.EvalPolyChain.mulUnary_run
#print axioms PvsNP.EvalPolyChain.mulAdd_steps_linear
#print axioms PvsNP.EvalPolyChain.hornerVal_polyEval
#print axioms PvsNP.EvalPolyChain.hornerProc_run
#print axioms PvsNP.EvalPolyChain.hornerExit_eq
#print axioms PvsNP.EvalPolyChain.evalPoly_run
#print axioms PvsNP.EvalPolyChain.evalPoly_exit
#print axioms PvsNP.EvalPolyChain.evalPolySteps_eq
#print axioms PvsNP.EvalPolyChain.hornerSteps_single
#print axioms PvsNP.EvalPolyChain.hornerSteps_cons
#print axioms PvsNP.EvalPolyChain.space_run_le
#print axioms PvsNP.EvalPolyChain.evalPoly_space
#print axioms PvsNP.EvalPolyChain.toPoly_eval
#print axioms PvsNP.EvalPolyChain.mOf_eval
#print axioms PvsNP.EvalPolyChain.evalPoly_exit_bits
#print axioms PvsNP.EvalPolyChain.evalPoly_mOf
#print axioms PvsNP.EvalPolyChain.serialTM_run
#print axioms PvsNP.EvalPolyChain.serialTM_space
#print axioms PvsNP.EvalPolyChain.phases_chain
#print axioms PvsNP.EvalPolyChain.evalPolyTM_run
#print axioms PvsNP.EvalPolyChain.evalPolyTM_steps
#print axioms PvsNP.EvalPolyChain.evalPolyTM_space
