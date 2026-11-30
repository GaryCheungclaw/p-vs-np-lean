import PvsNP.MulVarRoundHalt
import PvsNP.TmplReemit

/-!
# L172 · Horner 循环：把 `mulRound` 迭成「算多项式值」

## 1. 判定：出口捡不回 `b`，必须先造 `dup`

`mulRound_run_uncond` 的**入口**是

```
cfS (Sum.inl 0) L (hw^a ++ hx :: hw^b ++ [hz])
```

而**出口**是

```
cfS (Sum.inr (Sum.inr 9)) (hz :: hz^{a+b+1} ++ L) (hw^{a*b+c} ++ [hz])
```

两处 `b`（基数 `x` 的一元值）都不见了：

* 乘法段把 `hw^b` **消费掉**（`mulU` 是消耗式读块），出口右带只剩 `hw^{a*b+c}`；
* `addU` 的出口把块尾 `hz` **之后全截掉**（`addU_run` 右带正好是 `hw^{p+q} ++ [hz]`），
  所以模板 `hx :: hw^b` 也不在出口里。

⇒ **`b` 不可能从 `mulRound` 的出口复用**。每轮必须重新吐一份
`hx :: hw^b ++ [hz]`。这不是「搬一下」，而是**复制一元数** —— 即 `dup`。
本文件复用仓库现成的 `TmplReemit.tmplReemit b`（= `RoundMove.roundMove b`）：

```
dupT_spec : (dupT b).run (2*((a*b+c)+b)+4)
    (hw^{a*b+c} ++ [hz]) ↦ (hw^{a*b+c} ++ hx :: hw^b ++ [hz])
```

代价线性 `2*(m+b)+4`（`m` = 当前累加器宽度）；每轮都要付一次。

## 2. 循环结构（两相，带子级接续）

```
roundCfg a b c L
  = mulRound c   (mulRoundSteps a b c 步)     -- hw^a hx hw^b  ↦  hw^{a*b+c}
  ▸ dup          (dupTSteps (a*b+c) b 步)     -- 块尾补回 hx :: hw^b
```

`iterCfg b cs a L` 对系数表 `cs` 逐轮跑 `roundCfg`，**同时**把左带前缀当参数往下传。

**一个必须说清的结构事实**：`mulRound` 是 `mulU.seq (sepAdd c)` 的复合机，状态类型是
`ℕ ⊕ (SepSt ⊕ ℕ)`；它的出口态是 `Sum.inr (Sum.inr 9)`，而下一轮的入口态是
`Sum.inl 0`。**态从 `inr` 半边回不到 `inl` 半边**（`seq` 复合机的态轨迹不可逆），
所以 `mulRound` **不能直接**用 `TM.seq` 自我串联。本文件的 `iterCfg` 是
「每轮两次真实 `TM.run` + 一次态归零」的**带子级协议**：每条 run 都是诚实的
`TM.run`，归零只作用在「下一步从哪个态起步」上（不声称一步可达）。
要合成**单机**，必须把四相（`mulU`/`sepU`/`addU`/`dup`）压进**同一个平坦态空间**、
让出口态回到 `0` —— 这正是抽象链 `HornerIter` 能直接串的原因（它全在 `TM ℕ` 上，
且 `addU.accept = 9 = roundMove.start`、`roundMove` 出口恰好是 `mulU.start = 0`）。
见 `NOTES_L172_HORNER.md`。

## 3. 步数与闭式

每轮精确步数

```
roundSteps a b c = mulSteps a b + 6*(a*b) + 6*c + 2*b + 13
```

（`mulRoundSteps = mulSteps + 4ab + 4c + 9`，`dupTSteps (ab+c) b = 2*((ab+c)+b) + 4`。）

`K` 轮闭式（`a_k` = 第 `k` 轮入口的累加器）：

```
stepsK b cs a = mulSumK + 6*b*accSumK + 6*cs.sum + |cs|*(2*b+13)
```

其中 `accSumK = Σ_k a_k`、`mulSumK = Σ_k mulSteps a_k b`；因为 `a_k` 按 Horner 递推
（`a_{k+1} = a_k*b + c_k`），这是**精确**闭式，不是估界。

判据：零 sorry、零 admit；不改任何已存在的 `.lean`。
-/

namespace PvsNP
namespace MulVarHorner

open PvsNP.HeadTM3
open PvsNP.MulVarRound

set_option maxHeartbeats 1000000

/-! ## 0. `dup`：模板重发（= 一元数复制） -/

/-- 每轮补回 `hx :: hw^b` 的复制机（复用 `roundMove`）。 -/
def dupT (b : ℕ) : TM ℕ ΓH := PvsNP.TmplReemit.tmplReemit b

/-- 复制步数：`2*(m+b)+4`。 -/
def dupTSteps (m b : ℕ) : ℕ := PvsNP.TmplReemit.tmplReemitSteps m b

theorem dupTSteps_eq (m b : ℕ) : dupTSteps m b = 2 * (m + b) + 4 := rfl

/-- **复制规格**：`hw^m ++ [hz]` 后面补出 `hx :: hw^b`，左带原样，头回块首。 -/
theorem dupT_spec (m b : ℕ) (P' : List ΓH) :
    (dupT b).run (dupTSteps m b)
        (cfH 9 (hz :: P') (List.replicate m hw ++ [hz]))
      = cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))) :=
  PvsNP.TmplReemit.tmplReemit_run m b P'

/-! ## 1. 状态搬运（`mulRound` 出口态 → `dup` 起点态） -/

/-- 只换态、不动带子：`cfS q L R` 的带子三元组配 `dup` 的起点态 `9`。 -/
theorem reCfg_cfS (q : ℕ ⊕ (SepSt ⊕ ℕ)) (L R : List ΓH) :
    (⟨9, (cfS q L R).left, (cfS q L R).head, (cfS q L R).right⟩ : Cfg ℕ ΓH)
      = cfH 9 L R := by
  cases R <;> rfl

@[simp] theorem cfH_left (q : ℕ) (L R : List ΓH) : (cfH q L R).left = L := by
  cases R <;> rfl

@[simp] theorem cfH_right_nil (q : ℕ) (L : List ΓH) : (cfH q L []).right = [] := rfl

@[simp] theorem cfH_right_cons (q : ℕ) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    (cfH q L (a :: r)).right = r := rfl

/-! ## 2. 一轮：`mulRound ▸ dup` -/

/-- 一轮的带子效果（两次真实 `TM.run` 的串联，中间态归零到 `dup` 起点 `9`）。 -/
def roundCfg (a b c : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  (dupT b).run (dupTSteps (a * b + c) b)
    (⟨9, ((mulRound c).run (mulRoundSteps a b c)
        (cfS (Sum.inl 0) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).left,
      ((mulRound c).run (mulRoundSteps a b c)
        (cfS (Sum.inl 0) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).head,
      ((mulRound c).run (mulRoundSteps a b c)
        (cfS (Sum.inl 0) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).right⟩)

theorem roundCfg_eq (a b c : ℕ) (L : List ΓH) :
    roundCfg a b c L
      = cfH 0 (hz :: (List.replicate (a + b + 1) hz ++ L))
          (List.replicate (a * b + c) hw ++ (hx :: (List.replicate b hw ++ [hz]))) := by
  simp only [roundCfg, dupT, dupTSteps]
  rw [PvsNP.MulVarRoundHalt.mulRound_run_uncond, reCfg_cfS,
    PvsNP.TmplReemit.tmplReemit_run]

/-- 一轮后左带多出 `a+b+2` 格空白。 -/
theorem roundCfg_left (a b c : ℕ) (L : List ΓH) :
    (roundCfg a b c L).left = List.replicate (a + b + 2) hz ++ L := by
  rw [roundCfg_eq]
  simp [List.replicate_succ]

/-- 一轮后右带是「累加器 `a*b+c` + 补回的模板」（`head`/`right` 分开写：
    `cfH` 的 `right` 字段是首格之后的部分）。 -/
theorem roundCfg_right (a b c : ℕ) (L : List ΓH) :
    (roundCfg a b c L).head
        = hdOf (List.replicate (a * b + c) hw ++ (hx :: (List.replicate b hw ++ [hz])))
      ∧ (roundCfg a b c L).right
        = tlOf (List.replicate (a * b + c) hw ++ (hx :: (List.replicate b hw ++ [hz]))) := by
  rw [roundCfg_eq]
  generalize hR : (List.replicate (a * b + c) hw
    ++ (hx :: (List.replicate b hw ++ [hz]))) = R
  cases R <;> exact ⟨rfl, rfl⟩

/-- 每轮精确步数。 -/
def roundSteps (a b c : ℕ) : ℕ := mulRoundSteps a b c + dupTSteps (a * b + c) b

theorem mulRoundSteps_eq (a b c : ℕ) :
    mulRoundSteps a b c = PvsNP.MulU.mulSteps a b + 4 * (a * b) + 4 * c + 9 := by
  simp [mulRoundSteps, sepAddSteps, sepSteps, PvsNP.AddU.addSteps]
  ring

/-- **每轮闭式**：`mulSteps a b + 6ab + 6c + 2b + 13`。 -/
theorem roundSteps_eq (a b c : ℕ) :
    roundSteps a b c = PvsNP.MulU.mulSteps a b + 6 * (a * b) + 6 * c + 2 * b + 13 := by
  simp [roundSteps, mulRoundSteps_eq, dupTSteps, PvsNP.TmplReemit.tmplReemitSteps_eq]
  ring

/-! ## 3. 系数表迭代 -/

/-- 累加器序列：`a_{k+1} = a_k * b + c_k`。 -/
def accK (b : ℕ) : List ℕ → ℕ → ℕ
  | [], a => a
  | c :: cs, a => accK b cs (a * b + c)

/-- 左带空白前缀（每轮加 `a_k + b + 2`）。 -/
def blankK (b : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => (a + b + 2) + blankK b cs (a * b + c)

/-- 右带形态。 -/
def rightK (b : ℕ) : List ℕ → ℕ → List ΓH
  | [], a => List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))
  | c :: cs, a => rightK b cs (a * b + c)

/-- `rightK` 的显式形：`hw^{accK} ++ hx :: hw^b ++ [hz]`。 -/
theorem rightK_eq (b : ℕ) (cs : List ℕ) (a : ℕ) :
    rightK b cs a
      = List.replicate (accK b cs a) hw ++ (hx :: (List.replicate b hw ++ [hz])) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => exact ih (a * b + c)

/-- 总步数（逐轮精确步数和）。 -/
def stepsK (b : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => roundSteps a b c + stepsK b cs (a * b + c)

/-- 逐轮 `mulSteps` 之和。 -/
def mulSumK (b : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => PvsNP.MulU.mulSteps a b + mulSumK b cs (a * b + c)

/-- 逐轮累加器之和 `Σ a_k`。 -/
def accSumK (b : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => a + accSumK b cs (a * b + c)

/-- `stepsK` 的闭式：`Σ mulSteps + 6b·Σ a_k + 6·Σ c_k + K(2b+13)`。 -/
theorem stepsK_eq (b : ℕ) (cs : List ℕ) (a : ℕ) :
    stepsK b cs a
      = mulSumK b cs a + 6 * b * accSumK b cs a + 6 * cs.sum
          + cs.length * (2 * b + 13) := by
  induction cs generalizing a with
  | nil => simp [stepsK, mulSumK, accSumK]
  | cons c cs ih =>
    simp [stepsK, mulSumK, accSumK, roundSteps_eq, ih, List.sum_cons, List.length_cons]
    ring

/-! ## 4. 迭代执行（带子级）与终点 -/

/-- 逐轮跑 `roundCfg`，左带前缀当参数往下传。 -/
def iterCfg (b : ℕ) : List ℕ → ℕ → List ΓH → Cfg ℕ ΓH
  | [], a, L => cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))
  | c :: cs, a, L => iterCfg b cs (a * b + c) (roundCfg a b c L).left

/-- **`K` 轮终点（整条带子形态）**。 -/
theorem iterCfg_eq (b : ℕ) (cs : List ℕ) (a : ℕ) (L : List ΓH) :
    iterCfg b cs a L
      = cfH 0 (List.replicate (blankK b cs a) hz ++ L)
          (List.replicate (accK b cs a) hw ++ (hx :: (List.replicate b hw ++ [hz]))) := by
  induction cs generalizing a L with
  | nil => simp [iterCfg, blankK, accK]
  | cons c cs ih =>
    show iterCfg b cs (a * b + c) (roundCfg a b c L).left = _
    rw [roundCfg_left, ih]
    rw [show blankK b (c :: cs) a = (a + b + 2) + blankK b cs (a * b + c) from rfl]
    rw [show accK b (c :: cs) a = accK b cs (a * b + c) from rfl]
    rw [← List.append_assoc, ← List.replicate_add,
      Nat.add_comm (blankK b cs (a * b + c)) (a + b + 2)]

/-- **Horner 一次（系数表 `[c0]`，起点累加器 `c1`）**：
    初值 `c1` 乘一次 `b` 再加 `c0` ⇒ 值 `c0 + c1*b`（正是 `Qfam` 的一次多项式）。 -/
theorem horner_two (c0 c1 b : ℕ) (L : List ΓH) :
    iterCfg b [c0] c1 L
      = cfH 0 (List.replicate (c1 + b + 2) hz ++ L)
          (List.replicate (c0 + c1 * b) hw ++ (hx :: (List.replicate b hw ++ [hz]))) := by
  rw [iterCfg_eq]
  rw [show blankK b [c0] c1 = c1 + b + 2 from rfl]
  rw [show accK b [c0] c1 = c0 + c1 * b from by simp [accK]; omega]

/-- 同上（单轮）总步数。 -/
theorem horner_two_steps (c0 c1 b : ℕ) :
    stepsK b [c0] c1 = roundSteps c1 b c0 := by
  simp [stepsK]

/-- 单轮步数闭式。 -/
theorem horner_two_steps_eq (c0 c1 b : ℕ) :
    stepsK b [c0] c1
      = PvsNP.MulU.mulSteps c1 b + 6 * (c1 * b) + 6 * c0 + 2 * b + 13 := by
  rw [horner_two_steps, roundSteps_eq]

end MulVarHorner
end PvsNP
