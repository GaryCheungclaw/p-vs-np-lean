import PvsNP.AddU

/-!
# D8：Horner 一般骨架 —— 一轮 `acc := acc * n + c` 的串联规格

`D6` 交了 `mulU`（`hw^a ++ [hx] ++ hw^b ↦ hw^{a*b}`），`D8` 上半交了 `addU`
（`hw^p ++ [hx] ++ hw^q ↦ hw^{p+q}`）。本文件把两者串成**一轮** Horner：

```
入口 roundIn a n L   : cfH 0 L (hw^a ++ [hx] ++ hw^n ++ [hz])          -- acc = a, n 的模板
   ↓ mulU（已证，MulU.mulU_run）      mulSteps a n 步
mulOut a n L         : cfH 9 (hz^{a+n+1} ++ L) (hw^{a*n} ++ [hz])
   ↓ 搬运（**假设** htr；`Reemit*` / `DropSeg*` 线的活）   K 步
addIn a n c L        : cfH 0 (hz^{a+n+1} ++ L) (hw^{a*n} ++ [hx] ++ hw^c ++ [hz])
   ↓ addU（已证，AddU.addU_run）      addSteps (a*n) c 步
roundOut a n c L     : cfH 9 (hz :: hz^{a+n+1} ++ L) (hw^{a*n+c} ++ [hz])   -- acc' = a*n + c
```

搬运为什么是「假设」而不是定理：`mulU` 出口的读头停在乘积块首格、右带只有
`hw^{a*n} ++ [hz]`；`addU` 入口要求同一卷带上「乘积块后面还有 `hx ++ hw^c`」，
即读头得走到块尾空白处补写 `hx` 与 `c` 格 `hw`、再把状态置回 `0`。这是一个
`O(a*n + c)` 的简单右行扫描机，但它属于「段搬运」那条线（`Reemit*` / `DropSeg*` /
`TranscodeU` 在做），本轮不重造；所以 `hornerRound_run` 把它写成显式前提 `htr`。
（注意：`n` 的模板每轮都要重发一份 —— `htr` 的假设里 `n` 是由外部提供的常数块，
这样「`n` 固定不动」这件事就落在搬运里。）

## 本轮**不**证的东西

* 整条 `polyEval coeffs n`（多位 Horner 迭代）—— 后面几棒：需要对 `coeffs` 归纳，
  且每轮的 `addIn` 左带 `hz` 前缀会逐轮累积（`d` 轮后 `d` 个额外空白），
  迭代规格要在那里统一处理。
* 步数上界 `O(d · (a*n)²)` 的闭式 —— 需要先有迭代定理。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`。
-/

namespace PvsNP
namespace HornerPoly

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 1. 四个形状（定义即规格） -/

/-- 一轮入口：`acc` 块 × `n` 块。 -/
def roundIn (a n : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz])))

/-- `mulU` 出口：乘积块 `hw^{a*n}`（左带多 `a+n+1` 格空白，同 `mulU` 主定理）。 -/
def mulOut (a n : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 9 (List.replicate (a+n+1) hz ++ L) (List.replicate (a*n) hw ++ [hz])

/-- 搬运之后 `addU` 的入口：乘积块 + `hx` + `c` 块。 -/
def addIn (a n c : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 0 (List.replicate (a+n+1) hz ++ L)
    (List.replicate (a*n) hw ++ (hx :: (List.replicate c hw ++ [hz])))

/-- 一轮出口：`acc*n + c` 块，读头停在块首格。 -/
def roundOut (a n c : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 9 (hz :: (List.replicate (a+n+1) hz ++ L)) (List.replicate (a*n+c) hw ++ [hz])

/-- 步数展开（给迭代那棒用的 simp 引理）。 -/
theorem addSteps_eq (p q : ℕ) : AddU.addSteps p q = 2*(p+q) + 3 := rfl

/-! ## 2. 两个相（各自是已证主定理的逐字特化） -/

/-- 乘法相：`MulU.mulU_run` 的形状化。 -/
theorem mulPhase_run (a n : ℕ) (L : List ΓH) :
    MulU.mulU.run (MulU.mulSteps a n) (roundIn a n L) = mulOut a n L :=
  MulU.mulU_run a n L

/-- 加法相：`AddU.addU_run` 的形状化（左操作数 `a*n`、右操作数 `c`）。 -/
theorem addPhase_run (a n c : ℕ) (L : List ΓH) :
    AddU.addU.run (AddU.addSteps (a*n) c) (addIn a n c L) = roundOut a n c L :=
  AddU.addU_run (a*n) c (List.replicate (a+n+1) hz ++ L)

/-! ## 3. 一轮的串联规格（搬运显式） -/

/-- **`hornerRound_run`**：一轮 `acc := acc * n + c`。
`tr` 是搬运机（任意 TM），`htr` 显式要求它在 `K` 步内把 `mulU` 出口改造成 `addU` 入口。
结论：`addU` 在 `addSteps (a*n) c` 步内交出 `acc*n + c` 块。
整轮总步数 = `mulSteps a n + K + addSteps (a*n) c`（由 `TM.run_add` 可拼）。 -/
theorem hornerRound_run (a n c K : ℕ) (L : List ΓH) (tr : TM ℕ ΓH)
    (htr : tr.run K (MulU.mulU.run (MulU.mulSteps a n) (roundIn a n L))
             = addIn a n c L) :
    AddU.addU.run (AddU.addSteps (a*n) c)
        (tr.run K (MulU.mulU.run (MulU.mulSteps a n) (roundIn a n L)))
      = roundOut a n c L := by
  rw [htr]
  exact addPhase_run a n c L

/-- 同一轮，但搬运直接给成「带子相等」：`T = addIn a n c L`（无机器、无步数）。
把 `htr` 那种机器版换成卷带版时用这条，或跟 `Reemit*` 线的结论对接。 -/
theorem hornerRound_run_of_cfg (a n c : ℕ) (L : List ΓH) (T : Cfg ℕ ΓH)
    (hT : T = addIn a n c L) :
    AddU.addU.run (AddU.addSteps (a*n) c) T = roundOut a n c L := by
  subst hT
  exact addPhase_run a n c L

/-- 一轮出口再右移当下一轮入口：`roundOut` 的左带 `hz :: hz^{a+n+1} ++ L` 恰好是
下一轮 `mulU` 的 `L` 位（下一轮要把 `acc'` 与重新发出的 `n` 模板用 `hx` 连起来，
那一步也在搬运里）。这条只是把形状对齐，便于迭代那棒引用。 -/
theorem roundOut_shape (a n c : ℕ) (L : List ΓH) :
    roundOut a n c L
      = cfH 9 (hz :: (List.replicate (a+n+1) hz ++ L)) (List.replicate (a*n+c) hw ++ [hz]) :=
  rfl

end HornerPoly
end PvsNP
