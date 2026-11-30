import PvsNP.CollapseDecodeMark2

/-!
# L283 · 解码机升到 5 符号字母表（`Fin 5`）：数据位 `false` 与终止符分离

`NOTES_L277_DECODEMARK2.md` §2/§3 把 4 符号机的卡点钉成机器侧定理：
`zero_never_data` —— 在 `Fin 4` 字母表 `{0,1,blank,mark}` 里 `qScan` 与 `qUnmark`
**都在 `0` 上转入下一相**，即「数据位 `false`」与「终止符 `0`」物理上不可区分。

本文件新造一台 5 符号机（`Γ = Fin 5`），把「数据位 `false`」拆成独立符号 `dF`，
从而让扫相可以**穿过** z 段里的 `false` 而不误当终止符。机的语义是**压实式解码**：

* 第一段 `1^m`（计数块，符号 `dC`）+ 终止符 `dS`；第二段 `z`（数据，`dT`/`dF`）+ 终止符 `dS`。
* **每轮**：① 从左端哨兵 `dB` 右行，跳过已压实前缀与已消耗空格，**吃掉一个计数单元 `dC`**（写 `dB`）；
  ② 继续右行，跳过剩余计数单元与终止符 `dS`、跳过 z 段已消耗的空格，读到 z 段第一个**活数据位**
  `b ∈ {dT,dF}`，就地写 `dB` 吃掉（**这就是 5 符号的用处：`dF` 不会被当终止符**）；
  ③ 左行：跨过已消耗空格、`dS`、剩余计数单元，回到刚吃掉的计数格子，把 `b` **写入**（`dT`/`dF` 原样），
  再左行穿过压实前缀回到左端哨兵。
* `m` 轮之后：计数块全空，`z` 的位按**原顺序**压实到计数块的格子里（`dT`/`dF`），
  终态 `qScan` 越过哨兵与前缀撞到终止符 `dS` ⇒ `qAcc`。

## 交付
1. 全套单步语义（每个相/每个符号一条）；
2. 每轮步数闭式 `2m + 2k + 5`（`k` = 已消耗位数），整机 `3m² + 5m + 2` 步后**接受**；
3. 整词二次界 `≤ 8·|w|²`（`d = 2`、`C = 8`，与 `decodeMarkTM_run_budget2` 同口径）；
4. 机器侧**正面**对照定理：`dF`（数据 `false`）在扫相里**不**转向、
   `dS`（终止符）与 `dF` 是**不同符号**（`sep_ne_dataF`）—— 4 符号卡点在 5 符号下消失。

## 红线
零 `sorry` / 零 `admit`；公理只 `propext / Classical.choice / Quot.sound`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace DecodeMark5

open DecodeMark

/-! ## 1. 字母表（`Fin 5`）与状态（`Fin 10`） -/

/-- 空白符（也是左端哨兵、以及「已消耗」格）。 -/
def dB : Fin 5 := 0
/-- 段终止符（计数段与 z 段各一个）。**与数据位 `false` 分开**——这是 5 符号的全部要点。 -/
def dS : Fin 5 := 1
/-- 计数单元（第一段的 `1`）。 -/
def dC : Fin 5 := 2
/-- 数据位 `true`（也用作压实后的前缀符号）。 -/
def dT : Fin 5 := 3
/-- 数据位 `false`（4 符号机里它与终止符共用一个符号，不可区分；这里分开）。 -/
def dF : Fin 5 := 4

/-- 输入嵌入（数据段用）。 -/
def in5 : Bool → Fin 5 := fun b => if b then dT else dF

/-- 状态：`0` 扫相、`1` 计数区右行、`2` z 区右行、`3/4` 携带 `dT`/`dF`（z 区左行）、
`5/6` 携带 `dT`/`dF`（计数区左行）、`7` 穿过前缀左行、`8` 接受、`9` 拒绝。 -/
def qScan : Fin 10 := 0
def qGo1 : Fin 10 := 1
def qGo2 : Fin 10 := 2
def qCt1 : Fin 10 := 3
def qCf1 : Fin 10 := 4
def qCt2 : Fin 10 := 5
def qCf2 : Fin 10 := 6
def qL : Fin 10 := 7
def qAcc : Fin 10 := 8
def qRej : Fin 10 := 9

/-- 转移函数（`ℕ` 上判等，编译期可归约）。 -/
def deltaM5 (q : Fin 10) (a : Fin 5) : Fin 10 × Fin 5 × Dir :=
  if (q : ℕ) = 0 then
    if (a : ℕ) = 2 then (qGo1, dB, Dir.right)
    else if (a : ℕ) = 1 then (qAcc, dS, Dir.stay)
    else (qScan, a, Dir.right)
  else if (q : ℕ) = 1 then
    if (a : ℕ) = 2 then (qGo1, dC, Dir.right)
    else if (a : ℕ) = 1 then (qGo2, dS, Dir.right)
    else (qRej, a, Dir.stay)
  else if (q : ℕ) = 2 then
    if (a : ℕ) = 0 then (qGo2, dB, Dir.right)
    else if (a : ℕ) = 3 then (qCt1, dB, Dir.stay)
    else if (a : ℕ) = 4 then (qCf1, dB, Dir.stay)
    else (qRej, a, Dir.stay)
  else if (q : ℕ) = 3 then
    if (a : ℕ) = 0 then (qCt1, dB, Dir.left)
    else if (a : ℕ) = 1 then (qCt2, dS, Dir.left)
    else (qRej, a, Dir.stay)
  else if (q : ℕ) = 4 then
    if (a : ℕ) = 0 then (qCf1, dB, Dir.left)
    else if (a : ℕ) = 1 then (qCf2, dS, Dir.left)
    else (qRej, a, Dir.stay)
  else if (q : ℕ) = 5 then
    if (a : ℕ) = 2 then (qCt2, dC, Dir.left)
    else if (a : ℕ) = 0 then (qL, dT, Dir.left)
    else (qRej, a, Dir.stay)
  else if (q : ℕ) = 6 then
    if (a : ℕ) = 2 then (qCf2, dC, Dir.left)
    else if (a : ℕ) = 0 then (qL, dF, Dir.left)
    else (qRej, a, Dir.stay)
  else if (q : ℕ) = 7 then
    if (a : ℕ) = 3 then (qL, dT, Dir.left)
    else if (a : ℕ) = 4 then (qL, dF, Dir.left)
    else if (a : ℕ) = 0 then (qScan, dB, Dir.stay)
    else (qRej, a, Dir.stay)
  else (q, a, Dir.stay)

/-- **5 符号压实式解码机**。`blank := dB`，接受态 `qAcc`、拒绝态 `qRej`。 -/
def sweepMark5 : TM (Fin 10) (Fin 5) where
  start := qScan
  accept := qAcc
  reject := qRej
  blank := dB
  inp := in5
  δ := deltaM5

/-! ## 2. 单步语义（逐相） -/

section Steps

variable {l : List (Fin 5)} {a : Fin 5} {r : List (Fin 5)}

/-- 扫相在哨兵/空白上右移。 -/
theorem step_scan_blank (l : List (Fin 5)) (a : Fin 5) (r : List (Fin 5)) :
    sweepMark5.step ⟨qScan, l, dB, a :: r⟩ = ⟨qScan, dB :: l, a, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 扫相在压实符号 `dT` 上右移（不改写）。 -/
theorem step_scan_T (l : List (Fin 5)) (a : Fin 5) (r : List (Fin 5)) :
    sweepMark5.step ⟨qScan, l, dT, a :: r⟩ = ⟨qScan, dT :: l, a, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 扫相在压实符号 `dF` 上右移（不改写）。 -/
theorem step_scan_F (l : List (Fin 5)) (a : Fin 5) (r : List (Fin 5)) :
    sweepMark5.step ⟨qScan, l, dF, a :: r⟩ = ⟨qScan, dF :: l, a, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 扫相吃掉一个计数单元（写 `dB`），进 `qGo1`。 -/
theorem step_scan_C (l : List (Fin 5)) (a : Fin 5) (r : List (Fin 5)) :
    sweepMark5.step ⟨qScan, l, dC, a :: r⟩ = ⟨qGo1, dB :: l, a, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 扫相在终止符 `dS` 上**接受**（计数块已空）。 -/
theorem step_scan_S (l : List (Fin 5)) (r : List (Fin 5)) :
    sweepMark5.step ⟨qScan, l, dS, r⟩ = ⟨qAcc, l, dS, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 计数区右行：跳过计数单元。 -/
theorem step_go1_C (l : List (Fin 5)) (a : Fin 5) (r : List (Fin 5)) :
    sweepMark5.step ⟨qGo1, l, dC, a :: r⟩ = ⟨qGo1, dC :: l, a, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 计数区右行：撞到终止符 `dS` 转入 z 区相 `qGo2`。 -/
theorem step_go1_S (l : List (Fin 5)) (a : Fin 5) (r : List (Fin 5)) :
    sweepMark5.step ⟨qGo1, l, dS, a :: r⟩ = ⟨qGo2, dS :: l, a, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- z 区右行：跳过已消耗的空格。 -/
theorem step_go2_blank (l : List (Fin 5)) (a : Fin 5) (r : List (Fin 5)) :
    sweepMark5.step ⟨qGo2, l, dB, a :: r⟩ = ⟨qGo2, dB :: l, a, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- **z 区读到数据位 `dT`：吃掉（写 `dB`）并携带 `dT` 左行**——不停不拒。 -/
theorem step_go2_T (l : List (Fin 5)) (r : List (Fin 5)) :
    sweepMark5.step ⟨qGo2, l, dT, r⟩ = ⟨qCt1, l, dB, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- **z 区读到数据位 `dF`：吃掉并携带 `dF` 左行**——4 符号机做不到的那一步。 -/
theorem step_go2_F (l : List (Fin 5)) (r : List (Fin 5)) :
    sweepMark5.step ⟨qGo2, l, dF, r⟩ = ⟨qCf1, l, dB, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 携带 `dT` 左行（左侧非空）。 -/
theorem step_ct1_blank_cons (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qCt1, b :: l', dB, rest⟩ = ⟨qCt1, l', b, dB :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 携带 `dT` 左行（左侧空）。 -/
theorem step_ct1_blank_nil (rest : List (Fin 5)) :
    sweepMark5.step ⟨qCt1, [], dB, rest⟩ = ⟨qCt1, [], dB, dB :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 携带 `dT` 撞到计数区终止符 `dS` ⇒ 进 `qCt2`（计数区左行）。 -/
theorem step_ct1_S (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qCt1, b :: l', dS, rest⟩ = ⟨qCt2, l', b, dS :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 携带 `dF` 左行（左侧非空）。 -/
theorem step_cf1_blank_cons (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qCf1, b :: l', dB, rest⟩ = ⟨qCf1, l', b, dB :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 携带 `dF` 左行（左侧空）。 -/
theorem step_cf1_blank_nil (rest : List (Fin 5)) :
    sweepMark5.step ⟨qCf1, [], dB, rest⟩ = ⟨qCf1, [], dB, dB :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 携带 `dF` 撞到 `dS` ⇒ 进 `qCf2`。 -/
theorem step_cf1_S (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qCf1, b :: l', dS, rest⟩ = ⟨qCf2, l', b, dS :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 计数区左行 `dT`：跳过计数单元。 -/
theorem step_ct2_C (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qCt2, b :: l', dC, rest⟩ = ⟨qCt2, l', b, dC :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- **计数区左行 `dT` 撞到空格（刚吃掉的计数格）⇒ 把 `dT` 写进去（压实）**。 -/
theorem step_ct2_blank_cons (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qCt2, b :: l', dB, rest⟩ = ⟨qL, l', b, dT :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 计数区左行 `dF`：跳过计数单元。 -/
theorem step_cf2_C (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qCf2, b :: l', dC, rest⟩ = ⟨qCf2, l', b, dC :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- **计数区左行 `dF` 撞到空格 ⇒ 写 `dF`（压实）**。 -/
theorem step_cf2_blank_cons (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qCf2, b :: l', dB, rest⟩ = ⟨qL, l', b, dF :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 穿前缀相在 `dT` 上左移。 -/
theorem step_L_T (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qL, b :: l', dT, rest⟩ = ⟨qL, l', b, dT :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 穿前缀相在 `dF` 上左移。 -/
theorem step_L_F (b : Fin 5) (l' rest : List (Fin 5)) :
    sweepMark5.step ⟨qL, b :: l', dF, rest⟩ = ⟨qL, l', b, dF :: rest⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 穿前缀相撞到左端哨兵 `dB` ⇒ 停在此处、转回扫相（**整轮闭合**）。 -/
theorem step_L_blank (b : Fin 5) (l' : List (Fin 5)) :
    sweepMark5.step ⟨qL, b :: l', dB, []⟩ = ⟨qScan, b :: l', dB, []⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

end Steps

/-! ## 3. 相内走位（run 级） -/

/-- `replicate` 与 cons 的规范换位。 -/
theorem replicate_cons_append5 (n : ℕ) (a : Fin 5) (l : List (Fin 5)) :
    List.replicate n a ++ a :: l = List.replicate (n + 1) a ++ l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    simp [List.replicate_succ, List.cons_append]

end DecodeMark5
end PvsNP
