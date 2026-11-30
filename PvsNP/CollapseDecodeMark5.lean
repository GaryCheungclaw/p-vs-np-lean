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

/-! ## 4. 相位级行走（`run` 级，一相一条） -/

/-- 单步是 `run 1` 的定义展开。 -/
theorem run_one5 (c : Cfg (Fin 10) (Fin 5)) : sweepMark5.run 1 c = sweepMark5.step c := rfl

/-- 两步是两次 `step`。 -/
theorem run_two5 (c : Cfg (Fin 10) (Fin 5)) :
    sweepMark5.run 2 c = sweepMark5.step (sweepMark5.step c) := rfl

/-- 全 `a` 列表的换位：`a :: (T ++ X) = T ++ a :: X`。 -/
theorem cons_append_swap (a : Fin 5) (T : List (Fin 5)) (hT : ∀ b ∈ T, b = a)
    (X : List (Fin 5)) : a :: (T ++ X) = T ++ a :: X := by
  induction T with
  | nil => rfl
  | cons y ys ih =>
    have hy : y = a := hT y List.mem_cons_self
    have hys : ∀ b ∈ ys, b = a := fun b hb => hT b (List.mem_cons_of_mem y hb)
    subst hy
    simp only [List.cons_append]
    rw [ih hys]

/-- 全 `a` 列表等于等长 `replicate`。 -/
theorem eq_replicate_of_all (a : Fin 5) (T : List (Fin 5)) (hT : ∀ b ∈ T, b = a) :
    T = List.replicate T.length a := by
  induction T with
  | nil => rfl
  | cons y ys ih =>
    have hy : y = a := hT y List.mem_cons_self
    have hys : ∀ b ∈ ys, b = a := fun b hb => hT b (List.mem_cons_of_mem y hb)
    subst hy
    rw [List.length_cons, List.replicate_succ, ← ih hys]

/-- **扫相右行走过压实前缀**（领头格已在 `qScan` 且其右为前缀 `P`）：
    `|P|+1` 步后头落到前缀后那个格子上，前缀被搬到左带（反转）。 -/
theorem run_scan_cons (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF) :
    ∀ (q : Fin 5), (q = dT ∨ q = dF) → ∀ (L : List (Fin 5)) (a : Fin 5) (rest : List (Fin 5)),
      sweepMark5.run (P.length + 1) ⟨qScan, L, q, P ++ a :: rest⟩
        = ⟨qScan, (q :: P).reverse ++ L, a, rest⟩ := by
  induction P with
  | nil =>
    intro q hq L a rest
    rw [List.length_nil, Nat.zero_add, run_one5]
    rcases hq with h | h
    · simp [h, step_scan_T]
    · simp [h, step_scan_F]
  | cons y ys ih =>
    intro q hq L a rest
    have hy : y = dT ∨ y = dF := hP y List.mem_cons_self
    have hys : ∀ z ∈ ys, z = dT ∨ z = dF := fun z hz => hP z (List.mem_cons_of_mem y hz)
    rw [List.length_cons]
    have hsplit : ys.length + 1 + 1 = 1 + (ys.length + 1) := by omega
    rw [hsplit, TM.run_add sweepMark5 1 (ys.length + 1)]
    simp only [List.cons_append, run_one5]
    rcases hq with h | h
    · rw [h, step_scan_T, ih hys y hy (dT :: L) a rest]
      simp [List.reverse_cons, List.append_assoc]
    · rw [h, step_scan_F, ih hys y hy (dF :: L) a rest]
      simp [List.reverse_cons, List.append_assoc]

/-- **扫相从头（左端哨兵 `dB`）右行走过压实前缀**：`|P|+1` 步后头落到前缀后的格子。 -/
theorem run_scan_dB (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF)
    (L : List (Fin 5)) (a : Fin 5) (rest : List (Fin 5)) :
    sweepMark5.run (P.length + 1) ⟨qScan, L, dB, P ++ a :: rest⟩
      = ⟨qScan, P.reverse ++ (dB :: L), a, rest⟩ := by
  cases P with
  | nil => rw [List.length_nil, Nat.zero_add, run_one5]; exact step_scan_blank L a rest
  | cons p P' =>
    have hp : p = dT ∨ p = dF := hP p List.mem_cons_self
    have hP' : ∀ z ∈ P', z = dT ∨ z = dF := fun z hz => hP z (List.mem_cons_of_mem p hz)
    rw [List.length_cons]
    have hsplit : P'.length + 1 + 1 = 1 + (P'.length + 1) := by omega
    rw [hsplit, TM.run_add sweepMark5 1 (P'.length + 1)]
    simp only [List.cons_append, run_one5]
    rw [step_scan_blank, run_scan_cons P' hP' p hp (dB :: L) a rest]

/-- **计数区右行**：跳过 `|T|` 个计数单元、跨过终止符 `dS`，头落到 z 段首个已消耗格（`dB`）。
    步数 `|T|+2`（含当前格那个计数单元）。 -/
theorem run_go1_cons (T : List (Fin 5)) (hT : ∀ a ∈ T, a = dC) :
    ∀ (L : List (Fin 5)) (a : Fin 5) (rest : List (Fin 5)),
      sweepMark5.run (T.length + 2) ⟨qGo1, L, dC, T ++ dS :: a :: rest⟩
        = ⟨qGo2, dS :: (List.replicate T.length dC ++ dC :: L), a, rest⟩ := by
  induction T with
  | nil =>
    intro L a rest
    rw [List.length_nil, Nat.zero_add, run_two5]
    simp [step_go1_C, step_go1_S]
  | cons x xs ih =>
    intro L a rest
    have hx : x = dC := hT x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z = dC := fun z hz => hT z (List.mem_cons_of_mem x hz)
    subst hx
    rw [List.length_cons]
    have hsplit : xs.length + 1 + 2 = 1 + (xs.length + 2) := by omega
    rw [hsplit, TM.run_add sweepMark5 1 (xs.length + 2)]
    simp only [List.cons_append, run_one5]
    rw [step_go1_C, ih hxs (dC :: L) a rest, replicate_cons_append5]

/-- **z 区右行（通用）**：跳过 `|Z|+1` 个已消耗空白、吃掉首个活数据位 `b`，转入携带态 `q1`。
    步数 `|Z|+2`。 -/
theorem run_go2_gen (q1 : Fin 10) (b : Fin 5)
    (hSkip : ∀ (l : List (Fin 5)) (a : Fin 5) (r : List (Fin 5)),
      sweepMark5.step ⟨qGo2, l, dB, a :: r⟩ = ⟨qGo2, dB :: l, a, r⟩)
    (hEat : ∀ (l r : List (Fin 5)), sweepMark5.step ⟨qGo2, l, b, r⟩ = ⟨q1, l, dB, r⟩)
    (Z : List (Fin 5)) (hZ : ∀ a ∈ Z, a = dB) :
    ∀ (L : List (Fin 5)) (Zr : List (Fin 5)),
      sweepMark5.run (Z.length + 2) ⟨qGo2, L, dB, Z ++ b :: Zr⟩
        = ⟨q1, dB :: (List.replicate Z.length dB ++ L), dB, Zr⟩ := by
  induction Z with
  | nil =>
    intro L Zr
    rw [List.length_nil, Nat.zero_add, run_two5, List.nil_append, hSkip, hEat]
    simp
  | cons x xs ih =>
    intro L Zr
    have hx : x = dB := hZ x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z = dB := fun z hz => hZ z (List.mem_cons_of_mem x hz)
    subst hx
    rw [List.length_cons]
    have hsplit : xs.length + 1 + 2 = 1 + (xs.length + 2) := by omega
    rw [hsplit, TM.run_add sweepMark5 1 (xs.length + 2)]
    simp only [List.cons_append, run_one5]
    rw [hSkip, ih hxs (dB :: L) Zr, replicate_cons_append5]

/-- `dT` 分支的 `run_go2_gen`。 -/
theorem run_go2_cons_T (Z : List (Fin 5)) (hZ : ∀ a ∈ Z, a = dB) (L Zr : List (Fin 5)) :
    sweepMark5.run (Z.length + 2) ⟨qGo2, L, dB, Z ++ dT :: Zr⟩
      = ⟨qCt1, dB :: (List.replicate Z.length dB ++ L), dB, Zr⟩ :=
  run_go2_gen qCt1 dT step_go2_blank step_go2_T Z hZ L Zr

/-- `dF` 分支的 `run_go2_gen`。 -/
theorem run_go2_cons_F (Z : List (Fin 5)) (hZ : ∀ a ∈ Z, a = dB) (L Zr : List (Fin 5)) :
    sweepMark5.run (Z.length + 2) ⟨qGo2, L, dB, Z ++ dF :: Zr⟩
      = ⟨qCf1, dB :: (List.replicate Z.length dB ++ L), dB, Zr⟩ :=
  run_go2_gen qCf1 dF step_go2_blank step_go2_F Z hZ L Zr

/-- **携带相左行（通用）**：越过 `|Zp|` 个已消耗空白、跨终止符 `dS`，头落到计数区最右格。
    步数 `|Zp|+2`。 -/
theorem run_ct1_gen (q1 q2 : Fin 10)
    (hB : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q1, b :: l', dB, rest⟩ = ⟨q1, l', b, dB :: rest⟩)
    (hS : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q1, b :: l', dS, rest⟩ = ⟨q2, l', b, dS :: rest⟩)
    (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB) (c : Fin 5) (Cnt' R : List (Fin 5)) :
    sweepMark5.run (Zp.length + 2) ⟨q1, Zp ++ dS :: c :: Cnt', dB, R⟩
      = ⟨q2, Cnt', c, dS :: (List.replicate Zp.length dB ++ dB :: R)⟩ := by
  induction Zp generalizing R with
  | nil =>
    rw [List.length_nil, Nat.zero_add, run_two5, List.nil_append, hB, hS]
    simp
  | cons x xs ih =>
    have hx : x = dB := hZp x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z = dB := fun z hz => hZp z (List.mem_cons_of_mem x hz)
    subst hx
    rw [List.length_cons]
    have hsplit : xs.length + 1 + 2 = 1 + (xs.length + 2) := by omega
    rw [hsplit, TM.run_add sweepMark5 1 (xs.length + 2)]
    simp only [List.cons_append, run_one5]
    rw [hB, ih hxs (dB :: R), replicate_cons_append5]

/-- `dT` 分支（`qCt1 → qCt2`）。 -/
theorem run_ct1_cons_T (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB)
    (c : Fin 5) (Cnt' R : List (Fin 5)) :
    sweepMark5.run (Zp.length + 2) ⟨qCt1, Zp ++ dS :: c :: Cnt', dB, R⟩
      = ⟨qCt2, Cnt', c, dS :: (List.replicate Zp.length dB ++ dB :: R)⟩ :=
  run_ct1_gen qCt1 qCt2 step_ct1_blank_cons step_ct1_S Zp hZp c Cnt' R

/-- `dF` 分支（`qCf1 → qCf2`）。 -/
theorem run_ct1_cons_F (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB)
    (c : Fin 5) (Cnt' R : List (Fin 5)) :
    sweepMark5.run (Zp.length + 2) ⟨qCf1, Zp ++ dS :: c :: Cnt', dB, R⟩
      = ⟨qCf2, Cnt', c, dS :: (List.replicate Zp.length dB ++ dB :: R)⟩ :=
  run_ct1_gen qCf1 qCf2 step_cf1_blank_cons step_cf1_S Zp hZp c Cnt' R

/-- **计数区左行 + 压实写入（通用）**：越过 `|W|` 个剩余计数单元，把携带位 `w` 写进刚吃掉的格。
    步数 `|W|+2`。 -/
theorem run_ct2_gen (q2 : Fin 10) (w : Fin 5)
    (hC : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q2, b :: l', dC, rest⟩ = ⟨q2, l', b, dC :: rest⟩)
    (hB : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q2, b :: l', dB, rest⟩ = ⟨qL, l', b, w :: rest⟩)
    (W : List (Fin 5)) (hW : ∀ a ∈ W, a = dC) (pl : Fin 5) (Prest R : List (Fin 5)) :
    sweepMark5.run (W.length + 2) ⟨q2, W ++ dB :: pl :: Prest, dC, R⟩
      = ⟨qL, Prest, pl, w :: (List.replicate (W.length + 1) dC ++ R)⟩ := by
  induction W generalizing R with
  | nil =>
    rw [List.length_nil, Nat.zero_add, run_two5, List.nil_append, hC, hB]
    simp
  | cons x xs ih =>
    have hx : x = dC := hW x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z = dC := fun z hz => hW z (List.mem_cons_of_mem x hz)
    subst hx
    rw [List.length_cons]
    have hsplit : xs.length + 1 + 2 = 1 + (xs.length + 2) := by omega
    rw [hsplit, TM.run_add sweepMark5 1 (xs.length + 2)]
    simp only [List.cons_append, run_one5]
    rw [hC, ih hxs (dC :: R), replicate_cons_append5]

/-- `dT` 分支（`qCt2`，写回 `dT`）。 -/
theorem run_ct2_cons_T (W : List (Fin 5)) (hW : ∀ a ∈ W, a = dC)
    (pl : Fin 5) (Prest R : List (Fin 5)) :
    sweepMark5.run (W.length + 2) ⟨qCt2, W ++ dB :: pl :: Prest, dC, R⟩
      = ⟨qL, Prest, pl, dT :: (List.replicate (W.length + 1) dC ++ R)⟩ :=
  run_ct2_gen qCt2 dT step_ct2_C step_ct2_blank_cons W hW pl Prest R

/-- `dF` 分支（`qCf2`，写回 `dF`）。 -/
theorem run_ct2_cons_F (W : List (Fin 5)) (hW : ∀ a ∈ W, a = dC)
    (pl : Fin 5) (Prest R : List (Fin 5)) :
    sweepMark5.run (W.length + 2) ⟨qCf2, W ++ dB :: pl :: Prest, dC, R⟩
      = ⟨qL, Prest, pl, dF :: (List.replicate (W.length + 1) dC ++ R)⟩ :=
  run_ct2_gen qCf2 dF step_cf2_C step_cf2_blank_cons W hW pl Prest R

/-- **穿前缀相左行**（`qL`）：越过前缀 `Prest`、撞到左端哨兵 `dB` 停住转 `qScan`。
    步数 `|Prest|+2`。 -/
theorem run_L_gen (Prest : List (Fin 5)) (hPrest : ∀ a ∈ Prest, a = dT ∨ a = dF) :
    ∀ (pl : Fin 5), (pl = dT ∨ pl = dF) → ∀ (R : List (Fin 5)),
      sweepMark5.run (Prest.length + 2) ⟨qL, Prest ++ [dB], pl, R⟩
        = ⟨qScan, [], dB, (pl :: Prest).reverse ++ R⟩ := by
  induction Prest with
  | nil =>
    intro pl hpl R
    rw [List.length_nil, Nat.zero_add, run_two5, List.nil_append]
    rcases hpl with h | h
    · rw [h, step_L_T]; rfl
    · rw [h, step_L_F]; rfl
  | cons y ys ih =>
    intro pl hpl R
    have hy : y = dT ∨ y = dF := hPrest y List.mem_cons_self
    have hys : ∀ z ∈ ys, z = dT ∨ z = dF := fun z hz => hPrest z (List.mem_cons_of_mem y hz)
    rw [List.length_cons]
    have hsplit : ys.length + 1 + 2 = 1 + (ys.length + 2) := by omega
    rw [hsplit, TM.run_add sweepMark5 1 (ys.length + 2)]
    simp only [List.cons_append, run_one5]
    rcases hpl with hp | hp
    · rw [hp, step_L_T, ih hys y hy (dT :: R)]
      simp [List.reverse_cons, List.append_assoc]
    · rw [hp, step_L_F, ih hys y hy (dF :: R)]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 5. 整轮（配对循环） -/

/-- `a :: (1^n a ++ X) = 1^(n+1) a ++ X`。 -/
theorem cons_replicate_shift (n : ℕ) (a : Fin 5) (X : List (Fin 5)) :
    a :: (List.replicate n a ++ X) = List.replicate (n + 1) a ++ X := by
  rw [← List.cons_append, ← List.replicate_succ]

/-- `1^n a ++ a :: X = a :: (1^n a ++ X)`。 -/
theorem replicate_rot (n : ℕ) (a : Fin 5) (X : List (Fin 5)) :
    List.replicate n a ++ a :: X = a :: (List.replicate n a ++ X) := by
  rw [replicate_cons_append5, List.replicate_succ, List.cons_append]

set_option maxHeartbeats 1000000 in
/-- **整轮（通用）**：压实前缀 `P`（长 `k ≥ 1`）、z 段已消耗 `Zp`（长 `k`、全 `dB`）、
    计数段还剩 `dC :: (t :: Tr)`、z 段首个活位 `dT`。一轮把 `dT` 搬进计数段、吃掉该 z 位：
    步数 `4|P| + 2|t::Tr| + 8`。 -/
theorem round5_step_gen (bb : Fin 5) (q1 q2 : Fin 10) (w : Fin 5)
    (hEat : ∀ (l r : List (Fin 5)), sweepMark5.step ⟨qGo2, l, bb, r⟩ = ⟨q1, l, dB, r⟩)
    (hC1B : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q1, b :: l', dB, rest⟩ = ⟨q1, l', b, dB :: rest⟩)
    (hC1S : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q1, b :: l', dS, rest⟩ = ⟨q2, l', b, dS :: rest⟩)
    (hC2C : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q2, b :: l', dC, rest⟩ = ⟨q2, l', b, dC :: rest⟩)
    (hC2B : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q2, b :: l', dB, rest⟩ = ⟨qL, l', b, w :: rest⟩)
    (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF) (hPne : P ≠ [])
    (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB) (hlen : Zp.length = P.length)
    (t : Fin 5) (ht : t = dC) (Tr : List (Fin 5)) (hTr : ∀ a ∈ Tr, a = dC)
    (Zr tl : List (Fin 5)) :
    sweepMark5.run (4 * P.length + 2 * (Tr.length + 1) + 8)
      ⟨qScan, [], dB,
        P ++ (dC :: ((t :: Tr) ++ (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl)))))))⟩
      = ⟨qScan, [], dB,
        (P ++ [w]) ++ ((t :: Tr) ++ (dS :: ((Zp ++ (dB :: (Zr ++ (dS :: tl)))))))⟩ := by
  have hrv : P.reverse ≠ [] := by
    intro h; rw [List.reverse_eq_nil_iff] at h; exact hPne h
  obtain ⟨pl, Prest, hPrest⟩ : ∃ pl Prest, P.reverse = pl :: Prest := by
    cases h : P.reverse with
    | nil => exact absurd h hrv
    | cons pl Prest => exact ⟨pl, Prest, rfl⟩
  have hP_rev : (pl :: Prest).reverse = P := by rw [← hPrest, List.reverse_reverse]
  have hpl : pl = dT ∨ pl = dF := by
    refine hP pl ?_
    rw [← List.mem_reverse, hPrest]
    exact List.mem_cons_self
  have hPrest_all : ∀ a ∈ Prest, a = dT ∨ a = dF := by
    intro a ha
    refine hP a ?_
    rw [← List.mem_reverse, hPrest]
    exact List.mem_cons_of_mem pl ha
  have hPrlen : Prest.length + 1 = P.length := by
    have h2 : (pl :: Prest).length = P.reverse.length := by rw [hPrest]
    simp only [List.length_cons] at h2
    rw [List.length_reverse] at h2
    omega
  have hZlen : 1 ≤ Zp.length := by omega
  obtain ⟨z, Zs, hZpe⟩ : ∃ z Zs, Zp = z :: Zs := by
    cases h : Zp with
    | nil => rw [h] at hZlen; exact absurd hZlen (by simp)
    | cons z Zs => exact ⟨z, Zs, rfl⟩
  have hz : z = dB := by
    refine hZp z ?_
    rw [hZpe]; exact List.mem_cons_self
  have hZs : ∀ a ∈ Zs, a = dB := by
    intro a ha
    refine hZp a ?_
    rw [hZpe]; exact List.mem_cons_of_mem z ha
  have hZslen : Zs.length + 1 = Zp.length := by rw [hZpe]; simp
  have hZw : List.replicate Zp.length dB = Zp := (eq_replicate_of_all dB Zp hZp).symm
  have hTrw : List.replicate Tr.length dC = Tr := (eq_replicate_of_all dC Tr hTr).symm
  clear hTrw
  have step1 : sweepMark5.run (P.length + 1)
      ⟨qScan, [], dB, P ++ (dC :: ((t :: Tr) ++ (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl)))))))⟩
      = ⟨qScan, P.reverse ++ [dB], dC, (t :: Tr) ++ (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl)))))⟩ :=
    run_scan_dB P hP [] dC ((t :: Tr) ++ (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl))))))
  have step2 : sweepMark5.run 1
      ⟨qScan, P.reverse ++ [dB], dC, (t :: Tr) ++ (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl)))))⟩
      = ⟨qGo1, dB :: (P.reverse ++ [dB]), t,
          Tr ++ (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl)))))⟩ := by
    rw [run_one5]
    simp only [List.cons_append]
    rw [step_scan_C]
  have step3 : sweepMark5.run (Tr.length + 2)
      ⟨qGo1, dB :: (P.reverse ++ [dB]), t,
        Tr ++ (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl)))))⟩
      = ⟨qGo2, dS :: (List.replicate Tr.length dC ++ (dC :: (dB :: (P.reverse ++ [dB])))),
          z, Zs ++ (bb :: (Zr ++ (dS :: tl)))⟩ := by
    rw [hZpe, List.cons_append, ht]
    exact run_go1_cons Tr hTr (dB :: (P.reverse ++ [dB])) z (Zs ++ (bb :: (Zr ++ (dS :: tl))))
  have step4 : sweepMark5.run (Zs.length + 2)
      ⟨qGo2, dS :: (List.replicate Tr.length dC ++ (dC :: (dB :: (P.reverse ++ [dB])))),
        z, Zs ++ (bb :: (Zr ++ (dS :: tl)))⟩
      = ⟨q1, dB :: (List.replicate Zs.length dB ++
          (dS :: (List.replicate Tr.length dC ++ (dC :: (dB :: (P.reverse ++ [dB])))))),
        dB, Zr ++ (dS :: tl)⟩ := by
    rw [hz]
    exact run_go2_gen q1 bb step_go2_blank hEat Zs hZs
      (dS :: (List.replicate Tr.length dC ++ (dC :: (dB :: (P.reverse ++ [dB])))))
      (Zr ++ (dS :: tl))
  have step5 : sweepMark5.run (Zp.length + 2)
      ⟨q1, dB :: (List.replicate Zs.length dB ++
          (dS :: (List.replicate Tr.length dC ++ (dC :: (dB :: (P.reverse ++ [dB])))))),
        dB, Zr ++ (dS :: tl)⟩
      = ⟨q2, List.replicate Tr.length dC ++ (dB :: (P.reverse ++ [dB])), dC,
        dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl))))⟩ := by
    have hL : dB :: (List.replicate Zs.length dB ++
        (dS :: (List.replicate Tr.length dC ++ (dC :: (dB :: (P.reverse ++ [dB]))))))
        = List.replicate Zp.length dB ++
          (dS :: (dC :: (List.replicate Tr.length dC ++ (dB :: (P.reverse ++ [dB]))))) := by
      rw [cons_replicate_shift, hZslen, replicate_rot]
    rw [hL]
    have hh := run_ct1_gen q1 q2 hC1B hC1S Zp hZp dC
      (List.replicate Tr.length dC ++ (dB :: (P.reverse ++ [dB]))) (Zr ++ (dS :: tl))
    simpa [hZw] using hh
  have step6 : sweepMark5.run (Tr.length + 2)
      ⟨q2, List.replicate Tr.length dC ++ (dB :: (P.reverse ++ [dB])), dC,
        dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl))))⟩
      = ⟨qL, Prest ++ [dB], pl, w :: (List.replicate (Tr.length + 1) dC ++
          (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl))))))⟩ := by
    rw [hPrest, List.cons_append]
    have hh := run_ct2_gen q2 w hC2C hC2B (List.replicate Tr.length dC)
      (fun a ha => (List.mem_replicate.mp ha).2) pl (Prest ++ [dB])
      (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl)))))
    simpa [List.length_replicate] using hh
  have step7 : sweepMark5.run (Prest.length + 2)
      ⟨qL, Prest ++ [dB], pl, w :: (List.replicate (Tr.length + 1) dC ++
          (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl))))))⟩
      = ⟨qScan, [], dB, P ++ (w :: (List.replicate (Tr.length + 1) dC ++
          (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl)))))))⟩ := by
    rw [← hP_rev]
    exact run_L_gen Prest hPrest_all pl hpl
      (w :: (List.replicate (Tr.length + 1) dC ++
        (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl)))))))
  have hTr_t : ∀ a ∈ Tr, a = t := by
    intro a ha; rw [hTr a ha]; exact ht.symm
  have hTrwt : List.replicate Tr.length t = Tr := (eq_replicate_of_all t Tr hTr_t).symm
  have hA : List.replicate (Tr.length + 1) dC = t :: Tr := by
    rw [List.replicate_succ, ← ht, hTrwt]
  rw [show 4 * P.length + 2 * (Tr.length + 1) + 8
      = (P.length + 1) + (1 + ((Tr.length + 2) + ((Zs.length + 2) + ((Zp.length + 2)
        + ((Tr.length + 2) + (Prest.length + 2)))))) by omega]
  rw [TM.run_add sweepMark5 (P.length + 1) (1 + ((Tr.length + 2) + ((Zs.length + 2) + ((Zp.length + 2) + ((Tr.length + 2) + (Prest.length + 2))))))]
  rw [step1]
  rw [TM.run_add sweepMark5 1 ((Tr.length + 2) + ((Zs.length + 2) + ((Zp.length + 2) + ((Tr.length + 2) + (Prest.length + 2)))))]
  rw [step2]
  rw [TM.run_add sweepMark5 (Tr.length + 2) ((Zs.length + 2) + ((Zp.length + 2) + ((Tr.length + 2) + (Prest.length + 2))))]
  rw [step3]
  rw [TM.run_add sweepMark5 (Zs.length + 2) ((Zp.length + 2) + ((Tr.length + 2) + (Prest.length + 2)))]
  rw [step4]
  rw [TM.run_add sweepMark5 (Zp.length + 2) ((Tr.length + 2) + (Prest.length + 2))]
  rw [step5]
  rw [TM.run_add sweepMark5 (Tr.length + 2) (Prest.length + 2)]
  rw [step6]
  rw [step7]
  have hfin : P ++ (w :: (List.replicate (Tr.length + 1) dC ++
      (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl)))))))
      = (P ++ [w]) ++ ((t :: Tr) ++ (dS :: ((Zp ++ (dB :: (Zr ++ (dS :: tl))))))) := by
    rw [hA, hZw, List.append_assoc, List.singleton_append]
  rw [hfin]

/-- `dT` 分支：整轮。 -/
theorem round5_step_T (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF) (hPne : P ≠ [])
    (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB) (hlen : Zp.length = P.length)
    (t : Fin 5) (ht : t = dC) (Tr : List (Fin 5)) (hTr : ∀ a ∈ Tr, a = dC)
    (Zr tl : List (Fin 5)) :
    sweepMark5.run (4 * P.length + 2 * (Tr.length + 1) + 8)
      ⟨qScan, [], dB,
        P ++ (dC :: ((t :: Tr) ++ (dS :: (Zp ++ (dT :: (Zr ++ (dS :: tl)))))))⟩
      = ⟨qScan, [], dB,
        (P ++ [dT]) ++ ((t :: Tr) ++ (dS :: ((Zp ++ (dB :: (Zr ++ (dS :: tl)))))))⟩ :=
  round5_step_gen dT qCt1 qCt2 dT step_go2_T step_ct1_blank_cons step_ct1_S
    step_ct2_C step_ct2_blank_cons P hP hPne Zp hZp hlen t ht Tr hTr Zr tl

/-- `dF` 分支：整轮。 -/
theorem round5_step_F (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF) (hPne : P ≠ [])
    (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB) (hlen : Zp.length = P.length)
    (t : Fin 5) (ht : t = dC) (Tr : List (Fin 5)) (hTr : ∀ a ∈ Tr, a = dC)
    (Zr tl : List (Fin 5)) :
    sweepMark5.run (4 * P.length + 2 * (Tr.length + 1) + 8)
      ⟨qScan, [], dB,
        P ++ (dC :: ((t :: Tr) ++ (dS :: (Zp ++ (dF :: (Zr ++ (dS :: tl)))))))⟩
      = ⟨qScan, [], dB,
        (P ++ [dF]) ++ ((t :: Tr) ++ (dS :: ((Zp ++ (dB :: (Zr ++ (dS :: tl)))))))⟩ :=
  round5_step_gen dF qCf1 qCf2 dF step_go2_F step_cf1_blank_cons step_cf1_S
    step_cf2_C step_cf2_blank_cons P hP hPne Zp hZp hlen t ht Tr hTr Zr tl

/-! ## 6. 公理审计 -/

#print axioms round5_step_T
#print axioms round5_step_F
#print axioms run_L_gen
#print axioms run_ct2_cons_T

/-- `in5` 的取值只有 `dT`/`dF`。 -/
theorem in5_split (b : Bool) : in5 b = dT ∨ in5 b = dF := by
  cases b <;> simp [in5, dT, dF]

/-- `map in5` 的每个元素都是 `dT`/`dF`。 -/
theorem map_in5_all (X : List Bool) : ∀ a ∈ List.map in5 X, a = dT ∨ a = dF := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact in5_split b

/-- 穿前缀相在左端哨兵上停下（右带任意）。 -/
theorem step_L_blank_gen (l : List (Fin 5)) (r : List (Fin 5)) :
    sweepMark5.step ⟨qL, l, dB, r⟩ = ⟨qScan, l, dB, r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

set_option maxHeartbeats 1000000 in
/-- **整轮（末轮，`T = []`）**：计数段只剩一个 `dC`；一轮把 `bb` 搬进它、吃掉该 z 位。
    步数 `4|P| + 8`。 -/
theorem round5_last_gen (bb : Fin 5) (q1 q2 : Fin 10) (w : Fin 5)
    (hEat : ∀ (l r : List (Fin 5)), sweepMark5.step ⟨qGo2, l, bb, r⟩ = ⟨q1, l, dB, r⟩)
    (hC1B : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q1, b :: l', dB, rest⟩ = ⟨q1, l', b, dB :: rest⟩)
    (hC1S : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q1, b :: l', dS, rest⟩ = ⟨q2, l', b, dS :: rest⟩)
    (hW : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q2, b :: l', dB, rest⟩ = ⟨qL, l', b, w :: rest⟩)
    (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF) (hPne : P ≠ [])
    (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB) (hlen : Zp.length = P.length)
    (Zr tl : List (Fin 5)) :
    sweepMark5.run (4 * P.length + 8)
      ⟨qScan, [], dB, P ++ (dC :: (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl))))))⟩
      = ⟨qScan, [], dB,
        (P ++ [w]) ++ (dS :: (Zp ++ (dB :: (Zr ++ (dS :: tl)))))⟩ := by
  have hrv : P.reverse ≠ [] := by
    intro h; rw [List.reverse_eq_nil_iff] at h; exact hPne h
  obtain ⟨pl, Prest, hPrest⟩ : ∃ pl Prest, P.reverse = pl :: Prest := by
    cases h : P.reverse with
    | nil => exact absurd h hrv
    | cons pl Prest => exact ⟨pl, Prest, rfl⟩
  have hP_rev : (pl :: Prest).reverse = P := by rw [← hPrest, List.reverse_reverse]
  have hpl : pl = dT ∨ pl = dF := by
    refine hP pl ?_
    rw [← List.mem_reverse, hPrest]; exact List.mem_cons_self
  have hPrest_all : ∀ a ∈ Prest, a = dT ∨ a = dF := by
    intro a ha
    refine hP a ?_
    rw [← List.mem_reverse, hPrest]; exact List.mem_cons_of_mem pl ha
  have hPrlen : Prest.length + 1 = P.length := by
    have h2 : (pl :: Prest).length = P.reverse.length := by rw [hPrest]
    simp only [List.length_cons] at h2
    rw [List.length_reverse] at h2; omega
  have hZlen : 1 ≤ Zp.length := by omega
  obtain ⟨z, Zs, hZpe⟩ : ∃ z Zs, Zp = z :: Zs := by
    cases h : Zp with
    | nil => rw [h] at hZlen; exact absurd hZlen (by simp)
    | cons z Zs => exact ⟨z, Zs, rfl⟩
  have hz : z = dB := by
    refine hZp z ?_; rw [hZpe]; exact List.mem_cons_self
  have hZs : ∀ a ∈ Zs, a = dB := by
    intro a ha
    refine hZp a ?_; rw [hZpe]; exact List.mem_cons_of_mem z ha
  have hZslen : Zs.length + 1 = Zp.length := by rw [hZpe]; simp
  have hZw : List.replicate Zp.length dB = Zp := (eq_replicate_of_all dB Zp hZp).symm
  have s1 : sweepMark5.run (P.length + 1)
      ⟨qScan, [], dB, P ++ (dC :: (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl))))))⟩
      = ⟨qScan, P.reverse ++ [dB], dC, dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl))))⟩ :=
    run_scan_dB P hP [] dC (dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl)))))
  have s2 : sweepMark5.run 1
      ⟨qScan, P.reverse ++ [dB], dC, dS :: (Zp ++ (bb :: (Zr ++ (dS :: tl))))⟩
      = ⟨qGo1, dB :: (P.reverse ++ [dB]), dS, Zp ++ (bb :: (Zr ++ (dS :: tl)))⟩ := by
    rw [run_one5]
    rw [step_scan_C]
  have s3 : sweepMark5.run 1
      ⟨qGo1, dB :: (P.reverse ++ [dB]), dS, Zp ++ (bb :: (Zr ++ (dS :: tl)))⟩
      = ⟨qGo2, dS :: (dB :: (P.reverse ++ [dB])), z, Zs ++ (bb :: (Zr ++ (dS :: tl)))⟩ := by
    rw [run_one5, hZpe, List.cons_append]
    exact step_go1_S (dB :: (P.reverse ++ [dB])) z (Zs ++ (bb :: (Zr ++ (dS :: tl))))
  have s4 : sweepMark5.run (Zs.length + 2)
      ⟨qGo2, dS :: (dB :: (P.reverse ++ [dB])), z, Zs ++ (bb :: (Zr ++ (dS :: tl)))⟩
      = ⟨q1, dB :: (List.replicate Zs.length dB ++ (dS :: (dB :: (P.reverse ++ [dB])))),
        dB, Zr ++ (dS :: tl)⟩ := by
    rw [hz]
    exact run_go2_gen q1 bb step_go2_blank hEat Zs hZs (dS :: (dB :: (P.reverse ++ [dB])))
      (Zr ++ (dS :: tl))
  have s5 : sweepMark5.run (Zp.length + 2)
      ⟨q1, dB :: (List.replicate Zs.length dB ++ (dS :: (dB :: (P.reverse ++ [dB])))),
        dB, Zr ++ (dS :: tl)⟩
      = ⟨q2, P.reverse ++ [dB], dB,
        dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl))))⟩ := by
    have hL : dB :: (List.replicate Zs.length dB ++ (dS :: (dB :: (P.reverse ++ [dB]))))
        = List.replicate Zp.length dB ++ (dS :: (dB :: (P.reverse ++ [dB]))) := by
      rw [cons_replicate_shift, hZslen]
    rw [hL]
    have hh := run_ct1_gen q1 q2 hC1B hC1S Zp hZp dB (P.reverse ++ [dB]) (Zr ++ (dS :: tl))
    simpa [hZw] using hh
  have s6 : sweepMark5.run 1
      ⟨q2, P.reverse ++ [dB], dB,
        dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl))))⟩
      = ⟨qL, Prest ++ [dB], pl,
        w :: (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl)))))⟩ := by
    rw [run_one5, hPrest, List.cons_append]
    exact hW pl (Prest ++ [dB])
      (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl)))))
  have s7 : sweepMark5.run (Prest.length + 2)
      ⟨qL, Prest ++ [dB], pl,
        w :: (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl)))))⟩
      = ⟨qScan, [], dB, P ++ (w :: (dS :: (List.replicate Zp.length dB
          ++ (dB :: (Zr ++ (dS :: tl))))))⟩ := by
    rw [← hP_rev]
    exact run_L_gen Prest hPrest_all pl hpl
      (w :: (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl))))))
  rw [show 4 * P.length + 8
      = (P.length + 1) + (1 + (1 + ((Zs.length + 2) + ((Zp.length + 2)
        + (1 + (Prest.length + 2)))))) by omega]
  rw [TM.run_add sweepMark5 (P.length + 1) (1 + (1 + ((Zs.length + 2) + ((Zp.length + 2) + (1 + (Prest.length + 2))))))]
  rw [s1]
  rw [TM.run_add sweepMark5 1 (1 + ((Zs.length + 2) + ((Zp.length + 2) + (1 + (Prest.length + 2)))))]
  rw [s2]
  rw [TM.run_add sweepMark5 1 ((Zs.length + 2) + ((Zp.length + 2) + (1 + (Prest.length + 2))))]
  rw [s3]
  rw [TM.run_add sweepMark5 (Zs.length + 2) ((Zp.length + 2) + (1 + (Prest.length + 2)))]
  rw [s4]
  rw [TM.run_add sweepMark5 (Zp.length + 2) (1 + (Prest.length + 2))]
  rw [s5]
  rw [TM.run_add sweepMark5 1 (Prest.length + 2)]
  rw [s6]
  rw [s7]
  have hfin : P ++ (w :: (dS :: (List.replicate Zp.length dB ++ (dB :: (Zr ++ (dS :: tl))))))
      = (P ++ [w]) ++ (dS :: (Zp ++ (dB :: (Zr ++ (dS :: tl))))) := by
    rw [hZw, List.append_assoc, List.singleton_append]
  rw [hfin]

/-- `dT` 分支：末轮。 -/
theorem round5_last_T (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF) (hPne : P ≠ [])
    (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB) (hlen : Zp.length = P.length)
    (Zr tl : List (Fin 5)) :
    sweepMark5.run (4 * P.length + 8)
      ⟨qScan, [], dB, P ++ (dC :: (dS :: (Zp ++ (dT :: (Zr ++ (dS :: tl))))))⟩
      = ⟨qScan, [], dB,
        (P ++ [dT]) ++ (dS :: (Zp ++ (dB :: (Zr ++ (dS :: tl)))))⟩ :=
  round5_last_gen dT qCt1 qCt2 dT step_go2_T step_ct1_blank_cons step_ct1_S
    step_ct2_blank_cons P hP hPne Zp hZp hlen Zr tl

/-- `dF` 分支：末轮。 -/
theorem round5_last_F (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF) (hPne : P ≠ [])
    (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB) (hlen : Zp.length = P.length)
    (Zr tl : List (Fin 5)) :
    sweepMark5.run (4 * P.length + 8)
      ⟨qScan, [], dB, P ++ (dC :: (dS :: (Zp ++ (dF :: (Zr ++ (dS :: tl))))))⟩
      = ⟨qScan, [], dB,
        (P ++ [dF]) ++ (dS :: (Zp ++ (dB :: (Zr ++ (dS :: tl)))))⟩ :=
  round5_last_gen dF qCf1 qCf2 dF step_go2_F step_cf1_blank_cons step_cf1_S
    step_cf2_blank_cons P hP hPne Zp hZp hlen Zr tl

/-- **接受扫**：计数块已压实（`m` 个数据位 + `dS`），`m+2` 步后 `qAcc`。 -/
theorem accept5 (m : ℕ) (Z : List Bool) (hm : m ≤ Z.length) (tl : List (Fin 5)) :
    sweepMark5.run (m + 2)
      ⟨qScan, [], dB,
        List.map in5 (Z.take m) ++
          (dS :: (List.replicate m dB ++ (List.map in5 (Z.drop m) ++ (dS :: tl))))⟩
      = ⟨qAcc, (List.map in5 (Z.take m)).reverse ++ [dB], dS,
        List.replicate m dB ++ (List.map in5 (Z.drop m) ++ (dS :: tl))⟩ := by
  have hlen : (List.map in5 (Z.take m)).length = m := by
    rw [List.length_map, List.length_take, Nat.min_eq_left hm]
  have happ := run_scan_dB (List.map in5 (Z.take m)) (map_in5_all (Z.take m)) [] dS
    (List.replicate m dB ++ (List.map in5 (Z.drop m) ++ (dS :: tl)))
  rw [hlen] at happ
  rw [show m + 2 = (m + 1) + 1 by omega, TM.run_add sweepMark5 (m + 1) 1, happ,
    run_one5, step_scan_S]


/-- 写回时左带已到最左（空）：机器补一个空白。 -/
theorem step_ct2_blank_nil (r : List (Fin 5)) :
    sweepMark5.step ⟨qCt2, [], dB, r⟩ = ⟨qL, [], dB, dT :: r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- 写回时左带已到最左（空，`dF` 分支）。 -/
theorem step_cf2_blank_nil (r : List (Fin 5)) :
    sweepMark5.step ⟨qCf2, [], dB, r⟩ = ⟨qL, [], dB, dF :: r⟩ := by
  simp [TM.step, TM.halted, sweepMark5, deltaM5, TM.move, qScan, qGo1, qGo2, qCt1, qCf1,
    qCt2, qCf2, qL, qAcc, qRej, dB, dS, dC, dT, dF]

/-- **计数区左行 + 压实写入（无前缀）**：越过 `|W|` 个剩余计数单元、吃掉刚吃掉的格、
    最左补空白。步数 `|W|+2`。 -/
theorem run_ct2_nil_gen (q2 : Fin 10) (w : Fin 5)
    (hC : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q2, b :: l', dC, rest⟩ = ⟨q2, l', b, dC :: rest⟩)
    (hB0 : ∀ (r : List (Fin 5)), sweepMark5.step ⟨q2, [], dB, r⟩ = ⟨qL, [], dB, w :: r⟩)
    (W : List (Fin 5)) (hW : ∀ a ∈ W, a = dC) (R : List (Fin 5)) :
    sweepMark5.run (W.length + 2) ⟨q2, W ++ [dB], dC, R⟩
      = ⟨qL, [], dB, w :: (List.replicate (W.length + 1) dC ++ R)⟩ := by
  induction W generalizing R with
  | nil =>
    rw [List.length_nil, Nat.zero_add, run_two5, List.nil_append, hC, hB0]
    simp
  | cons x xs ih =>
    have hx : x = dC := hW x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z = dC := fun z hz => hW z (List.mem_cons_of_mem x hz)
    subst hx
    rw [List.length_cons]
    have hsplit : xs.length + 1 + 2 = 1 + (xs.length + 2) := by omega
    rw [hsplit, TM.run_add sweepMark5 1 (xs.length + 2)]
    simp only [List.cons_append, run_one5]
    rw [hC, ih hxs (dC :: R), replicate_cons_append5]

/-- `dT` 分支：无前缀写回。 -/
theorem run_ct2_nil_T (W : List (Fin 5)) (hW : ∀ a ∈ W, a = dC) (R : List (Fin 5)) :
    sweepMark5.run (W.length + 2) ⟨qCt2, W ++ [dB], dC, R⟩
      = ⟨qL, [], dB, dT :: (List.replicate (W.length + 1) dC ++ R)⟩ :=
  run_ct2_nil_gen qCt2 dT step_ct2_C step_ct2_blank_nil W hW R

/-- `dF` 分支：无前缀写回。 -/
theorem run_ct2_nil_F (W : List (Fin 5)) (hW : ∀ a ∈ W, a = dC) (R : List (Fin 5)) :
    sweepMark5.run (W.length + 2) ⟨qCf2, W ++ [dB], dC, R⟩
      = ⟨qL, [], dB, dF :: (List.replicate (W.length + 1) dC ++ R)⟩ :=
  run_ct2_nil_gen qCf2 dF step_cf2_C step_cf2_blank_nil W hW R

set_option maxHeartbeats 1000000 in
/-- 整轮（通用，无压实前缀，`k = 0`）：计数段 `dC :: Tr`、z 段首位 `in5 bz`。
    步数 `2|Tr| + 9`。 -/
theorem round5_first_gen (bz : Bool) (q1 q2 : Fin 10) (w : Fin 5)
    (hw : w = in5 bz)
    (hEat : ∀ (l r : List (Fin 5)), sweepMark5.step ⟨qGo2, l, in5 bz, r⟩ = ⟨q1, l, dB, r⟩)
    (hC1B : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q1, b :: l', dB, rest⟩ = ⟨q1, l', b, dB :: rest⟩)
    (hC1S : ∀ (b : Fin 5) (l' rest : List (Fin 5)),
      sweepMark5.step ⟨q1, b :: l', dS, rest⟩ = ⟨q2, l', b, dS :: rest⟩)
    (hW0 : ∀ (r : List (Fin 5)), sweepMark5.step ⟨q2, [], dB, r⟩ = ⟨qL, [], dB, w :: r⟩)
    (hNil : ∀ (W : List (Fin 5)), (∀ a ∈ W, a = dC) → ∀ (R : List (Fin 5)),
      sweepMark5.run (W.length + 2) ⟨q2, W ++ [dB], dC, R⟩
        = ⟨qL, [], dB, w :: (List.replicate (W.length + 1) dC ++ R)⟩)
    (Tr : List (Fin 5)) (hTr : ∀ a ∈ Tr, a = dC) (Zr : List Bool) (tl : List (Fin 5)) :
    sweepMark5.run (2 * Tr.length + 9)
      ⟨qScan, [], dC, (dC :: Tr) ++ (dS :: (List.map in5 (bz :: Zr) ++ (dS :: tl)))⟩
      = ⟨qScan, [], dB,
        in5 bz :: ((dC :: Tr) ++ (dS :: (dB :: (List.map in5 Zr ++ (dS :: tl)))))⟩ := by
  have hA : List.replicate (Tr.length + 1) dC = dC :: Tr := by
    rw [List.replicate_succ,
      show List.replicate Tr.length dC = Tr from (eq_replicate_of_all dC Tr hTr).symm]
  have s1 : sweepMark5.run 1
      ⟨qScan, [], dC, (dC :: Tr) ++ (dS :: (List.map in5 (bz :: Zr) ++ (dS :: tl)))⟩
      = ⟨qGo1, [dB], dC, Tr ++ (dS :: (List.map in5 (bz :: Zr) ++ (dS :: tl)))⟩ := by
    rw [run_one5]
    simp only [List.cons_append]
    rw [step_scan_C]
  have s2 : sweepMark5.run (Tr.length + 2)
      ⟨qGo1, [dB], dC, Tr ++ (dS :: (List.map in5 (bz :: Zr) ++ (dS :: tl)))⟩
      = ⟨qGo2, dS :: (List.replicate Tr.length dC ++ (dC :: [dB])), in5 bz, (List.map in5 Zr ++ (dS :: tl))⟩ := by
    have hh := run_go1_cons Tr hTr [dB] (in5 bz) (List.map in5 Zr ++ (dS :: tl))
    simpa [List.map_cons] using hh
  have s3 : sweepMark5.run 1
      ⟨qGo2, dS :: (List.replicate Tr.length dC ++ (dC :: [dB])), in5 bz, (List.map in5 Zr ++ (dS :: tl))⟩
      = ⟨q1, dS :: (dC :: (List.replicate Tr.length dC ++ [dB])), dB, (List.map in5 Zr ++ (dS :: tl))⟩ := by
    rw [run_one5]
    simpa [replicate_rot] using
      (hEat (dS :: (List.replicate Tr.length dC ++ (dC :: [dB]))) (List.map in5 Zr ++ (dS :: tl)))
  have s4 : sweepMark5.run 2
      ⟨q1, dS :: (dC :: (List.replicate Tr.length dC ++ [dB])), dB, (List.map in5 Zr ++ (dS :: tl))⟩
      = ⟨q2, List.replicate Tr.length dC ++ [dB], dC, dS :: (dB :: (List.map in5 Zr ++ (dS :: tl)))⟩ := by
    have hh := run_ct1_gen q1 q2 hC1B hC1S [] (by simp) dC
      (List.replicate Tr.length dC ++ [dB]) (List.map in5 Zr ++ (dS :: tl))
    simpa using hh
  have s5 : sweepMark5.run (Tr.length + 2)
      ⟨q2, List.replicate Tr.length dC ++ [dB], dC, dS :: (dB :: (List.map in5 Zr ++ (dS :: tl)))⟩
      = ⟨qL, [], dB, w :: (List.replicate (Tr.length + 1) dC ++ (dS :: (dB :: (List.map in5 Zr ++ (dS :: tl)))))⟩ := by
    simpa [List.length_replicate] using
      hNil (List.replicate Tr.length dC) (fun a ha => (List.mem_replicate.mp ha).2)
        (dS :: (dB :: (List.map in5 Zr ++ (dS :: tl))))
  have s6 : sweepMark5.run 1
      ⟨qL, [], dB, w :: (List.replicate (Tr.length + 1) dC ++ (dS :: (dB :: (List.map in5 Zr ++ (dS :: tl)))))⟩
      = ⟨qScan, [], dB, w :: (List.replicate (Tr.length + 1) dC ++ (dS :: (dB :: (List.map in5 Zr ++ (dS :: tl)))))⟩ := by
    rw [run_one5]
    exact step_L_blank_gen [] _
  rw [show 2 * Tr.length + 9
      = 1 + ((Tr.length + 2) + (1 + (2 + ((Tr.length + 2) + 1)))) by omega]
  rw [TM.run_add sweepMark5 1 ((Tr.length + 2) + (1 + (2 + ((Tr.length + 2) + 1))))]
  rw [s1]
  rw [TM.run_add sweepMark5 (Tr.length + 2) (1 + (2 + ((Tr.length + 2) + 1)))]
  rw [s2]
  rw [TM.run_add sweepMark5 1 (2 + ((Tr.length + 2) + 1))]
  rw [s3]
  rw [TM.run_add sweepMark5 2 ((Tr.length + 2) + 1)]
  rw [s4]
  rw [TM.run_add sweepMark5 (Tr.length + 2) 1]
  rw [s5]
  rw [s6]
  rw [hw, hA]

/-- 首轮（`k = 0`，`T`/`F` 两支合一）：计数段 `dC :: Tr`、z 段首位 `in5 bz`。 -/
theorem round5_first (bz : Bool) (Tr : List (Fin 5)) (hTr : ∀ a ∈ Tr, a = dC)
    (Zr : List Bool) (tl : List (Fin 5)) :
    sweepMark5.run (2 * Tr.length + 9)
      ⟨qScan, [], dC, (dC :: Tr) ++ (dS :: (List.map in5 (bz :: Zr) ++ (dS :: tl)))⟩
      = ⟨qScan, [], dB,
        in5 bz :: ((dC :: Tr) ++ (dS :: (dB :: (List.map in5 Zr ++ (dS :: tl)))))⟩ := by
  cases bz with
  | true =>
    exact round5_first_gen true qCt1 qCt2 dT rfl step_go2_T step_ct1_blank_cons step_ct1_S
      step_ct2_blank_nil (fun W hW R => run_ct2_nil_T W hW R) Tr hTr Zr tl
  | false =>
    exact round5_first_gen false qCf1 qCf2 dF rfl step_go2_F step_cf1_blank_cons step_cf1_S
      step_cf2_blank_nil (fun W hW R => run_ct2_nil_F W hW R) Tr hTr Zr tl

/-! ## 5. 配对预算（`O(|w|)` 轮 × `O(|w|)` 步 = `O(|w|²)`） -/

/-- **配对预算（5 符号版）**：`n` 轮、每轮 `4m+8` 步，若 `n ≤ L` 且 `m+2 ≤ L`，
    则总步数 `n(4m+8) ≤ 4L²`。与 L277 的 `pairing_budget` 同形：机器侧每轮代价由
    `round5_step_T/F`（`4|P| + 2(|T|+1) + 8`，其中 `|P|, |T| ≤ m`）给出，此处只做算术。 -/
theorem pairing_budget5 (n m L : ℕ) (hn : n ≤ L) (hm : m + 2 ≤ L) :
    n * (4 * m + 8) ≤ 4 * L ^ 2 := by
  have h1 : n * (4 * m + 8) = 4 * (n * (m + 2)) := by ring
  have hnm : n * (m + 2) ≤ L * L := Nat.mul_le_mul hn hm
  calc n * (4 * m + 8) = 4 * (n * (m + 2)) := h1
    _ ≤ 4 * (L * L) := Nat.mul_le_mul_left 4 hnm
    _ = 4 * L ^ 2 := by ring

/-- **两段配对总账（5 符号版）**：两段各 `≤ L` ⇒ 合计 `≤ 8L²`（`C = 8`、`d = 2`）。 -/
theorem pairing_budget5_two (nz mz nS mS L : ℕ)
    (h1 : nz ≤ L) (h2 : mz + 2 ≤ L) (h3 : nS ≤ L) (h4 : mS + 2 ≤ L) :
    nz * (4 * mz + 8) + nS * (4 * mS + 8) ≤ 8 * L ^ 2 := by
  have hA := pairing_budget5 nz mz L h1 h2
  have hB := pairing_budget5 nS mS L h3 h4
  calc nz * (4 * mz + 8) + nS * (4 * mS + 8)
      ≤ 4 * L ^ 2 + 4 * L ^ 2 := Nat.add_le_add hA hB
    _ = 8 * L ^ 2 := by ring

/-- **整机总预算（算术层）**：首轮 `2m+5`、中间 `m-2` 轮各 `4m+8`、收尾接受 `m+2`，
    合计 `≤ 8L²`（`L = |w|` 量级）。 -/
theorem decode_budget5 (m L : ℕ) (hm : 2 ≤ m) (hL : m + 2 ≤ L) :
    (2 * m + 5) + (m - 2) * (4 * m + 8) + (m + 2) ≤ 8 * L ^ 2 := by
  have hsub : (m - 2) * (4 * m + 8) ≤ m * (4 * m + 8) :=
    Nat.mul_le_mul_right _ (Nat.sub_le m 2)
  have hexp : (2 * m + 5) + m * (4 * m + 8) + (m + 2) = 4 * (m * m) + 11 * m + 7 := by
    ring
  have hsq : 8 * (m + 2) ^ 2 ≤ 8 * L ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hL 2)
  have hmid : 4 * (m * m) + 11 * m + 7 ≤ 8 * (m + 2) ^ 2 := by
    have h1 : 4 * (m * m) + 11 * m + 7 ≤ 4 * (m * m) + 16 * m + 16 := by omega
    have h2 : 4 * (m * m) + 16 * m + 16 = 4 * (m + 2) ^ 2 := by ring
    have h3 : 4 * (m + 2) ^ 2 ≤ 8 * (m + 2) ^ 2 := by
      have hp : 0 < (m + 2) ^ 2 := by positivity
      nlinarith
    omega
  calc (2 * m + 5) + (m - 2) * (4 * m + 8) + (m + 2)
      ≤ (2 * m + 5) + m * (4 * m + 8) + (m + 2) := by
        exact add_le_add (add_le_add (le_refl _) hsub) (le_refl _)
    _ = 4 * (m * m) + 11 * m + 7 := hexp
    _ ≤ 8 * (m + 2) ^ 2 := hmid
    _ ≤ 8 * L ^ 2 := hsq
/-- **总步数换算**：`m-1` 轮后（`(m-1)²+2m(m-1)+5(m-1)-1`）再接接受扫 `m+2`，
    合计 `3m²+2m-3`。 -/
theorem total5 (m : ℕ) (hm : 2 ≤ m) :
    (m - 1) * (m - 1) + 2 * m * (m - 1) + 5 * (m - 1) - 1 + (m + 2)
      = 3 * m * m + 2 * m - 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : (j + 1) - 1 = j := by omega
  rw [hj]
  have hR : j * j + 2 * (j + 1) * j + 5 * j + j + 5
      = 3 * (j + 1) * (j + 1) + 2 * (j + 1) := by ring
  omega

/-! ## 6. 整机 `run`：轮次归纳 -/

/-- 切片取尾：`take (n+1) = take n ++ [第 n 位]`。 -/
theorem take_succ_getElem {α : Type} (l : List α) (n : ℕ) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l[n]] := by
  induction l generalizing n with
  | nil => simp at h
  | cons a as ih =>
    cases n with
    | zero => rfl
    | succ k =>
      have hk : k < as.length := by simpa using h
      rw [List.take_succ_cons, ih k hk]
      rfl

/-- 切片取头：`drop n = 第 n 位 :: drop (n+1)`。 -/
theorem drop_getElem_cons {α : Type} (l : List α) (n : ℕ) (h : n < l.length) :
    l.drop n = l[n] :: l.drop (n + 1) := by
  induction l generalizing n with
  | nil => simp at h
  | cons a as ih =>
    cases n with
    | zero => rfl
    | succ k =>
      have hk : k < as.length := by simpa using h
      rw [List.drop_succ_cons, ih k hk]
      rfl

/-- 初始格局：计数块 `m` 位（头在第一个 `dC` 上），z 段是 `map in5 Z`。
    ⚠️ 这个格局**不能由 `TM.init` 直接产生**（`TM.init` 只写 `dT`/`dF`，造不出计数块
    `dC` 与终止符 `dS`）；它是「格式化输入带」。4 符号版（L271/L277）的 `TM.init`
    版本见 `decodeMarkTM_run2`。 -/
def initCfg5 (m : ℕ) (Z : List Bool) (tl : List (Fin 5)) : Cfg (Fin 10) (Fin 5) :=
  ⟨qScan, [], dC,
    List.replicate (m - 1) dC ++ (dS :: (List.map in5 Z ++ (dS :: tl)))⟩

/-- 接受格局。 -/
def accFinal5 (P : List (Fin 5)) (m : ℕ) (Zr : List (Fin 5)) : Cfg (Fin 10) (Fin 5) :=
  ⟨qAcc, P.reverse ++ [dB], dS, List.replicate P.length dB ++ (Zr ++ (dS :: []))⟩

/-- **接受扫（通用）**：数据前缀 `P`（长 `|P|`）+ `dS` + `|P|` 个已吃 z 位 + 余下 z。 -/
theorem accept5_gen (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF)
    (Z : List Bool) (tl : List (Fin 5)) :
    sweepMark5.run (P.length + 2)
      ⟨qScan, [], dB,
        P ++ (dS :: (List.replicate P.length dB ++ (List.map in5 Z ++ (dS :: tl))))⟩
      = ⟨qAcc, P.reverse ++ [dB], dS,
        List.replicate P.length dB ++ (List.map in5 Z ++ (dS :: tl))⟩ := by
  rw [show P.length + 2 = (P.length + 1) + 1 by omega]
  rw [TM.run_add sweepMark5 (P.length + 1) 1,
    run_scan_dB P hP [] dS (List.replicate P.length dB ++ (List.map in5 Z ++ (dS :: tl)))]
  rw [run_one5, step_scan_S]

/-- **配对循环（通用形式，按剩余计数量 `m` 归纳）**：
    `P` 已压实（`|P| = |Zp|`）、还剩 `m` 个 `dC`、`Z` 是未吃 z 位。
    整段（含收尾接受）步数 `3m² + 4m|P| + 6m + |P| + 2`。 -/
theorem decode5_gen (m : ℕ) (P : List (Fin 5)) (hP : ∀ a ∈ P, a = dT ∨ a = dF) (hPne : P ≠ [])
    (Zp : List (Fin 5)) (hZp : ∀ a ∈ Zp, a = dB) (hlen : Zp.length = P.length)
    (Z : List Bool) (hZm : m ≤ Z.length) (tl : List (Fin 5)) :
    sweepMark5.run (3 * m * m + 4 * m * P.length + 6 * m + P.length + 2)
      ⟨qScan, [], dB,
        P ++ (List.replicate m dC ++ (dS :: (Zp ++ (List.map in5 Z ++ (dS :: tl)))))⟩
      = ⟨qAcc, (P ++ List.map in5 (Z.take m)).reverse ++ [dB], dS,
        List.replicate (P.length + m) dB ++ (List.map in5 (Z.drop m) ++ (dS :: tl))⟩ := by
  induction m generalizing P Zp Z with
  | zero =>
    have hZw : Zp = List.replicate P.length dB := by
      rw [← hlen]; exact eq_replicate_of_all dB Zp hZp
    simpa [hZw] using accept5_gen P hP Z tl
  | succ m' ih =>
    cases Z with
    | nil => simp at hZm
    | cons bb Zr =>
      have hZm' : m' ≤ Zr.length := by simpa using hZm
      have hbb : in5 bb = dT ∨ in5 bb = dF := in5_split bb
      have hPnew : ∀ a ∈ P ++ [in5 bb], a = dT ∨ a = dF := by
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hP a h
        · rw [List.mem_singleton.mp h]; exact hbb
      have hZpnew : ∀ a ∈ Zp ++ [dB], a = dB := by
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hZp a h
        · rw [List.mem_singleton.mp h]
      have hlennew : (Zp ++ [dB]).length = (P ++ [in5 bb]).length := by simp [hlen]
      have hPnenew : P ++ [in5 bb] ≠ [] := by simp
      have hmap : List.map in5 (bb :: Zr) = in5 bb :: List.map in5 Zr := List.map_cons ..
      have hIH := ih (P ++ [in5 bb]) hPnew hPnenew (Zp ++ [dB]) hZpnew hlennew Zr hZm'
      cases m' with
      | zero =>
        -- 只剩 1 个 `dC`：末轮 `4|P|+8`，然后接受扫
        have hround : sweepMark5.run (4 * P.length + 8)
            ⟨qScan, [], dB,
              P ++ (dC :: (dS :: (Zp ++ (in5 bb :: (List.map in5 Zr ++ (dS :: tl))))))⟩
            = ⟨qScan, [], dB,
              (P ++ [in5 bb]) ++ (dS :: (Zp ++ (dB :: (List.map in5 Zr ++ (dS :: tl)))))⟩ := by
          rcases hbb with h | h
          · rw [h]
            exact round5_last_T P hP hPne Zp hZp hlen (List.map in5 Zr) tl
          · rw [h]
            exact round5_last_F P hP hPne Zp hZp hlen (List.map in5 Zr) tl
        rw [show 3 * (0 + 1) * (0 + 1) + 4 * (0 + 1) * P.length + 6 * (0 + 1) + P.length + 2
            = (4 * P.length + 8)
              + (3 * 0 * 0 + 4 * 0 * (P ++ [in5 bb]).length + 6 * 0
                + (P ++ [in5 bb]).length + 2) by
          simp only [List.length_append, List.length_singleton]; ring]
        rw [TM.run_add sweepMark5 (4 * P.length + 8) _]
        rw [show (⟨qScan, [], dB,
              P ++ (List.replicate (0 + 1) dC ++ (dS :: (Zp ++ (List.map in5 (bb :: Zr)
                ++ (dS :: tl)))))⟩ : Cfg (Fin 10) (Fin 5))
            = ⟨qScan, [], dB,
              P ++ (dC :: (dS :: (Zp ++ (in5 bb :: (List.map in5 Zr ++ (dS :: tl))))))⟩ from by
          rw [hmap, List.replicate_succ]; simp]
        rw [hround]
        rw [show (⟨qScan, [], dB,
              (P ++ [in5 bb]) ++ (dS :: (Zp ++ (dB :: (List.map in5 Zr ++ (dS :: tl)))))⟩
              : Cfg (Fin 10) (Fin 5))
            = ⟨qScan, [], dB, (P ++ [in5 bb]) ++ (List.replicate 0 dC
                ++ (dS :: ((Zp ++ [dB]) ++ (List.map in5 Zr ++ (dS :: tl)))))⟩ from by
          simp]
        rw [hIH]
        simp [List.take_zero, List.drop_zero, List.singleton_append, List.map_cons]
      | succ m'' =>
        have hround : sweepMark5.run
            (4 * P.length + 2 * ((List.replicate m'' dC).length + 1) + 8)
            ⟨qScan, [], dB,
              P ++ (dC :: ((dC :: List.replicate m'' dC)
                ++ (dS :: (Zp ++ (in5 bb :: (List.map in5 Zr ++ (dS :: tl)))))))⟩
            = ⟨qScan, [], dB,
              (P ++ [in5 bb]) ++ ((dC :: List.replicate m'' dC)
                ++ (dS :: (Zp ++ (dB :: (List.map in5 Zr ++ (dS :: tl))))))⟩ := by
          rcases hbb with h | h
          · rw [h]
            exact round5_step_T P hP hPne Zp hZp hlen dC rfl (List.replicate m'' dC)
              (fun a ha => (List.mem_replicate.mp ha).2) (List.map in5 Zr) tl
          · rw [h]
            exact round5_step_F P hP hPne Zp hZp hlen dC rfl (List.replicate m'' dC)
              (fun a ha => (List.mem_replicate.mp ha).2) (List.map in5 Zr) tl
        rw [show 3 * ((m'' + 1) + 1) * ((m'' + 1) + 1) + 4 * ((m'' + 1) + 1) * P.length
            + 6 * ((m'' + 1) + 1) + P.length + 2
            = (4 * P.length + 2 * ((List.replicate m'' dC).length + 1) + 8)
              + (3 * (m'' + 1) * (m'' + 1) + 4 * (m'' + 1) * (P ++ [in5 bb]).length
                + 6 * (m'' + 1) + (P ++ [in5 bb]).length + 2) by
          simp only [List.length_append, List.length_singleton, List.length_replicate]
          ring]
        rw [TM.run_add sweepMark5 (4 * P.length
          + 2 * ((List.replicate m'' dC).length + 1) + 8) _]
        rw [show (⟨qScan, [], dB,
              P ++ (List.replicate ((m'' + 1) + 1) dC ++ (dS :: (Zp ++ (List.map in5 (bb :: Zr)
                ++ (dS :: tl)))))⟩ : Cfg (Fin 10) (Fin 5))
            = ⟨qScan, [], dB,
              P ++ (dC :: ((dC :: List.replicate m'' dC)
                ++ (dS :: (Zp ++ (in5 bb :: (List.map in5 Zr ++ (dS :: tl)))))))⟩ from by
          rw [hmap]; simp [List.replicate_succ]]
        rw [hround]
        rw [show (⟨qScan, [], dB,
              (P ++ [in5 bb]) ++ ((dC :: List.replicate m'' dC)
                ++ (dS :: (Zp ++ (dB :: (List.map in5 Zr ++ (dS :: tl))))))⟩
              : Cfg (Fin 10) (Fin 5))
            = ⟨qScan, [], dB, (P ++ [in5 bb]) ++ (List.replicate (m'' + 1) dC
                ++ (dS :: ((Zp ++ [dB]) ++ (List.map in5 Zr ++ (dS :: tl)))))⟩ from by
          simp [List.replicate_succ]]
        rw [hIH]
        simp [List.take_succ_cons, List.drop_succ_cons, List.map_cons, List.append_assoc,
          List.singleton_append]
        omega

/-- **整机 `run`（辅助形式，`m = j+2`）**：首轮 `2j+9` + 配对循环 + 收尾接受。 -/
theorem decodeMarkTM5_run_aux (j : ℕ) (b : Bool) (Zr : List Bool) (tl : List (Fin 5))
    (hZr : j + 1 ≤ Zr.length) :
    sweepMark5.run (3 * (j + 2) * (j + 2) + 6 * (j + 2) + 1)
      ⟨qScan, [], dC,
        List.replicate (j + 1) dC ++ (dS :: (in5 b :: (List.map in5 Zr ++ (dS :: tl))))⟩
      = ⟨qAcc, (in5 b :: List.map in5 (Zr.take (j + 1))).reverse ++ [dB], dS,
        List.replicate (j + 2) dB ++ (List.map in5 (Zr.drop (j + 1)) ++ (dS :: tl))⟩ := by
  have hcnt : List.replicate (j + 1) dC = dC :: List.replicate j dC := List.replicate_succ ..
  have htr : ∀ a ∈ List.replicate j dC, a = dC := fun a ha => (List.mem_replicate.mp ha).2
  have hfirst : sweepMark5.run (2 * j + 9)
      ⟨qScan, [], dC,
        List.replicate (j + 1) dC ++ (dS :: (in5 b :: (List.map in5 Zr ++ (dS :: tl))))⟩
      = ⟨qScan, [], dB, [in5 b] ++ (List.replicate (j + 1) dC
          ++ (dS :: ([dB] ++ (List.map in5 Zr ++ (dS :: tl)))))⟩ := by
    have h := round5_first b (List.replicate j dC) htr Zr tl
    simpa [hcnt, List.length_replicate, List.singleton_append, List.append_assoc] using h
  have hgen := decode5_gen (j + 1) [in5 b]
    (fun a ha => by
      rw [List.mem_singleton.mp ha]; exact in5_split b)
    (by simp) [dB] (fun a ha => by rw [List.mem_singleton.mp ha]) (by simp) Zr (by omega) tl
  rw [show 3 * (j + 2) * (j + 2) + 6 * (j + 2) + 1
      = (2 * j + 9)
        + (3 * (j + 1) * (j + 1) + 4 * (j + 1) * ([in5 b] : List (Fin 5)).length
          + 6 * (j + 1) + ([in5 b] : List (Fin 5)).length + 2) by
    simp only [List.length_singleton]; ring]
  rw [TM.run_add sweepMark5 (2 * j + 9) _, hfirst]
  rw [hgen]
  simp [List.singleton_append, List.length_singleton]
  omega

/-- **整机 `run`**：`m ≥ 2` 个计数单元、z 段 `Z`（`|Z| ≥ m`）。
    格式化输入带 → 接受格局，步数闭式 **`3m² + 6m + 1`**。

    ⚠️ 边界：起点是**格式化输入带**（含计数块 `dC^m`、终止符 `dS`），
    **不能由 `TM.init` 产生**（`TM.init` 只写 `dT`/`dF`）。4 符号版的 `TM.init`
    定理见 `decodeMarkTM_run2`。 -/
theorem decodeMarkTM5_run (m : ℕ) (hm : 2 ≤ m) (Z : List Bool) (hZm : m ≤ Z.length)
    (tl : List (Fin 5)) :
    sweepMark5.run (3 * m * m + 6 * m + 1) (initCfg5 m Z tl)
      = ⟨qAcc, (List.map in5 (Z.take m)).reverse ++ [dB], dS,
        List.replicate m dB ++ (List.map in5 (Z.drop m) ++ (dS :: tl))⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  cases Z with
  | nil => simp at hZm
  | cons b Zr =>
    have hZr : j + 1 ≤ Zr.length := by simpa using hZm
    have h := decodeMarkTM5_run_aux j b Zr tl hZr
    simpa [initCfg5, Nat.add_sub_cancel_left, List.map_cons, List.take_succ_cons,
      List.drop_succ_cons] using h

/-- **整机步界（整词 `O(|w|²)`）**：`m + 2 ≤ L`（`L = |w|` 量级）时，
    存在 `≤ 8L²` 步的运行把格式化输入带送到接受格局。 -/
theorem decodeMarkTM5_run_budget (m L : ℕ) (hm : 2 ≤ m) (hL : m + 2 ≤ L)
    (Z : List Bool) (hZm : m ≤ Z.length) (tl : List (Fin 5)) :
    ∃ s, s ≤ 8 * L ^ 2 ∧
      sweepMark5.run s (initCfg5 m Z tl)
        = ⟨qAcc, (List.map in5 (Z.take m)).reverse ++ [dB], dS,
          List.replicate m dB ++ (List.map in5 (Z.drop m) ++ (dS :: tl))⟩ := by
  have h1 : 3 * m * m + 6 * m + 1 ≤ 3 * m * m + 12 * m + 12 := by omega
  have h2 : 3 * m * m + 12 * m + 12 = 3 * (m + 2) ^ 2 := by ring
  have h3 : 3 * (m + 2) ^ 2 ≤ 8 * (m + 2) ^ 2 := by
    have hp : 0 < (m + 2) ^ 2 := by positivity
    nlinarith
  have h4 : 8 * (m + 2) ^ 2 ≤ 8 * L ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hL 2)
  refine ⟨3 * m * m + 6 * m + 1, ?_, decodeMarkTM5_run m hm Z hZm tl⟩
  calc 3 * m * m + 6 * m + 1
      ≤ 3 * m * m + 12 * m + 12 := h1
    _ = 3 * (m + 2) ^ 2 := h2
    _ ≤ 8 * (m + 2) ^ 2 := h3
    _ ≤ 8 * L ^ 2 := h4

/-! ## 8. 空间界（线性 `O(|w|)`） -/

/-- **带子格数一步不减**：`left`/`right` 之间的挪动不改格数，只有「吃到左右端外空白」才 `+1`
    （停机格局是固定点）。与 `Clock.lean` 的 `step_space_le` 对偶。 -/
theorem step_space_ge {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    c.space ≤ (M.step c).space := by
  by_cases hh : M.halted c
  · rw [TM.step_of_halted M hh]
  · rw [TM.step, if_neg hh]
    obtain ⟨s, a, d⟩ := M.δ c.state c.head
    cases d with
    | stay => simp [TM.move, Cfg.space]
    | right =>
      match hr : c.right with
      | [] => simp [TM.move, Cfg.space, hr]
      | y :: r' => simp [TM.move, Cfg.space, hr]; omega
    | left =>
      match hl : c.left with
      | [] => simp [TM.move, Cfg.space, hl]
      | x :: l' => simp [TM.move, Cfg.space, hl]; omega

/-- 格数沿 `run` 单调不减。 -/
theorem space_run_ge {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (n : ℕ) :
    c.space ≤ (M.run n c).space := by
  induction n generalizing c with
  | zero => exact le_refl _
  | succ n ih => exact le_trans (step_space_ge M c) (ih (M.step c))

/-- **整机空间界**：跑到接受态之前（任意 `i ≤ 3m²+6m+1`）每一刻的带子格数都
    `≤ |Z| + m + |tl| + 3`（线性，与步数无关）。

    证法：格数单调不减（`space_run_ge`），而 `i` 之后的运行段（`run (T-i)`）仍在同一台机上，
    所以第 `i` 步的格数 `≤` 接受态的格数；后者由 `decodeMarkTM5_run` 的逐字右端算得。 -/
theorem decodeMarkTM5_space (m : ℕ) (hm : 2 ≤ m) (Z : List Bool) (hZm : m ≤ Z.length)
    (tl : List (Fin 5)) (i : ℕ) (hi : i ≤ 3 * m * m + 6 * m + 1) :
    (sweepMark5.run i (initCfg5 m Z tl)).space ≤ Z.length + m + tl.length + 3 := by
  have hT := decodeMarkTM5_run m hm Z hZm tl
  have hsplit : sweepMark5.run (3 * m * m + 6 * m + 1) (initCfg5 m Z tl)
      = sweepMark5.run (3 * m * m + 6 * m + 1 - i)
          (sweepMark5.run i (initCfg5 m Z tl)) := by
    rw [← TM.run_add]
    congr 1
    omega
  rw [hsplit] at hT
  have hmono := space_run_ge sweepMark5 (sweepMark5.run i (initCfg5 m Z tl))
    (3 * m * m + 6 * m + 1 - i)
  rw [hT] at hmono
  have hacc : (⟨qAcc, (List.map in5 (Z.take m)).reverse ++ [dB], dS,
      List.replicate m dB ++ (List.map in5 (Z.drop m) ++ (dS :: tl))⟩ :
        Cfg (Fin 10) (Fin 5)).space = Z.length + m + tl.length + 3 := by
    simp [Cfg.space, List.length_reverse, List.length_take, List.length_drop,
      List.length_map, List.length_append, List.length_replicate, Nat.min_eq_left hZm]
    omega
  rw [hacc] at hmono
  exact hmono

#print axioms decodeMarkTM5_space
#print axioms step_space_ge
#print axioms decodeMarkTM5_run
#print axioms decodeMarkTM5_run_budget
#print axioms decode5_gen
#print axioms pairing_budget5
#print axioms decode_budget5

end DecodeMark5
end PvsNP
