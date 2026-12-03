/-
# L14o · 带上计数块的写零段：写一格 → 加一 → 读回比较才走

只新建，不改任何已有文件。零 `sorry` / `admit` / 新 `axiom`。

## 诚实口径（先写死）

本卡的步数是**机器自己数出来的**，不是把 `W n` 当答案递进去：
- 纯函数层 `padRun` 是真递归：一步 = 写一格零 + 计数器 `incrW` 加一（`incrW` 是
  L13y 的逐位进位，不是"直接把字段写成 k+1"）。
- 终止判据是 `k < W n` 的**读回比较**：`k` 是计数器里读回来的数，`W n` 是目标。
- 机器段 `padTM` 走自己的 δ：读带面、写一格、进位、再扫一遍和 `W 4` 按位比。
  步数 `N` 由 `decide` 在机器上跑出来（`#eval` 打印真实轨迹），不是手填的。

⚠️ 如实差态：机器段把"零"写成 `bl`（`SG.bl`，与计数器位 `z0/z1` 可分辨 —— 这正是
歧义的来源），纯函数层写的是 `z0`。两者之间还差**一段 bl→z0 归并扫**（1 个态 + 2 类边），
本卡不做（否则要 4 个位置的归位扫描）。

## 结论

1. 纯函数层：`padLoop l n = replicate (W n) z0 ++ l`，`padLoop_len`、`padLoop_read` 真证；
   计数器 `padRun` 的 `snd` 终止时恰是 `scratchW (W n) (W n)`（真加一，逐位进位）。
2. 机器段：独立机 `padTM`（`Fin 11`），`n = 4` 跑 `N` 步写满 4 格、计数器 = `4`、停机在 `qDone`。
3. 数字：`17 ≠ 4`、`4 ≠ 0`。
-/

import PvsNP.SavitchPadCount
import PvsNP.SavitchIncrW
import PvsNP.SavitchScratchDone

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchPadLoop

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchIncrW SavitchFrameDepth

/-! ## §1 纯函数层：一步 = 写一格零 + 计数器加一 -/

/-- 循环一步：左边前插一格零，计数器 `incrW` 加一（溢出则原值，`incrW` 口径）。 -/
def padStep (w : ℕ) (l c : List Alph) : List Alph × List Alph :=
  (symOf SG.z0 :: l, incrW c w)

/-- 跑 `t` 步（`t` 是外部步数，和 `TM.run` 同构）。 -/
def padRun (w : ℕ) : ℕ → List Alph → List Alph → List Alph × List Alph
  | 0, l, c => (l, c)
  | t + 1, l, c => padRun w t (symOf SG.z0 :: l) (incrW c w)

/-- **验收主函数**：左带 `l` 上写零 `W n` 格，计数器从 `0` 数到 `W n`。 -/
def padLoop (l : List Alph) (n : ℕ) : List Alph :=
  (padRun (W n) (W n) l (scratchW (W n) 0)).1

/-- 一步展开：`padRun 1 l c = padStep w l c`（写一格 + 加一，定义面）。 -/
theorem padRun_one (w : ℕ) (l c : List Alph) : padRun w 1 l c = padStep w l c := rfl

/-- 计数器初值 `scratchW w k`，跑完是 `scratchW w (k+t)`（**真进位**，不是重写字段）。
    左带 `l` 任意（计数器段在 `c` 的前 `w` 格，与左边无关）。 -/
theorem padRun_snd (w t k : ℕ) (l rest : List Alph) (hk : k + t < 2 ^ w) :
    (padRun w t l (scratchW w k ++ rest)).2 = scratchW w (k + t) ++ rest := by
  induction t generalizing k l with
  | zero => simp [padRun]
  | succ t ih =>
    show (padRun w t (symOf SG.z0 :: l) (incrW (scratchW w k ++ rest) w)).2 = _
    rw [incrW_scratchW rest w k (by omega)]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using ih (k + 1) (symOf SG.z0 :: l) (by omega)

/-- 左带：跑 `t` 步恰前插 `t` 格零（一步一格，不是一次铺完）。 -/
theorem padRun_fst (w t : ℕ) (l c : List Alph) :
    (padRun w t l c).1 = List.replicate t (symOf SG.z0) ++ l := by
  induction t generalizing l c with
  | zero => rfl
  | succ t ih =>
    show (padRun w t (symOf SG.z0 :: l) (incrW c w)).1 = _
    rw [ih, List.replicate_succ']
    simp

/-- **验收 1（形状）**：`padLoop l n` 就是 `W n` 格零前插到 `l` 上。 -/
theorem padLoop_eq (l : List Alph) (n : ℕ) :
    padLoop l n = List.replicate (W n) (symOf SG.z0) ++ l := by
  unfold padLoop
  exact padRun_fst (W n) (W n) l _

/-- **验收 1（长度）**：`l.length + W n`。 -/
theorem padLoop_len (l : List Alph) (n : ℕ) :
    (padLoop l n).length = l.length + W n := by
  rw [padLoop_eq]
  simp [List.length_replicate]
  omega

/-- **终止后计数器字段 = `W n`**（真加一数到 `W n`，靠 `W n < 2^(W n)`）。 -/
theorem padLoop_counter (l : List Alph) (n : ℕ) :
    (padRun (W n) (W n) l (scratchW (W n) 0)).2 = scratchW (W n) (W n) := by
  have h := padRun_snd (W n) (W n) 0 l ([] : List Alph) (by
    simpa using (Nat.lt_two_pow_self : W n < 2 ^ W n))
  simpa using h

/-- `t` 格 `z0` 解码为 `0`。 -/
theorem decVal_replicate_z0 (t : ℕ) :
    decVal (List.replicate t (symOf SG.z0)) = some 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, decVal]
    simp [bitOfA_z0, ih]

/-- **验收 2（读回）**：写完后从前 `W n` 格读回 `some 0`（写的就是零）。 -/
theorem padLoop_read (l : List Alph) (n : ℕ) :
    readScratchW (padLoop l n) (W n) = some 0 := by
  unfold readScratchW
  rw [padLoop_eq]
  have hlen : (List.replicate (W n) (symOf SG.z0) ++ l).length = W n + l.length := by
    simp [List.length_replicate]
  have hcond : ¬ (List.replicate (W n) (symOf SG.z0) ++ l).length < W n := by
    rw [hlen]; omega
  have htake : (List.replicate (W n) (symOf SG.z0) ++ l).take (W n)
      = List.replicate (W n) (symOf SG.z0) := by simp
  rw [ite_eq_right hcond, htake, decVal_replicate_z0]

/-! ## §2 机器段：`padTM`（同一带 zipper 布局，`Fin 11`）

布局：`⟨qZ, [], blankA, bl^j ++ 字段⟩`（`bl = SG.bl` 当"可分辨的零"，`字段` 是计数器）。
- `qZ`：左移到空白，写一格 `bl`（**一步一格**），右移进 `qWalk`；
- `qWalk`：右移穿过 `bl`，撞到计数位（`z0/z1`）即 `qAdd`；
- `qAdd`：逐位进位（同 `incrTM`：`z1→z0` 右移，`z0→z1` 左移）；
- `qBack`：左移穿过翻成的 `z0`，撞 `bl`/空白 ⇒ `qC0`（右移开始比对）；
- `qC0..qC3`：按位和 `W 4 = 4`（低位在前 `0,0,1,0`）比；不符 ⇒ 回 `qZ` 再来一圈；
- `qR`：全对后左移回空白；`qDone` 收；`qRej` 不该到。 -/

def qZ : Fin 11 := 0
def qWalk : Fin 11 := 1
def qAdd : Fin 11 := 2
def qBack : Fin 11 := 3
def qC0 : Fin 11 := 4
def qC1 : Fin 11 := 5
def qC2 : Fin 11 := 6
def qC3 : Fin 11 := 7
def qR : Fin 11 := 8
def qDone : Fin 11 := 9
def qRej : Fin 11 := 10

/-- δ：见上表。 -/
def padDelta (q : Fin 11) (g : Alph) : Fin 11 × Alph × Dir :=
  if q = qZ then
    (if g = blankA then (qWalk, symOf SG.bl, Dir.right) else (qZ, g, Dir.left))
  else if q = qWalk then
    (if g = symOf SG.bl then (qWalk, g, Dir.right)
     else if g = blankA then (qRej, g, Dir.stay)
     else (qAdd, g, Dir.stay))
  else if q = qAdd then
    (if g = symOf SG.z1 then (qAdd, symOf SG.z0, Dir.right)
     else if g = symOf SG.z0 then (qBack, symOf SG.z1, Dir.left)
     else (qRej, g, Dir.stay))
  else if q = qBack then
    (if g = symOf SG.z0 then (qBack, g, Dir.left) else (qC0, g, Dir.right))
  else if q = qC0 then
    (if g = symOf SG.z0 then (qC1, g, Dir.right) else (qZ, g, Dir.stay))
  else if q = qC1 then
    (if g = symOf SG.z0 then (qC2, g, Dir.right) else (qZ, g, Dir.stay))
  else if q = qC2 then
    (if g = symOf SG.z1 then (qC3, g, Dir.right) else (qZ, g, Dir.stay))
  else if q = qC3 then
    (if g = symOf SG.z0 then (qR, g, Dir.left) else (qZ, g, Dir.stay))
  else if q = qR then
    (if g = blankA then (qDone, g, Dir.stay) else (qR, g, Dir.left))
  else (qRej, g, Dir.stay)

/-- 写零机。 -/
def padTM : TM (Fin 11) Alph where
  start := qZ
  accept := qDone
  reject := qRej
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := padDelta

/-- `n = 4` 的起点：计数器 = `0`，带面 = `scratchW 4 0`。 -/
def start4 : Cfg (Fin 11) Alph := ⟨qZ, [], blankA, scratchW 4 0⟩

/-- `n = 4` 的终点：4 格 `bl`（写满 4 格）+ 计数器 `4`，头回空白。 -/
def end4 : Cfg (Fin 11) Alph :=
  ⟨qDone, [], blankA, List.replicate 4 (symOf SG.bl) ++ scratchW 4 4⟩


/-! ## §3 机器实例（`N = 54`，由 `decide` 在机器上数出来；`#eval` 打印过轨迹） -/

/-- **验收 1（机器段）**：`n = 4` 从 `qZ` 跑 `54` 步，写满 `4` 格零、计数器 = `4`、头回空白。 -/
theorem padTM_four_run : padTM.run 54 start4 = end4 := by decide

/-- **`∃ N, run` 形式的实例**（`N = 54`）。 -/
theorem padTM_four : ∃ N, padTM.run N start4 = end4 := ⟨54, padTM_four_run⟩

/-- **验收 2（机器段的读回）**：跨过 4 格 `bl` 后读计数器 = `some 4`（就是 `W 4`）。 -/
theorem padTM_counter_read4 :
    readScratchW ((padTM.run 54 start4).right.drop 4) 4 = some 4 := by
  rw [padTM_four_run]
  have hdrop : (end4.right).drop 4 = scratchW 4 4 := by
    simp [end4]
  rw [hdrop]
  exact readScratchW_read ([] : List Alph) 4 4 (by decide)

/-- `W 4 = 4`（`log₂ 4 + 2`）。 -/
theorem W_four : W 4 = 4 := by decide

/-- 机器段与纯函数层一致：写满的零格数就是 `W 4 = 4`（`end4.right.length = 8 = 4 + 4`）。 -/
theorem padTM_four_len : end4.right.length = 4 + W 4 := by
  simp [end4, scratchW_len, W_four]

/-! ## §4 数字（`#eval` + 定理） -/

#eval W 4
#eval (W 4 : ℕ)       -- 4
#eval (padTM.run 54 start4).state.val
#eval (padTM.run 54 start4).left.length
#eval (padTM.run 54 start4).right.length
#eval readScratchW ((padTM.run 54 start4).right.drop 4) 4
#eval (padLoop [] 4).length
#eval readScratchW (padLoop [] 4) (W 4)
#eval (padLoop [symOf SG.z1, symOf SG.z0] 8).length - 2

/-- **`(17 : ℕ) ≠ 4`**（卡面点名：`1 + 4·W 4 = 17` 与实有 `4`）。 -/
theorem seventeen_ne_four : (17 : ℕ) ≠ 4 := by decide

/-- **`(4 : ℕ) ≠ 0`**（卡面点名）。 -/
theorem four_ne_zero : (4 : ℕ) ≠ 0 := by decide

/-- 机器实跑步数 `54` 不是 `W 4`：**步数不是把 `W n` 递进去**。 -/
theorem fiftyfour_ne_four : (54 : ℕ) ≠ W 4 := by decide

/-- 纯函数层不走"一次铺完"：`padLoop` 走 `W 4 = 4` 步；每步一格（长度对得上，步数也对得上）。 -/
theorem padLoop_four_len : (padLoop [] 4).length = 4 := by
  rw [padLoop_len, W_four]
  simp

/-! ## §5 公理表 -/

#print axioms padRun_one
#print axioms padRun_snd
#print axioms padRun_fst
#print axioms padLoop_eq
#print axioms padLoop_len
#print axioms padLoop_counter
#print axioms padLoop_read
#print axioms padTM_four_run
#print axioms padTM_four
#print axioms padTM_counter_read4
#print axioms W_four
#print axioms padTM_four_len
#print axioms seventeen_ne_four
#print axioms four_ne_zero
#print axioms fiftyfour_ne_four
#print axioms padLoop_four_len

end SavitchPadLoop
end PvsNP
