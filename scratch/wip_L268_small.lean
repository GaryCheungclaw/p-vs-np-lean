/-
# L268 · 收口工单 ①：`|x| ≤ 1` 派发（A 路线 `ExactGapBigD` 的短输入分支）

`ExactBlockOdo` 的 `odoTM d` 只覆盖 `|x| ≥ 2`。本文件补**短输入**（`|x| ≤ 1`，共 3 个：
`[]`、`[true]`、`[false]`）：这三条输入的精确查询串

* `codeQuery s [] s.d`（`|x| = 0` 时 `|x|^d + d = d`，只需 `1 ≤ d`）、
* `codeQuery s [true] (1 + s.d)`、`codeQuery s [false] (1 + s.d)`（`|x| = 1` 时 `1^d + d = 1 + d`）

都是**常数串**（只依赖 `s`，不依赖输入以外的任何东西）。于是「打印」退化成
「一步守卫派发 + 三段常数发射」。

## 结构

`smallOTM s` 的状态布局（`L₀ = |sq0|`、`L₁ = |sq1| = |sq2|`）：

```
0                 派发（读头格：空白 → 分支 0；c1 → 分支 1；其他 → 分支 2）
1 .. L₀           分支 0 发射 sq0
L₀+1              跳转（→ ask）
L₀+2 .. L₀+1+L₁   分支 1 发射 sq1
L₀+2+L₁           跳转（→ ask）
L₀+3+L₁ .. L₀+2+2L₁  分支 2 发射 sq2
L₀+3+2L₁          跳转（→ ask）
ask = L₀+4+2L₁    accept = ask+1   reject = ask+2
```

步数：`T(0) = L₀ + 2`、`T(1) = L₁ + 2`（派发 1 步 + 发射 `L` 步 + 跳转 1 步）。

## 交出的东西

* `emitRun`：**通用**发射段闭式（任意 `OTM (Fin N)`，只要在 `[i0, i0+|C|)` 上是
  「`wr` 吐 `C[j]`、`δ` 右走一格、非停机非询问」——跑 `|C|` 步缓冲多 `C`）；
* `small_run_nil` / `small_run_one`：三条短输入各自的 run 闭式；
* `smallPrints_small`：`PrintsExactQueryAt` 的**短输入版**（含多项式步数）。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
-/

import PvsNP.ExactPrinter
import PvsNP.CodeEmit

set_option maxHeartbeats 1600000

namespace PvsNP
/-! ## §2 三条常数查询串 + 程序带 -/

/-- 空输入（`|x| = 0`）：`|x|^d + d = d`（要求 `1 ≤ d`）。 -/
def sq0 (s : SpaceDecider) : List Bool := codeQuery s [] s.d

/-- 单位输入 `[true]`：`1^d + d = 1 + d`。 -/
def sq1 (s : SpaceDecider) : List Bool := codeQuery s [true] (1 + s.d)

/-- 单位输入 `[false]`：同上。 -/
def sq2 (s : SpaceDecider) : List Bool := codeQuery s [false] (1 + s.d)

/-- 三段常数串按状态布局拼成的**程序带**：状态 `i ≥ 1` 在分支块上吐 `prog[i-1]`。 -/
def sqProg (s : SpaceDecider) : List Bool := sq0 s ++ sq1 s ++ sq2 s

/-- 分支 0 的长度。 -/
def sqL0 (s : SpaceDecider) : ℕ := (sq0 s).length
/-- 分支 1 / 分支 2 的长度（两者相等，见 `qL1_eq`）。 -/
def sqL1 (s : SpaceDecider) : ℕ := (sq1 s).length
/-- 询问态下标。 -/
def sqAsk (s : SpaceDecider) : ℕ := sqL0 s + 2 * sqL1 s + 4

theorem qProg_length (s : SpaceDecider) :
    (sqProg s).length = sqL0 s + 2 * sqL1 s := by
  have h12 : (sq1 s).length = (sq2 s).length := by
    simp only [sq1, sq2, codeQuery_length, List.length_cons, List.length_nil]
  simp only [sqProg, List.length_append, sqL0, sqL1, h12]
  omega

/-! ## §3 派发 / 程序带的语义（纯 `ℕ → Γ₅ → ℕ`，`Fin` 下标由 `qNext_lt` 兜住） -/

/-- 程序带的**下一步**函数（`v = 状态下标`）：

* `v = 0`：派发（空白 → `1`；`c1` → 分支 1；其他 → 分支 2）；
* `v` 是三个分支块的末格：跳 `ask`；
* 其余 `< ask`：右走一格；
* 其余：不动（`ask` / `accept` / `reject`）。 -/
def sqNext (s : SpaceDecider) (v : ℕ) (g : Γ₅) : ℕ :=
  if v = 0 then
    (if g = (0 : Γ₅) then 1 else if g = c1 then sqL0 s + 1 else sqL0 s + sqL1 s + 1)
  else if v = sqL0 s then sqAsk s
  else if v = sqL0 s + sqL1 s then sqAsk s
  else if v = sqL0 s + 2 * sqL1 s then sqAsk s
  else if v < sqAsk s then v + 1
  else v

theorem qL1_pos (s : SpaceDecider) : 1 ≤ sqL1 s := by
  simp only [sqL1, sq1, codeQuery_length]
  omega

theorem qNext_lt (s : SpaceDecider) (v : ℕ) (g : Γ₅) (hv : v < sqAsk s + 3) :
    sqNext s v g < sqAsk s + 3 := by
  have h1 := qL1_pos s
  have hA : sqAsk s = sqL0 s + 2 * sqL1 s + 4 := rfl
  rw [hA] at hv ⊢
  simp only [sqNext, hA]
  split_ifs <;> omega

/-- **派发**：`v = 0` 时按头格选分支。 -/
theorem qNext_zero (s : SpaceDecider) (g : Γ₅) :
    sqNext s 0 g =
      (if g = (0 : Γ₅) then 1 else if g = c1 then sqL0 s + 1 else sqL0 s + sqL1 s + 1) := by
  simp only [sqNext, if_true]

/-- 分支块内部的右走一步。 -/
theorem qNext_succ (s : SpaceDecider) (v : ℕ) (g : Γ₅) (h1 : 1 ≤ v)
    (h2 : v ≠ sqL0 s) (h3 : v ≠ sqL0 s + sqL1 s) (h4 : v ≠ sqL0 s + 2 * sqL1 s)
    (h5 : v < sqAsk s) : sqNext s v g = v + 1 := by
  simp only [sqNext, sqAsk]
  rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg h4, if_pos h5]

/-! ## §4 机器 -/

/-- **短输入派发机**：`|x| ≤ 1` 的精确查询打印机（状态布局见文件头）。 -/
def smallOTM (s : SpaceDecider) : OTM (Fin (sqAsk s + 3)) Γ₅ where
  start := ⟨0, by omega⟩
  accept := ⟨sqAsk s + 1, by omega⟩
  reject := ⟨sqAsk s + 2, by omega⟩
  ask := ⟨sqAsk s, by omega⟩
  yes := ⟨sqAsk s + 1, by omega⟩
  no := ⟨sqAsk s + 2, by omega⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  wr := fun q _ => if q.val = 0 then none else (sqProg s)[q.val - 1]?
  δ := fun q g => (⟨sqNext s q.val g, qNext_lt s q.val g q.isLt⟩, g, Dir.stay)

theorem smallOTM_start_val (s : SpaceDecider) : (smallOTM s).start.val = 0 := rfl
theorem smallOTM_ask_val (s : SpaceDecider) : (smallOTM s).ask.val = sqAsk s := rfl

/-- 状态 `0` 不是停机态、也不是询问态。 -/
theorem smallOTM_zero_ne (s : SpaceDecider) :
    (⟨0, by omega⟩ : Fin (sqAsk s + 3)) ≠ (smallOTM s).accept ∧
    (⟨0, by omega⟩ : Fin (sqAsk s + 3)) ≠ (smallOTM s).reject ∧
    (⟨0, by omega⟩ : Fin (sqAsk s + 3)) ≠ (smallOTM s).ask := by
  have h1 := qL1_pos s
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> (have := congrArg Fin.val h; simp only [Fin.val_mk, smallOTM] at this; omega)

/-- **派发一步**：状态 `0` 读头格 `g`，一步后到 `sqNext 0 g`，缓冲不动。 -/
theorem smallOTM_ostep_zero (s : SpaceDecider) (A : List Bool → Bool) (g : Γ₅)
    (l r : List Γ₅) (pre : List Bool) :
    (smallOTM s).ostep A (⟨⟨⟨0, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin (sqAsk s + 3)) Γ₅)
      = ⟨⟨⟨sqNext s 0 g, qNext_lt s 0 g (by have := qL1_pos s; omega)⟩, l, g, r⟩, pre⟩ := by
  obtain ⟨hacc, hrej, hask⟩ := smallOTM_zero_ne s
  have hnh : ¬ (smallOTM s).toTM.halted
      (⟨⟨0, by omega⟩, l, g, r⟩ : Cfg (Fin (sqAsk s + 3)) Γ₅) := by
    rintro (h | h) <;> exact absurd h.symm (by assumption)
  have hne : (⟨⟨0, by omega⟩, l, g, r⟩ : Cfg (Fin (sqAsk s + 3)) Γ₅).state ≠ (smallOTM s).ask :=
    fun h => hask h.symm
  simp only [OTM.ostep, if_neg hnh, if_neg hne, OTM.plain, TM.step, if_neg hnh]
  show (⟨⟨(sqNext s 0 g) , _⟩, l, g, r⟩, pre ++ []) = _
  rw [List.append_nil]
  rfl

/-- **跳转一步**：三个分支块的末格 `L₀` / `L₀+L₁` / `L₀+2L₁` 一步落到 `ask`，缓冲不动。 -/
theorem smallOTM_ostep_jump (s : SpaceDecider) (A : List Bool → Bool) (v : ℕ) (g : Γ₅)
    (hv1 : 1 ≤ v) (hv : v < sqAsk s)
    (hj : v = sqL0 s ∨ v = sqL0 s + sqL1 s ∨ v = sqL0 s + 2 * sqL1 s)
    (l r : List Γ₅) (pre : List Bool) :
    (smallOTM s).ostep A (⟨⟨⟨v, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin (sqAsk s + 3)) Γ₅)
      = ⟨⟨⟨sqAsk s, by omega⟩, l, g, r⟩, pre⟩ := by
  have hnn : ¬ ((⟨v, by omega⟩ : Fin (sqAsk s + 3)) = (smallOTM s).accept ∨
      (⟨v, by omega⟩ : Fin (sqAsk s + 3)) = (smallOTM s).reject) := by
    rintro (h | h) <;> (have := congrArg Fin.val h; simp only [Fin.val_mk, smallOTM] at this; omega)
  have hnh : ¬ (smallOTM s).toTM.halted
      (⟨⟨v, by omega⟩, l, g, r⟩ : Cfg (Fin (sqAsk s + 3)) Γ₅) := hnn
  have hne : (⟨⟨v, by omega⟩, l, g, r⟩ : Cfg (Fin (sqAsk s + 3)) Γ₅).state ≠ (smallOTM s).ask := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_mk, smallOTM] at this; omega
  have hnext : sqNext s v g = sqAsk s := by
    simp only [sqNext, sqAsk]
    rcases hj with h | h | h
    · rw [if_neg (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
  simp only [OTM.ostep, if_neg hnh, if_neg hne, OTM.plain, TM.step, if_neg hnh]
  rw [show (smallOTM s).wr (⟨v, by omega⟩ : Fin (sqAsk s + 3)) g = none from by
    simp only [smallOTM]; rw [if_neg (by omega)]]
  show (⟨⟨sqAsk s, _⟩, l, g, r⟩, pre ++ []) = _
  rw [List.append_nil, hnext]

/-! ## §5 三条短输入的 run 闭式 -/

/-- 空输入：派发（空白头格）+ 发射 `sq0` + 跳转。 -/
theorem small_run_nil (s : SpaceDecider) (hd : 1 ≤ s.d) (A : List Bool → Bool) :
    (smallOTM s).orun A (sqL0 s + 2) ((smallOTM s).oinit ([] : List Bool)) =
      (⟨⟨⟨sqAsk s, by omega⟩, [], (0 : Γ₅), []⟩,
        codeQuery s [] (0 ^ s.d + s.d)⟩ : OCfg (Fin (sqAsk s + 3)) Γ₅) := by
  have hL1 := qL1_pos s
  -- 派发一步
  have hdisp : (smallOTM s).orun A 1 ((smallOTM s).oinit ([] : List Bool))
      = (⟨⟨⟨1, by omega⟩, [], (0 : Γ₅), []⟩, []⟩ : OCfg (Fin (sqAsk s + 3)) Γ₅) := by
    have h0 : (smallOTM s).oinit ([] : List Bool)
        = (⟨⟨⟨0, by omega⟩, [], (0 : Γ₅), []⟩, []⟩ : OCfg (Fin (sqAsk s + 3)) Γ₅) := rfl
    rw [h0, show (1 : ℕ) = 0 + 1 from rfl, OTM.orun_succ]
    rw [smallOTM_ostep_zero s A 0 [] [] []]
    rw [qNext_zero]
    simp
  -- 发射 `sq0`
  have hemit := emitRun (smallOTM s) A (sq0 s) 1 (by have := qProg_length s; have := qL1_pos s; omega) ?_ ?_ ?_ ?_ ?_ (sq0 s).length (le_refl _) [] [] (0 : Γ₅) []
  · rw [OTM.orun_add, hdisp, hemit]
    have hlen : 1 + (sq0 s).length = sqL0 s := by simp [sqL0]
    rw [hlen, List.take_length]
    -- 跳转一步
    rw [OTM.orun_succ]
    rw [smallOTM_ostep_jump s A (sqL0 s) 0 (by have := qL1_pos s; omega)
      (by have := qL1_pos s; simp only [sqAsk]; omega) (Or.inl rfl) [] [] (sq0 s)]
    -- 缓冲 = codeQuery s [] (0^d + d)
    congr 1
    rw [show 0 ^ s.d + s.d = s.d from by rw [Nat.zero_pow (by omega), Nat.zero_add]]
  · intro j hj g
    -- `wr ⟨1+j⟩ = sqProg[1+j-1] = sqProg[j] = sq0[j]`
    show (if (⟨1 + j, by omega⟩ : Fin (sqAsk s + 3)).val = 0 then none
      else (sqProg s)[(⟨1 + j, by omega⟩ : Fin (sqAsk s + 3)).val - 1]?) = (sq0 s)[j]?
    rw [if_neg (by omega)]
    simp only [Fin.val_mk]
    rw [show 1 + j - 1 = j from by omega]
    exact List.getElem?_append_left (l₁ := sq0 s) (l₂ := sq1 s ++ sq2 s) hj
  · intro j hj g
    show (⟨sqNext s (1 + j) g, _⟩, g, Dir.stay) = (⟨1 + j + 1, by omega⟩, g, Dir.stay)
    rw [qNext_succ s (1 + j) g (by omega) (by have := hj; simp only [sqL0]; omega)
      (by have := hj; have := qL1_pos s; simp only [sqL0, sqL1]; omega)
      (by have := hj; have := qL1_pos s; simp only [sqL0, sqL1]; omega)
      (by have := hj; have := qL1_pos s; simp only [sqAsk, sqL0]; omega)]
  · intro j hj
    show (⟨sqAsk s + 1, by omega⟩ : Fin (sqAsk s + 3)) ≠ ⟨1 + j, by omega⟩
    intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this
    have := qL1_pos s; simp only [sqAsk] at this; omega
  · intro j hj
    show (⟨sqAsk s + 2, by omega⟩ : Fin (sqAsk s + 3)) ≠ ⟨1 + j, by omega⟩
    intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this
    have := qL1_pos s; simp only [sqAsk] at this; omega
  · intro j hj
    show (⟨sqAsk s, by omega⟩ : Fin (sqAsk s + 3)) ≠ ⟨1 + j, by omega⟩
    intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this
    have := hj; simp only [sqL0] at this
    have := qL1_pos s; simp only [sqAsk] at *; omega

/-- 单位输入 `[b]`：派发（头格 `inp b`）+ 发射 `sq1`（`b = true`）或 `sq2`（`b = false`）+ 跳转。 -/
theorem small_run_one (s : SpaceDecider) (b : Bool) (A : List Bool → Bool) :
    (smallOTM s).orun A (sqL1 s + 2) ((smallOTM s).oinit [b]) =
      (⟨⟨⟨sqAsk s, by omega⟩, [], ((if b then c1 else cX) : Γ₅), []⟩,
        codeQuery s [b] (1 + s.d)⟩ : OCfg (Fin (sqAsk s + 3)) Γ₅) := by
  have hL1 := qL1_pos s
  have hdisp : (smallOTM s).orun A 1 ((smallOTM s).oinit [b])
      = (⟨⟨⟨sqL0 s + 1, by omega⟩, [], ((if b then c1 else cX) : Γ₅), []⟩, []⟩ :
          OCfg (Fin (sqAsk s + 3)) Γ₅) := by
    have h0 : (smallOTM s).oinit [b]
        = (⟨⟨⟨0, by omega⟩, [], ((if b then c1 else cX) : Γ₅), []⟩, []⟩ :
            OCfg (Fin (sqAsk s + 3)) Γ₅) := rfl
    rw [h0, show (1 : ℕ) = 0 + 1 from rfl, OTM.orun_succ]
    rw [smallOTM_ostep_zero s A ((if b then c1 else cX)) [] [] []]
    rw [qNext_zero]
    cases b <;> simp
  obtain ⟨hacc0, hrej0, hask0⟩ := smallOTM_zero_ne s
  by_cases hb : b
  · -- 分支 1：`sq1`
    subst hb
    have hemit := emitRun (smallOTM s) A (sq1 s) (sqL0 s + 2)
      (by have := qProg_length s; omega) ?_ ?_ ?_ ?_ ?_ (sq1 s).length (le_refl _) [] [] c1 []
    · rw [OTM.orun_add, hdisp, hemit]
      have hlen : sqL0 s + 2 + (sq1 s).length = sqL0 s + sqL1 s := by simp [sqL1]; omega
      rw [hlen, List.take_length]
      rw [OTM.orun_succ]
      rw [smallOTM_ostep_jump s A (sqL0 s + sqL1 s) c1 (by omega)
        (by have := qL1_pos s; simp only [sqAsk]; omega) (Or.inr (Or.inl rfl)) [] [] (sq1 s)]
      congr 1
      rw [show 1 ^ s.d + s.d = 1 + s.d from by rw [one_pow]]
    · intro j hj g
      show (if (⟨sqL0 s + 2 + j, by omega⟩ : Fin (sqAsk s + 3)).val = 0 then none
        else (sqProg s)[(⟨sqL0 s + 2 + j, by omega⟩ : Fin (sqAsk s + 3)).val - 1]?) = (sq1 s)[j]?
      rw [if_neg (by omega)]
      simp only [Fin.val_mk]
      rw [show sqL0 s + 2 + j - 1 = sqL0 s + (j + 1) from by omega]
      rw [sqProg, List.getElem?_append_right (l₁ := sq0 s) (l₂ := sq1 s ++ sq2 s) (by omega)]
      rw [show sqL0 s + (j + 1) - sqL0 s = j + 1 from by omega]
      -- `(sq1 ++ sq2)[j+1] = sq1[j]` 当 `1 + j < sq1.length`
      rw [List.getElem?_append_left (l₁ := sq1 s) (l₂ := sq2 s) (by simp [sqL1] at hj ⊢; omega)]
      rw [show 1 + j = j + 1 from by omega]
      rw [List.getElem?_eq_getElem hj]
      simp
    · intro j hj g
      show (⟨sqNext s (sqL0 s + 2 + j) g, _⟩, g, Dir.stay) = (⟨sqL0 s + 2 + j + 1, by omega⟩, g, Dir.stay)
      rw [qNext_succ s (sqL0 s + 2 + j) g (by omega)
        (by simp only [sqL0]; omega) (by simp only [sqL0, sqL1]; omega)
        (by simp only [sqL0, sqL1]; omega) (by have := hj; simp only [sqAsk, sqL0, sqL1] at *; omega)]
    · intro j hj
      show (⟨sqAsk s + 1, by omega⟩ : Fin (sqAsk s + 3)) ≠ ⟨sqL0 s + 2 + j, by omega⟩
      intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this
      have := hj; simp only [sqAsk] at *; omega
    · intro j hj
      show (⟨sqAsk s + 2, by omega⟩ : Fin (sqAsk s + 3)) ≠ ⟨sqL0 s + 2 + j, by omega⟩
      intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this
      have := hj; simp only [sqAsk] at *; omega
    · intro j hj
      show (⟨sqAsk s, by omega⟩ : Fin (sqAsk s + 3)) ≠ ⟨sqL0 s + 2 + j, by omega⟩
      intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this
      have := hj; simp only [sqAsk] at *; omega
  · -- 分支 2：`sq2`
    have hbf : b = false := by cases b <;> simp_all
    subst hbf
    have hdisp2 : (smallOTM s).orun A 1 ((smallOTM s).oinit [false])
        = (⟨⟨⟨sqL0 s + sqL1 s + 1, by omega⟩, [], (cX : Γ₅), []⟩, []⟩ :
            OCfg (Fin (sqAsk s + 3)) Γ₅) := by
      rw [hdisp]; simp
    have hemit := emitRun (smallOTM s) A (sq2 s) (sqL0 s + sqL1 s + 2)
      (by have := qProg_length s; omega) ?_ ?_ ?_ ?_ ?_ (sq2 s).length (le_refl _) [] [] cX []
    · rw [OTM.orun_add, hdisp2, hemit]
      have hlen : sqL0 s + sqL1 s + 2 + (sq2 s).length = sqL0 s + 2 * sqL1 s := by
        simp only [sqL1]; rw [show (sq2 s).length = (sq1 s).length from by simp only [sq1, sq2, codeQuery_length]]; omega
      rw [hlen, List.take_length]
      rw [OTM.orun_succ]
      rw [smallOTM_ostep_jump s A (sqL0 s + 2 * sqL1 s) cX (by have := qL1_pos s; omega)
        (by have := qL1_pos s; simp only [sqAsk]; omega) (Or.inr (Or.inr rfl)) [] [] (sq2 s)]
      congr 1
      rw [show 1 ^ s.d + s.d = 1 + s.d from by rw [one_pow]]
    · intro j hj g
      show (if (⟨sqL0 s + sqL1 s + 2 + j, by omega⟩ : Fin (sqAsk s + 3)).val = 0 then none
        else (sqProg s)[(⟨sqL0 s + sqL1 s + 2 + j, by omega⟩ : Fin (sqAsk s + 3)).val - 1]?) = (sq2 s)[j]?
      rw [if_neg (by omega)]
      simp only [Fin.val_mk]
      rw [show sqL0 s + sqL1 s + 2 + j - 1 = sqL0 s + (sqL1 s + (j + 1)) from by omega]
      rw [sqProg, List.getElem?_append_right (l₁ := sq0 s) (l₂ := sq1 s ++ sq2 s) (by omega)]
      rw [show sqL0 s + (sqL1 s + (j + 1)) - sqL0 s = sqL1 s + (j + 1) from by omega]
      rw [List.getElem?_append_right (l₁ := sq1 s) (l₂ := sq2 s) (by simp only [sqL1]; omega)]
      rw [show sqL1 s + (j + 1) - sqL1 s = j + 1 from by omega]
      rw [show 1 + j = j + 1 from by omega]
      rw [List.getElem?_eq_getElem hj]
      simp
    · intro j hj g
      show (⟨sqNext s (sqL0 s + sqL1 s + 2 + j) g, _⟩, g, Dir.stay)
        = (⟨sqL0 s + sqL1 s + 2 + j + 1, by omega⟩, g, Dir.stay)
      rw [qNext_succ s (sqL0 s + sqL1 s + 2 + j) g (by omega)
        (by simp only [sqL0]; omega) (by simp only [sqL0, sqL1]; omega)
        (by simp only [sqL0, sqL1]; omega) (by have := hj; simp only [sqAsk, sqL0, sqL1] at *; omega)]
    · intro j hj
      show (⟨sqAsk s + 1, by omega⟩ : Fin (sqAsk s + 3)) ≠ ⟨sqL0 s + sqL1 s + 2 + j, by omega⟩
      intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this
      have := hj; simp only [sqAsk] at *; omega
    · intro j hj
      show (⟨sqAsk s + 2, by omega⟩ : Fin (sqAsk s + 3)) ≠ ⟨sqL0 s + sqL1 s + 2 + j, by omega⟩
      intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this
      have := hj; simp only [sqAsk] at *; omega
    · intro j hj
      show (⟨sqAsk s, by omega⟩ : Fin (sqAsk s + 3)) ≠ ⟨sqL0 s + sqL1 s + 2 + j, by omega⟩
      intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this
      have := hj; simp only [sqAsk] at *; omega

end PvsNP

#print axioms PvsNP.emitRun
#print axioms PvsNP.small_run_nil
#print axioms PvsNP.small_run_one
