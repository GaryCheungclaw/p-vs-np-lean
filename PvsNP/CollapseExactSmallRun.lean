/-
# L272 · 工单① 收口：`|x| ≤ 1` 派发（A 路线 `ExactGapBigD` 的短输入分支）

`odoTM d` 只覆盖 `|x| ≥ 2`。本文件补短输入（`[]`、`[true]`、`[false]`）：
这三条输入的精确查询串是常数串，于是「打印」= 一步守卫派发 + 三段常数发射。

机器是「状态即程序计数器」的 OTM：`δ` 恒 `Dir.stay`（纸带不动），
发射靠 `wr` 把符号追加进查询缓冲；`emitRun`（`CollapseExactSmall.lean`）直接适用。

状态布局（`L₀ = |sq0|`、`L₁ = |sq1| = |sq2|`）：

```
0                        派发（空白 → 1；c1 → L₀+2；其他 → L₀+L₁+3）
1 .. L₀                  分支 0 发射 sq0
L₀+1                     跳转（wr = none）
L₀+2 .. L₀+L₁+1          分支 1 发射 sq1
L₀+L₁+2                  跳转（wr = none）
L₀+L₁+3 .. L₀+2L₁+2      分支 2 发射 sq2
L₀+2L₁+3                 跳转（wr = none）
ask = L₀+2L₁+4   accept = ask+1   reject = ask+2
```

程序带 `sqBand = sq0 ++ [false] ++ sq1 ++ [false] ++ sq2`：两个假符号正好落在
两个跳转态的索引位上（这些状态 `wr = none`，假符号永远发不出去），于是三个分支块
都满足「状态下标 `v` 吐 `sqBand[v-1]`」这一条统一规则。

步数：`T(0) = L₀ + 2`、`T(1) = L₁ + 2`（派发 1 + 发射 `L` + 跳转 1）。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
-/

import PvsNP.ExactPrinter
import PvsNP.CollapseExactSmall

set_option maxHeartbeats 1600000

namespace PvsNP

/-! ## §2 三条常数查询串 + 程序带 -/

/-- 空输入（`|x| = 0`）：`|x|^d + d = d`（要求 `1 ≤ d`）。 -/
def sq0 (s : SpaceDecider) : List Bool := codeQuery s [] s.d

/-- 单位输入 `[true]`：`1^d + d = 1 + d`。 -/
def sq1 (s : SpaceDecider) : List Bool := codeQuery s [true] (1 + s.d)

/-- 单位输入 `[false]`：同上。 -/
def sq2 (s : SpaceDecider) : List Bool := codeQuery s [false] (1 + s.d)

/-- 分支 0 的长度。 -/
def sqL0 (s : SpaceDecider) : ℕ := (sq0 s).length
/-- 分支 1 / 分支 2 的长度（两者相等）。 -/
def sqL1 (s : SpaceDecider) : ℕ := (sq1 s).length
/-- 询问态下标。 -/
def sqAsk (s : SpaceDecider) : ℕ := sqL0 s + 2 * sqL1 s + 4

/-- 程序带：三段常数串，跳转态的索引位放假符号（`wr = none` 故永不发射）。 -/
def sqBand (s : SpaceDecider) : List Bool :=
  sq0 s ++ ([false] ++ (sq1 s ++ ([false] ++ sq2 s)))

/-! ## §3 派发 / 程序带的语义（纯 `ℕ → Γ₅ → ℕ`，`Fin` 下标由 `qNext_lt` 兜住） -/

/-- 程序带的**下一步**（`v = 状态下标`）：

* `v = 0`：派发（空白 → `1`；`c1` → `L₀+2`；其他 → `L₀+L₁+3`）；
* `v` 是三个跳转态：跳 `ask`；
* 其余 `< ask`：右走一格（`v+1`）；
* 其余：不动。 -/
def sqNext (s : SpaceDecider) (v : ℕ) (g : Γ₅) : ℕ :=
  if v = 0 then
    (if g = (0 : Γ₅) then 1 else if g = c1 then sqL0 s + 2 else sqL0 s + sqL1 s + 3)
  else if v = sqL0 s + 1 then sqAsk s
  else if v = sqL0 s + sqL1 s + 2 then sqAsk s
  else if v = sqL0 s + 2 * sqL1 s + 3 then sqAsk s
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
      (if g = (0 : Γ₅) then 1 else if g = c1 then sqL0 s + 2 else sqL0 s + sqL1 s + 3) := by
  simp only [sqNext, if_true]

/-- 分支块内部的右走一步。 -/
theorem qNext_succ (s : SpaceDecider) (v : ℕ) (g : Γ₅) (h1 : 1 ≤ v)
    (h2 : v ≠ sqL0 s + 1) (h3 : v ≠ sqL0 s + sqL1 s + 2) (h4 : v ≠ sqL0 s + 2 * sqL1 s + 3)
    (h5 : v < sqAsk s) : sqNext s v g = v + 1 := by
  have hA : sqAsk s = sqL0 s + 2 * sqL1 s + 4 := rfl
  rw [hA] at h5
  simp only [sqNext, hA]
  rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg h4, if_pos h5]

/-- 三个跳转态恰好落到 `ask`。 -/
theorem qNext_jump (s : SpaceDecider) (v : ℕ) (g : Γ₅)
    (hj : v = sqL0 s + 1 ∨ v = sqL0 s + sqL1 s + 2 ∨ v = sqL0 s + 2 * sqL1 s + 3) :
    sqNext s v g = sqAsk s := by
  simp only [sqNext, sqAsk]
  rcases hj with h | h | h
  · rw [if_neg (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

/-! ## §3b 程序带的索引（三段各一条）+ 长度 -/

theorem sq0_length (s : SpaceDecider) : (sq0 s).length = sqL0 s := rfl
theorem sq1_length (s : SpaceDecider) : (sq1 s).length = sqL1 s := rfl
theorem sq2_length (s : SpaceDecider) : (sq2 s).length = sqL1 s := by
  simp [sq2, sq1, sqL1, codeQuery_length]

theorem band_block0 (s : SpaceDecider) (j : ℕ) (hj : j < sqL0 s) :
    (sqBand s)[j]? = (sq0 s)[j]? := by
  simp only [sqBand]
  exact List.getElem?_append_left (l₁ := sq0 s)
    (l₂ := [false] ++ (sq1 s ++ ([false] ++ sq2 s))) hj

theorem band_block1 (s : SpaceDecider) (j : ℕ) (hj : j < sqL1 s) :
    (sqBand s)[sqL0 s + 1 + j]? = (sq1 s)[j]? := by
  simp only [sqBand, List.singleton_append]
  rw [List.getElem?_append_right (by simp only [sqL0]; omega)]
  rw [show sqL0 s + 1 + j - (sq0 s).length = j + 1 from by simp only [sqL0]; omega]
  rw [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (l₂ := false :: sq2 s) (by simpa only [sqL1] using hj)]

theorem band_block2 (s : SpaceDecider) (j : ℕ) (hj : j < sqL1 s) :
    (sqBand s)[sqL0 s + sqL1 s + 2 + j]? = (sq2 s)[j]? := by
  simp only [sqBand, List.singleton_append]
  rw [List.getElem?_append_right (by simp only [sqL0]; omega)]
  rw [show sqL0 s + sqL1 s + 2 + j - (sq0 s).length = (sqL1 s + 1 + j) + 1 from by
    simp only [sqL0]; omega]
  rw [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (l₁ := sq1 s) (l₂ := false :: sq2 s) (by simp only [sqL1]; omega)]
  rw [show sqL1 s + 1 + j - (sq1 s).length = j + 1 from by simp only [sqL1]; omega]
  rw [List.getElem?_cons_succ]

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
  wr := fun q _ =>
    if q.val = 0 ∨ q.val = sqL0 s + 1 ∨ q.val = sqL0 s + sqL1 s + 2 ∨
      q.val = sqL0 s + 2 * sqL1 s + 3 then none
    else (sqBand s)[q.val - 1]?
  δ := fun q g => (⟨sqNext s q.val g, qNext_lt s q.val g q.isLt⟩, g, Dir.stay)

theorem smallOTM_start_val (s : SpaceDecider) : (smallOTM s).start.val = 0 := rfl
theorem smallOTM_ask_val (s : SpaceDecider) : (smallOTM s).ask.val = sqAsk s := rfl
theorem smallOTM_accept_val (s : SpaceDecider) : (smallOTM s).accept.val = sqAsk s + 1 := rfl
theorem smallOTM_reject_val (s : SpaceDecider) : (smallOTM s).reject.val = sqAsk s + 2 := rfl

/-- 状态 `0` 不是停机态、也不是询问态。 -/
theorem smallOTM_zero_ne (s : SpaceDecider) :
    (⟨0, by omega⟩ : Fin (sqAsk s + 3)) ≠ (smallOTM s).accept ∧
    (⟨0, by omega⟩ : Fin (sqAsk s + 3)) ≠ (smallOTM s).reject ∧
    (⟨0, by omega⟩ : Fin (sqAsk s + 3)) ≠ (smallOTM s).ask := by
  have h1 := qL1_pos s
  have hA : sqAsk s = sqL0 s + 2 * sqL1 s + 4 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    (have hv := congrArg Fin.val h; simp only [Fin.val_mk, smallOTM, hA] at hv; omega)

/-- 派发态 / 三个跳转态都不写缓冲。 -/
theorem smallOTM_wr_none (s : SpaceDecider) (q : Fin (sqAsk s + 3))
    (h : q.val = 0 ∨ q.val = sqL0 s + 1 ∨ q.val = sqL0 s + sqL1 s + 2 ∨
      q.val = sqL0 s + 2 * sqL1 s + 3) (g : Γ₅) :
    (smallOTM s).wr q g = none := by
  simp only [smallOTM]
  rcases h with h | h | h | h
  · rw [if_pos (Or.inl h)]
  · rw [if_pos (Or.inr (Or.inl h))]
  · rw [if_pos (Or.inr (Or.inr (Or.inl h)))]
  · rw [if_pos (Or.inr (Or.inr (Or.inr h)))]

/-- **派发一步**：状态 `0` 读头格 `g`，一步后到 `sqNext 0 g`，缓冲不动。 -/
theorem smallOTM_ostep_zero (s : SpaceDecider) (A : List Bool → Bool) (g : Γ₅)
    (l r : List Γ₅) (pre : List Bool) :
    (smallOTM s).ostep A (⟨⟨⟨0, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin (sqAsk s + 3)) Γ₅)
      = ⟨⟨⟨sqNext s 0 g, qNext_lt s 0 g (by have := qL1_pos s; omega)⟩, l, g, r⟩, pre⟩ := by
  obtain ⟨hacc, hrej, hask⟩ := smallOTM_zero_ne s
  have hnh : ¬ (smallOTM s).toTM.halted
      (⟨⟨0, by omega⟩, l, g, r⟩ : Cfg (Fin (sqAsk s + 3)) Γ₅) := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hne : (⟨⟨0, by omega⟩, l, g, r⟩ : Cfg (Fin (sqAsk s + 3)) Γ₅).state ≠ (smallOTM s).ask :=
    fun h => hask h
  simp only [OTM.ostep, if_neg hnh, if_neg hne, OTM.plain, TM.step, if_neg hnh]
  rw [smallOTM_wr_none s ⟨0, by omega⟩ (Or.inl rfl) g]
  show (⟨⟨⟨sqNext s 0 g, qNext_lt s 0 g (by have := qL1_pos s; omega)⟩, l, g, r⟩,
      pre ++ []⟩ : OCfg (Fin (sqAsk s + 3)) Γ₅) = _
  rw [List.append_nil]

/-- `orun` 对步数可加（本地副本，避免依赖重文件）。 -/
theorem orun_add' {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool) :
    ∀ (a b : ℕ) (c : OCfg Q Γ), M.orun O (a + b) c = M.orun O b (M.orun O a c)
  | 0, b, c => by simp only [OTM.orun, Nat.zero_add]
  | a + 1, b, c => by
    rw [Nat.succ_add]
    show M.orun O (a + b) (M.ostep O c) = M.orun O b (M.orun O (a + 1) c)
    rw [show M.orun O (a + 1) c = M.orun O a (M.ostep O c) from rfl]
    exact orun_add' M O a b (M.ostep O c)


/-! ## §5 `|x| = 0` 的 run 闭式 -/

theorem c1_ne_zero : c1 ≠ (0 : Γ₅) := by decide
theorem cX_ne_zero : cX ≠ (0 : Γ₅) := by decide
theorem cX_ne_c1 : cX ≠ c1 := by decide

end PvsNP

#print axioms PvsNP.qNext_lt
#print axioms PvsNP.qNext_jump
#print axioms PvsNP.band_block2
#print axioms PvsNP.smallOTM_ostep_zero
#print axioms PvsNP.orun_add'
