import PvsNP.HeadTM3
import PvsNP.ShiftTM
import PvsNP.SpaceBound

/-!
# P15 `MoveBlkH`：跨块搬运机 `moveBlk`（把 `hw^g` 块搬进乘积块）

对账表见 `NOTES_P14_PLAN.md`。本文件交第二块（卡片第三步 2）。

## 为什么不能「原地挪」

`addTM` 只吃相邻两块（中间恰好一个分隔符）。`mulTape` 的出口是

```
hw^p hx hw^q ho hw^m ho hw^g ho T          （p = q*m 是乘积块，hx 是擦痕标记）
```

`g` 块被 `q`、`m` 两块和三个分隔符挡在右边。一元块**没有标签**，所以「把 `g` 块搬到
乘积块右边」等价于「在乘积块后面补 `g` 格 `hw`，并把挡路的区域抹成 `hz`」——
**不需要真的搬符号**（那是 O(n·k) 的移位）。

## 机器（四相 + 计数器）

```
① 1：扫乘积块 hw，撞 hx → 2
② 2：扫 q 块 hw，撞 ho → 3
③ 3：扫 m 块 hw，撞 ho → 4
④ 4：标 g 块（hw ↦ hs），撞 ho → 5（转身向左）
⑤ 5..：左行擦除：hs 计数（+2）、hw/ho 擦成 hz（状态不动）
⑥ 撞 hx：写 hw、右移、计数 −2（转写模式，状态 3+2g）
⑦ 写模式（状态 5+2k）：读 hz 写 hw、右移、−2；状态 5 = 停机
```

入口 `hw^p hx hw^q ho hw^m ho hw^g ho T`（读头压乘积块首格），
`p + 2q + 2m + 3g + 7` 步后出口 `hw^(p+g)` 块、读空白、右带 `hz^(q+m+2) ho T`。
零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace MoveBlkH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-! ## 1. 机器 -/

/-- `moveBlk` 的转移函数。`0` = 停机；`1..4` 是右行相位；`5+2k` 是擦除/写相位（`k` 为计数）。 -/
def mvδ (s : ℕ) (x : ΓH) : ℕ × ΓH × Dir :=
  if s = 0 then (0, x, Dir.stay)
  else if s = 1 then (if x = hw then (1, hw, Dir.right) else (2, x, Dir.right))
  else if s = 2 then (if x = hw then (2, hw, Dir.right) else (3, x, Dir.right))
  else if s = 3 then (if x = hw then (3, hw, Dir.right) else (4, x, Dir.right))
  else if s = 4 then (if x = hw then (4, hs, Dir.right) else (5, x, Dir.left))
  else if x = hs then (s + 2, hz, Dir.left)
  else if x = hx then (s - 2, hw, Dir.right)
  else if x = hz then (if s = 5 then (0, hz, Dir.stay) else (s - 2, hw, Dir.right))
  else (s, hz, Dir.left)

/-- 跨块搬运机。`accept = reject = 0`。 -/
def moveBlk : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := mvδ

/-- 总步数：`p + 2q + 2m + 3g + 7`。 -/
def moveBlkSteps (p q m g : ℕ) : ℕ := p + 2 * q + 2 * m + 3 * g + 7

theorem moveBlk_blank : moveBlk.blank = hz := rfl

theorem moveBlk_not_halted (s : ℕ) (hs0 : s ≠ 0) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ¬ moveBlk.halted (⟨s, L, a, R⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, moveBlk, hs0]

/-! ## 2. 转移表（各相位的具体值） -/

theorem d1_hw : mvδ 1 hw = (1, hw, Dir.right) := by decide

theorem d1_other (x : ΓH) (h : x ≠ hw) : mvδ 1 x = (2, x, Dir.right) := by
  simp [mvδ, h]

theorem d2_hw : mvδ 2 hw = (2, hw, Dir.right) := by decide

theorem d2_other (x : ΓH) (h : x ≠ hw) : mvδ 2 x = (3, x, Dir.right) := by
  simp [mvδ, h]

theorem d3_hw : mvδ 3 hw = (3, hw, Dir.right) := by decide

theorem d3_other (x : ΓH) (h : x ≠ hw) : mvδ 3 x = (4, x, Dir.right) := by
  simp [mvδ, h]

theorem d4_hw : mvδ 4 hw = (4, hs, Dir.right) := by decide

theorem d4_other (x : ΓH) (h : x ≠ hw) : mvδ 4 x = (5, x, Dir.left) := by
  simp [mvδ, h]

/-- 擦除相（`s ≥ 5`）读 `hw`：擦成 `hz`、左移、状态不动。 -/
theorem dst_hw (s : ℕ) (h : 5 ≤ s) : mvδ s hw = (s, hz, Dir.left) := by
  have h0 : ¬(s = 0) := by omega
  have h1 : ¬(s = 1) := by omega
  have h2 : ¬(s = 2) := by omega
  have h3 : ¬(s = 3) := by omega
  have h4 : ¬(s = 4) := by omega
  have hw_ne_hs : ¬(hw = hs) := by decide
  have hw_ne_hx : ¬(hw = hx) := by decide
  have hw_ne_hz : ¬(hw = hz) := by decide
  simp [mvδ, h0, h1, h2, h3, h4, hw_ne_hs, hw_ne_hx, hw_ne_hz]

/-- 擦除相读 `ho`：擦成 `hz`、左移、状态不动。 -/
theorem dst_ho (s : ℕ) (h : 5 ≤ s) : mvδ s ho = (s, hz, Dir.left) := by
  have h0 : ¬(s = 0) := by omega
  have h1 : ¬(s = 1) := by omega
  have h2 : ¬(s = 2) := by omega
  have h3 : ¬(s = 3) := by omega
  have h4 : ¬(s = 4) := by omega
  have ho_ne_hs : ¬(ho = hs) := by decide
  have ho_ne_hx : ¬(ho = hx) := by decide
  simp [mvδ, h0, h1, h2, h3, h4, ho_ne_hs, ho_ne_hx]

/-- 擦除相读 `hs`：擦成 `hz`、左移、计数 `+2`。 -/
theorem dst_hs (s : ℕ) (h : 5 ≤ s) : mvδ s hs = (s + 2, hz, Dir.left) := by
  have h0 : ¬(s = 0) := by omega
  have h1 : ¬(s = 1) := by omega
  have h2 : ¬(s = 2) := by omega
  have h3 : ¬(s = 3) := by omega
  have h4 : ¬(s = 4) := by omega
  have hs_ne_hx : ¬(hs = hx) := by decide
  simp [mvδ, h0, h1, h2, h3, h4, hs_ne_hx]

/-- 擦除相读 `hx`：写 `hw`、右移、计数 `−2`（转写模式）。 -/
theorem dst_hx (s : ℕ) (h : 5 ≤ s) : mvδ s hx = (s - 2, hw, Dir.right) := by
  have h0 : ¬(s = 0) := by omega
  have h1 : ¬(s = 1) := by omega
  have h2 : ¬(s = 2) := by omega
  have h3 : ¬(s = 3) := by omega
  have h4 : ¬(s = 4) := by omega
  have hx_ne_hs : ¬(hx = hs) := by decide
  simp [mvδ, h0, h1, h2, h3, h4, hx_ne_hs]

/-- 写模式读 `hz`（`s ≥ 7`）：写 `hw`、右移、计数 `−2`。 -/
theorem dst_hz (s : ℕ) (h : 7 ≤ s) : mvδ s hz = (s - 2, hw, Dir.right) := by
  have h0 : ¬(s = 0) := by omega
  have h1 : ¬(s = 1) := by omega
  have h2 : ¬(s = 2) := by omega
  have h3 : ¬(s = 3) := by omega
  have h4 : ¬(s = 4) := by omega
  have h5 : ¬(s = 5) := by omega
  have hz_ne_hs : ¬(hz = hs) := by decide
  have hz_ne_hx : ¬(hz = hx) := by decide
  simp [mvδ, h0, h1, h2, h3, h4, h5, hz_ne_hs, hz_ne_hx]

/-- 计数到 0（状态 `5`）读 `hz`：停机。 -/
theorem dst_hz5 : mvδ 5 hz = (0, hz, Dir.stay) := by decide

/-! ## 3. 单步形态 -/

theorem step_go (q q' : ℕ) (hq : q ≠ 0) (x x' : ΓH) (d : Dir) (L R : List ΓH)
    (hδ : mvδ q x = (q', x', d)) :
    moveBlk.step (⟨q, L, x, R⟩ : Cfg ℕ ΓH) = TM.move (M := moveBlk) q' L x' R d := by
  have h : ¬ moveBlk.halted (⟨q, L, x, R⟩ : Cfg ℕ ΓH) := moveBlk_not_halted q hq L x R
  unfold TM.step
  rw [if_neg h]
  show (let t := moveBlk.δ q x; TM.move (M := moveBlk) t.1 L t.2.1 R t.2.2)
      = TM.move (M := moveBlk) q' L x' R d
  rw [show moveBlk.δ q x = (q', x', d) from hδ]

theorem step_S (q q' : ℕ) (hq : q ≠ 0) (x x' : ΓH) (L R : List ΓH)
    (hδ : mvδ q x = (q', x', Dir.stay)) :
    moveBlk.step (⟨q, L, x, R⟩ : Cfg ℕ ΓH) = ⟨q', L, x', R⟩ := by
  rw [step_go q q' hq x x' Dir.stay L R hδ]; rfl

theorem step_R (q q' : ℕ) (hq : q ≠ 0) (x x' : ΓH) (L : List ΓH) (a : ΓH) (R' : List ΓH)
    (hδ : mvδ q x = (q', x', Dir.right)) :
    moveBlk.step (⟨q, L, x, a :: R'⟩ : Cfg ℕ ΓH) = ⟨q', x' :: L, a, R'⟩ := by
  rw [step_go q q' hq x x' Dir.right L (a :: R') hδ]
  simp [TM.move]

theorem step_L (q q' : ℕ) (hq : q ≠ 0) (x x' : ΓH) (a : ΓH) (L : List ΓH) (R : List ΓH)
    (hδ : mvδ q x = (q', x', Dir.left)) :
    moveBlk.step (⟨q, a :: L, x, R⟩ : Cfg ℕ ΓH) = ⟨q', L, a, x' :: R⟩ := by
  rw [step_go q q' hq x x' Dir.left (a :: L) R hδ]
  simp [TM.move]

theorem step_R_hw (q q' : ℕ) (hq : q ≠ 0) (x x' : ΓH) (L : List ΓH) (j : ℕ)
    (post : List ΓH) (hδ : mvδ q x = (q', x', Dir.right)) :
    moveBlk.step (⟨q, L, x, List.replicate (j + 1) hw ++ post⟩ : Cfg ℕ ΓH)
      = ⟨q', x' :: L, hw, List.replicate j hw ++ post⟩ := by
  rw [List.replicate_succ]
  exact step_R q q' hq x x' L hw (List.replicate j hw ++ post) hδ

theorem step_R_hz (q q' : ℕ) (hq : q ≠ 0) (x x' : ΓH) (L : List ΓH) (j : ℕ)
    (post : List ΓH) (hδ : mvδ q x = (q', x', Dir.right)) :
    moveBlk.step (⟨q, L, x, List.replicate (j + 1) hz ++ post⟩ : Cfg ℕ ΓH)
      = ⟨q', x' :: L, hz, List.replicate j hz ++ post⟩ := by
  rw [List.replicate_succ]
  exact step_R q q' hq x x' L hz (List.replicate j hz ++ post) hδ

theorem step_L_hs (q q' : ℕ) (hq : q ≠ 0) (x x' : ΓH) (j : ℕ) (L₀ : List ΓH)
    (R : List ΓH) (hδ : mvδ q x = (q', x', Dir.left)) :
    moveBlk.step (⟨q, List.replicate (j + 1) hs ++ L₀, x, R⟩ : Cfg ℕ ΓH)
      = ⟨q', List.replicate j hs ++ L₀, hs, x' :: R⟩ := by
  rw [List.replicate_succ]
  exact step_L q q' hq x x' hs (List.replicate j hs ++ L₀) R hδ

/-! ## 4. 列表算术 -/

theorem rep_cons (j : ℕ) (s : ΓH) (L : List ΓH) :
    List.replicate j s ++ s :: L = List.replicate (j + 1) s ++ L := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append]
    rw [ih]

theorem rep_hz_split (a b : ℕ) :
    List.replicate a hz ++ List.replicate b hz = List.replicate (a + b) hz :=
  (List.replicate_add a b hz).symm

theorem replicate_shift (a b : ℕ) (X : List ΓH) :
    List.replicate a hz ++ (List.replicate b hz ++ X) = List.replicate (a + b) hz ++ X := by
  rw [← List.append_assoc, List.replicate_add]

/-! ## 4b. 单步在前的步数拆分 -/

theorem moveBlk_run_one (c : Cfg ℕ ΓH) : moveBlk.run 1 c = moveBlk.step c := rfl

/-! ## 5. 右行相位：扫 `hw`（状态不变），或标记 `hs` -/

/-- 状态 `s`（`mvδ s hw = (s, hw, right)`）扫 `j` 格 `hw`，落在块后非 `hw` 的 `x` 上。 -/
theorem walkHW (s : ℕ) (hs0 : s ≠ 0) (hδ : mvδ s hw = (s, hw, Dir.right))
    (j : ℕ) (L : List ΓH) (x : ΓH) (post : List ΓH) :
    moveBlk.run (j + 1) (⟨s, L, hw, List.replicate j hw ++ x :: post⟩ : Cfg ℕ ΓH)
      = ⟨s, List.replicate (j + 1) hw ++ L, x, post⟩ := by
  induction j generalizing L with
  | zero =>
    show moveBlk.step (⟨s, L, hw, x :: post⟩ : Cfg ℕ ΓH) = _
    exact step_R s s hs0 hw hw L x post hδ
  | succ k ih =>
    nth_rewrite 1 [show k + 1 + 1 = 1 + (k + 1) from by omega]
    rw [TM.run_add, moveBlk_run_one]
    have hone : moveBlk.step
        (⟨s, L, hw, List.replicate (k + 1) hw ++ x :: post⟩ : Cfg ℕ ΓH)
        = ⟨s, hw :: L, hw, List.replicate k hw ++ x :: post⟩ := by
      rw [List.replicate_succ]
      exact step_R s s hs0 hw hw L hw _ hδ
    rw [hone, ih (hw :: L), rep_cons (k + 1) hw L]

/-- 状态 `4` 扫 `j` 格 `hw` 全部改写成 `hs`，落在块后 `ho` 上。 -/
theorem markHW (j : ℕ) (L : List ΓH) (x : ΓH) (post : List ΓH) :
    moveBlk.run (j + 1) (⟨4, L, hw, List.replicate j hw ++ x :: post⟩ : Cfg ℕ ΓH)
      = ⟨4, List.replicate (j + 1) hs ++ L, x, post⟩ := by
  induction j generalizing L with
  | zero =>
    show moveBlk.step (⟨4, L, hw, x :: post⟩ : Cfg ℕ ΓH) = _
    exact step_R 4 4 (by decide) hw hs L x post d4_hw
  | succ k ih =>
    nth_rewrite 1 [show k + 1 + 1 = 1 + (k + 1) from by omega]
    rw [TM.run_add, moveBlk_run_one]
    have hone : moveBlk.step
        (⟨4, L, hw, List.replicate (k + 1) hw ++ x :: post⟩ : Cfg ℕ ΓH)
        = ⟨4, hs :: L, hw, List.replicate k hw ++ x :: post⟩ := by
      rw [List.replicate_succ]
      exact step_R 4 4 (by decide) hw hs L hw _ d4_hw
    rw [hone, ih (hs :: L), rep_cons (k + 1) hs L]

/-! ## 6. 擦除相：`hs` 计数、`hw`/`ho` 只擦 -/

/-- 擦 `j` 格 `hs`（左带里 `j` 格 + 读头那格）：每擦一格 `+2`。
`j` 步后状态 `s + 2j`、读头仍压 `hs`（最后弹出来的那格）。 -/
theorem eraseHS (s : ℕ) (h5 : 5 ≤ s) (j : ℕ) (L : List ΓH) (R : List ΓH) :
    moveBlk.run j (⟨s, List.replicate j hs ++ L, hs, R⟩ : Cfg ℕ ΓH)
      = ⟨s + 2 * j, L, hs, List.replicate j hz ++ R⟩ := by
  cases j with
  | zero => simp [TM.run]
  | succ k =>
    nth_rewrite 1 [show k + 1 = 1 + k from by omega]
    rw [TM.run_add, moveBlk_run_one]
    have hone : moveBlk.step
        (⟨s, List.replicate (k + 1) hs ++ L, hs, R⟩ : Cfg ℕ ΓH)
        = ⟨s + 2, List.replicate k hs ++ L, hs, hz :: R⟩ := by
      rw [List.replicate_succ]
      exact step_L s (s + 2) (by omega) hs hz hs _ R (dst_hs s h5)
    rw [hone, eraseHS (s + 2) (by omega) k L (hz :: R),
      show s + 2 + 2 * k = s + 2 * (k + 1) by omega, rep_cons k hz R]

/-- 擦一整个「只有 `hw`/`ho` 的」串（计数器不动），落在 `hx` 上。 -/
theorem eraseMix (s : ℕ) (h5 : 5 ≤ s) (Z : List ΓH)
    (hZ : ∀ z ∈ Z, z = hw ∨ z = ho) (a : ΓH) (ha : a = hw ∨ a = ho)
    (L : List ΓH) (R : List ΓH) :
    moveBlk.run (Z.length + 1) (⟨s, Z ++ (hx :: L), a, R⟩ : Cfg ℕ ΓH)
      = ⟨s, L, hx, List.replicate (Z.length + 1) hz ++ R⟩ := by
  cases Z with
  | nil =>
    show moveBlk.step (⟨s, hx :: L, a, R⟩ : Cfg ℕ ΓH) = _
    rcases ha with h | h
    · rw [h]; exact step_L s s (by omega) hw hz hx L R (dst_hw s h5)
    · rw [h]; exact step_L s s (by omega) ho hz hx L R (dst_ho s h5)
  | cons z Z' =>
    have hlc : (z :: Z').length = Z'.length + 1 := by simp
    rw [hlc]
    nth_rewrite 1 [show Z'.length + 1 + 1 = 1 + (Z'.length + 1) from by omega]
    rw [TM.run_add, moveBlk_run_one]
    have hz_mem : z = hw ∨ z = ho := hZ z (by simp)
    have hZ' : ∀ y ∈ Z', y = hw ∨ y = ho := fun y hy => hZ y (by simp [hy])
    have hone : moveBlk.step
        (⟨s, (z :: Z') ++ (hx :: L), a, R⟩ : Cfg ℕ ΓH)
        = ⟨s, Z' ++ (hx :: L), z, hz :: R⟩ := by
      show moveBlk.step (⟨s, z :: (Z' ++ (hx :: L)), a, R⟩ : Cfg ℕ ΓH) = _
      rcases ha with h | h
      · rw [h]; exact step_L s s (by omega) hw hz z (Z' ++ (hx :: L)) R (dst_hw s h5)
      · rw [h]; exact step_L s s (by omega) ho hz z (Z' ++ (hx :: L)) R (dst_ho s h5)
    rw [hone, eraseMix s h5 Z' hZ' z hz_mem L (hz :: R), rep_cons (Z'.length + 1) hz R]

/-! ## 7. 写模式 -/

/-- 写模式：状态 `s + 2k`，读 `k` 格 `hz` 写 `k` 格 `hw`，状态降到 `s`。 -/
theorem writeHW (s : ℕ) (h5 : 5 ≤ s) (k : ℕ) (L : List ΓH) (R : List ΓH) :
    moveBlk.run k (⟨s + 2 * k, L, hz, List.replicate k hz ++ R⟩ : Cfg ℕ ΓH)
      = ⟨s, List.replicate k hw ++ L, hz, R⟩ := by
  cases k with
  | zero => simp [TM.run]
  | succ j =>
    nth_rewrite 1 [show j + 1 = 1 + j from by omega]
    rw [TM.run_add, moveBlk_run_one]
    have hone : moveBlk.step
        (⟨s + 2 * (j + 1), L, hz, List.replicate (j + 1) hz ++ R⟩ : Cfg ℕ ΓH)
        = ⟨s + 2 * j, hw :: L, hz, List.replicate j hz ++ R⟩ := by
      rw [List.replicate_succ]
      exact step_R (s + 2 * (j + 1)) (s + 2 * (j + 1) - 2) (by omega) hz hw L hz _
        (dst_hz (s + 2 * (j + 1)) (by omega))
    rw [hone, writeHW s h5 j (hw :: L) R, rep_cons j hw L]

/-! ## 8. 主定理 -/

/-! ## 8. 主定理（**未完成**，见 NOTES_P15_MOVEBLK.md）

`moveBlk_run` 的分段全部绿了（`#check` 见下），只差把 14 段用 `TM.run_add` 串起来：
卡在**书写形状对不上**——`a ++ ho :: b ++ c` 的解析与 `walkHW` 输出的
`a ++ (ho :: (b ++ c))` 在顶层 `++`/`::` 结合处不同，`rw` 的语法匹配不认。
下一步两条路（都便宜）：
1. 把整份入口/分段带子写成**规范右结合括号形**（`a ++ (b ++ (c ++ T))`，`::` 只在最内层），
   并把定理入口一起改成同一形状；或
2. 先让 Lean 把 `s1 … s14` 的类型 `#check` 打印出来，照抄回 `have sN : …` 的类型标注。

引擎件与各段（全部零 sorry）：

* `mvδ` / `moveBlk` / `moveBlkSteps` / `moveBlk_not_halted`
* 转移表：`d1_hw d1_other d2_hw d2_other d3_hw d3_other d4_hw d4_other`
  `dst_hw dst_ho dst_hs dst_hx dst_hz dst_hz5`
* 单步形态：`step_go step_S step_R step_L step_R_hw step_R_hz step_L_hs moveBlk_run_one`
* 走带件：`walkHW markHW eraseHS eraseMix writeHW`
-/

#check @PvsNP.MoveBlkH.walkHW
#check @PvsNP.MoveBlkH.markHW
#check @PvsNP.MoveBlkH.eraseHS
#check @PvsNP.MoveBlkH.eraseMix
#check @PvsNP.MoveBlkH.writeHW
#check @PvsNP.MoveBlkH.step_R_hw
#check @PvsNP.MoveBlkH.step_L_hs

/-! ## 9. 空间界 + `decide` 实例 -/

/-- **空间界**：跑 `t ≤ T` 步，带长 `≤ 入口 + T`。 -/
theorem moveBlk_space (T : ℕ) (e : Cfg ℕ ΓH) :
    ∀ t, t ≤ T → PvsNP.SpaceBound.totalLen (moveBlk.run t e)
      ≤ PvsNP.SpaceBound.totalLen e + T := by
  intro t ht
  have h := PvsNP.SpaceBound.run_totalLen_le moveBlk t e
  omega

/-- 实例 `p=2,q=1,m=1,g=3`：真跑 `decide` 复验 22 步（`2+2+2+9+7 = 22`）。 -/
theorem moveBlk_demo_2113 :
    moveBlk.run 22
      (⟨1, [], hw, [hw, hx, hw, ho, hw, ho, hw, hw, hw, ho]⟩ : Cfg ℕ ΓH)
      = ⟨0, [hw, hw, hw, hw, hw], hz, [hz, hz, hz, hz, ho]⟩ := by decide

#print axioms PvsNP.MoveBlkH.moveBlk_demo_2113
#print axioms PvsNP.MoveBlkH.eraseMix

end MoveBlkH
end PvsNP
