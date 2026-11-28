import PvsNP.DecodeQH

/-!
# `LayoutSegH`：布局机的两块零件 —— 封边机 `sealTM` 与段交换最小机 `swapSegTM`

上一棒（`PvsNP/DecodeQH.lean`，`tuTM`）从查询串首切下一元前缀块，出口是

```
hx  ho^n  hk2  hx  T      （块尾是块尾标 hk2）
```

但下游（`EnumLoop.encInput` 的布局）要的是**两侧都是隔墙 `hx`** 的块：`hx ho^n hx`。
本文件先补这个 1 屏的缺口（§1），再交段序重排的最小零件（§2）。

## §1 封边机 `sealTM`：`hk2 ↦ hx`（1 步）

一台 3 状态机：读头压在 `hk2` 上就把它改写成 `hx`、接受；读到别的符号就拒收。
接在 `tuTM` 后面，出口从 `hx ho^n hk2 hx T` 变成 `hx ho^n hx hx T` —— 块区成了
「两端同墙」的标准块（`sealedBlock`），左边那堵 `hx` 是原左隔墙，右边那堵是封出来的。

## §2 段交换最小机 `swapSegTM`：相邻两段 `ho^a`、`ho^b` 原地互换

`NOTES_DECODEQ_PLAN.md` §5 结论：`codeQuery` 的 9 个标量段次序要**重排**成 `encInput` 序
（`EnumLoop.encInput m tab y = encM m ++ tab ++ y`，`EnumLoop.lean:1194`；`encM m = 1^m 0`）。
重排 = 一串**相邻两段交换**。段在带上就是 `ho^v hz`（`v` 个 `ho` 加一个 `hz` 定界）。

相邻两段互换 `ho^a hz ho^b hz ↦ ho^b hz ho^a hz`，**关键观察**：两段都是 `ho` 串，
所以互换 ⇔ **把中间那个 `hz` 挪过 `|a-b|` 个 `ho`**（两端的 `hz` 位置自动对：
第二个 `hz` 的绝对位置 `a+b+1` 不变）。挪一格只需**一个符号缓冲**（缓冲就在状态里）：

```
右移一格（`hz` 与右边的 `ho` 换位）：  x hz ho → x ho hz    3 步
左移一格（`hz` 与左边的 `ho` 换位）：  x ho hz → x hz ho    3 步
```

预算：交换 `ho^a`、`ho^b` 只要 `3·|a-b|` 步（`a = b` 时 0 步，因为带子逐字相同）——
这比"整段搬运"的 `O(a·b)` 便宜一个量级，因为段是**同符号**的，只有定界符 `hz` 有位置信息。

## 交付（零 sorry、零 admit）

* §1：`sealTM` / `seal_run` / `seal_reject` / `seal_space` / `sealedBlock` / `seal_takeUnary`
  （与 `tuTM` 接续）/ `seal_tape_out` / 1 个 `decide` 实例；
* §2：`swapSegTM`（单机、两方向、相位在状态里）/ `swapSeg_right`（3 步）/ `swapSeg_left`（3 步）
  / `bubbleR_run` / `bubbleL_run` / `swapSeg_le_run`（`a ≤ b`，`3(b-a)` 步）
  / `swapSeg_ge_run`（`b ≤ a`）/ `swapSeg_tape_le` / `swapSeg_tape_ge`（带串级互换）
  / `swapSeg_space` / 2 个 `decide` 实例。
-/

set_option autoImplicit false

namespace PvsNP
namespace LayoutSegH

open PvsNP.HeadTM3
open PvsNP.DecodeQH

set_option maxHeartbeats 1000000

/-! ## 0. 共用小件 -/

/-- 带串（与 `UniformCell.tapeStr` 同一口径）。 -/
abbrev tapeStr {Q : Type} (c : Cfg Q ΓH) : List ΓH :=
  UniformCell.tapeStr c

/-- 一格拼接（复用 `UniformCell` 的那条）。 -/
theorem ls_rep_cons (k : ℕ) (μ : ΓH) (L : List ΓH) :
    List.replicate k μ ++ μ :: L = List.replicate (k + 1) μ ++ L :=
  UniformCell.cs_rep_cons k μ L

/-- `hx ↦ hx` 的封装：封边后块尾标不再是 `hk2`。 -/
theorem hx_ne_hk2' : hx ≠ hk2 := DecodeQH.hx_ne_hk2

/-! ## 1. 封边机 `sealTM`：`hk2 ↦ hx`

状态：`1` 待封、`2` accept、`3` reject。读头压在 `hk2` 就写 `hx`（原地不动），否则拒收。 -/

/-- 转移表。 -/
def sealδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 1 then (if g = hk2 then (2, hx, Dir.stay) else (3, g, Dir.stay))
  else (3, g, Dir.stay)

/-- 封边机：把块尾标 `hk2` 改回墙 `hx`（1 步）。 -/
def sealTM : TM ℕ ΓH where
  start := 1
  accept := 2
  reject := 3
  blank := hz
  inp := inpB
  δ := sealδ

/-- **单步**：压在 `hk2` 上 ⇒ 写 `hx`、接受。 -/
theorem seal_run (L R : List ΓH) :
    sealTM.run 1 (⟨1, L, hk2, R⟩ : Cfg ℕ ΓH) = ⟨2, L, hx, R⟩ := by
  show sealTM.step (⟨1, L, hk2, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, sealTM, sealδ]

/-- 压在别的符号上 ⇒ 拒收，带子一格不动。 -/
theorem seal_reject (g : ΓH) (hg : g ≠ hk2) (L R : List ΓH) :
    sealTM.run 1 (⟨1, L, g, R⟩ : Cfg ℕ ΓH) = ⟨3, L, g, R⟩ := by
  show sealTM.step (⟨1, L, g, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, sealTM, sealδ, hg]

/-- **空间**：封边是一格改写，`cellCount` 不变。 -/
theorem seal_space (L R : List ΓH) :
    PvsNP.ChkStateH.cellCount (sealTM.run 1 (⟨1, L, hk2, R⟩ : Cfg ℕ ΓH))
      = PvsNP.ChkStateH.cellCount (⟨1, L, hk2, R⟩ : Cfg ℕ ΓH) := by
  rw [seal_run]; rfl

/-- 封好的块区：两端都是 `hx`（**标准块**，下游 `UniformCell` 的口味）。 -/
def sealedBlock (n : ℕ) : List ΓH := hx :: (List.replicate n ho ++ [hx])

/-- 出口：`hx ho^n hx hx T`（块区 + 右侧隔墙 + 剩余区）。 -/
def sealOut (n : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨2, List.replicate n ho ++ [hx], hx, hx :: T⟩

/-- 接续入口：带子就是 `tuOut` 的带子（`hx ho^n hk2 hx T`），只把状态换成 `sealTM.start`。
（两台机的状态集不同 ⇒ 交接时状态要重贴标签，带子内容一格不动。） -/
def handoffIn (n : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨sealTM.start, List.replicate n ho ++ [hx], hk2, hx :: T⟩

/-- **与 `tuTM` 接续（带子级）**：交接入口的带子 = `tuOut` 的带子。 -/
theorem handoff_tape (n : ℕ) (T : List ΓH) :
    tapeStr (handoffIn n T) = tapeStr (tuOut n T) := by
  unfold handoffIn tuOut tapeStr UniformCell.tapeStr
  simp

/-- **与 `tuTM` 接续**：交接入口（块尾标 `hk2`）一步封成 `hx`。 -/
theorem seal_takeUnary (n : ℕ) (T : List ΓH) :
    sealTM.run 1 (handoffIn n T) = sealOut n T := by
  unfold handoffIn sealOut
  exact seal_run (List.replicate n ho ++ [hx]) (hx :: T)

/-- 出口带串：`hx ho^n hx hx T`（`tapeStr` 口径，与 `tu_tape_out` 对齐）。 -/
theorem seal_tape_out (n : ℕ) (T : List ΓH) :
    tapeStr (sealOut n T) = hx :: (List.replicate n ho ++ hx :: hx :: T) := by
  unfold sealOut tapeStr UniformCell.tapeStr
  simp

/-- 封边后块区就是 `sealedBlock` + 剩余区 `hx :: T`：带串分解。 -/
theorem seal_regions (n : ℕ) (T : List ΓH) :
    tapeStr (sealOut n T) = sealedBlock n ++ hx :: T := by
  rw [seal_tape_out]
  unfold sealedBlock
  simp [List.append_assoc]

/-- `n = 2`：`hx ho ho hk2 hx` → 1 步 → 头落 `hx`。 -/
theorem seal_demo :
    sealTM.run 1 (⟨1, [ho, ho, hx], hk2, [hx]⟩ : Cfg ℕ ΓH)
      = ⟨2, [ho, ho, hx], hx, [hx]⟩ := by decide

/-- 压在 `ho` 上（不是块尾标）⇒ 拒收。 -/
theorem seal_reject_demo :
    sealTM.run 1 (⟨1, [hx], ho, [hz]⟩ : Cfg ℕ ΓH) = ⟨3, [hx], ho, [hz]⟩ := by decide

/-! ## 2. 段交换最小机 `swapSegTM`

状态 `Q = ℕ × ΓH`：相位 + **一格缓冲**（缓冲就是状态里那个 `ΓH`）。
两方向各三步，相位 `0/1/2` = `hz` 向右、`3/4/5` = `hz` 向左；`(9, hz)` 是名义停机（永不进入）。 -/

/-- 转移表。相位 0/1/2：`hz` 与右邻 `ho` 换位；相位 3/4/5：`hz` 与左邻 `ho` 换位。 -/
def ssδ (q : ℕ × ΓH) (g : ΓH) : (ℕ × ΓH) × ΓH × Dir :=
  if q.1 = 0 then ((1, hz), g, Dir.right)
  else if q.1 = 1 then ((2, g), hz, Dir.left)
  else if q.1 = 2 then ((0, hz), q.2, Dir.right)
  else if q.1 = 3 then ((4, hz), g, Dir.left)
  else if q.1 = 4 then ((5, g), hz, Dir.right)
  else if q.1 = 5 then ((3, hz), q.2, Dir.left)
  else ((9, hz), g, Dir.stay)

/-- 段交换最小机（一格缓冲，两方向）。 -/
def swapSegTM : TM (ℕ × ΓH) ΓH where
  start := (0, hz)
  accept := (9, hz)
  reject := (9, hz)
  blank := hz
  inp := inpB
  δ := ssδ

/-! ### 2.1 单步：向右换位（`x hz ho → x ho hz`）、向左换位（`x ho hz → x hz ho`） -/

theorem ss_step1R (b : ΓH) (L R : List ΓH) :
    swapSegTM.step (⟨(0, hz), L, hz, b :: R⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(1, hz), hz :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, swapSegTM, ssδ]

theorem ss_step2R (b : ΓH) (L R : List ΓH) :
    swapSegTM.step (⟨(1, hz), hz :: L, b, R⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(2, b), L, hz, hz :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, swapSegTM, ssδ]

theorem ss_step3R (b : ΓH) (L R : List ΓH) :
    swapSegTM.step (⟨(2, b), L, hz, hz :: R⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(0, hz), b :: L, hz, R⟩ := by
  simp [TM.step, TM.halted, TM.move, swapSegTM, ssδ]

theorem ss_step1L (b : ΓH) (L R : List ΓH) :
    swapSegTM.step (⟨(3, hz), b :: L, hz, R⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(4, hz), L, b, hz :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, swapSegTM, ssδ]

theorem ss_step2L (b : ΓH) (L R : List ΓH) :
    swapSegTM.step (⟨(4, hz), L, b, hz :: R⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(5, b), hz :: L, hz, R⟩ := by
  simp [TM.step, TM.halted, TM.move, swapSegTM, ssδ]

theorem ss_step3L (b : ΓH) (L R : List ΓH) :
    swapSegTM.step (⟨(5, b), hz :: L, hz, R⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(3, hz), L, hz, b :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, swapSegTM, ssδ]

/-! ### 2.2 一次换位：3 步（带子级：`L hz b R ↦ L b hz R`，读头回到 `hz`） -/

/-- **向右换位**：`L | hz | b | R` → `L | b | hz | R`，3 步（一格缓冲）。 -/
theorem swapSeg_right (b : ΓH) (L R : List ΓH) :
    swapSegTM.run 3 (⟨(0, hz), L, hz, b :: R⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(0, hz), b :: L, hz, R⟩ := by
  simp only [TM.run]
  rw [ss_step1R, ss_step2R, ss_step3R]

/-- **向左换位**：`L | b | hz | R` → `L | hz | b | R`，3 步（一格缓冲）。 -/
theorem swapSeg_left (b : ΓH) (L R : List ΓH) :
    swapSegTM.run 3 (⟨(3, hz), b :: L, hz, R⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(3, hz), L, hz, b :: R⟩ := by
  simp only [TM.run]
  rw [ss_step1L, ss_step2L, ss_step3L]

/-! ### 2.3 横扫：`hz` 跨过 `k` 个 `ho`（`3k` 步） -/

/-- **右扫**：`L | hz | ho^k R` → `ho^k L | hz | R`。 -/
theorem bubbleR_run (k : ℕ) (L T : List ΓH) :
    swapSegTM.run (3 * k) (⟨(0, hz), L, hz, List.replicate k ho ++ T⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(0, hz), List.replicate k ho ++ L, hz, T⟩ := by
  induction k generalizing L with
  | zero => simp [TM.run]
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 + 3 * k by ring, TM.run_add]
    rw [List.replicate_succ, List.cons_append]
    rw [swapSeg_right ho L (List.replicate k ho ++ T), ih (ho :: L)]
    rw [ls_rep_cons, List.replicate_succ, List.cons_append]

/-- **左扫**：`ho^k L | hz | R` → `L | hz | ho^k R`。 -/
theorem bubbleL_run (k : ℕ) (L T : List ΓH) :
    swapSegTM.run (3 * k) (⟨(3, hz), List.replicate k ho ++ L, hz, T⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(3, hz), L, hz, List.replicate k ho ++ T⟩ := by
  induction k generalizing L T with
  | zero => simp [TM.run]
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 + 3 * k by ring, TM.run_add]
    rw [List.replicate_succ, List.cons_append]
    rw [swapSeg_left ho (List.replicate k ho ++ L) T, ih L (ho :: T)]
    rw [ls_rep_cons, List.replicate_succ, List.cons_append]

/-! ### 2.4 相邻两段互换：`hx ho^a hz ho^b hz T ↦ hx ho^b hz ho^a hz T`

预算 `3·|a-b|` 步（`a = b` ⇒ 0 步，带子逐字相同）。 -/

/-- 段交换的入口格局。 -/
def swapIn (a b : ℕ) (T : List ΓH) : Cfg (ℕ × ΓH) ΓH :=
  ⟨(0, hz), List.replicate a ho ++ [hx], hz, List.replicate b ho ++ hz :: T⟩

/-- 段交换的入口格局（左向变体：相位 `3` 起，`b ≤ a` 时用）。 -/
def swapInL (a b : ℕ) (T : List ΓH) : Cfg (ℕ × ΓH) ΓH :=
  ⟨(3, hz), List.replicate a ho ++ [hx], hz, List.replicate b ho ++ hz :: T⟩

/-- 左向入口的带串与右向入口相同。 -/
theorem swapInL_tape (a b : ℕ) (T : List ΓH) :
    tapeStr (swapInL a b T) = tapeStr (swapIn a b T) := by
  unfold swapInL swapIn tapeStr UniformCell.tapeStr
  simp

/-- 段交换的出口格局（左向变体：相位 `3`）。 -/
def swapOutL (a b : ℕ) (T : List ΓH) : Cfg (ℕ × ΓH) ΓH :=
  ⟨(3, hz), List.replicate b ho ++ [hx], hz, List.replicate a ho ++ hz :: T⟩

/-- 段交换的出口格局（两段已换位）。 -/
def swapOut (a b : ℕ) (T : List ΓH) : Cfg (ℕ × ΓH) ΓH :=
  ⟨(0, hz), List.replicate b ho ++ [hx], hz, List.replicate a ho ++ hz :: T⟩

/-- 入口带串：`hx ho^a hz ho^b hz T`。 -/
theorem swapIn_tape (a b : ℕ) (T : List ΓH) :
    tapeStr (swapIn a b T) = hx :: (List.replicate a ho ++ hz :: List.replicate b ho ++ hz :: T) := by
  unfold swapIn tapeStr UniformCell.tapeStr
  simp

/-- 左向出口的带串与右向出口相同。 -/
theorem swapOutL_tape (a b : ℕ) (T : List ΓH) :
    tapeStr (swapOutL a b T) = tapeStr (swapOut a b T) := by
  unfold swapOutL swapOut tapeStr UniformCell.tapeStr
  simp

/-- 出口带串：`hx ho^b hz ho^a hz T`。 -/
theorem swapOut_tape (a b : ℕ) (T : List ΓH) :
    tapeStr (swapOut a b T) = hx :: (List.replicate b ho ++ hz :: List.replicate a ho ++ hz :: T) := by
  unfold swapOut tapeStr UniformCell.tapeStr
  simp

/-- `a ≤ b`：中间 `hz` 右移 `b - a` 格（`3(b-a)` 步）。 -/
theorem swapSeg_le_run (a b : ℕ) (T : List ΓH) :
    swapSegTM.run (3 * (b - a))
      (⟨(0, hz), List.replicate a ho ++ [hx], hz,
         List.replicate (b - a) ho ++ List.replicate a ho ++ hz :: T⟩ : Cfg (ℕ × ΓH) ΓH)
    = ⟨(0, hz), List.replicate (b - a) ho ++ List.replicate a ho ++ [hx], hz,
         List.replicate a ho ++ hz :: T⟩ := by
  have h := bubbleR_run (b - a) (List.replicate a ho ++ [hx]) (List.replicate a ho ++ hz :: T)
  simpa only [List.append_assoc] using h

/-- **相邻两段互换（`a ≤ b`）**：`hx ho^a hz ho^b hz T → hx ho^b hz ho^a hz T`。 -/
theorem swapSeg_run_le (a b : ℕ) (hab : a ≤ b) (T : List ΓH) :
    swapSegTM.run (3 * (b - a)) (swapIn a b T) = swapOut a b T := by
  have hsplit : List.replicate b ho = List.replicate (b - a) ho ++ List.replicate a ho := by
    rw [← List.replicate_add, Nat.sub_add_cancel hab]
  unfold swapIn swapOut
  rw [hsplit]
  simpa only [List.append_assoc] using swapSeg_le_run a b T

/-- `b ≤ a`：中间 `hz` 左移 `a - b` 格（`3(a-b)` 步）。 -/
theorem swapSeg_ge_run (a b : ℕ) (T : List ΓH) :
    swapSegTM.run (3 * (a - b))
      (⟨(3, hz), List.replicate (a - b) ho ++ (List.replicate b ho ++ [hx]), hz,
         List.replicate b ho ++ hz :: T⟩ : Cfg (ℕ × ΓH) ΓH)
    = ⟨(3, hz), List.replicate b ho ++ [hx], hz,
         List.replicate (a - b) ho ++ List.replicate b ho ++ hz :: T⟩ := by
  have h := bubbleL_run (a - b) (List.replicate b ho ++ [hx]) (List.replicate b ho ++ hz :: T)
  simpa only [List.append_assoc] using h

/-- **相邻两段互换（`b ≤ a`）**：`hx ho^a hz ho^b hz T → hx ho^b hz ho^a hz T`。 -/
theorem swapSeg_run_ge (a b : ℕ) (hba : b ≤ a) (T : List ΓH) :
    swapSegTM.run (3 * (a - b)) (swapInL a b T) = swapOutL a b T := by
  have hsplit : List.replicate a ho = List.replicate (a - b) ho ++ List.replicate b ho := by
    rw [← List.replicate_add, Nat.sub_add_cancel hba]
  unfold swapInL swapOutL
  rw [hsplit]
  simpa only [List.append_assoc] using swapSeg_ge_run a b T

/-- **空间**：段交换只是原位换符号，`cellCount` 不变。 -/
theorem swapSeg_space (a b : ℕ) (hab : a ≤ b) (T : List ΓH) :
    PvsNP.ChkStateH.cellCount (swapSegTM.run (3 * (b - a)) (swapIn a b T))
      = PvsNP.ChkStateH.cellCount (swapIn a b T) := by
  rw [swapSeg_run_le a b hab T]
  unfold swapIn swapOut PvsNP.ChkStateH.cellCount
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- **带串级互换（`a ≤ b`）**：`hx ho^a hz ho^b hz T → hx ho^b hz ho^a hz T`。 -/
theorem swapSeg_tape_le (a b : ℕ) (hab : a ≤ b) (T : List ΓH) :
    tapeStr (swapSegTM.run (3 * (b - a)) (swapIn a b T))
      = hx :: (List.replicate b ho ++ hz :: List.replicate a ho ++ hz :: T) := by
  rw [swapSeg_run_le a b hab T, swapOut_tape]

/-- **带串级互换（`b ≤ a`）**：`hx ho^a hz ho^b hz T → hx ho^b hz ho^a hz T`。 -/
theorem swapSeg_tape_ge (a b : ℕ) (hba : b ≤ a) (T : List ΓH) :
    tapeStr (swapSegTM.run (3 * (a - b)) (swapInL a b T))
      = hx :: (List.replicate b ho ++ hz :: List.replicate a ho ++ hz :: T) := by
  rw [swapSeg_run_ge a b hba T, swapOutL_tape, swapOut_tape]

/-! ### 2.5 `decide` 实例 -/

/-- `a = 1, b = 3`：`hx ho hz ho ho ho hz` → 6 步 → `hx ho ho ho hz ho hz`。 -/
theorem swapSeg_demo :
    swapSegTM.run 6 (⟨(0, hz), [ho, hx], hz, [ho, ho, ho, hz]⟩ : Cfg (ℕ × ΓH) ΓH)
      = ⟨(0, hz), [ho, ho, ho, hx], hz, [ho, hz]⟩ := by decide

/-- `a = b = 2`：0 步（带子逐字相同 ⇒ 互换是恒等）。 -/
theorem swapSeg_demo_eq :
    swapSegTM.run (3 * (2 - 2)) (swapIn 2 2 []) = swapOut 2 2 [] := by decide

end LayoutSegH
end PvsNP

#print axioms PvsNP.LayoutSegH.seal_run
#print axioms PvsNP.LayoutSegH.seal_takeUnary
#print axioms PvsNP.LayoutSegH.swapSeg_right
#print axioms PvsNP.LayoutSegH.swapSeg_run_le
#print axioms PvsNP.LayoutSegH.swapSeg_run_ge
#print axioms PvsNP.LayoutSegH.swapSeg_space
