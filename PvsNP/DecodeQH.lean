import PvsNP.UniformCell

/-!
# `DecodeQH`：解查询串的第一块砖 —— 切下一元前缀块（`tuTM`）

## 为什么（`NOTES_DECODEQ_PLAN.md` §1）

`CodeOracleRoute.codeQuery s z S = unary |z| ++ z ++ unary S ++ codeTail s`
（`CodeBits.unary n` 在带上就是 `ho^n hz`，因为 `HeadTM3.inpB true = ho`、`inpB false = hz`）。
后面那台「把查询串解成初始格局」的机器要把它解成「被仿真机的初始格局」，第一步永远是**从串首切下一段一元块**：
`|z|` 得变成一个独立的、可被计数器机（`UniformCell.cellScan` 之类）读的块，
剩下的串（`z ++ unary S ++ codeTail s`）一格不能动。

本文件就造这一台机：**`tuTM`** —— 读头压块首的左隔墙，向右扫过 `ho` 串，
撞到一元终止符 `hz` 就把它改写成「块尾标」`hk2`，停机。

## 带子布局（物理左→右，读头起于左隔墙 `hx`）

```
入口：  hx   ho^n   hz   hx   T          （块 = ho^n，终止符 hz，右侧隔墙 hx，剩余串 T）
出口：  hx   ho^n   hk2  hx   T          （块变成独立可读区域 hx·ho^n·hk2）
```

**块体的符号一个都没改**（`ho^n` 逐字相同 —— 这就是 `CodeBits.unary n` 的像，
见 `tu_body_verbatim`）；被改写的只有那个终止符格子（`hz ↦ hk2`），
所以「切」不需要插入、不需要挪动右侧任何一格：耗时 `n + 2` 步，`cellCount` 不变。

出口的两块：
* 块区 `tuBlock n = hx :: ho^n ++ [hk2]`（自带两端标记，`countHo` 读回 `n`）；
* 剩余区 `tuRest T = hx :: T`（原样，未被碰过）。

## 交付（零 sorry、零 admit）

* `tuTM` / `tuIn` / `tuOut` / `tuBlock` / `tuRest` / `countHo`；
* 单步查表 `tu_step_wall`、`tu_step_wall_bad`、`tu_step_body`、`tu_step_end`，走段 `tu_walk`；
* `takeUnary_run`（主定理，`n + 2` 步）、`takeUnary_space`；
* `tu_tape_in` / `tu_tape_out` / `takeUnary_regions`（两块分解）；
* `tu_body_verbatim`（`map inpB (CodeBits.unary n) = ho^n ++ [hz]`）、`takeUnary_value`（块区读回 `n`）；
* 两个 `decide` 实例 + 一个拒收实例。
-/

set_option autoImplicit false

namespace PvsNP
namespace DecodeQH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 0. 符号事实与带串 -/

theorem hk2_ne_hz : hk2 ≠ hz := by decide
theorem hk2_ne_ho : hk2 ≠ ho := by decide
theorem hk2_ne_hx : hk2 ≠ hx := by decide
theorem hx_ne_hk2 : hx ≠ hk2 := hk2_ne_hx.symm

theorem inpB_true : inpB true = ho := by decide
theorem inpB_false : inpB false = hz := by decide

/-- 带串（与 `UniformCell.tapeStr` 同一口径）：左 zipper 倒过来 + 读头格 + 右 zipper。 -/
abbrev tapeStr {Q : Type} (c : Cfg Q ΓH) : List ΓH :=
  UniformCell.tapeStr c

/-- 一格拼接（复用 `UniformCell` 的那条）。 -/
theorem tu_rep_cons (k : ℕ) (μ : ΓH) (L : List ΓH) :
    List.replicate k μ ++ μ :: L = List.replicate (k + 1) μ ++ L :=
  UniformCell.cs_rep_cons k μ L

/-! ## 1. 机器：扫过 `ho` 串，把终止符 `hz` 改写成块尾标 `hk2`

状态：`1` 起于左隔墙、`2` 扫块体、`3` accept、`4` reject。
`1` 必须读到 `hx`（左隔墙），否则拒收；`2` 只认 `ho`（继续走）与 `hz`（终结）。 -/

/-- 转移表。 -/
def tuδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 1 then (if g = hx then (2, hx, Dir.right) else (4, g, Dir.stay))
  else if s = 2 then
    (if g = ho then (2, ho, Dir.right)
     else if g = hz then (3, hk2, Dir.stay) else (4, g, Dir.stay))
  else (4, g, Dir.stay)

/-- 切一元前缀块机。 -/
def tuTM : TM ℕ ΓH where
  start := 1
  accept := 3
  reject := 4
  blank := hz
  inp := inpB
  δ := tuδ

/-! ### 1.1 单步（状态/符号都是字面量，`simp` 直接算） -/

/-- 状态 `1` 在左隔墙 `hx` 上：右移进块首。 -/
theorem tu_step_wall (b : ΓH) (L R : List ΓH) :
    tuTM.run 1 (⟨1, L, hx, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hx :: L, b, R⟩ := by
  show tuTM.step (⟨1, L, hx, b :: R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, tuTM, tuδ]

/-- 状态 `1` 读到的不是 `hx`（输入不合式）：拒收。 -/
theorem tu_step_wall_bad (g : ΓH) (hg : g ≠ hx) (L R : List ΓH) :
    tuTM.run 1 (⟨1, L, g, R⟩ : Cfg ℕ ΓH) = ⟨4, L, g, R⟩ := by
  show tuTM.step (⟨1, L, g, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, tuTM, tuδ, hg]

/-- 状态 `2` 扫过块体 `ho`：一字不改。 -/
theorem tu_step_body (b : ΓH) (L R : List ΓH) :
    tuTM.run 1 (⟨2, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, ho :: L, b, R⟩ := by
  show tuTM.step (⟨2, L, ho, b :: R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, tuTM, tuδ]

/-- 状态 `2` 撞到一元终止符 `hz`：改写成块尾标 `hk2`，停机（accept）。 -/
theorem tu_step_end (L R : List ΓH) :
    tuTM.run 1 (⟨2, L, hz, R⟩ : Cfg ℕ ΓH) = ⟨3, L, hk2, R⟩ := by
  show tuTM.step (⟨2, L, hz, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, tuTM, tuδ]

/-- 状态 `2` 读到既非 `ho` 也非 `hz` 的东西：拒收。 -/
theorem tu_step_body_bad (g : ΓH) (hg1 : g ≠ ho) (hg2 : g ≠ hz) (L R : List ΓH) :
    tuTM.run 1 (⟨2, L, g, R⟩ : Cfg ℕ ΓH) = ⟨4, L, g, R⟩ := by
  show tuTM.step (⟨2, L, g, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, tuTM, tuδ, hg1, hg2]

/-! ### 1.2 走段（同符号原地回写；步法作为假设传入 —— 与 `UniformCell.cs_walk_right` 同骨架） -/

theorem tu_walk (s : ℕ) (μ : ΓH)
    (hstep : ∀ (b : ΓH) (L R : List ΓH),
      tuTM.run 1 (⟨s, L, μ, b :: R⟩ : Cfg ℕ ΓH) = ⟨s, μ :: L, b, R⟩) :
    ∀ (k : ℕ) (L R : List ΓH),
      tuTM.run k (⟨s, L, μ, List.replicate k μ ++ R⟩ : Cfg ℕ ΓH)
        = ⟨s, List.replicate k μ ++ L, μ, R⟩ := by
  intro k
  induction k with
  | zero => intro L R; rfl
  | succ k ih =>
    intro L R
    have hsp : tuTM.run 1
        (⟨s, L, μ, List.replicate (k + 1) μ ++ R⟩ : Cfg ℕ ΓH)
        = ⟨s, μ :: L, μ, List.replicate k μ ++ R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact hstep μ L (List.replicate k μ ++ R)
    show tuTM.run k (tuTM.run 1 (⟨s, L, μ, List.replicate (k + 1) μ ++ R⟩ : Cfg ℕ ΓH))
      = ⟨s, List.replicate (k + 1) μ ++ L, μ, R⟩
    rw [hsp, ih (μ :: L) R, tu_rep_cons k μ L]

/-! ## 2. 入口 / 出口 -/

/-- 入口：读头压左隔墙 `hx`；块体 `ho^n`、终止符 `hz`、右隔墙 `hx`、剩余串 `T`。 -/
def tuIn (n : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, [], hx, List.replicate n ho ++ hz :: hx :: T⟩

/-- 出口：单元终止符位置变成块尾标 `hk2`；块体逐字未动。 -/
def tuOut (n : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨3, List.replicate n ho ++ [hx], hk2, hx :: T⟩

/-! ## 3. `takeUnary_run`：主定理（`n + 2` 步） -/

/-- **主定理**：`n + 2` 步（1 步过隔墙 + `n` 步扫块体 + 1 步落尾标）。 -/
theorem takeUnary_run (n : ℕ) (T : List ΓH) :
    tuTM.run (n + 2) (tuIn n T) = tuOut n T := by
  rcases n with _ | m
  · show tuTM.run 2 (⟨1, [], hx, hz :: hx :: T⟩ : Cfg ℕ ΓH)
      = ⟨3, [hx], hk2, hx :: T⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
      tu_step_wall hz [] (hx :: T)]
    exact tu_step_end [hx] (hx :: T)
  · have hinit : tuIn (m + 1) T
        = ⟨1, [], hx, ho :: (List.replicate m ho ++ hz :: hx :: T)⟩ := by
      simp [tuIn, List.replicate_succ]
    rw [show m + 1 + 2 = 1 + (m + (1 + 1)) from by omega, TM.run_add, hinit,
      tu_step_wall ho [] (List.replicate m ho ++ hz :: hx :: T), TM.run_add,
      tu_walk 2 ho tu_step_body m [hx] (hz :: hx :: T), TM.run_add,
      tu_step_body hz (List.replicate m ho ++ [hx]) (hx :: T)]
    exact tu_step_end (ho :: (List.replicate m ho ++ [hx])) (hx :: T)

/-- **空间**：`cellCount` 不变（只在已有格上改写一个符号）。 -/
theorem takeUnary_space (n : ℕ) (T : List ΓH) :
    PvsNP.ChkStateH.cellCount (tuTM.run (n + 2) (tuIn n T))
      = PvsNP.ChkStateH.cellCount (tuIn n T) := by
  rw [takeUnary_run]
  unfold PvsNP.ChkStateH.cellCount tuIn tuOut
  simp [List.length_append, List.length_replicate]
  omega

/-! ## 4. 两个可读区域

出口带串拆成 **块区** `tuBlock n = hx :: ho^n ++ [hk2]` 与 **剩余区** `tuRest T = hx :: T`。 -/

/-- 块区：左隔墙 + 块体 + 块尾标（自带两端标记，下游机器不必知道长度）。 -/
def tuBlock (n : ℕ) : List ΓH := hx :: (List.replicate n ho ++ [hk2])

/-- 剩余区：原右隔墙 + 剩余串（一个符号都没动）。 -/
def tuRest (T : List ΓH) : List ΓH := hx :: T

theorem tu_tape_in (n : ℕ) (T : List ΓH) :
    tapeStr (tuIn n T) = hx :: (List.replicate n ho ++ hz :: hx :: T) := by
  unfold tapeStr UniformCell.tapeStr tuIn
  simp

theorem tu_tape_out (n : ℕ) (T : List ΓH) :
    tapeStr (tuOut n T) = hx :: (List.replicate n ho ++ hk2 :: hx :: T) := by
  unfold tapeStr UniformCell.tapeStr tuOut
  rw [List.reverse_append, List.reverse_replicate, List.reverse_singleton]
  simp

/-- **两块分解**：出口带串 = 块区 ⧺ 剩余区。 -/
theorem takeUnary_regions (n : ℕ) (T : List ΓH) :
    tapeStr (tuOut n T) = tuBlock n ++ tuRest T := by
  rw [tu_tape_out]
  unfold tuBlock tuRest
  simp [List.append_assoc]

/-! ## 5. 块体就是 `CodeBits.unary n` 的像（逐字未改）

`CodeBits.unary n = true^n ++ [false]`；带上 `true ↦ ho`、`false ↦ hz`。 -/

theorem tu_body_verbatim (n : ℕ) :
    List.map inpB (CodeBits.unary n) = List.replicate n ho ++ [hz] := by
  unfold CodeBits.unary
  rw [List.map_append, List.map_replicate]
  simp [inpB_true, inpB_false]

/-- 入口区域 = 左隔墙 + `CodeBits.unary n` 的像 + 右隔墙 + 剩余。 -/
theorem tuIn_region (n : ℕ) (T : List ΓH) :
    tapeStr (tuIn n T) = hx :: (List.map inpB (CodeBits.unary n) ++ hx :: T) := by
  rw [tu_tape_in, tu_body_verbatim]
  simp [List.append_assoc]

/-- 数 `ho` 的个数（纯函数层的「读一元」；机器层的对应物就是 `tuTM` 的扫段）。 -/
def countHo : List ΓH → ℕ
  | [] => 0
  | g :: gs => (if g = ho then 1 else 0) + countHo gs

theorem countHo_append (a b : List ΓH) : countHo (a ++ b) = countHo a + countHo b := by
  induction a with
  | nil => simp [countHo]
  | cons g gs ih => simp [countHo, ih, Nat.add_assoc]

theorem countHo_rep (n : ℕ) : countHo (List.replicate n ho) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp [countHo, ih, Nat.add_comm]

/-- **值**：块区读回的一元值就是 `n`（块两端标记 `hx`/`hk2` 不干扰计数）。 -/
theorem takeUnary_value (n : ℕ) : countHo (tuBlock n) = n := by
  unfold tuBlock
  simp only [countHo]
  rw [countHo_append, countHo_rep]
  simp [countHo, hk2_ne_ho]

/-! ## 6. `decide` 实例 -/

/-- `n = 2`：`hx ho ho hz hx` → 4 步 → 头落 `hk2`，块区 `hx ho ho hk2`。 -/
theorem takeUnary_demo :
    tuTM.run 4 (⟨1, [], hx, [ho, ho, hz, hx]⟩ : Cfg ℕ ΓH)
      = ⟨3, [ho, ho, hx], hk2, [hx]⟩ := by decide

/-- `n = 0`：空块也照切（`hx hz hx` → 2 步 → `hx hk2 hx`）。 -/
theorem takeUnary_demo_empty :
    tuTM.run 2 (⟨1, [], hx, [hz, hx]⟩ : Cfg ℕ ΓH)
      = ⟨3, [hx], hk2, [hx]⟩ := by decide

/-- 输入首格不是左隔墙 ⇒ 拒收（状态 `4`）。 -/
theorem takeUnary_reject :
    tuTM.run 1 (⟨1, [], ho, [hz, hx]⟩ : Cfg ℕ ΓH) = ⟨4, [], ho, [hz, hx]⟩ := by decide

end DecodeQH
end PvsNP

#print axioms PvsNP.DecodeQH.takeUnary_run
#print axioms PvsNP.DecodeQH.takeUnary_regions
#print axioms PvsNP.DecodeQH.takeUnary_value
#print axioms PvsNP.DecodeQH.tu_body_verbatim
