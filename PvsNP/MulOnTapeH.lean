import PvsNP.CntRefillH

/-!
# P12 `MulOnTapeH`：无参数一元乘法机 `mulTape`（从带上的一元块自己算出 `a*b`）

背景见 `NOTES_P11_PLAN.md` 缺口 2：`cntRefillH q m g` 把 `q*m+g` 当状态参数，
而真运行里 `q,m,g` 由输入决定 ⇒ 非一致。本文件造一台**固定机器**（无参数），
入口 `hw^a ho hw^b ho :: T`，自己数 `b` 次、每次冲压 `a` 格，产出 `hw^(a*b)` 块。

## 几何（填充形陈述）

入口：`hz`（左端空白）· `hw^a` · `ho` · `hw^b` · `ho` · `T`，读头压在第一块左端。

出口：`hz` · `hw^(a*b)` · `hx`（产物块右墙）· `hw^a` · `ho` · `hw^b` · `ho` · `T`。
两块原块**逐字保住**（a 块在 `hx` 右边，b 块在第二个 `ho` 右边）。

## 机器（10 个状态，0 = 停机）

* `1`：左移一格（把读头请到块左边的空白上）；
* `2`：写 `hx`（产物右墙）、左移；
* `3`：右扫（`hz/hm/hx/hw` 都右移），见 `ho` 进 `4`（= a 块吃完，去数 b）；
* `4`：在 b 块里右扫 `hy`（已数过的 b 格）；见 `hw` → 写 `hy`（数掉一格 b）进 `5`；
  见 `ho` → b 也吃完，进 `8`（收尾，左走恢复 b 块）；
* `5`：左走回前沿，途中把 a 块的 `hs` 擦回 `hw`（恢复 a 块）；见 `hz` 进 `6`；
* `6`：右扫（`hz/hm/hx/hs` 都右移），见 `hw` → 写 `hs`（啃掉一格 a 票）进 `7`；见 `ho` 进 `4`；
* `7`：左走回前沿，见 `hz` → 写 `hm`（冲压一格产物）、左移进 `6`；
* `8`：左走把 b 块的 `hy` 擦回 `hw`，见 `ho`（第一道）→ 进 `10`；
* `10`：左走把 a 块 `hs` 擦回 `hw`、产物 `hm` 转 `hw`、`hx` 留着；见 `hz` → 停机 `0`。

时间不是本项目的账（最终账本只卡空间），只给粗多项式界。
-/

set_option autoImplicit false

namespace PvsNP
namespace MulOnTapeH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-! ## 1. 转移函数与机器 -/

/-- `mulTape` 的转移函数。总函数，未覆盖的符号一律按「不动/右移」兜底。 -/
def mulδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  match q with
  | 0 => (0, g, Dir.stay)
  | 1 => (2, g, Dir.left)
  | 2 => (3, hx, Dir.left)
  | 3 => if g = ho then (4, ho, Dir.right) else (3, g, Dir.right)
  | 4 => if g = hy then (4, hy, Dir.right)
         else if g = hw then (5, hy, Dir.left)
         else (8, ho, Dir.left)
  | 5 => if g = hz then (6, hz, Dir.stay)
         else if g = hs then (5, hw, Dir.left)
         else (5, g, Dir.left)
  | 6 => if g = ho then (4, ho, Dir.right)
         else if g = hw then (7, hs, Dir.left)
         else (6, g, Dir.right)
  | 7 => if g = hz then (6, hm, Dir.left) else (7, g, Dir.left)
  | 8 => if g = hy then (8, hw, Dir.left) else (10, ho, Dir.left)
  | 10 => if g = hz then (0, hz, Dir.stay)
          else if g = hx then (10, hx, Dir.left)
          else (10, hw, Dir.left)
  | _ => (0, g, Dir.stay)

/-- 无参数一元乘法机。`accept = reject = 0`。 -/
def mulTape : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := mulδ

theorem mulTape_blank : mulTape.blank = hz := rfl

theorem mulTape_not_halted (q : ℕ) (hq : q ≠ 0) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ¬ mulTape.halted (⟨q, L, a, R⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, mulTape, hq]

/-- 一步：非停机态按 `mulδ` 走。 -/
theorem step_go (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (d : Dir) (L R : List ΓH)
    (hδ : mulδ q g = (q', g', d)) :
    mulTape.step (⟨q, L, g, R⟩ : Cfg ℕ ΓH) = TM.move (M := mulTape) q' L g' R d := by
  have h : ¬ mulTape.halted (⟨q, L, g, R⟩ : Cfg ℕ ΓH) := mulTape_not_halted q hq L g R
  unfold TM.step
  rw [if_neg h]
  show (let t := mulTape.δ q g; TM.move (M := mulTape) t.1 L t.2.1 R t.2.2)
      = TM.move (M := mulTape) q' L g' R d
  rw [show mulTape.δ q g = (q', g', d) from hδ]

/-! ## 2. 各状态在具体符号上的转移（全部 `decide`） -/

theorem mδ1 (g : ΓH) : mulδ 1 g = (2, g, Dir.left) := rfl
theorem mδ2 (g : ΓH) : mulδ 2 g = (3, hx, Dir.left) := rfl
theorem mδ3_ho : mulδ 3 ho = (4, ho, Dir.right) := by decide
theorem mδ3_skip (g : ΓH) (h : g ≠ ho) : mulδ 3 g = (3, g, Dir.right) := by
  simp [mulδ, h]
theorem mδ4_hy : mulδ 4 hy = (4, hy, Dir.right) := by decide
theorem mδ4_hw : mulδ 4 hw = (5, hy, Dir.left) := by decide
theorem mδ4_ho : mulδ 4 ho = (8, ho, Dir.left) := by decide
theorem mδ4_other (g : ΓH) (h1 : g ≠ hy) (h2 : g ≠ hw) : mulδ 4 g = (8, ho, Dir.left) := by
  simp [mulδ, h1, h2]
theorem mδ5_hz : mulδ 5 hz = (6, hz, Dir.stay) := by decide
theorem mδ5_hs : mulδ 5 hs = (5, hw, Dir.left) := by decide
theorem mδ5_other (g : ΓH) (h1 : g ≠ hz) (h2 : g ≠ hs) : mulδ 5 g = (5, g, Dir.left) := by
  simp [mulδ, h1, h2]
theorem mδ6_ho : mulδ 6 ho = (4, ho, Dir.right) := by decide
theorem mδ6_hw : mulδ 6 hw = (7, hs, Dir.left) := by decide
theorem mδ6_other (g : ΓH) (h1 : g ≠ ho) (h2 : g ≠ hw) : mulδ 6 g = (6, g, Dir.right) := by
  simp [mulδ, h1, h2]
theorem mδ7_hz : mulδ 7 hz = (6, hm, Dir.left) := by decide
theorem mδ7_other (g : ΓH) (h : g ≠ hz) : mulδ 7 g = (7, g, Dir.left) := by
  simp [mulδ, h]
theorem mδ8_hy : mulδ 8 hy = (8, hw, Dir.left) := by decide
theorem mδ8_other (g : ΓH) (h : g ≠ hy) : mulδ 8 g = (10, ho, Dir.left) := by
  simp [mulδ, h]
theorem mδ10_hz : mulδ 10 hz = (0, hz, Dir.stay) := by decide
theorem mδ10_hx : mulδ 10 hx = (10, hx, Dir.left) := by decide
theorem mδ10_other (g : ΓH) (h1 : g ≠ hz) (h2 : g ≠ hx) : mulδ 10 g = (10, hw, Dir.left) := by
  simp [mulδ, h1, h2]

theorem hz_ne_hx : hz ≠ hx := by decide
theorem hw_ne_hx : hw ≠ hx := by decide
theorem ho_ne_hx : ho ≠ hx := by decide
theorem hs_ne_hx : hs ≠ hx := by decide
theorem hz_ne_hm : hz ≠ hm := by decide
theorem ho_ne_hz' : ho ≠ hz := by decide
theorem hs_ne_hz : hs ≠ hz := by decide
theorem hw_ne_ho : hw ≠ ho := by decide
theorem hy_ne_hz : hy ≠ hz := by decide
theorem hw_ne_hz' : hw ≠ hz := by decide
theorem hm_ne_hz' : hm ≠ hz := by decide
theorem hs_ne_ho : hs ≠ ho := by decide
theorem hm_ne_ho : hm ≠ ho := by decide
theorem hx_ne_ho' : hx ≠ ho := by decide
theorem hy_ne_ho : hy ≠ ho := by decide

/-! ## 3. 入口 / 出口 -/

/-- 入口：`hz` 左空白 · `hw^a` · `ho` · `hw^b` · `ho` · `T`，读头压第一块左端。 -/
def entry (a b : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, [], hw, List.replicate (a - 1) hw ++ ho :: List.replicate b hw ++ ho :: T⟩

/-- 出口：`hz` · `hw^(a*b)` · `hx` · `hw^a` · `ho` · `hw^b` · `ho` · `T`。 -/
def exit (a b : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, [], hz,
    List.replicate (a * b) hw ++ hx :: List.replicate a hw ++ ho ::
      List.replicate b hw ++ ho :: T⟩

/-! ## 4. 语义实例（`decide`，先把机器跑对） -/

theorem mulTape_demo_23 :
    mulTape.run 200 (entry 2 3 []) = exit 2 3 [] := by decide

theorem mulTape_demo_14 :
    mulTape.run 200 (entry 1 4 []) = exit 1 4 [] := by decide

end MulOnTapeH
end PvsNP
