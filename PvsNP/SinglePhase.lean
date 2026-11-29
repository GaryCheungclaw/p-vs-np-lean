/-
# D28：`singleTM` 分相状态表（一条真状态表，逐相单步引理）

D27 `CrossMove.crossTM` 是 5 态真状态表（跨空白搬块）。本文件按 D27 NOTES §6 的分相表
把 `fuseTM` 的三相（`mulU` ▸ `roundMove`+`addU` ▸ `roundMove`（模板重发））+ `crossTM`
拼成**一台**机 `singleTM`，δ 用「相位块 + 相内委派」写法，每条相给单步引理。

## 状态分块（`c` = 块宽，`n` = 模板宽）

| 相 | 块 | 状态区间 | 相内状态 |
|---|---|---|---|
| `mulU` | 0 | `[0, 10)` | 0–8 工作，9 = accept（→ rm1 起点 19） |
| `roundMove c` | 10 | `[10, 22+c)` | 起点 19、accept 11、reject 12；工作态 `10+q'`（`0 ≤ q' ≤ 11+c`） |
| `addU` | 22+c | `[22+c, 32+c)` | 起点 22+c、accept 31+c；工作态 `22+c+q'` |
| `roundMove n` | 32+c | `[32+c, 44+c+n)` | 起点 41+c、accept 33+c、reject 34+c |
| `crossTM` | 44+c+n | `[44+c+n, 49+c+n)` | 0–4 |
| 停机 | 49+c+n | `accept = reject` | 兜底 |

**相内委派**：块内状态 `o+q'` 的 δ 直接取 `M.δ q'` 并把输出状态平移 `o`；
若平移后越出块（只可能是 `mulU`/`addU` 的 `reject = 99`），落到全局停机态。
**相接**：`mulU` accept 9 → 19（rm1 起点）；rm1 accept 11 → 22+c（addU 起点）；
`addU` accept 31+c → 41+c（rm2 起点）；rm2 accept 33+c → 44+c+n（cross 起点）。

零 sorry / 零 admit；未改任何已有 `.lean`。
-/
import PvsNP.CrossAll
import PvsNP.FuseFetch

namespace PvsNP
namespace SinglePhase

open PvsNP.HeadTM3
open PvsNP.CrossMove

set_option maxHeartbeats 800000

/-- 相内一步的平移：`o + s < bnd` 才留在块里，否则落全局停机。 -/
def lift (o bnd bad : ℕ) (r : ℕ × ΓH × Dir) : ℕ × ΓH × Dir :=
  if o + r.1 < bnd then (o + r.1, r.2.1, r.2.2) else (bad, r.2.1, r.2.2)

/-- **合并后的 δ**（分相表；块边界见文件头）。 -/
def singleδ (n c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 9 then (19, g, Dir.stay)
  else if q < 10 then lift 0 10 (49 + c + n) (MulU.mulU.δ q g)
  else if q = 11 then (22 + c, g, Dir.stay)
  else if q = 12 then (49 + c + n, g, Dir.stay)
  else if q < 22 + c then lift 10 (22 + c) (49 + c + n)
      ((PvsNP.RoundMove.roundMove c).δ (q - 10) g)
  else if q = 31 + c then (41 + c, g, Dir.stay)
  else if q < 32 + c then lift (22 + c) (32 + c) (49 + c + n)
      (PvsNP.AddU.addU.δ (q - (22 + c)) g)
  else if q = 33 + c then (44 + c + n, g, Dir.stay)
  else if q = 34 + c then (49 + c + n, g, Dir.stay)
  else if q < 44 + c + n then lift (32 + c) (44 + c + n) (49 + c + n)
      ((PvsNP.RoundMove.roundMove n).δ (q - (32 + c)) g)
  else if q < 49 + c + n then lift (44 + c + n) (49 + c + n) (49 + c + n)
      (crossTM.δ (q - (44 + c + n)) g)
  else (49 + c + n, g, Dir.stay)

/-- **一台机**：五个相共用一条带、一张 δ 表。 -/
def singleTM (n c : ℕ) : TM ℕ ΓH where
  start := 0
  accept := 49 + c + n
  reject := 49 + c + n
  blank := hz
  inp := crossTM.inp
  δ := singleδ n c

/-! ## 单步引理（每条相一条） -/

/-- 相一 `mulU`：块内状态（`q < 9`）一步 = `mulU` 一步（状态原样，偏移 0）。 -/
theorem step_mulU (n c q : ℕ) (hq : q < 9) (g : ΓH)
    (hr : (MulU.mulU.δ q g).1 < 10) :
    singleδ n c q g = MulU.mulU.δ q g := by
  rw [singleδ, if_neg (by omega), if_pos (by omega), lift, if_pos (by omega)]
  simp

/-- 相一 → 相二：`mulU` 接受（9）交给 `roundMove c` 的起点 19。 -/
theorem switch_mulU (n c : ℕ) (g : ΓH) :
    singleδ n c 9 g = (19, g, Dir.stay) := by
  rw [singleδ, if_pos rfl]

/-- 相二 `roundMove c`：块内状态 `10+q'`（`q' ∉ {1,2}` 即非 accept/reject）一步。 -/
theorem step_rm1 (n c q' : ℕ) (hq : q' < 12 + c) (h1 : q' ≠ 1) (h2 : q' ≠ 2) (g : ΓH)
    (hr : 10 + ((PvsNP.RoundMove.roundMove c).δ q' g).1 < 22 + c) :
    singleδ n c (10 + q') g
      = (10 + ((PvsNP.RoundMove.roundMove c).δ q' g).1,
         ((PvsNP.RoundMove.roundMove c).δ q' g).2.1,
         ((PvsNP.RoundMove.roundMove c).δ q' g).2.2) := by
  rw [singleδ, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega),
      show 10 + q' - 10 = q' from by omega, lift, if_pos (by omega)]

/-- 相二 → 相三：`roundMove c` 接受（11）交给 `addU` 起点 `22+c`。 -/
theorem switch_rm1 (n c : ℕ) (g : ΓH) :
    singleδ n c 11 g = (22 + c, g, Dir.stay) := by
  rw [singleδ, if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- 相二 reject（12）→ 全局停机。 -/
theorem switch_rm1_rej (n c : ℕ) (g : ΓH) :
    singleδ n c 12 g = (49 + c + n, g, Dir.stay) := by
  rw [singleδ, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- 相三 `addU`：块内状态 `22+c+q'`（`q' ≠ 9` 即非 accept）一步。 -/
theorem step_addU (n c q' : ℕ) (hq : q' < 10) (h9 : q' ≠ 9) (g : ΓH)
    (hr : 22 + c + (PvsNP.AddU.addU.δ q' g).1 < 32 + c) :
    singleδ n c (22 + c + q') g
      = (22 + c + (PvsNP.AddU.addU.δ q' g).1,
         (PvsNP.AddU.addU.δ q' g).2.1,
         (PvsNP.AddU.addU.δ q' g).2.2) := by
  rw [singleδ, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 22 + c + q' - (22 + c) = q' from by omega, lift, if_pos (by omega)]

/-- 相三 → 相四：`addU` 接受（`31+c`）交给 `roundMove n` 起点 `41+c`。 -/
theorem switch_addU (n c : ℕ) (hc : 1 ≤ c) (g : ΓH) :
    singleδ n c (31 + c) g = (41 + c, g, Dir.stay) := by
  rw [singleδ, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- 相四 `roundMove n`（模板重发）：块内状态 `32+c+q'`（`q' ∉ {1,2}`）一步。 -/
theorem step_rm2 (n c q' : ℕ) (hq : q' < 12 + n) (h1 : q' ≠ 1) (h2 : q' ≠ 2) (g : ΓH)
    (hr : 32 + c + ((PvsNP.RoundMove.roundMove n).δ q' g).1 < 44 + c + n) :
    singleδ n c (32 + c + q') g
      = (32 + c + ((PvsNP.RoundMove.roundMove n).δ q' g).1,
         ((PvsNP.RoundMove.roundMove n).δ q' g).2.1,
         ((PvsNP.RoundMove.roundMove n).δ q' g).2.2) := by
  rw [singleδ, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 32 + c + q' - (32 + c) = q' from by omega, lift, if_pos (by omega)]

/-- 相四 → 相五：`roundMove n` 接受（`33+c`）交给 `crossTM` 起点 `44+c+n`。 -/
theorem switch_rm2 (n c : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (g : ΓH) :
    singleδ n c (33 + c) g = (44 + c + n, g, Dir.stay) := by
  rw [singleδ, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos rfl]

/-- 相四 reject（`34+c`）→ 全局停机。 -/
theorem switch_rm2_rej (n c : ℕ) (hc : 1 ≤ c) (g : ΓH) :
    singleδ n c (34 + c) g = (49 + c + n, g, Dir.stay) := by
  rw [singleδ, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]

/-- 相五 `crossTM`（跨空白搬块）：块内状态 `44+c+n+q'` 一步。 -/
theorem step_crossN (n c q' : ℕ) (hq : q' < 5) (g : ΓH)
    (hr : 44 + c + n + (crossTM.δ q' g).1 < 49 + c + n) :
    singleδ n c (44 + c + n + q') g
      = (44 + c + n + (crossTM.δ q' g).1,
         (crossTM.δ q' g).2.1,
         (crossTM.δ q' g).2.2) := by
  rw [singleδ, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 44 + c + n + q' - (44 + c + n) = q' from by omega, lift, if_pos (by omega)]

end SinglePhase
end PvsNP
