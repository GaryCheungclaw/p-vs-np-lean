import PvsNP.RoundDrv
import PvsNP.DecCtr

/-!
# 第四段：重排机 `rearmTM`（把出口状态段改回入口形态）

起点 `01b24ab`。本文件只**新增**，不动任何旧件。

## 缺口（`RoundDrv.rearm_gap`）

`roundDriver` 的出口左带是

```
stateOut n q q' = hz :: ho^(q'+1) ++ hz^(n+q+1)        -- 没有 hw
```

而下一回合的入口必须有 `hw^q''`（`stateIn n' q' q'' = hz :: hw^q'' ++ hz :: ho^(q'+1) ++ hz^n'`）。
本文件造的 `rearmTM w` 就是补这一段的机器：**把 `ho` 块整体往深（离墙更远）挪一格，
在腾出来的那一格写 `w`**。跑 `q''` 次（`w = hw`）再跑一次（`w = hz`），出口就是 `stateIn` 形态。

## 机器怎么动（单带上唯一可行的活）

`stateOut` 的深处全是 `hz`，而空白也是 `hz` —— 找不到左端，也**不能**靠「插格」加长
（单带机没有第二根带子当草稿）。但 `ho` 块是完整的、全是同一个符号，所以
「把 `ho^(q'+1)` 往深挪一格」只需要**两次写**：

```
… hz(深处) | ho^(q'+1) | w? | hz | [hs]        -- 入口（近墙在右）
             ↑ 把最深的那格 hz 改写成 ho
…          | ho^(q'+2) |  …
   再把近端那格 ho 改写成 w                       -- 现在就正好是 ho^(q'+1)，且整体深了一格
```

所以一程 = 走到 `ho` 块最深处（跨过 `hw` 段与 `ho` 段）→ 写 `ho` → 走回近端（跨回 `ho` 段）
→ 在「`ho` 段近端」写 `w`（`walkH` 停在 `ho` 上时写）→ 回墙。

## 交付（全部真跑）

* `rearmTM w`：重排机（8 相位：arm / go1 / walkH / walkO0 / walkO / back / backZ / halt）。
* `rearmTM_run`（**单程主定理**）：`hz :: hw^j ++ ho^(q'+1) ++ hz :: Z` ⇒
  `hz :: hw^j ++ w :: ho^(q'+1) ++ Z`，`2j + 2q' + 9` 步（分 `j`、`q'` 四形拼装，零 sorry）。
* `rearm_right_intact` / `rearm_head_intact`：出口右带（模拟区 + 参数区）**逐字不动**、读头回墙。
* `rearm_space1`：单程格数 `≤` 初值 + 步数。
* `rearm_same_family`：出口是入口同族（`ho` 数不变、`hz` 少一格、多一格 `w`）——
  把 `w` 写成 `hw` 再补一格 `hz`，就是下一回合的 `stateIn` 形态。
* `demo_one` / `demo_hz` / `demo_two` / `demo_noHalt` / `demo_full`：`decide` 真跑的小机实例；
  最后一个就是「一程补 `hw`、一程收尾」的整段两程（`stateOut 1 0 0` ⇒ `stateIn 0 0 1`）。

## 未覆盖（下一棒的活）

* **连程定理**：单程已经是可以直接叠的（出口形 = 入口形 + 一格 `hw`），
  但要写成一条「跑 `k` 程」的定理还得把 `k` 次复合和步数账拼起来；
  本文件只用 `decide` 验到 `k = 1`。步数料：第 `i` 程花 `2*(j+i) + 2q' + 9`。
* **读 `q''`**：本文件的 `w` 是机器参数 —— 真正连回合的机器要自己走到参数区
  （`pRegion` 里的 `hw` 一元块）读程数，而且**不能吃掉**它（参数区原样）。
  可行配方：一个 `hm` 标记从块首扫到块尾、边扫边把身后的 `hw` 写回，
  扫完块就复原了，扫的次数 = `q''`；`ShiftTM` / `CntRefill3H` 那一族有同型走程可抄。
* **四段合一（一整圈）**：`patchSymFrom → setStateFrom → resetTM → rearmTM` 的接续；
  三段的接缝（出口/入口读头都在 `hs`、左带 `stateIn`/`stateOut` 同名）已经在 `RoundDrv` 里对齐，
  剩下就是把这四段各自的 run 引理用 `TM.run_add` 串成一条；账都在，只差拼装。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace RearmH

open PvsNP.HeadTM3
open PvsNP.DecCtr

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 1. 状态与转移表 -/

/-- 相位：`arm`（在墙上）→ `go1`（过近端 `hz`）→ `walkH`（左行跨 `hw` 段，撞 `ho` 就写 `w`）
→ `walkO`（左行跨 `ho` 段，撞 `hz` 就写 `ho`）→ `back`（右行跨回 `ho`/`hw` 段）
→ `backZ`（右行跨 `hz` 收尾）→ `halt`。`bad` 是兜底（正常路径不进）。 -/
inductive RS : Type
  | halt
  | bad
  | arm
  | go1
  | walkH
  | walkO0
  | walkO
  | back
  | backZ
  deriving DecidableEq, Repr

/-- 转移表（`w` 是「腾出来的那格写什么」：中途跑写 `hw`，收尾写 `hz`）。 -/
def rδ (w : ΓH) : RS → ΓH → RS × ΓH × Dir
  | .arm, g => if g = hs then (.go1, hs, Dir.left) else (.bad, g, Dir.stay)
  | .go1, g => if g = hz then (.walkH, hz, Dir.left) else (.bad, g, Dir.stay)
  | .walkH, g =>
    if g = hw then (.walkH, hw, Dir.left)
    else if g = ho then (.walkO0, w, Dir.stay) else (.bad, g, Dir.stay)
  | .walkO0, g => (.walkO, w, Dir.left)
  | .walkO, g =>
    if g = ho then (.walkO, ho, Dir.left)
    else if g = hz then (.back, ho, Dir.stay) else (.bad, g, Dir.stay)
  | .back, g =>
    if g = ho then (.back, ho, Dir.right)
    else if g = hw then (.back, hw, Dir.right)
    else if g = hz then (.backZ, hz, Dir.right) else (.bad, g, Dir.stay)
  | .backZ, g =>
    if g = hw then (.backZ, hw, Dir.right)
    else if g = hz then (.backZ, hz, Dir.right)
    else if g = hs then (.halt, hs, Dir.stay) else (.bad, g, Dir.stay)
  | .halt, g => (.halt, g, Dir.stay)
  | .bad, g => (.bad, g, Dir.stay)

/-- 重排机。 -/
def rearmTM (w : ΓH) : TM RS ΓH where
  start := RS.arm
  accept := RS.halt
  reject := RS.bad
  blank := hz
  inp := inpB
  δ := rδ w

/-! ## 2. 转移表逐条 -/

theorem dArm (w : ΓH) : (rearmTM w).δ RS.arm hs = (RS.go1, hs, Dir.left) := by
  simp [rearmTM, rδ]

theorem dGo1 (w : ΓH) : (rearmTM w).δ RS.go1 hz = (RS.walkH, hz, Dir.left) := by
  simp [rearmTM, rδ]

theorem dWalkH_hw (w : ΓH) :
    (rearmTM w).δ RS.walkH hw = (RS.walkH, hw, Dir.left) := by
  simp [rearmTM, rδ]

theorem dWalkH_ho (w : ΓH) :
    (rearmTM w).δ RS.walkH ho = (RS.walkO0, w, Dir.stay) := by
  simp [rearmTM, rδ, (show (ho : ΓH) ≠ hw from by decide)]

theorem dWalkO0 (w : ΓH) (g : ΓH) :
    (rearmTM w).δ RS.walkO0 g = (RS.walkO, w, Dir.left) := rfl

theorem dWalkO_ho (w : ΓH) :
    (rearmTM w).δ RS.walkO ho = (RS.walkO, ho, Dir.left) := by
  simp [rearmTM, rδ]

theorem dWalkO_hz (w : ΓH) :
    (rearmTM w).δ RS.walkO hz = (RS.back, ho, Dir.stay) := by
  simp [rearmTM, rδ, (show (hz : ΓH) ≠ ho from by decide)]

theorem dBack_ho (w : ΓH) : (rearmTM w).δ RS.back ho = (RS.back, ho, Dir.right) := by
  simp [rearmTM, rδ]

theorem dBack_hw (w : ΓH) : (rearmTM w).δ RS.back hw = (RS.back, hw, Dir.right) := by
  simp [rearmTM, rδ, (show (hw : ΓH) ≠ ho from by decide)]

theorem dBack_hz (w : ΓH) : (rearmTM w).δ RS.back hz = (RS.backZ, hz, Dir.right) := by
  simp [rearmTM, rδ, (show (hz : ΓH) ≠ ho from by decide), (show (hz : ΓH) ≠ hw from by decide)]

theorem dBackZ_hw (w : ΓH) : (rearmTM w).δ RS.backZ hw = (RS.backZ, hw, Dir.right) := by
  simp [rearmTM, rδ]

theorem dBackZ_hz (w : ΓH) : (rearmTM w).δ RS.backZ hz = (RS.backZ, hz, Dir.right) := by
  simp [rearmTM, rδ, (show (hz : ΓH) ≠ hw from by decide)]

theorem dBackZ_hs (w : ΓH) :
    (rearmTM w).δ RS.backZ hs = (RS.halt, hs, Dir.stay) := by
  simp [rearmTM, rδ, (show (hs : ΓH) ≠ hw from by decide), (show (hs : ΓH) ≠ hz from by decide)]

/-! ## 3. 单步展开（`halt`/`bad` 之外） -/

theorem rstep (w : ΓH) (s s' : RS) (a a' : ΓH) (dd : Dir)
    (hδ : (rearmTM w).δ s a = (s', a', dd))
    (h0 : s ≠ RS.halt) (h1 : s ≠ RS.bad) (L R : List ΓH) :
    (rearmTM w).run 1 ⟨s, L, a, R⟩ = (rearmTM w).move s' L a' R dd := by
  have hh : ¬ (rearmTM w).halted ⟨s, L, a, R⟩ := by
    intro h
    rcases h with h | h
    · exact h0 h
    · exact h1 h
  rw [show (rearmTM w).run 1 ⟨s, L, a, R⟩ = (rearmTM w).step ⟨s, L, a, R⟩ from rfl,
    TM.step, if_neg hh, hδ]


/-! ## 4. 单步小件（形状固定，供总装） -/

theorem arm_run (w : ΓH) (X R : List ΓH) :
    (rearmTM w).run 1 ⟨RS.arm, hz :: X, hs, R⟩ = ⟨RS.go1, X, hz, hs :: R⟩ := by
  rw [rstep w RS.arm RS.go1 hs hs Dir.left (dArm w) (by intro h; cases h)
    (by intro h; cases h) (hz :: X) R]
  rfl

theorem go1_run (w : ΓH) (b : ΓH) (X R : List ΓH) :
    (rearmTM w).run 1 ⟨RS.go1, b :: X, hz, R⟩ = ⟨RS.walkH, X, b, hz :: R⟩ := by
  rw [rstep w RS.go1 RS.walkH hz hz Dir.left (dGo1 w) (by intro h; cases h)
    (by intro h; cases h) (b :: X) R]
  rfl

/-- `walkH` 撞 `ho`：写 `w`、**原地不动**，交棒 `walkO0`。 -/
theorem bound_run (w : ΓH) (L R : List ΓH) :
    (rearmTM w).run 1 ⟨RS.walkH, L, ho, R⟩ = ⟨RS.walkO0, L, w, R⟩ := by
  rw [rstep w RS.walkH RS.walkO0 ho w Dir.stay (dWalkH_ho w) (by intro h; cases h)
    (by intro h; cases h) L R]
  rfl

/-- `walkO0` 无条件左移一格（写回 `w`）。 -/
theorem walkO0_run (w : ΓH) (b : ΓH) (X R : List ΓH) :
    (rearmTM w).run 1 ⟨RS.walkO0, b :: X, w, R⟩ = ⟨RS.walkO, X, b, w :: R⟩ := by
  rw [rstep w RS.walkO0 RS.walkO w w Dir.left (dWalkO0 w w) (by intro h; cases h)
    (by intro h; cases h) (b :: X) R]
  rfl

/-- `walkO` 撞 `hz`：写 `ho`、**原地不动**，交棒 `back`。 -/
theorem deep_run (w : ΓH) (L R : List ΓH) :
    (rearmTM w).run 1 ⟨RS.walkO, L, hz, R⟩ = ⟨RS.back, L, ho, R⟩ := by
  rw [rstep w RS.walkO RS.back hz ho Dir.stay (dWalkO_hz w) (by intro h; cases h)
    (by intro h; cases h) L R]
  rfl

theorem backhw_run (w : ΓH) (b : ΓH) (L R : List ΓH) :
    (rearmTM w).run 1 ⟨RS.back, L, hw, b :: R⟩ = ⟨RS.back, hw :: L, b, R⟩ := by
  rw [rstep w RS.back RS.back hw hw Dir.right (dBack_hw w) (by intro h; cases h)
    (by intro h; cases h) L (b :: R)]
  rfl

theorem backz_run (w : ΓH) (b : ΓH) (L R : List ΓH) :
    (rearmTM w).run 1 ⟨RS.back, L, hz, b :: R⟩ = ⟨RS.backZ, hz :: L, b, R⟩ := by
  rw [rstep w RS.back RS.backZ hz hz Dir.right (dBack_hz w) (by intro h; cases h)
    (by intro h; cases h) L (b :: R)]
  rfl

theorem backZh_run (w : ΓH) (b : ΓH) (L R : List ΓH) :
    (rearmTM w).run 1 ⟨RS.backZ, L, hz, b :: R⟩ = ⟨RS.backZ, hz :: L, b, R⟩ := by
  rw [rstep w RS.backZ RS.backZ hz hz Dir.right (dBackZ_hz w) (by intro h; cases h)
    (by intro h; cases h) L (b :: R)]
  rfl

theorem backZend_run (w : ΓH) (L R : List ΓH) :
    (rearmTM w).run 1 ⟨RS.backZ, L, hs, R⟩ = ⟨RS.halt, L, hs, R⟩ := by
  rw [rstep w RS.backZ RS.halt hs hs Dir.stay (dBackZ_hs w) (by intro h; cases h)
    (by intro h; cases h) L R]
  rfl

/-! ## 5. 三段走程 -/

/-- `walkH` 左行跨 `k` 个 `hw`，落在 `ho` 上（`k + 1` 步）。 -/
theorem walkH_run (w : ΓH) (k : ℕ) (L R : List ΓH) :
    (rearmTM w).run (k + 1) ⟨RS.walkH, List.replicate k hw ++ (ho :: L), hw, R⟩
      = ⟨RS.walkH, L, ho, List.replicate k hw ++ (hw :: R)⟩ := by
  rw [wL (rearmTM w) RS.walkH hw (List.replicate k hw) ho L R k (by simp)
      (dWalkH_hw w) (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact dWalkH_hw w)
      (by intro h; cases h) (by intro h; cases h)]
  rw [PvsNP.RoundCtx.repl_rev]

/-- `walkO` 左行跨 `k` 个 `ho`，落在 `hz` 上（`k + 1` 步）。 -/
theorem walkO_run (w : ΓH) (k : ℕ) (L R : List ΓH) :
    (rearmTM w).run (k + 1) ⟨RS.walkO, List.replicate k ho ++ (hz :: L), ho, R⟩
      = ⟨RS.walkO, L, hz, List.replicate k ho ++ (ho :: R)⟩ := by
  rw [wL (rearmTM w) RS.walkO ho (List.replicate k ho) hz L R k (by simp)
      (dWalkO_ho w) (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact dWalkO_ho w)
      (by intro h; cases h) (by intro h; cases h)]
  rw [PvsNP.RoundCtx.repl_rev]

/-- `back` 右行跨 `k` 个 `ho`，落在 `d` 上（`k + 1` 步）。 -/
theorem backHo_run (w : ΓH) (k : ℕ) (d : ΓH) (L R : List ΓH) :
    (rearmTM w).run (k + 1) ⟨RS.back, L, ho, List.replicate k ho ++ (d :: R)⟩
      = ⟨RS.back, List.replicate k ho ++ (ho :: L), d, R⟩ := by
  rw [wR (rearmTM w) RS.back ho (List.replicate k ho) d L R k (by simp)
      (dBack_ho w) (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact dBack_ho w)
      (by intro h; cases h) (by intro h; cases h)]
  rw [PvsNP.RoundCtx.repl_rev]

/-- `walkH` 左行跨任意一串 `hw`（`l`，`l` 里全是 `hw`），落在 `ho` 上。 -/
theorem walkH_l (w : ΓH) (l : List ΓH) (hl : ∀ x ∈ l, x = hw) (L R : List ΓH) :
    (rearmTM w).run (l.length + 1) ⟨RS.walkH, l ++ (ho :: L), hw, R⟩
      = ⟨RS.walkH, L, ho, l.reverse ++ (hw :: R)⟩ :=
  wL (rearmTM w) RS.walkH hw l ho L R l.length rfl (dWalkH_hw w)
    (fun x hx => by rw [hl x hx]; exact dWalkH_hw w)
    (by intro h; cases h) (by intro h; cases h)

/-- **单程前半 A1**：`ho` 块只有一格、`hw` 段空（6 步）。 -/
theorem front_1 (w : ΓH) (Z R : List ΓH) :
    (rearmTM w).run 6
        ⟨RS.arm, hz :: (ho :: (hz :: Z)), hs, R⟩
      = ⟨RS.back, ho :: Z, w, hz :: hs :: R⟩ := by
  rw [show (6:ℕ) = 1 + 5 from rfl, TM.run_add, arm_run w (ho :: (hz :: Z)) R]
  rw [show (5:ℕ) = 1 + 4 from rfl, TM.run_add, go1_run w ho (hz :: Z) (hs :: R)]
  rw [show (4:ℕ) = 1 + 3 from rfl, TM.run_add, bound_run w (hz :: Z) (hz :: hs :: R)]
  rw [show (3:ℕ) = 1 + 2 from rfl, TM.run_add, walkO0_run w hz Z (hz :: hs :: R)]
  rw [show (2:ℕ) = 1 + 1 from rfl, TM.run_add, deep_run w Z (w :: (hz :: hs :: R))]
  simpa only [List.replicate_zero, List.nil_append, Nat.zero_add] using
    backHo_run w 0 w Z (hz :: hs :: R)

/-- **单程前半 A2**：`ho` 块 `ho :: ho ^ (q+1)`、`hw` 段空（`2q + 8` 步）。 -/
theorem front_2 (w : ΓH) (q : ℕ) (Z R : List ΓH) :
    (rearmTM w).run (2*q + 8)
        ⟨RS.arm, hz :: (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))), hs, R⟩
      = ⟨RS.back, List.replicate (q+1+1) ho ++ Z, w, hz :: hs :: R⟩ := by
  rw [show 2*q + 8 = 1 + (2*q + 7) from by omega, TM.run_add,
    arm_run w (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))) R]
  rw [show 2*q + 7 = 1 + (2*q + 6) from by omega, TM.run_add,
    go1_run w ho (ho :: (List.replicate q ho ++ (hz :: Z))) (hs :: R)]
  rw [show 2*q + 6 = 1 + (2*q + 5) from by omega, TM.run_add,
    bound_run w (ho :: (List.replicate q ho ++ (hz :: Z))) (hz :: hs :: R)]
  rw [show 2*q + 5 = 1 + (2*q + 4) from by omega, TM.run_add,
    walkO0_run w ho (List.replicate q ho ++ (hz :: Z)) (hz :: hs :: R)]
  rw [show 2*q + 4 = (q + 1) + (q + 3) from by omega, TM.run_add,
    walkO_run w q Z (w :: (hz :: hs :: R))]
  rw [show q + 3 = 1 + (q + 2) from by omega, TM.run_add,
    deep_run w Z (List.replicate q ho ++ (ho :: (w :: (hz :: hs :: R))))]
  rw [PvsNP.DecCtr.repl_cons, backHo_run w (q+1) w Z (hz :: hs :: R), PvsNP.DecCtr.repl_cons]

/-- **单程前半 A3**：`hw` 段 `l`、`ho` 块一格（`l.length + 7` 步）。 -/
theorem front_3 (w : ΓH) (l : List ΓH) (hl : ∀ x ∈ l, x = hw) (Z R : List ΓH) :
    (rearmTM w).run (l.length + 7)
        ⟨RS.arm, hz :: (hw :: (l ++ (ho :: (hz :: Z)))), hs, R⟩
      = ⟨RS.back, ho :: Z, w, l.reverse ++ (hw :: hz :: hs :: R)⟩ := by
  rw [show l.length + 7 = 1 + (l.length + 6) from by omega, TM.run_add,
    arm_run w (hw :: (l ++ (ho :: (hz :: Z)))) R]
  rw [show l.length + 6 = 1 + (l.length + 5) from by omega, TM.run_add,
    go1_run w hw (l ++ (ho :: (hz :: Z))) (hs :: R)]
  rw [show l.length + 5 = (l.length + 1) + 4 from by omega, TM.run_add,
    walkH_l w l hl (hz :: Z) (hz :: hs :: R)]
  rw [show (4:ℕ) = 1 + 3 from rfl, TM.run_add,
    bound_run w (hz :: Z) (l.reverse ++ (hw :: hz :: hs :: R))]
  rw [show (3:ℕ) = 1 + 2 from rfl, TM.run_add,
    walkO0_run w hz Z (l.reverse ++ (hw :: hz :: hs :: R))]
  rw [show (2:ℕ) = 1 + 1 from rfl, TM.run_add,
    deep_run w Z (w :: (l.reverse ++ (hw :: hz :: hs :: R)))]
  simpa only [List.replicate_zero, List.nil_append, Nat.zero_add] using
    backHo_run w 0 w Z (l.reverse ++ (hw :: hz :: hs :: R))

/-- **单程前半 A4**：`hw` 段 `l`、`ho` 块 `ho :: ho ^ (q+1)`（`l.length + 2q + 9` 步）。 -/
theorem front_4 (w : ΓH) (l : List ΓH) (hl : ∀ x ∈ l, x = hw) (q : ℕ) (Z R : List ΓH) :
    (rearmTM w).run (l.length + 2*q + 9)
        ⟨RS.arm, hz :: (hw :: (l ++ (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))))), hs, R⟩
      = ⟨RS.back, List.replicate (q+1+1) ho ++ Z, w, l.reverse ++ (hw :: hz :: hs :: R)⟩ := by
  rw [show l.length + 2*q + 9 = 1 + (l.length + 2*q + 8) from by omega, TM.run_add,
    arm_run w (hw :: (l ++ (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))))) R]
  rw [show l.length + 2*q + 8 = 1 + (l.length + 2*q + 7) from by omega, TM.run_add,
    go1_run w hw (l ++ (ho :: (ho :: (List.replicate q ho ++ (hz :: Z))))) (hs :: R)]
  rw [show l.length + 2*q + 7 = (l.length + 1) + (2*q + 6) from by omega, TM.run_add,
    walkH_l w l hl (ho :: (List.replicate q ho ++ (hz :: Z))) (hz :: hs :: R)]
  rw [show 2*q + 6 = 1 + (2*q + 5) from by omega, TM.run_add,
    bound_run w (ho :: (List.replicate q ho ++ (hz :: Z)))
      (l.reverse ++ (hw :: hz :: hs :: R))]
  rw [show 2*q + 5 = 1 + (2*q + 4) from by omega, TM.run_add,
    walkO0_run w ho (List.replicate q ho ++ (hz :: Z)) (l.reverse ++ (hw :: hz :: hs :: R))]
  rw [show 2*q + 4 = (q + 1) + (q + 3) from by omega, TM.run_add,
    walkO_run w q Z (w :: (l.reverse ++ (hw :: hz :: hs :: R)))]
  rw [show q + 3 = 1 + (q + 2) from by omega, TM.run_add,
    deep_run w Z (List.replicate q ho ++ (ho :: (w :: (l.reverse ++ (hw :: hz :: hs :: R)))))]
  rw [PvsNP.DecCtr.repl_cons,
    backHo_run w (q+1) w Z (l.reverse ++ (hw :: hz :: hs :: R)), PvsNP.DecCtr.repl_cons]

/-! ## 7. 走回墙上（右行） -/

theorem back_to_wall_hw (j : ℕ) (L R : List ΓH) :
    (rearmTM hw).run (j + 3) ⟨RS.back, L, hw, List.replicate j hw ++ hz :: hs :: R⟩
      = ⟨RS.halt, hz :: (List.replicate j hw ++ hw :: L), hs, R⟩ := by
  cases j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rw [show (0 : ℕ) + 3 = 1 + 2 from rfl, TM.run_add, backhw_run hw hz L (hs :: R)]
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, backz_run hw hs (hw :: L) R]
    rw [backZend_run hw (hz :: hw :: L) R]
  | succ k =>
    simp only [List.replicate_succ, List.cons_append]
    rw [show k + 1 + 3 = 1 + (k + 3) from by omega, TM.run_add,
      backhw_run hw hw L (List.replicate k hw ++ hz :: hs :: R)]
    rw [show k + 3 = (k + 1) + 2 from by omega, TM.run_add,
      wR (rearmTM hw) RS.back hw (List.replicate k hw) hz (hw :: L) (hs :: R) k (by simp)
        (dBack_hw hw) (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact dBack_hw hw)
        (by intro h; cases h) (by intro h; cases h)]
    rw [PvsNP.RoundCtx.repl_rev, PvsNP.DecCtr.repl_cons]
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
      backz_run hw hs (List.replicate (k+1) hw ++ (hw :: L)) R]
    rw [backZend_run hw (hz :: (List.replicate (k+1) hw ++ (hw :: L))) R]
    rw [List.replicate_succ, List.cons_append]

theorem back_to_wall_hz (j : ℕ) (L R : List ΓH) :
    (rearmTM hz).run (j + 3) ⟨RS.back, L, hz, List.replicate j hw ++ hz :: hs :: R⟩
      = ⟨RS.halt, hz :: (List.replicate j hw ++ hz :: L), hs, R⟩ := by
  cases j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rw [show (0 : ℕ) + 3 = 1 + 2 from rfl, TM.run_add, backz_run hz hz L (hs :: R)]
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, backZh_run hz hs (hz :: L) R]
    rw [backZend_run hz (hz :: hz :: L) R]
  | succ k =>
    simp only [List.replicate_succ, List.cons_append]
    rw [show k + 1 + 3 = 1 + (k + 3) from by omega, TM.run_add,
      backz_run hz hw L (List.replicate k hw ++ hz :: hs :: R)]
    rw [show k + 3 = (k + 1) + 2 from by omega, TM.run_add,
      wR (rearmTM hz) RS.backZ hw (List.replicate k hw) hz (hz :: L) (hs :: R) k (by simp)
        (dBackZ_hw hz) (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact dBackZ_hw hz)
        (by intro h; cases h) (by intro h; cases h)]
    rw [PvsNP.RoundCtx.repl_rev]
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
      backZh_run hz hs (List.replicate k hw ++ (hw :: hz :: L)) R]
    rw [backZend_run hz (hz :: (List.replicate k hw ++ (hw :: hz :: L))) R]
    rw [PvsNP.DecCtr.repl_cons, List.replicate_succ, List.cons_append]

/-! ## 8. 一程主定理（分 `j = 0/≥1`、`q' = 0/≥1` 四形拼装） -/

/-- **一程**：入口 `hz :: hw^j ++ ho^(q'+1) ++ hz :: Z`（读头在 `hs` 上），出口 `ho` 块深一格、
腾出来的那格写成 `w`；右带 `R` **逐字不动**。步数 `2j + 2q' + 9`。 -/
theorem rearmTM_run (w : ΓH) (hwz : w = hw ∨ w = hz) (j q' : ℕ) (Z R : List ΓH) :
    (rearmTM w).run (2*j + 2*q' + 9)
        ⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩
      = ⟨RS.halt, hz :: (List.replicate j hw ++ w :: List.replicate (q'+1) ho ++ Z), hs, R⟩ := by
  rcases hwz with h | h
  · rw [h]
    cases j with
    | zero =>
      cases q' with
      | zero =>
        rw [show 2*0 + 2*0 + 9 = 6 + 3 from by omega, TM.run_add]
        rw [show (⟨RS.arm, hz :: (List.replicate 0 hw ++ List.replicate (0+1) ho ++ hz :: Z), hs, R⟩
              : Cfg RS ΓH) = ⟨RS.arm, hz :: (ho :: (hz :: Z)), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        rw [front_1 hw Z R]
        simpa [List.replicate_succ, PvsNP.DecCtr.repl_cons] using back_to_wall_hw 0 (ho :: Z) R
      | succ q =>
        rw [show 2*0 + 2*(q+1) + 9 = (2*q + 8) + 3 from by omega, TM.run_add]
        rw [show (⟨RS.arm, hz :: (List.replicate 0 hw ++ List.replicate (q+1+1) ho ++ hz :: Z), hs, R⟩
              : Cfg RS ΓH)
            = ⟨RS.arm, hz :: (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        rw [front_2 hw q Z R]
        simpa [List.replicate_succ, PvsNP.DecCtr.repl_cons] using back_to_wall_hw 0 _ R
    | succ j =>
      cases q' with
      | zero =>
        rw [show 2*(j+1) + 2*0 + 9 = ((List.replicate j hw).length + 7)
              + (j + 1 + 3) from by rw [List.length_replicate]; omega, TM.run_add]
        rw [show (⟨RS.arm, hz :: (List.replicate (j+1) hw ++ List.replicate (0+1) ho ++ hz :: Z), hs, R⟩
              : Cfg RS ΓH)
            = ⟨RS.arm, hz :: (hw :: (List.replicate j hw ++ (ho :: (hz :: Z)))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        rw [front_3 hw (List.replicate j hw)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]) Z R]
        rw [PvsNP.RoundCtx.repl_rev, PvsNP.DecCtr.repl_cons]
        simpa [List.replicate_succ, PvsNP.DecCtr.repl_cons] using back_to_wall_hw (j+1) (ho :: Z) R
      | succ q =>
        rw [show 2*(j+1) + 2*(q+1) + 9 = ((List.replicate j hw).length + 2*q + 9)
              + (j + 1 + 3) from by rw [List.length_replicate]; omega, TM.run_add]
        rw [show (⟨RS.arm, hz :: (List.replicate (j+1) hw ++ List.replicate (q+1+1) ho ++ hz :: Z), hs, R⟩
              : Cfg RS ΓH)
            = ⟨RS.arm, hz :: (hw :: (List.replicate j hw
                ++ (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        rw [front_4 hw (List.replicate j hw)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]) q Z R]
        rw [PvsNP.RoundCtx.repl_rev, PvsNP.DecCtr.repl_cons]
        simpa [List.replicate_succ, PvsNP.DecCtr.repl_cons] using back_to_wall_hw (j+1) _ R
  · rw [h]
    cases j with
    | zero =>
      cases q' with
      | zero =>
        rw [show 2*0 + 2*0 + 9 = 6 + 3 from by omega, TM.run_add]
        rw [show (⟨RS.arm, hz :: (List.replicate 0 hw ++ List.replicate (0+1) ho ++ hz :: Z), hs, R⟩
              : Cfg RS ΓH) = ⟨RS.arm, hz :: (ho :: (hz :: Z)), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        rw [front_1 hz Z R]
        simpa [List.replicate_succ, PvsNP.DecCtr.repl_cons] using back_to_wall_hz 0 (ho :: Z) R
      | succ q =>
        rw [show 2*0 + 2*(q+1) + 9 = (2*q + 8) + 3 from by omega, TM.run_add]
        rw [show (⟨RS.arm, hz :: (List.replicate 0 hw ++ List.replicate (q+1+1) ho ++ hz :: Z), hs, R⟩
              : Cfg RS ΓH)
            = ⟨RS.arm, hz :: (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        rw [front_2 hz q Z R]
        simpa [List.replicate_succ, PvsNP.DecCtr.repl_cons] using back_to_wall_hz 0 _ R
    | succ j =>
      cases q' with
      | zero =>
        rw [show 2*(j+1) + 2*0 + 9 = ((List.replicate j hw).length + 7)
              + (j + 1 + 3) from by rw [List.length_replicate]; omega, TM.run_add]
        rw [show (⟨RS.arm, hz :: (List.replicate (j+1) hw ++ List.replicate (0+1) ho ++ hz :: Z), hs, R⟩
              : Cfg RS ΓH)
            = ⟨RS.arm, hz :: (hw :: (List.replicate j hw ++ (ho :: (hz :: Z)))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        rw [front_3 hz (List.replicate j hw)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]) Z R]
        rw [PvsNP.RoundCtx.repl_rev, PvsNP.DecCtr.repl_cons]
        simpa [List.replicate_succ, PvsNP.DecCtr.repl_cons] using back_to_wall_hz (j+1) (ho :: Z) R
      | succ q =>
        rw [show 2*(j+1) + 2*(q+1) + 9 = ((List.replicate j hw).length + 2*q + 9)
              + (j + 1 + 3) from by rw [List.length_replicate]; omega, TM.run_add]
        rw [show (⟨RS.arm, hz :: (List.replicate (j+1) hw ++ List.replicate (q+1+1) ho ++ hz :: Z), hs, R⟩
              : Cfg RS ΓH)
            = ⟨RS.arm, hz :: (hw :: (List.replicate j hw
                ++ (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        rw [front_4 hz (List.replicate j hw)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]) q Z R]
        rw [PvsNP.RoundCtx.repl_rev, PvsNP.DecCtr.repl_cons]
        simpa [List.replicate_succ, PvsNP.DecCtr.repl_cons] using back_to_wall_hz (j+1) _ R


/-! ## 9. 单程的账（空间 / 右带不动） -/

/-- **右带逐字不动**：模拟区 + 参数区一格不碰。 -/
theorem rearm_right_intact (w : ΓH) (hwz : w = hw ∨ w = hz) (j q' : ℕ) (Z R : List ΓH) :
    ((rearmTM w).run (2*j + 2*q' + 9)
        ⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩).right
      = R := by
  rw [rearmTM_run w hwz j q' Z R]

/-- **右带也不动头**：出口读头仍在 `hs` 上。 -/
theorem rearm_head_intact (w : ΓH) (hwz : w = hw ∨ w = hz) (j q' : ℕ) (Z R : List ΓH) :
    ((rearmTM w).run (2*j + 2*q' + 9)
        ⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩).head
      = hs := by
  rw [rearmTM_run w hwz j q' Z R]

/-- 单程的空间账：格数 `≤` 初值 + 步数。 -/
theorem rearm_space1 (w : ΓH) (j q' : ℕ) (Z R : List ΓH) :
    PvsNP.ChkStateH.cellCount
        ((rearmTM w).run (2*j + 2*q' + 9)
          ⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩)
      ≤ PvsNP.ChkStateH.cellCount
          (⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho
            ++ hz :: Z), hs, R⟩ : Cfg RS ΓH) + (2*j + 2*q' + 9) :=
  PvsNP.StepUniformH.run_cellCount_le (rearmTM w) _ _

/-- **出口是入口同族**：`ho` 个数不变、`hz` 少一格、中间多一格 `w` —— 正是
`RoundDrv.stateIn` 形的祖先（把 `w` 写成 `hw`、再补一格 `hz` 就是入口）。 -/
theorem rearm_same_family (w : ΓH) (hwz : w = hw ∨ w = hz) (j q' : ℕ) (Z : List ΓH) :
    ((rearmTM w).run (2*j + 2*q' + 9)
        ⟨RS.arm, hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, []⟩).left
      = hz :: (List.replicate j hw ++ w :: List.replicate (q'+1) ho ++ Z) := by
  rw [rearmTM_run w hwz j q' Z []]

/-! ## 10. `decide` 小机实例（真跑） -/

/-- 例 1（单程，`w = hw`，`j = 1, q' = 0`，11 步）：`hz hw ho hz` ⇒ `hz hw hw ho`。 -/
theorem demo_one :
    (rearmTM hw).run 11 ⟨RS.arm, hz :: (hw :: (ho :: (hz :: []))), hs, []⟩
      = ⟨RS.halt, hz :: (hw :: (hw :: (ho :: []))), hs, []⟩ := by
  decide

/-- 例 2（单程，`w = hz`，`j = 0, q' = 0`，9 步）：`ho` 块让位给 `hz`。 -/
theorem demo_hz :
    (rearmTM hz).run 9 ⟨RS.arm, hz :: (ho :: (hz :: [])), hs, []⟩
      = ⟨RS.halt, hz :: (hz :: (ho :: [])), hs, []⟩ := by
  decide

/-- 例 3（单程，`w = hw`，`j = 0, q' = 1`，11 步）：两格 `ho` 块照同一规矩。 -/
theorem demo_two :
    (rearmTM hw).run 11 ⟨RS.arm, hz :: (ho :: (ho :: (hz :: []))), hs, []⟩
      = ⟨RS.halt, hz :: (hw :: (ho :: (ho :: []))), hs, []⟩ := by
  decide

/-- 例 4（提前不停）：例 1 那条带子第 10 步还没停。 -/
theorem demo_noHalt :
    ((rearmTM hw).run 10 ⟨RS.arm, hz :: (hw :: (ho :: (hz :: []))), hs, []⟩).state ≠ RS.halt := by
  decide

/-- 例 5（**整段两程**：先 `w = hw` 9 步补一格 `hw`，再（相位归零）`w = hz` 11 步收尾）：
`stateOut 1 0 0 = [hz ho hz hz]` ⇒ `stateIn 0 0 1 = [hz hw hz ho]`。 -/
theorem demo_full :
    (rearmTM hz).run 11
        ⟨RS.arm, ((rearmTM hw).run 9 ⟨RS.arm, PvsNP.RoundDrv.stateOut 1 0 0, hs, []⟩).left,
          hs, ((rearmTM hw).run 9 ⟨RS.arm, PvsNP.RoundDrv.stateOut 1 0 0, hs, []⟩).right⟩
      = ⟨RS.halt, PvsNP.RoundDrv.stateIn 0 0 1, hs, []⟩ := by
  decide

end RearmH
end PvsNP
