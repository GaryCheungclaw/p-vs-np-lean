import PvsNP.SetStateTMR
import PvsNP.SetStateTMRRun

/-!
# D2a 改状态段（镜像·状态带计数）：`setSegTM`

`SetStateTMR.lean` 的 `setStateTMR (q' : ℕ)` 把**目标段长**当机器参数——换一个 `q'`
就得换一台机器。这里把目标计数搬进**控制状态**：状态 `StSeg.s0 c / … / StSeg.home c`
一直带着 `c = q'`，于是**一台固定机器** `setSegTM` 能处理任意目标 `q' = c`。

语义与 `setStateTMR` 完全一致（七相、同样几何、同样步数），入口只是把 `c` 放进状态：

```
… L1 | hs | hz · ho^(q+1) · BL(hz^n) · cells …
入口 ⟨StSeg.s0 c, L1, hs, hz :: (ho^(q+1) ++ (BL ++ cells))⟩
出口 ⟨StSeg.halt, L1, hs, hz :: (ho^(c+1) ++ hz^(|BL|+q−c) ++ cells))⟩
```

步数闭式 `2q + 2c + 14`（把 `setStateTMR` 的 `2q + 2q' + 14` 里 `q'` 换成 `c`）。

七相：`s0 c`（写回、右移）→ `tail c` → `erase c`（`ho→hz` 右行撞 `hz` 停）
→ `back c`（左行撞 `hs`，末步右移）→ `seek c`（右移一格跨段尾）→ `wr c (c+1)`（右行写 `ho` 降计数）
→ `wr c 0`（左移一格）→ `home c`（左行撞 `hs`，halt）。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SetSeg

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 字母表不等式（与 `SetStateR` 同名，本地重声明） -/

theorem hz_ne_hs : hz ≠ hs := fun h => hs_ne_hz h.symm
theorem ho_ne_hs : ho ≠ hs := by decide
theorem hs_ne_ho : hs ≠ ho := fun h => ho_ne_hs h.symm
theorem ho_ne_hz : ho ≠ hz := by decide

/-! ## 2. 机器：状态把目标计数 `c` 带在身上 -/

/-- 状态：七相 + 目标计数 `c`（`wr` 还多一个剩余计数 `i`）。`halt` = accept = reject。 -/
inductive StSeg : Type where
  | halt
  | s0 (c : ℕ)
  | tail (c : ℕ)
  | erase (c : ℕ)
  | back (c : ℕ)
  | seek (c : ℕ)
  | wr (c : ℕ) (i : ℕ)
  | home (c : ℕ)
  deriving DecidableEq

/-- 转移表（**不依赖任何机器参数**：目标段长从状态 `c` 里读）。 -/
def ssδSeg : StSeg → ΓH → StSeg × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .s0 c, g => if g = hs then (.tail c, hs, Dir.right) else (.tail c, g, Dir.right)
  | .tail c, _ => (.erase c, hz, Dir.right)
  | .erase c, g => if g = hz then (.back c, hz, Dir.stay) else (.erase c, hz, Dir.right)
  | .back c, g => if g = hs then (.seek c, hs, Dir.right) else (.back c, g, Dir.left)
  | .seek c, g => (.wr c (c+1), g, Dir.right)
  | .wr c i, g => if i = 0 then (.home c, g, Dir.left) else (.wr c (i-1), ho, Dir.right)
  | .home c, g => if g = hs then (.halt, hs, Dir.stay) else (.home c, g, Dir.left)

/-- 改状态段机（固定机器；目标长度在状态里）。 -/
def setSegTM : TM StSeg ΓH where
  start := .halt
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := ssδSeg

/-! ## 3. 转移表引理 -/

theorem dS0 (c : ℕ) : setSegTM.δ (StSeg.s0 c) hs = (StSeg.tail c, hs, Dir.right) := by
  simp [setSegTM, ssδSeg]

theorem dTail (c : ℕ) : setSegTM.δ (StSeg.tail c) hz = (StSeg.erase c, hz, Dir.right) := by
  simp [setSegTM, ssδSeg]

theorem dEraseStop (c : ℕ) : setSegTM.δ (StSeg.erase c) hz = (StSeg.back c, hz, Dir.stay) := by
  simp [setSegTM, ssδSeg]

theorem dEraseOther (c : ℕ) (g : ΓH) (h : g ≠ hz) :
    setSegTM.δ (StSeg.erase c) g = (StSeg.erase c, hz, Dir.right) := by
  simp [setSegTM, ssδSeg, h]

theorem dBackWall (c : ℕ) : setSegTM.δ (StSeg.back c) hs = (StSeg.seek c, hs, Dir.right) := by
  simp [setSegTM, ssδSeg]

theorem dBackOther (c : ℕ) (g : ΓH) (h : g ≠ hs) :
    setSegTM.δ (StSeg.back c) g = (StSeg.back c, g, Dir.left) := by
  simp [setSegTM, ssδSeg, h]

theorem dSeek (c : ℕ) (g : ΓH) :
    setSegTM.δ (StSeg.seek c) g = (StSeg.wr c (c+1), g, Dir.right) := by
  simp [setSegTM, ssδSeg]

theorem dWrPos (c : ℕ) (i : ℕ) (hi : i ≠ 0) (g : ΓH) :
    setSegTM.δ (StSeg.wr c i) g = (StSeg.wr c (i-1), ho, Dir.right) := by
  simp [setSegTM, ssδSeg, hi]

theorem dWrZero (c : ℕ) (g : ΓH) :
    setSegTM.δ (StSeg.wr c 0) g = (StSeg.home c, g, Dir.left) := by
  simp [setSegTM, ssδSeg]

theorem dHomeWall (c : ℕ) : setSegTM.δ (StSeg.home c) hs = (StSeg.halt, hs, Dir.stay) := by
  simp [setSegTM, ssδSeg]

theorem dHomeOther (c : ℕ) (g : ΓH) (h : g ≠ hs) :
    setSegTM.δ (StSeg.home c) g = (StSeg.home c, g, Dir.left) := by
  simp [setSegTM, ssδSeg, h]

/-- 除 `halt` 外都不是接受态。 -/
theorem ne_accept (s : StSeg) (h : s ≠ StSeg.halt) : s ≠ setSegTM.accept := by
  rw [show setSegTM.accept = StSeg.halt from rfl]
  exact h

theorem ne_reject (s : StSeg) (h : s ≠ StSeg.halt) : s ≠ setSegTM.reject := by
  rw [show setSegTM.reject = StSeg.halt from rfl]
  exact h

end SetSeg
end PvsNP
