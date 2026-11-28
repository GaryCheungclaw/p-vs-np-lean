import PvsNP.SetStateTMWalk
import PvsNP.SetStateTM
import PvsNP.RunSafe

/-!
# S7c1 改状态段（镜像）：`setStateTMR`

`encCfgH q vs = encCellH q ++ (hs :: encCellsH vs)`（`PvsNP/CfgH.lean:125`）把状态段
紧贴读头**左边**，而外循环要求每轮左带（时钟区）原样不动，所以回合机必须在墙的右边干活
⇒ 状态段得放到读头**右边**。本文件造镜像机并证它的规格。

几何（右带 **nearest-first**，正好是 `SetStateTM` 左带的逆序）：

```
… L1 | hs | hz · ho^(q+1) · BL(hz^n) · cells …
```

* 输入右带：`hz :: (ho^(q+1) ++ (BL ++ cells))`
* 输出右带：`hz :: (ho^(q'+1) ++ (hz^(|BL|+q−q') ++ cells))`
* 左带 `L1` **原样不动**（外循环靠它），步数 `2q + 2q' + 14`。

七相（方向全反）：`s0`（写回、右移）→ `tail`（写 `hz`、右移）→ `erase`（`ho→hz` 右行撞 `hz` 停）
→ `back`（左行撞 `hs`，末步右移）→ `seek 0`（右移一格跨过段尾）→ `wr (q'+1)`（右行写 `ho`）
→ `wr 0`（左移一格）→ `home`（左行撞 `hs`，halt）。

段长 `1 + 1 + (q+2) + (q+4) + 1 + (q'+1) + 1 + (q'+3) = 2q + 2q' + 14`。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SetStateR

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 字母表不等式 -/

theorem hz_ne_hs : hz ≠ hs := fun h => hs_ne_hz h.symm
theorem ho_ne_hs : ho ≠ hs := by decide
theorem hs_ne_ho : hs ≠ ho := fun h => ho_ne_hs h.symm
theorem ho_ne_hz : ho ≠ hz := by decide

/-! ## 2. 三条通用引理（镜像：左行 + 右行覆写） -/

/-- **左行撞 `σ`（末步任意）**：左带 `A ++ (σ :: L)`（`σ ∉ A`）、读头 `x`（`x ≠ σ`）。
`|A| + 2` 步后读 `σ` 并按 `(s',a',dd)` 走。 -/
theorem walkHomeLDir {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ : ΓH) (s s' : Q) (a' : ΓH)
    (dd : Dir) (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ σ → M.δ s g = (s, g, Dir.left))
    (hstop : M.δ s σ = (s', a', dd)) :
    ∀ (A : List ΓH), σ ∉ A → ∀ (x : ΓH), x ≠ σ → ∀ (L t : List ΓH),
      M.run (A.length + 2) ⟨s, A ++ (σ :: L), x, t⟩
        = M.move s' L a' (A.reverse ++ (x :: t)) dd
  | [], _, x, hx, L, t => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 2 = 1 + 1 from by omega, TM.run_add (M := M) 1 1,
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (σ :: L) t, mvLeft,
      stepOf M s s' σ a' dd hne hne' hstop L (x :: t)]
  | a :: A', hA, x, hx, L, t => by
    have ha : a ≠ σ := fun h => hA (by simp [h])
    have hA' : σ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 2 = 1 + (A'.length + 2) from by omega,
      TM.run_add (M := M) 1 (A'.length + 2),
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (a :: (A' ++ σ :: L)) t, mvLeft,
      walkHomeLDir M σ s s' a' dd hne hne' hstep hstop A' hA' a ha L (x :: t),
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **左行前缀**：每步原样写回并左移，左带 `A ++ (σ :: L)`（`σ ∉ A`）、读头 `x ≠ σ`，
`|A| + 1` 步正好停在 `σ` 上（状态、符号都不变）。 -/
theorem walkPrefixL {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ : ΓH) (s : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ σ → M.δ s g = (s, g, Dir.left)) :
    ∀ (A : List ΓH), σ ∉ A → ∀ (x : ΓH), x ≠ σ → ∀ (L t : List ΓH),
      M.run (A.length + 1) ⟨s, A ++ (σ :: L), x, t⟩ = ⟨s, L, σ, A.reverse ++ (x :: t)⟩
  | [], _, x, hx, L, t => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 1 = 1 from rfl,
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (σ :: L) t, mvLeft]
  | a :: A', hA, x, hx, L, t => by
    have ha : a ≠ σ := fun h => hA (by simp [h])
    have hA' : σ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 1 = 1 + (A'.length + 1) from by omega,
      TM.run_add (M := M) 1 (A'.length + 1),
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (a :: (A' ++ σ :: L)) t, mvLeft,
      walkPrefixL M σ s hne hne' hstep A' hA' a ha L (x :: t),
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **右行擦**：右带 `A ++ (μ :: t)`（`μ ∉ A`）、读头 `x`（`x ≠ μ`）。
每步覆写常量 `σ` 并右移；`|A| + 1` 步后撞 `μ`，最后一步写回 `μ` 停（`stay`）。
结果左带 `σ^(|A|+1) ++ L`。 -/
theorem eraseRight {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ μ : ΓH) (s s0 : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ μ → M.δ s g = (s, σ, Dir.right))
    (hstop : M.δ s μ = (s0, μ, Dir.stay)) :
    ∀ (A : List ΓH), μ ∉ A → ∀ (x : ΓH), x ≠ μ → ∀ (L t : List ΓH),
      M.run (A.length + 2) ⟨s, L, x, A ++ μ :: t⟩
        = ⟨s0, List.replicate (A.length + 1) σ ++ L, μ, t⟩
  | [], _, x, hx, L, t => by
    simp only [List.length_nil, List.nil_append, List.replicate]
    rw [show (0 : ℕ) + 2 = 1 + 1 from by omega, TM.run_add (M := M) 1 1,
      stepOf M s s x σ Dir.right hne hne' (hstep x hx) L (μ :: t), mvRight,
      stepOf M s s0 μ μ Dir.stay hne hne' hstop (σ :: L) t, mvStay]
    rw [List.singleton_append]
  | a :: A', hA, x, hx, L, t => by
    have ha : a ≠ μ := fun h => hA (by simp [h])
    have hA' : μ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 2 = 1 + (A'.length + 2) from by omega,
      TM.run_add (M := M) 1 (A'.length + 2),
      stepOf M s s x σ Dir.right hne hne' (hstep x hx) L (a :: (A' ++ μ :: t)), mvRight,
      eraseRight M σ μ s s0 hne hne' hstep hstop A' hA' a ha (σ :: L) t]
    congr 1
    simp [List.replicate_succ', List.append_assoc]

/-! ## 3. 机器 -/

/-- 状态：七相 + 写计数。`halt` = accept = reject。 -/
inductive StR : Type where
  | halt
  | s0
  | tail
  | erase
  | back
  | seek (c : ℕ)
  | wr (c : ℕ)
  | home
  deriving DecidableEq

/-- 转移表（只依赖 `q'`：旧段长靠带子自适应）。 -/
def ssδR (q' : ℕ) : StR → ΓH → StR × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .s0, g => if g = hs then (.tail, hs, Dir.right) else (.tail, g, Dir.right)
  | .tail, _ => (.erase, hz, Dir.right)
  | .erase, g => if g = hz then (.back, hz, Dir.stay) else (.erase, hz, Dir.right)
  | .back, g => if g = hs then (.seek 0, hs, Dir.right) else (.back, g, Dir.left)
  | .seek c, g => if c = 0 then (.wr (q'+1), g, Dir.right) else (.seek (c-1), g, Dir.right)
  | .wr c, g => if c = 0 then (.home, g, Dir.left) else (.wr (c-1), ho, Dir.right)
  | .home, g => if g = hs then (.halt, hs, Dir.stay) else (.home, g, Dir.left)

/-- 改状态段机（镜像版）。 -/
def setStateTMR (q' : ℕ) : TM StR ΓH where
  start := .s0
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := ssδR q'

/-! ## 4. 转移表引理 -/

theorem dS0 (q' : ℕ) : (setStateTMR q').δ StR.s0 hs = (StR.tail, hs, Dir.right) := by
  simp [setStateTMR, ssδR]

theorem dTail (q' : ℕ) : (setStateTMR q').δ StR.tail hz = (StR.erase, hz, Dir.right) := by
  simp [setStateTMR, ssδR]

theorem dEraseStop (q' : ℕ) : (setStateTMR q').δ StR.erase hz = (StR.back, hz, Dir.stay) := by
  simp [setStateTMR, ssδR]

theorem dEraseOther (q' : ℕ) (g : ΓH) (h : g ≠ hz) :
    (setStateTMR q').δ StR.erase g = (StR.erase, hz, Dir.right) := by
  simp [setStateTMR, ssδR, h]

theorem dBackWall (q' : ℕ) : (setStateTMR q').δ StR.back hs = (StR.seek 0, hs, Dir.right) := by
  simp [setStateTMR, ssδR]

theorem dBackOther (q' : ℕ) (g : ΓH) (h : g ≠ hs) :
    (setStateTMR q').δ StR.back g = (StR.back, g, Dir.left) := by
  simp [setStateTMR, ssδR, h]

theorem dSeekZero (q' : ℕ) (g : ΓH) :
    (setStateTMR q').δ (StR.seek 0) g = (StR.wr (q'+1), g, Dir.right) := by
  simp [setStateTMR, ssδR]

theorem dWrPos (q' : ℕ) (c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    (setStateTMR q').δ (StR.wr c) g = (StR.wr (c-1), ho, Dir.right) := by
  simp [setStateTMR, ssδR, hc]

theorem dWrZero (q' : ℕ) (g : ΓH) :
    (setStateTMR q').δ (StR.wr 0) g = (StR.home, g, Dir.left) := by
  simp [setStateTMR, ssδR]

theorem dHomeWall (q' : ℕ) : (setStateTMR q').δ StR.home hs = (StR.halt, hs, Dir.stay) := by
  simp [setStateTMR, ssδR]

theorem dHomeOther (q' : ℕ) (g : ΓH) (h : g ≠ hs) :
    (setStateTMR q').δ StR.home g = (StR.home, g, Dir.left) := by
  simp [setStateTMR, ssδR, h]

/-- 除 `halt` 外都不是接受态。 -/
theorem ne_accept (q' : ℕ) (s : StR) (h : s ≠ StR.halt) : s ≠ (setStateTMR q').accept := by
  rw [show (setStateTMR q').accept = StR.halt from rfl]
  exact h

theorem ne_reject (q' : ℕ) (s : StR) (h : s ≠ StR.halt) : s ≠ (setStateTMR q').reject := by
  rw [show (setStateTMR q').reject = StR.halt from rfl]
  exact h

end SetStateR
end PvsNP

#print axioms PvsNP.SetStateR.walkHomeLDir
#print axioms PvsNP.SetStateR.eraseRight
