import PvsNP.ApplyTMWalk

/-!
# E2 `shiftRTM`：把「墙右边一整段」右移 `W` 格（插 `W` 个空白）

入口：读头停在墙 `hs` 上，右边是 `S ++ [hs]`（左墙 `hs` 与收尾 `hs` 夹住 `S`，且 `hs ∉ S`）。
出口：读头回到墙 `hs` 上，右边变成 `hz^W ++ S ++ [hs]`，即贴着墙插进 `W` 个空白。

为什么只写到 `S ++ [hs]`：机器搬格时要在收尾哨兵右侧轮流写 `W` 格、并靠两个相邻 `hs` 判断「到头了」，
所以收尾 `hs` 右侧那 `W` 格的内容必然被覆写；单带上哨兵之后不能再放别的东西（`rest` 只可能是空白），
故规格直接写死在 `S ++ [hs]`。

机器五段：`go`（离开墙）→ `seek`（右行找收尾 `hs`）→ 逐格「挖空格、右搬 `W` 格」的循环
（`procH` 首格 / `proc` 后续格，均先写 `hz` 再进 `carr c k` 右行 `W−1` 格，随后 `carr c 0`
写回 `c` 左行，`ret W` 退到左侧邻格）→ `proc` 读到墙 `hs` 即 `halt`。

主规格与步数闭式见 `ShiftTMRun.shiftRTM_run`（`ShiftTMRun.shiftSteps`）。

⚠️ 关于 `S` 的假设：`hs ∉ S` 是**必须**的（不是偷懒）：单带机不可能对「任意 `S`」右移，
证明见 `NOTES_E2_SHIFT.md`（三行反证：远处多一个非空格的输入，前 `k` 步完全一样）。
`S` 里可以有 `hz`/`ho`/`hm`/`hhd` 任何其它符号。

零 sorry、零 admit。
-/

namespace PvsNP
namespace ShiftTM

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 0. 两条通用小件（单步展开不要 `run_add`） -/

theorem run_succ {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (k : ℕ) (c : Cfg Q ΓH) :
    M.run (k + 1) c = M.run k (M.step c) := rfl

theorem stepOf' {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (s s' : Q) (a a' : ΓH) (dd : Dir)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hδ : M.δ s a = (s', a', dd)) (L r : List ΓH) :
    M.step ⟨s, L, a, r⟩ = M.move s' L a' r dd := by
  have hh : ¬ M.halted ⟨s, L, a, r⟩ := fun h => h.elim hne hne'
  unfold TM.step
  rw [if_neg hh, hδ]

/-! ## 1. 状态与转移表 -/

/-- 状态：`go` 离开墙；`seek` 右行找 `hs`；`procH` 处理首格（无条件）；`proc` 处理后续格
（读 `hs` 即停）；`carr c k` 拿着 `c` 右行 `k` 格写 `hz`；`ret k` 左行 `k` 格；`halt`。 -/
inductive StSh : Type where
  | go
  | seek
  | procH
  | proc
  | carr (c : ΓH) (k : ℕ)
  | ret (k : ℕ)
  | halt
  deriving DecidableEq

/-- 转移表。 -/
def shδ (W : ℕ) : StSh → ΓH → StSh × ΓH × Dir
  | .go, g => (.seek, g, Dir.right)
  | .seek, g => if g = hs then (.procH, hs, Dir.stay) else (.seek, g, Dir.right)
  | .procH, g => (.carr g (W - 1), hz, Dir.right)
  | .proc, g => if g = hs then (.halt, hs, Dir.stay) else (.carr g (W - 1), hz, Dir.right)
  | .carr c k, _ => if k = 0 then (.ret W, c, Dir.left) else (.carr c (k - 1), hz, Dir.right)
  | .ret k, g => if k ≤ 1 then (.proc, g, Dir.left) else (.ret (k - 1), g, Dir.left)
  | .halt, g => (.halt, g, Dir.stay)

/-- 右移 `W` 格机。 -/
def shiftRTM (W : ℕ) : TM StSh ΓH where
  start := .go
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := shδ W

/-- 步数闭式：`|S| + 3 + (|S|+1)·(2W+1)`（主规格见 `ShiftTMRun.shiftRTM_run`）。 -/
def shiftSteps (W : ℕ) (S : List ΓH) : ℕ := S.length + 3 + (S.length + 1) * (2 * W + 1)

theorem shiftRTM_blank (W : ℕ) : (shiftRTM W).blank = hz := rfl
theorem shiftRTM_accept (W : ℕ) : (shiftRTM W).accept = StSh.halt := rfl
theorem shiftRTM_reject (W : ℕ) : (shiftRTM W).reject = StSh.halt := rfl

/-! ## 2. 转移表逐条 -/

theorem dGo (W : ℕ) (g : ΓH) :
    (shiftRTM W).δ StSh.go g = (StSh.seek, g, Dir.right) := rfl

theorem dSeekHit (W : ℕ) :
    (shiftRTM W).δ StSh.seek hs = (StSh.procH, hs, Dir.stay) := by
  simp [shiftRTM, shδ]

theorem dSeekOther (W : ℕ) (g : ΓH) (h : g ≠ hs) :
    (shiftRTM W).δ StSh.seek g = (StSh.seek, g, Dir.right) := by
  simp [shiftRTM, shδ, h]

theorem dProcH (W : ℕ) (g : ΓH) :
    (shiftRTM W).δ StSh.procH g = (StSh.carr g (W - 1), hz, Dir.right) := rfl

theorem dProcHit (W : ℕ) :
    (shiftRTM W).δ StSh.proc hs = (StSh.halt, hs, Dir.stay) := by
  simp [shiftRTM, shδ]

theorem dProcOther (W : ℕ) (g : ΓH) (h : g ≠ hs) :
    (shiftRTM W).δ StSh.proc g = (StSh.carr g (W - 1), hz, Dir.right) := by
  simp [shiftRTM, shδ, h]

theorem dCarrZero (W : ℕ) (c : ΓH) (g : ΓH) :
    (shiftRTM W).δ (StSh.carr c 0) g = (StSh.ret W, c, Dir.left) := rfl

theorem dCarrPos (W : ℕ) (c : ΓH) (k : ℕ) (hk : k ≠ 0) (g : ΓH) :
    (shiftRTM W).δ (StSh.carr c k) g = (StSh.carr c (k - 1), hz, Dir.right) := by
  simp [shiftRTM, shδ, hk]

theorem dRetLe (W : ℕ) (k : ℕ) (hk : k ≤ 1) (g : ΓH) :
    (shiftRTM W).δ (StSh.ret k) g = (StSh.proc, g, Dir.left) := by
  simp [shiftRTM, shδ, hk]

theorem dRetPos (W : ℕ) (k : ℕ) (hk : ¬ k ≤ 1) (g : ΓH) :
    (shiftRTM W).δ (StSh.ret k) g = (StSh.ret (k - 1), g, Dir.left) := by
  simp [shiftRTM, shδ, hk]

/-! ## 3. 左行（读头符号写回）的通用形状（`blank = hz`） -/

theorem mvLeftSh (W : ℕ) (s : StSh) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    (shiftRTM W).move s L a t Dir.left = ⟨s, L.tail, L.headD hz, a :: t⟩ := by
  cases L with
  | nil => rfl
  | cons b l => rfl

end ShiftTM
end PvsNP
