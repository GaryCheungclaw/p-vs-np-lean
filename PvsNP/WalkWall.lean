import PvsNP.CfgH

/-!
# S1b 回墙机 `toWallTM`（`WalkWall`）

`holdCfgH` 每复制完一轮，读头停在副本右邻的空白 `hz` 上；
要再复制一轮必须先把读头送回第二道墙 `hs`。本文件就造这台「回墙机」。

## 状态表

| 状态 | 含义 | 行为 |
|---|---|---|
| `1` | 干活（start） | 读 `hz`：写回、左移；读 `hw`：写回、左移；读 `hs`：写回、**不动**，转 `0` |
| `0` | 接受（accept） | 停机 |
| `2` | 拒绝（reject） | 停机 |

空白 = `hz`，输入符号 = `hw`。

## 几何与步数

输入（左带最近优先）：

```
⟨1, hw^n ++ (hs :: A), hz, R⟩
```

即物理带子 `A^rev  hs  hw^n  [hz 读头]  R`。

* 第 1 步：读 `hz` → 写回、左移，读头落到 `hw`（`n = 0` 时直接落到 `hs`）；
* 中间 `n` 步：逐个读 `hw` → 写回、左移，`hw` 依次落到右带，右带攒成 `hw^n ++ (hz :: R)`；
* 最后 1 步：读 `hs` → 写回、不动、转 `0`。

合计 `n + 2` 步，结果

```
⟨0, A, hs, hw^n ++ (hz :: R)⟩
```

判据：零 sorry、零 admit、无新 axiom。
-/

set_option autoImplicit false

namespace PvsNP
namespace WalkWall

open PvsNP.HeadTM3

/-- 回墙机：`hz → 左`，`hw → 左`，`hs → 停机`；其余 → 拒绝。 -/
def toWallTM : TM (Fin 3) ΓH where
  start := 1
  accept := 0
  reject := 2
  blank := hz
  inp := fun _ => hw
  δ := fun _ g =>
    if g = hz then (1, hz, Dir.left)
    else if g = hw then (1, hw, Dir.left)
    else if g = 4 then (1, (4 : ΓH), Dir.left)
    else if g = hs then (0, hs, Dir.stay)
    else (2, g, Dir.stay)

theorem tw_blank : toWallTM.blank = hz := rfl

/-! ## 一、转移表 -/

theorem d_hz : toWallTM.δ 1 hz = (1, hz, Dir.left) := by simp [toWallTM]

theorem d_hw : toWallTM.δ 1 hw = (1, hw, Dir.left) := by simp [toWallTM, hw_ne_hz]

theorem hs_ne_four : hs ≠ (4 : ΓH) := by decide

theorem d_hs : toWallTM.δ 1 hs = (0, hs, Dir.stay) := by
  simp [toWallTM, hs_ne_hz, hs_ne_hw, hs_ne_four]

theorem d_ctxB : toWallTM.δ 1 (4 : ΓH) = (1, 4, Dir.left) := by
  simp [toWallTM, hz, hw]

theorem d_other (g : ΓH) (h1 : g ≠ hz) (h2 : g ≠ hw) (h4 : g ≠ 4) (h3 : g ≠ hs) :
    toWallTM.δ 1 g = (2, g, Dir.stay) := by
  simp [toWallTM, h1, h2, h3, h4]

/-! ## 二、单步 -/

/-- 通用单步：当前状态未停机时，走一步就是按转移表 `move` 一次。 -/
theorem tw_step (q q' : Fin 3) (a a' : ΓH) (dd : Dir)
    (hA : q ≠ toWallTM.accept) (hR : q ≠ toWallTM.reject)
    (hδ : toWallTM.δ q a = (q', a', dd)) (L R : List ΓH) :
    toWallTM.run 1 ⟨q, L, a, R⟩ = toWallTM.move q' L a' R dd := by
  have hh : ¬ toWallTM.halted ⟨q, L, a, R⟩ := by
    show ¬(q = toWallTM.accept ∨ q = toWallTM.reject)
    simp [hA, hR]
  have hstep : toWallTM.step ⟨q, L, a, R⟩ = toWallTM.move q' L a' R dd := by
    unfold TM.step
    rw [if_neg hh, hδ]
  rw [show toWallTM.run 1 ⟨q, L, a, R⟩ = toWallTM.step ⟨q, L, a, R⟩ from rfl, hstep]

/-- 读 `hz`（左边非空）：写回、左移。 -/
theorem tw_hz (g : ΓH) (L R : List ΓH) :
    toWallTM.run 1 ⟨1, g :: L, hz, R⟩ = ⟨1, L, g, hz :: R⟩ := by
  rw [tw_step 1 1 hz hz Dir.left (by decide) (by decide) d_hz (g :: L) R]
  simp [TM.move]

/-- 读 `hw`：写回、左移。 -/
theorem tw_hw (L R : List ΓH) :
    toWallTM.run 1 ⟨1, L, hw, R⟩ = toWallTM.move 1 L hw R Dir.left := by
  rw [tw_step 1 1 hw hw Dir.left (by decide) (by decide) d_hw L R]

/-- 读 `hs`：写回、不动、转停机态 `0`。 -/
theorem tw_hs (L R : List ΓH) :
    toWallTM.run 1 ⟨1, L, hs, R⟩ = ⟨0, L, hs, R⟩ := by
  rw [tw_step 1 0 hs hs Dir.stay (by decide) (by decide) d_hs L R]
  simp [TM.move]

/-! ## 三、`replicate` 的挪格引理 -/

/-- `a^(k+1) ++ L = a^k ++ (a :: L)`。 -/
theorem rep_cons (k : ℕ) (a : ΓH) (L : List ΓH) :
    List.replicate (k + 1) a ++ L = List.replicate k a ++ (a :: L) := by
  induction k generalizing L with
  | zero => rfl
  | succ m ih =>
    show a :: (List.replicate (m + 1) a ++ L) = a :: (List.replicate m a ++ a :: L)
    rw [ih]

/-! ## 四、左行：`hw^j` 逐个复写过去，`j + 1` 步落在 `hs` 上 -/

/-- **`tw_walk`**：头上 `hw`、左边还有 `hw^j`，走 `j + 1` 步正好落到墙 `hs` 上，
`hw` 全数落到右带，状态仍是干活的 `1`。 -/
theorem tw_walk (j : ℕ) (L t : List ΓH) :
    toWallTM.run (j + 1) ⟨1, List.replicate j hw ++ (hs :: L), hw, t⟩
      = ⟨1, L, hs, List.replicate j hw ++ (hw :: t)⟩ := by
  induction j generalizing L t with
  | zero =>
    show toWallTM.run 1 ⟨1, hs :: L, hw, t⟩ = ⟨1, L, hs, hw :: t⟩
    rw [tw_hw]
    simp [TM.move]
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add (M := toWallTM) 1 (k + 1)]
    have h1 : toWallTM.run 1 ⟨1, List.replicate (k + 1) hw ++ (hs :: L), hw, t⟩
        = ⟨1, List.replicate k hw ++ (hs :: L), hw, hw :: t⟩ := by
      rw [List.replicate_succ]
      rw [tw_hw]
      simp [TM.move]
    rw [h1, ih L (hw :: t), rep_cons k hw (hw :: t)]

/-! ## 五、主定理：`n + 2` 步回墙 -/

/-- **回墙机主定理**：从副本右邻的空白 `hz` 出发，`n + 2` 步后读头停在墙 `hs` 上，
状态 `0`（真接受，`0 = accept`），左带恰好剩下墙左边的 `A`。 -/
theorem toWall_run (n : ℕ) (A : List ΓH) (R : List ΓH) :
    toWallTM.run (n + 2) ⟨1, List.replicate n hw ++ (hs :: A), hz, R⟩
      = ⟨0, A, hs, List.replicate n hw ++ (hz :: R)⟩ := by
  rcases n with _ | k
  · rw [show (0 : ℕ) + 2 = 1 + 1 from by omega, TM.run_add (M := toWallTM) 1 1]
    rw [show List.replicate 0 hw ++ (hs :: A) = hs :: A from rfl]
    rw [tw_hz hs A R, tw_hs A (hz :: R)]
    rfl
  · rw [show k + 1 + 2 = 1 + (k + 1 + 1) from by omega,
      TM.run_add (M := toWallTM) 1 (k + 1 + 1)]
    rw [show List.replicate (k + 1) hw ++ (hs :: A)
        = hw :: (List.replicate k hw ++ (hs :: A)) from by
          rw [List.replicate_succ, List.cons_append]]
    rw [tw_hz hw (List.replicate k hw ++ (hs :: A)) R]
    rw [show k + 1 + 1 = (k + 1) + 1 from by omega,
      TM.run_add (M := toWallTM) (k + 1) 1]
    rw [tw_walk k A (hz :: R), tw_hs A (List.replicate k hw ++ (hw :: hz :: R)),
      rep_cons k hw (hz :: R)]

/-- 跑完是接受态（`state = 0`）。 -/
theorem toWall_halt (n : ℕ) (A : List ΓH) (R : List ΓH) :
    (toWallTM.run (n + 2) ⟨1, List.replicate n hw ++ (hs :: A), hz, R⟩).state = 0 := by
  rw [toWall_run]

end WalkWall
end PvsNP

#print axioms PvsNP.WalkWall.toWall_run
#print axioms PvsNP.WalkWall.toWall_halt
