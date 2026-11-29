/-
# E17 · 接缝补法机 `seamSh`（定宽原地改写）

E16（`PvsNP/CrossSeam.lean`）把两边摆在一起后只剩一件事：把 E 侧出口右带里那块
`hz^{mb+3}` **原地**改写成 `hx :: hw^{mb+1} ++ [hz]`（长度一样：`mb+3`），
并把读头停到块左边的 `hw` 上。本文件造这台机并把它跑通。

## 0. 关键设计点（`ΓH` 的空白就是 `hz`）

* `ΓH` 的 `blank = hz`，所以「块尾」**不能**靠「读到的不是 `z`」判断 ——
  空白本身就是 `hz`，块尾后面马上就是无限空白。本机的办法：块尾右侧必须有一个
  **非空白记号**（E 侧出口 `eExitRight` 里紧跟着的 `hw^{W-mb-2}` 恰好就是它），
  扫块时读到它才收工，然后把「刚写的最后一格」改回 `hz`。
* 因此本机**必须**带尾部哨兵：`… ++ hz^{mb+3} ++ (hw :: r)`。这也正好点出 E16
  条件式闭环的真实缺口（见 `NOTES_E17_SEAMSH.md` §3）：`roundIn a n L'` 的右带
  **恰好在 `[hz]` 收尾**，而 E 侧带子在块后面还有一长段数据；单带机不能搬格，
  所以「精确等于 `roundIn a n L'`」不是一台 TM 能做到的事 —— D 侧入口必须
  容忍尾部（或者 E 侧先把尾部挪开）。
* `accept = reject = 12`（永不进入）：这样**状态 `0` 可以是工作状态**，
  E16 的 `seamIn`（状态 `0`）可以**直接**喂进来；正好停在最后一步时状态回到 `0`。

## 1. 相位（状态就是位置，无计数器）

`0` 起步/跳过一格 → `1` 右行压 `hw` 区 → `2` 首格写 `hx`、其余写 `hw` →
`3` 把最后一格改回 `hz` → `4` 左行压 `hw` 回块首，读到 `hx` 即收工回状态 `0`。

步数（`n` = 块左侧 `hw` 区在**读头右方**的格数，`mb` = 参数）：
`1 + (n+1) + 1 + (mb+2) + 1 + 1 + (mb+2) = n + 2·mb + 9`。

零 sorry、零 admit。
-/

import PvsNP.CrossSeam

namespace PvsNP
namespace SeamShift

open PvsNP.HeadTM3 (hz hw hx cfH)

set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4000

abbrev ΓH : Type := PvsNP.HeadTM3.ΓH
abbrev ΓL : Type := PvsNP.Lookup.ΓL

/-! ## 1. 机器 -/

/-- 接缝补法机（定宽原地改写 `hz^{mb+3} → hx :: hw^{mb+1} ++ [hz]`）。 -/
def seamSh : TM ℕ ΓH where
  start := 0
  accept := 12
  reject := 12
  blank := hz
  inp := fun b => if b then 1 else hz
  δ := fun q g =>
    match q with
    | 0 => (1, g, Dir.right)
    | 1 => if g.val = 8 then (1, hw, Dir.right) else (2, hx, Dir.right)
    | 2 => if g.val = 0 then (2, hw, Dir.right) else (3, g, Dir.left)
    | 3 => (4, hz, Dir.left)
    | 4 => if g.val = 3 then (0, hx, Dir.left) else (4, hw, Dir.left)
    | _ => (12, g, Dir.stay)

theorem acc12 : seamSh.accept = 12 := rfl
theorem rej12 : seamSh.reject = 12 := rfl

/-- 通用单步展开（状态不是 `12`，转移动手写）。 -/
theorem stepOf (s s' : ℕ) (a a' : ΓH) (dd : Dir) (hne : s ≠ 12)
    (hδ : seamSh.δ s a = (s', a', dd)) (L r : List ΓH) :
    seamSh.step ⟨s, L, a, r⟩ = seamSh.move s' L a' r dd := by
  have hh : ¬ seamSh.halted ⟨s, L, a, r⟩ := by
    simp only [TM.halted, acc12, rej12]
    omega
  simp only [TM.step, hh, if_false]
  exact congrArg (fun t => seamSh.move t.1 L t.2.1 r t.2.2) hδ

/-- `run 1 = step`。 -/
theorem run_one (c : Cfg ℕ ΓH) : seamSh.run 1 c = seamSh.step c := rfl
/-- `run (k+1) = run k ∘ step`（右结合用）。 -/
theorem run_succ' (k : ℕ) (c : Cfg ℕ ΓH) :
    seamSh.run (k + 1) c = seamSh.run k (seamSh.step c) := rfl

/-! ## 2. 单步（右行相位带 `b :: r`，左行相位带 `hd :: tl`） -/

theorem st0 (L : List ΓH) (g b : ΓH) (r : List ΓH) :
    seamSh.step ⟨0, L, g, b :: r⟩ = ⟨1, g :: L, b, r⟩ := by
  rw [stepOf 0 1 g g Dir.right (by decide) rfl L (b :: r)]
  cases L <;> rfl

theorem st1w (L : List ΓH) (b : ΓH) (r : List ΓH) :
    seamSh.step ⟨1, L, hw, b :: r⟩ = ⟨1, hw :: L, b, r⟩ := by
  rw [stepOf 1 1 hw hw Dir.right (by decide) (by decide) L (b :: r)]
  cases L <;> rfl

theorem st1z (L : List ΓH) (b : ΓH) (r : List ΓH) :
    seamSh.step ⟨1, L, hz, b :: r⟩ = ⟨2, hx :: L, b, r⟩ := by
  rw [stepOf 1 2 hz hx Dir.right (by decide) (by decide) L (b :: r)]
  cases L <;> rfl

theorem st2z (L : List ΓH) (b : ΓH) (r : List ΓH) :
    seamSh.step ⟨2, L, hz, b :: r⟩ = ⟨2, hw :: L, b, r⟩ := by
  rw [stepOf 2 2 hz hw Dir.right (by decide) (by decide) L (b :: r)]
  cases L <;> rfl

theorem st2w (hd : ΓH) (tl : List ΓH) (r : List ΓH) :
    seamSh.step ⟨2, hd :: tl, hw, r⟩ = ⟨3, tl, hd, hw :: r⟩ := by
  rw [stepOf 2 3 hw hw Dir.left (by decide) (by decide) (hd :: tl) r]
  rfl

theorem st3 (hd : ΓH) (tl : List ΓH) (g : ΓH) (r : List ΓH) :
    seamSh.step ⟨3, hd :: tl, g, r⟩ = ⟨4, tl, hd, hz :: r⟩ := by
  rw [stepOf 3 4 g hz Dir.left (by decide) rfl (hd :: tl) r]
  rfl

theorem st4w (hd : ΓH) (tl : List ΓH) (r : List ΓH) :
    seamSh.step ⟨4, hd :: tl, hw, r⟩ = ⟨4, tl, hd, hw :: r⟩ := by
  rw [stepOf 4 4 hw hw Dir.left (by decide) (by decide) (hd :: tl) r]
  rfl

theorem st4x (hd : ΓH) (tl : List ΓH) (r : List ΓH) :
    seamSh.step ⟨4, hd :: tl, hx, r⟩ = ⟨0, tl, hd, hx :: r⟩ := by
  rw [stepOf 4 0 hx hx Dir.left (by decide) (by decide) (hd :: tl) r]
  rfl

/-! ## 3. 附录小件：`replicate` 与 `++` 的两条形状引理 -/

theorem rep_cons (k : ℕ) (a : ΓH) (L : List ΓH) :
    List.replicate k a ++ (a :: L) = List.replicate (k + 1) a ++ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show a :: (List.replicate k a ++ (a :: L)) = a :: (List.replicate (k + 1) a ++ L)
    rw [ih]

/-- `replicate (k+1) x ++ X = x :: (replicate k x ++ X)`（定义相等）。 -/
theorem peel1 (k : ℕ) (x : ΓH) (X : List ΓH) :
    List.replicate (k + 1) x ++ X = x :: (List.replicate k x ++ X) := rfl

/-! ## 4. 三个多步相位引理 -/

/-- 相位 1：从 `hw` 上右行 `k+1` 步，停在块首 `hz`。 -/
theorem walk1 (k : ℕ) (L : List ΓH) (rest : List ΓH) :
    seamSh.run (k + 1) ⟨1, L, hw, List.replicate k hw ++ (hz :: rest)⟩
      = ⟨1, List.replicate (k + 1) hw ++ L, hz, rest⟩ := by
  induction k generalizing L with
  | zero =>
    rw [run_one]
    show seamSh.step ⟨1, L, hw, hz :: rest⟩ = _
    rw [st1w]
    rfl
  | succ k ih =>
    rw [run_succ']
    show seamSh.run (k + 1) (seamSh.step ⟨1, L, hw, hw :: (List.replicate k hw ++ (hz :: rest))⟩) = _
    rw [st1w, ih (hw :: L), rep_cons (k + 1) hw L]

/-- 相位 2：从 `hz` 上右行 `k+1` 步、每格写 `hw`，停在 `b :: r` 的第一个格。 -/
theorem walk2 (k : ℕ) (L : List ΓH) (b : ΓH) (r : List ΓH) :
    seamSh.run (k + 1) ⟨2, L, hz, List.replicate k hz ++ (b :: r)⟩
      = ⟨2, List.replicate (k + 1) hw ++ L, b, r⟩ := by
  induction k generalizing L with
  | zero =>
    rw [run_one]
    show seamSh.step ⟨2, L, hz, b :: r⟩ = _
    rw [st2z]
    rfl
  | succ k ih =>
    rw [run_succ']
    show seamSh.run (k + 1) (seamSh.step ⟨2, L, hz, hz :: (List.replicate k hz ++ (b :: r))⟩) = _
    rw [st2z, ih (hw :: L), rep_cons (k + 1) hw L]

/-- 相位 4：从 `hw` 上左行，跨过 `k` 个块内 `hw` 与块首 `hx`，停在块左的 `hw` 上。 -/
theorem back4 (k : ℕ) (hd : ΓH) (tl : List ΓH) (r : List ΓH) :
    seamSh.run (k + 2) ⟨4, List.replicate k hw ++ (hx :: hd :: tl), hw, r⟩
      = ⟨0, tl, hd, hx :: List.replicate (k + 1) hw ++ r⟩ := by
  induction k generalizing hd tl r with
  | zero =>
    rw [show 0 + 2 = 1 + 1 from rfl, run_succ', run_one]
    rw [show List.replicate 0 hw ++ (hx :: hd :: tl) = hx :: hd :: tl from rfl]
    rw [st4w]
    rw [st4x]
    rfl
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, run_succ']
    show seamSh.run (k + 2) (seamSh.step ⟨4, hw :: (List.replicate k hw ++ (hx :: hd :: tl)), hw, r⟩) = _
    rw [st4w, ih hd tl (hw :: r)]
    exact congrArg (fun (t : List ΓH) => (⟨0, tl, hd, hx :: t⟩ : Cfg ℕ ΓH)) (rep_cons (k + 1) hw r)

/-! ## 4. 主定理 -/

/-- `run1`：状态 `1` 起跑（E 侧读头那一格 `hz` 已经落到左带）。
右带 `hw^n ++ hz^{mb+3} ++ (hw :: r)`：读头右边有 `n` 个 `hw`，加上读头那格共 `n+1` 个。
`r` 是哨兵之后的尾巴。 -/
theorem run1 (n mb : ℕ) (L : List ΓH) (r : List ΓH) :
    seamSh.run (n + 2 * mb + 8)
      ⟨1, L, hw, List.replicate n hw ++ (List.replicate (mb + 3) hz ++ (hw :: r))⟩
      = ⟨0, List.replicate n hw ++ L, hw,
          hx :: (List.replicate (mb + 1) hw ++ (hz :: (hw :: r)))⟩ := by
  rw [show n + 2 * mb + 8
        = (n + 1) + (1 + (((mb + 1) + 1) + (1 + (1 + (mb + 2))))) by omega]
  -- 相位 1：右行压过 hw 区，停在块首 hz
  rw [TM.run_add]
  rw [peel1 (mb + 2) hz (hw :: r)]
  rw [walk1 n L (List.replicate (mb + 2) hz ++ (hw :: r))]
  -- 块首写 hx
  rw [TM.run_add]
  rw [peel1 (mb + 1) hz (hw :: r)]
  rw [run_one, st1z]
  -- 相位 2：余下 mb+2 格写 hw
  rw [TM.run_add]
  rw [walk2 (mb + 1) (hx :: (List.replicate (n + 1) hw ++ L)) hw r]
  -- 哨兵处：写回 hw、左退一格、把最后一格改回 hz
  rw [TM.run_add]
  rw [peel1 (mb + 1) hw (hx :: (List.replicate (n + 1) hw ++ L))]
  rw [run_one, st2w]
  rw [TM.run_add]
  rw [peel1 mb hw (hx :: (List.replicate (n + 1) hw ++ L))]
  rw [run_one, st3]
  -- 相位 4：左行回块首
  exact back4 mb hw (List.replicate n hw ++ L) (hz :: hw :: r)

/-- **`seamSh_run`**：从接缝入口（状态 `0`、读头 `hz`、右带
`hw^n ++ hz^{mb+3} ++ (hw :: r)`，读头右边 `n` 格 `hw`）起跑，`n + 2·mb + 9` 步后
到状态 `0`、读头在块左的 `hw`、右带 `hx :: hw^{mb+1} ++ [hz] ++ (hw :: r)`。 -/
theorem seamSh_run (n mb : ℕ) (L : List ΓH) (r : List ΓH) :
    seamSh.run (n + 2 * mb + 9)
      ⟨0, L, hz, List.replicate (n + 1) hw ++ (List.replicate (mb + 3) hz ++ (hw :: r))⟩
      = ⟨0, List.replicate n hw ++ (hz :: L), hw,
          hx :: (List.replicate (mb + 1) hw ++ (hz :: (hw :: r)))⟩ := by
  rw [show n + 2 * mb + 9 = 1 + (n + 2 * mb + 8) by omega]
  rw [TM.run_add]
  rw [peel1 n hw (List.replicate (mb + 3) hz ++ (hw :: r))]
  rw [run_one, st0]
  exact run1 n mb (hz :: L) r

/-! ## 5. `decide` 小例（`W = 4, mb = 2` 形状：区 2 格 + 块 5 格，`n + 2mb + 9 = 14`） -/

example : seamSh.run (1 + 2 * 2 + 9) ⟨0, [], hz,
    List.replicate 2 hw ++ List.replicate 5 hz ++ (hw :: [])⟩
      = ⟨0, [hw, hz], hw, [hx, hw, hw, hw, hz, hw]⟩ := by
  simpa using seamSh_run 1 2 ([] : List ΓH) ([] : List ΓH)

/-- 形状 `mb = 0`（块 3 格）：`0 + 0 + 9 = 9` 步。 -/
example : seamSh.run (0 + 2 * 0 + 9) ⟨0, [], hz,
    List.replicate 1 hw ++ List.replicate 3 hz ++ (hw :: [])⟩
      = ⟨0, [hz], hw, [hx, hw, hz, hw]⟩ := by
  simpa using seamSh_run 0 0 ([] : List ΓH) ([] : List ΓH)

end SeamShift
end PvsNP
