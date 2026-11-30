import PvsNP.SliceFamilyH

/-!
# L73 · 乘变数原语 `mvTM`：`1^a Z 1^b ↦ 1^a Z 1^{ab}`（3 符号，有限状态）

`SliceFamilyHof.MvSpec` 缺的那台机。本文件把它**造出来**并证运行引理。

## 带形约定（`Z = some false = zz`，`1 = some true = oo`，空 = `none`）

入口：`⟨start, [], zz, 1^a ++ [zz] ++ 1^b ++ [none]⟩`（头在最左 `Z`）。
出口：`⟨accept, [], zz, 1^a ++ [zz] ++ 1^{ab} ++ 空…⟩`。

## 算法（`a` 次「数一个、抄一段」）

区段：`[最左 Z] 1^a [Z] 1^b [Z 闸] 1^P`（P = 已抄出的个数）。

* **a 段从右往左消耗**（写 `none` 当已消耗记号），出口前整流恢复成 `1`。
* 每轮：消耗一个 a 令牌 → 把 b 段整段抄到积区右端（**抄**就靠把 b 段逐格点成 `none`
  当计数器，抄完再恢复，故 b 段可反复读）。
* b 段右侧的 `Z` 闸是「b 段读空」的信标：`none` 走完就落在它上面；它同时是积区的门。
* 收尾：恢复 a 段 → 闸格改写成 `1`（并入积区）→ 把积区最后一格抹成空白（抵消闸那一格）
  → 回最左 `Z` 接受。
* `a = 0` 单独一支：把 b 段与闸全部抹成空白（积区空），回最左 `Z`。

主循环不变量（头在分隔 `Z` 上）：`⟨stLoop, 1^{a-j} ++ none^j ++ [zz], zz, 1^b ++ [zz] ++ 1^{(j-1)·b}⟩`，
`j` 个令牌消耗完、抄了 `(j-1)·b` 个（`1^b` 那一段本身就是积区前 `b` 格）。收尾前 `j = a`。

## 步数（本文件实证，非 MvSpec 里的 `κ(a+1)(b+1)²`）

`O(a·b²)` 达不到：单带抄一段到「已长到 `ab` 的积区」每格都要走一个积区长度，
故本机是 `O(a·b² + a²·b²)` 量级（`L71` 笔记 §3.2 的 `O((ab)²)` 估计一致）。
精确步数见 `mvSteps` 与 `mvTM_run_*`。

判据：零 sorry / 零 admit。
-/

namespace PvsNP
namespace SliceFamilyMv

open PvsNP.SliceFamilyH (oo zz bb run_one run_walkR run_walkL run_walkRne run_walkLne)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 0. 两个新通用件：边走边改写 -/

/-- 右行 while `X`，每格改写为 `Y`；`i + 2` 步，停在 `b`（`b ≠ X`）上。 -/
theorem run_walkRw {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)} (q q' : Q)
    (X Y : Option Bool)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject)
    (hX : M.δ q X = (q, Y, Dir.right))
    (hY : ∀ g, g ≠ X → M.δ q g = (q', g, Dir.stay)) :
    ∀ (i : ℕ) (L : List (Option Bool)) (b : Option Bool) (R : List (Option Bool)), b ≠ X →
      M.run (i + 2) ⟨q, L, X, List.replicate i X ++ b :: R⟩
        = ⟨q', List.replicate (i + 1) Y ++ L, b, R⟩ := by
  intro i
  induction i with
  | zero =>
    intro L b R hb
    have h1 : M.step ⟨q, L, X, b :: R⟩ = ⟨q, Y :: L, b, R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hX, TM.move]
    have h2 : M.step ⟨q, Y :: L, b, R⟩ = ⟨q', Y :: L, b, R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hY b hb, TM.move]
    conv_lhs =>
      rw [show (0 : ℕ) + 2 = 1 + 1 by omega, TM.run_add, run_one, run_one,
        List.replicate_zero, List.nil_append, h1, h2]
    simp
  | succ i ih =>
    intro L b R hb
    have h1 : M.step ⟨q, L, X, X :: (List.replicate i X ++ b :: R)⟩
        = ⟨q, Y :: L, X, List.replicate i X ++ b :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hX, TM.move]
    conv_lhs =>
      rw [show i + 1 + 2 = 1 + (i + 2) by omega, TM.run_add, run_one,
        List.replicate_succ, List.cons_append, h1]
    rw [ih (Y :: L) b R hb]
    simp [List.replicate_add, List.replicate_one, List.append_assoc]

/-- 左行 while `X`，每格改写为 `Y`；`i + 2` 步，停在 `b`（`b ≠ X`）上。 -/
theorem run_walkLw {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)} (q q' : Q)
    (X Y : Option Bool)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject)
    (hX : M.δ q X = (q, Y, Dir.left))
    (hY : ∀ g, g ≠ X → M.δ q g = (q', g, Dir.stay)) :
    ∀ (i : ℕ) (L' : List (Option Bool)) (b : Option Bool) (R : List (Option Bool)), b ≠ X →
      M.run (i + 2) ⟨q, List.replicate i X ++ b :: L', X, R⟩
        = ⟨q', L', b, List.replicate (i + 1) Y ++ R⟩ := by
  intro i
  induction i with
  | zero =>
    intro L' b R hb
    have h1 : M.step ⟨q, b :: L', X, R⟩ = ⟨q, L', b, Y :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hX, TM.move]
    have h2 : M.step ⟨q, L', b, Y :: R⟩ = ⟨q', L', b, Y :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hY b hb, TM.move]
    conv_lhs =>
      rw [show (0 : ℕ) + 2 = 1 + 1 by omega, TM.run_add, run_one, run_one,
        List.replicate_zero, List.nil_append, h1, h2]
    simp
  | succ i ih =>
    intro L' b R hb
    have h1 : M.step ⟨q, X :: (List.replicate i X ++ b :: L'), X, R⟩
        = ⟨q, List.replicate i X ++ b :: L', X, Y :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hX, TM.move]
    conv_lhs =>
      rw [show i + 1 + 2 = 1 + (i + 2) by omega, TM.run_add, run_one,
        List.replicate_succ, List.cons_append, h1]
    rw [ih L' b (Y :: R) hb]
    simp [List.replicate_add, List.replicate_one, List.append_assoc]

/-- `List.replicate n none` 的成员都是 `none`。 -/
theorem mem_replicate_none {n : ℕ} {g : Option Bool}
    (hg : g ∈ (List.replicate n none : List (Option Bool))) : g = none := by
  induction n with
  | zero => simp at hg
  | succ n ih =>
    rw [List.replicate_succ] at hg
    rcases List.mem_cons.mp hg with h | h
    · exact h
    · exact ih h

/-! ## 1. 机器 `mvTM`（状态表）

```
 0 起步：离开最左 Z                     (1,g,R)
 1 右行 1^a 到分隔 Z                    oo→(1,oo,R) else→(3,g,S)
 2 （闲置，不可达）
 3 进入 b 段                            (4,g,R)
 4 右行 1^b 到空白                      oo→(4,oo,R) else→(5,g,S)
 5 写闸 Z 并左一步                     (6,zz,L)
 6 左行 1^b 到分隔 Z                    oo→(6,oo,L) else→(8,g,S)   [= 到 stLoop]
 7 a=0 支：从最左 Z 右一步          (39,g,R)
 8 stLoop：左一步进 a 段                (9,g,L)
 9 stA1：左行 none（已耗记号）           none→(9,none,L) else→(10,g,S)
10 stA1b：落在 a 段首（oo）或最左 Z      oo→(11,oo,L) ; zz⇒(7,zz,S) a=0 支
11 stA2：左看一格（判「还剩≥2 个」）     oo→(12,oo,R) ; 否则⇒(26,g,S) 收尾
12 stA3：右一步回到最右 a 令牌           (13,g,R)
13 stA4：吃掉最右 a 令牌                oo→(14,none,R)  [头落分隔 Z]
14 （闲置）
15 stC1：右行 none                       none→(15,none,R) else→(16,g,S)
16 stC1b：吃 b 格                        oo→(17,none,R) ; zz⇒(24,zz,S) 读空
17 stC2：右行 1^a… 即余下 b 格+闸        oo→(17,oo,R) else→(18,g,S)
18 stC2b：跨闸                          (19,g,R)
19 stC3：右行积区 1^P 到空白             oo→(19,oo,R) else→(20,g,S)
20 stC3b：写积格 1（不动）               (21,oo,S)
21 stC4：左行积区到闸                    oo→(21,oo,L) else→(22,g,S)
22 stC4b：左一步                        (23,g,L)
23 stC5：左行到分隔 Z（逐格不限符号）    zz⇒(14,zz,S) else→(23,g,L)
24 stGate：左一步                        (25,g,L)
25 stR1：恢复 b 段 none→1               none→(25,oo,L) else→(8,g,S)
26 E0：左行恢复 a 段（none/1→1，止于最左 Z）  zz→(28,zz,S) else→(26,oo,L)
27 （闲置）
28 stE2：右一步                          (29,g,R)
29 stE3：右行 1^a 到分隔 Z               oo→(29,oo,R) else→(30,g,S)
30 stE4：右一步                          (31,g,R)
31 stE5：右行 1^b 到闸                   oo→(31,oo,R) else→(32,g,S)
32 stE6：闸格改 1                        (33,oo,R)
33 stE7：右行积区到空白                  oo→(33,oo,R) else→(34,g,S)
34 stE8：左一步                          (35,g,L)
35 stE9：抹掉最后一格                    (36,none,L)
36 stE10：左行到分隔 Z                   oo→(36,oo,L) else→(37,g,S)
37 stE11：左一步                         (38,g,L)
38 stE12：左行 1^a 到最左 Z              oo→(38,oo,L) else→(44,g,S) 接受
39 Z0：a=0 支：右一步                    (40,g,R)
40 Z1：抹 b 段（1→空）                  oo→(40,none,R) else→(41,g,S)
41 Z2：左一步                            (42,g,L)
42 Z3：左行空白到分隔 Z                  none→(42,none,L) else→(43,g,S)
43 Z4：左一步 ⇒ 接受                     (44,g,L)
44 接受 / 45 拒绝
```
-/

/-- 机器状态数（`MvSpec` 里的 `kmv`）。 -/
abbrev Kmv : ℕ := 46

/-- 乘变数机（3 符号 `Option Bool`，`Fin 46` 状态，状态数**不依赖** `a,b`）。 -/
def mvTM : TM (Fin Kmv) (Option Bool) where
  start := 0
  accept := 44
  reject := 45
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then (1, g, Dir.right)
    else if q = 1 then (if g = oo then (1, oo, Dir.right) else (3, g, Dir.stay))
    else if q = 2 then (if g = none then (2, none, Dir.right) else (14, g, Dir.stay))
    else if q = 3 then (4, g, Dir.right)
    else if q = 4 then (if g = oo then (4, oo, Dir.right) else (5, g, Dir.stay))
    else if q = 5 then (6, zz, Dir.left)
    else if q = 6 then (if g = oo then (6, oo, Dir.left) else (8, g, Dir.stay))
    else if q = 7 then (39, g, Dir.right)
    else if q = 8 then (9, g, Dir.left)
    else if q = 9 then (if g = none then (9, none, Dir.left) else (10, g, Dir.stay))
    else if q = 10 then (if g = oo then (11, oo, Dir.left) else (7, zz, Dir.stay))
    else if q = 11 then (if g = oo then (12, oo, Dir.right) else (26, g, Dir.stay))
    else if q = 12 then (if g = oo then (2, none, Dir.right) else (26, g, Dir.stay))
    else if q = 13 then (13, g, Dir.stay)
    else if q = 14 then (15, g, Dir.right)
    else if q = 15 then (if g = none then (15, none, Dir.right) else (16, g, Dir.stay))
    else if q = 16 then (if g = oo then (17, none, Dir.right) else (24, zz, Dir.stay))
    else if q = 17 then (if g = oo then (17, oo, Dir.right) else (18, g, Dir.stay))
    else if q = 18 then (19, g, Dir.right)
    else if q = 19 then (if g = oo then (19, oo, Dir.right) else (20, g, Dir.stay))
    else if q = 20 then (21, oo, Dir.stay)
    else if q = 21 then (if g = oo then (21, oo, Dir.left) else (22, g, Dir.stay))
    else if q = 22 then (23, g, Dir.left)
    else if q = 23 then (if g = zz then (14, zz, Dir.stay) else (23, g, Dir.left))
    else if q = 24 then (25, g, Dir.left)
    else if q = 25 then (if g = none then (25, oo, Dir.left) else (8, g, Dir.stay))
    else if q = 26 then (27, g, Dir.right)
    else if q = 27 then (if g = zz then (28, zz, Dir.stay) else (27, oo, Dir.right))
    else if q = 28 then (29, g, Dir.right)
    else if q = 29 then (if g = oo then (29, oo, Dir.right) else (30, g, Dir.stay))
    else if q = 30 then (31, oo, Dir.right)
    else if q = 31 then (if g = oo then (31, oo, Dir.right) else (32, g, Dir.stay))
    else if q = 32 then (33, g, Dir.left)
    else if q = 33 then (34, none, Dir.left)
    else if q = 34 then (if g = oo then (34, oo, Dir.left) else (35, g, Dir.stay))
    else if q = 35 then (36, g, Dir.left)
    else if q = 36 then (if g = oo then (36, oo, Dir.left) else (44, g, Dir.stay))
    else if q = 37 then (37, g, Dir.stay)
    else if q = 38 then (38, g, Dir.stay)
    else if q = 39 then (40, g, Dir.right)
    else if q = 40 then (if g = oo then (40, none, Dir.right) else (41, none, Dir.stay))
    else if q = 41 then (42, g, Dir.left)
    else if q = 42 then (if g = none then (42, none, Dir.left) else (43, g, Dir.stay))
    else if q = 43 then (44, g, Dir.left)
    else (q, g, Dir.stay)

/-- 接受态停止（`step` 在停机态不动）。 -/
theorem mvTM_halted_accept (L : List (Option Bool)) (a : Option Bool) (R : List (Option Bool)) :
    mvTM.step ⟨(44 : Fin Kmv), L, a, R⟩ = ⟨44, L, a, R⟩ := by
  simp [TM.step, TM.halted, mvTM]

theorem mvTM_δ0 (g : Option Bool) : mvTM.δ 0 g = (1, g, Dir.right) := by simp [mvTM]

theorem mvTM_δ1_oo : mvTM.δ 1 oo = (1, oo, Dir.right) := by simp [mvTM]

theorem mvTM_δ1_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 1 g = (3, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ2_none : mvTM.δ 2 none = (2, none, Dir.right) := by simp [mvTM]

theorem mvTM_δ2_ne {g : Option Bool} (hg : g ≠ none) : mvTM.δ 2 g = (14, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ3 (g : Option Bool) : mvTM.δ 3 g = (4, g, Dir.right) := by simp [mvTM]

theorem mvTM_δ4_oo : mvTM.δ 4 oo = (4, oo, Dir.right) := by simp [mvTM]

theorem mvTM_δ4_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 4 g = (5, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ5 (g : Option Bool) : mvTM.δ 5 g = (6, zz, Dir.left) := by simp [mvTM]

theorem mvTM_δ6_oo : mvTM.δ 6 oo = (6, oo, Dir.left) := by simp [mvTM]

theorem mvTM_δ6_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 6 g = (8, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ7 (g : Option Bool) : mvTM.δ 7 g = (39, g, Dir.right) := by simp [mvTM]

theorem mvTM_δ8 (g : Option Bool) : mvTM.δ 8 g = (9, g, Dir.left) := by simp [mvTM]

theorem mvTM_δ9_none : mvTM.δ 9 none = (9, none, Dir.left) := by simp [mvTM]

theorem mvTM_δ9_ne {g : Option Bool} (hg : g ≠ none) : mvTM.δ 9 g = (10, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ10_oo : mvTM.δ 10 oo = (11, oo, Dir.left) := by simp [mvTM]

theorem mvTM_δ10_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 10 g = (7, zz, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ11_oo : mvTM.δ 11 oo = (12, oo, Dir.right) := by simp [mvTM]

theorem mvTM_δ11_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 11 g = (26, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ12_oo : mvTM.δ 12 oo = (2, none, Dir.right) := by simp [mvTM]

theorem mvTM_δ12_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 12 g = (26, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ13 (g : Option Bool) : mvTM.δ 13 g = (13, g, Dir.stay) := by simp [mvTM]

theorem mvTM_δ14 (g : Option Bool) : mvTM.δ 14 g = (15, g, Dir.right) := by simp [mvTM]

theorem mvTM_δ15_none : mvTM.δ 15 none = (15, none, Dir.right) := by simp [mvTM]

theorem mvTM_δ15_ne {g : Option Bool} (hg : g ≠ none) : mvTM.δ 15 g = (16, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ16_oo : mvTM.δ 16 oo = (17, none, Dir.right) := by simp [mvTM]

theorem mvTM_δ16_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 16 g = (24, zz, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ17_oo : mvTM.δ 17 oo = (17, oo, Dir.right) := by simp [mvTM]

theorem mvTM_δ17_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 17 g = (18, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ18 (g : Option Bool) : mvTM.δ 18 g = (19, g, Dir.right) := by simp [mvTM]

theorem mvTM_δ19_oo : mvTM.δ 19 oo = (19, oo, Dir.right) := by simp [mvTM]

theorem mvTM_δ19_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 19 g = (20, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ20 (g : Option Bool) : mvTM.δ 20 g = (21, oo, Dir.stay) := by simp [mvTM]

theorem mvTM_δ21_oo : mvTM.δ 21 oo = (21, oo, Dir.left) := by simp [mvTM]

theorem mvTM_δ21_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 21 g = (22, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ22 (g : Option Bool) : mvTM.δ 22 g = (23, g, Dir.left) := by simp [mvTM]

theorem mvTM_δ23_zz : mvTM.δ 23 zz = (14, zz, Dir.stay) := by simp [mvTM]

theorem mvTM_δ23_ne {g : Option Bool} (hg : g ≠ zz) : mvTM.δ 23 g = (23, g, Dir.left) := by simp [mvTM, hg]

theorem mvTM_δ24 (g : Option Bool) : mvTM.δ 24 g = (25, g, Dir.left) := by simp [mvTM]

theorem mvTM_δ25_none : mvTM.δ 25 none = (25, oo, Dir.left) := by simp [mvTM]

theorem mvTM_δ25_ne {g : Option Bool} (hg : g ≠ none) : mvTM.δ 25 g = (8, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ26 (g : Option Bool) : mvTM.δ 26 g = (27, g, Dir.right) := by simp [mvTM]

theorem mvTM_δ27_zz : mvTM.δ 27 zz = (28, zz, Dir.stay) := by simp [mvTM]

theorem mvTM_δ27_ne {g : Option Bool} (hg : g ≠ zz) : mvTM.δ 27 g = (27, oo, Dir.right) := by simp [mvTM, hg]

theorem mvTM_δ28 (g : Option Bool) : mvTM.δ 28 g = (29, g, Dir.right) := by simp [mvTM]

theorem mvTM_δ29_oo : mvTM.δ 29 oo = (29, oo, Dir.right) := by simp [mvTM]

theorem mvTM_δ29_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 29 g = (30, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ30 (g : Option Bool) : mvTM.δ 30 g = (31, oo, Dir.right) := by simp [mvTM]

theorem mvTM_δ31_oo : mvTM.δ 31 oo = (31, oo, Dir.right) := by simp [mvTM]

theorem mvTM_δ31_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 31 g = (32, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ32 (g : Option Bool) : mvTM.δ 32 g = (33, g, Dir.left) := by simp [mvTM]

theorem mvTM_δ33 (g : Option Bool) : mvTM.δ 33 g = (34, none, Dir.left) := by simp [mvTM]

theorem mvTM_δ34_oo : mvTM.δ 34 oo = (34, oo, Dir.left) := by simp [mvTM]

theorem mvTM_δ34_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 34 g = (35, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ35 (g : Option Bool) : mvTM.δ 35 g = (36, g, Dir.left) := by simp [mvTM]

theorem mvTM_δ36_oo : mvTM.δ 36 oo = (36, oo, Dir.left) := by simp [mvTM]

theorem mvTM_δ36_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 36 g = (44, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ37 (g : Option Bool) : mvTM.δ 37 g = (37, g, Dir.stay) := by simp [mvTM]

theorem mvTM_δ38 (g : Option Bool) : mvTM.δ 38 g = (38, g, Dir.stay) := by simp [mvTM]

theorem mvTM_δ39 (g : Option Bool) : mvTM.δ 39 g = (40, g, Dir.right) := by simp [mvTM]

theorem mvTM_δ40_oo : mvTM.δ 40 oo = (40, none, Dir.right) := by simp [mvTM]

theorem mvTM_δ40_ne {g : Option Bool} (hg : g ≠ oo) : mvTM.δ 40 g = (41, none, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ41 (g : Option Bool) : mvTM.δ 41 g = (42, g, Dir.left) := by simp [mvTM]

theorem mvTM_δ42_none : mvTM.δ 42 none = (42, none, Dir.left) := by simp [mvTM]

theorem mvTM_δ42_ne {g : Option Bool} (hg : g ≠ none) : mvTM.δ 42 g = (43, g, Dir.stay) := by simp [mvTM, hg]

theorem mvTM_δ43 (g : Option Bool) : mvTM.δ 43 g = (44, g, Dir.left) := by simp [mvTM]

/-! ## 2. 单项小步与小段（prologue 用） -/

/-- `List.replicate (n+1) x ++ S = x :: (List.replicate n x ++ S)`（`1 ≤ n` 形态）。 -/
theorem rep_succ_cons {n : ℕ} (hn : 1 ≤ n) (x : Option Bool) (S : List (Option Bool)) :
    List.replicate n x ++ S = x :: (List.replicate (n - 1) x ++ S) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp [List.replicate_succ]

/-- `state 1` 右行扫 `1^a`：`j + 2` 步，落在分隔 `Z` 上进 `state 3`。 -/
theorem mv_w1 (j : ℕ) (L R : List (Option Bool)) :
    mvTM.run (j + 2) ⟨(1 : Fin Kmv), L, oo, List.replicate j oo ++ zz :: R⟩
      = ⟨(3 : Fin Kmv), List.replicate (j + 1) oo ++ L, zz, R⟩ :=
  run_walkR (M := mvTM) (1 : Fin Kmv) (3 : Fin Kmv) oo
    (by decide) (by decide) mvTM_δ1_oo (fun g hg => mvTM_δ1_ne hg) j L zz R (by decide)

/-- `state 3`（头在分隔 `Z`）：右一步进 b 段。 -/
theorem mv_s3 (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(3 : Fin Kmv), L, zz, h :: t⟩ = ⟨(4 : Fin Kmv), zz :: L, h, t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 4` 右行扫 `1^j` 到空白，进 `state 5`（写闸前）。 -/
theorem mv_w3 (j : ℕ) (L : List (Option Bool)) :
    mvTM.run (j + 2) ⟨(4 : Fin Kmv), L, oo, List.replicate j oo ++ [none]⟩
      = ⟨(5 : Fin Kmv), List.replicate (j + 1) oo ++ L, none, []⟩ :=
  run_walkR (M := mvTM) (4 : Fin Kmv) (5 : Fin Kmv) oo
    (by decide) (by decide) mvTM_δ4_oo (fun g hg => mvTM_δ4_ne hg) j L none [] (by decide)

/-- `state 4`（`b = 0`）：头已在空白上，一步进 `state 5`。 -/
theorem mv_w3_zero (L : List (Option Bool)) :
    mvTM.run 1 ⟨(4 : Fin Kmv), L, none, []⟩ = ⟨(5 : Fin Kmv), L, none, []⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ4_ne (by decide : (none : Option Bool) ≠ oo), mvTM, TM.move]

/-- `state 5`：在空白格写闸 `Z`，左一步（落到 b 段末格或分隔 `Z`）。 -/
theorem mv_s5 (h : Option Bool) (L' : List (Option Bool)) :
    mvTM.run 1 ⟨(5 : Fin Kmv), h :: L', none, []⟩ = ⟨(6 : Fin Kmv), L', h, [zz]⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 6` 左行扫 `1^j` 到分隔 `Z`，进 `state 8`（stLoop）。 -/
theorem mv_w6 (j : ℕ) (L' : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run (j + 2) ⟨(6 : Fin Kmv), List.replicate j oo ++ zz :: L', oo, R⟩
      = ⟨(8 : Fin Kmv), L', zz, List.replicate (j + 1) oo ++ R⟩ :=
  run_walkL (M := mvTM) (6 : Fin Kmv) (8 : Fin Kmv) oo
    (by decide) (by decide) mvTM_δ6_oo (fun g hg => mvTM_δ6_ne hg) j L' zz R (by decide)

/-- `state 6`（`b = 0`）：头已在分隔 `Z` 上，一步进 `state 8`。 -/
theorem mv_s6z (L R : List (Option Bool)) :
    mvTM.run 1 ⟨(6 : Fin Kmv), L, zz, R⟩ = ⟨(8 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- **序章**：`start ⟶ LOOP(0)`（头落分隔 `Z`、`state 8`），`a + 2b + 6` 步（`a ≥ 1`）。 -/
theorem mv_prologue (a b : ℕ) (ha : 1 ≤ a) :
    mvTM.run (a + 2 * b + 6)
      ⟨(0 : Fin Kmv), [], zz, List.replicate a oo ++ zz :: (List.replicate b oo ++ [none])⟩
    = ⟨(8 : Fin Kmv), List.replicate a oo ++ [zz], zz, List.replicate b oo ++ [zz]⟩ := by
  rcases b with _ | b'
  · -- b = 0
    have hs0 : mvTM.run 1 ⟨(0 : Fin Kmv), [], zz,
        List.replicate a oo ++ zz :: [none]⟩
        = ⟨(1 : Fin Kmv), [zz], oo, List.replicate (a - 1) oo ++ zz :: [none]⟩ := by
      rw [run_one, rep_succ_cons ha oo (zz :: [none])]
      simp [TM.step, TM.halted, mvTM, TM.move]
    have hs1 : mvTM.run (a + 1) ⟨(1 : Fin Kmv), [zz], oo,
        List.replicate (a - 1) oo ++ zz :: [none]⟩
        = ⟨(3 : Fin Kmv), List.replicate a oo ++ [zz], zz, [none]⟩ := by
      have h := mv_w1 (a - 1) [zz] [none]
      rw [show a + 1 = (a - 1) + 2 by omega, h, show a - 1 + 1 = a by omega]
    have hs3 : mvTM.run 1 ⟨(3 : Fin Kmv), List.replicate a oo ++ [zz], zz, [none]⟩
        = ⟨(4 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), none, []⟩ :=
      mv_s3 (List.replicate a oo ++ [zz]) none []
    have hs4 : mvTM.run 1 ⟨(4 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), none, []⟩
        = ⟨(5 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), none, []⟩ :=
      mv_w3_zero (zz :: (List.replicate a oo ++ [zz]))
    have hs5 : mvTM.run 1 ⟨(5 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), none, []⟩
        = ⟨(6 : Fin Kmv), List.replicate a oo ++ [zz], zz, [zz]⟩ :=
      mv_s5 zz (List.replicate a oo ++ [zz])
    have hs6 : mvTM.run 1 ⟨(6 : Fin Kmv), List.replicate a oo ++ [zz], zz, [zz]⟩
        = ⟨(8 : Fin Kmv), List.replicate a oo ++ [zz], zz, [zz]⟩ :=
      mv_s6z (List.replicate a oo ++ [zz]) [zz]
    rw [show a + 2 * 0 + 6 = 1 + ((a + 1) + (1 + (1 + (1 + 1)))) by omega,
      List.replicate_zero, List.nil_append,
      TM.run_add, hs0, TM.run_add, hs1, TM.run_add, hs3,
      TM.run_add, hs4, TM.run_add, hs5, hs6]
    simp
  · -- b = b' + 1
    have hs0 : mvTM.run 1 ⟨(0 : Fin Kmv), [], zz,
        List.replicate a oo ++ zz :: (List.replicate (b' + 1) oo ++ [none])⟩
        = ⟨(1 : Fin Kmv), [zz], oo,
            List.replicate (a - 1) oo ++ zz :: (List.replicate (b' + 1) oo ++ [none])⟩ := by
      rw [run_one, rep_succ_cons ha oo (zz :: (List.replicate (b' + 1) oo ++ [none]))]
      simp [TM.step, TM.halted, mvTM, TM.move]
    have hs1 : mvTM.run (a + 1) ⟨(1 : Fin Kmv), [zz], oo,
        List.replicate (a - 1) oo ++ zz :: (List.replicate (b' + 1) oo ++ [none])⟩
        = ⟨(3 : Fin Kmv), List.replicate a oo ++ [zz], zz,
            List.replicate (b' + 1) oo ++ [none]⟩ := by
      have h := mv_w1 (a - 1) [zz] (List.replicate (b' + 1) oo ++ [none])
      rw [show a + 1 = (a - 1) + 2 by omega, h, show a - 1 + 1 = a by omega]
    have hs3 : mvTM.run 1 ⟨(3 : Fin Kmv), List.replicate a oo ++ [zz], zz,
        List.replicate (b' + 1) oo ++ [none]⟩
        = ⟨(4 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), oo,
            List.replicate b' oo ++ [none]⟩ := by
      rw [rep_succ_cons (by omega : 1 ≤ b' + 1) oo [none]]
      exact mv_s3 (List.replicate a oo ++ [zz]) oo (List.replicate b' oo ++ [none])
    have hs4 : mvTM.run (b' + 2) ⟨(4 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), oo,
        List.replicate b' oo ++ [none]⟩
        = ⟨(5 : Fin Kmv),
            List.replicate (b' + 1) oo ++ zz :: (List.replicate a oo ++ [zz]), none, []⟩ :=
      mv_w3 b' (zz :: (List.replicate a oo ++ [zz]))
    have hs5 : mvTM.run 1 ⟨(5 : Fin Kmv),
        List.replicate (b' + 1) oo ++ zz :: (List.replicate a oo ++ [zz]), none, []⟩
        = ⟨(6 : Fin Kmv), List.replicate b' oo ++ zz :: (List.replicate a oo ++ [zz]), oo, [zz]⟩ := by
      rw [rep_succ_cons (by omega : 1 ≤ b' + 1) oo (zz :: (List.replicate a oo ++ [zz]))]
      exact mv_s5 oo (List.replicate b' oo ++ zz :: (List.replicate a oo ++ [zz]))
    have hs6 : mvTM.run (b' + 2) ⟨(6 : Fin Kmv),
        List.replicate b' oo ++ zz :: (List.replicate a oo ++ [zz]), oo, [zz]⟩
        = ⟨(8 : Fin Kmv), List.replicate a oo ++ [zz], zz,
            List.replicate (b' + 1) oo ++ [zz]⟩ :=
      mv_w6 b' (List.replicate a oo ++ [zz]) [zz]
    rw [show a + 2 * (b' + 1) + 6
        = 1 + ((a + 1) + (1 + ((b' + 2) + (1 + (b' + 2))))) by omega,
      TM.run_add, hs0, TM.run_add, hs1, TM.run_add, hs3,
      TM.run_add, hs4, TM.run_add, hs5, hs6]

end SliceFamilyMv
end PvsNP
