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

/-- `a` 前插与「全 `a` 块」交换：`a :: (a^n ++ X) = a^n ++ a :: X`。 -/
theorem cons_replicate_append (n : ℕ) (a : Option Bool) (X : List (Option Bool)) :
    a :: (List.replicate n a ++ X) = List.replicate n a ++ a :: X := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, ih]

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

/-! ## 3. 抄段（copy phase）：`state 14 → 8`，把已耗 `i` 格、余 `n` 格的 b 段各抄一份进积区

约定：`i` = 已抄进的 b 段格数（左端已写成 `none`），`n` = 头右侧还没抄的 `1` 格数，
`P` = 积区已有格数。每轮：吃一格（写 `none`）→ 把余下的 `1` 段数一遍 → 走过闸 →
在积区右端写一格 `1` → 左行回分隔 `Z`。
-/

/-- `state 8`（头在分隔 `Z`）：左一步进 `state 9`。 -/
theorem mv_s8 (h : Option Bool) (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(8 : Fin Kmv), h :: L, zz, R⟩ = ⟨(9 : Fin Kmv), L, h, zz :: R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 9`（`j = 0`：头直接在 `1` 令牌上）：一步进 `state 10`。 -/
theorem mv_s9o (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(9 : Fin Kmv), L, oo, R⟩ = ⟨(10 : Fin Kmv), L, oo, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ9_ne (by decide : (oo : Option Bool) ≠ none), mvTM, TM.move]

/-- `state 9` 左行扫已耗标记 `none`（`j ≥ 1` 个）到最近 `1` 令牌：`j + 1` 步。 -/
theorem mv_w9 (j : ℕ) (hj : 1 ≤ j) (L' R : List (Option Bool)) :
    mvTM.run (j + 1) ⟨(9 : Fin Kmv), List.replicate (j - 1) none ++ oo :: L', none, R⟩
      = ⟨(10 : Fin Kmv), L', oo, List.replicate j none ++ R⟩ := by
  have h := run_walkL (M := mvTM) (9 : Fin Kmv) (10 : Fin Kmv) none
    (by decide) (by decide) mvTM_δ9_none (fun g hg => mvTM_δ9_ne hg) (j - 1) L' oo R (by decide)
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h
  exact h

/-- `state 10`：左一步（走到左邻格），进 `state 11`。 -/
theorem mv_s10 (h : Option Bool) (L' : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(10 : Fin Kmv), h :: L', oo, R⟩ = ⟨(11 : Fin Kmv), L', h, oo :: R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 11`（左邻还是 `1`）：右一步回到最右令牌，进 `state 12`。 -/
theorem mv_s11 (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(11 : Fin Kmv), L, oo, h :: t⟩ = ⟨(12 : Fin Kmv), oo :: L, h, t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 11`（左邻是闸 `Z`：a 令牌已用尽）：一步进收尾入口 `state 26`。 -/
theorem mv_s11z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(11 : Fin Kmv), L, zz, R⟩ = ⟨(26 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 12`：吃掉这个 `1` 令牌（写 `none`，右一步）。 -/
theorem mv_s12 (L : List (Option Bool)) (h' : Option Bool) (t' : List (Option Bool)) :
    mvTM.run 1 ⟨(12 : Fin Kmv), L, oo, h' :: t'⟩ = ⟨(2 : Fin Kmv), none :: L, h', t'⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 2`（`j = 0`：头已在分隔 `Z` 上）：一步进 `state 14`。 -/
theorem mv_s2z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(2 : Fin Kmv), L, zz, R⟩ = ⟨(14 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 2` 右行扫已耗标记 `none`（`j ≥ 1` 个）到分隔 `Z`：`j + 1` 步。 -/
theorem mv_w2 (j : ℕ) (hj : 1 ≤ j) (L R : List (Option Bool)) :
    mvTM.run (j + 1) ⟨(2 : Fin Kmv), L, none, List.replicate (j - 1) none ++ zz :: R⟩
      = ⟨(14 : Fin Kmv), List.replicate j none ++ L, zz, R⟩ := by
  have h := run_walkR (M := mvTM) (2 : Fin Kmv) (14 : Fin Kmv) none
    (by decide) (by decide) mvTM_δ2_none (fun g hg => mvTM_δ2_ne hg) (j - 1) L zz R (by decide)
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h
  exact h

/-- `state 14`（头在分隔 `Z`）：右一步进 `state 15`。 -/
theorem mv_s14 (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(14 : Fin Kmv), L, zz, h :: t⟩ = ⟨(15 : Fin Kmv), zz :: L, h, t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 15`（无已耗标记，头直接在 `1` 上）：一步进 `state 16`。 -/
theorem mv_s15o (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(15 : Fin Kmv), L, oo, h :: t⟩ = ⟨(16 : Fin Kmv), L, oo, h :: t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 15` 右行扫已耗标记 `none`（`i` 个）到 `1`：`i + 2` 步。 -/
theorem mv_w15 (i : ℕ) (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(15 : Fin Kmv), L, none, List.replicate i none ++ oo :: R⟩
      = ⟨(16 : Fin Kmv), List.replicate (i + 1) none ++ L, oo, R⟩ :=
  run_walkR (M := mvTM) (15 : Fin Kmv) (16 : Fin Kmv) none
    (by decide) (by decide) mvTM_δ15_none (fun g hg => mvTM_δ15_ne hg) i L oo R (by decide)

/-- `state 16`：吃一格 b 段（写 `none`，右一步）进 `state 17`。 -/
theorem mv_s16 (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(16 : Fin Kmv), L, oo, h :: t⟩ = ⟨(17 : Fin Kmv), none :: L, h, t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 17` 右行扫余下 `1`（`i` 个）到闸 `Z`：`i + 2` 步。 -/
theorem mv_w17 (i : ℕ) (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(17 : Fin Kmv), L, oo, List.replicate i oo ++ zz :: R⟩
      = ⟨(18 : Fin Kmv), List.replicate (i + 1) oo ++ L, zz, R⟩ :=
  run_walkR (M := mvTM) (17 : Fin Kmv) (18 : Fin Kmv) oo
    (by decide) (by decide) mvTM_δ17_oo (fun g hg => mvTM_δ17_ne hg) i L zz R (by decide)

/-- `state 17`（余下 `1` 已为 `0`，头已在闸 `Z` 上）：一步进 `state 18`。 -/
theorem mv_s17z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(17 : Fin Kmv), L, zz, R⟩ = ⟨(18 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ17_ne (by decide : (zz : Option Bool) ≠ oo), mvTM, TM.move]

/-- `state 18`（跨闸）：右一步进 `state 19`。 -/
theorem mv_s18 (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(18 : Fin Kmv), L, zz, h :: t⟩ = ⟨(19 : Fin Kmv), zz :: L, h, t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 18`（`P = 0`：右带为空）：右一步进 `state 19`（头落空白 `none`）。 -/
theorem mv_s18z (L : List (Option Bool)) :
    mvTM.run 1 ⟨(18 : Fin Kmv), L, zz, []⟩ = ⟨(19 : Fin Kmv), zz :: L, none, []⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 19`（`P ≥ 1` 格积区）：右行到空白、写一格 `1`，`P + 2` 步进 `state 21`。 -/
theorem mv_p19 (P : ℕ) (hP : 1 ≤ P) (L : List (Option Bool)) :
    mvTM.run (P + 2) ⟨(19 : Fin Kmv), L, oo, List.replicate (P - 1) oo ++ [none]⟩
      = ⟨(21 : Fin Kmv), List.replicate P oo ++ L, oo, []⟩ := by
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  have h1 : mvTM.run (P' + 2) ⟨(19 : Fin Kmv), L, oo, List.replicate P' oo ++ [none]⟩
      = ⟨(20 : Fin Kmv), List.replicate (P' + 1) oo ++ L, none, []⟩ := by
    have h := run_walkR (M := mvTM) (19 : Fin Kmv) (20 : Fin Kmv) oo
      (by decide) (by decide) mvTM_δ19_oo (fun g hg => mvTM_δ19_ne hg) P' L none [] (by decide)
    simpa using h
  have h2 : mvTM.run 1 ⟨(20 : Fin Kmv), List.replicate (P' + 1) oo ++ L, none, []⟩
      = ⟨(21 : Fin Kmv), List.replicate (P' + 1) oo ++ L, oo, []⟩ := by
    rw [run_one]
    simp [TM.step, TM.halted, mvTM, TM.move]
  have hgoal : List.replicate (P' + 1 - 1) oo = List.replicate P' oo := by
    rw [show P' + 1 - 1 = P' by omega]
  rw [show P' + 1 + 2 = (P' + 2) + 1 by omega, hgoal, TM.run_add, h1, h2]

/-- `state 19`（`P = 0`）：两步（直落空白并写一格 `1`）进 `state 21`。 -/
theorem mv_p19z (L : List (Option Bool)) :
    mvTM.run 2 ⟨(19 : Fin Kmv), L, none, []⟩ = ⟨(21 : Fin Kmv), L, oo, []⟩ := by
  have h1 : mvTM.run 1 ⟨(19 : Fin Kmv), L, none, []⟩ = ⟨(20 : Fin Kmv), L, none, []⟩ := by
    rw [run_one]
    simp [TM.step, TM.halted, mvTM_δ19_ne (by decide : (none : Option Bool) ≠ oo), mvTM, TM.move]
  have h2 : mvTM.run 1 ⟨(20 : Fin Kmv), L, none, []⟩ = ⟨(21 : Fin Kmv), L, oo, []⟩ := by
    rw [run_one]
    simp [TM.step, TM.halted, mvTM, TM.move]
  rw [show 2 = 1 + 1 by norm_num, TM.run_add, h1, h2]

/-- `state 19` 右行走到积区尽头（列表到头、空白隐含）：`C + 1` 步，头落空白。 -/
theorem mv_w19 (C : ℕ) (L : List (Option Bool)) :
    mvTM.run (C + 1) ⟨(19 : Fin Kmv), L, oo, List.replicate C oo⟩
      = ⟨(19 : Fin Kmv), List.replicate (C + 1) oo ++ L, none, []⟩ := by
  induction C generalizing L with
  | zero =>
    have h1 : mvTM.run 1 ⟨(19 : Fin Kmv), L, oo, ([] : List (Option Bool))⟩
        = ⟨(19 : Fin Kmv), oo :: L, none, []⟩ := by
      rw [run_one]
      simp [TM.step, TM.halted, mvTM, TM.move]
    rw [List.replicate_zero, show 0 + 1 = 1 by omega, h1]
    simp [List.replicate_one]
  | succ n ih =>
    have h1 : mvTM.run 1 ⟨(19 : Fin Kmv), L, oo, List.replicate (n + 1) oo⟩
        = ⟨(19 : Fin Kmv), oo :: L, oo, List.replicate n oo⟩ := by
      rw [run_one]
      simp [TM.step, TM.halted, mvTM, TM.move, List.replicate_succ]
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, TM.run_add, h1, ih (oo :: L)]
    simp [List.replicate_add, List.replicate_one, List.append_assoc,
      Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

/-- `state 21` 左行扫积区 `1`（`i` 个）到闸 `Z`：`i + 2` 步进 `state 22`。 -/
theorem mv_w21 (i : ℕ) (L' : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(21 : Fin Kmv), List.replicate i oo ++ zz :: L', oo, R⟩
      = ⟨(22 : Fin Kmv), L', zz, List.replicate (i + 1) oo ++ R⟩ :=
  run_walkL (M := mvTM) (21 : Fin Kmv) (22 : Fin Kmv) oo
    (by decide) (by decide) mvTM_δ21_oo (fun g hg => mvTM_δ21_ne hg) i L' zz R (by decide)

/-- `state 22`：左一步（跨过闸）进 `state 23`。 -/
theorem mv_s22 (h : Option Bool) (L' : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(22 : Fin Kmv), h :: L', zz, R⟩ = ⟨(23 : Fin Kmv), L', h, zz :: R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 23` 左行（逐格，不限符号）到分隔 `Z`：`pre.length + 2` 步进 `state 14`。 -/
theorem mv_w23 (pre : List (Option Bool)) (hpre : ∀ g ∈ pre, g ≠ zz)
    (L' R : List (Option Bool)) (h : Option Bool) (hh : h ≠ zz) :
    mvTM.run (pre.length + 2) ⟨(23 : Fin Kmv), pre ++ zz :: L', h, R⟩
      = ⟨(14 : Fin Kmv), L', zz, pre.reverse ++ h :: R⟩ :=
  run_walkLne (M := mvTM) (23 : Fin Kmv) (14 : Fin Kmv) zz
    (by decide) (by decide) (fun g hg => mvTM_δ23_ne hg) mvTM_δ23_zz pre L' h R hh hpre

/-- `state 24`（b 段已全耗）：左一步进 `state 25`。 -/
theorem mv_s24 (h : Option Bool) (L' : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(24 : Fin Kmv), h :: L', zz, R⟩ = ⟨(25 : Fin Kmv), L', h, zz :: R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 25` 左行把已耗标记 `none`（`i` 个）还原成 `1`，到分隔 `Z` 进 `state 8`：`i + 2` 步。 -/
theorem mv_w25 (i : ℕ) (L' : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(25 : Fin Kmv), List.replicate i none ++ zz :: L', none, R⟩
      = ⟨(8 : Fin Kmv), L', zz, List.replicate (i + 1) oo ++ R⟩ :=
  run_walkLw (M := mvTM) (25 : Fin Kmv) (8 : Fin Kmv) none oo
    (by decide) (by decide) mvTM_δ25_none (fun g hg => mvTM_δ25_ne hg) i L' zz R (by decide)

/-- `state 25`（`i = 0`：头已在分隔 `Z` 上）：一步进 `state 8`。 -/
theorem mv_s25z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(25 : Fin Kmv), L, zz, R⟩ = ⟨(8 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ25_ne (by decide : (zz : Option Bool) ≠ none), mvTM, TM.move]

/-! ### 抄段主循环的步数函数 -/

/-- 抄段循环步数：`i` 已耗、`n` 待耗、`P` 已有积格数。 -/
def copyLoop : ℕ → ℕ → ℕ → ℕ
  | i, 0, P => 2 * i + 5
  | i, n + 1, P => (2 * i + 2 * n + 2 * P + 12) + copyLoop (i + 1) n (P + 1)

/-- 整段抄写步数：b 段 `b` 格抄进已有 `P` 格的积区。 -/
def copyCost : ℕ → ℕ → ℕ
  | 0, _ => 5
  | b + 1, P => (2 * b + 2 * P + 12) + copyLoop 1 b (P + 1)

/-! ### 第一轮（还没耗过任何 b 格） -/

/-- 抄段第 1 轮（`i = 0`）：吃第 1 格 b 段并抄一份，`2n + 2P + 12` 步。 -/
theorem mv_iter_zero (P n : ℕ) (L : List (Option Bool)) :
    mvTM.run (2 * n + 2 * P + 12)
      ⟨(14 : Fin Kmv), L, zz, oo :: List.replicate n oo ++ zz :: List.replicate P oo⟩
      = ⟨(14 : Fin Kmv), L, zz,
          none :: List.replicate n oo ++ zz :: List.replicate (P + 1) oo⟩ := by
  rcases n with _ | n'
  · rcases P with _ | P'
    · -- n = 0, P = 0
      have e1 : mvTM.run 1 ⟨(14 : Fin Kmv), L, zz, oo :: zz :: []⟩
          = ⟨(15 : Fin Kmv), zz :: L, oo, zz :: []⟩ := mv_s14 L oo (zz :: [])
      have e2 : mvTM.run 1 ⟨(15 : Fin Kmv), zz :: L, oo, zz :: []⟩
          = ⟨(16 : Fin Kmv), zz :: L, oo, zz :: []⟩ := mv_s15o (zz :: L) zz []
      have e3 : mvTM.run 1 ⟨(16 : Fin Kmv), zz :: L, oo, zz :: []⟩
          = ⟨(17 : Fin Kmv), none :: zz :: L, zz, []⟩ := mv_s16 (zz :: L) zz []
      have e4 : mvTM.run 1 ⟨(17 : Fin Kmv), none :: zz :: L, zz, []⟩
          = ⟨(18 : Fin Kmv), none :: zz :: L, zz, []⟩ := mv_s17z (none :: zz :: L) []
      have e5 : mvTM.run 1 ⟨(18 : Fin Kmv), none :: zz :: L, zz, []⟩
          = ⟨(19 : Fin Kmv), zz :: none :: zz :: L, none, []⟩ := mv_s18z (none :: zz :: L)
      have e6 : mvTM.run 2 ⟨(19 : Fin Kmv), zz :: none :: zz :: L, none, []⟩
          = ⟨(21 : Fin Kmv), zz :: none :: zz :: L, oo, []⟩ := mv_p19z (zz :: none :: zz :: L)
      have e7 : mvTM.run 2 ⟨(21 : Fin Kmv), zz :: none :: zz :: L, oo, []⟩
          = ⟨(22 : Fin Kmv), none :: zz :: L, zz, [oo]⟩ := by
        have h := mv_w21 0 (none :: zz :: L) []
        simpa using h
      have e8 : mvTM.run 1 ⟨(22 : Fin Kmv), none :: zz :: L, zz, [oo]⟩
          = ⟨(23 : Fin Kmv), zz :: L, none, zz :: [oo]⟩ := mv_s22 none (zz :: L) [oo]
      have e9 : mvTM.run 2 ⟨(23 : Fin Kmv), zz :: L, none, zz :: [oo]⟩
          = ⟨(14 : Fin Kmv), L, zz, none :: zz :: [oo]⟩ := by
        have h := mv_w23 [] (by simp) L (zz :: [oo]) none (by decide)
        simpa using h
      simp only [List.replicate_zero, List.replicate_succ, List.replicate_one, List.cons_append,
        List.nil_append]
      rw [show 2 * 0 + 2 * 0 + 12
          = 1 + (1 + (1 + (1 + (1 + (2 + (2 + (1 + 2))))))) by omega,
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4,
        TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, TM.run_add, e8, e9]
    · -- n = 0, P = P'+1
      have e1 : mvTM.run 1 ⟨(14 : Fin Kmv), L, zz, oo :: zz :: List.replicate (P' + 1) oo⟩
          = ⟨(15 : Fin Kmv), zz :: L, oo, zz :: List.replicate (P' + 1) oo⟩ :=
        mv_s14 L oo (zz :: List.replicate (P' + 1) oo)
      have e2 : mvTM.run 1 ⟨(15 : Fin Kmv), zz :: L, oo, zz :: List.replicate (P' + 1) oo⟩
          = ⟨(16 : Fin Kmv), zz :: L, oo, zz :: List.replicate (P' + 1) oo⟩ :=
        mv_s15o (zz :: L) zz (List.replicate (P' + 1) oo)
      have e3 : mvTM.run 1 ⟨(16 : Fin Kmv), zz :: L, oo, zz :: List.replicate (P' + 1) oo⟩
          = ⟨(17 : Fin Kmv), none :: zz :: L, zz, List.replicate (P' + 1) oo⟩ :=
        mv_s16 (zz :: L) zz (List.replicate (P' + 1) oo)
      have e4 : mvTM.run 1 ⟨(17 : Fin Kmv), none :: zz :: L, zz, List.replicate (P' + 1) oo⟩
          = ⟨(18 : Fin Kmv), none :: zz :: L, zz, List.replicate (P' + 1) oo⟩ :=
        mv_s17z (none :: zz :: L) (List.replicate (P' + 1) oo)
      have e5 : mvTM.run 1 ⟨(18 : Fin Kmv), none :: zz :: L, zz, List.replicate (P' + 1) oo⟩
          = ⟨(19 : Fin Kmv), zz :: none :: zz :: L, oo, List.replicate P' oo⟩ := by
        have h := mv_s18 (none :: zz :: L) oo (List.replicate P' oo)
        simpa [List.replicate_succ] using h
      have e6 : mvTM.run (P' + 1 + 2)
          ⟨(19 : Fin Kmv), zz :: none :: zz :: L, oo, List.replicate P' oo⟩
          = ⟨(21 : Fin Kmv), List.replicate (P' + 1) oo ++ zz :: none :: zz :: L, oo, []⟩ := by
        rw [show P' + 1 + 2 = (P' + 1) + 2 by omega, TM.run_add,
          mv_w19 P' (zz :: none :: zz :: L), mv_p19z]
      have e7 : mvTM.run (P' + 1 + 2)
          ⟨(21 : Fin Kmv), List.replicate (P' + 1) oo ++ zz :: none :: zz :: L, oo, []⟩
          = ⟨(22 : Fin Kmv), none :: zz :: L, zz, List.replicate (P' + 2) oo⟩ := by
        have h := mv_w21 (P' + 1) (none :: zz :: L) []
        simpa using h
      have e8 : mvTM.run 1 ⟨(22 : Fin Kmv), none :: zz :: L, zz, List.replicate (P' + 2) oo⟩
          = ⟨(23 : Fin Kmv), zz :: L, none, zz :: List.replicate (P' + 2) oo⟩ :=
        mv_s22 none (zz :: L) (List.replicate (P' + 2) oo)
      have e9 : mvTM.run 2 ⟨(23 : Fin Kmv), zz :: L, none, zz :: List.replicate (P' + 2) oo⟩
          = ⟨(14 : Fin Kmv), L, zz, none :: zz :: List.replicate (P' + 2) oo⟩ := by
        have h := mv_w23 [] (by simp) L (zz :: List.replicate (P' + 2) oo) none (by decide)
        simpa using h
      simp only [List.replicate_zero, List.cons_append, List.nil_append]
      rw [show 2 * 0 + 2 * (P' + 1) + 12
          = 1 + (1 + (1 + (1 + (1 + ((P' + 1 + 2) + ((P' + 1 + 2) + (1 + 2))))))) by omega,
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4,
        TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, TM.run_add, e8, e9]
  · rcases P with _ | P'
    · -- n = n'+1, P = 0
      have e0 : oo :: List.replicate (n' + 1) oo ++ zz :: List.replicate 0 oo
          = oo :: (List.replicate (n' + 1) oo ++ zz :: []) := rfl
      have e1 : mvTM.run 1 ⟨(14 : Fin Kmv), L, zz, oo :: (List.replicate (n' + 1) oo ++ zz :: [])⟩
          = ⟨(15 : Fin Kmv), zz :: L, oo, List.replicate (n' + 1) oo ++ zz :: []⟩ :=
        mv_s14 L oo (List.replicate (n' + 1) oo ++ zz :: [])
      have e2 : mvTM.run 1 ⟨(15 : Fin Kmv), zz :: L, oo, List.replicate (n' + 1) oo ++ zz :: []⟩
          = ⟨(16 : Fin Kmv), zz :: L, oo, List.replicate (n' + 1) oo ++ zz :: []⟩ := by
        have h := mv_s15o (zz :: L) oo (List.replicate n' oo ++ zz :: [])
        simpa [List.replicate_succ, List.cons_append] using h
      have e3 : mvTM.run 1 ⟨(16 : Fin Kmv), zz :: L, oo, List.replicate (n' + 1) oo ++ zz :: []⟩
          = ⟨(17 : Fin Kmv), none :: zz :: L, oo, List.replicate n' oo ++ zz :: []⟩ := by
        have h := mv_s16 (zz :: L) oo (List.replicate n' oo ++ zz :: [])
        rw [List.replicate_succ]
        simpa using h
      have e4 : mvTM.run (n' + 2)
          ⟨(17 : Fin Kmv), none :: zz :: L, oo, List.replicate n' oo ++ zz :: []⟩
          = ⟨(18 : Fin Kmv), List.replicate (n' + 1) oo ++ none :: zz :: L, zz, []⟩ :=
        mv_w17 n' (none :: zz :: L) []
      have e5 : mvTM.run 1
          ⟨(18 : Fin Kmv), List.replicate (n' + 1) oo ++ none :: zz :: L, zz, []⟩
          = ⟨(19 : Fin Kmv), zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L), none, []⟩ :=
        mv_s18z (List.replicate (n' + 1) oo ++ none :: zz :: L)
      have e6 : mvTM.run 2
          ⟨(19 : Fin Kmv), zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L), none, []⟩
          = ⟨(21 : Fin Kmv), zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L), oo, []⟩ :=
        mv_p19z (zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L))
      have e7 : mvTM.run 2
          ⟨(21 : Fin Kmv), zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L), oo, []⟩
          = ⟨(22 : Fin Kmv), List.replicate (n' + 1) oo ++ none :: zz :: L, zz, [oo]⟩ := by
        have h := mv_w21 0 (List.replicate (n' + 1) oo ++ none :: zz :: L) []
        simpa using h
      have e8 : mvTM.run 1
          ⟨(22 : Fin Kmv), List.replicate (n' + 1) oo ++ none :: zz :: L, zz, [oo]⟩
          = ⟨(23 : Fin Kmv), List.replicate n' oo ++ none :: zz :: L, oo, zz :: [oo]⟩ := by
        have h := mv_s22 oo (List.replicate n' oo ++ none :: zz :: L) [oo]
        rw [List.replicate_succ]
        simpa using h
      have e9 : mvTM.run (n' + 1 + 2)
          ⟨(23 : Fin Kmv), List.replicate n' oo ++ none :: zz :: L, oo, zz :: [oo]⟩
          = ⟨(14 : Fin Kmv), L, zz, none :: List.replicate (n' + 1) oo ++ zz :: [oo]⟩ := by
        have h := mv_w23 (List.replicate n' oo ++ [none])
          (by intro g hg
              rcases List.mem_append.mp hg with h | h
              · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h
                simp
              · rcases List.mem_singleton.mp h with rfl
                simp)
          L (zz :: [oo]) oo (by decide)
        simpa [List.reverse_append, List.replicate_add, List.replicate_one, List.cons_append,
          List.append_assoc] using h
      simp only [List.replicate_zero, List.cons_append, List.nil_append]
      rw [show List.replicate (0 + 1) (oo : Option Bool) = [oo] by simp]
      rw [show 2 * (n' + 1) + 2 * 0 + 12
          = 1 + (1 + (1 + ((n' + 2) + (1 + (2 + (2 + (1 + (n' + 1 + 2)))))))) by omega,
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4,
        TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, TM.run_add, e8, e9]
      simp only [List.cons_append]
    · -- n = n'+1, P = P'+1（一般情形）
      have e1 : mvTM.run 1
          ⟨(14 : Fin Kmv), L, zz, oo :: (List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo)⟩
          = ⟨(15 : Fin Kmv), zz :: L, oo, List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo⟩ :=
        mv_s14 L oo (List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo)
      have e2 : mvTM.run 1
          ⟨(15 : Fin Kmv), zz :: L, oo, List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo⟩
          = ⟨(16 : Fin Kmv), zz :: L, oo, List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo⟩ := by
        have h := mv_s15o (zz :: L) oo (List.replicate n' oo ++ zz :: List.replicate (P' + 1) oo)
        simpa [List.replicate_succ, List.cons_append] using h
      have e3 : mvTM.run 1
          ⟨(16 : Fin Kmv), zz :: L, oo, List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo⟩
          = ⟨(17 : Fin Kmv), none :: zz :: L, oo, List.replicate n' oo ++ zz :: List.replicate (P' + 1) oo⟩ := by
        have h := mv_s16 (zz :: L) oo (List.replicate n' oo ++ zz :: List.replicate (P' + 1) oo)
        rw [List.replicate_succ]
        simpa using h
      have e4 : mvTM.run (n' + 2)
          ⟨(17 : Fin Kmv), none :: zz :: L, oo, List.replicate n' oo ++ zz :: List.replicate (P' + 1) oo⟩
          = ⟨(18 : Fin Kmv), List.replicate (n' + 1) oo ++ none :: zz :: L, zz, List.replicate (P' + 1) oo⟩ :=
        mv_w17 n' (none :: zz :: L) (List.replicate (P' + 1) oo)
      have e5 : mvTM.run 1
          ⟨(18 : Fin Kmv), List.replicate (n' + 1) oo ++ none :: zz :: L, zz, List.replicate (P' + 1) oo⟩
          = ⟨(19 : Fin Kmv), zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L), oo, List.replicate P' oo⟩ := by
        have h := mv_s18 (List.replicate (n' + 1) oo ++ none :: zz :: L) oo (List.replicate P' oo)
        simpa [List.replicate_succ, List.cons_append] using h
      have e6 : mvTM.run (P' + 1 + 2)
          ⟨(19 : Fin Kmv), zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L), oo, List.replicate P' oo⟩
          = ⟨(21 : Fin Kmv),
              List.replicate (P' + 1) oo ++ zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L), oo, []⟩ := by
        rw [show P' + 1 + 2 = (P' + 1) + 2 by omega, TM.run_add,
          mv_w19 P' (zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L)), mv_p19z]
      have e7 : mvTM.run (P' + 1 + 2)
          ⟨(21 : Fin Kmv),
              List.replicate (P' + 1) oo ++ zz :: (List.replicate (n' + 1) oo ++ none :: zz :: L), oo, []⟩
          = ⟨(22 : Fin Kmv), List.replicate (n' + 1) oo ++ none :: zz :: L, zz,
              List.replicate (P' + 2) oo⟩ := by
        have h := mv_w21 (P' + 1) (List.replicate (n' + 1) oo ++ none :: zz :: L) []
        simpa using h
      have e8 : mvTM.run 1
          ⟨(22 : Fin Kmv), List.replicate (n' + 1) oo ++ none :: zz :: L, zz, List.replicate (P' + 2) oo⟩
          = ⟨(23 : Fin Kmv), List.replicate n' oo ++ none :: zz :: L, oo,
              zz :: List.replicate (P' + 2) oo⟩ := by
        have h := mv_s22 oo (List.replicate n' oo ++ none :: zz :: L) (List.replicate (P' + 2) oo)
        rw [List.replicate_succ]
        simpa using h
      have e9 : mvTM.run (n' + 1 + 2)
          ⟨(23 : Fin Kmv), List.replicate n' oo ++ none :: zz :: L, oo, zz :: List.replicate (P' + 2) oo⟩
          = ⟨(14 : Fin Kmv), L, zz,
              none :: List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 2) oo⟩ := by
        have h := mv_w23 (List.replicate n' oo ++ [none])
          (by intro g hg
              rcases List.mem_append.mp hg with h | h
              · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h
                simp
              · rcases List.mem_singleton.mp h with rfl
                simp)
          L (zz :: List.replicate (P' + 2) oo) oo (by decide)
        simpa [List.reverse_append, List.replicate_add, List.replicate_one, List.cons_append,
          List.append_assoc] using h
      simp only [List.cons_append]
      rw [show 2 * (n' + 1) + 2 * (P' + 1) + 12
          = 1 + (1 + (1 + ((n' + 2) + (1 + ((P' + 1 + 2) + ((P' + 1 + 2) + (1 + (n' + 1 + 2)))))))) by omega,
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4,
        TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, TM.run_add, e8, e9]
      simp

/-- 抄段单轮（通用 `i`）：已点耗 `i` 格、头侧还剩 `1 + n` 格 b 段。
`2i + 2n + 2P + 12` 步，再抄一格进积区。 -/
theorem mv_iter (i n P : ℕ) (L : List (Option Bool)) :
    mvTM.run (2 * i + 2 * n + 2 * P + 12)
      ⟨(14 : Fin Kmv), L, zz,
        List.replicate i none ++ oo :: List.replicate n oo ++ zz :: List.replicate P oo⟩
      = ⟨(14 : Fin Kmv), L, zz,
          List.replicate (i + 1) none ++ List.replicate n oo ++ zz :: List.replicate (P + 1) oo⟩ := by
  rcases i with _ | i'
  · simpa [List.nil_append, List.replicate_one] using mv_iter_zero P n L
  rcases n with _ | n'
  · rcases P with _ | P'
    · -- i = i'+1、n = 0、P = 0
      have e1 : mvTM.run 1 ⟨(14 : Fin Kmv), L, zz,
          List.replicate (i' + 1) none ++ oo :: zz :: []⟩
          = ⟨(15 : Fin Kmv), zz :: L, none, List.replicate i' none ++ oo :: zz :: []⟩ := by
        rw [run_one]
        simp [TM.step, TM.halted, mvTM, TM.move, List.replicate_succ]
      have e2 : mvTM.run (i' + 2) ⟨(15 : Fin Kmv), zz :: L, none,
          List.replicate i' none ++ oo :: zz :: []⟩
          = ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, oo, zz :: []⟩ :=
        mv_w15 i' (zz :: L) (zz :: [])
      have e3 : mvTM.run 1 ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, oo,
          zz :: []⟩
          = ⟨(17 : Fin Kmv), none :: (List.replicate (i' + 1) none ++ zz :: L), zz, []⟩ :=
        mv_s16 (List.replicate (i' + 1) none ++ zz :: L) zz []
      have e4 : mvTM.run 1 ⟨(17 : Fin Kmv),
          none :: (List.replicate (i' + 1) none ++ zz :: L), zz, []⟩
          = ⟨(18 : Fin Kmv), none :: (List.replicate (i' + 1) none ++ zz :: L), zz, []⟩ :=
        mv_s17z (none :: (List.replicate (i' + 1) none ++ zz :: L)) []
      have e5 : mvTM.run 1 ⟨(18 : Fin Kmv),
          none :: (List.replicate (i' + 1) none ++ zz :: L), zz, []⟩
          = ⟨(19 : Fin Kmv), zz :: none :: (List.replicate (i' + 1) none ++ zz :: L), none,
              []⟩ :=
        mv_s18z (none :: (List.replicate (i' + 1) none ++ zz :: L))
      have e6 : mvTM.run 2 ⟨(19 : Fin Kmv),
          zz :: none :: (List.replicate (i' + 1) none ++ zz :: L), none, []⟩
          = ⟨(21 : Fin Kmv), zz :: none :: (List.replicate (i' + 1) none ++ zz :: L), oo,
              []⟩ :=
        mv_p19z (zz :: none :: (List.replicate (i' + 1) none ++ zz :: L))
      have e7 : mvTM.run 2 ⟨(21 : Fin Kmv),
          zz :: none :: (List.replicate (i' + 1) none ++ zz :: L), oo, []⟩
          = ⟨(22 : Fin Kmv), none :: (List.replicate (i' + 1) none ++ zz :: L), zz, [oo]⟩ := by
        have h := mv_w21 0 (none :: (List.replicate (i' + 1) none ++ zz :: L)) []
        simpa using h
      have e8 : mvTM.run 1 ⟨(22 : Fin Kmv),
          none :: (List.replicate (i' + 1) none ++ zz :: L), zz, [oo]⟩
          = ⟨(23 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, none, zz :: [oo]⟩ :=
        mv_s22 none (List.replicate (i' + 1) none ++ zz :: L) [oo]
      have e9 : mvTM.run (i' + 1 + 2) ⟨(23 : Fin Kmv),
          List.replicate (i' + 1) none ++ zz :: L, none, zz :: [oo]⟩
          = ⟨(14 : Fin Kmv), L, zz,
              none :: (List.replicate (i' + 1) none ++ zz :: [oo])⟩ := by
        have h := mv_w23 (List.replicate (i' + 1) none)
          (by intro g hg; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hg; simp)
          L (zz :: [oo]) none (by decide)
        simpa [List.reverse_replicate, cons_replicate_append] using h
      simp only [List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc]
      rw [show List.replicate (0 + 1) (oo : Option Bool) = [oo] by simp]
      rw [show 2 * (i' + 1) + 2 * 0 + 2 * 0 + 12
          = 1 + ((i' + 2) + (1 + (1 + (1 + (2 + (2 + (1 + (i' + 1 + 2)))))))) by omega,
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4,
        TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, TM.run_add, e8, e9]
      simp [cons_replicate_append, List.replicate_succ, List.replicate_add, List.replicate_one,
        List.append_assoc, List.replicate_zero, List.nil_append, List.cons_append]
    · -- i = i'+1、n = 0、P = P'+1
      have e1 : mvTM.run 1 ⟨(14 : Fin Kmv), L, zz,
          List.replicate (i' + 1) none ++ oo :: zz :: List.replicate (P' + 1) oo⟩
          = ⟨(15 : Fin Kmv), zz :: L, none,
              List.replicate i' none ++ oo :: zz :: List.replicate (P' + 1) oo⟩ := by
        rw [run_one]
        simp [TM.step, TM.halted, mvTM, TM.move, List.replicate_succ]
      have e2 : mvTM.run (i' + 2) ⟨(15 : Fin Kmv), zz :: L, none,
          List.replicate i' none ++ oo :: zz :: List.replicate (P' + 1) oo⟩
          = ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, oo,
              zz :: List.replicate (P' + 1) oo⟩ :=
        mv_w15 i' (zz :: L) (zz :: List.replicate (P' + 1) oo)
      have e3 : mvTM.run 1 ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, oo,
          zz :: List.replicate (P' + 1) oo⟩
          = ⟨(17 : Fin Kmv), none :: (List.replicate (i' + 1) none ++ zz :: L), zz,
              List.replicate (P' + 1) oo⟩ :=
        mv_s16 (List.replicate (i' + 1) none ++ zz :: L) zz (List.replicate (P' + 1) oo)
      have e4 : mvTM.run 1 ⟨(17 : Fin Kmv),
          none :: (List.replicate (i' + 1) none ++ zz :: L), zz, List.replicate (P' + 1) oo⟩
          = ⟨(18 : Fin Kmv), none :: (List.replicate (i' + 1) none ++ zz :: L), zz,
              List.replicate (P' + 1) oo⟩ :=
        mv_s17z (none :: (List.replicate (i' + 1) none ++ zz :: L))
          (List.replicate (P' + 1) oo)
      have e5 : mvTM.run 1 ⟨(18 : Fin Kmv),
          none :: (List.replicate (i' + 1) none ++ zz :: L), zz, List.replicate (P' + 1) oo⟩
          = ⟨(19 : Fin Kmv), zz :: none :: (List.replicate (i' + 1) none ++ zz :: L), oo,
              List.replicate P' oo⟩ := by
        have h := mv_s18 (none :: (List.replicate (i' + 1) none ++ zz :: L)) oo
          (List.replicate P' oo)
        simpa [List.replicate_succ] using h
      have e6 : mvTM.run (P' + 1 + 2) ⟨(19 : Fin Kmv),
          zz :: none :: (List.replicate (i' + 1) none ++ zz :: L), oo, List.replicate P' oo⟩
          = ⟨(21 : Fin Kmv),
              List.replicate (P' + 1) oo ++ zz :: none :: (List.replicate (i' + 1) none ++ zz :: L),
              oo, []⟩ := by
        rw [show P' + 1 + 2 = (P' + 1) + 2 by omega, TM.run_add,
          mv_w19 P' (zz :: none :: (List.replicate (i' + 1) none ++ zz :: L)), mv_p19z]
      have e7 : mvTM.run (P' + 1 + 2) ⟨(21 : Fin Kmv),
          List.replicate (P' + 1) oo ++ zz :: none :: (List.replicate (i' + 1) none ++ zz :: L),
          oo, []⟩
          = ⟨(22 : Fin Kmv), none :: (List.replicate (i' + 1) none ++ zz :: L), zz,
              List.replicate (P' + 2) oo⟩ := by
        have h := mv_w21 (P' + 1) (none :: (List.replicate (i' + 1) none ++ zz :: L)) []
        simpa using h
      have e8 : mvTM.run 1 ⟨(22 : Fin Kmv),
          none :: (List.replicate (i' + 1) none ++ zz :: L), zz, List.replicate (P' + 2) oo⟩
          = ⟨(23 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, none,
              zz :: List.replicate (P' + 2) oo⟩ :=
        mv_s22 none (List.replicate (i' + 1) none ++ zz :: L) (List.replicate (P' + 2) oo)
      have e9 : mvTM.run (i' + 1 + 2) ⟨(23 : Fin Kmv),
          List.replicate (i' + 1) none ++ zz :: L, none, zz :: List.replicate (P' + 2) oo⟩
          = ⟨(14 : Fin Kmv), L, zz,
              none :: (List.replicate (i' + 1) none ++ zz :: List.replicate (P' + 2) oo)⟩ := by
        have h := mv_w23 (List.replicate (i' + 1) none)
          (by intro g hg; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hg; simp)
          L (zz :: List.replicate (P' + 2) oo) none (by decide)
        simpa [List.reverse_replicate, cons_replicate_append] using h
      simp only [List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc]
      rw [show 2 * (i' + 1) + 2 * 0 + 2 * (P' + 1) + 12
          = 1 + ((i' + 2) + (1 + (1 + (1 + ((P' + 1 + 2) + ((P' + 1 + 2) + (1 + (i' + 1 + 2)))))))) by omega,
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4,
        TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, TM.run_add, e8, e9]
      simp [cons_replicate_append, List.replicate_succ, List.replicate_add, List.replicate_one,
        List.append_assoc, List.replicate_zero, List.nil_append, List.cons_append]
  · rcases P with _ | P'
    · -- i = i'+1、n = n'+1、P = 0
      have e1 : mvTM.run 1 ⟨(14 : Fin Kmv), L, zz,
          List.replicate (i' + 1) none ++ oo :: (List.replicate (n' + 1) oo ++ zz :: [])⟩
          = ⟨(15 : Fin Kmv), zz :: L, none,
              List.replicate i' none ++ oo :: (List.replicate (n' + 1) oo ++ zz :: [])⟩ := by
        rw [run_one]
        simp [TM.step, TM.halted, mvTM, TM.move, List.replicate_succ, List.cons_append]
      have e2 : mvTM.run (i' + 2) ⟨(15 : Fin Kmv), zz :: L, none,
          List.replicate i' none ++ oo :: (List.replicate (n' + 1) oo ++ zz :: [])⟩
          = ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, oo,
              List.replicate (n' + 1) oo ++ zz :: []⟩ :=
        mv_w15 i' (zz :: L) (List.replicate (n' + 1) oo ++ zz :: [])
      have e3 : mvTM.run 1 ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, oo,
          List.replicate (n' + 1) oo ++ zz :: []⟩
          = ⟨(17 : Fin Kmv), none :: (List.replicate (i' + 1) none ++ zz :: L), oo,
              List.replicate n' oo ++ zz :: []⟩ :=
        mv_s16 (List.replicate (i' + 1) none ++ zz :: L) oo
          (List.replicate n' oo ++ zz :: [])
      have e4 : mvTM.run (n' + 2) ⟨(17 : Fin Kmv),
          none :: (List.replicate (i' + 1) none ++ zz :: L), oo, List.replicate n' oo ++ zz :: []⟩
          = ⟨(18 : Fin Kmv),
              List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L),
              zz, []⟩ :=
        mv_w17 n' (none :: (List.replicate (i' + 1) none ++ zz :: L)) []
      have e5 : mvTM.run 1 ⟨(18 : Fin Kmv),
          List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L),
          zz, []⟩
          = ⟨(19 : Fin Kmv),
              zz :: (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)),
              none, []⟩ :=
        mv_s18z (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L))
      have e6 : mvTM.run 2 ⟨(19 : Fin Kmv),
          zz :: (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)),
          none, []⟩
          = ⟨(21 : Fin Kmv),
              zz :: (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)),
              oo, []⟩ :=
        mv_p19z
          (zz :: (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)))
      have e7 : mvTM.run 2 ⟨(21 : Fin Kmv),
          zz :: (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)),
          oo, []⟩
          = ⟨(22 : Fin Kmv),
              List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L),
              zz, [oo]⟩ := by
        have h := mv_w21 0
          (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)) []
        simpa using h
      have e8 : mvTM.run 1 ⟨(22 : Fin Kmv),
          List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L),
          zz, [oo]⟩
          = ⟨(23 : Fin Kmv),
              List.replicate n' oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L), oo,
              zz :: [oo]⟩ := by
        have h := mv_s22 oo
          (List.replicate n' oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)) [oo]
        simpa [List.replicate_succ] using h
      have e9 : mvTM.run (n' + (i' + 2) + 2) ⟨(23 : Fin Kmv),
          List.replicate n' oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L), oo,
          zz :: [oo]⟩
          = ⟨(14 : Fin Kmv), L, zz,
              List.replicate (i' + 2) none ++ List.replicate (n' + 1) oo ++ zz :: [oo]⟩ := by
        have h := mv_w23 (List.replicate n' oo ++ List.replicate (i' + 2) none)
          (by intro g hg
              rcases List.mem_append.mp hg with h | h
              · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h; simp
              · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h; simp)
          L (zz :: [oo]) oo (by decide)
        simpa [List.reverse_append, List.reverse_replicate, cons_replicate_append,
          List.append_assoc, List.replicate_succ, List.cons_append] using h
      simp only [List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc]
      rw [show List.replicate (0 + 1) (oo : Option Bool) = [oo] by simp]
      rw [show 2 * (i' + 1) + 2 * (n' + 1) + 2 * 0 + 12
          = 1 + ((i' + 2) + (1 + ((n' + 2) + (1 + (2 + (2 + (1 + (n' + (i' + 2) + 2)))))))) by omega,
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4,
        TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, TM.run_add, e8, e9]
      simp [cons_replicate_append, List.replicate_succ, List.replicate_add, List.replicate_one,
        List.append_assoc, List.replicate_zero, List.nil_append, List.cons_append]
    · -- i = i'+1、n = n'+1、P = P'+1（一般情形）
      have e1 : mvTM.run 1 ⟨(14 : Fin Kmv), L, zz,
          List.replicate (i' + 1) none ++ oo ::
            (List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo)⟩
          = ⟨(15 : Fin Kmv), zz :: L, none,
              List.replicate i' none ++ oo ::
                (List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo)⟩ := by
        rw [run_one]
        simp [TM.step, TM.halted, mvTM, TM.move, List.replicate_succ, List.cons_append]
      have e2 : mvTM.run (i' + 2) ⟨(15 : Fin Kmv), zz :: L, none,
          List.replicate i' none ++ oo ::
            (List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo)⟩
          = ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, oo,
              List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo⟩ :=
        mv_w15 i' (zz :: L) (List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo)
      have e3 : mvTM.run 1 ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, oo,
          List.replicate (n' + 1) oo ++ zz :: List.replicate (P' + 1) oo⟩
          = ⟨(17 : Fin Kmv), none :: (List.replicate (i' + 1) none ++ zz :: L), oo,
              List.replicate n' oo ++ zz :: List.replicate (P' + 1) oo⟩ :=
        mv_s16 (List.replicate (i' + 1) none ++ zz :: L) oo
          (List.replicate n' oo ++ zz :: List.replicate (P' + 1) oo)
      have e4 : mvTM.run (n' + 2) ⟨(17 : Fin Kmv),
          none :: (List.replicate (i' + 1) none ++ zz :: L), oo,
          List.replicate n' oo ++ zz :: List.replicate (P' + 1) oo⟩
          = ⟨(18 : Fin Kmv),
              List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L),
              zz, List.replicate (P' + 1) oo⟩ :=
        mv_w17 n' (none :: (List.replicate (i' + 1) none ++ zz :: L))
          (List.replicate (P' + 1) oo)
      have e5 : mvTM.run 1 ⟨(18 : Fin Kmv),
          List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L),
          zz, List.replicate (P' + 1) oo⟩
          = ⟨(19 : Fin Kmv),
              zz :: (List.replicate (n' + 1) oo ++ none ::
                (List.replicate (i' + 1) none ++ zz :: L)), oo, List.replicate P' oo⟩ := by
        have h := mv_s18
          (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)) oo
          (List.replicate P' oo)
        simpa [List.replicate_succ] using h
      have e6 : mvTM.run (P' + 1 + 2) ⟨(19 : Fin Kmv),
          zz :: (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)),
          oo, List.replicate P' oo⟩
          = ⟨(21 : Fin Kmv),
              List.replicate (P' + 1) oo ++ zz ::
                (List.replicate (n' + 1) oo ++ none ::
                  (List.replicate (i' + 1) none ++ zz :: L)), oo, []⟩ := by
        rw [show P' + 1 + 2 = (P' + 1) + 2 by omega, TM.run_add,
          mv_w19 P' (zz :: (List.replicate (n' + 1) oo ++ none ::
            (List.replicate (i' + 1) none ++ zz :: L))), mv_p19z]
      have e7 : mvTM.run (P' + 1 + 2) ⟨(21 : Fin Kmv),
          List.replicate (P' + 1) oo ++ zz ::
            (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)),
          oo, []⟩
          = ⟨(22 : Fin Kmv),
              List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L),
              zz, List.replicate (P' + 2) oo⟩ := by
        have h := mv_w21 (P' + 1)
          (List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L)) []
        simpa using h
      have e8 : mvTM.run 1 ⟨(22 : Fin Kmv),
          List.replicate (n' + 1) oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L),
          zz, List.replicate (P' + 2) oo⟩
          = ⟨(23 : Fin Kmv),
              List.replicate n' oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L), oo,
              zz :: List.replicate (P' + 2) oo⟩ := by
        have h := mv_s22 oo
          (List.replicate n' oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L))
          (List.replicate (P' + 2) oo)
        simpa [List.replicate_succ] using h
      have e9 : mvTM.run (n' + (i' + 2) + 2) ⟨(23 : Fin Kmv),
          List.replicate n' oo ++ none :: (List.replicate (i' + 1) none ++ zz :: L), oo,
          zz :: List.replicate (P' + 2) oo⟩
          = ⟨(14 : Fin Kmv), L, zz,
              List.replicate (i' + 2) none ++ List.replicate (n' + 1) oo ++
                zz :: List.replicate (P' + 2) oo⟩ := by
        have h := mv_w23 (List.replicate n' oo ++ List.replicate (i' + 2) none)
          (by intro g hg
              rcases List.mem_append.mp hg with h | h
              · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h; simp
              · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h; simp)
          L (zz :: List.replicate (P' + 2) oo) oo (by decide)
        simpa [List.reverse_append, List.reverse_replicate, cons_replicate_append,
          List.append_assoc, List.replicate_succ, List.cons_append] using h
      simp only [List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc]
      rw [show 2 * (i' + 1) + 2 * (n' + 1) + 2 * (P' + 1) + 12
          = 1 + ((i' + 2) + (1 + ((n' + 2) + (1 + ((P' + 1 + 2) + ((P' + 1 + 2) +
              (1 + (n' + (i' + 2) + 2)))))))) by omega,
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4,
        TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, TM.run_add, e8, e9]
      simp [cons_replicate_append, List.replicate_succ, List.replicate_add, List.replicate_one,
        List.append_assoc, List.replicate_zero, List.nil_append, List.cons_append]


/-- 整段抄写主定理：`14`（头在分隔 `Z`）走完整个 b 段（`i` 已点耗、`n` 未点耗）
回到 `8`（stLoop），b 段恢复成全 `1`，积区从 `P` 长到 `P + n`。 -/
theorem mv_copy (i n P : ℕ) (L : List (Option Bool)) :
    mvTM.run (copyLoop i n P)
      ⟨(14 : Fin Kmv), L, zz,
        List.replicate i none ++ List.replicate n oo ++ zz :: List.replicate P oo⟩
      = ⟨(8 : Fin Kmv), L, zz,
          List.replicate (i + n) oo ++ zz :: List.replicate (P + n) oo⟩ := by
  induction n generalizing i P with
  | zero =>
    rcases i with _ | i'
    · -- i = 0、b 段已读空
      have e1 : mvTM.run 1 ⟨(14 : Fin Kmv), L, zz, zz :: List.replicate P oo⟩
          = ⟨(15 : Fin Kmv), zz :: L, zz, List.replicate P oo⟩ := by
        rw [run_one]
        simp [TM.step, TM.halted, mvTM, TM.move]
      have e2 : mvTM.run 1 ⟨(15 : Fin Kmv), zz :: L, zz, List.replicate P oo⟩
          = ⟨(16 : Fin Kmv), zz :: L, zz, List.replicate P oo⟩ := by
        rw [run_one]
        simp [TM.step, TM.halted, mvTM, TM.move]
      have e3 : mvTM.run 1 ⟨(16 : Fin Kmv), zz :: L, zz, List.replicate P oo⟩
          = ⟨(24 : Fin Kmv), zz :: L, zz, List.replicate P oo⟩ := by
        rw [run_one]
        simp [TM.step, TM.halted, mvTM, TM.move]
      have e4 : mvTM.run 1 ⟨(24 : Fin Kmv), zz :: L, zz, List.replicate P oo⟩
          = ⟨(25 : Fin Kmv), L, zz, zz :: List.replicate P oo⟩ :=
        mv_s24 zz L (List.replicate P oo)
      have e5 : mvTM.run 1 ⟨(25 : Fin Kmv), L, zz, zz :: List.replicate P oo⟩
          = ⟨(8 : Fin Kmv), L, zz, zz :: List.replicate P oo⟩ :=
        mv_s25z L (zz :: List.replicate P oo)
      simp only [List.replicate_zero, List.nil_append, List.append_nil]
      rw [show copyLoop 0 0 P = 1 + (1 + (1 + (1 + 1))) by simp [copyLoop, Nat.mul_zero],
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4, e5]
      simp [Nat.zero_add, Nat.add_zero]
    · -- i = i'+1：还有 i'+1 个已点耗记号要走
      have e1 : mvTM.run 1 ⟨(14 : Fin Kmv), L, zz,
          List.replicate (i' + 1) none ++ zz :: List.replicate P oo⟩
          = ⟨(15 : Fin Kmv), zz :: L, none,
              List.replicate i' none ++ zz :: List.replicate P oo⟩ := by
        rw [run_one]
        simp [TM.step, TM.halted, mvTM, TM.move, List.replicate_succ]
      have e2 : mvTM.run (i' + 2) ⟨(15 : Fin Kmv), zz :: L, none,
          List.replicate i' none ++ zz :: List.replicate P oo⟩
          = ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, zz,
              List.replicate P oo⟩ :=
        run_walkR (M := mvTM) (15 : Fin Kmv) (16 : Fin Kmv) none
          (by decide) (by decide) mvTM_δ15_none (fun g hg => mvTM_δ15_ne hg) i'
          (zz :: L) zz (List.replicate P oo) (by decide)
      have e3 : mvTM.run 1 ⟨(16 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, zz,
          List.replicate P oo⟩
          = ⟨(24 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, zz,
              List.replicate P oo⟩ := by
        rw [run_one]
        simp [TM.step, TM.halted, mvTM, TM.move]
      have e4 : mvTM.run 1 ⟨(24 : Fin Kmv), List.replicate (i' + 1) none ++ zz :: L, zz,
          List.replicate P oo⟩
          = ⟨(25 : Fin Kmv), List.replicate i' none ++ zz :: L, none,
              zz :: List.replicate P oo⟩ := by
        have h := mv_s24 none (List.replicate i' none ++ zz :: L) (List.replicate P oo)
        simpa [List.replicate_succ] using h
      have e5 : mvTM.run (i' + 2) ⟨(25 : Fin Kmv), List.replicate i' none ++ zz :: L, none,
          zz :: List.replicate P oo⟩
          = ⟨(8 : Fin Kmv), L, zz, List.replicate (i' + 1) oo ++ zz :: List.replicate P oo⟩ :=
        mv_w25 i' L (zz :: List.replicate P oo)
      simp only [List.replicate_zero, List.nil_append, List.append_nil]
      rw [show copyLoop (i' + 1) 0 P = 1 + ((i' + 2) + (1 + (1 + (i' + 2)))) by
            simp [copyLoop]
            omega,
        TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4, e5]
      simp
  | succ n ih =>
    have e1 : mvTM.run (2 * i + 2 * n + 2 * P + 12)
        ⟨(14 : Fin Kmv), L, zz,
          List.replicate i none ++ List.replicate (n + 1) oo ++ zz :: List.replicate P oo⟩
        = ⟨(14 : Fin Kmv), L, zz,
            List.replicate i none ++ none ::
              (List.replicate n oo ++ zz :: oo :: List.replicate P oo)⟩ := by
      have h := mv_iter i n P L
      simpa [List.replicate_succ, cons_replicate_append] using h
    have e2 : mvTM.run (copyLoop (i + 1) n (P + 1))
        ⟨(14 : Fin Kmv), L, zz,
          List.replicate i none ++ none ::
            (List.replicate n oo ++ zz :: oo :: List.replicate P oo)⟩
        = ⟨(8 : Fin Kmv), L, zz,
            List.replicate (i + 1 + n) oo ++ zz :: List.replicate (P + 1 + n) oo⟩ := by
      have h := ih (i + 1) (P + 1)
      simpa [List.replicate_succ, cons_replicate_append, List.nil_append] using h
    rw [show copyLoop i (n + 1) P
        = (2 * i + 2 * n + 2 * P + 12) + copyLoop (i + 1) n (P + 1) from rfl,
      TM.run_add, e1, e2]
    simp [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]


/-- 整段抄写（从积区 `P` 格起，b 段 `b` 格全抄）：`copyCost b P` 步，`14 → 8`。 -/
theorem mv_copy_all (b P : ℕ) (L : List (Option Bool)) :
    mvTM.run (copyCost b P)
      ⟨(14 : Fin Kmv), L, zz, List.replicate b oo ++ zz :: List.replicate P oo⟩
      = ⟨(8 : Fin Kmv), L, zz, List.replicate b oo ++ zz :: List.replicate (P + b) oo⟩ := by
  rcases b with _ | b'
  · -- b = 0：`copyCost 0 P = 5`
    simp only [List.replicate_zero, List.nil_append]
    have h := mv_copy 0 0 P L
    simpa [copyCost, copyLoop, Nat.mul_zero] using h
  · have h1 : mvTM.run (2 * b' + 2 * P + 12)
        ⟨(14 : Fin Kmv), L, zz, oo :: List.replicate b' oo ++ zz :: List.replicate P oo⟩
        = ⟨(14 : Fin Kmv), L, zz,
            none :: List.replicate b' oo ++ zz :: List.replicate (P + 1) oo⟩ := by
      have h := mv_iter 0 b' P L
      simpa [List.cons_append] using h
    have h2 : mvTM.run (copyLoop 1 b' (P + 1))
        ⟨(14 : Fin Kmv), L, zz,
          none :: List.replicate b' oo ++ zz :: List.replicate (P + 1) oo⟩
        = ⟨(8 : Fin Kmv), L, zz,
            List.replicate (1 + b') oo ++ zz :: List.replicate (P + 1 + b') oo⟩ := by
      have h := mv_copy 1 b' (P + 1) L
      simpa [List.cons_append, List.replicate_one] using h
    rw [show List.replicate (b' + 1) (oo : Option Bool) = oo :: List.replicate b' oo by
        simp [List.replicate_succ]]
    rw [show copyCost (b' + 1) P = (2 * b' + 2 * P + 12) + copyLoop 1 b' (P + 1) by
          simp [copyCost],
      TM.run_add, h1, h2]
    simp [List.replicate_succ, List.cons_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-! ### 外环（`8 → 9 → 10 → 11 → 12 → 2 → 14 → (抄段) 8`）

不变量（头在分隔 `Z`、`state 8`；`j` 个 a 令牌已耗、`m` 个还剩、积区 `j·b` 格）：
`⟨8, none^j ++ 1^m ++ [Z], Z, 1^b ++ [Z] ++ 1^{j·b}⟩`。
单轮：吃一个 a 令牌（`9/10/11/12/2`）→ 从 `14` 抄一遍 b 段（`mv_copy_all`）。
当 `m = 1` 时吃令牌的路径直接落到 `state 26`（收尾入口）。
-/

/-- 外环单轮步数（`j` = 已耗令牌数；`j = 0` 走 `s9o`，`j ≥ 1` 走 `w9`）。 -/
def roundCost (j b : ℕ) : ℕ := (if j = 0 then 6 else 2 * j + 6) + copyCost b (j * b)

/-- 外环 `k` 轮总步数（从第 `j` 个令牌起算）。 -/
def loopCost : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 0
  | j, k + 1, b => roundCost j b + loopCost (j + 1) k b

/-- 两侧块边界换形：`x^{j+1} ++ Y = x^j ++ x :: Y`。 -/
theorem rep_succ_left {j : ℕ} (x : Option Bool) (Y : List (Option Bool)) :
    List.replicate (j + 1) x ++ Y = List.replicate j x ++ x :: Y := by
  induction j generalizing Y with
  | zero => rfl
  | succ j ih =>
    conv_rhs => rw [List.replicate_succ, List.cons_append]
    rw [show j + 1 + 1 = (j + 1) + 1 from rfl, List.replicate_succ, List.cons_append, ih]

/-- 外环第 `0` 轮（还没耗过令牌；`m` = 剩余 `1` 数，`m ≥ 2`）：`6 + copyCost b 0` 步。 -/
theorem mv_round0 (m b : ℕ) (hm : 2 ≤ m) :
    mvTM.run (6 + copyCost b 0)
      ⟨(8 : Fin Kmv), List.replicate m oo ++ [zz], zz, List.replicate b oo ++ zz :: []⟩
      = ⟨(8 : Fin Kmv), List.replicate 1 none ++ (List.replicate (m - 1) oo ++ [zz]), zz,
          List.replicate b oo ++ zz :: List.replicate b oo⟩ := by
  have h1 : mvTM.run 1 ⟨(8 : Fin Kmv), List.replicate m oo ++ [zz], zz,
        List.replicate b oo ++ zz :: []⟩
      = ⟨(9 : Fin Kmv), List.replicate (m - 1) oo ++ [zz], oo,
          zz :: (List.replicate b oo ++ zz :: [])⟩ := by
    rw [rep_succ_cons (by omega : 1 ≤ m) oo [zz]]
    exact mv_s8 oo _ _
  have h2 : mvTM.run 1 ⟨(9 : Fin Kmv), List.replicate (m - 1) oo ++ [zz], oo,
        zz :: (List.replicate b oo ++ zz :: [])⟩
      = ⟨(10 : Fin Kmv), List.replicate (m - 1) oo ++ [zz], oo,
          zz :: (List.replicate b oo ++ zz :: [])⟩ :=
    mv_s9o _ _
  have h3 : mvTM.run 1 ⟨(10 : Fin Kmv), List.replicate (m - 1) oo ++ [zz], oo,
        zz :: (List.replicate b oo ++ zz :: [])⟩
      = ⟨(11 : Fin Kmv), List.replicate (m - 1 - 1) oo ++ [zz], oo,
          oo :: (zz :: (List.replicate b oo ++ zz :: []))⟩ := by
    rw [rep_succ_cons (by omega : 1 ≤ m - 1) oo [zz]]
    exact mv_s10 oo _ _
  have h4 : mvTM.run 1 ⟨(11 : Fin Kmv), List.replicate (m - 1 - 1) oo ++ [zz], oo,
        oo :: (zz :: (List.replicate b oo ++ zz :: []))⟩
      = ⟨(12 : Fin Kmv), oo :: (List.replicate (m - 1 - 1) oo ++ [zz]), oo,
          zz :: (List.replicate b oo ++ zz :: [])⟩ :=
    mv_s11 _ oo _
  have h5 : mvTM.run 1 ⟨(12 : Fin Kmv), oo :: (List.replicate (m - 1 - 1) oo ++ [zz]), oo,
        zz :: (List.replicate b oo ++ zz :: [])⟩
      = ⟨(2 : Fin Kmv), none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz])), zz,
          List.replicate b oo ++ zz :: []⟩ :=
    mv_s12 _ zz _
  have h6 : mvTM.run 1 ⟨(2 : Fin Kmv), none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz])),
        zz, List.replicate b oo ++ zz :: []⟩
      = ⟨(14 : Fin Kmv), none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz])), zz,
          List.replicate b oo ++ zz :: []⟩ :=
    mv_s2z _ _
  have h7 : mvTM.run (copyCost b 0) ⟨(14 : Fin Kmv),
        none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz])), zz,
        List.replicate b oo ++ zz :: []⟩
      = ⟨(8 : Fin Kmv), none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz])), zz,
          List.replicate b oo ++ zz :: List.replicate b oo⟩ := by
    have h := mv_copy_all b 0 (none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz])))
    rwa [List.replicate_zero, Nat.zero_add] at h
  rw [show 6 + copyCost b 0 = 1 + (1 + (1 + (1 + (1 + (1 + copyCost b 0))))) by omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, TM.run_add, h5,
    TM.run_add, h6, h7]
  rw [List.replicate_one, List.singleton_append, rep_succ_cons (by omega : 1 ≤ m - 1) oo [zz]]

/-- 外环第 `j ≥ 1` 轮：`2j + 6 + copyCost b (j·b)` 步。 -/
theorem mv_round (j m b : ℕ) (hj : 1 ≤ j) (hm : 2 ≤ m) :
    mvTM.run (2 * j + 6 + copyCost b (j * b))
      ⟨(8 : Fin Kmv), List.replicate j none ++ (List.replicate m oo ++ [zz]), zz,
        List.replicate b oo ++ zz :: List.replicate (j * b) oo⟩
      = ⟨(8 : Fin Kmv), List.replicate (j + 1) none ++ (List.replicate (m - 1) oo ++ [zz]), zz,
          List.replicate b oo ++ zz :: List.replicate ((j + 1) * b) oo⟩ := by
  have h1 : mvTM.run 1 ⟨(8 : Fin Kmv),
        List.replicate j none ++ (List.replicate m oo ++ [zz]), zz,
        List.replicate b oo ++ zz :: List.replicate (j * b) oo⟩
      = ⟨(9 : Fin Kmv), List.replicate (j - 1) none ++ (List.replicate m oo ++ [zz]), none,
          zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo)⟩ := by
    rw [rep_succ_cons hj none (List.replicate m oo ++ [zz])]
    exact mv_s8 none _ _
  have h2 : mvTM.run (j + 1) ⟨(9 : Fin Kmv),
        List.replicate (j - 1) none ++ (List.replicate m oo ++ [zz]), none,
        zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo)⟩
      = ⟨(10 : Fin Kmv), List.replicate (m - 1) oo ++ [zz], oo,
          List.replicate j none ++
            (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo))⟩ := by
    rw [rep_succ_cons (by omega : 1 ≤ m) oo [zz]]
    exact mv_w9 j hj (List.replicate (m - 1) oo ++ [zz])
      (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo))
  have h3 : mvTM.run 1 ⟨(10 : Fin Kmv), List.replicate (m - 1) oo ++ [zz], oo,
        List.replicate j none ++
          (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo))⟩
      = ⟨(11 : Fin Kmv), List.replicate (m - 1 - 1) oo ++ [zz], oo,
          oo :: (List.replicate j none ++
            (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo)))⟩ := by
    rw [rep_succ_cons (by omega : 1 ≤ m - 1) oo [zz]]
    exact mv_s10 oo _ _
  have h4 : mvTM.run 1 ⟨(11 : Fin Kmv), List.replicate (m - 1 - 1) oo ++ [zz], oo,
        oo :: (List.replicate j none ++
          (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo)))⟩
      = ⟨(12 : Fin Kmv), oo :: (List.replicate (m - 1 - 1) oo ++ [zz]), oo,
          List.replicate j none ++
            (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo))⟩ :=
    mv_s11 _ oo _
  have h5 : mvTM.run 1 ⟨(12 : Fin Kmv), oo :: (List.replicate (m - 1 - 1) oo ++ [zz]), oo,
        List.replicate j none ++
          (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo))⟩
      = ⟨(2 : Fin Kmv), none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz])), none,
          List.replicate (j - 1) none ++
            (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo))⟩ := by
    rw [rep_succ_cons hj none
      (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo))]
    exact mv_s12 _ none _
  have h6 : mvTM.run (j + 1) ⟨(2 : Fin Kmv),
        none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz])), none,
        List.replicate (j - 1) none ++
          (zz :: (List.replicate b oo ++ zz :: List.replicate (j * b) oo))⟩
      = ⟨(14 : Fin Kmv),
          List.replicate j none ++ (none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz]))),
          zz, List.replicate b oo ++ zz :: List.replicate (j * b) oo⟩ :=
    mv_w2 j hj _ (List.replicate b oo ++ zz :: List.replicate (j * b) oo)
  have h7 : mvTM.run (copyCost b (j * b)) ⟨(14 : Fin Kmv),
        List.replicate j none ++ (none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz]))), zz,
        List.replicate b oo ++ zz :: List.replicate (j * b) oo⟩
      = ⟨(8 : Fin Kmv),
          List.replicate j none ++ (none :: (oo :: (List.replicate (m - 1 - 1) oo ++ [zz]))), zz,
          List.replicate b oo ++ zz :: List.replicate (j * b + b) oo⟩ :=
    mv_copy_all b (j * b) _
  rw [show 2 * j + 6 + copyCost b (j * b)
      = 1 + ((j + 1) + (1 + (1 + (1 + ((j + 1) + copyCost b (j * b)))))) by omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, TM.run_add, h5,
    TM.run_add, h6, h7]
  rw [rep_succ_left none (List.replicate (m - 1) oo ++ [zz]),
    rep_succ_cons (by omega : 1 ≤ m - 1) oo [zz], Nat.succ_mul]

/-- 外环 `k` 轮串接（`j` 起手，`m ≥ k + 1`）。 -/
theorem mv_loop (b : ℕ) :
    ∀ (j m k : ℕ), k + 1 ≤ m →
      mvTM.run (loopCost j k b)
        ⟨(8 : Fin Kmv), List.replicate j none ++ (List.replicate m oo ++ [zz]), zz,
          List.replicate b oo ++ zz :: List.replicate (j * b) oo⟩
        = ⟨(8 : Fin Kmv), List.replicate (j + k) none ++ (List.replicate (m - k) oo ++ [zz]),
            zz, List.replicate b oo ++ zz :: List.replicate ((j + k) * b) oo⟩ := by
  intro j m k
  induction k generalizing j m with
  | zero =>
    intro _
    simp [loopCost]
  | succ k ih =>
    intro h
    have hstep : mvTM.run (roundCost j b) ⟨(8 : Fin Kmv),
          List.replicate j none ++ (List.replicate m oo ++ [zz]), zz,
          List.replicate b oo ++ zz :: List.replicate (j * b) oo⟩
        = ⟨(8 : Fin Kmv),
            List.replicate (j + 1) none ++ (List.replicate (m - 1) oo ++ [zz]), zz,
            List.replicate b oo ++ zz :: List.replicate ((j + 1) * b) oo⟩ := by
      rcases j with _ | j'
      · simpa [roundCost, List.replicate_one, Nat.zero_mul] using mv_round0 m b (by omega)
      · simpa [roundCost] using mv_round (j' + 1) m b (by omega) (by omega)
    have hrest := ih (j + 1) (m - 1) (by omega)
    rw [show loopCost j (k + 1) b = roundCost j b + loopCost (j + 1) k b from rfl,
      TM.run_add, hstep, hrest, show j + (k + 1) = (j + 1) + k by omega,
      show m - (k + 1) = (m - 1) - k by omega]

/-- 外环收口：`m = 1` 时吃最后一个令牌的路直落收尾入口 `state 26`（`a ≥ 1`，`a-1` 个已耗）。 -/
theorem mv_handoff (a b : ℕ) (ha : 1 ≤ a) :
    mvTM.run (a + 3)
      ⟨(8 : Fin Kmv), List.replicate (a - 1) none ++ (oo :: [zz]), zz,
        List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo⟩
      = ⟨(26 : Fin Kmv), [], zz,
          oo :: (List.replicate (a - 1) none ++
            zz :: (List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo))⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  rw [show n + 1 - 1 = n from rfl, show n + 1 + 3 = n + 4 by omega]
  rcases n with _ | n
  · -- `a = 1`：`s8 → s9o → s10 → 26`
    simp only [Nat.zero_mul, List.replicate_zero, List.nil_append]
    have h1 : mvTM.run 1 ⟨(8 : Fin Kmv), oo :: [zz], zz,
          List.replicate b oo ++ zz :: []⟩
        = ⟨(9 : Fin Kmv), [zz], oo,
            zz :: (List.replicate b oo ++ zz :: [])⟩ :=
      mv_s8 oo [zz] _
    have h2 : mvTM.run 1 ⟨(9 : Fin Kmv), [zz], oo,
          zz :: (List.replicate b oo ++ zz :: [])⟩
        = ⟨(10 : Fin Kmv), [zz], oo,
            zz :: (List.replicate b oo ++ zz :: [])⟩ :=
      mv_s9o _ _
    have h3 : mvTM.run 1 ⟨(10 : Fin Kmv), [zz], oo,
          zz :: (List.replicate b oo ++ zz :: [])⟩
        = ⟨(11 : Fin Kmv), [], zz,
            oo :: (zz :: (List.replicate b oo ++ zz :: []))⟩ :=
      mv_s10 zz [] _
    have h4 : mvTM.run 1 ⟨(11 : Fin Kmv), [], zz,
          oo :: (zz :: (List.replicate b oo ++ zz :: []))⟩
        = ⟨(26 : Fin Kmv), [], zz,
            oo :: (zz :: (List.replicate b oo ++ zz :: []))⟩ :=
      mv_s11z [] _
    rw [show 0 + 4 = 1 + (1 + (1 + 1)) by omega, TM.run_add, h1, TM.run_add, h2,
      TM.run_add, h3, h4]
  · -- `a ≥ 2`：`s8 → w9(a-1) → s10 → 26`
    have h1 : mvTM.run 1 ⟨(8 : Fin Kmv), List.replicate (n + 1) none ++ (oo :: [zz]), zz,
          List.replicate b oo ++ zz :: List.replicate ((n + 1) * b) oo⟩
        = ⟨(9 : Fin Kmv), List.replicate n none ++ (oo :: [zz]), none,
            zz :: (List.replicate b oo ++ zz :: List.replicate ((n + 1) * b) oo)⟩ := by
      rw [show List.replicate (n + 1) none = none :: List.replicate n none from rfl,
        List.cons_append]
      exact mv_s8 none _ _
    have h2 : mvTM.run (n + 2) ⟨(9 : Fin Kmv), List.replicate n none ++ (oo :: [zz]), none,
          zz :: (List.replicate b oo ++ zz :: List.replicate ((n + 1) * b) oo)⟩
        = ⟨(10 : Fin Kmv), [zz], oo,
            List.replicate (n + 1) none ++
              (zz :: (List.replicate b oo ++ zz :: List.replicate ((n + 1) * b) oo))⟩ :=
      mv_w9 (n + 1) (by omega) [zz]
        (zz :: (List.replicate b oo ++ zz :: List.replicate ((n + 1) * b) oo))
    have h3 : mvTM.run 1 ⟨(10 : Fin Kmv), [zz], oo,
          List.replicate (n + 1) none ++
            (zz :: (List.replicate b oo ++ zz :: List.replicate ((n + 1) * b) oo))⟩
        = ⟨(11 : Fin Kmv), [], zz,
            oo :: (List.replicate (n + 1) none ++
              (zz :: (List.replicate b oo ++ zz :: List.replicate ((n + 1) * b) oo)))⟩ :=
      mv_s10 zz [] _
    have h4 : mvTM.run 1 ⟨(11 : Fin Kmv), [], zz,
          oo :: (List.replicate (n + 1) none ++
            (zz :: (List.replicate b oo ++ zz :: List.replicate ((n + 1) * b) oo)))⟩
        = ⟨(26 : Fin Kmv), [], zz,
            oo :: (List.replicate (n + 1) none ++
              (zz :: (List.replicate b oo ++ zz :: List.replicate ((n + 1) * b) oo)))⟩ :=
      mv_s11z [] _
    rw [show n + 1 + 4 = 1 + ((n + 2) + (1 + 1)) by omega, TM.run_add, h1, TM.run_add, h2,
      TM.run_add, h3, h4]

/-- 外环整段：`8 → 26`（收尾入口），`loopCost 0 (a-1) b + (a+3)` 步（`a ≥ 1`）。 -/
theorem mv_outer (a b : ℕ) (ha : 1 ≤ a) :
    mvTM.run (loopCost 0 (a - 1) b + (a + 3))
      ⟨(8 : Fin Kmv), List.replicate a oo ++ [zz], zz, List.replicate b oo ++ zz :: []⟩
      = ⟨(26 : Fin Kmv), [], zz,
          oo :: (List.replicate (a - 1) none ++
            zz :: (List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo))⟩ := by
  have h1 : mvTM.run (loopCost 0 (a - 1) b)
        ⟨(8 : Fin Kmv), List.replicate a oo ++ [zz], zz, List.replicate b oo ++ zz :: []⟩
      = ⟨(8 : Fin Kmv), List.replicate (a - 1) none ++ (oo :: [zz]), zz,
          List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo⟩ := by
    have h := mv_loop b 0 a (a - 1)
      (le_of_eq (Nat.sub_add_cancel (by omega : 1 ≤ a)))
    have hsub : a - (a - 1) = 1 := Nat.sub_sub_self ha
    rw [hsub, Nat.zero_add, Nat.zero_mul, List.replicate_zero] at h
    simpa using h
  have h2 := mv_handoff a b ha
  rw [TM.run_add, h1, h2]

/-! ### 收尾段（`26`–`38`）

入口形状（实测）：`⟨26, [], zz, 1 :: none^{a-1} ++ zz :: 1^b ++ zz :: 1^{(a-1)b}⟩`。
本段：把 a 段还原成全 `1`（`27` 边走边写）→ 右行到 b 段后闸格写 `1`（`30`）→
右行到积区尽头、抹掉最后一格（`33`）→ 左行回最左 `Z` 接受（`36`）。
-/

/-- `state 26`：右一步进 `state 27`。 -/
theorem mv_s26 (L : List (Option Bool)) (h h' : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(26 : Fin Kmv), L, h, h' :: t⟩ = ⟨(27 : Fin Kmv), h :: L, h', t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 27`（头在 `1` 上）：右一步仍停在 `state 27`（该格仍是 `1`）。 -/
theorem mv_s27o (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(27 : Fin Kmv), L, oo, h :: t⟩ = ⟨(27 : Fin Kmv), oo :: L, h, t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 27` 右行把 `none`（`i` 个）改写成 `1`，到闸 `Z` 进 `state 28`：`i + 2` 步。 -/
theorem mv_w27 (i : ℕ) (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(27 : Fin Kmv), L, none, List.replicate i none ++ zz :: R⟩
      = ⟨(28 : Fin Kmv), List.replicate (i + 1) oo ++ L, zz, R⟩ := by
  induction i generalizing L with
  | zero =>
    have h1 : mvTM.step ⟨(27 : Fin Kmv), L, none, zz :: R⟩
        = ⟨(27 : Fin Kmv), oo :: L, zz, R⟩ := by
      simp [TM.step, TM.halted, mvTM_δ27_ne (by decide : (none : Option Bool) ≠ zz), mvTM, TM.move]
    have h2 : mvTM.step ⟨(27 : Fin Kmv), oo :: L, zz, R⟩
        = ⟨(28 : Fin Kmv), oo :: L, zz, R⟩ := by
      simp [TM.step, TM.halted, mvTM_δ27_zz, mvTM, TM.move]
    simp only [List.replicate_zero, List.nil_append]
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega, TM.run_add, run_one, run_one, h1, h2]
    simp [List.replicate_one]
  | succ i ih =>
    have h1 : mvTM.step ⟨(27 : Fin Kmv), L, none, List.replicate (i + 1) none ++ zz :: R⟩
        = ⟨(27 : Fin Kmv), oo :: L, none, List.replicate i none ++ zz :: R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      simp [TM.step, TM.halted, mvTM_δ27_ne (by decide : (none : Option Bool) ≠ zz), mvTM, TM.move]
    rw [show (i + 1) + 2 = 1 + (i + 2) by omega, TM.run_add, run_one, h1, ih (oo :: L)]
    rw [show List.replicate (i + 1 + 1) (oo : Option Bool) ++ L
          = List.replicate (i + 1) oo ++ oo :: L by
        rw [List.replicate_succ, List.cons_append, cons_replicate_append]]

/-- `state 27`（`i = 0`：头已在闸 `Z` 上）：一步进 `state 28`。 -/
theorem mv_s27z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(27 : Fin Kmv), L, zz, R⟩ = ⟨(28 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 28`：右一步进 `state 29`。 -/
theorem mv_s28 (L : List (Option Bool)) (h h' : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(28 : Fin Kmv), L, h, h' :: t⟩ = ⟨(29 : Fin Kmv), h :: L, h', t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 29` 右行扫 b 段 `1`（`i` 个）到 `b` 格（`b ≠ 1`）进 `state 30`：`i + 2` 步。 -/
theorem mv_w29 (i : ℕ) (L : List (Option Bool)) (b : Option Bool) (hb : b ≠ oo)
    (R : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(29 : Fin Kmv), L, oo, List.replicate i oo ++ b :: R⟩
      = ⟨(30 : Fin Kmv), List.replicate (i + 1) oo ++ L, b, R⟩ :=
  run_walkRw (M := mvTM) (29 : Fin Kmv) (30 : Fin Kmv) oo oo
    (by decide) (by decide) mvTM_δ29_oo (fun g hg => mvTM_δ29_ne hg) i L b R hb

/-- `state 29`（`b = 0`：头已在闸 `Z` 上，b 段为空）：一步进 `state 30`。边界件。 -/
theorem mv_s29z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(29 : Fin Kmv), L, zz, R⟩ = ⟨(30 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 30`：在闸格写 `1`，右一步进 `state 31`。 -/
theorem mv_s30 (L : List (Option Bool)) (h h' : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(30 : Fin Kmv), L, h, h' :: t⟩ = ⟨(31 : Fin Kmv), oo :: L, h', t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 31` 右行扫积区 `1`（`i` 个）到 `b` 格（`b ≠ 1`）进 `state 32`：`i + 2` 步。 -/
theorem mv_w31 (i : ℕ) (L : List (Option Bool)) (b : Option Bool) (hb : b ≠ oo)
    (R : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(31 : Fin Kmv), L, oo, List.replicate i oo ++ b :: R⟩
      = ⟨(32 : Fin Kmv), List.replicate (i + 1) oo ++ L, b, R⟩ :=
  run_walkRw (M := mvTM) (31 : Fin Kmv) (32 : Fin Kmv) oo oo
    (by decide) (by decide) mvTM_δ31_oo (fun g hg => mvTM_δ31_ne hg) i L b R hb

/-- `state 32`：左一步进 `state 33`。 -/
theorem mv_s32 (h : Option Bool) (L : List (Option Bool)) (h' : Option Bool)
    (R : List (Option Bool)) :
    mvTM.run 1 ⟨(32 : Fin Kmv), h :: L, h', R⟩ = ⟨(33 : Fin Kmv), L, h, h' :: R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 33`：把当前格抹成空白，左一步进 `state 34`。 -/
theorem mv_s33 (h : Option Bool) (L : List (Option Bool)) (h' : Option Bool)
    (R : List (Option Bool)) :
    mvTM.run 1 ⟨(33 : Fin Kmv), h :: L, h', R⟩ = ⟨(34 : Fin Kmv), L, h, none :: R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 34` 左行扫积区 `1`（`i` 个）到 `b` 格（`b ≠ 1`）进 `state 35`：`i + 2` 步。 -/
theorem mv_w34 (i : ℕ) (b : Option Bool) (hb : b ≠ oo) (L' : List (Option Bool))
    (R : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(34 : Fin Kmv), List.replicate i oo ++ b :: L', oo, R⟩
      = ⟨(35 : Fin Kmv), L', b, List.replicate (i + 1) oo ++ R⟩ :=
  run_walkLw (M := mvTM) (34 : Fin Kmv) (35 : Fin Kmv) oo oo
    (by decide) (by decide) mvTM_δ34_oo (fun g hg => mvTM_δ34_ne hg) i L' b R hb

/-- `state 34`（`b = 0`：头已在 `Z` 上，积区为空）：一步进 `state 35`。边界件。 -/
theorem mv_s34z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(34 : Fin Kmv), L, zz, R⟩ = ⟨(35 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 35`：左一步进 `state 36`。 -/
theorem mv_s35 (h : Option Bool) (L : List (Option Bool)) (h' : Option Bool)
    (t : List (Option Bool)) :
    mvTM.run 1 ⟨(35 : Fin Kmv), h :: L, h', t⟩ = ⟨(36 : Fin Kmv), L, h, h' :: t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 36` 左行扫 a 段 `1`（`i` 个）到最左 `Z`，**接受**：`i + 2` 步。 -/
theorem mv_w36 (i : ℕ) (b : Option Bool) (hb : b ≠ oo) (L' : List (Option Bool))
    (R : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(36 : Fin Kmv), List.replicate i oo ++ b :: L', oo, R⟩
      = ⟨(44 : Fin Kmv), L', b, List.replicate (i + 1) oo ++ R⟩ :=
  run_walkLw (M := mvTM) (36 : Fin Kmv) (44 : Fin Kmv) oo oo
    (by decide) (by decide) mvTM_δ36_oo (fun g hg => mvTM_δ36_ne hg) i L' b R hb

/-- `state 27` 右行把**任意**非 `Z` 前缀（`pre`）全改写成 `1`，到闸 `Z` 进 `state 28`：
`pre.length + 2` 步。（收尾段入口第一格是 `1`，不能套 `mv_w27`，用这条。） -/
theorem mv_w27g (pre : List (Option Bool)) :
    (∀ g ∈ pre, g ≠ zz) →
    ∀ (L R : List (Option Bool)) (h : Option Bool), h ≠ zz →
    mvTM.run (pre.length + 2) ⟨(27 : Fin Kmv), L, h, pre ++ zz :: R⟩
      = ⟨(28 : Fin Kmv), List.replicate (pre.length + 1) oo ++ L, zz, R⟩ := by
  induction pre with
  | nil =>
    intro _ L R h hh
    simp only [List.nil_append, List.length_nil]
    have h1 : mvTM.step ⟨(27 : Fin Kmv), L, h, zz :: R⟩
        = ⟨(27 : Fin Kmv), oo :: L, zz, R⟩ := by
      simp [TM.step, TM.halted, mvTM, TM.move, hh]
    have h2 : mvTM.step ⟨(27 : Fin Kmv), oo :: L, zz, R⟩
        = ⟨(28 : Fin Kmv), oo :: L, zz, R⟩ := by
      simp [TM.step, TM.halted, mvTM, TM.move]
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega, TM.run_add, run_one, run_one, h1, h2]
    simp
  | cons g gs ih =>
    intro hpre L R h hh
    have hg : g ≠ zz := hpre g (by simp)
    have hpre' : ∀ x ∈ gs, x ≠ zz := fun x hx => hpre x (List.mem_cons_of_mem g hx)
    have h1 : mvTM.step ⟨(27 : Fin Kmv), L, h, g :: gs ++ zz :: R⟩
        = ⟨(27 : Fin Kmv), oo :: L, g, gs ++ zz :: R⟩ := by
      simp [TM.step, TM.halted, mvTM, TM.move, hh]
    rw [show (g :: gs : List (Option Bool)).length + 2 = 1 + (gs.length + 2) by
        simp only [List.length_cons]; omega,
      TM.run_add, run_one, h1, ih hpre' (oo :: L) R g hg]
    rw [show List.replicate ((g :: gs : List (Option Bool)).length + 1) (oo : Option Bool) ++ L
          = List.replicate (gs.length + 1) oo ++ oo :: L by
        rw [List.length_cons, List.replicate_succ, List.cons_append, cons_replicate_append]]

/-- `state 30`（右边已是空白，积区为空）：在闸格写 `1`，右一步进 `state 31`。 -/
theorem mv_s30z (L : List (Option Bool)) (h : Option Bool) :
    mvTM.run 1 ⟨(30 : Fin Kmv), L, h, []⟩ = ⟨(31 : Fin Kmv), oo :: L, none, []⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 31`（头已在空白上）：一步进 `state 32`。 -/
theorem mv_s31z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(31 : Fin Kmv), L, none, R⟩ = ⟨(32 : Fin Kmv), L, none, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ31_ne (by decide : (none : Option Bool) ≠ oo), mvTM, TM.move]

/-! ### 串接：`mv_tail`（收尾段整段一步到位，`26 → 44`）

入口：`⟨26, [], zz, 1 :: none^{a-1} ++ zz :: 1^b ++ zz :: 1^{(a-1)b}⟩`，
出口：`⟨44, [], zz, 1^a ++ zz :: 1^{ab} ++ [none, none]⟩`。
步数闭式：`tailCost a b = 2·(a·b) + 2·a + 11`（`a ≥ 1`、`b ≥ 1`）。
-/

/-- 收尾段总步数闭式（`a ≥ 1`、`b ≥ 1`）：`2·(a·b) + 2·a + 11`。 -/
def tailCost (a b : ℕ) : ℕ := 2 * (a * b) + 2 * a + 11

/-- 收尾段 `a = 1` 支（`b ≥ 1`）：`2·b + 13` 步。 -/
theorem mv_tail_a1 (b : ℕ) (hb : 1 ≤ b) :
    mvTM.run (2 * b + 13)
      ⟨(26 : Fin Kmv), [], zz, oo :: zz :: (List.replicate b oo ++ zz :: [])⟩
      = ⟨(44 : Fin Kmv), [], zz, oo :: zz :: (List.replicate b oo ++ [none, none])⟩ := by
  have h1 : mvTM.run 1 ⟨(26 : Fin Kmv), [], zz, oo :: zz :: (List.replicate b oo ++ zz :: [])⟩
      = ⟨(27 : Fin Kmv), [zz], oo, zz :: (List.replicate b oo ++ zz :: [])⟩ :=
    mv_s26 [] zz oo (zz :: (List.replicate b oo ++ zz :: []))
  have h2 : mvTM.run 2 ⟨(27 : Fin Kmv), [zz], oo, zz :: (List.replicate b oo ++ zz :: [])⟩
      = ⟨(28 : Fin Kmv), List.replicate 1 oo ++ [zz], zz, List.replicate b oo ++ zz :: []⟩ := by
    simpa using mv_w27g [] (by simp) [zz] (List.replicate b oo ++ zz :: []) oo (by decide)
  have h3 : mvTM.run 1 ⟨(28 : Fin Kmv), List.replicate 1 oo ++ [zz], zz,
        List.replicate b oo ++ zz :: []⟩
      = ⟨(29 : Fin Kmv), zz :: (List.replicate 1 oo ++ [zz]), oo,
          List.replicate (b - 1) oo ++ zz :: []⟩ := by
    rw [rep_succ_cons hb oo (zz :: [])]
    exact mv_s28 (List.replicate 1 oo ++ [zz]) zz oo (List.replicate (b - 1) oo ++ zz :: [])
  have h4 : mvTM.run (b + 1)
        ⟨(29 : Fin Kmv), zz :: (List.replicate 1 oo ++ [zz]), oo,
          List.replicate (b - 1) oo ++ zz :: []⟩
      = ⟨(30 : Fin Kmv), List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz])), zz, []⟩ := by
    have h := mv_w29 (b - 1) (zz :: (List.replicate 1 oo ++ [zz])) zz (by decide) []
    rwa [show b - 1 + 2 = b + 1 by omega, show b - 1 + 1 = b by omega] at h
  have h5 : mvTM.run 1 ⟨(30 : Fin Kmv),
        List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz])), zz, []⟩
      = ⟨(31 : Fin Kmv), oo :: (List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz]))),
          none, []⟩ :=
    mv_s30z (List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz]))) zz
  have h6 : mvTM.run 1 ⟨(31 : Fin Kmv),
        oo :: (List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz]))), none, []⟩
      = ⟨(32 : Fin Kmv),
          oo :: (List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz]))), none, []⟩ :=
    mv_s31z _ []
  have h7 : mvTM.run 1 ⟨(32 : Fin Kmv),
        oo :: (List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz]))), none, []⟩
      = ⟨(33 : Fin Kmv), List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz])), oo,
          none :: []⟩ :=
    mv_s32 oo (List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz]))) none []
  have h8 : mvTM.run 1 ⟨(33 : Fin Kmv),
        List.replicate b oo ++ (zz :: (List.replicate 1 oo ++ [zz])), oo, none :: []⟩
      = ⟨(34 : Fin Kmv),
          List.replicate (b - 1) oo ++ (zz :: (List.replicate 1 oo ++ [zz])), oo,
          none :: none :: []⟩ := by
    rw [rep_succ_cons hb oo (zz :: (List.replicate 1 oo ++ [zz]))]
    exact mv_s33 oo (List.replicate (b - 1) oo ++ (zz :: (List.replicate 1 oo ++ [zz]))) oo
      (none :: [])
  have h9 : mvTM.run (b + 1) ⟨(34 : Fin Kmv),
        List.replicate (b - 1) oo ++ (zz :: (List.replicate 1 oo ++ [zz])), oo, none :: none :: []⟩
      = ⟨(35 : Fin Kmv), List.replicate 1 oo ++ [zz], zz,
          List.replicate b oo ++ (none :: none :: [])⟩ := by
    have h := mv_w34 (b - 1) zz (by decide) (List.replicate 1 oo ++ [zz]) (none :: none :: [])
    rwa [show b - 1 + 2 = b + 1 by omega, show b - 1 + 1 = b by omega] at h
  have h10 : mvTM.run 1 ⟨(35 : Fin Kmv), List.replicate 1 oo ++ [zz], zz,
        List.replicate b oo ++ (none :: none :: [])⟩
      = ⟨(36 : Fin Kmv), [zz], oo, zz :: (List.replicate b oo ++ (none :: none :: []))⟩ :=
    mv_s35 oo [zz] zz (List.replicate b oo ++ (none :: none :: []))
  have h11 : mvTM.run 2 ⟨(36 : Fin Kmv), [zz], oo,
        zz :: (List.replicate b oo ++ (none :: none :: []))⟩
      = ⟨(44 : Fin Kmv), [], zz, oo :: zz :: (List.replicate b oo ++ (none :: none :: []))⟩ := by
    simpa using mv_w36 0 zz (by decide) []
      (zz :: (List.replicate b oo ++ (none :: none :: [])))
  rw [show 2 * b + 13
      = 1 + (2 + (1 + ((b + 1) + (1 + (1 + (1 + (1 + ((b + 1) + (1 + 2))))))))) by omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, TM.run_add, h5,
    TM.run_add, h6, TM.run_add, h7, TM.run_add, h8, TM.run_add, h9, TM.run_add, h10, h11]

/-- `replicate n x` 的长度非零时拆成 `cons`（`rep_succ_cons` 的 `S = []` 形式）。 -/
theorem rep_eq_cons {n : ℕ} (hn : 1 ≤ n) (x : Option Bool) :
    List.replicate n x = x :: List.replicate (n - 1) x := by
  rw [← List.append_nil (List.replicate n x), rep_succ_cons hn x [], List.append_nil]

/-- `32 → 33 → 34` 复合件：左行两格，把当前格抹成空白。 -/
theorem mv_s32_33 (h h' : Option Bool) (L R : List (Option Bool)) (g : Option Bool) :
    mvTM.run 2 ⟨(32 : Fin Kmv), h :: h' :: L, g, R⟩
      = ⟨(34 : Fin Kmv), L, h', none :: g :: R⟩ := by
  have hs32 := mv_s32 h (h' :: L) g R
  have hs33 := mv_s33 h' L h (g :: R)
  rw [show 2 = 1 + 1 from rfl, TM.run_add, hs32, hs33]

/-- `state 31` 右行扫积区 `1`（`i` 个）直到带尾（无终结格）：`i + 2` 步进 `state 32`。 -/
theorem mv_w31_end (i : ℕ) (L : List (Option Bool)) :
    mvTM.run (i + 2) ⟨(31 : Fin Kmv), L, oo, List.replicate i oo⟩
      = ⟨(32 : Fin Kmv), List.replicate (i + 1) oo ++ L, none, []⟩ := by
  induction i generalizing L with
  | zero =>
    have h1 : mvTM.step ⟨(31 : Fin Kmv), L, oo, []⟩
        = ⟨(31 : Fin Kmv), oo :: L, none, []⟩ := by
      simp [TM.step, TM.halted, mvTM_δ31_oo, mvTM, TM.move]
    have h2 : mvTM.step ⟨(31 : Fin Kmv), oo :: L, none, []⟩
        = ⟨(32 : Fin Kmv), oo :: L, none, []⟩ := by
      simp [TM.step, TM.halted, mvTM_δ31_ne (by decide : (none : Option Bool) ≠ oo), mvTM,
        TM.move]
    simp only [List.replicate_zero, List.nil_append]
    rw [show (0 : ℕ) + 2 = 1 + 1 from rfl, TM.run_add, run_one, run_one, h1, h2]
    simp [List.replicate_one]
  | succ i ih =>
    have h1 : mvTM.step ⟨(31 : Fin Kmv), L, oo, List.replicate (i + 1) oo⟩
        = ⟨(31 : Fin Kmv), oo :: L, oo, List.replicate i oo⟩ := by
      rw [List.replicate_succ]
      simp [TM.step, TM.halted, mvTM_δ31_oo, mvTM, TM.move]
    rw [show (i + 1) + 2 = 1 + (i + 2) by omega, TM.run_add, run_one, h1, ih (oo :: L)]
    rw [show List.replicate (i + 1 + 1) (oo : Option Bool) ++ L
          = List.replicate (i + 1) oo ++ oo :: L by
        rw [List.replicate_succ, List.cons_append, cons_replicate_append]]

/-- 收尾段 `a ≥ 2`、`b ≥ 1` 支。 -/
theorem mv_tail_ge2 (a b : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    mvTM.run (tailCost a b)
      ⟨(26 : Fin Kmv), [], zz,
        oo :: (List.replicate (a - 1) none ++
          zz :: (List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo))⟩
      = ⟨(44 : Fin Kmv), [], zz,
          List.replicate a oo ++ zz :: (List.replicate (a * b) oo ++ [none, none])⟩ := by
  have ha1 : (a - 1) + 1 = a := by omega
  have hab : a * b = (a - 1) * b + b := by
    have h : (a - 1 + 1) * b = (a - 1) * b + b := Nat.succ_mul (a - 1) b
    rwa [ha1] at h
  have hN : 1 ≤ (a - 1) * b := Nat.mul_pos (by omega) hb
  have h1 : mvTM.run 1
      ⟨(26 : Fin Kmv), [], zz,
        oo :: (List.replicate (a - 1) none ++
          zz :: (List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo))⟩
      = ⟨(27 : Fin Kmv), [zz], oo,
          List.replicate (a - 1) none ++
            zz :: (List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo)⟩ :=
    mv_s26 [] zz oo
      (List.replicate (a - 1) none ++
        zz :: (List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo))
  have h2 : mvTM.run (a + 1)
      ⟨(27 : Fin Kmv), [zz], oo,
        List.replicate (a - 1) none ++
          zz :: (List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo)⟩
      = ⟨(28 : Fin Kmv), List.replicate a oo ++ [zz], zz,
          List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo⟩ := by
    have h := mv_w27g (List.replicate (a - 1) none)
      (fun g hg => by rw [mem_replicate_none hg]; decide)
      [zz] (List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo) oo (by decide)
    rwa [show (List.replicate (a - 1) none).length + 2 = a + 1 by
          simp only [List.length_replicate]; omega,
        show (List.replicate (a - 1) none).length + 1 = a by
          simp only [List.length_replicate]; omega] at h
  have h3 : mvTM.run 1
      ⟨(28 : Fin Kmv), List.replicate a oo ++ [zz], zz,
        List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo⟩
      = ⟨(29 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), oo,
          List.replicate (b - 1) oo ++ zz :: List.replicate ((a - 1) * b) oo⟩ := by
    rw [rep_succ_cons hb oo (zz :: List.replicate ((a - 1) * b) oo)]
    exact mv_s28 (List.replicate a oo ++ [zz]) zz oo
      (List.replicate (b - 1) oo ++ zz :: List.replicate ((a - 1) * b) oo)
  have h4 : mvTM.run (b + 1)
      ⟨(29 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), oo,
        List.replicate (b - 1) oo ++ zz :: List.replicate ((a - 1) * b) oo⟩
      = ⟨(30 : Fin Kmv), List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz])), zz,
          List.replicate ((a - 1) * b) oo⟩ := by
    have h := mv_w29 (b - 1) (zz :: (List.replicate a oo ++ [zz])) zz (by decide)
      (List.replicate ((a - 1) * b) oo)
    rwa [show b - 1 + 2 = b + 1 by omega, show b - 1 + 1 = b by omega] at h
  have h5 : mvTM.run 1
      ⟨(30 : Fin Kmv), List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz])), zz,
        List.replicate ((a - 1) * b) oo⟩
      = ⟨(31 : Fin Kmv),
          oo :: (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz]))), oo,
          List.replicate (((a - 1) * b) - 1) oo⟩ := by
    rw [rep_eq_cons hN oo]
    exact mv_s30 (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz]))) zz oo
      (List.replicate (((a - 1) * b) - 1) oo)
  have h6 : mvTM.run (((a - 1) * b - 1) + 2)
      ⟨(31 : Fin Kmv),
        oo :: (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz]))), oo,
        List.replicate (((a - 1) * b) - 1) oo⟩
      = ⟨(32 : Fin Kmv),
          List.replicate ((a - 1) * b) oo ++
            (oo :: (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz])))), none, []⟩ := by
    have h := mv_w31_end (((a - 1) * b) - 1)
      (oo :: (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz]))))
    rwa [show ((a - 1) * b - 1) + 1 = (a - 1) * b by omega] at h
  have h7 : mvTM.run 2
      ⟨(32 : Fin Kmv),
        List.replicate ((a - 1) * b) oo ++
          (oo :: (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz])))), none, []⟩
      = ⟨(34 : Fin Kmv),
          List.replicate ((a - 1) * b - 1) oo ++
            (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz]))), oo,
          none :: none :: []⟩ := by
    rw [rep_succ_cons hN oo
        (oo :: (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz])))),
      ← cons_replicate_append (((a - 1) * b) - 1) oo
        (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz])))]
    exact mv_s32_33 oo oo
      (List.replicate (((a - 1) * b) - 1) oo ++
        (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz])))) [] none
  have h8 : mvTM.run ((((a - 1) * b - 1) + b) + 2)
      ⟨(34 : Fin Kmv),
        List.replicate ((a - 1) * b - 1) oo ++
          (List.replicate b oo ++ (zz :: (List.replicate a oo ++ [zz]))), oo,
        none :: none :: []⟩
      = ⟨(35 : Fin Kmv), List.replicate a oo ++ [zz], zz,
          List.replicate (a * b) oo ++ (none :: none :: [])⟩ := by
    have h := mv_w34 (((a - 1) * b - 1) + b) zz (by decide) (List.replicate a oo ++ [zz])
      (none :: none :: [])
    rw [show (((a - 1) * b - 1) + b) + 1 = a * b by omega] at h
    rw [← List.append_assoc, ← List.replicate_add (((a - 1) * b) - 1) b oo]
    exact h
  have h9 : mvTM.run 1
      ⟨(35 : Fin Kmv), List.replicate a oo ++ [zz], zz,
        List.replicate (a * b) oo ++ (none :: none :: [])⟩
      = ⟨(36 : Fin Kmv), List.replicate (a - 1) oo ++ [zz], oo,
          zz :: (List.replicate (a * b) oo ++ (none :: none :: []))⟩ := by
    rw [rep_succ_cons (by omega : 1 ≤ a) oo [zz]]
    exact mv_s35 oo (List.replicate (a - 1) oo ++ [zz]) zz
      (List.replicate (a * b) oo ++ (none :: none :: []))
  have h10 : mvTM.run (a + 1)
      ⟨(36 : Fin Kmv), List.replicate (a - 1) oo ++ [zz], oo,
        zz :: (List.replicate (a * b) oo ++ (none :: none :: []))⟩
      = ⟨(44 : Fin Kmv), [], zz,
          List.replicate a oo ++ zz :: (List.replicate (a * b) oo ++ (none :: none :: []))⟩ := by
    have h := mv_w36 (a - 1) zz (by decide) []
      (zz :: (List.replicate (a * b) oo ++ (none :: none :: [])))
    rwa [show a - 1 + 2 = a + 1 by omega, show a - 1 + 1 = a by omega] at h
  rw [show tailCost a b
      = 1 + ((a + 1) + (1 + ((b + 1) + (1 + ((((a - 1) * b - 1) + 2) + (2 + (((((a - 1) * b - 1) + b) + 2) + (1 + (a + 1))))))))) by
        simp only [tailCost, hab]; omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, TM.run_add, h5,
    TM.run_add, h6, TM.run_add, h7, TM.run_add, h8, TM.run_add, h9, h10]

/-- 收尾段 `b = 0` 支（`a ≥ 1`，积区为空）：`2a + 11` 步。

入口 `1 :: none^{a-1} ++ zz :: zz :: []`：`29` 直接落在第二个 `zz` 上（用 `mv_s29z`），
`30/31` 走到带尾（`mv_s30z`/`mv_s31z`），`32–33` 抹格后头在 `zz` 上（用 `mv_s34z`），
最后 `s35 → w36` 回到最左 `Z`。 -/
theorem mv_tail_b0 (a : ℕ) (ha : 1 ≤ a) :
    mvTM.run (tailCost a 0)
      ⟨(26 : Fin Kmv), [], zz, oo :: (List.replicate (a - 1) none ++ zz :: zz :: [])⟩
      = ⟨(44 : Fin Kmv), [], zz, List.replicate a oo ++ zz :: [none, none]⟩ := by
  have h1 : mvTM.run 1 ⟨(26 : Fin Kmv), [], zz,
        oo :: (List.replicate (a - 1) none ++ zz :: zz :: [])⟩
      = ⟨(27 : Fin Kmv), [zz], oo, List.replicate (a - 1) none ++ zz :: zz :: []⟩ :=
    mv_s26 [] zz oo (List.replicate (a - 1) none ++ zz :: zz :: [])
  have h2 : mvTM.run (a + 1) ⟨(27 : Fin Kmv), [zz], oo,
        List.replicate (a - 1) none ++ zz :: zz :: []⟩
      = ⟨(28 : Fin Kmv), List.replicate a oo ++ [zz], zz, [zz]⟩ := by
    have h := mv_w27g (List.replicate (a - 1) none)
      (fun g hg => by
        have hg' := mem_replicate_none hg
        rw [hg']
        exact (by decide : (none : Option Bool) ≠ zz))
      [zz] [zz] oo (by decide)
    rwa [show (List.replicate (a - 1) none : List (Option Bool)).length + 2 = a + 1 by
        simp [List.length_replicate]; omega,
      show (List.replicate (a - 1) none : List (Option Bool)).length + 1 = a by
        simp [List.length_replicate]; omega] at h
  have h3 : mvTM.run 1 ⟨(28 : Fin Kmv), List.replicate a oo ++ [zz], zz, [zz]⟩
      = ⟨(29 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), zz, []⟩ :=
    mv_s28 (List.replicate a oo ++ [zz]) zz zz []
  have h4 : mvTM.run 1 ⟨(29 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), zz, []⟩
      = ⟨(30 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), zz, []⟩ :=
    mv_s29z _ []
  have h5 : mvTM.run 1 ⟨(30 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), zz, []⟩
      = ⟨(31 : Fin Kmv), oo :: (zz :: (List.replicate a oo ++ [zz])), none, []⟩ :=
    mv_s30z _ zz
  have h6 : mvTM.run 1 ⟨(31 : Fin Kmv), oo :: (zz :: (List.replicate a oo ++ [zz])), none, []⟩
      = ⟨(32 : Fin Kmv), oo :: (zz :: (List.replicate a oo ++ [zz])), none, []⟩ :=
    mv_s31z _ []
  have h7 : mvTM.run 1 ⟨(32 : Fin Kmv), oo :: (zz :: (List.replicate a oo ++ [zz])), none, []⟩
      = ⟨(33 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), oo, none :: []⟩ :=
    mv_s32 oo (zz :: (List.replicate a oo ++ [zz])) none []
  have h8 : mvTM.run 1 ⟨(33 : Fin Kmv), zz :: (List.replicate a oo ++ [zz]), oo, none :: []⟩
      = ⟨(34 : Fin Kmv), List.replicate a oo ++ [zz], zz, none :: none :: []⟩ :=
    mv_s33 zz (List.replicate a oo ++ [zz]) oo [none]
  have h9 : mvTM.run 1 ⟨(34 : Fin Kmv), List.replicate a oo ++ [zz], zz,
        none :: none :: []⟩
      = ⟨(35 : Fin Kmv), List.replicate a oo ++ [zz], zz, none :: none :: []⟩ :=
    mv_s34z _ [none, none]
  have h10 : mvTM.run 1 ⟨(35 : Fin Kmv), List.replicate a oo ++ [zz], zz,
        none :: none :: []⟩
      = ⟨(36 : Fin Kmv), List.replicate (a - 1) oo ++ [zz], oo,
          zz :: (none :: none :: [])⟩ := by
    rw [rep_eq_cons ha oo, List.cons_append]
    exact mv_s35 oo (List.replicate (a - 1) oo ++ [zz]) zz (none :: none :: [])
  have h11 : mvTM.run (a + 1) ⟨(36 : Fin Kmv), List.replicate (a - 1) oo ++ [zz], oo,
        zz :: (none :: none :: [])⟩
      = ⟨(44 : Fin Kmv), [], zz, List.replicate a oo ++ zz :: (none :: none :: [])⟩ := by
    have h := mv_w36 (a - 1) zz (by decide) [] (zz :: (none :: none :: []))
    rwa [show a - 1 + 2 = a + 1 by omega, show a - 1 + 1 = a by omega] at h
  rw [show tailCost a 0 = 1 + ((a + 1) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (a + 1)))))))))) by
        simp only [tailCost, Nat.mul_zero]; omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, TM.run_add, h5,
    TM.run_add, h6, TM.run_add, h7, TM.run_add, h8, TM.run_add, h9, TM.run_add, h10, h11]

/-- 收尾段整段：`26 → 44`，`tailCost a b` 步（`a ≥ 1`，`b ≥ 0`）。 -/
theorem mv_tail (a b : ℕ) (ha : 1 ≤ a) :
    mvTM.run (tailCost a b)
      ⟨(26 : Fin Kmv), [], zz,
        oo :: (List.replicate (a - 1) none ++
          zz :: (List.replicate b oo ++ zz :: List.replicate ((a - 1) * b) oo))⟩
      = ⟨(44 : Fin Kmv), [], zz,
          List.replicate a oo ++ zz :: (List.replicate (a * b) oo ++ [none, none])⟩ := by
  rcases b with _ | b
  · simpa using mv_tail_b0 a ha
  · rcases a with _ | _ | a'
    · omega
    · have hh : tailCost 1 (b + 1) = 2 * (b + 1) + 13 := by rw [tailCost]; omega
      rw [hh]
      simpa [Nat.zero_mul, List.replicate_one] using mv_tail_a1 (b + 1) (by omega)
    · exact mv_tail_ge2 (a' + 2) (b + 1) (by omega) (by omega)

/-! ### 整机（`8 → 44`）——外环 + 收尾 -/

/-- 从 `state 8`（已进入循环）到接受：外环 + 收尾，`a ≥ 1`。 -/
theorem mv_from8 (a b : ℕ) (ha : 1 ≤ a) :
    mvTM.run (loopCost 0 (a - 1) b + (a + 3) + tailCost a b)
      ⟨(8 : Fin Kmv), List.replicate a oo ++ [zz], zz, List.replicate b oo ++ zz :: []⟩
      = ⟨(44 : Fin Kmv), [], zz,
          List.replicate a oo ++ zz :: (List.replicate (a * b) oo ++ [none, none])⟩ := by
  have h := mv_outer a b ha
  rw [show loopCost 0 (a - 1) b + (a + 3) + tailCost a b
      = (loopCost 0 (a - 1) b + (a + 3)) + tailCost a b by omega,
    TM.run_add, h, mv_tail a b ha]

/-- **整机 `a ≥ 1` 支**：`start → accept`，`1^a Z 1^b ↦ 1^a Z 1^{ab}`（末带留两个空白）。
步数 = 序章 + 外环 + 收尾（`mv_prologue + mv_from8`）。 -/
theorem mv_run_ge1 (a b : ℕ) (ha : 1 ≤ a) :
    mvTM.run ((a + 2 * b + 6) + (loopCost 0 (a - 1) b + (a + 3) + tailCost a b))
      ⟨(0 : Fin Kmv), [], zz,
        List.replicate a oo ++ zz :: (List.replicate b oo ++ [none])⟩
      = ⟨(44 : Fin Kmv), [], zz,
          List.replicate a oo ++ zz :: (List.replicate (a * b) oo ++ [none, none])⟩ := by
  rw [TM.run_add, mv_prologue a b ha, mv_from8 a b ha]

/-! ### `a = 0` 支（`0 → 44`）

真机实测（`#eval` 逐步追踪）定形：入口 `zz Z 1^b`（最左格 + 分隔 `Z`），
出口 `zz Z 空^{b+1}`（`b` 个 `1` 与闸格全抹成空白，`1^{a·b} = 1^0` 一格不剩）。
步数 `4b + 15`。
-/

/-- `state 0`：写当前格（`Z`）、右一步，进 `state 1`。 -/
theorem mv_s0 (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(0 : Fin Kmv), L, zz, h :: t⟩ = ⟨(1 : Fin Kmv), zz :: L, h, t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 1`（头在分隔 `Z` 上，`a = 0`）：一步进 `state 3`（不改带）。 -/
theorem mv_s1z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(1 : Fin Kmv), L, zz, R⟩ = ⟨(3 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ1_ne (by decide : (zz : Option Bool) ≠ oo), mvTM, TM.move]

/-- `state 7`（`a = 0` 分支入口）：右一步进 `state 39`。 -/
theorem mv_s7 (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(7 : Fin Kmv), L, zz, h :: t⟩ = ⟨(39 : Fin Kmv), zz :: L, h, t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 39`：右一步进 `state 40`。 -/
theorem mv_s39 (L : List (Option Bool)) (h : Option Bool) (t : List (Option Bool)) :
    mvTM.run 1 ⟨(39 : Fin Kmv), L, zz, h :: t⟩ = ⟨(40 : Fin Kmv), zz :: L, h, t⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 40`（头不在 `1` 上）：抹成空白、原地进 `state 41`。 -/
theorem mv_s40ne (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(40 : Fin Kmv), L, zz, R⟩ = ⟨(41 : Fin Kmv), L, none, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ40_ne (by decide : (zz : Option Bool) ≠ oo), mvTM, TM.move]

/-- `state 9`（头在 `Z` 上，`a = 0`）：一步进 `state 10`（不改带）。 -/
theorem mv_s9z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(9 : Fin Kmv), L, zz, R⟩ = ⟨(10 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ9_ne (by decide : (zz : Option Bool) ≠ none), mvTM, TM.move]

/-- `state 10`（头在 `Z` 上，`a = 0`）：一步进 `state 7`（改写 `Z`，原地）。 -/
theorem mv_s10z (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(10 : Fin Kmv), L, zz, R⟩ = ⟨(7 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ10_ne (by decide : (zz : Option Bool) ≠ oo), mvTM, TM.move]

/-- `state 41`：左一步进 `state 42`。 -/
theorem mv_s41 (L : List (Option Bool)) (h g : Option Bool) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(41 : Fin Kmv), h :: L, g, R⟩ = ⟨(42 : Fin Kmv), L, h, g :: R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `state 42`（头在 `Z` 上）：原地进 `state 43`（不改带）。 -/
theorem mv_s42ne (L : List (Option Bool)) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(42 : Fin Kmv), L, zz, R⟩ = ⟨(43 : Fin Kmv), L, zz, R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM_δ42_ne (by decide : (zz : Option Bool) ≠ none), mvTM, TM.move]

/-- `state 43`：左一步进接受态 `44`。 -/
theorem mv_s43 (L : List (Option Bool)) (h g : Option Bool) (R : List (Option Bool)) :
    mvTM.run 1 ⟨(43 : Fin Kmv), h :: L, g, R⟩ = ⟨(44 : Fin Kmv), L, h, g :: R⟩ := by
  rw [run_one]
  simp [TM.step, TM.halted, mvTM, TM.move]

/-- `List.replicate (n + 1) x = List.replicate n x ++ [x]`。 -/
theorem replicate_add_one (n : ℕ) (x : Option Bool) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  simpa [List.replicate_one] using List.replicate_add n 1 x

/-- `state 40`：右行把 `1^j`（及其后的非 `1` 格）逐格抹成空白，`j + 2` 步进 `state 41`。 -/
theorem mv_w40 (j : ℕ) (L : List (Option Bool)) (b : Option Bool) (R : List (Option Bool))
    (hb : b ≠ oo) :
    mvTM.run (j + 2) ⟨(40 : Fin Kmv), L, oo, List.replicate j oo ++ b :: R⟩
      = ⟨(41 : Fin Kmv), List.replicate (j + 1) none ++ L, none, R⟩ := by
  induction j generalizing L with
  | zero =>
    have h1 : mvTM.step ⟨(40 : Fin Kmv), L, oo, b :: R⟩
        = ⟨(40 : Fin Kmv), none :: L, b, R⟩ := by
      simp [TM.step, TM.halted, mvTM_δ40_oo, mvTM, TM.move]
    have h2 : mvTM.step ⟨(40 : Fin Kmv), none :: L, b, R⟩
        = ⟨(41 : Fin Kmv), none :: L, none, R⟩ := by
      simp [TM.step, TM.halted, mvTM_δ40_ne hb, mvTM, TM.move, hb]
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega, TM.run_add, run_one, run_one,
      List.replicate_zero, List.nil_append, h1, h2]
    simp
  | succ j ih =>
    have h1 : mvTM.step ⟨(40 : Fin Kmv), L, oo, oo :: (List.replicate j oo ++ b :: R)⟩
        = ⟨(40 : Fin Kmv), none :: L, oo, List.replicate j oo ++ b :: R⟩ := by
      simp [TM.step, TM.halted, mvTM_δ40_oo, mvTM, TM.move]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, run_one,
      List.replicate_succ, List.cons_append, h1, ih (none :: L)]
    simp [replicate_add_one, List.append_assoc]

/-- `a = 0` 前半：`0 → 8`（头落分隔 `Z`，`a` 段为空），`2b + 6` 步。 -/
theorem mv_a0_pre (b : ℕ) (hb : 1 ≤ b) :
    mvTM.run (2 * b + 6)
      ⟨(0 : Fin Kmv), [], zz, zz :: (List.replicate b oo ++ [none])⟩
    = ⟨(8 : Fin Kmv), [zz], zz, List.replicate b oo ++ [zz]⟩ := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : mvTM.run 1 ⟨(0 : Fin Kmv), [], zz,
      zz :: (List.replicate (b' + 1) oo ++ [none])⟩
      = ⟨(1 : Fin Kmv), [zz], zz, List.replicate (b' + 1) oo ++ [none]⟩ :=
    mv_s0 [] zz (List.replicate (b' + 1) oo ++ [none])
  have h2 : mvTM.run 1 ⟨(1 : Fin Kmv), [zz], zz,
      List.replicate (b' + 1) oo ++ [none]⟩
      = ⟨(3 : Fin Kmv), [zz], zz, List.replicate (b' + 1) oo ++ [none]⟩ :=
    mv_s1z [zz] (List.replicate (b' + 1) oo ++ [none])
  have h3 : mvTM.run 1 ⟨(3 : Fin Kmv), [zz], zz,
      List.replicate (b' + 1) oo ++ [none]⟩
      = ⟨(4 : Fin Kmv), zz :: [zz], oo, List.replicate b' oo ++ [none]⟩ := by
    rw [rep_succ_cons (by omega : 1 ≤ b' + 1) oo [none]]
    exact mv_s3 [zz] oo (List.replicate b' oo ++ [none])
  have h4 : mvTM.run (b' + 2) ⟨(4 : Fin Kmv), zz :: [zz], oo,
      List.replicate b' oo ++ [none]⟩
      = ⟨(5 : Fin Kmv), List.replicate (b' + 1) oo ++ (zz :: [zz]), none, []⟩ :=
    mv_w3 b' (zz :: [zz])
  have h5 : mvTM.run 1 ⟨(5 : Fin Kmv), List.replicate (b' + 1) oo ++ zz :: [zz],
      none, []⟩
      = ⟨(6 : Fin Kmv), List.replicate b' oo ++ zz :: [zz], oo, [zz]⟩ := by
    rw [rep_succ_cons (by omega : 1 ≤ b' + 1) oo (zz :: [zz])]
    exact mv_s5 oo (List.replicate b' oo ++ zz :: [zz])
  have h6 : mvTM.run (b' + 2) ⟨(6 : Fin Kmv), List.replicate b' oo ++ zz :: [zz],
      oo, [zz]⟩
      = ⟨(8 : Fin Kmv), [zz], zz, List.replicate (b' + 1) oo ++ [zz]⟩ :=
    mv_w6 b' [zz] [zz]
  rw [show 2 * (b' + 1) + 6 = 1 + (1 + (1 + ((b' + 2) + (1 + (b' + 2))))) by omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4,
    TM.run_add, h5, h6]

/-- `a = 0` 后半：`8 → 44`，抹 b 段与闸、回最左 `Z` 接受，`2b + 9` 步。 -/
theorem mv_a0_tail (b : ℕ) (hb : 1 ≤ b) :
    mvTM.run (2 * b + 9)
      ⟨(8 : Fin Kmv), [zz], zz, List.replicate b oo ++ [zz]⟩
    = ⟨(44 : Fin Kmv), [], zz, zz :: List.replicate (b + 1) none⟩ := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : mvTM.run 1 ⟨(8 : Fin Kmv), [zz], zz,
      List.replicate (b' + 1) oo ++ [zz]⟩
      = ⟨(9 : Fin Kmv), [], zz, zz :: (List.replicate (b' + 1) oo ++ [zz])⟩ :=
    mv_s8 zz [] (List.replicate (b' + 1) oo ++ [zz])
  have h2 : mvTM.run 1 ⟨(9 : Fin Kmv), [], zz,
      zz :: (List.replicate (b' + 1) oo ++ [zz])⟩
      = ⟨(10 : Fin Kmv), [], zz, zz :: (List.replicate (b' + 1) oo ++ [zz])⟩ :=
    mv_s9z [] (zz :: (List.replicate (b' + 1) oo ++ [zz]))
  have h3 : mvTM.run 1 ⟨(10 : Fin Kmv), [], zz,
      zz :: (List.replicate (b' + 1) oo ++ [zz])⟩
      = ⟨(7 : Fin Kmv), [], zz, zz :: (List.replicate (b' + 1) oo ++ [zz])⟩ :=
    mv_s10z [] (zz :: (List.replicate (b' + 1) oo ++ [zz]))
  have h4 : mvTM.run 1 ⟨(7 : Fin Kmv), [], zz,
      zz :: (List.replicate (b' + 1) oo ++ [zz])⟩
      = ⟨(39 : Fin Kmv), zz :: [], zz, List.replicate (b' + 1) oo ++ [zz]⟩ :=
    mv_s7 [] zz (List.replicate (b' + 1) oo ++ [zz])
  have h5 : mvTM.run 1 ⟨(39 : Fin Kmv), zz :: [], zz,
      List.replicate (b' + 1) oo ++ [zz]⟩
      = ⟨(40 : Fin Kmv), zz :: (zz :: []), oo, List.replicate b' oo ++ [zz]⟩ := by
    rw [rep_succ_cons (by omega : 1 ≤ b' + 1) oo [zz]]
    exact mv_s39 (zz :: []) oo (List.replicate b' oo ++ [zz])
  have h6 : mvTM.run (b' + 2) ⟨(40 : Fin Kmv), zz :: (zz :: []), oo,
      List.replicate b' oo ++ zz :: []⟩
      = ⟨(41 : Fin Kmv), List.replicate (b' + 1) none ++ (zz :: (zz :: [])), none, []⟩ :=
    mv_w40 b' (zz :: (zz :: [])) zz [] (by decide)
  have h7 : mvTM.run 1 ⟨(41 : Fin Kmv),
      List.replicate (b' + 1) none ++ zz :: (zz :: []), none, []⟩
      = ⟨(42 : Fin Kmv), List.replicate b' none ++ zz :: (zz :: []), none, [none]⟩ := by
    rw [rep_succ_cons (by omega : 1 ≤ b' + 1) none (zz :: (zz :: []))]
    exact mv_s41 (List.replicate b' none ++ zz :: (zz :: [])) none none []
  have h8 : mvTM.run (b' + 2) ⟨(42 : Fin Kmv),
      List.replicate b' none ++ zz :: [zz], none, [none]⟩
      = ⟨(43 : Fin Kmv), [zz], zz, List.replicate (b' + 1) none ++ [none]⟩ :=
    run_walkLw (M := mvTM) (42 : Fin Kmv) (43 : Fin Kmv) none none
      (by decide) (by decide) mvTM_δ42_none (fun g hg => mvTM_δ42_ne hg) b' [zz] zz [none] (by decide)
  have h9 : mvTM.run 1 ⟨(43 : Fin Kmv), [zz], zz,
      List.replicate (b' + 1) none ++ [none]⟩
      = ⟨(44 : Fin Kmv), [], zz,
          zz :: (List.replicate (b' + 1) none ++ [none])⟩ :=
    mv_s43 [] zz zz (List.replicate (b' + 1) none ++ [none])
  rw [show 2 * (b' + 1) + 9
      = 1 + (1 + (1 + (1 + (1 + ((b' + 2) + (1 + ((b' + 2) + 1))))))) by omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4,
    TM.run_add, h5, TM.run_add, h6, TM.run_add, h7, TM.run_add, h8, h9]
  simp [replicate_add_one]

/-- `a = 0`、`b = 0`：`zz Z 空 ⟼ zz Z 空`，15 步（全单步）。 -/
theorem mv_a0_zero :
    mvTM.run 15 ⟨(0 : Fin Kmv), [], zz, zz :: [none]⟩
      = ⟨(44 : Fin Kmv), [], zz, zz :: List.replicate 1 none⟩ := by
  have h1 : mvTM.run 1 ⟨(0 : Fin Kmv), [], zz, zz :: [none]⟩
      = ⟨(1 : Fin Kmv), [zz], zz, [none]⟩ := mv_s0 [] zz [none]
  have h2 : mvTM.run 1 ⟨(1 : Fin Kmv), [zz], zz, [none]⟩
      = ⟨(3 : Fin Kmv), [zz], zz, [none]⟩ := mv_s1z [zz] [none]
  have h3 : mvTM.run 1 ⟨(3 : Fin Kmv), [zz], zz, [none]⟩
      = ⟨(4 : Fin Kmv), zz :: [zz], none, []⟩ := mv_s3 [zz] none []
  have h4 : mvTM.run 1 ⟨(4 : Fin Kmv), zz :: [zz], none, []⟩
      = ⟨(5 : Fin Kmv), zz :: [zz], none, []⟩ := mv_w3_zero (zz :: [zz])
  have h5 : mvTM.run 1 ⟨(5 : Fin Kmv), zz :: [zz], none, []⟩
      = ⟨(6 : Fin Kmv), [zz], zz, [zz]⟩ := mv_s5 zz [zz]
  have h6 : mvTM.run 1 ⟨(6 : Fin Kmv), [zz], zz, [zz]⟩
      = ⟨(8 : Fin Kmv), [zz], zz, [zz]⟩ := mv_s6z [zz] [zz]
  have h7 : mvTM.run 1 ⟨(8 : Fin Kmv), [zz], zz, [zz]⟩
      = ⟨(9 : Fin Kmv), [], zz, zz :: [zz]⟩ := mv_s8 zz [] [zz]
  have h8 : mvTM.run 1 ⟨(9 : Fin Kmv), [], zz, zz :: [zz]⟩
      = ⟨(10 : Fin Kmv), [], zz, zz :: [zz]⟩ := mv_s9z [] (zz :: [zz])
  have h9 : mvTM.run 1 ⟨(10 : Fin Kmv), [], zz, zz :: [zz]⟩
      = ⟨(7 : Fin Kmv), [], zz, zz :: [zz]⟩ := mv_s10z [] (zz :: [zz])
  have h10 : mvTM.run 1 ⟨(7 : Fin Kmv), [], zz, zz :: [zz]⟩
      = ⟨(39 : Fin Kmv), zz :: [], zz, [zz]⟩ := mv_s7 [] zz [zz]
  have h11 : mvTM.run 1 ⟨(39 : Fin Kmv), zz :: [], zz, [zz]⟩
      = ⟨(40 : Fin Kmv), zz :: (zz :: []), zz, []⟩ := mv_s39 (zz :: []) zz []
  have h12 : mvTM.run 1 ⟨(40 : Fin Kmv), zz :: (zz :: []), zz, []⟩
      = ⟨(41 : Fin Kmv), zz :: (zz :: []), none, []⟩ := mv_s40ne (zz :: (zz :: [])) []
  have h13 : mvTM.run 1 ⟨(41 : Fin Kmv), zz :: (zz :: []), none, []⟩
      = ⟨(42 : Fin Kmv), [zz], zz, [none]⟩ := mv_s41 [zz] zz none []
  have h14 : mvTM.run 1 ⟨(42 : Fin Kmv), [zz], zz, [none]⟩
      = ⟨(43 : Fin Kmv), [zz], zz, [none]⟩ := mv_s42ne [zz] [none]
  have h15 : mvTM.run 1 ⟨(43 : Fin Kmv), [zz], zz, [none]⟩
      = ⟨(44 : Fin Kmv), [], zz, zz :: [none]⟩ := mv_s43 [] zz zz [none]
  rw [show (15 : ℕ) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
    (1 + (1 + (1 + (1 + 1))))))))))))) by omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4,
    TM.run_add, h5, TM.run_add, h6, TM.run_add, h7, TM.run_add, h8,
    TM.run_add, h9, TM.run_add, h10, TM.run_add, h11, TM.run_add, h12,
    TM.run_add, h13, TM.run_add, h14, h15]
  simp

/-- **`a = 0` 支**：`1^0 Z 1^b ↦ Z 空^{b+1}`（`b` 任意，步数 `4b + 15`）。 -/
theorem mv_run_a0 (b : ℕ) :
    mvTM.run (4 * b + 15)
      ⟨(0 : Fin Kmv), [], zz, zz :: (List.replicate b oo ++ [none])⟩
    = ⟨(44 : Fin Kmv), [], zz, zz :: List.replicate (b + 1) none⟩ := by
  rcases b with _ | b'
  · simpa using mv_a0_zero
  · rw [show 4 * (b' + 1) + 15
        = (2 * (b' + 1) + 6) + (2 * (b' + 1) + 9) by omega,
      TM.run_add, mv_a0_pre (b' + 1) (by omega), mv_a0_tail (b' + 1) (by omega)]

/-- 整机步数：`a = 0` 支 `4b + 15`，`a ≥ 1` 支 = 序章 + 外环 + 收尾。 -/
def mvSteps (a b : ℕ) : ℕ :=
  match a with
  | 0 => 4 * b + 15
  | n + 1 => ((n + 1) + 2 * b + 6) + (loopCost 0 n b + ((n + 1) + 3) + tailCost (n + 1) b)

/-- **整机（合体）**：`1^a Z 1^b ↦ 1^a Z 1^{ab}`，`a, b` 任意。
（`a = 0` 时积区空，末带为 `Z` + `b+1` 个空白；`a ≥ 1` 时恰好两个空白——都归入
`List.replicate (if a = 0 then b + 1 else 2) none`。） -/
theorem mv_run (a b : ℕ) :
    mvTM.run (mvSteps a b)
      ⟨(0 : Fin Kmv), [], zz,
        List.replicate a oo ++ zz :: (List.replicate b oo ++ [none])⟩
    = ⟨(44 : Fin Kmv), [], zz,
        List.replicate a oo ++ zz :: (List.replicate (a * b) oo ++
          List.replicate (if a = 0 then b + 1 else 2) none)⟩ := by
  rcases a with _ | n
  · simpa [mvSteps, Nat.zero_mul] using mv_run_a0 b
  · have hms : mvSteps (n + 1) b
        = ((n + 1) + 2 * b + 6) + (loopCost 0 n b + ((n + 1) + 3) + tailCost (n + 1) b) :=
      rfl
    rw [hms]
    simpa [Nat.succ_ne_zero] using mv_run_ge1 (n + 1) b (by omega)

end SliceFamilyMv
