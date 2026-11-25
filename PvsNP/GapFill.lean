import PvsNP.Lookup5
import PvsNP.StepCopy2
import PvsNP.Branch

/-!
# T3 · 8c 微码：`clearGap`（清缝）与 `fillGap`（填缝）

`clearGap`：比完之后把头在副本段里留下的东西（`o`/`z`）全部改写成 `w`，撞到**未动的**
`w` 就停 —— 缝回到 `w^G`，下一次比较的「往左找 `s`」和拷贝都不会看见残留。
（§1.2 的 `G ≥ 值 + 3` 保证左边至少还剩一个 `w`，所以绝不会吃到前一项的 `seg4`。）

4 态（`Fin 4`）：

| 状态 | 读到 | 动作 |
|---|---|---|
| 2（入口）| 任意 | 不写，左移 → 0（从目标段第一个 `o` 站到副本最右的 `z` 上）|
| 0 | `o` / `z` | 写 `w`，左移，留 0 |
| 0 | `w` | 写 `w`，右移 → 1（缝清完；头正好落在缝里最左一格清出来的 `w` 上）|
| 0 | 其它 | → 3（拒绝，兜底）|

`fillGap`：本文件**不**重新造一台穿梭机，而是把已证好的 `StepWrite.copyRun`（10 态、`O(m·pad)`）
按「填缝」的角色重新命名 + 重述 —— 两种几何在装配时对齐成同一条布局即可（见 `fillGap_run`
的布局注释）。这样「右对齐 + 源段还原 + 收工清标记」全部继承 `copyRun_run` 的证明。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace GapFill

open PvsNP Lookup SplitTable SkipK StepWrite
open Lookup5

/-! ## 1. `clearGap` -/

/-- 清缝：把副本残迹擦回 `w`。状态 `0` 擦、`1` 接受、`2` 入口左移、`3` 拒绝。 -/
def clearGap : TM (Fin 4) ΓL where
  start := 2
  accept := 1
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = o then (0, w, Dir.left)
       else if g = z then (0, w, Dir.left)
       else if g = w then (1, w, Dir.stay)
       else (3, g, Dir.stay))
    else if q = 2 then (0, g, Dir.left)
    else (q, g, Dir.stay)

/-- 入口：从目标段第一个 `o` 往左站到副本最右一格上。 -/
theorem cg_shim (b : ΓL) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    clearGap.run 1 ⟨2, b :: L, a, R⟩ = ⟨0, L, b, a :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, clearGap, TM.move]

/-- 擦掉当前格（`o` 或 `z`），左移一格；左边那格成为新读头。 -/
theorem cg_step (b : ΓL) (L : List ΓL) (c : ΓL) (R : List ΓL) (hc : c = o ∨ c = z) :
    clearGap.run 1 ⟨0, b :: L, c, R⟩ = ⟨0, L, b, w :: R⟩ := by
  rcases hc with rfl | rfl <;> simp [TM.run, TM.step, TM.halted, clearGap, TM.move, o, w, z]

/-- 撞到未动的 `w`：就地接受。 -/
theorem cg_stop (L : List ΓL) (R : List ΓL) :
    clearGap.run 1 ⟨0, L, w, R⟩ = ⟨1, L, w, R⟩ := by
  simp [TM.run, TM.step, TM.halted, clearGap, TM.move, o, w, z]

/-- 擦掉 `o^n` 和一个 `o`/`z`（读头），停在左边未动的 `w` 上并接受。 -/
theorem cg_erase (n : ℕ) (L : List ΓL) (c : ΓL) (R : List ΓL) (hc : c = o ∨ c = z) :
    clearGap.run (n + 2) ⟨0, List.replicate n o ++ (w :: L), c, R⟩
      = ⟨1, L, w, List.replicate (n + 1) w ++ R⟩ := by
  induction n generalizing L c R with
  | zero =>
    have h0 : List.replicate 0 o ++ (w :: L) = w :: L := rfl
    rw [h0, show 0 + 2 = 1 + 1 by omega, TM.run_add, cg_step w L c R hc, cg_stop L (w :: R)]
    simp
  | succ n ih =>
    rw [show List.replicate (n + 1) o ++ (w :: L)
        = o :: (List.replicate n o ++ (w :: L)) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [show List.replicate (n + 1 + 1) w ++ R = List.replicate (n + 1) w ++ (w :: R) from by
      rw [rep_w (n + 1) R]]
    rw [show n + 1 + 2 = 1 + (n + 2) by omega, TM.run_add,
      cg_step o (List.replicate n o ++ (w :: L)) c R hc]
    exact ih L o (w :: R) (Or.inl rfl)

/-- **清缝主定理**：副本 `o^n c`（`c = z`；右边紧贴目标段，头站在目标段第一个 `o` 上）
擦成 `w`，头停在缝里左边未动的那格 `w` 上，状态接受。步数 `n + 3`。 -/
theorem clearGap_run (n : ℕ) (L0 R : List ΓL) (c : ΓL) (hc : c = o ∨ c = z) :
    clearGap.run (n + 3)
      ⟨2, c :: (List.replicate n o ++ (w :: L0)), o, R⟩
      = ⟨1, L0, w, List.replicate (n + 1) w ++ (o :: R)⟩ := by
  rw [show n + 3 = 1 + (n + 2) by omega, TM.run_add,
    cg_shim c (List.replicate n o ++ (w :: L0)) o R]
  exact cg_erase n L0 c (o :: R) hc

/-- 清缝之后接着（换状态后）直接喂 `toGap`：形状对得上。 -/
theorem clearGap_then_toGap (n k : ℕ) (L R : List ΓL) :
    toGap.run (k + 2) ⟨0, L, w, List.replicate k w ++ o :: R⟩
      = ⟨1, List.replicate (k + 1) w ++ L, o, R⟩ :=
  toGap_run k L R

/-- 上面的「串起来」版本：从清缝的收尾格局开始喂 `toGap`（`n+1` 个 `w` 待扫）。 -/
theorem clearGap_to_toGap (n : ℕ) (L0 R : List ΓL) (c : ΓL) (hc : c = o ∨ c = z) :
    toGap.run ((n + 1) + 2)
      ⟨0, L0, w, List.replicate (n + 1) w ++ (o :: R)⟩
      = ⟨1, List.replicate (n + 2) w ++ L0, o, R⟩ :=
  toGap_run (n + 1) L0 R

/-! ## 2. `fillGap` = `copyRun`（角色重命名 + 重述）

`StepWrite.copyRun` 已经证明：从标记 `x` 出发、右边隔 `w^pad` 与哨兵 `s` 就是源段 `o^(k+1) z`，
跑 `(k+1)*(2*pad+8) + (pad+2k+8)` 步后，源段还原成 `o^(k+1)`、`x` 右边紧贴着一份新的
右对齐副本 `o^(k+1)`（源段从 `y` 复原）。

把「源段」当**家**（`QHOME`/`GHOME`）、把 `w^pad` 当**缝**，就是填缝的全部内容。
这里把机器原样改名 `fillGap`，并把结论按「缝里出现 `o^(k+1)` 且源段复原」重写一遍，
免得装配时每处都要记 `pad - k - 1` 这种偏移。 -/

/-- 填缝机（= 已证的 `copyRun`）。 -/
def fillGap : TM (Fin 10) ΓL := copyRun

theorem fillGap_eq_copyRun : fillGap = copyRun := rfl

/-- **填缝主定理**（`copyRun_run` 的角色化重述）。

布局（装配时对齐成这个形状）：

```
左: L     头: x    右: w^pad  s  o^(k+1)  z  R
                          └─缝─┘  └──源(家)──┘
```

结果：`o^(k+1)` 落在 `x` 左边并右对齐贴着 `s`，源段还原，头进接受态 `8`。 -/
theorem fillGap_run (k pad : ℕ) (L R : List ΓL) (hpad : k + 2 ≤ pad) :
    fillGap.run ((k + 1) * (2 * pad + 8) + (pad + 2 * k + 8))
      ⟨0, L, x, List.replicate pad w ++ (s :: (List.replicate (k + 1) o ++ (z :: R)))⟩
      = ⟨8, List.replicate (k + 1) o
            ++ (s :: (List.replicate (pad - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩ :=
  StepWrite.copyRun_run k pad L R hpad

/-! ## 3. 具体验算 -/

-- 清缝：副本 `o o z`（n = 2），缝里左边还剩 2 个 `w`
example : clearGap.run 5 ⟨2, [z, o, o, w, w, w], o, []⟩
    = ⟨1, [w, w], w, [w, w, w, o]⟩ := by decide

-- 清缝：空副本（n = 0，只有 z），右边是目标段 `o z`
example : clearGap.run 3 ⟨2, [z, w, w], o, [o, z]⟩
    = ⟨1, [w], w, [w, o, o, z]⟩ := by decide

end GapFill
end PvsNP

#print axioms PvsNP.GapFill.clearGap_run
#print axioms PvsNP.GapFill.fillGap_run
