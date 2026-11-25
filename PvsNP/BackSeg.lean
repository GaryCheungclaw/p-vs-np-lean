import PvsNP.Search5Run

/-!
# T3 · 8c：`backSeg`（从 `cmpU` 的拒绝落点走回段首）

`cmpU` 判「两段一元不等」时，读头停在**两段里较长那段的中间**（见 `NOTES_T3_8c_design.md` §2.0）：

```
a < b （cmpU 的拒绝落点）：⟨12, o^(γ+1) z :: (o^(γ+1) ++ L), o, o^(b-γ-1) z :: R⟩
```

而下游的清缝机 `clearGap` 要的是「读头站在**目标段第一个 `o`** 上、左边紧贴副本的 `z`」。
本文件补的适配器只做这一段：**往左走回段首**（`a < b` 这一种落点；段内全是 `o`，
机器看不见「段首」和别的 `o` 有何区别，所以只能先走过一格撞到副本的 `z`、再右挪一格回来）。

* `backSeg`：3 态（`0` 走、`1` 接受、`2` 拒绝），步数 `γ+3`；
* `backSeg_run`：显式落点（左带子变成 `z :: (o^(γ+1) ++ L)`，右带子变成 `o^b z :: R`）；
* `backSeg_to_search5`：把落点**逐字写成 `search5_run_miss` 的入口形状**
  （`c :: (o^n ++ w :: L0)` / `(groups (a::t)).tail ++ w :: (w^G ++ o :: R)`），
  于是「`cmpU` 拒绝 ▸ `backSeg` ▸ `search5 4`」这一段可以直接接上；
* `backSeg_safe`：走的过程中不停机（状态恒为 `0`），`seq` / `branch` 的副条件。

⚠️ `b < a` 那种落点（`cmpU` 的另一个拒绝落点：读头停在**副本段**中间）要的是镜像动作
（往右走到段终止符再右挪一格），本文件还没做；那时目标段是第一段、副本在左。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace BackSeg

open PvsNP Lookup SkipK

set_option autoImplicit false

/-! ## 1. 机器 -/

/-- 走回段首：状态 `0` 往左走过一段 `o`，撞到 `z` 就往右挪一格并接受。 -/
def backSeg : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = o then (0, o, Dir.left)
       else if g = z then (1, z, Dir.right)
       else (2, g, Dir.stay))
    else (q, g, Dir.stay)

/-! ## 2. 单步 -/

/-- 走一步：读头是 `o`，左移（左邻是谁都行，它成为新读头）。 -/
theorem bs_step_o (c : ΓL) (L : List ΓL) (R : List ΓL) :
    backSeg.run 1 ⟨0, c :: L, o, R⟩ = ⟨0, L, c, o :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, backSeg, TM.move]

/-- 撞到 `z`：右移一格并接受（右边非空时）。 -/
theorem bs_step_z (L : List ΓL) (c : ΓL) (R : List ΓL) :
    backSeg.run 1 ⟨0, L, z, c :: R⟩ = ⟨1, z :: L, c, R⟩ := by
  have hzo : (z : ΓL) ≠ o := by decide
  simp [TM.run, TM.step, TM.halted, backSeg, TM.move, hzo]

/-! ## 3. 往左走过一段 `o` -/

/-- 从 `o^n ++ L` 起步往左走 `n` 步：左带子清到 `L`，走过的东西全进右带子。 -/
theorem bs_walk (n : ℕ) (L R : List ΓL) :
    backSeg.run n ⟨0, List.replicate n o ++ L, o, R⟩
      = ⟨0, L, o, List.replicate n o ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n + 1) o ++ L = o :: (List.replicate n o ++ L) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [show n + 1 = 1 + n by omega, TM.run_add, bs_step_o]
    rw [ih (o :: R), rep_cons]
    simp only [Nat.add_comm 1 n]

/-- 走的过程中状态恒为 `0`（前 `n` 步）。 -/
theorem bs_walk_state (n : ℕ) (L R : List ΓL) (i : ℕ) (hi : i ≤ n) :
    (backSeg.run i ⟨0, List.replicate n o ++ L, o, R⟩).state = (0 : Fin 3) := by
  induction n generalizing R i with
  | zero =>
    have h0 : i = 0 := by omega
    subst h0
    rfl
  | succ n ih =>
    rcases i with _ | i'
    · rfl
    · rw [show List.replicate (n + 1) o ++ L = o :: (List.replicate n o ++ L) from by
        rw [List.replicate_succ, List.cons_append]]
      rw [show i' + 1 = 1 + i' by omega, TM.run_add, bs_step_o]
      exact ih (o :: R) i' (by omega)

/-! ## 4. 主引理：`cmpU` 的拒绝落点 → 段首 -/

/-- **`backSeg` 主引理**：从 `cmpU` 判「A 短 B 长」的拒绝落点出发 —— 两段都复原成 `o`，
读头在**第二段（长的那段）中间**（下标 `γ+1`）——

`γ+3` 步后读头站在**第二段第一个 `o`** 上，左带子变成 `z :: (o^(γ+1) ++ L)`
（副本的终止符紧贴读头左边，正是 `clearGap` 要的形状），右带子变成 `o^b ++ z :: R`。

前提 `γ < b`：保证读头确实在这段的 `o` 里面。 -/
theorem backSeg_run (γ b : ℕ) (h : γ < b) (L R : List ΓL) :
    backSeg.run (γ + 3)
      ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), o,
        List.replicate (b - γ - 1) o ++ z :: R⟩
      = ⟨1, z :: (List.replicate (γ + 1) o ++ L), o, List.replicate b o ++ z :: R⟩ := by
  -- 走过第二段的前 `γ+1` 个 `o`（落在这段第一个 `o` 上）
  have hw : backSeg.run (γ + 1)
      ⟨0, List.replicate (γ + 1) o ++ (z :: (List.replicate (γ + 1) o ++ L)), o,
        List.replicate (b - γ - 1) o ++ z :: R⟩
      = ⟨0, z :: (List.replicate (γ + 1) o ++ L), o,
          List.replicate (γ + 1) o ++ (List.replicate (b - γ - 1) o ++ z :: R)⟩ :=
    bs_walk (γ + 1) (z :: (List.replicate (γ + 1) o ++ L))
      (List.replicate (b - γ - 1) o ++ z :: R)
  -- 再往左一格：站在副本的 `z` 上
  have hl : backSeg.run 1
      ⟨0, z :: (List.replicate (γ + 1) o ++ L), o,
        List.replicate (γ + 1) o ++ (List.replicate (b - γ - 1) o ++ z :: R)⟩
      = ⟨0, List.replicate (γ + 1) o ++ L, z,
          o :: (List.replicate (γ + 1) o ++ (List.replicate (b - γ - 1) o ++ z :: R))⟩ :=
    bs_step_o z (List.replicate (γ + 1) o ++ L)
      (List.replicate (γ + 1) o ++ (List.replicate (b - γ - 1) o ++ z :: R))
  -- 再往右一格：回到第二段第一个 `o`，接受
  have hr : backSeg.run 1
      ⟨0, List.replicate (γ + 1) o ++ L, z,
        o :: (List.replicate (γ + 1) o ++ (List.replicate (b - γ - 1) o ++ z :: R))⟩
      = ⟨1, z :: (List.replicate (γ + 1) o ++ L), o,
          List.replicate (γ + 1) o ++ (List.replicate (b - γ - 1) o ++ z :: R)⟩ :=
    bs_step_z (List.replicate (γ + 1) o ++ L) o
      (List.replicate (γ + 1) o ++ (List.replicate (b - γ - 1) o ++ z :: R))
  rw [show γ + 3 = (γ + 1) + (1 + 1) by omega, TM.run_add, hw, TM.run_add, hl, hr]
  rw [← List.append_assoc, ← List.replicate_add,
    show γ + 1 + (b - γ - 1) = b by omega]

/-- 主引理的「不停机」版：前 `γ+3` 步状态恒为 `0`。 -/
theorem backSeg_run_state (γ b : ℕ) (L R : List ΓL) (i : ℕ) (hi : i ≤ γ + 2) :
    (backSeg.run i
      ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), o,
        List.replicate (b - γ - 1) o ++ z :: R⟩).state = (0 : Fin 3) := by
  rcases Nat.lt_or_ge i (γ + 1) with hlt | hge
  · exact bs_walk_state (γ + 1) (z :: (List.replicate (γ + 1) o ++ L))
      (List.replicate (b - γ - 1) o ++ z :: R) i (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = (γ + 1) + j := ⟨i - (γ + 1), by omega⟩
    rcases j with _ | j'
    · rw [Nat.add_zero]
      exact bs_walk_state (γ + 1) (z :: (List.replicate (γ + 1) o ++ L))
        (List.replicate (b - γ - 1) o ++ z :: R) (γ + 1) le_rfl
    · have hj' : j' = 0 := by omega
      subst hj'
      rw [TM.run_add, bs_walk (γ + 1) (z :: (List.replicate (γ + 1) o ++ L))
        (List.replicate (b - γ - 1) o ++ z :: R), bs_step_o]

/-- **`backSeg` 的前缀安全**：到接受态之前（前 `γ+3` 步）状态恒为 `0`，
既不是接受态 `1` 也不是拒绝态 `2`。 -/
theorem backSeg_safe (γ b : ℕ) (h : γ < b) (L R : List ΓL) (i : ℕ) (hi : i < γ + 3) :
    (backSeg.run i
      ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), o,
        List.replicate (b - γ - 1) o ++ z :: R⟩).state ≠ (1 : Fin 3) ∧
    (backSeg.run i
      ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), o,
        List.replicate (b - γ - 1) o ++ z :: R⟩).state ≠ (2 : Fin 3) := by
  have hgt : γ < b := h
  have hst := backSeg_run_state γ b L R i (by omega)
  rw [hst]
  exact ⟨by decide, by decide⟩

/-! ## 5. 接 `search5`：落点逐字写成循环不变式的入口形状 -/

/-- `search5 k` 的起始状态（`clearGap` 的入口态 `2`，套三层 `Sum.inl`）。 -/
theorem search5_start (k : ℕ) :
    (Search5Run.search5 k).start = Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))) := rfl

/-- **接 `search5` 的落点**：形状与 `search5_run_miss` 的入口逐字相同（`k = 4`：
从第二段起跳，跳过 `seg1..seg4` 后正好到下一项；`a := b0` 是第二段的值、`t` 是它后面几段的值）。

```
左: z :: (o^γ+1 ++ w :: L0)                         -- 副本（`z` + `o^γ+1`）贴着一个 `w`
头: o                                              -- 第二段第一个 `o`
右: (groups (b0 :: t)).tail ++ w :: (w^G ++ o :: R)  -- 第二段余下 + 后几段 + 缝 + 空缝 + 下一项
```
-/
theorem backSeg_to_search5 (γ b0 : ℕ) (h : γ < b0) (L0 R : List ΓL) (t : List ℕ) (G : ℕ) :
    backSeg.run (γ + 3)
      ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: R)))⟩
      = ⟨1, z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
          (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩ := by
  rw [backSeg_run γ b0 h (w :: L0) (groups t ++ (w :: (List.replicate G w ++ o :: R)))]
  rw [← Search5Run.groups_tail_cons b0 t (w :: (List.replicate G w ++ o :: R))]

/-! ## 6. 验算（`γ = 1`、`b = 2`：往左走 4 步站到第二段第一个 `o` 上） -/

/-- 具体跑一遍：`o o z o o | [o] | z` → `z o o | [o] | o o z`。 -/
example : backSeg.run 4
    ⟨(0 : Fin 3), [o, o, z, o, o], o, [z]⟩
    = ⟨(1 : Fin 3), [z, o, o], o, [o, o, z]⟩ := by decide

end BackSeg
end PvsNP

#print axioms PvsNP.BackSeg.bs_walk
#print axioms PvsNP.BackSeg.backSeg_run
#print axioms PvsNP.BackSeg.backSeg_run_state
#print axioms PvsNP.BackSeg.backSeg_safe
#print axioms PvsNP.BackSeg.backSeg_to_search5
