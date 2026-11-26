import PvsNP.StepBFinal
import PvsNP.Search5Run

/-!
# T3 收尾 · 左向写机 `copyRunL`（`dir = 0` 缺的那台）

口径见 `NOTES_T3_final.md` §6 与 `NOTES_T3_leftwrite.md`。

`navL`（`StepBFinal.navL_run`）把 `dir = 0` 的头三阶段跑到：

```
左文 = o^(z0+1) ++ ((encCellsW W A').reverse ++ ((encCellW W m).reverse ++ s :: L'))
头   = x                                   （目标格 z0 打上标记）
右文 = w^(W-(z0+2)) ++ (o^(a+1) ++ z :: (w^(W-(a+2)) ++ (encCellW W v
         ++ s :: (o^(k+1) ++ z :: R6))))
```

要把目标格写成 `encHeadW W k`（`o^(k+1) x w^(W-(k+2))`），**不能**复用
`eraseCell ▸ pushx ▸ copyRun`：左移之后目标格 pad 的左边是**上一格的 pad `w`**，
不是 `eraseCell`/`pushx` 认的 `z`（`StepBFinal.leftDest_ne_copyRunIn`）。

本文件的做法（两段，全部是**原地改写**，带长恒定）：

1. **磨段** `munchRun`：`x` 每次左移一格、把脚下那格改回 `w`
   （`o o x w` → `o x w w` → `x w w w`），一直磨到左邻不是 `o` 为止。
   左邻是上一格的 pad `w`（pad 空时是 `z`），**这就是目标格左端的边界**。
   磨完：`x` 站在目标格最左端，目标格整格都是 `w`（`w^(W-1)`），头格子标志还在。
   代价 `3*(z0+1) + 2` 步。
2. **写段**：直接**复用 `StepWrite.copyRun`**（一字不改）。它的第 `0` 态
   「脚下不是 `s` 就右移」会自己跨过旧头格（`o^(a+1) z w^… encCellW W v`）
   走到源段的 `s`，之后每一轮「消费一个源段 `o` + 回 `x` 写一个 `o`」正好是
   把源段**跨过旧头格**搬进目标格。`k+1` 轮之后目标格 = `o^(k+1) x w^(W-(k+2))`，
   源段的 `y` 由 `copyRun` 自己的第 `7` 态复原成 `o`（表只读）。

本文件 §1 = 磨段；§2 = 写段（`copyRun` 在**任意左文/任意 pad 段**下的通用化）；
§3 = 合体 `copyRunL := munchRun ▸ copyRun`。

判据：零 sorry、零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepLeftWrite

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2000000

/-! ## 1. 磨段 `munchRun`

状态：`0` 在 `x` 上（先往左看）、`2` 在左邻（是 `o` 就占成 `x`、往右回旧 `x` 位）、
`3` 在旧 `x` 位（写 `w`、往左回到新 `x`）；`1` 接受（左邻不是 `o`：目标格已到左端）、
`4` 拒绝（入口形状不对，正常走不到）。 -/

/-- 磨格机：`o^(L) x w^p …` → `x w^(L) w^p …`（`L` 个 `o` 逐个磨成 `w`，`x` 左移 `L` 格）。 -/
def munchRun : TM (Fin 5) ΓL where
  start := 0
  accept := 1
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then (2, g, Dir.left)
    else if q = 2 then
      (if g = o then (3, x, Dir.right) else (1, g, Dir.right))
    else if q = 3 then (0, w, Dir.left)
    else (q, g, Dir.stay)

/-- 磨格第一步（1 步）：`0` 态走到左邻上（带子不动）。 -/
theorem munch_inspect (L R : List ΓL) (g : ΓL) :
    munchRun.run 1 ⟨0, g :: L, x, R⟩ = ⟨2, L, g, x :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, munchRun, TM.move,
    show (0 : Fin 5) ≠ 1 from by decide, show (0 : Fin 5) ≠ 4 from by decide]

/-- 磨格第二步（1 步）：左邻是 `o`，占成 `x`，回到旧 `x` 位。 -/
theorem munch_take (L R : List ΓL) :
    munchRun.run 1 ⟨2, L, o, x :: R⟩ = ⟨3, x :: L, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, munchRun, TM.move,
    show (2 : Fin 5) ≠ 1 from by decide, show (2 : Fin 5) ≠ 4 from by decide]

/-- 磨格第三步（1 步）：旧 `x` 位写 `w`，回到新 `x`。 -/
theorem munch_clear (L R : List ΓL) :
    munchRun.run 1 ⟨3, x :: L, x, R⟩ = ⟨0, L, x, w :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, munchRun, TM.move,
    show (3 : Fin 5) ≠ 1 from by decide, show (3 : Fin 5) ≠ 4 from by decide]

/-- 一次磨格（3 步）：`o (x) …` → `(x) w …`（左邻是 `o` 时）。 -/
theorem munch_step (L R : List ΓL) :
    munchRun.run 3 ⟨0, o :: L, x, R⟩ = ⟨0, L, x, w :: R⟩ := by
  rw [show 3 = 1 + (1 + 1) from rfl, TM.run_add, TM.run_add,
    munch_inspect L R o, munch_take L R, munch_clear L R]

/-- 磨 `j` 次：`o^j (x) w^p …` → `(x) w^j w^p …`，`3j` 步。 -/
theorem munch_iter (j : ℕ) (L R : List ΓL) :
    munchRun.run (3 * j) ⟨0, List.replicate j o ++ L, x, R⟩
      = ⟨0, L, x, List.replicate j w ++ R⟩ := by
  induction j generalizing R with
  | zero => rfl
  | succ j ih =>
    rw [show 3 * (j + 1) = 3 + 3 * j by omega, TM.run_add]
    rw [show List.replicate (j + 1) o ++ L = o :: (List.replicate j o ++ L) from by
      rw [List.replicate_succ]; rfl]
    rw [munch_step (List.replicate j o ++ L) R, ih (w :: R)]
    rw [StepErase.rep_shift j w R]

/-- 收尾（2 步）：左邻不是 `o`（`w` 或 `z`）→ 回到 `x`，接受。 -/
theorem munch_finish (L R : List ΓL) (g : ΓL) (hg : g ≠ o) :
    munchRun.run 2 ⟨0, g :: L, x, R⟩ = ⟨1, g :: L, x, R⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add, munch_inspect L R g]
  simp [TM.run, TM.step, TM.halted, munchRun, TM.move,
    show (2 : Fin 5) ≠ 1 from by decide, show (2 : Fin 5) ≠ 4 from by decide, hg]

/-- **磨段整趟**：`o^(n+1) ⟨x⟩ w^p …` → `⟨x⟩ w^(n+1) w^p …`，跑 `3*(n+1) + 2` 步
（`g` = 目标格左邻：上一格的 pad `w`，pad 空时是 `z`；只要不是 `o` 就能停）。
磨完 `x` 站在目标格最左端、目标格整段是 `w`。 -/
theorem munch_run (n : ℕ) (L R : List ΓL) (g : ΓL) (hg : g ≠ o) :
    munchRun.run (3 * (n + 1) + 2) ⟨0, List.replicate (n + 1) o ++ g :: L, x, R⟩
      = ⟨1, g :: L, x, List.replicate (n + 1) w ++ R⟩ := by
  rw [show 3 * (n + 1) + 2 = 3 * (n + 1) + 2 from rfl, TM.run_add]
  rw [munch_iter (n + 1) (g :: L) R]
  exact munch_finish L (List.replicate (n + 1) w ++ R) g hg

#print axioms PvsNP.StepLeftWrite.munch_run

/-! ### 1.1 磨段安全：`3*(n+1)+2` 步之内不进接受 `1`、不进拒绝 `4`

（`TM.seq` 的交接要「前段全程不停机」。） -/

/-- 磨格循环里（`i < 3j`）状态只会是 `0 / 2 / 3`。 -/
theorem munch_iter_state : ∀ (j i : ℕ) (L R : List ΓL), i < 3 * j →
    (munchRun.run i ⟨0, List.replicate j o ++ L, x, R⟩).state = (0 : Fin 5)
    ∨ (munchRun.run i ⟨0, List.replicate j o ++ L, x, R⟩).state = (2 : Fin 5)
    ∨ (munchRun.run i ⟨0, List.replicate j o ++ L, x, R⟩).state = (3 : Fin 5)
  | 0, i, L, R, hi => by omega
  | j + 1, i, L, R, hi => by
    rw [show List.replicate (j + 1) o ++ L = o :: (List.replicate j o ++ L) from by
      rw [List.replicate_succ]; rfl]
    rcases Nat.lt_or_ge i 3 with h3 | h3
    · interval_cases i
      · exact Or.inl rfl
      · rw [munch_inspect (List.replicate j o ++ L) R o]
        exact Or.inr (Or.inl rfl)
      · rw [show 2 = 1 + 1 from rfl, TM.run_add,
          munch_inspect (List.replicate j o ++ L) R o, munch_take (List.replicate j o ++ L) R]
        exact Or.inr (Or.inr rfl)
    · obtain ⟨i', rfl⟩ : ∃ i', i = 3 + i' := ⟨i - 3, by omega⟩
      rw [TM.run_add, munch_step (List.replicate j o ++ L) R]
      exact munch_iter_state j i' L (w :: R) (by omega)

/-- **磨段全程不停机**：`3*(n+1)+2` 步之内不进 `1`（接受）也不进 `4`（拒绝）。 -/
theorem munch_run_state (n : ℕ) (L R : List ΓL) (g : ΓL) (_hg : g ≠ o) :
    ∀ i < 3 * (n + 1) + 2,
      (munchRun.run i ⟨0, List.replicate (n + 1) o ++ g :: L, x, R⟩).state ≠ (1 : Fin 5)
      ∧ (munchRun.run i ⟨0, List.replicate (n + 1) o ++ g :: L, x, R⟩).state
          ≠ (4 : Fin 5) := by
  intro i hi
  rcases Nat.lt_or_ge i (3 * (n + 1)) with h1 | h1
  · rcases munch_iter_state (n + 1) i (g :: L) R h1 with h | h | h <;> rw [h] <;> decide
  · obtain ⟨i', rfl⟩ : ∃ i', i = 3 * (n + 1) + i' := ⟨i - 3 * (n + 1), by omega⟩
    have hi' : i' < 2 := by omega
    rw [TM.run_add, munch_iter (n + 1) (g :: L) R]
    interval_cases i'
    · refine ⟨?_, ?_⟩
      · show (0 : Fin 5) ≠ 1
        decide
      · show (0 : Fin 5) ≠ 4
        decide
    · rw [munch_inspect L (List.replicate (n + 1) w ++ R) g]
      refine ⟨?_, ?_⟩
      · show (2 : Fin 5) ≠ 1
        decide
      · show (2 : Fin 5) ≠ 4
        decide


end StepLeftWrite
end PvsNP

namespace PvsNP
namespace StepLeftWrite

open PvsNP Lookup Lookup.CfgCodec

/-- 从 `x` 一直右扫到 `s`（中间 `X` 任意，只要没有 `s`），`|X|+1` 步。 -/
theorem toSepAny : ∀ (X : List ΓL) (A : List ΓL) (S : List ΓL) (g : ΓL),
    (∀ c ∈ X, c ≠ s) → g ≠ s →
    StepWrite.copyRun.run (X.length + 1) ⟨0, A, g, X ++ s :: S⟩
      = ⟨0, X.reverse ++ g :: A, s, S⟩
  | [], A, S, g, _, hg => by
    show StepWrite.copyRun.run 1 ⟨0, A, g, s :: S⟩ = ⟨0, g :: A, s, S⟩
    exact StepWrite.step_right A s S g hg
  | c :: X, A, S, g, hX, hg => by
    have hc : c ≠ s := hX c (List.mem_cons_self ..)
    have hX' : ∀ d ∈ X, d ≠ s := fun d hd => hX d (List.mem_cons_of_mem _ hd)
    rw [show (c :: X).length + 1 = 1 + (X.length + 1) by simp; omega, TM.run_add]
    rw [show (c :: X) ++ s :: S = c :: (X ++ s :: S) from rfl]
    rw [StepWrite.step_right A c (X ++ s :: S) g hg]
    rw [toSepAny X (g :: A) S c hX' hc]
    rw [List.reverse_cons, List.append_assoc]
    rfl

/-- `w^p ++ Rest = w :: (w^(p-1) ++ Rest)`（`p ≥ 1`）。 -/
theorem cons_of_pad (p : ℕ) (Rest : List ΓL) (hp : 1 ≤ p) :
    List.replicate p w ++ Rest = w :: (List.replicate (p - 1) w ++ Rest) := by
  nth_rewrite 1 [show p = (p - 1) + 1 by omega]
  rw [List.replicate_succ, List.cons_append]

/-- `c^n = c :: c^(n-1)`（`n ≥ 1`）。 -/
theorem rep_split_c (c : ΓL) (n : ℕ) (hn : 1 ≤ n) :
    List.replicate n c = c :: List.replicate (n - 1) c := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, List.replicate_succ]

/-- `o^n = o :: o^(n-1)`（`n ≥ 1`）。 -/
theorem rep_split (n : ℕ) (hn : 1 ≤ n) :
    List.replicate n o = o :: List.replicate (n - 1) o :=
  rep_split_c o n hn

/-- `A ++ h :: (B ++ C) = (A ++ h :: B) ++ C`。 -/
theorem assoc_cons (A : List ΓL) (h : ΓL) (B C : List ΓL) :
    A ++ h :: (B ++ C) = (A ++ h :: B) ++ C := by
  rw [List.append_assoc, List.cons_append]

/-- 回写那一步的右文整形：

`(y^j ++ (s :: Z^R))^R ++ y :: (o^r ++ T) = w :: (Z' ++ s :: (y^(j+1) ++ (o^r ++ T)))`（`Z = w :: Z'`）。 -/
theorem unwrapY (j r : ℕ) (Z Z' T : List ΓL) (hZ : Z = w :: Z') :
    (List.replicate j y ++ (s :: Z.reverse)).reverse ++ y :: (List.replicate r o ++ T)
      = w :: (Z' ++ s :: (List.replicate (j + 1) y ++ (List.replicate r o ++ T))) := by
  rw [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.reverse_replicate]
  rw [List.append_assoc, StepErase.rep_shift j y (List.replicate r o ++ T)]
  simp only [hZ, List.cons_append, List.append_assoc, List.nil_append]

/-- `j = 0` 时的整形（`unwrapY` 的特例）。 -/
theorem unwrapY0 (r : ℕ) (Z Z' T : List ΓL) (hZ : Z = w :: Z') :
    (s :: Z.reverse).reverse ++ y :: (List.replicate r o ++ T)
      = w :: (Z' ++ s :: (y :: (List.replicate r o ++ T))) := by
  have h := unwrapY 0 r Z Z' T hZ
  rw [List.replicate_one, List.cons_append] at h
  simpa only [List.replicate_zero, List.nil_append, List.cons_append] using h

/-- **left 写机的一轮**（已写 `j` 个、已消费 `j` 个源段 `o`，`m` = 源段总数）：

```
o^j ++ L | x | Z ++ s :: y^j ++ o^(m-j) ++ T
  --(2|Z| + 2j + 8 步)-->
o^(j+1) ++ L | x | Z' ++ s :: y^(j+1) ++ o^(m-j-1) ++ T      （Z = w :: Z'）
```

`Z` = 「`x` 到 `s` 之间那一段」（左向布局 = 目标格剩下的 pad + 旧头格 + 下一格），
只要不含 `s` / `x`，头一格是 `w`（`x` 右推时落到 `w` 上）。 -/
theorem roundL (m j : ℕ) (Z Z' L1 T : List ΓL) (hZ : Z = w :: Z') (hj : j < m)
    (hZs : ∀ c ∈ Z, c ≠ s) (hZx : ∀ c ∈ Z, c ≠ x)
    (_hL : ∀ c ∈ L1, c ≠ x) :
    StepWrite.copyRun.run (2 * Z.length + 2 * j + 8)
      ⟨0, List.replicate j o ++ L1, x,
        Z ++ s :: (List.replicate j y ++ (List.replicate (m - j) o ++ T))⟩
      = ⟨0, List.replicate (j + 1) o ++ L1, x,
        Z' ++ s :: (List.replicate (j + 1) y ++ (List.replicate (m - j - 1) o ++ T))⟩ := by
  have hZs' : ∀ c ∈ Z', c ≠ s := fun c hc =>
    hZs c (by rw [hZ]; exact List.mem_cons_of_mem _ hc)
  have hZx' : ∀ c ∈ Z', c ≠ x := fun c hc =>
    hZx c (by rw [hZ]; exact List.mem_cons_of_mem _ hc)
  have hxr : (s :: Z.reverse).reverse = Z ++ [s] := by
    rw [List.reverse_cons, List.reverse_reverse]
  -- ① 右扫到 `s`
  have l1 := toSepAny Z (List.replicate j o ++ L1)
    (List.replicate j y ++ (List.replicate (m - j) o ++ T)) x hZs
    (by exact show x ≠ s from by decide)
  -- ② 源段头一格 + 尾部（构造上 `j < m`，所以源段非空）
  have hmsplit : List.replicate (m - j) o = o :: List.replicate (m - j - 1) o :=
    rep_split (m - j) (by omega)
  have hsrc : List.replicate j y ++ (List.replicate (m - j) o ++ T)
      = List.replicate j y ++ (o :: (List.replicate (m - j - 1) o ++ T)) := by
    rw [hmsplit, List.cons_append]
  rw [hsrc] at l1 ⊢
  -- ③ 进源段
  rcases j with _ | j'
  · -- 第 0 轮：直接消费第一个 `o`
    rw [List.replicate_zero, List.nil_append] at l1 ⊢
    have l2 := StepWrite.step_enter (Z.reverse ++ x :: L1) o (List.replicate (m - 0 - 1) o ++ T)
    have l3 := StepWrite.step_consume (s :: (Z.reverse ++ x :: L1))
      (List.replicate (m - 0 - 1) o ++ T)
    have l4 := StepWrite.backToX (s :: Z.reverse) L1 y (List.replicate (m - 0 - 1) o ++ T)
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact show s ≠ x from by decide
        · exact hZx c (List.mem_reverse.mp hc))
      (by decide)
    have l4' : StepWrite.copyRun.run ((s :: Z.reverse).length + 2)
        ⟨2, s :: (Z.reverse ++ x :: L1), y, List.replicate (m - 0 - 1) o ++ T⟩
        = ⟨3, L1, x, (s :: Z.reverse).reverse ++ y :: (List.replicate (m - 0 - 1) o ++ T)⟩ := by
      rw [show (⟨2, s :: (Z.reverse ++ x :: L1), y, List.replicate (m - 0 - 1) o ++ T⟩
            : Cfg (Fin 10) ΓL)
          = ⟨2, (s :: Z.reverse) ++ x :: L1, y, List.replicate (m - 0 - 1) o ++ T⟩ from by
        rw [List.cons_append]]
      exact l4
    have h4 := StepWrite.glue (StepWrite.glue (StepWrite.glue l1 l2) l3) l4'
    have h4' : StepWrite.copyRun.run ((Z.length + 1) + 1 + 1 + ((s :: Z.reverse).length + 2))
        ⟨0, L1, x, Z ++ s :: (o :: (List.replicate (m - 0 - 1) o ++ T))⟩
        = ⟨3, L1, x, w :: (Z' ++ s :: (y :: (List.replicate (m - 0 - 1) o ++ T)))⟩ := by
      rw [show (⟨3, L1, x, w :: (Z' ++ s :: (y :: (List.replicate (m - 0 - 1) o ++ T)))⟩
            : Cfg (Fin 10) ΓL)
          = ⟨3, L1, x, (s :: Z.reverse).reverse ++ y :: (List.replicate (m - 0 - 1) o ++ T)⟩ from by
        rw [unwrapY0 (m - 0 - 1) Z Z' T hZ]]
      exact h4
    have h5 := StepWrite.glue h4' (StepWrite.step_write L1
      (Z' ++ s :: (y :: (List.replicate (m - 0 - 1) o ++ T))))
    have hstep : 2 * Z.length + 2 * 0 + 8
        = (Z.length + 1) + 1 + 1 + ((s :: Z.reverse).length + 2) + 2 := by
      simp only [List.length_cons, List.length_reverse]; omega
    rw [hstep]
    exact h5
  · -- 第 `j'+1` 轮：跳过 `j'` 个 `y`
    rw [show List.replicate (j' + 1) y = y :: List.replicate j' y from rfl] at l1 ⊢
    have l2 := StepWrite.step_enter (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)) y
      (List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T)))
    have l3 := StepWrite.skipY j'
      (s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)))
      (List.replicate (m - (j' + 1) - 1) o ++ T)
    rw [show List.replicate j' y ++ y :: (s :: (Z.reverse ++ x
          :: (List.replicate (j' + 1) o ++ L1))) = List.replicate (j' + 1) y
        ++ (s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1))) from
      StepErase.rep_shift j' y _] at l3
    have l4 := StepWrite.backToX (List.replicate (j' + 1) y ++ (s :: Z.reverse))
      (List.replicate (j' + 1) o ++ L1) y (List.replicate (m - (j' + 1) - 1) o ++ T)
      (by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · rw [(List.mem_replicate.mp hc).2]; exact show y ≠ x from by decide
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact show s ≠ x from by decide
          · exact hZx c (List.mem_reverse.mp hc))
      (by decide)
    have l4' : StepWrite.copyRun.run
        ((List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2)
        ⟨2, List.replicate (j' + 1) y ++ s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o
            ++ L1)), y, List.replicate (m - (j' + 1) - 1) o ++ T⟩
        = ⟨3, List.replicate (j' + 1) o ++ L1, x,
            (List.replicate (j' + 1) y ++ (s :: Z.reverse)).reverse
              ++ y :: (List.replicate (m - (j' + 1) - 1) o ++ T)⟩ := by
      rw [show (⟨2, List.replicate (j' + 1) y ++ s :: (Z.reverse ++ x
              :: (List.replicate (j' + 1) o ++ L1)), y,
            List.replicate (m - (j' + 1) - 1) o ++ T⟩ : Cfg (Fin 10) ΓL)
          = ⟨2, (List.replicate (j' + 1) y ++ (s :: Z.reverse)) ++ x
              :: (List.replicate (j' + 1) o ++ L1), y,
            List.replicate (m - (j' + 1) - 1) o ++ T⟩ from by
        rw [assoc_cons]]
      exact l4
    have h4 := StepWrite.glue (StepWrite.glue (StepWrite.glue l1 l2) l3) l4'
    have h4' : StepWrite.copyRun.run
        ((Z.length + 1) + 1 + (j' + 2)
          + ((List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2))
        ⟨0, List.replicate (j' + 1) o ++ L1, x,
          Z ++ s :: (y :: (List.replicate j' y ++ (o
            :: (List.replicate (m - (j' + 1) - 1) o ++ T))))⟩
        = ⟨3, List.replicate (j' + 1) o ++ L1, x,
            w :: (Z' ++ s :: (List.replicate (j' + 2) y
              ++ (List.replicate (m - (j' + 1) - 1) o ++ T)))⟩ := by
      rw [show (⟨3, List.replicate (j' + 1) o ++ L1, x,
            w :: (Z' ++ s :: (List.replicate (j' + 2) y
              ++ (List.replicate (m - (j' + 1) - 1) o ++ T)))⟩ : Cfg (Fin 10) ΓL)
          = ⟨3, List.replicate (j' + 1) o ++ L1, x,
            (List.replicate (j' + 1) y ++ (s :: Z.reverse)).reverse
              ++ y :: (List.replicate (m - (j' + 1) - 1) o ++ T)⟩ from by
        rw [unwrapY (j' + 1) (m - (j' + 1) - 1) Z Z' T hZ]]
      exact h4
    have h5 := StepWrite.glue h4' (StepWrite.step_write (List.replicate (j' + 1) o ++ L1)
      (Z' ++ s :: (List.replicate (j' + 2) y
        ++ (List.replicate (m - (j' + 1) - 1) o ++ T))))
    have hstep : 2 * Z.length + 2 * (j' + 1) + 8
        = (Z.length + 1) + 1 + (j' + 2)
          + ((List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2) + 2 := by
      simp only [List.length_append, List.length_cons, List.length_reverse,
        List.length_replicate]; omega
    rw [hstep]
    rw [show List.replicate (j' + 2) o = o :: List.replicate (j' + 1) o from rfl]
    exact h5

end StepLeftWrite
end PvsNP
/-! ## 3. 合体：把磨段与写段串起来（`copyRunL := munchRun ▸ copyRun`）

磨段把目标格磨成 `x w^(W-1)`（`x` 在格子最左端），写段（原版 `copyRun`）从那里
`m` 轮把源段 `m` 个 `o` 搬到 `x` 左边、`x` 右移 `m` 格，最后复原源段。 -/

namespace PvsNP
namespace StepLeftWrite

open PvsNP Lookup Lookup.CfgCodec

/-- **写段整趟**（`m` 轮：消费完源段的 `m` 个 `o`，目标格写进 `m` 个 `o`）。

`Z_j = w^(W-1-j) ++ Rest`：每轮 `x` 右移一格，pad 段少一个 `w`；
每轮价格恒为 `2*(W-1+|Rest|) + 8`（右扫变短、跳 `y` 变长，正好抵消）。 -/
theorem roundsL (W m : ℕ) (Rest L1 T : List ΓL)
    (hRs : ∀ c ∈ Rest, c ≠ s) (hRx : ∀ c ∈ Rest, c ≠ x)
    (hL : ∀ c ∈ L1, c ≠ x) (hmW : m + 2 ≤ W) :
    ∀ j ≤ m,
      StepWrite.copyRun.run (j * (2 * (W - 1 + Rest.length) + 8))
        ⟨0, L1, x, List.replicate (W - 1) w ++ Rest
            ++ s :: (List.replicate m o ++ T)⟩
      = ⟨0, List.replicate j o ++ L1, x, List.replicate (W - 1 - j) w ++ Rest
            ++ s :: (List.replicate j y ++ (List.replicate (m - j) o ++ T))⟩ := by
  intro j hj
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ j ih =>
    have hj' : j ≤ m := by omega
    have hstep : (j + 1) * (2 * (W - 1 + Rest.length) + 8)
        = j * (2 * (W - 1 + Rest.length) + 8) + (2 * (W - 1 + Rest.length) + 8) := by
      ring
    rw [hstep, TM.run_add, ih hj']
    have hp : 1 ≤ W - 1 - j := by omega
    have hZeq : List.replicate (W - 1 - j) w ++ Rest
        = w :: (List.replicate (W - 1 - j - 1) w ++ Rest) :=
      cons_of_pad (W - 1 - j) Rest hp
    have hZs : ∀ c ∈ List.replicate (W - 1 - j) w ++ Rest, c ≠ s := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [(List.mem_replicate.mp hc).2]; exact show w ≠ s from by decide
      · exact hRs c hc
    have hZx : ∀ c ∈ List.replicate (W - 1 - j) w ++ Rest, c ≠ x := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [(List.mem_replicate.mp hc).2]; exact show w ≠ x from by decide
      · exact hRx c hc
    have h := roundL m j (List.replicate (W - 1 - j) w ++ Rest)
      (List.replicate (W - 1 - j - 1) w ++ Rest) L1 T hZeq (by omega) hZs hZx hL
    have hcost : 2 * (W - 1 + Rest.length) + 8
        = 2 * (List.replicate (W - 1 - j) w ++ Rest).length + 2 * j + 8 := by
      rw [List.length_append, List.length_replicate]; omega
    rw [hcost, h]
    rw [show W - 1 - j - 1 = W - 1 - (j + 1) by omega]
    rw [show m - j - 1 = m - (j + 1) by omega]

/-- **写段出口**（源段空了：`m` 个 `y` + `z`）：走到接受态 `8`，头落在源段的 `z` 上，
目标格已写满 `m` 个 `o`、`x` 就位，源段复原成 `o^m`。 -/
theorem exitL (W m : ℕ) (Rest L1 R : List ΓL)
    (hRs : ∀ c ∈ Rest, c ≠ s) (hRx : ∀ c ∈ Rest, c ≠ x)
    (hL : ∀ c ∈ L1, c ≠ x) (hm : 1 ≤ m) (hmW : m + 2 ≤ W) :
    StepWrite.copyRun.run ((W - 1 - m + Rest.length) + 3 * m + 6)
      ⟨0, List.replicate m o ++ L1, x, List.replicate (W - 1 - m) w ++ Rest
          ++ s :: (List.replicate m y ++ z :: R)⟩
      = ⟨8, List.replicate m o ++ (s :: ((List.replicate (W - 1 - m) w ++ Rest).reverse
            ++ (x :: (List.replicate m o ++ L1)))), z, R⟩ := by
  set Z : List ΓL := List.replicate (W - 1 - m) w ++ Rest with hZdef
  have hZs : ∀ c ∈ Z, c ≠ s := by
    intro c hc
    rw [hZdef] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [(List.mem_replicate.mp hc).2]; exact show w ≠ s from by decide
    · exact hRs c hc
  have hZx : ∀ c ∈ Z, c ≠ x := by
    intro c hc
    rw [hZdef] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [(List.mem_replicate.mp hc).2]; exact show w ≠ x from by decide
    · exact hRx c hc
  have hym : List.replicate m y = y :: List.replicate (m - 1) y := rep_split_c y m hm
  rw [hym]
  -- ① 右扫到 `s`
  have l1 := toSepAny Z (List.replicate m o ++ L1)
    (y :: (List.replicate (m - 1) y ++ z :: R)) x hZs (by exact show x ≠ s from by decide)
  -- ② 进源段（站在第一个 `y` 上）
  have l2 := StepWrite.step_enter (Z.reverse ++ x :: (List.replicate m o ++ L1)) y
    (List.replicate (m - 1) y ++ z :: R)
  -- ③ 跳过剩下 `m-1` 个 `y`，撞 `z` 进 `5`
  have l3 := StepWrite.skipToZ (m - 1) (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))) R
  have hshift : List.replicate (m - 1) y ++ y :: (s :: (Z.reverse ++ x
        :: (List.replicate m o ++ L1))) = List.replicate m y
      ++ (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))) := by
    rw [StepErase.rep_shift (m - 1) y (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))),
      show m - 1 + 1 = m by omega]
  rw [hshift] at l3
  -- ④ 左扫回 `s`
  have l4 := StepWrite.leftOverY m (Z.reverse ++ x :: (List.replicate m o ++ L1)) z R
    (Or.inr rfl)
  have l4' : StepWrite.copyRun.run (m + 1)
      ⟨5, List.replicate m y ++ (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))), z, R⟩
      = ⟨5, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
          y :: (List.replicate (m - 1) y ++ z :: R)⟩ := by
    rw [show (⟨5, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
          y :: (List.replicate (m - 1) y ++ z :: R)⟩ : Cfg (Fin 10) ΓL)
        = ⟨5, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
          List.replicate m y ++ z :: R⟩ from by
      rw [hym]
      rfl]
    exact l4
  -- ⑤ 站到源段第一个 `y` 上
  have l5 := StepWrite.step_atS5 (Z.reverse ++ x :: (List.replicate m o ++ L1)) y
    (List.replicate (m - 1) y ++ z :: R)
  -- ⑥ 复原源段的 `y` → `o`，接受
  have l6 : StepWrite.copyRun.run (m + 1)
      ⟨7, s :: (Z.reverse ++ x :: (List.replicate m o ++ L1)), y,
        List.replicate (m - 1) y ++ z :: R⟩
      = ⟨8, List.replicate m o ++ (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))),
          z, R⟩ := by
    have h := StepWrite.copy_restore (m - 1) (s :: (Z.reverse ++ x
      :: (List.replicate m o ++ L1))) R
    rw [show m - 1 + 2 = m + 1 by omega] at h
    rw [h]
    rw [StepErase.rep_shift (m - 1) o (s :: (Z.reverse ++ x
      :: (List.replicate m o ++ L1))), show m - 1 + 1 = m by omega]
  have h := StepWrite.glue (StepWrite.glue (StepWrite.glue (StepWrite.glue
    (StepWrite.glue l1 l2) l3) l4') l5) l6
  have hZlen : Z.length = (W - 1 - m) + Rest.length := by
    rw [hZdef, List.length_append, List.length_replicate]
  have hstep : (W - 1 - m + Rest.length) + 3 * m + 6
      = (Z.length + 1) + 1 + (m - 1 + 2) + (m + 1) + 1 + (m + 1) := by
    rw [hZlen]; omega
  rw [hstep]
  exact h

end StepLeftWrite
end PvsNP

/-! ## 4. 写段安全半句（不进 `8` 接受 / `9` 拒绝）——`TM.seq` 交接用

分段复用 `StepA.cr_*`（对任意 `A`/`B`/`S` 通用）；只有「右扫到 `s`」那段换成
任意 `X` 版 `cr_toSepAny`（`StepA.cr_toSep` 只认 `replicate n w`）。 -/

namespace PvsNP
namespace StepLeftWrite

open PvsNP Lookup Lookup.CfgCodec

/-- 没停机（既不是接受 `8`，也不是拒绝 `9`）。 -/
def Safe (c : Cfg (Fin 10) ΓL) : Prop := c.state ≠ (8 : Fin 10) ∧ c.state ≠ (9 : Fin 10)

/-- 起点状态不是 `8` / `9` 时，一步之内（`i < 1`）不会停机。 -/
theorem cr_one (A : List ΓL) (g : ΓL) (S : List ΓL) (q : Fin 10)
    (h8 : q ≠ (8 : Fin 10)) (h9 : q ≠ (9 : Fin 10)) :
    ∀ i < 1, Safe (StepWrite.copyRun.run i ⟨q, A, g, S⟩) := by
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨?_, ?_⟩
  · simpa [Safe, TM.run] using h8
  · simpa [Safe, TM.run] using h9

/-- 右扫（`X` 任意，只要不含 `s`）：`|X|+1` 步内状态恒 `0`，不进 `8` / `9`。 -/
theorem cr_toSepAny (X : List ΓL) (i : ℕ) (A S : List ΓL) (g : ΓL)
    (hX : ∀ c ∈ X, c ≠ s) (hg : g ≠ s) (hi : i ≤ X.length + 1) :
    Safe (StepWrite.copyRun.run i ⟨0, A, g, X ++ s :: S⟩) :=
  match i with
  | 0 => by
    show Safe (StepWrite.copyRun.run 0 ⟨0, A, g, X ++ s :: S⟩)
    refine ⟨?_, ?_⟩ <;> simp [Safe, TM.run]
  | j + 1 => by
    rw [show j + 1 = 1 + j by omega]
    cases X with
    | nil =>
      have hj : j = 0 := by simp only [List.length_nil, Nat.zero_add] at hi; omega
      subst hj
      show Safe (StepWrite.copyRun.run (1 + 0) ⟨0, A, g, s :: S⟩)
      rw [show 1 + 0 = 1 from rfl, StepWrite.step_right A s S g hg]
      refine ⟨?_, ?_⟩ <;> simp [Safe, TM.run]
    | cons c X =>
      have hc : c ≠ s := hX c (List.mem_cons_self ..)
      have hX' : ∀ d ∈ X, d ≠ s := fun d hd => hX d (List.mem_cons_of_mem _ hd)
      have hj : j ≤ X.length + 1 := by simp only [List.length_cons] at hi; omega
      show Safe (StepWrite.copyRun.run (1 + j) ⟨0, A, g, c :: (X ++ s :: S)⟩)
      rw [TM.run_add, StepWrite.step_right A c (X ++ s :: S) g hg]
      exact cr_toSepAny X j (g :: A) S c hX' hc hj

/-- 一轮写段的安全半句（`j < m`，源段非空）：`2|Z| + 2j + 8` 步内不停机。 -/
theorem roundL_safe (m j : ℕ) (Z Z' L1 T : List ΓL) (hZ : Z = w :: Z') (hj : j < m)
    (hZs : ∀ c ∈ Z, c ≠ s) (hZx : ∀ c ∈ Z, c ≠ x) :
    ∀ i < 2 * Z.length + 2 * j + 8,
      Safe (StepWrite.copyRun.run i ⟨0, List.replicate j o ++ L1, x,
        Z ++ s :: (List.replicate j y ++ (List.replicate (m - j) o ++ T))⟩) := by
  have hmsplit : List.replicate (m - j) o = o :: List.replicate (m - j - 1) o :=
    rep_split (m - j) (by omega)
  have hsrc : List.replicate j y ++ (List.replicate (m - j) o ++ T)
      = List.replicate j y ++ (o :: (List.replicate (m - j - 1) o ++ T)) := by
    rw [hmsplit, List.cons_append]
  rw [hsrc]
  have hA : ∀ c ∈ (s :: Z.reverse), c ≠ x := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact show s ≠ x from by decide
    · exact hZx c (List.mem_reverse.mp hc)
  rcases j with _ | j'
  · -- 第 0 轮
    rw [List.replicate_zero, List.nil_append]
    have h1 : ∀ i < Z.length + 1,
        Safe (StepWrite.copyRun.run i ⟨0, L1, x,
          Z ++ s :: (o :: (List.replicate (m - 0 - 1) o ++ T))⟩) :=
      fun i hi => cr_toSepAny Z i L1 (o :: (List.replicate (m - 0 - 1) o ++ T)) x hZs
        (by decide) (by omega)
    have h2 : ∀ i < 1,
        Safe (StepWrite.copyRun.run i ⟨0, Z.reverse ++ x :: L1, s,
          o :: (List.replicate (m - 0 - 1) o ++ T)⟩) :=
      cr_one (Z.reverse ++ x :: L1) s (o :: (List.replicate (m - 0 - 1) o ++ T)) 0
        (by decide) (by decide)
    have h3 : ∀ i < 1,
        Safe (StepWrite.copyRun.run i ⟨1, s :: (Z.reverse ++ x :: L1), o,
          List.replicate (m - 0 - 1) o ++ T⟩) :=
      cr_one (s :: (Z.reverse ++ x :: L1)) o (List.replicate (m - 0 - 1) o ++ T) 1
        (by decide) (by decide)
    have h4 : ∀ i < (s :: Z.reverse).length + 2,
        Safe (StepWrite.copyRun.run i ⟨2, (s :: Z.reverse) ++ x :: L1, y,
          List.replicate (m - 0 - 1) o ++ T⟩) :=
      fun i hi => StepA.cr_backToX (s :: Z.reverse) L1 y
        (List.replicate (m - 0 - 1) o ++ T) i hA (by decide) (by omega)
    have h5 : ∀ i < 2,
        Safe (StepWrite.copyRun.run i ⟨3, L1, x,
          w :: (Z' ++ s :: (y :: (List.replicate (m - 0 - 1) o ++ T)))⟩) :=
      fun i hi => StepA.cr_write L1
        (Z' ++ s :: (y :: (List.replicate (m - 0 - 1) o ++ T))) i (by omega)
    have hcost : 2 * Z.length + 2 * 0 + 8
        = (Z.length + 1) + (1 + (1 + (((s :: Z.reverse).length + 2) + 2))) := by
      simp only [List.length_cons, List.length_reverse]; omega
    rw [hcost]
    refine StepA.cr_safe_add
      (c := ⟨0, L1, x, Z ++ s :: (o :: (List.replicate (m - 0 - 1) o ++ T))⟩)
      (c1 := ⟨0, Z.reverse ++ x :: L1, s, o :: (List.replicate (m - 0 - 1) o ++ T)⟩)
      (t1 := Z.length + 1) (t2 := 1 + (1 + (((s :: Z.reverse).length + 2) + 2))) ?_ h1 ?_
    · exact toSepAny Z L1 (o :: (List.replicate (m - 0 - 1) o ++ T)) x hZs (by decide)
    refine StepA.cr_safe_add
      (c := ⟨0, Z.reverse ++ x :: L1, s, o :: (List.replicate (m - 0 - 1) o ++ T)⟩)
      (c1 := ⟨1, s :: (Z.reverse ++ x :: L1), o, List.replicate (m - 0 - 1) o ++ T⟩)
      (t1 := 1) (t2 := 1 + (((s :: Z.reverse).length + 2) + 2))
      (StepWrite.step_enter (Z.reverse ++ x :: L1) o (List.replicate (m - 0 - 1) o ++ T))
      h2 ?_
    have hr3 : StepWrite.copyRun.run 1
        ⟨1, s :: (Z.reverse ++ x :: L1), o, List.replicate (m - 0 - 1) o ++ T⟩
        = ⟨2, (s :: Z.reverse) ++ x :: L1, y, List.replicate (m - 0 - 1) o ++ T⟩ := by
      show StepWrite.copyRun.run 1
          ⟨1, s :: (Z.reverse ++ x :: L1), o, List.replicate (m - 0 - 1) o ++ T⟩
        = ⟨2, s :: (Z.reverse ++ x :: L1), y, List.replicate (m - 0 - 1) o ++ T⟩
      exact StepWrite.step_consume (s :: (Z.reverse ++ x :: L1))
        (List.replicate (m - 0 - 1) o ++ T)
    refine StepA.cr_safe_add
      (c := ⟨1, s :: (Z.reverse ++ x :: L1), o, List.replicate (m - 0 - 1) o ++ T⟩)
      (c1 := ⟨2, (s :: Z.reverse) ++ x :: L1, y, List.replicate (m - 0 - 1) o ++ T⟩)
      (t1 := 1) (t2 := ((s :: Z.reverse).length + 2) + 2) hr3 h3 ?_
    have hr4 : StepWrite.copyRun.run ((s :: Z.reverse).length + 2)
        ⟨2, (s :: Z.reverse) ++ x :: L1, y, List.replicate (m - 0 - 1) o ++ T⟩
        = ⟨3, L1, x, w :: (Z' ++ s :: (y :: (List.replicate (m - 0 - 1) o ++ T)))⟩ := by
      rw [← unwrapY0 (m - 0 - 1) Z Z' T hZ]
      exact StepWrite.backToX (s :: Z.reverse) L1 y
        (List.replicate (m - 0 - 1) o ++ T) hA (by decide)
    exact StepA.cr_safe_add
      (c := ⟨2, (s :: Z.reverse) ++ x :: L1, y, List.replicate (m - 0 - 1) o ++ T⟩)
      (c1 := ⟨3, L1, x, w :: (Z' ++ s :: (y :: (List.replicate (m - 0 - 1) o ++ T)))⟩)
      (t1 := (s :: Z.reverse).length + 2) (t2 := 2) hr4 h4 h5
  · -- 第 `j'+1` 轮
    rw [show List.replicate (j' + 1) y = y :: List.replicate j' y from rfl]
    have h1 : ∀ i < Z.length + 1,
        Safe (StepWrite.copyRun.run i ⟨0, List.replicate (j' + 1) o ++ L1, x,
          Z ++ s :: (y :: (List.replicate j' y
            ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T))))⟩) :=
      fun i hi => cr_toSepAny Z i (List.replicate (j' + 1) o ++ L1)
        (y :: (List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T)))) x
        hZs (by decide) (by omega)
    have h2 : ∀ i < 1,
        Safe (StepWrite.copyRun.run i ⟨0, Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1), s,
          y :: (List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T)))⟩) :=
      cr_one (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)) s
        (y :: (List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T)))) 0
        (by decide) (by decide)
    have h3 : ∀ i < j' + 2,
        Safe (StepWrite.copyRun.run i
          ⟨1, s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)), y,
            List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T))⟩) :=
      fun i hi => StepA.cr_skipY j' i
        (s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)))
        (List.replicate (m - (j' + 1) - 1) o ++ T) (by omega)
    have h4 : ∀ i < (List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2,
        Safe (StepWrite.copyRun.run i
          ⟨2, (List.replicate (j' + 1) y ++ (s :: Z.reverse)) ++ x
            :: (List.replicate (j' + 1) o ++ L1), y,
            List.replicate (m - (j' + 1) - 1) o ++ T⟩) :=
      fun i hi => StepA.cr_backToX (List.replicate (j' + 1) y ++ (s :: Z.reverse))
        (List.replicate (j' + 1) o ++ L1) y (List.replicate (m - (j' + 1) - 1) o ++ T) i
        (by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rw [(List.mem_replicate.mp hc).2]; exact show y ≠ x from by decide
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact show s ≠ x from by decide
            · exact hZx c (List.mem_reverse.mp hc))
        (by decide) (by omega)
    have h5 : ∀ i < 2,
        Safe (StepWrite.copyRun.run i
          ⟨3, List.replicate (j' + 1) o ++ L1, x,
            w :: (Z' ++ s :: (List.replicate (j' + 2) y
              ++ (List.replicate (m - (j' + 1) - 1) o ++ T)))⟩) :=
      fun i hi => StepA.cr_write (List.replicate (j' + 1) o ++ L1)
        (Z' ++ s :: (List.replicate (j' + 2) y
          ++ (List.replicate (m - (j' + 1) - 1) o ++ T))) i (by omega)
    have hcost : 2 * Z.length + 2 * (j' + 1) + 8
        = (Z.length + 1) + (1 + ((j' + 2)
          + (((List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2) + 2))) := by
      simp only [List.length_append, List.length_cons, List.length_reverse,
        List.length_replicate]; omega
    rw [hcost]
    refine StepA.cr_safe_add
      (c := ⟨0, List.replicate (j' + 1) o ++ L1, x,
        Z ++ s :: (y :: (List.replicate j' y
          ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T))))⟩)
      (c1 := ⟨0, Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1), s,
        y :: (List.replicate j' y
          ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T)))⟩)
      (t1 := Z.length + 1)
      (t2 := 1 + ((j' + 2)
        + (((List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2) + 2))) ?_ h1 ?_
    · exact toSepAny Z (List.replicate (j' + 1) o ++ L1)
        (y :: (List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T)))) x
        hZs (by decide)
    refine StepA.cr_safe_add
      (c := ⟨0, Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1), s,
        y :: (List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T)))⟩)
      (c1 := ⟨1, s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)), y,
        List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T))⟩)
      (t1 := 1) (t2 := (j' + 2)
        + (((List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2) + 2))
      (StepWrite.step_enter (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)) y
        (List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T)))) h2 ?_
    have hskip := StepWrite.skipY j'
      (s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)))
      (List.replicate (m - (j' + 1) - 1) o ++ T)
    rw [show List.replicate j' y ++ y :: (s :: (Z.reverse ++ x
          :: (List.replicate (j' + 1) o ++ L1))) = List.replicate (j' + 1) y
        ++ (s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1))) from
      StepErase.rep_shift j' y (s :: (Z.reverse ++ x
        :: (List.replicate (j' + 1) o ++ L1)))] at hskip
    have hr3 : StepWrite.copyRun.run (j' + 2)
        ⟨1, s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)), y,
          List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T))⟩
        = ⟨2, (List.replicate (j' + 1) y ++ (s :: Z.reverse)) ++ x
            :: (List.replicate (j' + 1) o ++ L1), y,
            List.replicate (m - (j' + 1) - 1) o ++ T⟩ := by
      rw [← assoc_cons (List.replicate (j' + 1) y) s Z.reverse
        (x :: (List.replicate (j' + 1) o ++ L1))]
      exact hskip
    refine StepA.cr_safe_add
      (c := ⟨1, s :: (Z.reverse ++ x :: (List.replicate (j' + 1) o ++ L1)), y,
        List.replicate j' y ++ (o :: (List.replicate (m - (j' + 1) - 1) o ++ T))⟩)
      (c1 := ⟨2, (List.replicate (j' + 1) y ++ (s :: Z.reverse)) ++ x
        :: (List.replicate (j' + 1) o ++ L1), y,
        List.replicate (m - (j' + 1) - 1) o ++ T⟩)
      (t1 := j' + 2)
      (t2 := ((List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2) + 2)
      hr3 h3 ?_
    have hr4 : StepWrite.copyRun.run
        ((List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2)
        ⟨2, (List.replicate (j' + 1) y ++ (s :: Z.reverse)) ++ x
          :: (List.replicate (j' + 1) o ++ L1), y,
          List.replicate (m - (j' + 1) - 1) o ++ T⟩
        = ⟨3, List.replicate (j' + 1) o ++ L1, x,
            w :: (Z' ++ s :: (List.replicate (j' + 2) y
              ++ (List.replicate (m - (j' + 1) - 1) o ++ T)))⟩ := by
      rw [← unwrapY (j' + 1) (m - (j' + 1) - 1) Z Z' T hZ]
      exact StepWrite.backToX (List.replicate (j' + 1) y ++ (s :: Z.reverse))
        (List.replicate (j' + 1) o ++ L1) y (List.replicate (m - (j' + 1) - 1) o ++ T)
        (by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rw [(List.mem_replicate.mp hc).2]; exact show y ≠ x from by decide
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact show s ≠ x from by decide
            · exact hZx c (List.mem_reverse.mp hc))
        (by decide)
    exact StepA.cr_safe_add
      (c := ⟨2, (List.replicate (j' + 1) y ++ (s :: Z.reverse)) ++ x
        :: (List.replicate (j' + 1) o ++ L1), y,
        List.replicate (m - (j' + 1) - 1) o ++ T⟩)
      (c1 := ⟨3, List.replicate (j' + 1) o ++ L1, x,
        w :: (Z' ++ s :: (List.replicate (j' + 2) y
          ++ (List.replicate (m - (j' + 1) - 1) o ++ T)))⟩)
      (t1 := (List.replicate (j' + 1) y ++ (s :: Z.reverse)).length + 2) (t2 := 2) hr4 h4 h5

/-- 写段前 `j` 轮的安全半句（`j ≤ m`）。 -/
theorem roundsL_safe (W m : ℕ) (Rest L1 T : List ΓL)
    (hRs : ∀ c ∈ Rest, c ≠ s) (hRx : ∀ c ∈ Rest, c ≠ x)
    (hL : ∀ c ∈ L1, c ≠ x) (hmW : m + 2 ≤ W) :
    ∀ j ≤ m, ∀ i < j * (2 * (W - 1 + Rest.length) + 8),
      Safe (StepWrite.copyRun.run i ⟨0, L1, x, List.replicate (W - 1) w ++ Rest
        ++ s :: (List.replicate m o ++ T)⟩) := by
  intro j hj
  induction j with
  | zero =>
    intro i hi
    rw [Nat.zero_mul] at hi
    omega
  | succ j ih =>
    have hj' : j ≤ m := by omega
    have hstep : (j + 1) * (2 * (W - 1 + Rest.length) + 8)
        = j * (2 * (W - 1 + Rest.length) + 8) + (2 * (W - 1 + Rest.length) + 8) := by
      ring
    rw [hstep]
    have hp : 1 ≤ W - 1 - j := by omega
    have hZeq : List.replicate (W - 1 - j) w ++ Rest
        = w :: (List.replicate (W - 1 - j - 1) w ++ Rest) :=
      cons_of_pad (W - 1 - j) Rest hp
    have hZs : ∀ c ∈ List.replicate (W - 1 - j) w ++ Rest, c ≠ s := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [(List.mem_replicate.mp hc).2]; exact show w ≠ s from by decide
      · exact hRs c hc
    have hZx : ∀ c ∈ List.replicate (W - 1 - j) w ++ Rest, c ≠ x := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [(List.mem_replicate.mp hc).2]; exact show w ≠ x from by decide
      · exact hRx c hc
    refine StepA.cr_safe_add
      (c := ⟨0, L1, x, List.replicate (W - 1) w ++ Rest
        ++ s :: (List.replicate m o ++ T)⟩)
      (c1 := ⟨0, List.replicate j o ++ L1, x, List.replicate (W - 1 - j) w ++ Rest
        ++ s :: (List.replicate j y ++ (List.replicate (m - j) o ++ T))⟩)
      (t1 := j * (2 * (W - 1 + Rest.length) + 8))
      (t2 := 2 * (W - 1 + Rest.length) + 8)
      (roundsL W m Rest L1 T hRs hRx hL hmW j hj') (ih hj') ?_
    intro k hk
    have hcost : 2 * (W - 1 + Rest.length) + 8
        = 2 * (List.replicate (W - 1 - j) w ++ Rest).length + 2 * j + 8 := by
      rw [List.length_append, List.length_replicate]; omega
    rw [hcost] at hk
    exact roundL_safe m j (List.replicate (W - 1 - j) w ++ Rest)
      (List.replicate (W - 1 - j - 1) w ++ Rest) L1 T hZeq (by omega) hZs hZx k hk

/-- 写段出口的安全半句。 -/
theorem exitL_safe (W m : ℕ) (Rest L1 R : List ΓL)
    (hRs : ∀ c ∈ Rest, c ≠ s) (hRx : ∀ c ∈ Rest, c ≠ x)
    (hL : ∀ c ∈ L1, c ≠ x) (hm : 1 ≤ m) (hmW : m + 2 ≤ W) :
    ∀ i < (W - 1 - m + Rest.length) + 3 * m + 6,
      Safe (StepWrite.copyRun.run i ⟨0, List.replicate m o ++ L1, x,
        List.replicate (W - 1 - m) w ++ Rest ++ s :: (List.replicate m y ++ z :: R)⟩) := by
  set Z : List ΓL := List.replicate (W - 1 - m) w ++ Rest with hZdef
  have hZs : ∀ c ∈ Z, c ≠ s := by
    intro c hc
    rw [hZdef] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [(List.mem_replicate.mp hc).2]; exact show w ≠ s from by decide
    · exact hRs c hc
  have hZx : ∀ c ∈ Z, c ≠ x := by
    intro c hc
    rw [hZdef] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [(List.mem_replicate.mp hc).2]; exact show w ≠ x from by decide
    · exact hRx c hc
  have hym : List.replicate m y = y :: List.replicate (m - 1) y := rep_split_c y m hm
  rw [hym]
  have h1 : ∀ i < Z.length + 1,
      Safe (StepWrite.copyRun.run i ⟨0, List.replicate m o ++ L1, x,
        Z ++ s :: (y :: (List.replicate (m - 1) y ++ z :: R))⟩) :=
    fun i hi => cr_toSepAny Z i (List.replicate m o ++ L1)
      (y :: (List.replicate (m - 1) y ++ z :: R)) x hZs (by decide) (by omega)
  have h2 : ∀ i < 1,
      Safe (StepWrite.copyRun.run i ⟨0, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
        y :: (List.replicate (m - 1) y ++ z :: R)⟩) :=
    cr_one (Z.reverse ++ x :: (List.replicate m o ++ L1)) s
      (y :: (List.replicate (m - 1) y ++ z :: R)) 0 (by decide) (by decide)
  have h3 : ∀ i < m - 1 + 2,
      Safe (StepWrite.copyRun.run i ⟨1, s :: (Z.reverse ++ x :: (List.replicate m o ++ L1)), y,
        List.replicate (m - 1) y ++ z :: R⟩) :=
    fun i hi => StepA.cr_skipZ (m - 1) i (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1)))
      R (by omega)
  have h4 : ∀ i < m + 1,
      Safe (StepWrite.copyRun.run i ⟨5, List.replicate m y
        ++ (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))), z, R⟩) :=
    fun i hi => by
      have h := StepA.cr_leftY m i (Z.reverse ++ x :: (List.replicate m o ++ L1)) z R
        (Or.inr rfl) (by omega)
      simp only [Safe, h]
      decide
  have h5 : ∀ i < 1,
      Safe (StepWrite.copyRun.run i ⟨5, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
        y :: (List.replicate (m - 1) y ++ z :: R)⟩) :=
    cr_one (Z.reverse ++ x :: (List.replicate m o ++ L1)) s
      (y :: (List.replicate (m - 1) y ++ z :: R)) 5 (by decide) (by decide)
  have h6 : ∀ i < m + 1,
      Safe (StepWrite.copyRun.run i ⟨7, s :: (Z.reverse ++ x :: (List.replicate m o ++ L1)), y,
        List.replicate (m - 1) y ++ z :: R⟩) :=
    fun i hi => by
      have h := StepA.cr_restore (m - 1) i
        (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))) R (by omega)
      simp only [Safe, h]
      decide
  have hZlen : Z.length = (W - 1 - m) + Rest.length := by
    rw [hZdef, List.length_append, List.length_replicate]
  have hstep : (W - 1 - m + Rest.length) + 3 * m + 6
      = (Z.length + 1) + (1 + ((m - 1 + 2) + ((m + 1) + (1 + (m + 1))))) := by
    rw [hZlen]; omega
  rw [hstep]
  refine StepA.cr_safe_add
    (c := ⟨0, List.replicate m o ++ L1, x,
      Z ++ s :: (y :: (List.replicate (m - 1) y ++ z :: R))⟩)
    (c1 := ⟨0, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
      y :: (List.replicate (m - 1) y ++ z :: R)⟩)
    (t1 := Z.length + 1) (t2 := 1 + ((m - 1 + 2) + ((m + 1) + (1 + (m + 1)))))
    (toSepAny Z (List.replicate m o ++ L1) (y :: (List.replicate (m - 1) y ++ z :: R)) x
      hZs (by decide)) h1 ?_
  refine StepA.cr_safe_add
    (c := ⟨0, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
      y :: (List.replicate (m - 1) y ++ z :: R)⟩)
    (c1 := ⟨1, s :: (Z.reverse ++ x :: (List.replicate m o ++ L1)), y,
      List.replicate (m - 1) y ++ z :: R⟩)
    (t1 := 1) (t2 := (m - 1 + 2) + ((m + 1) + (1 + (m + 1))))
    (StepWrite.step_enter (Z.reverse ++ x :: (List.replicate m o ++ L1)) y
      (List.replicate (m - 1) y ++ z :: R)) h2 ?_
  have hr3 : StepWrite.copyRun.run (m - 1 + 2)
      ⟨1, s :: (Z.reverse ++ x :: (List.replicate m o ++ L1)), y,
        List.replicate (m - 1) y ++ z :: R⟩
      = ⟨5, List.replicate m y ++ (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))),
          z, R⟩ := by
    have h := StepWrite.skipToZ (m - 1)
      (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))) R
    rw [show List.replicate (m - 1) y ++ y :: (s :: (Z.reverse ++ x
          :: (List.replicate m o ++ L1))) = List.replicate m y
        ++ (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))) from by
      rw [StepErase.rep_shift (m - 1) y (s :: (Z.reverse ++ x
          :: (List.replicate m o ++ L1))), show m - 1 + 1 = m by omega]] at h
    exact h
  refine StepA.cr_safe_add
    (c := ⟨1, s :: (Z.reverse ++ x :: (List.replicate m o ++ L1)), y,
      List.replicate (m - 1) y ++ z :: R⟩)
    (c1 := ⟨5, List.replicate m y ++ (s :: (Z.reverse ++ x
      :: (List.replicate m o ++ L1))), z, R⟩)
    (t1 := m - 1 + 2) (t2 := (m + 1) + (1 + (m + 1))) hr3 h3 ?_
  have hr4 : StepWrite.copyRun.run (m + 1)
      ⟨5, List.replicate m y ++ (s :: (Z.reverse ++ x :: (List.replicate m o ++ L1))), z, R⟩
      = ⟨5, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
          y :: (List.replicate (m - 1) y ++ z :: R)⟩ := by
    rw [show (⟨5, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
          y :: (List.replicate (m - 1) y ++ z :: R)⟩ : Cfg (Fin 10) ΓL)
        = ⟨5, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
            List.replicate m y ++ z :: R⟩ from by rw [hym]; rfl]
    exact StepWrite.leftOverY m (Z.reverse ++ x :: (List.replicate m o ++ L1)) z R (Or.inr rfl)
  refine StepA.cr_safe_add
    (c := ⟨5, List.replicate m y ++ (s :: (Z.reverse ++ x
      :: (List.replicate m o ++ L1))), z, R⟩)
    (c1 := ⟨5, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
      y :: (List.replicate (m - 1) y ++ z :: R)⟩)
    (t1 := m + 1) (t2 := 1 + (m + 1)) hr4 h4 ?_
  exact StepA.cr_safe_add
    (c := ⟨5, Z.reverse ++ x :: (List.replicate m o ++ L1), s,
      y :: (List.replicate (m - 1) y ++ z :: R)⟩)
    (c1 := ⟨7, s :: (Z.reverse ++ x :: (List.replicate m o ++ L1)), y,
      List.replicate (m - 1) y ++ z :: R⟩)
    (t1 := 1) (t2 := m + 1)
    (StepWrite.step_atS5 (Z.reverse ++ x :: (List.replicate m o ++ L1)) y
      (List.replicate (m - 1) y ++ z :: R)) h5 h6

/-- 写段整趟（`m` 轮 + 出口）。 -/
theorem writeL_run (W m : ℕ) (Rest L1 R : List ΓL)
    (hRs : ∀ c ∈ Rest, c ≠ s) (hRx : ∀ c ∈ Rest, c ≠ x)
    (hL : ∀ c ∈ L1, c ≠ x) (hm : 1 ≤ m) (hmW : m + 2 ≤ W) :
    StepWrite.copyRun.run
      (m * (2 * (W - 1 + Rest.length) + 8) + ((W - 1 - m + Rest.length) + 3 * m + 6))
      ⟨0, L1, x, List.replicate (W - 1) w ++ Rest ++ s :: (List.replicate m o ++ z :: R)⟩
      = ⟨8, List.replicate m o ++ (s :: ((List.replicate (W - 1 - m) w ++ Rest).reverse
            ++ (x :: (List.replicate m o ++ L1)))), z, R⟩ := by
  rw [TM.run_add]
  rw [roundsL W m Rest L1 (z :: R) hRs hRx hL hmW m le_rfl]
  rw [show List.replicate m y ++ (List.replicate (m - m) o ++ z :: R)
      = List.replicate m y ++ (z :: R) from by
    rw [Nat.sub_self, List.replicate_zero, List.nil_append]]
  exact exitL W m Rest L1 R hRs hRx hL hm hmW

/-- 写段整趟的安全半句。 -/
theorem writeL_safe (W m : ℕ) (Rest L1 R : List ΓL)
    (hRs : ∀ c ∈ Rest, c ≠ s) (hRx : ∀ c ∈ Rest, c ≠ x)
    (hL : ∀ c ∈ L1, c ≠ x) (hm : 1 ≤ m) (hmW : m + 2 ≤ W) :
    ∀ i < m * (2 * (W - 1 + Rest.length) + 8) + ((W - 1 - m + Rest.length) + 3 * m + 6),
      Safe (StepWrite.copyRun.run i ⟨0, L1, x,
        List.replicate (W - 1) w ++ Rest ++ s :: (List.replicate m o ++ z :: R)⟩) := by
  refine StepA.cr_safe_add
    (c := ⟨0, L1, x, List.replicate (W - 1) w ++ Rest
      ++ s :: (List.replicate m o ++ z :: R)⟩)
    (c1 := ⟨0, List.replicate m o ++ L1, x, List.replicate (W - 1 - m) w ++ Rest
      ++ s :: (List.replicate m y ++ (List.replicate (m - m) o ++ z :: R))⟩)
    (t1 := m * (2 * (W - 1 + Rest.length) + 8))
    (t2 := (W - 1 - m + Rest.length) + 3 * m + 6)
    (roundsL W m Rest L1 (z :: R) hRs hRx hL hmW m le_rfl)
    (roundsL_safe W m Rest L1 (z :: R) hRs hRx hL hmW m le_rfl) ?_
  intro i hi
  rw [show (⟨0, List.replicate m o ++ L1, x, List.replicate (W - 1 - m) w ++ Rest
        ++ s :: (List.replicate m y ++ (List.replicate (m - m) o ++ z :: R))⟩ : Cfg (Fin 10) ΓL)
      = ⟨0, List.replicate m o ++ L1, x, List.replicate (W - 1 - m) w ++ Rest
        ++ s :: (List.replicate m y ++ z :: R)⟩ from by
    rw [Nat.sub_self, List.replicate_zero, List.nil_append]]
  exact exitL_safe W m Rest L1 R hRs hRx hL hm hmW i hi

end StepLeftWrite
end PvsNP

/-! ## 5. 合体：`copyRunL = munchRun ▸ copyRun`（`TM.seq`）——整趟 run + 步数账 + 安全半句 -/

namespace PvsNP
namespace StepLeftWrite

open PvsNP Lookup Lookup.CfgCodec

/-- 左向写机：磨段（`o` 磨成 `w`、`x` 走到目标格左端）+ 写段（跳旧头格向左搬源段）。 -/
def copyRunL : TM (Sum (Fin 5) (Fin 10)) ΓL := munchRun.seq StepWrite.copyRun

/-- `w^a ++ w^b = w^(a+b)`。 -/
theorem rep_add_w (a b : ℕ) :
    List.replicate a w ++ List.replicate b w = List.replicate (a + b) w := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ih,
      show k + 1 + b = (k + b) + 1 by omega, List.replicate_succ]

/-- **左向写机整趟**（不含 `navL`）：磨段 `3*(z0+1)+2` 步 + 交接 `1` 步 + 写段
`m*(2*(W-1+|Rest|)+8) + ((W-1-m+|Rest|)+3m+6)` 步，带全程安全半句。

入口：`x` 在目标格上（左文 `o^(z0+1) ++ g :: L1`），目标格右边是剩下 `W-(z0+2)` 个 pad `w`；
出口：目标格写成 `o^m ++ x :: ...`（`m = k+1`），头落到源段终止符 `z` 上。 -/
theorem copyRunL_spec (W m z0 : ℕ) (Rest L1 R6 : List ΓL) (g : ΓL) (hg : g ≠ o)
    (hRs : ∀ c ∈ Rest, c ≠ s) (hRx : ∀ c ∈ Rest, c ≠ x)
    (hL : ∀ c ∈ g :: L1, c ≠ x) (hzW : z0 + 2 ≤ W) (hm : 1 ≤ m) (hmW : m + 2 ≤ W) :
    copyRunL.run (3 * (z0 + 1) + 2 + 1
        + (m * (2 * (W - 1 + Rest.length) + 8) + ((W - 1 - m + Rest.length) + 3 * m + 6)))
      ⟨Sum.inl 0, List.replicate (z0 + 1) o ++ g :: L1, x,
        List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)⟩
      = ⟨Sum.inr 8, List.replicate m o ++ (s :: ((List.replicate (W - 1 - m) w ++ Rest).reverse
            ++ (x :: (List.replicate m o ++ g :: L1)))), z, R6⟩
    ∧ ∀ i < 3 * (z0 + 1) + 2 + 1
        + (m * (2 * (W - 1 + Rest.length) + 8) + ((W - 1 - m + Rest.length) + 3 * m + 6)),
        (copyRunL.run i ⟨Sum.inl 0, List.replicate (z0 + 1) o ++ g :: L1, x,
          List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)⟩).state
            ≠ Sum.inr (8 : Fin 10)
        ∧ (copyRunL.run i ⟨Sum.inl 0, List.replicate (z0 + 1) o ++ g :: L1, x,
          List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)⟩).state
            ≠ Sum.inr (9 : Fin 10) := by
  have hmunch := munch_run z0 L1
    (List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)) g hg
  have hpad : List.replicate (z0 + 1) w ++ (List.replicate (W - (z0 + 2)) w ++ Rest)
      = List.replicate (W - 1) w ++ Rest := by
    rw [← List.append_assoc, rep_add_w, show z0 + 1 + (W - (z0 + 2)) = W - 1 by omega]
  rw [← List.append_assoc, hpad] at hmunch
  have hmsafe := munch_run_state z0 L1
    (List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)) g hg
  exact Search5Run.seq_round munchRun StepWrite.copyRun rfl
    ⟨0, List.replicate (z0 + 1) o ++ g :: L1, x,
      List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)⟩
    (3 * (z0 + 1) + 2)
    ⟨1, g :: L1, x, List.replicate (W - 1) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)⟩
    hmunch hmsafe rfl
    (m * (2 * (W - 1 + Rest.length) + 8) + ((W - 1 - m + Rest.length) + 3 * m + 6))
    ⟨8, List.replicate m o ++ (s :: ((List.replicate (W - 1 - m) w ++ Rest).reverse
        ++ (x :: (List.replicate m o ++ g :: L1)))), z, R6⟩
    (writeL_run W m Rest (g :: L1) R6 hRs hRx hL hm hmW)
    (writeL_safe W m Rest (g :: L1) R6 hRs hRx hL hm hmW)

/-- **左向写机整趟的 run**。 -/
theorem copyRunL_run (W m z0 : ℕ) (Rest L1 R6 : List ΓL) (g : ΓL) (hg : g ≠ o)
    (hRs : ∀ c ∈ Rest, c ≠ s) (hRx : ∀ c ∈ Rest, c ≠ x)
    (hL : ∀ c ∈ g :: L1, c ≠ x) (hzW : z0 + 2 ≤ W) (hm : 1 ≤ m) (hmW : m + 2 ≤ W) :
    copyRunL.run (3 * (z0 + 1) + 2 + 1
        + (m * (2 * (W - 1 + Rest.length) + 8) + ((W - 1 - m + Rest.length) + 3 * m + 6)))
      ⟨Sum.inl 0, List.replicate (z0 + 1) o ++ g :: L1, x,
        List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)⟩
      = ⟨Sum.inr 8, List.replicate m o ++ (s :: ((List.replicate (W - 1 - m) w ++ Rest).reverse
            ++ (x :: (List.replicate m o ++ g :: L1)))), z, R6⟩ :=
  (copyRunL_spec W m z0 Rest L1 R6 g hg hRs hRx hL hzW hm hmW).1

/-- **左向写机整趟的安全半句**（全程不进接受 / 拒绝）。 -/
theorem copyRunL_run_state (W m z0 : ℕ) (Rest L1 R6 : List ΓL) (g : ΓL) (hg : g ≠ o)
    (hRs : ∀ c ∈ Rest, c ≠ s) (hRx : ∀ c ∈ Rest, c ≠ x)
    (hL : ∀ c ∈ g :: L1, c ≠ x) (hzW : z0 + 2 ≤ W) (hm : 1 ≤ m) (hmW : m + 2 ≤ W) :
    ∀ i < 3 * (z0 + 1) + 2 + 1
        + (m * (2 * (W - 1 + Rest.length) + 8) + ((W - 1 - m + Rest.length) + 3 * m + 6)),
        (copyRunL.run i ⟨Sum.inl 0, List.replicate (z0 + 1) o ++ g :: L1, x,
          List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)⟩).state
            ≠ Sum.inr (8 : Fin 10)
        ∧ (copyRunL.run i ⟨Sum.inl 0, List.replicate (z0 + 1) o ++ g :: L1, x,
          List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)⟩).state
            ≠ Sum.inr (9 : Fin 10) :=
  (copyRunL_spec W m z0 Rest L1 R6 g hg hRs hRx hL hzW hm hmW).2

end StepLeftWrite
end PvsNP
