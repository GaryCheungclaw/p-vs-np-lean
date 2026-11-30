/-
# L273 · `driver_runE`：`driverE` 的 `m` 轮归纳 + 步数账

本文件**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L273.md）。
上游：L265 `PvsNP/MvFrontCompactEnd.lean`（`driverE` / `drvE_round` / `drvE_chk_go` /
`drvE_cycle` / `drvE_end_halt`）。

## 归纳的形状（L265 NOTES §3 的清单）

一轮闭环 `drvE_cycle`（`2|T|+19` 步）把入口
`⟨pre, [], a, b :: c :: d :: (T.reverse ++ none :: P)⟩` 变成
`⟨pre, [], d, T.reverse ++ none⁴ ++ P⟩`：**行左移 3 格、空白每轮 +3**。

于是取 `|r| = 3m+4`（全非空白）对 `m` 归纳：每轮 `|T_k| = 3(m−k)`（`k = 0..m−1`，
**最后一轮恰 3**），总步数 `2·Σ|T_k| + 19m = 3m²+3m+19m = 3m²+22m`。
出口：相位回 `pre`、左带空、读头 = `(r.drop (3m)).head!`、
右带 = `(r.drop (3m)).tail ++ none^(3m+1) ++ P`（行剩 4 格，`pre` 待命）。

> ⚠️ **边界（诚实口径）**：本定理只覆盖 `|r| = 3m+4`（即 `|r| ≡ 1 (mod 3)` 且 `≥ 4`）。
> 行长 `3m+5 / 3m+6 / 3m+7`（残余 1–3 格凑不满一整轮 4 格检查）时，`drvE_end_halt`
> 仍保证**正确停机**，但停时机上**残留 1–3 格未压成空白**——当前语义只保证「停机正确」，
> 不保证「全压成空白」。`drvE_halt_row1/2/3` 给出 `|ws| = 1,2,3` 的停机端（`2L+4` 步）。

## 交付

| 名字 | 内容 |
|---|---|
| **`drvE_cycle_full`** | `drvE_cycle` 的无显式三分版（`U` 只需 `|U| ≥ 3`），归纳直接用 |
| **`driver_runE`** | `m` 轮归纳（行 `3m+4`），`3m²+22m` 步，出口闭式 |
| `driver_runE_not_halted` | 出口态 ≠ 哨兵 ⇒ 不停机 |
| `driver_costE` | `3m²+22m ≤ (3m+2)²`（⚠️ 在 ℚ 上假，需 ℕ 分档） |
| `drvE_halt_row1/2/3` | 行长 1/2/3 ⇒ `2L+4` 步内正确停机（残余边界端，**修正**） |
-/

import PvsNP.MvFrontCompactEnd

namespace PvsNP
namespace MvFrontCompact

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 400000
set_option linter.unusedVariables false

/-! ## 1. `drvE_cycle` 的无显式三分版 -/

/-- **整轮闭环（无显式 `z,y,x` 版）**：入口 `a, b::c::d::(U.reverse ++ none :: P)`
（`a..d` 与 `U` 全非空白、`|U| ≥ 3`）⇒ `2|U|+19` 步后回 `pre`、读头在新行首 `d`、
右带 `U.reverse ++ none⁴ ++ P`。= `drvE_round`（`2|U|+11`）+ `drvE_chk_go`（8）。 -/
theorem drvE_cycle_full (a b c d : Option Bool) (U P : List (Option Bool))
    (ha : a ≠ none) (hb : b ≠ none) (hc : c ≠ none) (hd : d ≠ none)
    (hU : ∀ w ∈ U, w ≠ none) (hlen : 3 ≤ U.length) :
    driverE.run (2 * U.length + 19)
        ⟨⟨CPhE.pre, none, none, none⟩, [], a, b :: c :: d :: (U.reverse ++ none :: P)⟩
      = ⟨⟨CPhE.pre, none, none, none⟩, [], d,
          U.reverse ++ none :: none :: none :: none :: P⟩ := by
  have h3 : 3 ≤ U.reverse.length := by rw [List.length_reverse]; exact hlen
  obtain ⟨g1, g2, g3, rest, hrev⟩ : ∃ g1 g2 g3 rest, U.reverse = g1 :: g2 :: g3 :: rest := by
    match hr : U.reverse with
    | [] => simp [hr] at h3
    | [_] => simp [hr] at h3
    | [_, _] => simp [hr] at h3
    | g1 :: g2 :: g3 :: rest => exact ⟨g1, g2, g3, rest, rfl⟩
  have hg1 : g1 ≠ none := hU g1 (by rw [← List.mem_reverse, hrev]; simp)
  have hg2 : g2 ≠ none := hU g2 (by rw [← List.mem_reverse, hrev]; simp)
  have hg3 : g3 ≠ none := hU g3 (by rw [← List.mem_reverse, hrev]; simp)
  rw [show 2 * U.length + 19 = (2 * U.length + 11) + 8 from by ring, TM.run_add]
  rw [drvE_round a b c d U P ha hb hc hd hU]
  rw [show U.reverse ++ none :: none :: none :: none :: P
        = g1 :: g2 :: g3 :: (rest ++ none :: none :: none :: none :: P) from by
        rw [hrev]; simp]
  rw [drvE_chk_go d g1 g2 g3 [] (rest ++ none :: none :: none :: none :: P)
        hd hg1 hg2 hg3]

/-! ## 2. `m` 轮归纳 -/

/-- **`m` 轮归纳**（本卡核心）：行 `r` 全非空白、长度 `3m+4`，
`3m²+22m` 步后相位回 `pre`、左带空、读头 = `(r.drop (3m)).head!`、
右带 = `(r.drop (3m)).tail ++ none^(3m+1) ++ P`（行剩 4 格）。

⚠️ 只覆盖 `|r| = 3m+4`；其它行长见文件头「边界」说明。 -/
theorem driver_runE (m : ℕ) (r P : List (Option Bool))
    (hr : ∀ z ∈ r, z ≠ none) (hlen : r.length = 3 * m + 4) :
    driverE.run (3 * m ^ 2 + 22 * m)
        ⟨⟨CPhE.pre, none, none, none⟩, [], r.head!, r.tail ++ none :: P⟩
      = ⟨⟨CPhE.pre, none, none, none⟩, [], (r.drop (3 * m)).head!,
          (r.drop (3 * m)).tail ++ List.replicate (3 * m + 1) none ++ P⟩ := by
  induction m generalizing r P with
  | zero =>
      simp
  | succ m ih =>
      obtain ⟨x, b, c, d, T, rfl⟩ : ∃ x b c d T, r = x :: b :: c :: d :: T := by
        have h4 : 4 ≤ r.length := by omega
        match r with
        | [] => simp at h4
        | [_] => simp at h4
        | [_, _] => simp at h4
        | [_, _, _] => simp at h4
        | x :: b :: c :: d :: T => exact ⟨x, b, c, d, T, rfl⟩
      have hx : x ≠ none := hr x (by simp)
      have hb : b ≠ none := hr b (by simp)
      have hc : c ≠ none := hr c (by simp)
      have hd : d ≠ none := hr d (by simp)
      have hT : ∀ z ∈ T, z ≠ none := fun z hz => hr z (by simp [hz])
      have hTlen : T.length = 3 * m + 3 := by simp only [List.length_cons] at hlen; omega
      have hTrev : ∀ z ∈ T.reverse, z ≠ none := fun z hz => hT z (by simpa using hz)
      have hdT : ∀ z ∈ d :: T, z ≠ none := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hd
        · exact hT z hz
      have hlen' : (d :: T).length = 3 * m + 4 := by simp only [List.length_cons]; omega
      simp only [List.head!_cons, List.tail_cons, List.cons_append]
      have hcount : 3 * (m + 1) ^ 2 + 22 * (m + 1)
          = (2 * T.reverse.length + 19) + (3 * m ^ 2 + 22 * m) := by
        rw [List.length_reverse, hTlen]; ring
      rw [hcount, TM.run_add]
      rw [show (b :: c :: d :: (T ++ none :: P) : List (Option Bool))
            = b :: c :: d :: (T.reverse.reverse ++ none :: P) from by
            rw [List.reverse_reverse]]
      rw [drvE_cycle_full x b c d T.reverse P hx hb hc hd hTrev
            (by rw [List.length_reverse, hTlen]; omega)]
      rw [List.reverse_reverse]
      have hentry :
          (⟨⟨CPhE.pre, none, none, none⟩, [], d,
              T ++ none :: none :: none :: none :: P⟩ : Cfg CStE (Option Bool))
            = ⟨⟨CPhE.pre, none, none, none⟩, [], (d :: T).head!,
                (d :: T).tail ++ none :: (none :: none :: none :: P)⟩ := by
        simp only [List.head!_cons, List.tail_cons]
      rw [hentry]
      rw [ih (r := d :: T) (P := none :: none :: none :: P) hdT hlen']
      have e1 : (d :: T).drop (3 * m) = (x :: b :: c :: d :: T).drop (3 * (m + 1)) := by
        rw [show 3 * (m + 1) = 3 + 3 * m by omega,
            ← List.drop_drop (i := 3 * m) (j := 3) (l := x :: b :: c :: d :: T)]
        rfl
      have e2aux : ∀ (k : ℕ) (Q : List (Option Bool)),
          List.replicate k none ++ none :: none :: none :: Q
            = List.replicate (k + 3) none ++ Q := by
        intro k
        induction k with
        | zero => intro Q; simp
        | succ k ihk =>
            intro Q
            rw [show k + 1 + 3 = k + 3 + 1 by omega, List.replicate_succ, List.replicate_succ]
            simp only [List.cons_append]
            rw [ihk Q]
      rw [e1]
      simp only [List.append_assoc]
      rw [show 3 * (m + 1) + 1 = 3 * m + 1 + 3 by omega, e2aux (3 * m + 1) P]

/-- 出口态不是哨兵（相位 `pre`）。 -/
theorem driver_runE_not_halted (m : ℕ) (r P : List (Option Bool))
    (hr : ∀ z ∈ r, z ≠ none) (hlen : r.length = 3 * m + 4) :
    ¬ driverE.halted (driverE.run (3 * m ^ 2 + 22 * m)
        ⟨⟨CPhE.pre, none, none, none⟩, [], r.head!, r.tail ++ none :: P⟩) := by
  rw [driver_runE m r P hr hlen]
  simp [TM.halted, driverE, sentinelE]

/-- 步数账：`3m²+22m ≤ (3m+2)²`（`|r| = 3m+4` ⇒ `≤ (L−2)²`；`m=1` 取等）。

⚠️ **为何不能 `nlinarith`**：两式差 `6m²−10m+4`，在 `m=5/6` 时取 `−1/6`，
故此不等式在 **ℚ/ℝ 上为假**（`nlinarith` 恒失败，与 heartbeat 无关）。
它只对 `m : ℕ` 成立，必须用离散性分档：`m=0,1` 手算，`m≥2` 写成 `k+2` 后
差为 `6k²+14k+8 ≥ 0`（此时 LP 在单项式上即可证）。 -/
theorem driver_costE (m : ℕ) : 3 * m ^ 2 + 22 * m ≤ (3 * m + 2) ^ 2 := by
  rcases m with _ | _ | k
  · norm_num
  · norm_num
  · nlinarith [Nat.zero_le k]

/-! ## 3. 残余边界端：短行正确停机

**原稿 `drvE_halt_short`（「行长 ≤ 3 ⇒ 5 步」）是错的**：5 步是 `drvE_end_halt`
从 **`done` 相位**起算的账；从入口 `pre` 相位起，还要先走 `pre→up0→up…→back→scan…`，
故真实步数是 `2L+4`（`L=1,2,3` 分别为 6/8/10 步，`#eval` 实测）。
下面按 `L=1,2,3` 三档分别给出**从 `pre` 起的完整闭式 + 停机**。 -/

/-- **行长 1 ⇒ 6 步内正确停机**（`ws = [u1]`）：行内容不参与
（`pre` 相位把 `u1` 擦成空白并留在左带），故无任何非空白前提。 -/
theorem drvE_halt_row1 (u1 : Option Bool) (P : List (Option Bool)) :
    driverE.halted
      (driverE.run 6 ⟨⟨CPhE.pre, none, none, none⟩, [], u1, none :: P⟩) := by
  have r1 : ∀ c : Cfg CStE (Option Bool), driverE.run 1 c = driverE.step c := fun c => rfl
  have h1 : driverE.run 2 ⟨⟨CPhE.pre, none, none, none⟩, [], u1, none :: P⟩
      = ⟨⟨CPhE.up, none, none, none⟩, [none], none, P⟩ := drvE_pre_up0 u1 none P
  have h2 : driverE.run 4 ⟨⟨CPhE.up, none, none, none⟩, [none], none, P⟩
      = ⟨sentinelE, [], none, none :: P⟩ := by
    rw [show (4 : ℕ) = 1 + 3 from rfl, TM.run_add, r1, drvE_up_stop none none none [none] P]
    rw [show (3 : ℕ) = 1 + 2 from rfl, TM.run_add, r1, drvE_back none none none [] none none P]
    rw [drvE_run_two, drvE_scan_stop none none none [] (none :: P), drvE_done_halt [] (none :: P)]
  rw [show (6 : ℕ) = 2 + 4 from rfl, TM.run_add, h1, h2]
  exact Or.inl rfl

/-- **行长 2 ⇒ 8 步内正确停机**（`ws = [u1,u2]`，`u2` 非空白）。 -/
theorem drvE_halt_row2 (u1 u2 : Option Bool) (P : List (Option Bool)) (hu2 : u2 ≠ none) :
    driverE.halted
      (driverE.run 8 ⟨⟨CPhE.pre, none, none, none⟩, [], u1, u2 :: none :: P⟩) := by
  have r1 : ∀ c : Cfg CStE (Option Bool), driverE.run 1 c = driverE.step c := fun c => rfl
  have h1 : driverE.run 2 ⟨⟨CPhE.pre, none, none, none⟩, [], u1, u2 :: none :: P⟩
      = ⟨⟨CPhE.up, none, none, none⟩, [none], u2, none :: P⟩ := drvE_pre_up0 u1 u2 (none :: P)
  have hscan : driverE.run 2 ⟨⟨CPhE.scan, none, none, none⟩, [none], u2, none :: P⟩
      = ⟨⟨CPhE.done, none, none, none⟩, [], none, none :: none :: P⟩ := by
    simpa [scanHead, scanRight] using
      (drvE_scan (A := ([] : List (Option Bool))) (g := u2) (d0 := none) (d1 := none)
        (d2 := none) (r := none :: P) hu2 (by simp))
  have h2 : driverE.run 6 ⟨⟨CPhE.up, none, none, none⟩, [none], u2, none :: P⟩
      = ⟨sentinelE, [], none, none :: none :: P⟩ := by
    rw [show (6 : ℕ) = 1 + 5 from rfl, TM.run_add, r1,
        drvE_up_right none none none [none] u2 none P hu2]
    rw [show (5 : ℕ) = 1 + 4 from rfl, TM.run_add, r1,
        drvE_up_stop none none none (u2 :: [none]) P]
    rw [show (4 : ℕ) = 1 + 3 from rfl, TM.run_add, r1,
        drvE_back none none none [none] u2 none P]
    rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add, hscan, r1,
        drvE_done_halt [] (none :: none :: P)]
  rw [show (8 : ℕ) = 2 + 6 from rfl, TM.run_add, h1, h2]
  exact Or.inl rfl

/-- **行长 3 ⇒ 10 步内正确停机**（`ws = [u1,u2,u3]`，`u2,u3` 非空白）。 -/
theorem drvE_halt_row3 (u1 u2 u3 : Option Bool) (P : List (Option Bool))
    (hu2 : u2 ≠ none) (hu3 : u3 ≠ none) :
    driverE.halted
      (driverE.run 10 ⟨⟨CPhE.pre, none, none, none⟩, [], u1, u2 :: u3 :: none :: P⟩) := by
  have r1 : ∀ c : Cfg CStE (Option Bool), driverE.run 1 c = driverE.step c := fun c => rfl
  have h1 : driverE.run 2 ⟨⟨CPhE.pre, none, none, none⟩, [], u1, u2 :: u3 :: none :: P⟩
      = ⟨⟨CPhE.up, none, none, none⟩, [none], u2, u3 :: none :: P⟩ :=
    drvE_pre_up0 u1 u2 (u3 :: none :: P)
  have hscan : driverE.run 3 ⟨⟨CPhE.scan, none, none, none⟩, [u2, none], u3, none :: P⟩
      = ⟨⟨CPhE.done, none, none, none⟩, [], none, none :: none :: none :: P⟩ := by
    simpa [scanHead, scanRight] using
      (drvE_scan (A := [u2]) (g := u3) (d0 := none) (d1 := none) (d2 := none)
        (r := none :: P) hu3 (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hu2))
  have h2 : driverE.run 8 ⟨⟨CPhE.up, none, none, none⟩, [none], u2, u3 :: none :: P⟩
      = ⟨sentinelE, [], none, none :: none :: none :: P⟩ := by
    rw [show (8 : ℕ) = 1 + 7 from rfl, TM.run_add, r1,
        drvE_up_right none none none [none] u2 u3 (none :: P) hu2]
    rw [show (7 : ℕ) = 1 + 6 from rfl, TM.run_add, r1,
        drvE_up_right none none none (u2 :: [none]) u3 none P hu3]
    rw [show (6 : ℕ) = 1 + 5 from rfl, TM.run_add, r1,
        drvE_up_stop none none none (u3 :: u2 :: [none]) P]
    rw [show (5 : ℕ) = 1 + 4 from rfl, TM.run_add, r1,
        drvE_back none none none (u2 :: [none]) u3 none P]
    rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add, hscan, r1,
        drvE_done_halt [] (none :: none :: none :: P)]
  rw [show (10 : ℕ) = 2 + 8 from rfl, TM.run_add, h1, h2]
  exact Or.inl rfl

end MvFrontCompact
end PvsNP

#print axioms PvsNP.MvFrontCompact.drvE_cycle_full
#print axioms PvsNP.MvFrontCompact.driver_runE
#print axioms PvsNP.MvFrontCompact.driver_runE_not_halted
#print axioms PvsNP.MvFrontCompact.driver_costE
#print axioms PvsNP.MvFrontCompact.drvE_halt_row1
#print axioms PvsNP.MvFrontCompact.drvE_halt_row2
#print axioms PvsNP.MvFrontCompact.drvE_halt_row3
