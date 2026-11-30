/-
# L259 · `driver_run`：`compactDriver` 的 `m` 轮归纳 + 步数账

本文件**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L259.md）。

## 归纳的形状（NOTES_L253 §4 的清单）

一轮闭合 `drv_round_full`（`2|T|+12` 步）把入口
`⟨pre, [], x, (x₀..x_{3m}) ++ none :: P⟩` 变成
`⟨pre, [], x₃, (x₄..x_{3m}) ++ none⁴ ++ P⟩`：**行每轮 `drop 3`、空白每轮 `+3`**。

于是对 `m` 归纳得到：行 `r`（全非空白）长度 `3m+1` 时，`3m²+9m` 步后
- 相位回 `pre`、左带空；
- 整行**被压走**（右带 = `none^(3m) ++ none :: P`，全长 `3m+1` 个空白）；
- 读头停在**最后被保留的那一格**（`(r.drop (3m)).head!`）。

> ⚠️ 诚实口径：这里没有「进哨兵停机」。原因见 NOTES_L259：`done` 相只看**当前格**
> 是否空白，而一轮出口的当前格必然是行内格（非空白），所以「剩余行 < 4 格」时它
> 会再开一轮（语义上是「对短行做一轮」）。收尾修正需要把 `done` 相改成**右看 3 格**
> （新相位 `chk`/`chkdec`/`back3`），那要求**换一台机**（`CPh` 扩相位 ⇒ 状态类型变），
> 一轮的引理全部要重证 —— 本卡没做，NOTES_L259 §3 明记。

## 交付

| 名字 | 内容 |
|---|---|
| **`driver_run`** | `m` 轮归纳（行 `3m+1`），`3m²+9m` 步，出口闭式 |
| `driver_run_not_halted` | 出口态 ≠ 哨兵 ⇒ 不停机（`Station` 的第一步） |
| `driver_cost` | `3m²+9m ≤ (3m+2)²`（`L = 3m+1` ⇒ `≤ (L+1)²`） |
-/

import PvsNP.MvFrontCompactDriver

namespace PvsNP
namespace MvFrontCompact

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 400000
set_option linter.unusedVariables false

/-! ## 1. `m` 轮归纳 -/

/-- **`m` 轮归纳**（本卡的核心交付）：行 `r` 全非空白、长度 `3m+1`，
`3m²+9m` 步后相位回 `pre`、左带空、整行压成空白、读头停在最后保留格。 -/
theorem driver_run (m : ℕ) (r P : List (Option Bool))
    (hr : ∀ z ∈ r, z ≠ none) (hlen : r.length = 3 * m + 1) :
    compactDriver.run (3 * m ^ 2 + 9 * m)
        ⟨⟨CPh.pre, none, none, none⟩, [], r.head!, r.tail ++ none :: P⟩
      = ⟨⟨CPh.pre, none, none, none⟩, [], (r.drop (3 * m)).head!,
          List.replicate (3 * m) none ++ none :: P⟩ := by
  induction m generalizing r P with
  | zero =>
      obtain ⟨x, rfl⟩ : ∃ x, r = [x] := by
        match r with
        | [] => simp at hlen
        | [x] => exact ⟨x, rfl⟩
        | _ :: _ :: _ => simp only [List.length_cons] at hlen; omega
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
      have hTlen : T.length = 3 * m := by simp only [List.length_cons] at hlen; omega
      have hTrev : ∀ z ∈ T.reverse, z ≠ none := fun z hz => hT z (by simpa using hz)
      have hdT : ∀ z ∈ d :: T, z ≠ none := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hd
        · exact hT z hz
      have hlen' : (d :: T).length = 3 * m + 1 := by simp only [List.length_cons]; omega
      -- 目标态整理成 `drv_round_full` 的入口形状
      simp only [List.head!_cons, List.tail_cons, List.cons_append]
      have hcount : 3 * (m + 1) ^ 2 + 9 * (m + 1)
          = (2 * T.reverse.length + 11 + 1) + (3 * m ^ 2 + 9 * m) := by
        rw [List.length_reverse, hTlen]; ring
      rw [hcount, TM.run_add]
      rw [show (b :: c :: d :: (T ++ none :: P) : List (Option Bool))
            = b :: c :: d :: (T.reverse.reverse ++ none :: P) from by
            rw [List.reverse_reverse]]
      rw [show (2 * T.reverse.length + 11 + 1) = (2 * T.reverse.length + 12) from rfl]
      rw [drv_round_full x b c d T.reverse P hx hb hc hd hTrev]
      rw [List.reverse_reverse]
      have hentry :
          (⟨⟨CPh.pre, none, none, none⟩, [], d,
              T ++ none :: none :: none :: none :: P⟩ : Cfg CSt (Option Bool))
            = ⟨⟨CPh.pre, none, none, none⟩, [], (d :: T).head!,
                (d :: T).tail ++ none :: (none :: none :: none :: P)⟩ := by
        simp only [List.head!_cons, List.tail_cons]
      rw [hentry]
      rw [ih (r := d :: T) (P := none :: none :: none :: P) hdT hlen']
      -- 收尾：读头与右侧空白段对齐
      have e1 : ((d :: T).drop (3 * m)).head!
          = ((x :: b :: c :: d :: T).drop (3 * (m + 1))).head! := by
        rw [show 3 * (m + 1) = 3 + 3 * m by omega,
            ← List.drop_drop (i := 3 * m) (j := 3) (l := x :: b :: c :: d :: T)]
        rfl
      have e2 : List.replicate (3 * m) none ++ none :: none :: none :: none :: P
          = List.replicate (3 * (m + 1)) none ++ none :: P := by
        rw [show 3 * (m + 1) = 3 * m + 3 by omega, List.replicate_add]
        simp [List.append_assoc]
      rw [e1, e2]

/-- 出口态不是哨兵（相位 `pre`）：`Station.safe` 的第一步。 -/
theorem driver_run_not_halted (m : ℕ) (r P : List (Option Bool))
    (hr : ∀ z ∈ r, z ≠ none) (hlen : r.length = 3 * m + 1) :
    ¬ compactDriver.halted (compactDriver.run (3 * m ^ 2 + 9 * m)
        ⟨⟨CPh.pre, none, none, none⟩, [], r.head!, r.tail ++ none :: P⟩) := by
  rw [driver_run m r P hr hlen]
  simp [TM.halted, compactDriver, sentinel]

/-- 步数账：`3m²+9m ≤ (3m+2)² = (L+1)²`（`L = 3m+1`）。 -/
theorem driver_cost (m : ℕ) : 3 * m ^ 2 + 9 * m ≤ (3 * m + 2) ^ 2 := by
  nlinarith [Nat.zero_le m]

/-! ## 3. `Station.safe` 的核心：哨兵外不停机 -/

/-- **停机 ⟺ 处于哨兵**（`Station.safe` 的「哨兵外不停机」形式）：
因 `accept = reject = sentinel`，`halted` 就是「状态 = 哨兵」。 -/
theorem drv_halted_iff (c : Cfg CSt (Option Bool)) :
    compactDriver.halted c ↔ c.state = sentinel := by
  constructor
  · rintro (h | h) <;> exact h
  · intro h; exact Or.inl h

end MvFrontCompact
end PvsNP

#print axioms PvsNP.MvFrontCompact.driver_run
#print axioms PvsNP.MvFrontCompact.driver_run_not_halted
#print axioms PvsNP.MvFrontCompact.driver_cost
#print axioms PvsNP.MvFrontCompact.drv_halted_iff
