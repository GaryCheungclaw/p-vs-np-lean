import PvsNP.Enum
import PvsNP.TapeTable

/-!
# T5 前置（修正版计数器）

## 发现（2026-11-25 19:0x，实测）

`Enum.lean` 的 `enumTM` 自增只往右走，自增完不回最低位，所以最低位再也不会被写回 `1`：

```
m=2：00 → 01 → 10 → 溢出接受（只试了 2 个，不是 4 个）
```

实测 `enumTM.run 8 (init 2)` 已是接受态。它枚举的是 `1, 2, 4, 8, ...`（one-hot），
不是 `2^m` 个候选。文档与机器行为不符，`2^m` 的枚举不能用它。

## 修正

`countTM` 加一个「回最低位」状态：自增完向左扫到空白边界，再右移一格回到最低位。

```
m=2：00 → 01 → 10 → 11 → 溢出接受（4 次自增）✓
```

## 本文件交付

1. `inc` / `inc_all_true`：LSB 在列表头的二进制加一（溢出给 `none`）。
2. `countTM`：5 状态修正版计数机。
3. `seek_left_step` / `seek_to_blank` / `seek_home`：向左扫到边界（记录 `left` 是倒序这件事）。
4. `seek_home`：扫到边界再右移一格，精确回到最低位。

判据：零报错、无 sorryAx。
-/

namespace PvsNP
namespace Count

/-- 二进制加一（最低位在列表头）。溢出返回 `none`。 -/
def inc : List Bool → Option (List Bool)
  | [] => none
  | false :: r => some (true :: r)
  | true :: r => (inc r).map (fun s => false :: s)

/-- 全 1 加一一定溢出。 -/
theorem inc_all_true : ∀ (m : ℕ), inc (List.replicate m true) = none
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, inc]
    simp [inc_all_true m]

/-- 修正版计数机：0 找边界，1 自增，3 自增完成，4 接受。 -/
def countTM : TM (Fin 5) (Option Bool) where
  start := 0
  accept := 4
  reject := 2
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then
      match g with
      | none => (1, none, Dir.right)
      | _ => (0, g, Dir.left)
    else if q = 1 then
      match g with
      | some false => (3, some true, Dir.stay)
      | some true => (1, some false, Dir.right)
      | none => (4, none, Dir.stay)
    else if q = 3 then (0, g, Dir.stay)
    else (q, g, Dir.stay)

/-- 一步左扫：头下非空白时，头换到左邻，旧头进右串。 -/
theorem seek_left_step (L R : List (Option Bool)) (b g : Option Bool) (hg : g ≠ none) :
    countTM.run 1 ⟨0, b :: L, g, R⟩ = ⟨0, L, b, g :: R⟩ := by
  cases g with
  | none => exact absurd rfl hg
  | some v => cases b <;> simp [TM.run, TM.step, TM.halted, countTM, TM.move]

/-- **左扫到边界**：左边 `L` 全非空白、头也非空白时，走 `|L|+1` 步，
头落在新空白上，右边是 `L.reverse` 接着原来的头（`left` 倒序存，所以 `reverse` 后正好是物理顺序）。 -/
theorem seek_to_blank : ∀ (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)),
    (∀ x ∈ L, x ≠ none) → g ≠ none →
    countTM.run (L.length + 1) ⟨0, L, g, R⟩ = ⟨0, [], none, L.reverse ++ g :: R⟩
  | [], g, R, _, hg => by
    cases g with
    | none => exact absurd rfl hg
    | some v => simp [TM.run, TM.step, TM.halted, countTM, TM.move]
  | b :: bs, g, R, h, hg => by
    have hb : b ≠ none := h b (by simp)
    have hbs : ∀ x ∈ bs, x ≠ none := fun x hx => h x (by simp [hx])
    rw [show (b :: bs).length + 1 = 1 + (bs.length + 1) by simp; omega]
    rw [TM.run_add, seek_left_step bs R b g hg]
    rw [seek_to_blank bs b (g :: R) hbs hb]
    simp [List.reverse_cons]

/-- **回最低位**：扫到边界后再右移一格，正好落在最左的非空白格（最低位），左边留着一格空白。 -/
theorem seek_home : ∀ (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)),
    (∀ x ∈ L, x ≠ none) → g ≠ none →
    countTM.run (L.length + 2) ⟨0, L, g, R⟩ =
      ⟨1, [none], (L.reverse ++ g :: R).head (by simp), (L.reverse ++ g :: R).tail⟩
  | [], g, R, _, hg => by
    cases g with
    | none => exact absurd rfl hg
    | some v => simp [TM.run, TM.step, TM.halted, countTM, TM.move]
  | b :: bs, g, R, h, hg => by
    have hb : b ≠ none := h b (by simp)
    have hbs : ∀ x ∈ bs, x ≠ none := fun x hx => h x (by simp [hx])
    rw [show (b :: bs).length + 2 = 1 + (bs.length + 2) by simp; omega]
    rw [TM.run_add, seek_left_step bs R b g hg]
    rw [seek_home bs b (g :: R) hbs hb]
    simp [List.reverse_cons, List.append_assoc]


/-! ## 自增（下一步）

三种情形还没证完（19:5x 卡在「回最低位」与自增的复合形状上）：

* 最低位是 0：写 1，然后两格小来回就回到最低位，形状不变。
* 最低位是 1：写 0 左移进位，到第一个 0 写 1。
* 全 1：进位走出左端空白 → 接受（`2^m` 个候选走完）。

留待 T5 正式做，本文件先把机器和扫边界这两块交付。
-/


/-! ## 自增的两种确定情形（已证） -/

/-- **最低位是 0**：写 1，回最低位，形状闭环（4 步）。 -/
theorem cycle_zero (R : List (Option Bool)) :
    countTM.run 4 ⟨1, [none], some false, R⟩ = ⟨1, [none], some true, R⟩ := by
  simp [TM.run, TM.step, TM.halted, countTM, TM.move]

/-- **进位一步**：头下是 1，写 0 右移。 -/
theorem carry_one (L R : List (Option Bool)) (g : Option Bool) :
    countTM.run 1 ⟨1, L, some true, g :: R⟩ = ⟨1, some false :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, countTM, TM.move]

/-- **全 1 溢出**：右边空了还带着 1，写 0 出新空白后立刻接受（2 步）。 -/
theorem overflow_accept (L : List (Option Bool)) :
    countTM.run 2 ⟨1, L, some true, []⟩ = ⟨4, some false :: L, none, []⟩ := by
  simp [TM.run, TM.step, TM.halted, countTM, TM.move]



/-- 计数器「在家」的标准形状：状态 1、左边一格空白、头在最低位、右边是更高位。 -/
def st1 : List (Option Bool) → Cfg (Fin 5) (Option Bool)
  | [] => ⟨1, [none], none, []⟩
  | b :: rest => ⟨1, [none], b, rest⟩

theorem carry_chain (L R : List (Option Bool)) :
    ∀ j : ℕ,
      countTM.run (j + 2) ⟨1, L, some true, List.replicate j (some true) ++ some false :: R⟩ =
        ⟨3, List.replicate (j + 1) (some false) ++ L, some true, R⟩
  | 0 => by simp [TM.run, TM.step, TM.halted, countTM, TM.move]
  | j + 1 => by
    have hstep : countTM.run 1 ⟨1, L, some true,
        List.replicate (j + 1) (some true) ++ some false :: R⟩ =
        ⟨1, some false :: L, some true, List.replicate j (some true) ++ some false :: R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      simp [TM.run, TM.step, TM.halted, countTM, TM.move]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, hstep,
      carry_chain (some false :: L) R j]
    simp [List.replicate_succ, List.cons_append, PvsNP.replicate_append_cons]

theorem home_left : ∀ (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)),
    (∀ x ∈ L, x ≠ none) → g ≠ none →
    countTM.run (L.length + 2) ⟨0, L ++ [none], g, R⟩ = st1 (L.reverse ++ g :: R)
  | [], g, R, _, hg => by
    have : countTM.run 2 ⟨0, [none], g, R⟩ = ⟨1, [none], g, R⟩ := by
      simp [TM.run, TM.step, TM.halted, countTM, TM.move, hg]
    simpa [st1] using this
  | c :: L, g, R, hL, hg => by
    have hc : c ≠ none := hL c (by simp)
    have hstep : countTM.run 1 ⟨0, (c :: L) ++ [none], g, R⟩ = ⟨0, L ++ [none], c, g :: R⟩ := by
      simp [TM.run, TM.step, TM.halted, countTM, TM.move, hg]
    rw [show (c :: L).length + 2 = 1 + (L.length + 2) by simp; omega, TM.run_add, hstep,
      home_left L c (g :: R) (fun x hx => hL x (by simp [hx])) hc]
    simp [st1, List.reverse_cons, List.append_assoc]

theorem cycle_carry (j : ℕ) (R : List (Option Bool)) :
    countTM.run (2 * j + 6) ⟨1, [none], some true,
        List.replicate j (some true) ++ some false :: R⟩ =
      st1 (List.replicate (j + 1) (some false) ++ some true :: R) := by
  have h1 := carry_chain [none] R j
  have h2 : countTM.run 1 (⟨3, List.replicate (j+1) (some false) ++ [none], some true, R⟩ :
      Cfg (Fin 5) (Option Bool)) = ⟨0, List.replicate (j+1) (some false) ++ [none], some true, R⟩ := by
    simp [TM.run, TM.step, TM.halted, countTM, TM.move]
  have h3 := home_left (List.replicate (j+1) (some false)) (some true) R
      (by intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_replicate.mp hx; simp) (by simp)
  simp only [List.length_replicate] at h3
  rw [show 2 * j + 6 = (j + 2) + (1 + ((j+1) + 2)) by omega, TM.run_add, h1,
    TM.run_add, h2, h3]
  cases j with
  | zero => simp [st1]
  | succ k => simp [st1, List.reverse_replicate, List.replicate_succ, List.cons_append,
      PvsNP.replicate_append_cons]


end Count
end PvsNP
