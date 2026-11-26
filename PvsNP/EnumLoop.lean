import PvsNP.CountAll
import PvsNP.Seq
import PvsNP.RunSafe

/-!
# T7 · 枚举循环机 `loopTM`：把「跑一个候选 → 自增 → 下一个」接成一台机

`Count.countTM` 已经把 `2^m` 个候选逐个走完（`Count.count_all` / `Count.count_at`），
`Count.run_inc` 把「一轮自增 ≤ `2m+6` 步」交出来了。本文件把它们与**一台任意的内层机**
接成枚举循环。

## 机器形状

状态 = `Qb ⊕ Fin 6`：左半边是内层机（跑一个候选），右半边是计数器。
计数器沿用 `Count.countTM` 的状态 0/1/3（找边界 / 自增 / 自增完成），只改两个出口：

| 出口 | `Count.countTM` | `loopTM` |
|---|---|---|
| 状态 0 读到空白（自增完回最低位那一步）| 回状态 1（继续自增）| **交回内层机起点**（一轮结束）|
| 状态 1 读到空白（溢出）| 进 4（接受）| 进 **2（本机拒绝）** |

内层机的两个出口：接受 → 进状态 1（开始自增，进入下一轮）；拒绝 → 进 **4（本机接受态）**。
于是语义是：**本机接受 ⟺ 某一轮内层机拒绝**（= 找到见证），**本机拒绝 ⟺ `2^m` 个候选全部
试完**。接受时留下的正是那个候选：计数器那几格**就是**候选 `y`，不用另外再存一份。

## 内层机的接口

* `B.blank = none`（`Option Bool` 字母表的空白约定，`Count` 系列同款）；
* `B.reject ≠ B.accept`（两个停机态不同，真机器都满足）；
* 对长度 `m` 的每个候选 `bs`，内层机从「在家」（`homeAt B.start bs`）出发，要么接受、要么拒绝，
  步数 ≤ `b`，出口带子与入口逐字相同（只换状态）—— 见 `loop_rounds` 的假设 `hacc`；
* 出口之前不停机（同上，含在假设里）。

判据：零 sorry、零新 axiom；`#eval` 实测见 `scratch/probe_enumloop.lean`。
-/

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 「在家」形状 -/

/-- 打包形的「在家」格局：状态 `q`、左边一格空白、头在最低位、右边是更高位。 -/
def homeT {Q : Type} (q : Q) : List (Option Bool) → Cfg Q (Option Bool)
  | [] => ⟨q, [none], none, []⟩
  | b :: rest => ⟨q, [none], b, rest⟩

/-- 候选 `bs` 上的「在家」格局（状态 `q`）。 -/
def homeAt {Q : Type} (q : Q) (bs : List Bool) : Cfg Q (Option Bool) := homeT q (pack bs)

@[simp] theorem homeAt_nil {Q : Type} (q : Q) : homeAt q [] = ⟨q, [none], none, []⟩ := rfl

@[simp] theorem homeAt_cons {Q : Type} (q : Q) (b : Bool) (rest : List Bool) :
    homeAt q (b :: rest) = ⟨q, [none], some b, pack rest⟩ := rfl

theorem homeAt_def {Q : Type} (q : Q) (bs : List Bool) : homeAt q bs = homeT q (pack bs) := rfl

/-- 同一形状、换状态：`homeAt` 的格局只差状态那一格。 -/
theorem homeT_state {Q : Type} (q q' : Q) (T : List (Option Bool)) :
    (⟨q', (homeT q T).left, (homeT q T).head, (homeT q T).right⟩ : Cfg Q (Option Bool))
      = homeT q' T := by
  cases T <;> rfl

/-- 「在家」格局的投影（状态那格）。 -/
theorem homeAt_state_self {Q : Type} (q : Q) (bs : List Bool) : (homeAt q bs).state = q := by
  cases bs <;> rfl

/-- 「在家」格局的打包形 → 逐字元组（状态写成 `Sum.inl q` 的投影形，喂 `loop_run_inl` 用）。 -/
theorem homeAt_inl {Q : Type} (q : Q) (bs : List Bool) :
    homeAt (Sum.inl q) bs =
      (⟨Sum.inl (homeAt q bs).state, (homeAt q bs).left, (homeAt q bs).head,
        (homeAt q bs).right⟩ : Cfg (Q ⊕ Fin 6) (Option Bool)) := by
  cases bs <;> rfl

/-- 逐字元组 → 「在家」格局（换任意状态 `q'`）。 -/
theorem homeAt_from {Q : Type} (q : Q) (bs : List Bool) (q' : Q ⊕ Fin 6) :
    (⟨q', (homeAt q bs).left, (homeAt q bs).head, (homeAt q bs).right⟩ :
      Cfg (Q ⊕ Fin 6) (Option Bool)) = homeAt q' bs := by
  cases bs <;> rfl

/-! ## 2. 机器 -/

/-- 枚举循环机：内层机 `B` 跑一个候选，计数器自增，再回内层机。
内层机拒绝 = 找到见证（本机接受）；计数器溢出 = 候选试完（本机拒绝）。 -/
def loopTM (B : TM Qb (Option Bool)) : TM (Qb ⊕ Fin 6) (Option Bool) where
  start := Sum.inl B.start
  accept := Sum.inr 4
  reject := Sum.inr 2
  blank := none
  inp := some
  δ := fun q g =>
    match q with
    | Sum.inl qb =>
        if qb = B.accept then (Sum.inr 1, g, Dir.stay)
        else if qb = B.reject then (Sum.inr 4, g, Dir.stay)
        else
          let t := B.δ qb g
          (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr qc =>
        if qc = 0 then
          match g with
          | none => (Sum.inl B.start, none, Dir.right)
          | some _ => (Sum.inr 0, g, Dir.left)
        else if qc = 1 then
          match g with
          | some false => (Sum.inr 3, some true, Dir.stay)
          | some true => (Sum.inr 1, some false, Dir.right)
          | none => (Sum.inr 2, none, Dir.stay)
        else if qc = 3 then (Sum.inr 0, g, Dir.stay)
        else (Sum.inr qc, g, Dir.stay)

/-- 设计文档（`NOTES_T7_loop.md`）里这台机器叫 `enumLoopTM`；本文件叫 `loopTM`，同一个定义。 -/
abbrev enumLoopTM (B : TM Qb (Option Bool)) : TM (Qb ⊕ Fin 6) (Option Bool) := loopTM B

theorem loopTM_start (B : TM Qb (Option Bool)) : (loopTM B).start = Sum.inl B.start := rfl
theorem loopTM_accept (B : TM Qb (Option Bool)) :
    (loopTM B).accept = (Sum.inr 4 : Qb ⊕ Fin 6) := rfl
theorem loopTM_reject (B : TM Qb (Option Bool)) :
    (loopTM B).reject = (Sum.inr 2 : Qb ⊕ Fin 6) := rfl
theorem loopTM_blank (B : TM Qb (Option Bool)) : (loopTM B).blank = none := rfl

/-! ## 3. 停机态与单步（内层机那半边） -/

theorem loop_nonhalt_inl (B : TM Qb (Option Bool)) (qb : Qb)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    ¬(loopTM B).halted ⟨Sum.inl qb, l, a, r⟩ := by
  rintro (h | h) <;> exact Sum.inl_ne_inr h

theorem loop_nonhalt_inr (B : TM Qb (Option Bool)) (qc : Fin 6) (h4 : qc ≠ 4) (h2 : qc ≠ 2)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    ¬(loopTM B).halted ⟨Sum.inr qc, l, a, r⟩ := by
  rintro (h | h)
  · exact h4 (Sum.inr.inj h)
  · exact h2 (Sum.inr.inj h)

/-- 内层机没停时的单步：与 `B` 自己完全一致，状态包一层 `inl`。
`hblank` 是内层机的空白约定（本机空白取 `none`）。 -/
theorem loop_step_inl (B : TM Qb (Option Bool)) (hblank : B.blank = none) {qb : Qb}
    (hacc : qb ≠ B.accept) (hrej : qb ≠ B.reject)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (loopTM B).step ⟨Sum.inl qb, l, a, r⟩ =
      ⟨Sum.inl (B.step ⟨qb, l, a, r⟩).state, (B.step ⟨qb, l, a, r⟩).left,
        (B.step ⟨qb, l, a, r⟩).head, (B.step ⟨qb, l, a, r⟩).right⟩ := by
  have hnh : ¬B.halted ⟨qb, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [TM.step, TM.step]
  simp only [loop_nonhalt_inl B qb l a r, hnh, ↓reduceIte]
  rcases hδ : B.δ qb a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, loopTM, hacc, hrej, hδ, hblank]

/-- 内层机接受后的交接：进计数器「在家」态 1（开始自增）。 -/
theorem loop_step_accept (B : TM Qb (Option Bool)) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    (loopTM B).step ⟨Sum.inl B.accept, l, a, r⟩ = ⟨Sum.inr 1, l, a, r⟩ := by
  simp [TM.step, TM.halted, loopTM, TM.move]

/-- 内层机拒绝后的交接：进本机接受态 4（找到见证）。 -/
theorem loop_step_reject (B : TM Qb (Option Bool)) (hne : B.reject ≠ B.accept)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (loopTM B).step ⟨Sum.inl B.reject, l, a, r⟩ = ⟨Sum.inr 4, l, a, r⟩ := by
  simp [TM.step, TM.halted, loopTM, TM.move, hne]

/-- 内层机那半边的整段 run（还没停机时与 `B` 逐步同步）。 -/
theorem loop_run_inl (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (c : Cfg Qb (Option Bool)) :
    ∀ (t : ℕ), (∀ i < t, (B.run i c).state ≠ B.accept ∧ (B.run i c).state ≠ B.reject) →
      (loopTM B).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
        ⟨Sum.inl (B.run t c).state, (B.run t c).left, (B.run t c).head, (B.run t c).right⟩
  | 0, _ => rfl
  | t + 1, h => by
    have hprev := loop_run_inl B hblank c t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [TM.run_succ (M := loopTM B) t, hprev, loop_step_inl B hblank ht.1 ht.2]
    rw [TM.run_succ B t]

/-! ## 4. 计数器那半边（`Count.countTM` 状态的镜像 + 两个出口的改写） -/

/-- 一步左扫。 -/
theorem loop_seek_step (B : TM Qb (Option Bool)) (L R : List (Option Bool))
    (b g : Option Bool) (hg : g ≠ none) :
    (loopTM B).run 1 ⟨Sum.inr 0, b :: L, g, R⟩ = ⟨Sum.inr 0, L, b, g :: R⟩ := by
  cases g with
  | none => exact absurd rfl hg
  | some v => cases b <;> simp [TM.run, TM.step, TM.halted, loopTM, TM.move]

/-- 进位一步（状态 1 读到 1：写 0 右移）。 -/
theorem loop_carry_step (B : TM Qb (Option Bool)) (L R : List (Option Bool)) (g : Option Bool) :
    (loopTM B).run 1 ⟨Sum.inr 1, L, some true, g :: R⟩ = ⟨Sum.inr 1, some false :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, loopTM, TM.move]

/-- 全 1 溢出（状态 1 右边空了还带着 1）：写 0 出新空白，再一步落本机拒绝态。两步。 -/
theorem loop_overflow_step (B : TM Qb (Option Bool)) (L : List (Option Bool)) :
    (loopTM B).run 2 ⟨Sum.inr 1, L, some true, []⟩ = ⟨Sum.inr 2, some false :: L, none, []⟩ := by
  simp [TM.run, TM.step, TM.halted, loopTM, TM.move]

/-- **左扫到边界**：左边 `L` 全非空白、头也非空白时，走 `|L|+1` 步落在新空白上。 -/
theorem loop_seek_to_blank (B : TM Qb (Option Bool)) :
    ∀ (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)),
      (∀ x ∈ L, x ≠ none) → g ≠ none →
      (loopTM B).run (L.length + 1) ⟨Sum.inr 0, L, g, R⟩ =
        ⟨Sum.inr 0, [], none, L.reverse ++ g :: R⟩
  | [], g, R, _, hg => by
    cases g with
    | none => exact absurd rfl hg
    | some v => simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
  | b :: bs, g, R, h, hg => by
    have hb : b ≠ none := h b (by simp)
    have hbs : ∀ x ∈ bs, x ≠ none := fun x hx => h x (by simp [hx])
    rw [show (b :: bs).length + 1 = 1 + (bs.length + 1) by simp; omega]
    rw [TM.run_add, loop_seek_step B bs R b g hg,
      loop_seek_to_blank B bs b (g :: R) hbs hb]
    simp [List.reverse_cons]

/-- **回最低位**：扫到边界后再右移一格，落在最左的非空白格，**并把控制交给内层机**
（这是与 `Count.countTM` 唯一不同的那一步）。 -/
theorem loop_home_left (B : TM Qb (Option Bool)) :
    ∀ (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)),
      (∀ x ∈ L, x ≠ none) → g ≠ none →
      (loopTM B).run (L.length + 2) ⟨Sum.inr 0, L ++ [none], g, R⟩ =
        homeT (Sum.inl B.start) (L.reverse ++ g :: R)
  | [], g, R, _, hg => by
    cases g with
    | none => exact absurd rfl hg
    | some v => simp [TM.run, TM.step, TM.halted, loopTM, TM.move, homeT]
  | c :: L, g, R, hL, hg => by
    have hc : c ≠ none := hL c (by simp)
    have hstep : (loopTM B).run 1 ⟨Sum.inr 0, (c :: L) ++ [none], g, R⟩ =
        ⟨Sum.inr 0, L ++ [none], c, g :: R⟩ := by
      cases g with
      | none => exact absurd rfl hg
      | some v => simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
    rw [show (c :: L).length + 2 = 1 + (L.length + 2) by simp; omega, TM.run_add, hstep,
      loop_home_left B L c (g :: R) (fun x hx => hL x (by simp [hx])) hc]
    simp [homeT, List.reverse_cons, List.append_assoc]

/-- **进位主链**：`j` 个 1 之后遇 0，写到第一个 0 上、状态落在 3。 -/
theorem loop_carry_chain (B : TM Qb (Option Bool)) (L R : List (Option Bool)) :
    ∀ j : ℕ,
      (loopTM B).run (j + 2) ⟨Sum.inr 1, L, some true,
          List.replicate j (some true) ++ some false :: R⟩ =
        ⟨Sum.inr 3, List.replicate (j + 1) (some false) ++ L, some true, R⟩
  | 0 => by simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
  | j + 1 => by
    have hstep : (loopTM B).run 1 ⟨Sum.inr 1, L, some true,
        List.replicate (j + 1) (some true) ++ some false :: R⟩ =
        ⟨Sum.inr 1, some false :: L, some true,
          List.replicate j (some true) ++ some false :: R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, hstep,
      loop_carry_chain B (some false :: L) R j]
    simp [List.replicate_succ, List.cons_append, PvsNP.replicate_append_cons]

/-- **溢出主链**：`j` 个 1 之后到右端空白，写 0 出新格后落本机拒绝态。 -/
theorem loop_overflow_chain (B : TM Qb (Option Bool)) (L : List (Option Bool)) :
    ∀ j : ℕ,
      (loopTM B).run (j + 2) ⟨Sum.inr 1, L, some true, List.replicate j (some true)⟩ =
        ⟨Sum.inr 2, List.replicate (j + 1) (some false) ++ L, none, []⟩
  | 0 => by simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
  | j + 1 => by
    have hstep : (loopTM B).run 1 ⟨Sum.inr 1, L, some true,
        List.replicate (j + 1) (some true)⟩ =
        ⟨Sum.inr 1, some false :: L, some true, List.replicate j (some true)⟩ := by
      rw [List.replicate_succ]
      simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, hstep,
      loop_overflow_chain B (some false :: L) j]
    simp [List.replicate_succ, List.cons_append, PvsNP.replicate_append_cons]

/-- 一轮：最低位是 0，写 1 后交回内层机。 -/
theorem loop_cycle_zero (B : TM Qb (Option Bool)) (R : List (Option Bool)) :
    (loopTM B).run 4 ⟨Sum.inr 1, [none], some false, R⟩ =
      homeT (Sum.inl B.start) (some true :: R) := by
  simp [TM.run, TM.step, TM.halted, loopTM, TM.move, homeT]

/-- 一轮：最低位是 1，前 `j` 个 1 再一个 0，进位后交回内层机。 -/
theorem loop_cycle_carry (B : TM Qb (Option Bool)) (j : ℕ) (R : List (Option Bool)) :
    (loopTM B).run (2 * j + 6) ⟨Sum.inr 1, [none], some true,
        List.replicate j (some true) ++ some false :: R⟩ =
      homeT (Sum.inl B.start) (List.replicate (j + 1) (some false) ++ some true :: R) := by
  have h1 := loop_carry_chain B [none] R j
  have hstep : (loopTM B).run 1
      (⟨Sum.inr 3, List.replicate (j + 1) (some false) ++ [none], some true, R⟩ :
        Cfg (Qb ⊕ Fin 6) (Option Bool)) =
      ⟨Sum.inr 0, List.replicate (j + 1) (some false) ++ [none], some true, R⟩ := by
    simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
  have h3 := loop_home_left B (List.replicate (j + 1) (some false)) (some true) R
    (by intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_replicate.mp hx; simp) (by simp)
  simp only [List.length_replicate] at h3
  rw [show 2 * j + 6 = (j + 2) + (1 + ((j + 1) + 2)) by omega, TM.run_add, h1,
    TM.run_add, hstep, h3]
  cases j with
  | zero => simp [homeT, List.replicate_succ]
  | succ k => simp [homeT, List.reverse_replicate, List.replicate_succ, List.cons_append,
      PvsNP.replicate_append_cons]

/-- **一轮自增（本机版）**：从「在家」跑一轮，回到内层机起点，`2m+6` 步以内。 -/
theorem loop_round (B : TM Qb (Option Bool)) (bs s : List Bool) (hinc : inc bs = some s) :
    ∃ k, k ≤ 2 * bs.length + 6 ∧
      (loopTM B).run k (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) s := by
  cases bs with
  | nil => simp [inc] at hinc
  | cons w rest =>
    cases w with
    | false =>
      simp only [inc, Option.some.injEq] at hinc
      subst hinc
      refine ⟨4, by simp only [List.length_cons]; omega, ?_⟩
      simpa [homeAt, homeT, pack, List.map] using loop_cycle_zero B (pack rest)
    | true =>
      obtain ⟨j, R', hR, hs⟩ := inc_true_split rest s hinc
      refine ⟨2 * j + 6, ?_, ?_⟩
      · rw [hR]; simp [List.length_append, List.length_replicate]; omega
      · rw [hR, hs]
        simpa [homeAt, homeT, pack, List.map, pack_append, pack_replicate, List.replicate_succ,
          List.cons_append] using loop_cycle_carry B j (pack R')

/-- **溢出（本机版）**：全 1 时跑满，落在本机拒绝态。 -/
theorem loop_overflow (B : TM Qb (Option Bool)) (m : ℕ) :
    (loopTM B).run (m + 1) (homeAt (Sum.inr 1) (List.replicate m true)) =
      ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩ := by
  cases m with
  | zero => simp [homeAt, homeT, TM.run, TM.step, TM.halted, loopTM, TM.move]
  | succ k =>
    have h := loop_overflow_chain B [none] k
    simpa [homeAt, homeT, pack, List.map, pack_replicate, List.replicate_succ] using h


/-! ## 5. 拼段：两段 run 的非停机前缀可以接起来 -/

/-- 两段都不停机 ⇒ 整段不停机（`run` 的加法拼法）。 -/
theorem not_halted_run_add {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ} {a b : ℕ}
    (ha : ∀ i < a, ¬M.halted (M.run i c))
    (hb : ∀ i < b, ¬M.halted (M.run i (M.run a c))) :
    ∀ i < a + b, ¬M.halted (M.run i c) := by
  intro i hi
  by_cases hia : i < a
  · exact ha i hia
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hia)
    rw [TM.run_add]
    exact hb j (by omega)

/-! ## 6. 一轮 = 内层机 + 交接 1 步 + 自增 -/

/-- 交接：从内层机接受态走 1 步进计数器（开始自增）。 -/
theorem loop_handoff (B : TM Qb (Option Bool)) (bs : List Bool) :
    (loopTM B).run 1 (homeAt (Sum.inl B.accept) bs) = homeAt (Sum.inr 1) bs := by
  cases bs with
  | nil => simp [homeAt, homeT, TM.run, TM.step, TM.halted, loopTM, TM.move]
  | cons b rest => simp [homeAt, homeT, TM.run, TM.step, TM.halted, loopTM, TM.move]

/-- 交接：从内层机拒绝态走 1 步进本机接受态（找到见证，带子原样）。 -/
theorem loop_handoff_reject (B : TM Qb (Option Bool)) (hne : B.reject ≠ B.accept)
    (bs : List Bool) :
    (loopTM B).run 1 (homeAt (Sum.inl B.reject) bs) = homeAt (Sum.inr 4) bs := by
  cases bs with
  | nil => simp [homeAt, homeT, TM.run, TM.step, TM.halted, loopTM, TM.move, hne]
  | cons b rest => simp [homeAt, homeT, TM.run, TM.step, TM.halted, loopTM, TM.move, hne]

/-- 「在家」格局在 `inl` 半边永远不停机。 -/
theorem homeAt_nonhalt_inl (B : TM Qb (Option Bool)) (q : Qb) (bs : List Bool) :
    ¬(loopTM B).halted (homeAt (Sum.inl q) bs) := by
  cases bs with
  | nil => simpa only [homeAt_nil] using loop_nonhalt_inl B q _ _ _
  | cons b rest => simpa only [homeAt_cons] using loop_nonhalt_inl B q _ _ _

/-- 「在家」格局在计数器态 1 不停机。 -/
theorem homeAt_nonhalt_inr1 (B : TM Qb (Option Bool)) (bs : List Bool) :
    ¬(loopTM B).halted (homeAt (Sum.inr 1) bs) := by
  cases bs with
  | nil => simpa only [homeAt_nil] using loop_nonhalt_inr B 1 (by decide) (by decide) _ _ _
  | cons b rest =>
    simpa only [homeAt_cons] using loop_nonhalt_inr B 1 (by decide) (by decide) _ _ _

/-- 内层机那一段：从「内层机起点」跑到「内层机出口 `q`」，形状与 `B` 自己的 run 一致。 -/
theorem loop_run_inner_to (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs : List Bool) (t : ℕ) (q : Qb)
    (hbody : B.run t (homeAt B.start bs) = homeAt q bs)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
      (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    (loopTM B).run t (homeAt (Sum.inl B.start) bs) = homeAt (Sum.inl q) bs := by
  cases bs with
  | nil =>
    rw [homeAt_inl B.start [], loop_run_inl B hblank (homeAt B.start []) t hsafe, hbody,
      homeAt_state_self]
    exact (homeAt_inl q []).symm
  | cons b rest =>
    rw [homeAt_inl B.start (b :: rest),
      loop_run_inl B hblank (homeAt B.start (b :: rest)) t hsafe, hbody, homeAt_state_self]
    exact (homeAt_inl q (b :: rest)).symm

/-- 一轮的前半段（内层机接受）：`t` 步 + 交接 1 步，落在计数器态 1。 -/
theorem loop_head_run (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs : List Bool) (t : ℕ)
    (hbody : B.run t (homeAt B.start bs) = homeAt B.accept bs)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
      (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    (loopTM B).run (t + 1) (homeAt (Sum.inl B.start) bs) = homeAt (Sum.inr 1) bs := by
  rw [TM.run_add, loop_run_inner_to B hblank bs t B.accept hbody hsafe, loop_handoff]

/-- 一轮的前半段（内层机拒绝）：`t` 步 + 交接 1 步，落在本机接受态。 -/
theorem loop_head_run_reject (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (bs : List Bool) (t : ℕ)
    (hbody : B.run t (homeAt B.start bs) = homeAt B.reject bs)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
      (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    (loopTM B).run (t + 1) (homeAt (Sum.inl B.start) bs) = homeAt (Sum.inr 4) bs := by
  rw [TM.run_add, loop_run_inner_to B hblank bs t B.reject hbody hsafe,
    loop_handoff_reject B hne]

/-- 一轮的前半段全程不停机（只看内层机接受那种；拒绝版终点就是接受态）。 -/
theorem loop_head_nonhalt (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs : List Bool) (t : ℕ)
    (hbody : B.run t (homeAt B.start bs) = homeAt B.accept bs)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
      (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    ∀ i < t + 1, ¬(loopTM B).halted ((loopTM B).run i (homeAt (Sum.inl B.start) bs)) := by
  have hmid := loop_head_run B hblank bs t hbody hsafe
  have h1 : ¬(loopTM B).halted ((loopTM B).run (t + 1) (homeAt (Sum.inl B.start) bs)) := by
    rw [hmid]
    exact homeAt_nonhalt_inr1 B bs
  intro i hi
  exact TM.not_halted_run_le (loopTM B) (by omega) h1

/-- 一轮的前半段全程不停机（内层机拒绝那种）：终点之前都在 `inl` 半边。 -/
theorem loop_head_nonhalt_reject (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs : List Bool) (t : ℕ)
    (hbody : B.run t (homeAt B.start bs) = homeAt B.reject bs)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
      (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    ∀ i < t + 1, ¬(loopTM B).halted ((loopTM B).run i (homeAt (Sum.inl B.start) bs)) := by
  have hmid := loop_run_inner_to B hblank bs t B.reject hbody hsafe
  have h1 : ¬(loopTM B).halted ((loopTM B).run t (homeAt (Sum.inl B.start) bs)) := by
    rw [hmid]
    exact homeAt_nonhalt_inl B B.reject bs
  intro i hi
  exact TM.not_halted_run_le (loopTM B) (by omega) h1

/-- **一轮的 run（接受版）**：内层机跑 `t` 步接受 → 交接 1 步 → 自增 `k₁` 步回起点。 -/
theorem loop_round_full (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs bs' : List Bool) (t k₁ : ℕ)
    (hbody : B.run t (homeAt B.start bs) = homeAt B.accept bs)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
      (B.run i (homeAt B.start bs)).state ≠ B.reject)
    (hround : (loopTM B).run k₁ (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) bs') :
    (loopTM B).run (t + 1 + k₁) (homeAt (Sum.inl B.start) bs) = homeAt (Sum.inl B.start) bs' := by
  rw [TM.run_add, loop_head_run B hblank bs t hbody hsafe, hround]

/-- **一轮的 run（拒绝版）**：内层机跑 `t` 步拒绝 → 交接 1 步进本机接受态。 -/
theorem loop_round_full_reject (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (bs : List Bool) (t : ℕ)
    (hbody : B.run t (homeAt B.start bs) = homeAt B.reject bs)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
      (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    (loopTM B).run (t + 1) (homeAt (Sum.inl B.start) bs) = homeAt (Sum.inr 4) bs :=
  loop_head_run_reject B hblank hne bs t hbody hsafe

/-- **一轮的 run（溢出版）**：内层机接受 → 交接 → 计数器溢出（本机拒绝）。 -/
theorem loop_round_overflow (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (m t : ℕ)
    (hbody : B.run t (homeAt B.start (List.replicate m true))
      = homeAt B.accept (List.replicate m true))
    (hsafe : ∀ i < t, (B.run i (homeAt B.start (List.replicate m true))).state ≠ B.accept ∧
      (B.run i (homeAt B.start (List.replicate m true))).state ≠ B.reject) :
    (loopTM B).run (t + 1 + (m + 1)) (homeAt (Sum.inl B.start) (List.replicate m true)) =
      ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩ := by
  rw [TM.run_add, loop_head_run B hblank (List.replicate m true) t hbody hsafe, loop_overflow B m]

/-- **一轮全程不停机**：内层机 + 交接（`t+1` 步）再接自增 `k₁` 步，终点没停机就整段没停机。 -/
theorem loop_round_nonhalt (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs hs : List Bool) (t k₁ : ℕ)
    (hbody : B.run t (homeAt B.start bs) = homeAt B.accept bs)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
      (B.run i (homeAt B.start bs)).state ≠ B.reject)
    (hrest : (loopTM B).run k₁ (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) hs) :
    ∀ i < t + 1 + k₁, ¬(loopTM B).halted ((loopTM B).run i (homeAt (Sum.inl B.start) bs)) := by
  have hhead := loop_head_nonhalt B hblank bs t hbody hsafe
  have hmid := loop_head_run B hblank bs t hbody hsafe
  have hfin : ¬(loopTM B).halted ((loopTM B).run k₁ (homeAt (Sum.inr 1) bs)) := by
    rw [hrest]
    exact homeAt_nonhalt_inl B B.start hs
  refine not_halted_run_add (loopTM B) hhead ?_
  intro j hj
  rw [hmid]
  exact TM.not_halted_run_le (loopTM B) (by omega) hfin

/-- **溢出前一刻**：计数器从「全是 1」的左文出发，`m+1` 步后落在「头读空白、状态 1」
——也就是下一步才拒绝。 -/
theorem loop_overflow_prehalt (B : TM Qb (Option Bool)) (L : List (Option Bool)) :
    ∀ m : ℕ,
      (loopTM B).run (m + 1) ⟨Sum.inr 1, L, some true, List.replicate m (some true)⟩ =
        ⟨Sum.inr 1, List.replicate (m + 1) (some false) ++ L, none, []⟩
  | 0 => by simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
  | m + 1 => by
    have hstep : (loopTM B).run 1 ⟨Sum.inr 1, L, some true,
        List.replicate (m + 1) (some true)⟩ =
        ⟨Sum.inr 1, some false :: L, some true, List.replicate m (some true)⟩ := by
      rw [List.replicate_succ]
      simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
    nth_rewrite 1 [show m + 1 + 1 = 1 + (m + 1) by omega]
    rw [TM.run_add, hstep, loop_overflow_prehalt B (some false :: L) m]
    simp [List.replicate_succ, List.cons_append, PvsNP.replicate_append_cons]

/-- **溢出段全程不停机（一般形状）**：左文 `L` 任意，跑 `m+2` 步才拒绝，之前都不停机。 -/
theorem loop_overflow_nonhalt_gen (B : TM Qb (Option Bool)) (L : List (Option Bool)) (m : ℕ) :
    ∀ j < m + 2, ¬(loopTM B).halted
      ((loopTM B).run j ⟨Sum.inr 1, L, some true, List.replicate m (some true)⟩) := by
  have hpre := loop_overflow_prehalt B L m
  have hnh : ¬(loopTM B).halted
      ((loopTM B).run (m + 1) ⟨Sum.inr 1, L, some true, List.replicate m (some true)⟩) := by
    rw [hpre]
    exact loop_nonhalt_inr B 1 (by decide) (by decide) _ _ _
  intro j hj
  exact TM.not_halted_run_le (loopTM B) (by omega) hnh

/-- **溢出段全程不停机（「在家」形状）**。 -/
theorem loop_overflow_nonhalt (B : TM Qb (Option Bool)) (m : ℕ) :
    ∀ j < m + 1, ¬(loopTM B).halted
      ((loopTM B).run j (homeAt (Sum.inr 1) (List.replicate m true))) := by
  cases m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact homeAt_nonhalt_inr1 B []
  | succ k =>
    have hcfg : homeAt (Sum.inr 1) (List.replicate (k + 1) true) =
        (⟨Sum.inr 1, [none], some true, List.replicate k (some true)⟩ :
          Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
      rw [List.replicate_succ]
      simp [homeAt, homeT, pack, List.map, pack_replicate]
    intro j hj
    rw [hcfg]
    exact loop_overflow_nonhalt_gen B [none] k j (by omega)

/-! ## 7. 走 `k` 轮 -/

/-- **`k` 轮**：`k` 个候选都试过、每轮内层机接受，则机器回到内层机起点，
计数器那几格就是第 `k` 个候选（`incN k` 的产物）；并且终点之前不停机。 -/
theorem loop_rounds (B : TM Qb (Option Bool)) (hblank : B.blank = none) (b m : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    ∀ (k : ℕ) (s : List Bool), incN k (List.replicate m false) = some s →
      ∃ K, K ≤ k * (b + 2 * m + 7) ∧
        (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
          = homeAt (Sum.inl B.start) s ∧
        ∀ i < K, ¬(loopTM B).halted
          ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false)))
  | 0, s, h => by
    simp only [incN, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, rfl, by intro i hi; omega⟩
  | k + 1, s, h => by
    simp only [incN, Option.bind_eq_bind] at h
    cases h' : incN k (List.replicate m false) with
    | none => simp [h'] at h
    | some mid =>
      simp only [h', Option.bind_some] at h
      obtain ⟨K1, hK1, hrun1, hsafe1⟩ := loop_rounds B hblank b m hacc k mid h'
      have hlen : mid.length = m := by
        have := incN_length k (List.replicate m false) mid h'
        simpa using this
      obtain ⟨t, ht, hbody, hsafe⟩ := hacc mid hlen
      obtain ⟨k₁, hk₁, hround⟩ := loop_round B mid s h
      refine ⟨K1 + (t + 1 + k₁), ?_, ?_, ?_⟩
      · rw [hlen] at hk₁
        nlinarith
      · rw [TM.run_add, hrun1]
        exact loop_round_full B hblank mid s t k₁ hbody hsafe hround
      · refine not_halted_run_add (loopTM B) hsafe1 ?_
        intro i hi
        rw [hrun1]
        exact loop_round_nonhalt B hblank mid s t k₁ hbody hsafe hround i hi

/-- **走到第 `k` 个候选**（`k < 2^m`）：走到、步数 `k(b+2m+7)` 以内、沿途不停机。 -/
theorem loop_after_k (B : TM Qb (Option Bool)) (hblank : B.blank = none) (b m : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    (k : ℕ) (hk : k < 2 ^ m) :
    ∃ (s : List Bool) (K : ℕ), b2n s = k ∧ s.length = m ∧ K ≤ k * (b + 2 * m + 7) ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = homeAt (Sum.inl B.start) s ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  obtain ⟨s, hinc, hval, hlen⟩ := enum_candidates m k hk
  obtain ⟨K, hK, hrun, hsafe⟩ := loop_rounds B hblank b m hacc k s hinc
  exact ⟨s, K, hval, hlen, hK, hrun, hsafe⟩

/-! ## 8. 主定理：找到 → 接受；试完 → 拒绝 -/

/-- **找到见证 → 本机接受**：第 `k₀` 个候选上内层机拒绝，则本机在该轮接受，
接受态带上留着那个候选。全程之前不停机。 -/
theorem loop_found (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (b m : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} {s₀ : List Bool} (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = homeAt (Sum.inr 4) s₀ ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  obtain ⟨K1, hK1, hrun1, hsafe1⟩ := loop_rounds B hblank b m hacc k₀ s₀ hs₀
  refine ⟨K1 + (t + 1), by omega, ?_, ?_⟩
  · rw [TM.run_add, hrun1]
    exact loop_round_full_reject B hblank hne s₀ t hbody hsafe
  · refine not_halted_run_add (loopTM B) hsafe1 ?_
    intro i hi
    rw [hrun1]
    exact loop_head_nonhalt_reject B hblank s₀ t hbody hsafe i hi

/-- **全部试完 → 本机拒绝**：`2^m` 个候选上内层机都接受，则计数器溢出、本机拒绝。
全程之前不停机。 -/
theorem loop_none (B : TM Qb (Option Bool)) (hblank : B.blank = none) (b m : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    ∃ K, K ≤ (2 ^ m - 1) * (b + 2 * m + 7) + b + 1 + (m + 1) ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩ ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  have hlt : 2 ^ m - 1 < 2 ^ m := by
    have : 0 < 2 ^ m := pow_pos (by decide) m
    omega
  obtain ⟨s, hinc, hval, hlen⟩ := enum_candidates m (2 ^ m - 1) hlt
  have hs : s = List.replicate m true := by
    apply b2n_inj s (List.replicate m true)
    · rw [hlen]; simp
    · rw [hval, b2n_true]
  subst hs
  obtain ⟨K1, hK1, hrun1, hsafe1⟩ := loop_rounds B hblank b m hacc (2 ^ m - 1)
    (List.replicate m true) hinc
  obtain ⟨t, _ht, hbody, hsafe⟩ := hacc (List.replicate m true) (by simp)
  refine ⟨K1 + (t + 1 + (m + 1)), by nlinarith, ?_, ?_⟩
  · rw [TM.run_add, hrun1]
    exact loop_round_overflow B hblank m t hbody hsafe
  · -- 三段：前 `K1` 轮 → 内层机 + 交接（`t+1`）→ 溢出段（`m+1`）
    have hAB : ∀ i < K1 + (t + 1), ¬(loopTM B).halted
        ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
      refine not_halted_run_add (loopTM B) hsafe1 ?_
      intro i hi
      rw [hrun1]
      exact loop_head_nonhalt B hblank (List.replicate m true) t hbody hsafe i hi
    have hBC : ∀ i < m + 1, ¬(loopTM B).halted
        ((loopTM B).run i ((loopTM B).run (K1 + (t + 1))
          (homeAt (Sum.inl B.start) (List.replicate m false)))) := by
      intro j hj
      have heq : (loopTM B).run (K1 + (t + 1))
          (homeAt (Sum.inl B.start) (List.replicate m false)) =
          homeAt (Sum.inr 1) (List.replicate m true) := by
        rw [TM.run_add, hrun1,
          loop_head_run B hblank (List.replicate m true) t hbody hsafe]
      rw [heq]
      exact loop_overflow_nonhalt B m j hj
    have := not_halted_run_add (loopTM B) hAB hBC
    simpa only [show K1 + (t + 1) + (m + 1) = K1 + (t + 1 + (m + 1)) by omega] using this

/-! ## 9. 公理审计 -/

#print axioms loopTM
#print axioms enumLoopTM
#print axioms loop_round
#print axioms loop_overflow
#print axioms loop_round_full
#print axioms loop_rounds
#print axioms loop_after_k
#print axioms loop_found
#print axioms loop_none

end EnumLoop
end PvsNP
