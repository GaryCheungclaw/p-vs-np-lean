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

/-! ## 9. 反向定理：本机接受 ⇒ 某一轮内层机拒绝 -/

/-! ## 打包：内层机格局 ↔ 左半边 -/

/-- 把内层机（任意字母表 `Option Bool`）的格局打包进 `Qb ⊕ Fin 6` 的左半边。 -/
def wrapInl {Q : Type} (c : Cfg Q (Option Bool)) : Cfg (Q ⊕ Fin 6) (Option Bool) :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

theorem wrapInl_homeAt {Q : Type} (q : Q) (bs : List Bool) :
    wrapInl (homeAt q bs) = homeAt (Sum.inl q) bs := (homeAt_inl q bs).symm

theorem wrapInl_state {Q : Type} (c : Cfg Q (Option Bool)) :
    (wrapInl c).state = Sum.inl c.state := rfl

/-- 包装后单步 = 内层机单步再包装（内层机没停时）。 -/
theorem loop_step_wrap (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    {c : Cfg Qb (Option Bool)} (hacc : c.state ≠ B.accept) (hrej : c.state ≠ B.reject) :
    (loopTM B).step (wrapInl c) = wrapInl (B.step c) := by
  obtain ⟨q, l, a, r⟩ := c
  exact loop_step_inl B hblank hacc hrej l a r

/-- 「在家」形状下的两个交接（单步版）。 -/
theorem loop_step_home_accept (B : TM Qb (Option Bool)) (bs : List Bool) :
    (loopTM B).step (homeAt (Sum.inl B.accept) bs) = homeAt (Sum.inr 1) bs := by
  cases bs <;> simp [homeAt, homeT, TM.step, TM.halted, loopTM, TM.move]

theorem loop_step_home_reject (B : TM Qb (Option Bool)) (hne : B.reject ≠ B.accept)
    (bs : List Bool) :
    (loopTM B).step (homeAt (Sum.inl B.reject) bs) = homeAt (Sum.inr 4) bs := by
  cases bs <;> simp [homeAt, homeT, TM.step, TM.halted, loopTM, TM.move, hne]

/-- 「在家」起点走一步 = 内层机走一步（包装形）。 -/
theorem loop_step_home_start (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (bs : List Bool) :
    (loopTM B).step (homeAt (Sum.inl B.start) bs) = wrapInl (B.run 1 (homeAt B.start bs)) := by
  have hA : (homeAt B.start bs).state ≠ B.accept := by simpa [homeAt_state_self] using hsA
  have hR : (homeAt B.start bs).state ≠ B.reject := by simpa [homeAt_state_self] using hsR
  rw [← wrapInl_homeAt, loop_step_wrap B hblank hA hR]
  rfl

/-! ## 位串 ↔ 「在家」形状的单射 -/

theorem pack_inj : ∀ (bs cs : List Bool), pack bs = pack cs → bs = cs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [pack] at h
  | _ :: _, [], h => by simp [pack] at h
  | b :: bs, c :: cs, h => by
    simp only [pack_cons, List.cons.injEq, Option.some.injEq] at h
    obtain ⟨hb, hrest⟩ := h
    subst hb
    rw [pack_inj bs cs hrest]

theorem homeAt_inj {Q : Type} {q q' : Q} {bs bs' : List Bool}
    (h : homeAt q bs = homeAt q' bs') : q = q' ∧ bs = bs' := by
  have hq : q = q' := by
    have := congrArg Cfg.state h
    simpa [homeAt_state_self] using this
  refine ⟨hq, ?_⟩
  cases bs with
  | nil =>
    cases bs' with
    | nil => rfl
    | cons c cs =>
      have hh := congrArg Cfg.head h
      simp [homeAt, homeT] at hh
  | cons b bs =>
    cases bs' with
    | nil =>
      have hh := congrArg Cfg.head h
      simp [homeAt, homeT] at hh
    | cons c cs =>
      have hr := congrArg Cfg.right h
      simp only [homeAt, homeT] at hr
      have hb : b = c := by
        have hh := congrArg Cfg.head h
        simp only [homeAt, homeT] at hh
        simpa using hh
      subst hb
      rw [pack_inj bs cs hr]

theorem homeAt_state_inj {Q : Type} {q q' : Q} {bs : List Bool}
    (h : homeAt q bs = homeAt q' bs) : q = q' := (homeAt_inj h).1

/-! ## 内层机接口 -/

/-- **内层机「干净停机」**：每个长度 `m` 的候选，从「在家」出发，在某个首次时刻
停在接受态或拒绝态，且**带子逐字回原位**（`homeAt q bs`），之前不停机。 -/
def CleanHalts (B : TM Qb (Option Bool)) (m : ℕ) : Prop :=
  ∀ (bs : List Bool), bs.length = m →
    ∃ t, (B.run t (homeAt B.start bs) = homeAt B.accept bs ∨
          B.run t (homeAt B.start bs) = homeAt B.reject bs) ∧
      ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
               (B.run i (homeAt B.start bs)).state ≠ B.reject

/-- 干净停机 ⇒ 停机时刻 ≥ 1（起点本身不是停机态）。 -/
theorem one_le_haltTime {B : TM Qb (Option Bool)} {bs : List Bool}
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) {t : ℕ}
    (h : B.run t (homeAt B.start bs) = homeAt B.accept bs ∨
         B.run t (homeAt B.start bs) = homeAt B.reject bs) : 1 ≤ t := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rw [h0] at h
    simp only [TM.run] at h
    rcases h with h | h
    · exact absurd (homeAt_state_inj h) hsA
    · exact absurd (homeAt_state_inj h) hsR
  · exact hpos

/-- `inc bs = none` 且长度 `m` ⇒ 全 1。 -/
theorem inc_none_eq_replicate {m : ℕ} {bs : List Bool} (hlen : bs.length = m)
    (h : inc bs = none) : bs = List.replicate m true := by
  have h1 : b2n bs = 2 ^ bs.length - 1 := (inc_none_iff bs).mp h
  apply b2n_inj
  · rw [hlen]; simp
  · rw [h1, hlen, b2n_true]

/-! ## 反向不变量 -/

/-- 反向分析的中间不变量（四种形态）：

1. 内层机那半边正在跑某个候选（`wrapInl (B.run i …)`，`i ≤ t`，`t` 是首次停机时刻）；
2. 计数器那半边正在自增（跑自 `homeAt (inr 1) bs` 的第 `j` 步，`j ≤ k₁`，
   `k₁` 处或是回到下一轮起点、或是溢出）；
3. 本机已接受（`homeAt (inr 4) bs`，且**带着见证**：内层机在这个候选上拒绝）；
4. 本机已拒绝（`inr 2`，溢出）。 -/
def revInv (B : TM Qb (Option Bool)) (m : ℕ) (c : Cfg (Qb ⊕ Fin 6) (Option Bool)) : Prop :=
  (∃ (bs : List Bool) (t i : ℕ), bs.length = m ∧
      (B.run t (homeAt B.start bs) = homeAt B.accept bs ∨
       B.run t (homeAt B.start bs) = homeAt B.reject bs) ∧
      (∀ j < t, (B.run j (homeAt B.start bs)).state ≠ B.accept ∧
                (B.run j (homeAt B.start bs)).state ≠ B.reject) ∧
      i ≤ t ∧ c = wrapInl (B.run i (homeAt B.start bs)))
  ∨ (∃ (bs : List Bool) (j k₁ : ℕ), bs.length = m ∧ j ≤ k₁ ∧
      c = (loopTM B).run j (homeAt (Sum.inr 1) bs) ∧
      ((∃ bs', bs'.length = m ∧
          (loopTM B).run k₁ (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) bs')
       ∨ ((loopTM B).run k₁ (homeAt (Sum.inr 1) bs)).state = Sum.inr 2))
  ∨ (∃ (bs : List Bool) (t : ℕ), bs.length = m ∧
      c = homeAt (Sum.inr 4) bs ∧ B.run t (homeAt B.start bs) = homeAt B.reject bs)
  ∨ c.state = (Sum.inr 2 : Qb ⊕ Fin 6)

theorem revInv_zero (B : TM Qb (Option Bool)) (m : ℕ) (hc : CleanHalts B m) :
    revInv B m (homeAt (Sum.inl B.start) (List.replicate m false)) := by
  obtain ⟨t, hstop, hsafe⟩ := hc (List.replicate m false) (by simp)
  refine Or.inl ⟨List.replicate m false, t, 0, by simp, hstop, hsafe, Nat.zero_le t, ?_⟩
  show homeAt (Sum.inl B.start) (List.replicate m false) =
    wrapInl (B.run 0 (homeAt B.start (List.replicate m false)))
  rw [show B.run 0 (homeAt B.start (List.replicate m false))
    = homeAt B.start (List.replicate m false) from rfl]
  exact (wrapInl_homeAt B.start _).symm

/-- **不变量一步保持**。 -/
theorem revInv_step (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (m : ℕ) (hc : CleanHalts B m) {c : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hinv : revInv B m c) : revInv B m ((loopTM B).step c) := by
  rcases hinv with ⟨bs, t, i, hlen, hstop, hsafe, hit, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · -- 形态 1：内层机那半边
    by_cases hlt : i < t
    · -- 还在跑：跟着 `B` 走一步
      have hA : (B.run i (homeAt B.start bs)).state ≠ B.accept := (hsafe i hlt).1
      have hR : (B.run i (homeAt B.start bs)).state ≠ B.reject := (hsafe i hlt).2
      refine Or.inl ⟨bs, t, i + 1, hlen, hstop, hsafe, by omega, ?_⟩
      rw [heq, TM.run_succ]
      exact loop_step_wrap B hblank hA hR
    · -- `i = t`：交接
      have hit' : i = t := by omega
      subst hit'
      rcases hstop with hacc | hrej
      · -- 内层机接受 ⇒ 进计数器
        have hstep : (loopTM B).step c = homeAt (Sum.inr 1) bs := by
          rw [heq, hacc, wrapInl_homeAt]
          exact loop_step_home_accept B bs
        rcases hinc : inc bs with _ | bs'
        · -- 全 1：计数器溢出（终点 `inr 2`）
          have hrep : bs = List.replicate m true := inc_none_eq_replicate hlen hinc
          subst hrep
          refine Or.inr (Or.inl ⟨List.replicate m true, 0, m + 1, by simp, Nat.zero_le _,
            ?_, Or.inr ?_⟩)
          · rw [hstep]; rfl
          · rw [loop_overflow B m]
        · -- 进位：交回下一轮起点
          obtain ⟨k₁, -, hrun⟩ := loop_round B bs bs' hinc
          have hlen' : bs'.length = m := by
            rw [← hlen]; exact inc_length bs bs' hinc
          refine Or.inr (Or.inl ⟨bs, 0, k₁, hlen, Nat.zero_le _, ?_,
            Or.inl ⟨bs', hlen', by simpa using hrun⟩⟩)
          rw [hstep]; rfl
      · -- 内层机拒绝 ⇒ 本机接受（带见证）
        refine Or.inr (Or.inr (Or.inl ⟨bs, i, hlen, ?_, hrej⟩))
        rw [heq, hrej, wrapInl_homeAt]
        exact loop_step_home_reject B hne bs
  · -- 形态 2：计数器那半边
    by_cases hlt : j < k₁
    · -- 还在自增：沿轨迹再走一步（终点不变）
      refine Or.inr (Or.inl ⟨bs, j + 1, k₁, hlen, by omega, ?_, hend⟩)
      rw [heq, TM.run_succ]
    · -- `j = k₁`：到达终点
      have hjeq : j = k₁ := by omega
      subst hjeq
      rcases hend with ⟨bs', hlen', hk₁⟩ | hst2
      · -- 终点是下一轮起点 ⇒ 转入内层机形态（`i = 1`）
        have hstep : (loopTM B).step c = wrapInl (B.run 1 (homeAt B.start bs')) := by
          rw [heq, hk₁]
          exact loop_step_home_start B hblank hsA hsR bs'
        obtain ⟨t, hstop, hsafe⟩ := hc bs' hlen'
        exact Or.inl ⟨bs', t, 1, hlen', hstop, hsafe, one_le_haltTime hsA hsR hstop, hstep⟩
      · -- 终点是溢出（`inr 2`）⇒ 已停机，转入形态 4
        have hstate2 : c.state = (Sum.inr 2 : Qb ⊕ Fin 6) := by
          rw [heq]; exact hst2
        have hhalt : (loopTM B).halted c := Or.inr hstate2
        refine Or.inr (Or.inr (Or.inr ?_))
        rw [TM.step_of_halted (M := loopTM B) hhalt]
        exact hstate2
  · -- 形态 3：已接受，停机态是永驻点
    have hhalt : (loopTM B).halted c := by
      rw [heq]
      exact Or.inl (homeAt_state_self (Sum.inr 4) bs)
    refine Or.inr (Or.inr (Or.inl ⟨bs, t, hlen, ?_, hbody⟩))
    rw [TM.step_of_halted (M := loopTM B) hhalt]
    exact heq
  · -- 形态 4：已拒绝（溢出），同样是永驻点
    have hhalt : (loopTM B).halted c := Or.inr hstate
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [TM.step_of_halted (M := loopTM B) hhalt]
    exact hstate

/-- **不变量沿轨迹不变**。 -/
theorem revInv_all (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (m : ℕ) (hc : CleanHalts B m) (K : ℕ) :
    revInv B m ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  induction K with
  | zero => exact revInv_zero B m hc
  | succ K ih =>
    rw [TM.run_succ]
    exact revInv_step B hblank hne hsA hsR m hc ih

/-- **反向定理：本机停在接受态 ⇒ 某个候选上内层机拒绝**（不是「对所有」，是「存在」）。

`CleanHalts` 是内层机的接口假设：每个长度 `m` 的候选从「在家」出发都能在某个首次时刻
停在接受/拒绝态且**带子逐字回原位**。没有这条，本机可能在带子被弄乱的格局上接受，
反向结论就不成立。 -/
theorem loop_accepts_only_on_reject (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (m : ℕ) (hc : CleanHalts B m) {K : ℕ} {s : List Bool}
    (hK : (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
      = homeAt (Sum.inr 4) s) :
    ∃ (k t : ℕ), k < 2 ^ m ∧ incN k (List.replicate m false) = some s ∧
      B.run t (homeAt B.start s) = homeAt B.reject s := by
  have hinv := revInv_all B hblank hne hsA hsR m hc K
  rw [hK] at hinv
  rcases hinv with ⟨bs, t, i, hlen, hstop, hsafe, hit, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · -- 形态 1：状态在 `inl` 半边，与终点 `inr 4` 冲突
    have h := congrArg Cfg.state heq
    simp [wrapInl, homeAt_state_self] at h
  · -- 形态 2：计数器段永远不会出现接受态（接受态是永驻点，而段末不是）
    have hstate4 : ((loopTM B).run j (homeAt (Sum.inr 1) bs)).state = Sum.inr 4 := by
      rw [← heq, homeAt_state_self]
    have hfrozen : (loopTM B).run k₁ (homeAt (Sum.inr 1) bs)
        = (loopTM B).run j (homeAt (Sum.inr 1) bs) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
      rw [hd, TM.run_add]
      exact TM.run_of_halted (loopTM B) (Or.inl hstate4) d
    rcases hend with ⟨bs', hlen', hk₁⟩ | hst2
    · have hh : (loopTM B).run j (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) bs' := by
        rw [← hfrozen]; exact hk₁
      have := congrArg Cfg.state hh
      rw [hstate4, homeAt_state_self] at this
      simp at this
    · rw [hfrozen, hstate4] at hst2
      simp at hst2
  · -- 形态 3：本机接受，见证就在手边
    have hs : s = bs := (homeAt_inj heq).2
    have hlt : b2n bs < 2 ^ m := by
      have := b2n_lt bs
      rwa [hlen] at this
    obtain ⟨s', hinc', hval', hlen'⟩ := enum_candidates m (b2n bs) hlt
    have hs' : s' = bs := b2n_inj s' bs (by rw [hlen', hlen]) hval'
    rw [hs'] at hinc'
    rw [hs]
    exact ⟨b2n bs, t, hlt, hinc', hbody⟩
  · -- 形态 4：状态是 `inr 2`，与 `inr 4` 冲突
    simp [homeAt_state_self] at hstate

/-! ## 10. 公理审计 -/

#print axioms loopTM
#print axioms enumLoopTM
#print axioms loop_round
#print axioms loop_overflow
#print axioms loop_round_full
#print axioms loop_rounds
#print axioms loop_after_k
#print axioms loop_found
#print axioms loop_none
#print axioms loop_accepts_only_on_reject
#print axioms revInv_step

end EnumLoop
end PvsNP
