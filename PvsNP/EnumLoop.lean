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

/-! ## 10. 内层机接口束 + 判定定理（接受 ⟺ 存在被拒候选） -/

/-! ## 有界内层机接口 + 假设束 -/

/-- 有步数上界的内层机接口：每个长度 `m` 的候选，在 `b` 步以内、某个首次时刻
停在接受/拒绝态，且带子逐字回原位。 -/
def CleanHaltsB (B : TM Qb (Option Bool)) (m b : ℕ) : Prop :=
  ∀ (bs : List Bool), bs.length = m →
    ∃ t, t ≤ b ∧ (B.run t (homeAt B.start bs) = homeAt B.accept bs ∨
          B.run t (homeAt B.start bs) = homeAt B.reject bs) ∧
      ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
               (B.run i (homeAt B.start bs)).state ≠ B.reject

theorem CleanHalts_of_bound {B : TM Qb (Option Bool)} {m b : ℕ} (h : CleanHaltsB B m b) :
    CleanHalts B m := by
  intro bs hlen
  obtain ⟨t, -, h1, h2⟩ := h bs hlen
  exact ⟨t, h1, h2⟩

/-- **内层机的完整假设束**（都是真机器才有的性质，逐条写明，不许默认成立）。 -/
structure InnerOK (B : TM Qb (Option Bool)) (m b : ℕ) : Prop where
  /-- 空白符号必须是 `none`（本机的空白约定，`loopTM.blank = none`）。 -/
  blank : B.blank = none
  /-- 接受态与拒绝态不同。 -/
  ne : B.accept ≠ B.reject
  /-- 起点不是停机态（否则「干净停机」在 `t = 0` 就成立，与「首次」冲突）。 -/
  start_acc : B.start ≠ B.accept
  /-- 起点不是停机态。 -/
  start_rej : B.start ≠ B.reject
  /-- 每个候选 `b` 步以内干净停机。 -/
  clean : CleanHaltsB B m b

theorem InnerOK.ne' {B : TM Qb (Option Bool)} {m b : ℕ} (h : InnerOK B m b) :
    B.reject ≠ B.accept := h.ne.symm

theorem InnerOK.cleanHalts {B : TM Qb (Option Bool)} {m b : ℕ} (h : InnerOK B m b) :
    CleanHalts B m := CleanHalts_of_bound h.clean

/-! ## 内层机拒绝 ⇒ 干净停机那一次就是拒绝 -/

/-- 「首次停机」唯一：若干净停机落在接受态，而另有某时刻停在拒绝态，矛盾。 -/
theorem clean_reject_of_run_reject {B : TM Qb (Option Bool)} {m b : ℕ} (h : InnerOK B m b)
    {s : List Bool} (hlen : s.length = m) {t : ℕ}
    (hbody : B.run t (homeAt B.start s) = homeAt B.reject s) :
    ∃ t', t' ≤ b ∧ B.run t' (homeAt B.start s) = homeAt B.reject s ∧
      ∀ i < t', (B.run i (homeAt B.start s)).state ≠ B.accept ∧
                 (B.run i (homeAt B.start s)).state ≠ B.reject := by
  obtain ⟨t', ht', hdisj, hsafe⟩ := h.clean s hlen
  rcases hdisj with hacc | hrej
  · exfalso
    -- 终点状态：`t'` 是接受，`t` 是拒绝；比较两个时刻的先后
    have hst' : (B.run t' (homeAt B.start s)).state = B.accept := by
      rw [hacc, homeAt_state_self]
    have hst : (B.run t (homeAt B.start s)).state = B.reject := by
      rw [hbody, homeAt_state_self]
    rcases le_total t' t with hle | hle
    · -- `t' ≤ t`：接受态是永驻点，`t` 时仍是接受态
      have hf : B.run t (homeAt B.start s) = B.run t' (homeAt B.start s) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, TM.run_add]
        exact TM.run_of_halted B (Or.inl hst') d
      rw [hf, hst'] at hst
      exact h.ne hst
    · -- `t ≤ t'`：拒绝态是永驻点
      have hf : B.run t' (homeAt B.start s) = B.run t (homeAt B.start s) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, TM.run_add]
        exact TM.run_of_halted B (Or.inr hst) d
      rw [hf, hst] at hst'
      exact h.ne hst'.symm
  · exact ⟨t', ht', hrej, hsafe⟩

/-! ## 走 `k` 轮（每轮要么继续、要么已接受） -/

/-- **走 `k` 轮：要么回到第 `k` 个候选的起点，要么早就接受了**（带步数上界）。 -/
theorem loop_walk (B : TM Qb (Option Bool)) {m b : ℕ} (h : InnerOK B m b) :
    ∀ (k : ℕ) (s : List Bool), incN k (List.replicate m false) = some s →
      ∃ (K : ℕ) (s' : List Bool), K ≤ k * (b + 2 * m + 7) ∧
        (((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
            = homeAt (Sum.inl B.start) s' ∧ s' = s) ∨
         ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
            = homeAt (Sum.inr 4) s'))
  | 0, s, hinc => by
    simp only [incN, Option.some.injEq] at hinc
    subst hinc
    exact ⟨0, List.replicate m false, by simp, Or.inl ⟨rfl, rfl⟩⟩
  | k + 1, s, hinc => by
    simp only [incN, Option.bind_eq_bind] at hinc
    cases hprev : incN k (List.replicate m false) with
    | none => simp [hprev] at hinc
    | some mid =>
      simp only [hprev, Option.bind_some] at hinc
      obtain ⟨K₁, s', hK₁, hres⟩ := loop_walk B h k mid hprev
      rcases hres with ⟨hrun, hs'⟩ | hacc
      · -- 走到第 `k` 个候选起点：再跑一轮
        have hrun' : (loopTM B).run K₁ (homeAt (Sum.inl B.start) (List.replicate m false))
            = homeAt (Sum.inl B.start) mid := by rw [hrun, hs']
        have hlen : mid.length = m := by
          have := incN_length k (List.replicate m false) mid hprev
          simpa using this
        obtain ⟨t, ht, hdisj, hsafe⟩ := h.clean mid hlen
        rcases hdisj with haccmid | hrejmid
        · -- 内层机接受：自增到下一轮
          obtain ⟨k₁, hk₁, hround⟩ := loop_round B mid s hinc
          have hk₁' : k₁ ≤ 2 * m + 6 := by rw [hlen] at hk₁; exact hk₁
          refine ⟨K₁ + (t + 1 + k₁), s, ?_, Or.inl ⟨?_, rfl⟩⟩
          · have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7) = (k + 1) * (b + 2 * m + 7) := by
              ring
            omega
          · rw [TM.run_add, hrun']
            exact loop_round_full B h.blank mid s t k₁ haccmid hsafe hround
        · -- 内层机拒绝：本机接受
          refine ⟨K₁ + (t + 1), mid, ?_, Or.inr ?_⟩
          · have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7) = (k + 1) * (b + 2 * m + 7) := by
              ring
            omega
          · rw [TM.run_add, hrun']
            exact loop_round_full_reject B h.blank h.ne' mid t hrejmid hsafe
      · -- 早就接受了
        refine ⟨K₁, s', ?_, Or.inr hacc⟩
        have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7) = (k + 1) * (b + 2 * m + 7) := by
          ring
        omega

/-- **存在被拒候选 ⇒ 本机接受**（带步数上界）。 -/
theorem loop_some_reject_accepts (B : TM Qb (Option Bool)) {m b : ℕ} (h : InnerOK B m b)
    {k₀ : ℕ} {s : List Bool} (hinc : incN k₀ (List.replicate m false) = some s)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s) = homeAt B.reject s)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s)).state ≠ B.accept ∧
                       (B.run i (homeAt B.start s)).state ≠ B.reject) :
    ∃ (K : ℕ) (s' : List Bool), K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = homeAt (Sum.inr 4) s' := by
  obtain ⟨K₁, s', hK₁, hres⟩ := loop_walk B h k₀ s hinc
  rcases hres with ⟨hrun, hs'⟩ | hacc
  · have hrun' : (loopTM B).run K₁ (homeAt (Sum.inl B.start) (List.replicate m false))
        = homeAt (Sum.inl B.start) s := by rw [hrun, hs']
    refine ⟨K₁ + (t + 1), s, by omega, ?_⟩
    rw [TM.run_add, hrun']
    exact loop_round_full_reject B h.blank h.ne' s t hbody hsafe
  · exact ⟨K₁, s', by omega, hacc⟩

/-- **判定定理**：在内层机接口下，本机接受 ⟺ 存在某个候选（`k < 2^m`）被内层机拒绝。 -/
theorem loop_decides (B : TM Qb (Option Bool)) {m b : ℕ} (h : InnerOK B m b) :
    (∃ (K : ℕ) (s : List Bool), (loopTM B).run K
        (homeAt (Sum.inl B.start) (List.replicate m false)) = homeAt (Sum.inr 4) s)
    ↔ (∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
        incN k (List.replicate m false) = some s ∧
        B.run t (homeAt B.start s) = homeAt B.reject s) := by
  constructor
  · -- 正：反向定理
    rintro ⟨K, s, hK⟩
    obtain ⟨k, t, hk, hinc, hbody⟩ := loop_accepts_only_on_reject B h.blank h.ne'
      h.start_acc h.start_rej m (InnerOK.cleanHalts h) hK
    exact ⟨k, t, s, hk, hinc, hbody⟩
  · -- 反：走到那一轮，交接即接受
    rintro ⟨k₀, t, s, hk₀, hinc, hbody⟩
    have hlen : s.length = m := by
      have := incN_length k₀ (List.replicate m false) s hinc
      simpa using this
    obtain ⟨t', ht', hrej, hsafe⟩ := clean_reject_of_run_reject h hlen hbody
    obtain ⟨K, s', -, hK⟩ := loop_some_reject_accepts B h hinc ht' hrej hsafe
    exact ⟨K, s', hK⟩

/-! ## 11. 多项式时间界包装（给 T9） -/

/-- **试完 ⇒ 拒绝（多项式形）**：内层机每候选 ≤ `b` 步、且 `b + 2m + 7 ≤ C·m^D`，
则走完 `2^m` 个候选只需 ≤ `2^m · (C·m^D)` 步。 -/
theorem loop_none_poly (B : TM Qb (Option Bool)) (hblank : B.blank = none) (b m C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩ ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  obtain ⟨K, hK, hrun, hsafe⟩ := loop_none B hblank b m hacc
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlin : b + 1 + (m + 1) ≤ b + 2 * m + 7 := by omega
  have hexp : 2 ^ m * (b + 2 * m + 7)
      = (2 ^ m - 1) * (b + 2 * m + 7) + (b + 2 * m + 7) := by
    have := Nat.sub_add_cancel hpos
    calc 2 ^ m * (b + 2 * m + 7)
        = ((2 ^ m - 1) + 1) * (b + 2 * m + 7) := by rw [Nat.sub_add_cancel hpos]
      _ = (2 ^ m - 1) * (b + 2 * m + 7) + 1 * (b + 2 * m + 7) := by ring
      _ = (2 ^ m - 1) * (b + 2 * m + 7) + (b + 2 * m + 7) := by ring
  have hmono : 2 ^ m * (b + 2 * m + 7) ≤ 2 ^ m * (C * m ^ D) := by
    exact Nat.mul_le_mul_left _ hb
  refine ⟨K, ?_, hrun, hsafe⟩
  omega

/-- **找到即接受（多项式形）**：第 `k₀` 个候选被拒（`k₀ < 2^m`），则 ≤ `2^m · (C·m^D)` 步内接受。 -/
theorem loop_found_poly (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (b m C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = homeAt (Sum.inr 4) s₀ ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  obtain ⟨K, hK, hrun, hsafe'⟩ := loop_found B hblank hne b m hacc hs₀ ht hbody hsafe
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlin : b + 1 ≤ b + 2 * m + 7 := by omega
  refine ⟨K, ?_, hrun, hsafe'⟩
  have h1 : k₀ * (b + 2 * m + 7) + (b + 2 * m + 7) = (k₀ + 1) * (b + 2 * m + 7) := by ring
  have h2 : k₀ + 1 ≤ 2 ^ m := by omega
  have h3 : (k₀ + 1) * (b + 2 * m + 7) ≤ 2 ^ m * (b + 2 * m + 7) :=
    Nat.mul_le_mul_right _ h2
  have h4 : 2 ^ m * (b + 2 * m + 7) ≤ 2 ^ m * (C * m ^ D) :=
    Nat.mul_le_mul_left _ hb
  omega

/-! ## 12. 输入编码 `m + 表 + 候选`：编码/解码往返，与 `TM.init` 对齐 -/

/-- `m` 的一元编码 + 终止符 `false`。 -/
def encM (m : ℕ) : List Bool := List.replicate m true ++ [false]

/-- 输入编码：`m` 的一元段，然后表，然后候选区。 -/
def encInput (m : ℕ) (tab y : List Bool) : List Bool := encM m ++ tab ++ y

/-- 读一元段：读 `k` 个 `true` 后遇 `false`，返回 `(k, 剩下)`。 -/
def decM : ℕ → List Bool → Option (ℕ × List Bool)
  | k, [] => none
  | k, b :: bs => if b then decM (k + 1) bs else some (k, bs)

theorem decM_encM : ∀ (k m : ℕ) (rest : List Bool),
    decM k (List.replicate m true ++ false :: rest) = some (k + m, rest)
  | k, 0, rest => by simp [decM]
  | k, m + 1, rest => by
    rw [List.replicate_succ, List.cons_append]
    simp only [decM, if_true]
    rw [decM_encM (k + 1) m rest]
    rw [show k + 1 + m = k + (m + 1) by omega]

/-- 解码输入串：先读一元段得 `m`，再把剩下的尾部按「最后 `m` 位是候选」切开。 -/
def decInput (x : List Bool) : Option (ℕ × List Bool × List Bool) :=
  match decM 0 x with
  | none => none
  | some (m, rest) =>
    if m ≤ rest.length then
      some (m, rest.take (rest.length - m), rest.drop (rest.length - m))
    else none

/-- 一元段开头的串：解出来是 `m` + 尾部切两半。 -/
theorem decInput_unary (m : ℕ) (rest : List Bool) (hle : m ≤ rest.length) :
    decInput (List.replicate m true ++ false :: rest)
      = some (m, rest.take (rest.length - m), rest.drop (rest.length - m)) := by
  simp only [decInput, decM_encM, Nat.zero_add, if_pos hle]

/-- 编码 → 解码 往返（候选区长度 `m` 时）。 -/
theorem decInput_encInput (m : ℕ) (tab y : List Bool) (hy : y.length = m) :
    decInput (encInput m tab y) = some (m, tab, y) := by
  have hu : encInput m tab y = List.replicate m true ++ false :: (tab ++ y) := by
    simp [encInput, encM]
  rw [hu, decInput_unary m (tab ++ y) (by simp [List.length_append, hy])]
  have hlen : (tab ++ y).length - m = tab.length := by
    simp [List.length_append, hy]
  rw [hlen]
  simp

/-- 编码长度（线性，T9 的步数账要用）。 -/
theorem encInput_length (m : ℕ) (tab y : List Bool) :
    (encInput m tab y).length = m + 1 + tab.length + y.length := by
  simp [encInput, encM, List.length_append]
  omega

/-- 编码是单射（同一 `m` 下）。 -/
theorem encInput_inj {m m' : ℕ} {tab tab' y y' : List Bool}
    (hy : y.length = m) (hy' : y'.length = m')
    (h : encInput m tab y = encInput m' tab' y') : m = m' ∧ tab = tab' ∧ y = y' := by
  have hc : some (m, tab, y) = some (m', tab', y') := by
    rw [← decInput_encInput m tab y hy, h, decInput_encInput m' tab' y' hy']
  have := Option.some.inj hc
  injection this with h1 h2
  injection h2 with h3 h4
  exact ⟨h1, h3, h4⟩

/-! ## 与 `TM.init` 对齐 -/

/-- 带子内容（左文反序 + 头 + 右文）。 -/
def tapeContent {Q Γ : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- `init` 的带子内容就是输入串（`inp` 逐字映射）。 -/
theorem tapeContent_init_cons {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (b : Bool) (bs : List Bool) :
    tapeContent (M.init (b :: bs)) = (b :: bs).map M.inp := by
  simp [tapeContent, TM.init]

/-- 本机（`inp = some`）的初始带子内容就是 `pack x`。 -/
theorem tapeContent_init_loop (B : TM Qb (Option Bool)) (b : Bool) (bs : List Bool) :
    tapeContent ((loopTM B).init (b :: bs)) = pack (b :: bs) := by
  rw [show pack (b :: bs) = (b :: bs).map some from rfl]
  exact tapeContent_init_cons (loopTM B) b bs

/-- 「在家」格局读出来的正是候选位串（前面多一格空白）。 -/
theorem homeAt_read (q : Qb) (b : Bool) (rest : List Bool) :
    tapeContent (homeAt (Sum.inl q : Qb ⊕ Fin 6) (b :: rest)) = none :: pack (b :: rest) := by
  simp [tapeContent, homeAt, homeT]

/-- `TM.init` 的左文恒为空。 -/
theorem init_left_nil (B : TM Qb (Option Bool)) (x : List Bool) :
    ((loopTM B).init x).left = [] := by cases x <;> rfl

/-- 「在家」格局的左文恒为 `[none]`（头左边紧挨一格空白）。 -/
theorem homeAt_left (q : Qb) (bs : List Bool) :
    (homeAt (Sum.inl q : Qb ⊕ Fin 6) bs).left = [none] := by
  cases bs <;> rfl

/-- **硬事实：`TM.init` 永远到不了「在家」形状**（差那一格空白）。
所以输入串落成「在家」形状必须靠一段前置机（`NOTES_T7_loop.md` 里的 `initWork`）。 -/
theorem init_ne_home (B : TM Qb (Option Bool)) (x : List Bool) (bs : List Bool) :
    (loopTM B).init x ≠ homeAt (Sum.inl B.start : Qb ⊕ Fin 6) bs := by
  intro h
  have hl := congrArg Cfg.left h
  rw [init_left_nil, homeAt_left] at hl
  exact (by simp : ([] : List (Option Bool)) ≠ [none]) hl


/-! ## 13. 前置机 `initWorkTM`：把 `TM.init` 的出口形状搬到「在家」形状

`init_ne_home` 说 `TM.init x` 的左文恒为 `[]`、「在家」形状的左文恒为 `[none]`，两者永不相等。
所以「输入落成在家形状」必须另做一台前置机。这里正面接：`TM.init` 出来的格局只差
**两步头动**（先左挪一格造出那格空白，再右挪回来），两步之后**逐字**等于 `homeAt`。

前置机的状态码（与 `loopTM` 共用同一个状态空间 `Qb ⊕ Fin 6`）：

| 状态 | 含义 |
|---|---|
| `inr 5` | 起步：往左挪一格（造出 `[none]` 那格空白）|
| `inr 1` | 往右挪回，并把控制交给 `Sum.inl B.start`（= `accept`）|

`accept := Sum.inl B.start` 是**故意**的：`TM.seq` 一进 `M.accept` 就把带子交给 `N.start`，
而 `loopTM B` 的 `start` 逐字就是 `Sum.inl B.start` —— 于是 `initWorkTM B ▸ loopTM B` 直接接得上。
-/

/-- 前置机：`TM.init` 形状 → 「在家」形状（两步）。 -/
def initWorkTM (B : TM Qb (Option Bool)) : TM (Qb ⊕ Fin 6) (Option Bool) where
  start := Sum.inr 5
  accept := Sum.inl B.start
  reject := Sum.inr 2
  blank := none
  inp := some
  δ := fun q g =>
    match q with
    | Sum.inl _ => (q, g, Dir.stay)
    | Sum.inr qc =>
        if qc = 5 then (Sum.inr 1, g, Dir.left)
        else if qc = 1 then (Sum.inl B.start, g, Dir.right)
        else (Sum.inr qc, g, Dir.stay)

theorem initWorkTM_blank (B : TM Qb (Option Bool)) : (initWorkTM B).blank = none := rfl

theorem initWorkTM_accept (B : TM Qb (Option Bool)) :
    (initWorkTM B).accept = (Sum.inl B.start : Qb ⊕ Fin 6) := rfl

/-- 第一步（往左挪一格）。 -/
theorem initWorkTM_step_L (B : TM Qb (Option Bool)) (l : List (Option Bool))
    (a : Option Bool) (r : List (Option Bool)) :
    (initWorkTM B).step ⟨Sum.inr 5, l, a, r⟩ =
      (initWorkTM B).move (Sum.inr 1) l a r Dir.left := by
  simp [TM.step, TM.halted, initWorkTM]

/-- 第二步（往右挪回，交棒给 `Sum.inl B.start`）。 -/
theorem initWorkTM_step_R (B : TM Qb (Option Bool)) (l : List (Option Bool))
    (a : Option Bool) (r : List (Option Bool)) :
    (initWorkTM B).step ⟨Sum.inr 1, l, a, r⟩ =
      (initWorkTM B).move (Sum.inl B.start) l a r Dir.right := by
  simp [TM.step, TM.halted, initWorkTM]

/-- **前置机主定理（run 形状）**：从 `TM.init x` 出发两步，正好落在「在家」形状 ——
头在最低位、左边一格空白、状态是内层机起点。正面接，不绕 `init_ne_home`。 -/
theorem initWorkTM_run (B : TM Qb (Option Bool)) (x : List Bool) :
    (initWorkTM B).run 2 ((initWorkTM B).init x) = homeAt (Sum.inl B.start) x := by
  cases x with
  | nil => simp [initWorkTM, TM.init, TM.run, TM.step, TM.halted, TM.move, homeAt, homeT]
  | cons b bs =>
    simp [initWorkTM, TM.init, TM.run, TM.step, TM.halted, TM.move, homeAt, homeT]
    rfl

/-- 第一步之后的形状（非空输入）：头落在那格新造出来的空白上，原输入整条在右边。 -/
theorem initWorkTM_run_one_cons (B : TM Qb (Option Bool)) (b : Bool) (bs : List Bool) :
    (initWorkTM B).run 1 ((initWorkTM B).init (b :: bs)) =
      (⟨Sum.inr 1, [], none, some b :: pack bs⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
  simp [initWorkTM, TM.init, TM.run, TM.step, TM.halted, TM.move]
  rfl

/-- 第一步之后的形状（空输入）。 -/
theorem initWorkTM_run_one_nil (B : TM Qb (Option Bool)) :
    (initWorkTM B).run 1 ((initWorkTM B).init []) =
      (⟨Sum.inr 1, [], none, [none]⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
  simp [initWorkTM, TM.init, TM.run, TM.step, TM.halted, TM.move]

/-- **安全半句一**：两步之内（严格两步之前）都没进本机自己的接受/拒绝态。 -/
theorem initWorkTM_nonhalt (B : TM Qb (Option Bool)) (x : List Bool) :
    ∀ i < 2, ((initWorkTM B).run i ((initWorkTM B).init x)).state ≠ (initWorkTM B).accept ∧
      ((initWorkTM B).run i ((initWorkTM B).init x)).state ≠ (initWorkTM B).reject := by
  intro i hi
  cases x with
  | nil =>
    interval_cases i <;>
      simp [initWorkTM, TM.init, TM.run, TM.step, TM.halted, TM.move]
  | cons b bs =>
    interval_cases i <;>
      simp [initWorkTM, TM.init, TM.run, TM.step, TM.halted, TM.move]

/-- **安全半句二**：终点格局不是 `loopTM` 的两个停机态（所以 `loopTM` 接手后真会动起来）。 -/
theorem initWorkTM_endpoint_ne_halt (B : TM Qb (Option Bool)) (x : List Bool) :
    ((initWorkTM B).run 2 ((initWorkTM B).init x)).state ≠ (Sum.inr 4 : Qb ⊕ Fin 6) ∧
      ((initWorkTM B).run 2 ((initWorkTM B).init x)).state ≠ (Sum.inr 2 : Qb ⊕ Fin 6) := by
  rw [initWorkTM_run]
  cases x <;> simp [homeAt, homeT]

/-- `TM.init` 的状态就是起点（不必展开 `init` 的那个 `match`）。 -/
theorem init_state {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) :
    (M.init x).state = M.start := by
  cases x <;> rfl

/-- 格局的「四元组还原」：`(left, head, right)` 拼回去就是原格局。 -/
theorem homeAt_eta {Q : Type} (q : Q) (bs : List Bool) :
    (⟨q, (homeAt q bs).left, (homeAt q bs).head, (homeAt q bs).right⟩ :
      Cfg Q (Option Bool)) = homeAt q bs := by
  cases bs <;> rfl

/-- `loopTM` 起点 + 「在家」带子 = 「在家」格局（`start` 与 `Sum.inl B.start` 逐字同）。 -/
theorem loop_home_eta (B : TM Qb (Option Bool)) (m : ℕ) :
    (⟨(loopTM B).start,
      (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).left,
      (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).head,
      (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).right⟩ :
        Cfg (Qb ⊕ Fin 6) (Option Bool))
      = homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false) :=
  homeAt_eta _ _

/-- 把 `N` 那半边的格局包进 `Q₁ ⊕ Q₂` 的右半边（`TM.seq` 的接棒形状）。 -/
def seqWrap {Q₁ Q₂ Γ : Type} (c : Cfg Q₂ Γ) : Cfg (Q₁ ⊕ Q₂) Γ :=
  ⟨Sum.inr c.state, c.left, c.head, c.right⟩

/-- **接上 `loopTM`（整条链路的步数账）**：前置机 `2` 步接受 → `TM.seq` 交接 `1` 步 →
`loopTM` 跑 `K` 步，总共 `2 + 1 + K` 步，落到 `loopTM` 的格局（用 `seqWrap` 抬高一层）。 -/
theorem initWork_seq_loop (B : TM Qb (Option Bool)) (m K : ℕ) (s : List Bool)
    (hK : (loopTM B).run K (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false))
      = homeAt (Sum.inr 4 : Qb ⊕ Fin 6) s)
    (hsafe : ∀ i < K, ¬(loopTM B).halted
      ((loopTM B).run i (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)))) :
    ((initWorkTM B).seq (loopTM B)).run (2 + 1 + K)
        (((initWorkTM B).seq (loopTM B)).init (List.replicate m false)) =
      seqWrap (homeAt (Sum.inr 4 : Qb ⊕ Fin 6) s) := by
  have hbl : (initWorkTM B).blank = (loopTM B).blank := by
    rw [initWorkTM_blank, loopTM_blank]
  have hacc : (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).state
      = (initWorkTM B).accept := by
    rw [initWorkTM_accept]
    exact homeAt_state_self _ _
  have hN : ∀ i < K, ((loopTM B).run i ⟨(loopTM B).start,
      (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).left,
      (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).head,
      (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).right⟩).state
        ≠ (loopTM B).accept ∧
      ((loopTM B).run i ⟨(loopTM B).start,
      (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).left,
      (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).head,
      (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)).right⟩).state
        ≠ (loopTM B).reject := by
    intro i hi
    rw [loop_home_eta]
    have hh := hsafe i hi
    exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
  have hmain := TM.seq_run_accept_from' (initWorkTM B) (loopTM B) hbl
    ((initWorkTM B).init (List.replicate m false))
    (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false))
    (initWorkTM_run B _) (initWorkTM_nonhalt B _) hacc K hN
  rw [TM.seq_init]
  rw [show ((initWorkTM B).init (List.replicate m false)).state = (initWorkTM B).start from
    init_state _ _] at hmain
  rw [hmain]
  rw [loop_home_eta]
  rw [hK]
  rfl

/-! ## 14. 公理审计 -/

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
#print axioms loop_decides
#print axioms loop_some_reject_accepts
#print axioms loop_none_poly
#print axioms loop_found_poly
#print axioms decInput_encInput
#print axioms encInput_inj
#print axioms initWorkTM
#print axioms initWorkTM_run
#print axioms initWorkTM_nonhalt
#print axioms initWorkTM_endpoint_ne_halt
#print axioms initWork_seq_loop

end EnumLoop
end PvsNP
