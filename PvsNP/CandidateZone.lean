import PvsNP.ShiftOne

/-!
# T11 · 候选区生产：`0^(q.eval n)` 是**二进制计数器**，不是 2^m 的空白区

## 判断（先说结论）

`EnumLoop.loopTM` 要的候选区是「`m` 个格子的字 `0^m`」（`homeAt (Sum.inl B.start) (0^m)`），
枚举的 `2^m` 个候选由 `Count` 那套**二进制自增**在 `m` 格上跑出来（`step_false` /
`step_carry` / `step_overflow`，`loop_decides` 用的正是 `incN k (replicate m false)`）。
所以候选区**不是**一块 `2^m` 长的空白：带上的脚印只有 `m = q.eval n` 格，
指数只活在计数器的**取值范围**里，从不落到带上。物化 `2^m` 格空白是错读。

于是「生产候选区」= 把 `n` 格的输入 `1^n` 变成 `m = q.eval n` 格的 `0^m`（并把左边
`[none]` 摆好 = 正是 `homeAt`）。本文交出的最小可行规格：

* 每轮把候选区**加宽 2 格**（抹 `1`→`0` 顺手把尾格填上，再补一格），一轮 `2k+4` 步，
  `k` = 当前宽度；
* `j` 轮之后宽度 `k + 2j`，步数 `2jk + 2j² + 2j`（对 `k` 线性、对轮数平方 —— 多项式）；
* 机器是**一族**（轮数 `j` 进状态 `g j`），所以「宽度停在恰好 `m`」需要一个
  **长度控制器**（知道 `q.eval n`）；这一件不在本文，见 `NOTES_T11_ZONE.md`。

## 机器（两相位，一轮 = 标记 + 补两格 + 回程改回 `false`）

一格内容 `some b`；`none` 是空白。

* **标记相位** `g j` / `m j`（右行）：把经过的每个内容格写成 `some true`（记号），
  走到第一个空白就写 `some false` 并继续右行一格（`m j → w j`），`w j` 再写一个
  `some false` 并向左 —— 于是候选区 **净加 2 格**，且新格是 `false`。
* **回程相位** `b j`（左行）：沿途一律写 `some false`（把记号洗掉），碰到第一个空白
  （位置 `-1`，**唯一**的空白，因为右端那格已被填）就右移一格：左文正好 `[none]`、
  头在位置 0 —— 即 `homeAt (nx q j)`，`nx q 0 = Sum.inl q`（进家、可按受），
  `nx q (k+1) = Sum.inr (g (k+1))`（下一轮）。
* `Sum.inr WS.rej` 只占位（`reject`）。

## 交付

| 定理 | 内容 | 步数 |
|---|---|---|
| `fwd_run` | 标记相位：`⟨g (j+1), P, some b, pack cs⟩` → `⟨m (j+1), true^(|cs|+1) ++ P, none, []⟩` | `\|cs\|+1` |
| `bwd_run` | 回程：`⟨b (j+1), true^k ++ P₀, some _, r⟩` → `⟨nx q j, [none], some false, false^k ++ r⟩` | `k+2` |
| **`round_run`** | 一轮：`⟨g (j+1), P₀, some b, pack cs⟩` → `homeAt (nx q j) (0^(\|cs\|+3))` | `2\|cs\|+6` |
| **`all_run`** | `j` 轮：宽度 `\|cs\|+1` → `\|cs\|+1+2j`，落 `homeAt (Sum.inl q)` | `2j(\|cs\|+1) + 2j² + 2j` |
| **`zone_run`** | **`init (1^n)` → `homeAt (Sum.inl q) (0^(n+2(t+1)))`**（`t+1` 轮） | `2n + 2tn + 2t² + 6t + 4` |
| `zone_enough` | 宽度对齐：`q.eval n = n + 2(t+1)` 时直接是枚举起点（接 `loop_decides`） | — |

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（§6 逐条）。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace CandZone

open TM

/-! ## 1. 状态与转移表 -/

/-- 工作状态（`Q` 之外那一半）：`g j` = 还有 `j` 轮要跑、开标记相位；
`m j` = 标记相位进行中；`w j` = 写第二格；`b j` = 回程洗记号。 -/
inductive WS where
  | g (j : ℕ)
  | m (j : ℕ)
  | w (j : ℕ)
  | b (j : ℕ)
  | rej
  deriving DecidableEq

variable {Q : Type} [DecidableEq Q]

/-- 一轮跑完进哪个态：还有轮数就回 `g j`，没有了就进家（`Sum.inl q`，可按受）。 -/
def nx (q : Q) (j : ℕ) : Q ⊕ WS :=
  match j with
  | 0 => Sum.inl q
  | k + 1 => Sum.inr (.g (k + 1))

/-- 转移表。 -/
def zδ (q : Q) : Q ⊕ WS → Option Bool → (Q ⊕ WS) × Option Bool × Dir
  | Sum.inr (.g (j + 1)), some _ => (Sum.inr (.m (j + 1)), some true, Dir.right)
  | Sum.inr (.m (j + 1)), some _ => (Sum.inr (.m (j + 1)), some true, Dir.right)
  | Sum.inr (.m (j + 1)), none => (Sum.inr (.w (j + 1)), some false, Dir.right)
  | Sum.inr (.w (j + 1)), none => (Sum.inr (.b (j + 1)), some false, Dir.left)
  | Sum.inr (.b (j + 1)), some _ => (Sum.inr (.b (j + 1)), some false, Dir.left)
  | Sum.inr (.b 1), none => (Sum.inl q, none, Dir.right)
  | Sum.inr (.b (k + 2)), none => (Sum.inr (.g (k + 1)), none, Dir.right)
  | _, a => (Sum.inr .rej, a, Dir.stay)

/-- **候选区加宽机**：`t+1` 轮，每轮加 2 格；`start = g (t+1)`。 -/
def zoneTM (t : ℕ) (q : Q) : TM (Q ⊕ WS) (Option Bool) where
  start := Sum.inr (.g (t + 1))
  accept := Sum.inl q
  reject := Sum.inr .rej
  blank := none
  inp := some
  δ := zδ q

/-! ## 2. 单步展开 -/

theorem run_succ (t : ℕ) (q : Q) (k : ℕ) (c : Cfg (Q ⊕ WS) (Option Bool)) :
    (zoneTM t q).run (k + 1) c = (zoneTM t q).run k ((zoneTM t q).step c) := rfl

theorem run_one (t : ℕ) (q : Q) (c : Cfg (Q ⊕ WS) (Option Bool)) :
    (zoneTM t q).run 1 c = (zoneTM t q).step c := rfl

theorem g_step_cons (t : ℕ) (q : Q) (j : ℕ) (P R : List (Option Bool)) (b b1 : Bool) :
    (zoneTM t q).step ⟨Sum.inr (.g (j + 1)), P, some b, some b1 :: R⟩
      = ⟨Sum.inr (.m (j + 1)), some true :: P, some b1, R⟩ := by
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

theorem g_step_nil (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (b : Bool) :
    (zoneTM t q).step ⟨Sum.inr (.g (j + 1)), P, some b, []⟩
      = ⟨Sum.inr (.m (j + 1)), some true :: P, none, []⟩ := by
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

theorem m_step_cons (t : ℕ) (q : Q) (j : ℕ) (P R : List (Option Bool)) (b b1 : Bool) :
    (zoneTM t q).step ⟨Sum.inr (.m (j + 1)), P, some b, some b1 :: R⟩
      = ⟨Sum.inr (.m (j + 1)), some true :: P, some b1, R⟩ := by
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

theorem m_step_nil (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (b : Bool) :
    (zoneTM t q).step ⟨Sum.inr (.m (j + 1)), P, some b, []⟩
      = ⟨Sum.inr (.m (j + 1)), some true :: P, none, []⟩ := by
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

/-- 标记相位碰到空白：写 `false`（把空白填成候选的一格）、右行，进 `w`。 -/
theorem m_blank_step (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) :
    (zoneTM t q).step ⟨Sum.inr (.m (j + 1)), P, none, []⟩
      = ⟨Sum.inr (.w (j + 1)), some false :: P, none, []⟩ := by
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

/-- `w`：再补一格 `false`，左行进回程相位。 -/
theorem w_step (t : ℕ) (q : Q) (j : ℕ) (p : Option Bool) (P : List (Option Bool)) :
    (zoneTM t q).step ⟨Sum.inr (.w (j + 1)), p :: P, none, []⟩
      = ⟨Sum.inr (.b (j + 1)), P, p, some false :: []⟩ := by
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

/-- 回程一格（左文非空）：写 `false`、左行。 -/
theorem b_step_cons (t : ℕ) (q : Q) (j : ℕ) (p : Option Bool) (P : List (Option Bool))
    (a : Bool) (r : List (Option Bool)) :
    (zoneTM t q).step ⟨Sum.inr (.b (j + 1)), p :: P, some a, r⟩
      = ⟨Sum.inr (.b (j + 1)), P, p, some false :: r⟩ := by
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

/-- 回程左文空（底是 `[]`）：左行一格外加一个 `none` 作头。 -/
theorem b_step_empty (t : ℕ) (q : Q) (j : ℕ) (a : Bool) (r : List (Option Bool)) :
    (zoneTM t q).step ⟨Sum.inr (.b (j + 1)), [], some a, r⟩
      = ⟨Sum.inr (.b (j + 1)), [], none, some false :: r⟩ := by
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

/-- 回程左文只有底那格 `[none]`。 -/
theorem b_step_none (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (a : Bool)
    (r : List (Option Bool)) :
    (zoneTM t q).step ⟨Sum.inr (.b (j + 1)), none :: P, some a, r⟩
      = ⟨Sum.inr (.b (j + 1)), P, none, some false :: r⟩ := by
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

/-- 回程碰到空白（位置 `-1`，唯一那格空白）：右移进 `nx`，左文恰好 `[none]`。 -/
theorem b_end_step (t : ℕ) (q : Q) (j : ℕ) (h : Option Bool) (r : List (Option Bool)) :
    (zoneTM t q).step ⟨Sum.inr (.b (j + 1)), [], none, h :: r⟩
      = ⟨nx q j, [none], h, r⟩ := by
  cases j with
  | zero => simp [TM.step, TM.halted, zoneTM, zδ, nx, TM.move]
  | succ k => simp [TM.step, TM.halted, zoneTM, zδ, nx, TM.move]

/-! ## 3. 标记相位：`|cs|+1` 步把 `some b :: cs` 全区写成 `true` -/

/-- 一串相同符号与「同符号打头」的列表交换：`a^k ++ (a :: P) = a :: (a^k ++ P)`。 -/
theorem rep_cons_swap (k : ℕ) (a : Option Bool) (P : List (Option Bool)) :
    List.replicate k a ++ a :: P = a :: (List.replicate k a ++ P) := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, List.cons_append, ih]

theorem m_run (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (b : Bool) (cs : List Bool) :
    (zoneTM t q).run (cs.length + 1)
        ⟨Sum.inr (.m (j + 1)), P, some b, PvsNP.Count.pack cs⟩
      = ⟨Sum.inr (.m (j + 1)),
          List.replicate (cs.length + 1) (some true) ++ P, none, []⟩ := by
  induction cs generalizing P b with
  | nil =>
    rw [show ([].length + 1 : ℕ) = 1 from rfl, run_one]
    simp [PvsNP.Count.pack_nil, m_step_nil]
  | cons c cs ih =>
    rw [show ((c :: cs).length + 1 : ℕ) = (cs.length + 1) + 1 from by
          simp only [List.length_cons],
        run_succ, PvsNP.Count.pack_cons, m_step_cons]
    rw [ih (P := some true :: P) (b := c)]
    rw [rep_cons_swap]
    simp only [List.replicate_succ, List.cons_append]

theorem fwd_run (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (b : Bool)
    (cs : List Bool) :
    (zoneTM t q).run (cs.length + 1)
        ⟨Sum.inr (.g (j + 1)), P, some b, PvsNP.Count.pack cs⟩
      = ⟨Sum.inr (.m (j + 1)),
          List.replicate (cs.length + 1) (some true) ++ P, none, []⟩ := by
  cases cs with
  | nil =>
    rw [show ([].length + 1 : ℕ) = 1 from rfl, run_one]
    simp [PvsNP.Count.pack_nil, g_step_nil]
  | cons c cs =>
    rw [show ((c :: cs).length + 1 : ℕ) = (cs.length + 1) + 1 from by
          simp only [List.length_cons],
        run_succ, PvsNP.Count.pack_cons, g_step_cons, m_run t q j (P := some true :: P) (b := c) cs]
    rw [rep_cons_swap]
    simp only [List.replicate_succ, List.cons_append]

/-! ## 4. 回程相位：洗掉记号并落在 `homeAt` -/

/-- **回程**：`true^k ++ P₀` 的记号（头是 `m` 写下的那格 `false` 或任一记号格）一路
写 `false` 左行；末尾在 `-1` 那格空白右移进 `nx q j`。要求 `P₀` 是底（`[]` 或 `[none]`）。 -/
theorem bwd_run (t : ℕ) (q : Q) (j k : ℕ) (a : Bool) (P₀ : List (Option Bool))
    (hP₀ : P₀ = [] ∨ P₀ = [none]) (r : List (Option Bool)) :
    (zoneTM t q).run (k + 2)
        ⟨Sum.inr (.b (j + 1)), List.replicate k (some true) ++ P₀, some a, r⟩
      = ⟨nx q j, [none], some false,
          List.replicate k (some false) ++ r⟩ := by
  induction k generalizing r a with
  | zero =>
    rcases hP₀ with h | h
    · subst h
      rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, TM.run_add]
      simp only [run_one, b_step_empty, b_end_step, List.replicate_zero, List.nil_append]
    · subst h
      rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, TM.run_add]
      simp only [run_one, b_step_none, b_end_step, List.replicate_zero, List.nil_append]
  | succ k ih =>
    rw [show (k + 1 + 2 : ℕ) = 1 + (k + 2) from by omega, TM.run_add, run_one,
      List.replicate_succ, List.cons_append, b_step_cons]
    rw [ih (r := some false :: r) (a := true)]
    rw [rep_cons_swap]
    simp only [List.replicate_succ, List.cons_append]

/-! ## 5. 一轮、若干轮、从裸输入起步 -/

/-- **一轮**：候选区内容 `some b :: cs`（`1` 或 `0` 都行，记号相位会先全写 `true`）→
宽度 `|cs|+1+2` 的全 `0` 区，落 `homeAt (nx q j)`。`P₀` 是带的左底（`[]` 或 `[none]`）。 -/
theorem round_run (t j : ℕ) (q : Q) (b : Bool) (cs : List Bool)
    (P₀ : List (Option Bool)) (hP₀ : P₀ = [] ∨ P₀ = [none]) :
    (zoneTM t q).run (2 * cs.length + 6)
        ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩
      = EnumLoop.homeAt (nx q j) (List.replicate (cs.length + 3) false) := by
  rw [show 2 * cs.length + 6 = (cs.length + 1) + (1 + (1 + (cs.length + 3))) from by omega,
    TM.run_add, TM.run_add, TM.run_add]
  rw [fwd_run]
  simp only [run_one, m_blank_step, w_step]
  rw [bwd_run (t := t) (q := q) (j := j) (k := cs.length + 1) (a := false) (P₀ := P₀) hP₀
        (r := [some false])]
  simp [EnumLoop.homeAt, EnumLoop.homeT, PvsNP.Count.pack_replicate, List.replicate_succ,
    List.cons_append, PvsNP.replicate_append_cons]

/-- **`j` 轮**（`j ≥ 1`）：宽度 `|cs|+1` → `|cs|+1+2j`，全 `0`，落 `homeAt (Sum.inl q)`。 -/
theorem all_run (t : ℕ) (j : ℕ) (hj : 1 ≤ j) (q : Q) (b : Bool) (cs : List Bool)
    (P₀ : List (Option Bool)) (hP₀ : P₀ = [] ∨ P₀ = [none]) :
    (zoneTM t q).run (2 * j * (cs.length + 1) + 2 * j * j + 2 * j)
        ⟨Sum.inr (.g j), P₀, some b, PvsNP.Count.pack cs⟩
      = EnumLoop.homeAt (Sum.inl q) (List.replicate (cs.length + 1 + 2 * j) false) := by
  cases j with
  | zero => omega
  | succ k =>
    induction k generalizing b cs P₀ with
    | zero =>
      have hmain := round_run t 0 q b cs P₀ hP₀
      have hc : 2 * (0 + 1) * (cs.length + 1) + 2 * (0 + 1) * (0 + 1) + 2 * (0 + 1)
          = 2 * cs.length + 6 := by omega
      rw [hc]
      simpa [nx] using hmain
    | succ m ih =>
      have harith : 2 * (m + 2) * (cs.length + 1) + 2 * (m + 2) * (m + 2) + 2 * (m + 2)
          = (2 * cs.length + 6) + (2 * (m + 1) * (cs.length + 2 + 1)
              + 2 * (m + 1) * (m + 1) + 2 * (m + 1)) := by nlinarith
      rw [harith, TM.run_add, round_run t (m + 1) q b cs P₀ hP₀]
      rw [show List.replicate (cs.length + 3) false
            = false :: List.replicate (cs.length + 2) false from by
          rw [show cs.length + 3 = (cs.length + 2) + 1 from by omega,
            List.replicate_succ]]
      rw [EnumLoop.homeAt_cons]
      rw [show nx q (m + 1) = Sum.inr (.g (m + 1)) from rfl]
      have hstep := ih (b := false) (cs := List.replicate (cs.length + 2) false)
        (P₀ := [none]) (Or.inr rfl) (by omega)
      rw [List.length_replicate] at hstep
      rw [hstep]
      rw [show cs.length + 2 + 1 + 2 * (m + 1) = cs.length + 1 + 2 * (m + 2) from by omega]

/-- **候选区生产**：从裸 `init (1^n)`（`n ≥ 1`）跑 `t+1` 轮，宽度 `n → n+2(t+1)`，
落 `homeAt (Sum.inl q)` —— 正是 `EnumLoop.loop_decides` 的起跑形（只差宽度对齐）。 -/
theorem zone_run (t n : ℕ) (q : Q) (hn : 1 ≤ n) :
    (zoneTM t q).run (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)
        ((zoneTM t q).init (List.replicate n true))
      = EnumLoop.homeAt (Sum.inl q) (List.replicate (n + 2 * (t + 1)) false) := by
  cases n with
  | zero => omega
  | succ k =>
    have hinit : (zoneTM t q).init (List.replicate (k + 1) true)
        = ⟨Sum.inr (.g (t + 1)), [], some true, PvsNP.Count.pack (List.replicate k true)⟩ := by
      simp [TM.init, zoneTM, PvsNP.Count.pack, List.replicate_succ]
    rw [hinit]
    have h := all_run t (t + 1) (by omega) q true (List.replicate k true) [] (Or.inl rfl)
    rw [List.length_replicate] at h
    have hc : 2 * (k + 1) + 2 * t * (k + 1) + 2 * t * t + 6 * t + 4
        = 2 * (t + 1) * (k + 1) + 2 * (t + 1) * (t + 1) + 2 * (t + 1) := by nlinarith
    rw [hc]
    exact h

/-- **接上枚举**：宽度对上 `q.eval n`（`q.eval n = n + 2(t+1)`）时，落点就是枚举起点
`homeAt (Sum.inl B.start) (0^(q.eval n))` —— `EnumLoop.loop_decides` 可原样接。 -/
theorem zone_enough {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (q : Polynomial ℕ) (t n : ℕ) (hn : 1 ≤ n) (h : q.eval n = n + 2 * (t + 1)) :
    (zoneTM t B.start).run (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)
        ((zoneTM t B.start).init (List.replicate n true))
      = EnumLoop.homeAt (Sum.inl B.start) (List.replicate (q.eval n) false) := by
  rw [h]
  exact zone_run t n B.start hn

/-! ## 6. 小实例硬算（`decide`）+ 公理审计 -/

/-- `n = 2`、`t = 0`：`init (1,1)` → `0^4`，`8` 步。 -/
example : ((zoneTM 0 (Q := Unit) ()).run 8 ((zoneTM 0 (Q := Unit) ()).init [true, true])
    : Cfg (Unit ⊕ WS) (Option Bool)) = EnumLoop.homeAt (Sum.inl ()) [false, false, false, false] :=
  by decide

/-- `n = 1`、`t = 1`：`init (1)` → `0^5`，`2+2+2+6+4 = 16` 步。 -/
example : ((zoneTM 1 (Q := Unit) ()).run 16 ((zoneTM 1 (Q := Unit) ()).init [true])
    : Cfg (Unit ⊕ WS) (Option Bool))
      = EnumLoop.homeAt (Sum.inl ()) [false, false, false, false, false] := by decide

end CandZone
end PvsNP

#print axioms PvsNP.CandZone.fwd_run
#print axioms PvsNP.CandZone.bwd_run
#print axioms PvsNP.CandZone.round_run
#print axioms PvsNP.CandZone.all_run
#print axioms PvsNP.CandZone.zone_run
#print axioms PvsNP.CandZone.zone_enough
