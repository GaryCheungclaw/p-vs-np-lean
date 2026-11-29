import PvsNP.ZoneControl

/-!
# T13 · `n = 0` 正式支持（`zδ2` / `zoneTM2`）+ 奇偶约束下的 `q` 实例

`ZoneControl.lean` 里 `zone_contract` 只对 `n ≥ 1` 成立：`init [] = ⟨g (t+1), [], none, []⟩`
而 `zδ` 对 `(g _, none)` 落默认分支 `1` 步 `reject`（`zone_empty_rejects`）。本文在同一状态
空间 `Q ⊕ WS` 上**加一条**转移 `(g (j+1), none) ↦ (w (j+1), some false, right)`（记作 `zδ2`），
得到 `zoneTM2`：空输入也能起跑 —— `init []` 走 4 步落到 `homeAt (nx q t) (0^2)`，再跑 `t` 轮
补到 `0^(2(t+1))`，与 `n ≥ 1` 的公式 `2n+2tn+2t²+6t+4` 在同式下统一（`n = 0` 时正好
`2t²+6t+4`）。于是 `zone_contract2`（`m = n+2(t+1)`）对**所有** `n` 成立。

第 4 节给一个具体 `q = C 3 * X`（即 `q.eval n = 3n`）：`q.eval n - n = 2n` 恒偶，`t := n-1`
满足 `m = n+2(t+1)`，把 `zone_contract2` 实例化 —— 契约确有非空满足者。

## 手法

`zδ2` 与 `zδ` 只在 `(g _, none)` 一处不同；本文所有 `n ≥ 1` 的路径上 `g` 态的头都是
`some _`（`homeAt` 形），故单步展开、`fwd`/`bwd`/`round`/`all`/`zone_run` 对 `zoneTM2`
逐条重放（名字沿用，均 `simp`/induction，与原文件一一对应）。新增仅
`g_blank_start`（那条新转移的展开）与空输入整趟 `zone_empty_run2`。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（见文末 `#print axioms`）。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace ZoneCtl2

open TM
open PvsNP.CandZone

variable {Q : Type} [DecidableEq Q]

/-! ## 0. `zδ2` / `zoneTM2`：给 `(g _, none)` 加一条转移 -/

/-- 转移表：`zδ` 再加 `(g (j+1), none) ↦ (w (j+1), some false, right)` —— 空输入（头一开始
就在空白上）也能起标记相位：先补一格 `false`，进 `w` 再补一格，正好净加 2。 -/
def zδ2 (q : Q) : Q ⊕ WS → Option Bool → (Q ⊕ WS) × Option Bool × Dir
  | Sum.inr (.g (j + 1)), none => (Sum.inr (.w (j + 1)), some false, Dir.right)
  | Sum.inr (.g (j + 1)), some _ => (Sum.inr (.m (j + 1)), some true, Dir.right)
  | Sum.inr (.m (j + 1)), some _ => (Sum.inr (.m (j + 1)), some true, Dir.right)
  | Sum.inr (.m (j + 1)), none => (Sum.inr (.w (j + 1)), some false, Dir.right)
  | Sum.inr (.w (j + 1)), none => (Sum.inr (.b (j + 1)), some false, Dir.left)
  | Sum.inr (.b (j + 1)), some _ => (Sum.inr (.b (j + 1)), some false, Dir.left)
  | Sum.inr (.b 1), none => (Sum.inl q, none, Dir.right)
  | Sum.inr (.b (k + 2)), none => (Sum.inr (.g (k + 1)), none, Dir.right)
  | _, a => (Sum.inr .rej, a, Dir.stay)

/-- 与 `zoneTM` 同形，只是转移用 `zδ2`。 -/
def zoneTM2 (t : ℕ) (q : Q) : TM (Q ⊕ WS) (Option Bool) where
  start := Sum.inr (.g (t + 1))
  accept := Sum.inl q
  reject := Sum.inr .rej
  blank := none
  inp := some
  δ := zδ2 q

/-- **空输入起跑那一步**：`g (j+1)` 遇空白 → 写 `false`、右行、进 `w (j+1)`。 -/
theorem g_blank_start (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) :
    (zoneTM2 t q).step ⟨Sum.inr (.g (j + 1)), P, none, []⟩
      = ⟨Sum.inr (.w (j + 1)), some false :: P, none, []⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

/-! ## 2. 单步展开 -/

theorem run_succ (t : ℕ) (q : Q) (k : ℕ) (c : Cfg (Q ⊕ WS) (Option Bool)) :
    (zoneTM2 t q).run (k + 1) c = (zoneTM2 t q).run k ((zoneTM2 t q).step c) := rfl

theorem run_one (t : ℕ) (q : Q) (c : Cfg (Q ⊕ WS) (Option Bool)) :
    (zoneTM2 t q).run 1 c = (zoneTM2 t q).step c := rfl

theorem g_step_cons (t : ℕ) (q : Q) (j : ℕ) (P R : List (Option Bool)) (b b1 : Bool) :
    (zoneTM2 t q).step ⟨Sum.inr (.g (j + 1)), P, some b, some b1 :: R⟩
      = ⟨Sum.inr (.m (j + 1)), some true :: P, some b1, R⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

theorem g_step_nil (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (b : Bool) :
    (zoneTM2 t q).step ⟨Sum.inr (.g (j + 1)), P, some b, []⟩
      = ⟨Sum.inr (.m (j + 1)), some true :: P, none, []⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

theorem m_step_cons (t : ℕ) (q : Q) (j : ℕ) (P R : List (Option Bool)) (b b1 : Bool) :
    (zoneTM2 t q).step ⟨Sum.inr (.m (j + 1)), P, some b, some b1 :: R⟩
      = ⟨Sum.inr (.m (j + 1)), some true :: P, some b1, R⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

theorem m_step_nil (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (b : Bool) :
    (zoneTM2 t q).step ⟨Sum.inr (.m (j + 1)), P, some b, []⟩
      = ⟨Sum.inr (.m (j + 1)), some true :: P, none, []⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

/-- 标记相位碰到空白：写 `false`（把空白填成候选的一格）、右行，进 `w`。 -/
theorem m_blank_step (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) :
    (zoneTM2 t q).step ⟨Sum.inr (.m (j + 1)), P, none, []⟩
      = ⟨Sum.inr (.w (j + 1)), some false :: P, none, []⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

/-- `w`：再补一格 `false`，左行进回程相位。 -/
theorem w_step (t : ℕ) (q : Q) (j : ℕ) (p : Option Bool) (P : List (Option Bool)) :
    (zoneTM2 t q).step ⟨Sum.inr (.w (j + 1)), p :: P, none, []⟩
      = ⟨Sum.inr (.b (j + 1)), P, p, some false :: []⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

/-- 回程一格（左文非空）：写 `false`、左行。 -/
theorem b_step_cons (t : ℕ) (q : Q) (j : ℕ) (p : Option Bool) (P : List (Option Bool))
    (a : Bool) (r : List (Option Bool)) :
    (zoneTM2 t q).step ⟨Sum.inr (.b (j + 1)), p :: P, some a, r⟩
      = ⟨Sum.inr (.b (j + 1)), P, p, some false :: r⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

/-- 回程左文空（底是 `[]`）：左行一格外加一个 `none` 作头。 -/
theorem b_step_empty (t : ℕ) (q : Q) (j : ℕ) (a : Bool) (r : List (Option Bool)) :
    (zoneTM2 t q).step ⟨Sum.inr (.b (j + 1)), [], some a, r⟩
      = ⟨Sum.inr (.b (j + 1)), [], none, some false :: r⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

/-- 回程左文只有底那格 `[none]`。 -/
theorem b_step_none (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (a : Bool)
    (r : List (Option Bool)) :
    (zoneTM2 t q).step ⟨Sum.inr (.b (j + 1)), none :: P, some a, r⟩
      = ⟨Sum.inr (.b (j + 1)), P, none, some false :: r⟩ := by
  simp [TM.step, TM.halted, zoneTM2, zδ2, TM.move]

/-- 回程碰到空白（位置 `-1`，唯一那格空白）：右移进 `nx`，左文恰好 `[none]`。 -/
theorem b_end_step (t : ℕ) (q : Q) (j : ℕ) (h : Option Bool) (r : List (Option Bool)) :
    (zoneTM2 t q).step ⟨Sum.inr (.b (j + 1)), [], none, h :: r⟩
      = ⟨nx q j, [none], h, r⟩ := by
  cases j with
  | zero => simp [TM.step, TM.halted, zoneTM2, zδ2, nx, TM.move]
  | succ k => simp [TM.step, TM.halted, zoneTM2, zδ2, nx, TM.move]

/-! ## 3. 标记相位：`|cs|+1` 步把 `some b :: cs` 全区写成 `true` -/

/-- 一串相同符号与「同符号打头」的列表交换：`a^k ++ (a :: P) = a :: (a^k ++ P)`。 -/
theorem rep_cons_swap (k : ℕ) (a : Option Bool) (P : List (Option Bool)) :
    List.replicate k a ++ a :: P = a :: (List.replicate k a ++ P) := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, List.cons_append, ih]

theorem m_run (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (b : Bool) (cs : List Bool) :
    (zoneTM2 t q).run (cs.length + 1)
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
    (zoneTM2 t q).run (cs.length + 1)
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
    (zoneTM2 t q).run (k + 2)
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
    (zoneTM2 t q).run (2 * cs.length + 6)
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
    (zoneTM2 t q).run (2 * j * (cs.length + 1) + 2 * j * j + 2 * j)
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
    (zoneTM2 t q).run (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)
        ((zoneTM2 t q).init (List.replicate n true))
      = EnumLoop.homeAt (Sum.inl q) (List.replicate (n + 2 * (t + 1)) false) := by
  cases n with
  | zero => omega
  | succ k =>
    have hinit : (zoneTM2 t q).init (List.replicate (k + 1) true)
        = ⟨Sum.inr (.g (t + 1)), [], some true, PvsNP.Count.pack (List.replicate k true)⟩ := by
      simp [TM.init, zoneTM2, PvsNP.Count.pack, List.replicate_succ]
    rw [hinit]
    have h := all_run t (t + 1) (by omega) q true (List.replicate k true) [] (Or.inl rfl)
    rw [List.length_replicate] at h
    have hc : 2 * (k + 1) + 2 * t * (k + 1) + 2 * t * t + 6 * t + 4
        = 2 * (t + 1) * (k + 1) + 2 * (t + 1) * (t + 1) + 2 * (t + 1) := by nlinarith
    rw [hc]
    exact h
/-! ## 6. `n = 0`：空输入的整趟（不再是 1 步 reject） -/

/-- `init []`：头在空白上、状态 `g (t+1)`（`zoneTM2` 与 `zoneTM` 同形）。 -/
theorem init_nil2 (t : ℕ) (q : Q) :
    (zoneTM2 t q).init [] = ⟨Sum.inr (.g (t + 1)), [], none, []⟩ := rfl

/-- **空输入起跑 4 步**：`init []` → `homeAt (nx q t) (0^2)`（补两格 `false` 就进家 /
或回 `g t` 继续）。 -/
theorem zone_empty_start (t : ℕ) (q : Q) :
    (zoneTM2 t q).run 4 ((zoneTM2 t q).init [])
      = EnumLoop.homeAt (nx q t) [false, false] := by
  rw [init_nil2, show (4 : ℕ) = 3 + 1 from rfl, run_succ,
    show (3 : ℕ) = 2 + 1 from rfl, run_succ, show (2 : ℕ) = 1 + 1 from rfl, run_succ, run_one]
  simp only [g_blank_start, w_step, b_step_empty, b_end_step, EnumLoop.homeAt, EnumLoop.homeT,
    PvsNP.Count.pack, List.map]

/-- **空输入整趟**：`init []` 跑 `2t²+6t+4` 步，落 `homeAt (Sum.inl q) (0^(2(t+1)))` ——
正是 `zone_run` 公式在 `n = 0` 处的值。 -/
theorem zone_empty_run2 (t : ℕ) (q : Q) :
    (zoneTM2 t q).run (2 * t * t + 6 * t + 4) ((zoneTM2 t q).init [])
      = EnumLoop.homeAt (Sum.inl q) (List.replicate (2 * (t + 1)) false) := by
  cases t with
  | zero =>
    have h := zone_empty_start 0 q
    simpa [nx] using h
  | succ k =>
    have harith : 2 * (k + 1) * (k + 1) + 6 * (k + 1) + 4
        = 4 + (2 * (k + 1) * ([false].length + 1) + 2 * (k + 1) * (k + 1) + 2 * (k + 1)) := by
      simp only [List.length_cons, List.length_nil]; ring
    rw [harith, TM.run_add, zone_empty_start (k + 1) q]
    rw [show nx q (k + 1) = Sum.inr (.g (k + 1)) from rfl]
    rw [show ([false, false] : List Bool) = false :: [false] from rfl, EnumLoop.homeAt_cons]
    have h := all_run (k + 1) (k + 1) (by omega) q false [false] [none] (Or.inr rfl)
    rw [List.length_cons, List.length_nil] at h
    simp only [List.length_cons, List.length_nil]
    rw [h]
    rw [show 0 + 1 + 1 + 2 * (k + 1) = 2 * (k + 1 + 1) from by omega]

/-! ## 7. 统一的 `zone_run` / 契约（含 `n = 0`） -/

/-- **所有 `n` 的候选区生产**：`init (1^n)` 跑 `2n+2tn+2t²+6t+4` 步，宽度 `n → n+2(t+1)`。 -/
theorem zone_run_all (t n : ℕ) (q : Q) :
    (zoneTM2 t q).run (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)
        ((zoneTM2 t q).init (List.replicate n true))
      = EnumLoop.homeAt (Sum.inl q) (List.replicate (n + 2 * (t + 1)) false) := by
  cases n with
  | zero => simpa using zone_empty_run2 t q
  | succ k => simpa using zone_run (t := t) (n := k + 1) q (by omega)

/-- **`zone_contract2`**：目标宽度 `m` 与轮数 `t` 由 `m = n+2(t+1)` 绑定，则候选区生产机
对**所有** `n`（含 `0`）在 `2n+2tn+2t²+6t+4` 步内把 `1^n` 变成恰好 `0^m` 并落 `homeAt (Sum.inl q)`。 -/
theorem zone_contract2 (t n m : ℕ) (q : Q) (hm : m = n + 2 * (t + 1)) :
    (zoneTM2 t q).run (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)
        ((zoneTM2 t q).init (List.replicate n true))
      = EnumLoop.homeAt (Sum.inl q) (List.replicate m false) := by
  rw [hm]
  exact zone_run_all t n q

/-! ## 8. 奇偶实例：`q = C 3 * X`（`q.eval n = 3n`），`t := n - 1` -/

/-- `3X` 在 `n` 处的值 = `3n`。 -/
theorem threeX_eval (n : ℕ) :
    Polynomial.eval n (Polynomial.C 3 * Polynomial.X : Polynomial ℕ) = 3 * n := by
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- **奇偶约束**：`q.eval n - n = 2n` 恒偶（`zone_contract_rounds` 的前提，已被消化）。 -/
theorem threeX_parity (n : ℕ) :
    2 ∣ (Polynomial.eval n (Polynomial.C 3 * Polynomial.X : Polynomial ℕ) - n) := by
  rw [threeX_eval]
  exact ⟨n, by omega⟩

/-- 宽度对齐：`q.eval n = n + 2(t+1)`，取 `t := n - 1`（`n ≥ 1`）。 -/
theorem threeX_contract_rounds (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.eval n (Polynomial.C 3 * Polynomial.X : Polynomial ℕ) = n + 2 * ((n - 1) + 1) := by
  rw [threeX_eval]; omega

/-- **契约的奇偶实例**：`zone_contract2` 在 `q = 3X`、`m = q.eval n = 3n`、`t = n-1` 上落地。 -/
theorem zone_contract2_threeX (n : ℕ) (hn : 1 ≤ n) :
    (zoneTM2 (n - 1) (Q := Unit) ()).run
        (2 * n + 2 * (n - 1) * n + 2 * (n - 1) * (n - 1) + 6 * (n - 1) + 4)
        ((zoneTM2 (n - 1) (Q := Unit) ()).init (List.replicate n true))
      = EnumLoop.homeAt (Sum.inl ())
          (List.replicate (Polynomial.eval n (Polynomial.C 3 * Polynomial.X : Polynomial ℕ)) false) :=
  zone_contract2 (n - 1) n (Polynomial.eval n (Polynomial.C 3 * Polynomial.X : Polynomial ℕ)) ()
    (threeX_contract_rounds n hn)

/-! ## 9. 小实例硬算（`decide`）+ 公理审计 -/

/-- `n = 0`、`t = 1`：`init []` → `0^4`，`2+6+4 = 12` 步。 -/
example : ((zoneTM2 1 (Q := Unit) ()).run 12 ((zoneTM2 1 (Q := Unit) ()).init [])
    : Cfg (Unit ⊕ WS) (Option Bool))
      = EnumLoop.homeAt (Sum.inl ()) [false, false, false, false] := by decide

/-- `n = 1`、`t = 0`、`q = 3X`：`init (1)` → `0^(3·1) = 0^3`，`2+0+0+0+4 = 6` 步。 -/
example : ((zoneTM2 0 (Q := Unit) ()).run 6 ((zoneTM2 0 (Q := Unit) ()).init [true])
    : Cfg (Unit ⊕ WS) (Option Bool)) = EnumLoop.homeAt (Sum.inl ()) [false, false, false] := by
  decide

end ZoneCtl2
end PvsNP

#print axioms PvsNP.ZoneCtl2.g_blank_start
#print axioms PvsNP.ZoneCtl2.zone_empty_start
#print axioms PvsNP.ZoneCtl2.zone_empty_run2
#print axioms PvsNP.ZoneCtl2.zone_run_all
#print axioms PvsNP.ZoneCtl2.zone_contract2
#print axioms PvsNP.ZoneCtl2.threeX_eval
#print axioms PvsNP.ZoneCtl2.threeX_parity
#print axioms PvsNP.ZoneCtl2.threeX_contract_rounds
#print axioms PvsNP.ZoneCtl2.zone_contract2_threeX
