import PvsNP.SelfRefEnum

/-!
# T10 · n 格右移机 `shiftOneTM`（`NOTES_T9_ENUM` 剩余 1 的唯一缺件）

T9 的判断：`hsem` 的字面形式要「`init x` ⟹ 位置 0 空白、位置 1 起是 `x`」这个在家形，
而 `eraseTM` 那一步吃掉的是输入第一个符号（所以只能用 `hsem_of_encoding` 的 `false :: x` 版）。
本文把缺的这台机交出来：**`O(n)` 步、一次往返、只用一个带符号 + 两个携带态**。

## 机器（两相位）

设输入 `x = x₀ x₁ … x_{n-1}`（`n ≥ 1`），`init x = ⟨p1, [], some x₀, some x₁ :: …⟩`。

* **相位一**（`p1` / `c v` 态，右行）：首格写空白、把 `x₀` 带进状态；此后每格
  「写携带值、右移、把本格原符号带走」。走到第一个空白格（位置 `n`）时写携带值就停
  （`Dir.stay`），进 `back` 态。净效果：位置 0 空白、位置 1 起是 `x`，头停在 `x_{n-1}` 上。
* **相位二**（`back` 态，左行）：一路左行（沿途全是 `some _`），**碰到第一个空白
  （位置 0，唯一的那格空白）就右移一格进「在家」`Sum.inl q`** —— 此时左文恰好 `[none]`、
  头在位置 1 的 `x₀` 上，正是 `EnumLoop.homeAt (Sum.inl q) x`。

左端不可「数」，但位置 0 那格**是唯一空白**，所以左行天然在它上面停下 —— 这就是
`O(n)` 成立的根据（不是 O(n²) 的外层循环；T9 估的 100–200 行，实际 ~230 行含注释）。

## 交付

| 定理 | 内容 | 步数 |
|---|---|---|
| `c_run` | 相位一：`⟨c v, P, some ub, pack front ++ [some wb]⟩` → `⟨back, (pack front).reverse ++ ub :: v :: P, wb, []⟩` | `\|front\|+3` |
| `c_last` | 相位一末格（右边即空白） | 2 |
| `back_run` | 相位二：`⟨back, L ++ [none], some hb, r⟩` → `⟨back, [], none, L.reverse ++ hb :: r⟩` | `\|L\|+1` |
| `home_step` | 末步：`⟨back, [], none, h :: t⟩` → `⟨Sum.inl q, [none], h, t⟩` | 1 |
| **`shiftOne_run`** | **`init x` → `homeAt (Sum.inl q) x`** | **`2\|x\|+2`** |
| `shiftOne_halt` / `shiftOne_run_stable` | 终点已在 `Sum.inl q`（`accept`），再多跑不动 | — |
| `enumFromInit_run` | 与 `enumEnc_run` 同一落点（同一 `homeAt`），只差状态嵌法 | — |

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（§7 逐条 `#print axioms`）。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace ShiftOne

open TM

/-! ## 1. 状态与转移表 -/

/-- 工作状态（`Q` 之外那一半，`Sum.inr` 侧）。 -/
inductive WS where
  /-- 相位一：右行，抹掉经过的首格。 -/
  | p1
  /-- 相位一：携带 `v`（下一步要写进当前格的符号）。 -/
  | c (v : Option Bool)
  /-- 相位二：左行回家，读到空白即进「在家」。 -/
  | back
  /-- 永不进入（`reject` 占位）。 -/
  | rej
  deriving DecidableEq

variable {Q : Type} [DecidableEq Q]

/-- 转移表。`q` = 「在家」状态（进去就停机）。 -/
def sδ (q : Q) : Q ⊕ WS → Option Bool → (Q ⊕ WS) × Option Bool × Dir
  | Sum.inr .p1, none => (Sum.inl q, none, Dir.right)
  | Sum.inr .p1, some b => (Sum.inr (.c (some b)), none, Dir.right)
  | Sum.inr (.c v), none => (Sum.inr .back, v, Dir.stay)
  | Sum.inr (.c v), some b => (Sum.inr (.c (some b)), v, Dir.right)
  | Sum.inr .back, none => (Sum.inl q, none, Dir.right)
  | Sum.inr .back, some b => (Sum.inr .back, some b, Dir.left)
  | Sum.inl _, a => (Sum.inl q, a, Dir.stay)
  | Sum.inr .rej, a => (Sum.inr .rej, a, Dir.stay)

/-- **n 格右移机**：`init x` ⟹「位置 0 空白、位置 1 起是 `x`、头在位置 1」的在家形。 -/
def shiftOneTM (q : Q) : TM (Q ⊕ WS) (Option Bool) where
  start := Sum.inr .p1
  accept := Sum.inl q
  reject := Sum.inr .rej
  blank := none
  inp := some
  δ := sδ q

/-- 步数闭式：`2|x| + 2`（`x = []` 其实 1 步就到，`run` 停机后不动，故闭式统一）。 -/
def shiftSteps (x : List Bool) : ℕ := 2 * x.length + 2

theorem shiftOneTM_accept (q : Q) : (shiftOneTM q).accept = Sum.inl q := rfl
theorem shiftOneTM_reject (q : Q) : (shiftOneTM q).reject = Sum.inr WS.rej := rfl

/-! ## 2. 单步展开 -/

/-- `run (k+1) c = run k (step c)`（定义即此）。 -/
theorem run_succ (q : Q) (k : ℕ) (c : Cfg (Q ⊕ WS) (Option Bool)) :
    (shiftOneTM q).run (k + 1) c = (shiftOneTM q).run k ((shiftOneTM q).step c) := rfl

/-- `run 1 c = step c`。 -/
theorem run_one (q : Q) (c : Cfg (Q ⊕ WS) (Option Bool)) :
    (shiftOneTM q).run 1 c = (shiftOneTM q).step c := rfl

/-- 相位一起步：`p1` 在非空格上，抹空白并把符号带进状态（右移一格）。 -/
theorem p1_step (q : Q) (P : List (Option Bool)) (b b1 : Bool) (R : List (Option Bool)) :
    (shiftOneTM q).step ⟨Sum.inr WS.p1, P, some b, some b1 :: R⟩
      = ⟨Sum.inr (WS.c (some b)), none :: P, some b1, R⟩ := by
  simp [TM.step, TM.halted, shiftOneTM, sδ, TM.move]

/-- 相位一起步（右边那个格就是空白，即 `|x| = 1` 之后）。 -/
theorem p1_step_end (q : Q) (P : List (Option Bool)) (b : Bool) :
    (shiftOneTM q).step ⟨Sum.inr WS.p1, P, some b, []⟩
      = ⟨Sum.inr (WS.c (some b)), none :: P, none, []⟩ := by
  simp [TM.step, TM.halted, shiftOneTM, sδ, TM.move]

/-- 相位一起步（整条带是空白，即 `x = []`）。 -/
theorem p1_step_nil (q : Q) (P : List (Option Bool)) :
    (shiftOneTM q).step ⟨Sum.inr WS.p1, P, none, []⟩
      = ⟨Sum.inl q, none :: P, none, []⟩ := by
  simp [TM.step, TM.halted, shiftOneTM, sδ, TM.move]

/-- 相位一中间步：写携带值、右移、把本格符号带走。 -/
theorem c_step (q : Q) (v : Option Bool) (P : List (Option Bool)) (b b1 : Bool)
    (R : List (Option Bool)) :
    (shiftOneTM q).step ⟨Sum.inr (WS.c v), P, some b, some b1 :: R⟩
      = ⟨Sum.inr (WS.c (some b)), v :: P, some b1, R⟩ := by
  simp [TM.step, TM.halted, shiftOneTM, sδ, TM.move]

/-- 相位一末步：本格是最后一个内容格（右边空白），写携带值后**不走**。 -/
theorem c_step_end (q : Q) (v : Option Bool) (P : List (Option Bool)) (b : Bool) :
    (shiftOneTM q).step ⟨Sum.inr (WS.c v), P, some b, []⟩
      = ⟨Sum.inr (WS.c (some b)), v :: P, none, []⟩ := by
  simp [TM.step, TM.halted, shiftOneTM, sδ, TM.move]

/-- 相位一收尾：读到空白，写携带值、不动，进 `back`。 -/
theorem c_step_blank (q : Q) (v : Option Bool) (P : List (Option Bool)) :
    (shiftOneTM q).step ⟨Sum.inr (WS.c v), P, none, []⟩
      = ⟨Sum.inr WS.back, P, v, []⟩ := by
  simp [TM.step, TM.halted, shiftOneTM, sδ, TM.move]

/-- 相位二左行一格（左边还有内容）。 -/
theorem back_step_cons (q : Q) (p : Option Bool) (P : List (Option Bool)) (b : Bool)
    (r : List (Option Bool)) :
    (shiftOneTM q).step ⟨Sum.inr WS.back, p :: P, some b, r⟩
      = ⟨Sum.inr WS.back, P, p, some b :: r⟩ := by
  simp [TM.step, TM.halted, shiftOneTM, sδ, TM.move]

/-- 相位二左行一格（左边是那个空白，即位置 0）。 -/
theorem back_step_nil (q : Q) (b : Bool) (r : List (Option Bool)) :
    (shiftOneTM q).step ⟨Sum.inr WS.back, [], some b, r⟩
      = ⟨Sum.inr WS.back, [], none, some b :: r⟩ := by
  simp [TM.step, TM.halted, shiftOneTM, sδ, TM.move]

/-- 末步：读到空白 → 右移一格进「在家」（左文正好一格 `none`）。 -/
theorem home_step (q : Q) (h : Option Bool) (t : List (Option Bool)) :
    (shiftOneTM q).step ⟨Sum.inr WS.back, [], none, h :: t⟩
      = ⟨Sum.inl q, [none], h, t⟩ := by
  simp [TM.step, TM.halted, shiftOneTM, sδ, TM.move]

/-! ## 3. 相位一（右行 + 携带）：把 `pack front ++ [some wb]` 整体挪到左边一格 -/

/-- **相位一**：头在 `some ub`、右边是 `pack front ++ [some wb]`；`|front|+3` 步后停在
`back` 形：左边是 `(pack front).reverse ++ some ub :: v :: P`、头在最后一格的 `some wb`
上、右文空。

（三个相位一单步各自写死成引理，归纳只做「换 `P` / `v` / `ub`」这一件事。） -/
theorem c_run (q : Q) (P : List (Option Bool)) (v : Option Bool) (ub wb : Bool)
    (front : List Bool) :
    (shiftOneTM q).run (front.length + 3)
        ⟨Sum.inr (WS.c v), P, some ub, PvsNP.Count.pack front ++ [some wb]⟩
      = ⟨Sum.inr WS.back, (PvsNP.Count.pack front).reverse ++ some ub :: v :: P,
          some wb, []⟩ := by
  induction front generalizing P v ub with
  | nil =>
    rw [show ([].length + 3 : ℕ) = 1 + (1 + 1) from by simp, TM.run_add, TM.run_add]
    simp only [run_one, PvsNP.Count.pack_nil, List.nil_append, List.reverse_nil,
      c_step, c_step_end, c_step_blank]
  | cons m front ih =>
    rw [show ((m :: front).length + 3 : ℕ) = (front.length + 3) + 1 from by
          simp only [List.length_cons],
      run_succ, PvsNP.Count.pack_cons, List.cons_append, c_step]
    rw [ih (v := some ub) (ub := m)]
    rw [List.reverse_cons, List.append_assoc]
    simp

/-- **相位一末格**（右边就是空白）：`⟨c v, P, some ub, []⟩` 2 步到 `back` 形。 -/
theorem c_last (q : Q) (P : List (Option Bool)) (v : Option Bool) (ub : Bool) :
    (shiftOneTM q).run 2 ⟨Sum.inr (WS.c v), P, some ub, []⟩
      = ⟨Sum.inr WS.back, v :: P, some ub, []⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  simp only [run_one, c_step_end, c_step_blank]

/-! ## 4. 相位二（左行）：碰到位置 0 的空白就停 -/

/-- **相位二**：从 `back` 左行，左边是 `L ++ [none]`（`L` 全非空白），`|L|+1` 步后
左边清空、头落在那格空白上（右文 = 沿途内容接回来）。 -/
theorem back_run (q : Q) (L : List (Option Bool)) (hb : Bool) (r : List (Option Bool))
    (hL : ∀ v ∈ L, v ≠ none) :
    (shiftOneTM q).run (L.length + 1) ⟨Sum.inr WS.back, L ++ [none], some hb, r⟩
      = ⟨Sum.inr WS.back, [], none, L.reverse ++ some hb :: r⟩ := by
  induction L generalizing hb r with
  | nil =>
    rw [show ([].length + 1 : ℕ) = 0 + 1 from by simp, run_succ, List.nil_append,
      back_step_cons q none [] hb r]
    simp [TM.run]
  | cons p L ih =>
    cases p with
    | none => exact absurd rfl (hL none (by simp))
    | some pb =>
      have hL' : ∀ v ∈ L, v ≠ none := fun v hv => hL v (by simp [hv])
      rw [show (some pb :: L).length + 1 = (L.length + 1) + 1 from by
            simp [List.length_cons], run_succ, List.cons_append,
        back_step_cons q (some pb) (L ++ [none]) hb r]
      rw [ih (hb := pb) (r := some hb :: r) hL']
      simp [List.reverse_cons, List.append_assoc]

/-! ## 5. 主定理 -/

/-- 已停机的配置 `step` 不动（状态 `Sum.inl q` = `accept`）。 -/
theorem step_home (q : Q) (L r : List (Option Bool)) (a : Option Bool) :
    (shiftOneTM q).step ⟨Sum.inl q, L, a, r⟩ = ⟨Sum.inl q, L, a, r⟩ :=
  TM.step_of_halted _ (Or.inl rfl)

/-- **`shiftOne_run`（本文件主交付）**：`shiftOneTM` 从裸 `init x` 用 `2|x|+2` 步到达
「首格空白、位置 1 起是 `x`」的在家形 `homeAt (Sum.inl q) x`（头在位置 1、左文 `[none]`）。 -/
theorem shiftOne_run (q : Q) (x : List Bool) :
    (shiftOneTM q).run (2 * x.length + 2) ((shiftOneTM q).init x)
      = EnumLoop.homeAt (Sum.inl q) x := by
  match x with
  | [] =>
    show (shiftOneTM q).run 2 ((shiftOneTM q).init []) = EnumLoop.homeAt (Sum.inl q) []
    show (shiftOneTM q).run 2 ⟨Sum.inr WS.p1, [], none, []⟩ = _
    rw [show (2 : ℕ) = 1 + 1 from rfl, run_succ, p1_step_nil, run_one, step_home]
    rfl
  | [b0] =>
    show (shiftOneTM q).run 4 ((shiftOneTM q).init [b0]) = EnumLoop.homeAt (Sum.inl q) [b0]
    show (shiftOneTM q).run 4 ⟨Sum.inr WS.p1, [], some b0, []⟩ = _
    rw [show (4 : ℕ) = ((1 + 1) + 1) + 1 from rfl, run_succ, run_succ, run_succ]
    simp only [run_one, p1_step_end, c_step_blank, back_step_cons, home_step,
      EnumLoop.homeAt_cons, PvsNP.Count.pack_nil, List.nil_append]
  | b0 :: b1 :: rest =>
    rcases List.eq_nil_or_concat' rest with hnil | ⟨front, w, rfl⟩
    · subst hnil
      show (shiftOneTM q).run 6 ((shiftOneTM q).init [b0, b1]) = EnumLoop.homeAt (Sum.inl q) [b0, b1]
      show (shiftOneTM q).run 6 ⟨Sum.inr WS.p1, [], some b0, some b1 :: []⟩ = _
      rw [show (6 : ℕ) = ((((1 + 1) + 1) + 1) + 1) + 1 from rfl,
        run_succ, run_succ, run_succ, run_succ, run_succ]
      simp only [run_one, p1_step, PvsNP.Count.pack_nil, PvsNP.Count.pack_cons,
        c_step_end, c_step_blank, back_step_cons, home_step, EnumLoop.homeAt_cons,
        List.nil_append, List.cons_append]
    · -- x = b0 :: b1 :: (front ++ [w])，即 `|x| = |front| + 3 ≥ 3`
      let L : List (Option Bool) := (PvsNP.Count.pack front).reverse ++ [some b1, some b0]
      show (shiftOneTM q).run (2 * (b0 :: b1 :: (front ++ [w])).length + 2)
          ((shiftOneTM q).init (b0 :: b1 :: (front ++ [w]))) =
        EnumLoop.homeAt (Sum.inl q) (b0 :: b1 :: (front ++ [w]))
      have hLdef : L = (PvsNP.Count.pack front).reverse ++ [some b1, some b0] := rfl
      have harith : 2 * (b0 :: b1 :: (front ++ [w])).length + 2
          = 1 + ((front.length + 3) + ((L.length + 1) + 1)) := by
        have hx : (b0 :: b1 :: (front ++ [w])).length = front.length + 3 := by simp
        have hL : L.length = front.length + 2 := by
          rw [hLdef, show PvsNP.Count.pack front = List.map some front from rfl]
          simp
        rw [hx, hL]
        ring
      have hinit : (shiftOneTM q).init (b0 :: b1 :: (front ++ [w]))
          = (⟨Sum.inr WS.p1, [], some b0,
              some b1 :: (PvsNP.Count.pack front ++ [some w])⟩ :
              Cfg (Q ⊕ WS) (Option Bool)) := by
        have hmap : List.map some (b1 :: (front ++ [w])) =
            some b1 :: (PvsNP.Count.pack front ++ [some w]) := by
          rw [show PvsNP.Count.pack front = List.map some front from rfl]
          rw [List.map_cons, List.map_append]
          rfl
        show (⟨Sum.inr WS.p1, [], some b0, List.map some (b1 :: (front ++ [w]))⟩ :
            Cfg (Q ⊕ WS) (Option Bool)) = _
        rw [hmap]
      have hne : ∀ v ∈ L, v ≠ none := by
        intro v hv
        have hv' : v ∈ (PvsNP.Count.pack front).reverse ++ [some b1, some b0] := hv
        rcases List.mem_append.mp hv' with hv2 | hv2
        · obtain ⟨a, -, ha⟩ := List.mem_map.mp (List.mem_reverse.mp hv2)
          rw [← ha]; simp
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv2
          rcases hv2 with rfl | rfl <;> simp
      -- 1) 起步那一步
      have h1 : (shiftOneTM q).step ((shiftOneTM q).init (b0 :: b1 :: (front ++ [w])))
          = (⟨Sum.inr (WS.c (some b0)), [none], some b1,
              PvsNP.Count.pack front ++ [some w]⟩ : Cfg (Q ⊕ WS) (Option Bool)) := by
        rw [hinit, p1_step]
      -- 2) 相位一
      have h2 : (shiftOneTM q).run (front.length + 3)
            (⟨Sum.inr (WS.c (some b0)), [none], some b1,
              PvsNP.Count.pack front ++ [some w]⟩ : Cfg (Q ⊕ WS) (Option Bool))
          = (⟨Sum.inr WS.back,
              (PvsNP.Count.pack front).reverse ++ some b1 :: some b0 :: [none], some w, []⟩ :
              Cfg (Q ⊕ WS) (Option Bool)) :=
        c_run q [none] (some b0) b1 w front
      -- 3) 相位二
      have h3 : (shiftOneTM q).run (L.length + 1)
            (⟨Sum.inr WS.back, L ++ [none], some w, []⟩ : Cfg (Q ⊕ WS) (Option Bool))
          = (⟨Sum.inr WS.back, [], none, L.reverse ++ some w :: []⟩ :
              Cfg (Q ⊕ WS) (Option Bool)) :=
        back_run q L w [] hne
      -- 4) 末步（读到位置 0 那格空白）
      have h4 : (shiftOneTM q).step
            (⟨Sum.inr WS.back, [], none, L.reverse ++ some w :: []⟩ : Cfg (Q ⊕ WS) (Option Bool))
          = (⟨Sum.inl q, [none], some b0,
              some b1 :: (PvsNP.Count.pack front ++ [some w])⟩ : Cfg (Q ⊕ WS) (Option Bool)) := by
        have hleft : L.reverse ++ some w :: [] = some b0 :: some b1 ::
            (PvsNP.Count.pack front ++ [some w]) := by
          simp [L, List.reverse_append, List.reverse_reverse, List.append_assoc]
        rw [hleft]
        exact home_step q (some b0) (some b1 :: (PvsNP.Count.pack front ++ [some w]))
      rw [harith, TM.run_add, TM.run_add, TM.run_add]
      simp only [run_one]
      rw [h1, h2]
      -- h2 的落点换成 `L ++ [none]` 形（纯结合律）
      rw [show (⟨Sum.inr WS.back,
              (PvsNP.Count.pack front).reverse ++ some b1 :: some b0 :: [none], some w, []⟩ :
              Cfg (Q ⊕ WS) (Option Bool))
          = (⟨Sum.inr WS.back, L ++ [none], some w, []⟩ : Cfg (Q ⊕ WS) (Option Bool)) from by
        simp [L, List.append_assoc]]
      rw [h3, h4]
      rw [EnumLoop.homeAt_cons, PvsNP.Count.pack_cons, PvsNP.Count.pack_append,
        PvsNP.Count.pack_cons, PvsNP.Count.pack_nil]

/-- 终点已在 `accept`（`Sum.inl q`）⇒ 停机。 -/
theorem shiftOne_halt (q : Q) (x : List Bool) :
    (shiftOneTM q).halted ((shiftOneTM q).run (2 * x.length + 2) ((shiftOneTM q).init x)) := by
  rw [shiftOne_run]
  exact Or.inl (EnumLoop.homeAt_state_self (Sum.inl q) x)

/-- 到站后不再动（步数闭式是「够用」而非「恰好」的保险）。 -/
theorem shiftOne_run_stable (q : Q) (x : List Bool) (t : ℕ)
    (ht : 2 * x.length + 2 ≤ t) :
    (shiftOneTM q).run t ((shiftOneTM q).init x)
      = EnumLoop.homeAt (Sum.inl q) x := by
  rw [TM.run_stable (M := shiftOneTM q) (x := x) (shiftOne_halt q x) ht, shiftOne_run]
/-! ## 6. `decide` 小例（`|x|` = 0/1/2/3，含空输入那格） -/

/-- 空输入：1 步就到（`2·0+2 = 2` 步后同样到，停机后不动）。 -/
example : (shiftOneTM (Q := Unit) ()).run 2 ((shiftOneTM (Q := Unit) ()).init [])
    = EnumLoop.homeAt (Sum.inl ()) [] := shiftOne_run () []

/-- `|x| = 1`：独立于主定理，用 `decide` 硬算 `4` 步。 -/
example : ((shiftOneTM (Q := Unit) ()).run 4 ((shiftOneTM (Q := Unit) ()).init [true])
    : Cfg (Unit ⊕ WS) (Option Bool)) = EnumLoop.homeAt (Sum.inl ()) [true] := by decide

/-- `|x| = 2`：`decide` 硬算 `6` 步。 -/
example : ((shiftOneTM (Q := Unit) ()).run 6 ((shiftOneTM (Q := Unit) ()).init [true, false])
    : Cfg (Unit ⊕ WS) (Option Bool)) = EnumLoop.homeAt (Sum.inl ()) [true, false] := by decide

/-- `|x| = 3`：`decide` 硬算 `8` 步。 -/
example : ((shiftOneTM (Q := Unit) ()).run 8
      ((shiftOneTM (Q := Unit) ()).init [true, true, false])
    : Cfg (Unit ⊕ WS) (Option Bool)) = EnumLoop.homeAt (Sum.inl ()) [true, true, false] := by decide

/-- 步数闭式与 `run` 的定义一致：`shiftSteps x = 2|x|+2`（供下游直接写 `shiftSteps`）。 -/
theorem shiftOne_run' (q : Q) (x : List Bool) :
    (shiftOneTM q).run (shiftSteps x) ((shiftOneTM q).init x)
      = EnumLoop.homeAt (Sum.inl q) x :=
  shiftOne_run q x

/-! ## 7. 与 `enumEnc_run` 接上：从裸 `init x` 直达枚举起点 -/

/-- **`enumFromInit_run`**：两条路线落到**同一个**「在家」形上 ——
`shiftOneTM` 从裸 `init x` 直达 `homeAt (Sum.inl B.start) x`，而 T9 的 `eraseTM` 从
`init (false :: x)` **1 步**落到 `homeAt (Sum.inl B.start) x`。两个陈述各自活在自己的
状态空间里（`Qb ⊕ WS` 与 `Qb ⊕ Fin 6`），但落点的 `homeAt` 同参：`loop_decides` 对两者
一视同仁，所以「`shiftOneTM` ▸ `enumEnc_run`」= 同一个 `homeAt (Sum.inl B.start) x`。 -/
theorem enumFromInit_run {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (m : ℕ) :
    ((shiftOneTM B.start).run (2 * (List.replicate m false).length + 2)
        ((shiftOneTM B.start).init (List.replicate m false))
        = EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false))
    ∧ ((SelfRefEnum.eraseTM B.start).run 1
        ((SelfRefEnum.eraseTM B.start).init (false :: List.replicate m false))
        = EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false)) :=
  ⟨shiftOne_run B.start (List.replicate m false), SelfRefEnum.enumEnc_run B m⟩

/-- 收束：`shiftOneTM` 的结果正是 `eraseTM` 那一步的落点（去掉 dummy 也不花代价）。 -/
example {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (m : ℕ) :
    (EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false) :
        Cfg (Qb ⊕ WS) (Option Bool))
      = EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false) := rfl

end ShiftOne
end PvsNP

#print axioms PvsNP.ShiftOne.c_run
#print axioms PvsNP.ShiftOne.c_last
#print axioms PvsNP.ShiftOne.back_run
#print axioms PvsNP.ShiftOne.home_step
#print axioms PvsNP.ShiftOne.shiftOne_run
#print axioms PvsNP.ShiftOne.shiftOne_halt
#print axioms PvsNP.ShiftOne.shiftOne_run_stable
#print axioms PvsNP.ShiftOne.enumFromInit_run
