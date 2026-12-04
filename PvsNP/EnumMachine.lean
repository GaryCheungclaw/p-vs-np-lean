/-
  PvsNP/EnumMachine.lean — M1i：造一台真做 2^n 次枚举的机器 + 实现关系

  ## 本轮核心发现（先说结论）

  `enumTM n` 是一台**真的**在跑 `2^n` 步的图灵机（`enumTM_steps`：步数**恰好** `2^n`，
  不是 `allAssignments n` 这个列表的长度）。但它的**状态数是 `2^n + 1`，随 n 增长**
  （`enumTM_stateCount` / `enumTM_no_fixed_stateCount`）—— 我们拿到的是一**族**机器
  （每个 n 一台），**不是一台固定有限控制的机器**。

  这正是 U1（`PvsNP/UniversalTM.lean` 的 `UniversalSimulation`）具名化缺口的
  下游形态：要用**一台**机器覆盖所有 n，必须把计数器放到**带上**、靠通用模拟去跑，
  而本仓库还没有那台物理机器。因此本文件里的 `Implements` 虽已定义、`idleR`
  也确实过不了它（§2 `idleR_fails`），但 **`enumTM` 接不上去**：它的 `decodes`
  恒 `none`，且它本身是机器族。接口要真接上，顺序是
  ①固定状态数通用机（`UniversalEnum` / `UniversalSimulation`）
  ②让 `decodes` 从带上读出第 i 个赋值并求值
  ③才谈 `Implements enc (enumTM ...) F`。
  本文件只证 ②③ 之前的**成本下界**，不假装已经接上。

  ## 本轮做了什么
  1. `Implements enc R F`：实现关系（机器在编码输入上停机后的解码 = F 的输出）
  2. `idleR_fails`：`idleR`（`decodes ≡ none`、成本 0）对任何非平凡 `F` 都**不**实现
  3. `enumTM n`：真枚举机（状态 = 计数器，每步 +1，`2^n` 步后进接受态）
  4. `enumTM_steps`：`stepsOf = 2^n`（精确闭式，蕴含 `≥ 2^n`）
  5. `cost_lower_bound_honest`：三条诚实账（真成本 2^n / 状态数随 n 变 / 非多项式）

  ## 纪律
  零 sorry / 零 admit / 零新增 axiom；只依赖 `PvsNP.RefuteMachine`。
-/

import PvsNP.RefuteMachine
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace PvsNP
namespace RefuteMachine

open PvsNP.ACC0Concrete PvsNP.RefuteHardened

/-! ## §1 实现关系 `Implements`

  机器只吃 `List Bool`，而 `RefuteFn.refute : (n d) → Circuit n d → Option (List Bool)`，
  所以必须显式给一个输入编码器 `enc`。`Implements enc R F` 就是：
  **对每个电路，机器在该编码上跑到第一次停机，解码出来的东西正是 `F` 的答案。** -/

/-- 输入编码器：把 `(n, d, 电路)` 编成一条二进制输入串。 -/
abbrev Encoder : Type := (n d : Nat) → Circuit n d → List Bool

/-- **实现关系**（本轮要接的那根线）：
    `R` 在编码 `enc` 下实现对 `F` — 每个 `(n,d,c)`，机器跑到 `stepsOf` 停下来的
    那个格局，解码必须正好等于 `F.refute n d c`。 -/
def Implements {k m : Nat} (enc : Encoder) (R : RefuteMachine k m) (F : RefuteFn) : Prop :=
  ∀ (n d : Nat) (c : Circuit n d),
    R.decodes (R.M.run (stepsOf R.M R.halts (enc n d c)) (R.M.init (enc n d c)))
      = F.refute n d c

/-- 「存在某个编码让它实现」——比 `Implements` 弱，用来陈述否定。 -/
def ImplementsSome {k m : Nat} (R : RefuteMachine k m) (F : RefuteFn) : Prop :=
  ∃ enc : Encoder, Implements enc R F

/-- `Implements` 在解码里取的值，就是机器真跑到停机那一步的值（`rfl`）。 -/
theorem implements_apply {k m : Nat} {enc : Encoder} {R : RefuteMachine k m}
    {F : RefuteFn} (h : Implements enc R F) (n d : Nat) (c : Circuit n d) :
    R.decodes (R.M.run (stepsOf R.M R.halts (enc n d c)) (R.M.init (enc n d c)))
      = F.refute n d c :=
  h n d c

/-- **解码恒 `none` 的机器什么都实现不了**（只要 `F` 在某处非 `none`）。 -/
theorem not_implements_of_decodes_none {k m : Nat} {R : RefuteMachine k m}
    (hd : ∀ c : Cfg (Fin k) (Fin m), R.decodes c = none) (enc : Encoder) {F : RefuteFn}
    {n d : Nat} {c : Circuit n d} (hF : F.refute n d c ≠ none) :
    ¬ Implements enc R F := by
  intro hI
  have h := hI n d c
  rw [hd] at h
  exact hF h.symm

/-! ## §2 `idleR` 过不了实现关系

  M1h 里 `idleR`（start = accept，成本 0，解码 `none`）能挂上 `PolyRefute` 的形状，
  但接不上 `Implements`：它输出的不是 `none` 就是空话，而任何非平凡 `F` 都在
  某个电路上给出真答案。这里给一个具体的非平凡 `F`（`bruteRefuteFn`）和
  一个恒真电路作见证。 -/

/-- 恒真电路：一层一个 `notG 0`，此时值表为空 ⇒ `bit [] 0 = false` ⇒ 取反为真。 -/
def trivCircuit (n d : Nat) : Circuit n d := ⟨[[Gate.notG 0]]⟩

theorem trivCircuit_eval (n d : Nat) (x : List Bool) :
    Circuit.eval (trivCircuit n d) x = true := by
  simp [trivCircuit, Circuit.eval, Circuit.foldLayers, Gate.eval, Gate.bit]

theorem trivCircuit_sat (n d : Nat) :
    ∃ x : List Bool, x.length = n ∧ Circuit.eval (trivCircuit n d) x = true :=
  ⟨List.replicate n false, List.length_replicate .., trivCircuit_eval n d _⟩

/-- `bruteRefuteFn` 在恒真电路上必然给出 `some`（完备性）。 -/
theorem bruteRefuteFn_nontrivial (n d : Nat) :
    bruteRefuteFn.refute n d (trivCircuit n d) ≠ none :=
  bruteRefuteFn.complete n d (trivCircuit n d) (trivCircuit_sat n d)

/-- **主定理 `idleR_fails`**：对任何非平凡的 `F`（某处 `refute ≠ none`）与任何编码，
    `idleR` 都不实现它。「便宜」（成本 0）与「正确」（实现）是两件事。 -/
theorem idleR_fails (enc : Encoder) (F : RefuteFn)
    (hF : ∃ (n d : Nat) (c : Circuit n d), F.refute n d c ≠ none) :
    ¬ Implements enc idleR F := by
  obtain ⟨n, d, c, hc⟩ := hF
  exact not_implements_of_decodes_none (fun _ => rfl) enc hc

/-- 换成「存在编码」的弱形式：`idleR` 对非平凡 `F` 连 `ImplementsSome` 都不满足。 -/
theorem idleR_not_implementsSome (F : RefuteFn)
    (hF : ∃ (n d : Nat) (c : Circuit n d), F.refute n d c ≠ none) :
    ¬ ImplementsSome idleR F := by
  rintro ⟨enc, h⟩
  exact idleR_fails enc F hF h

/-- 具体见证：`idleR` 不实现暴力反驳器。 -/
theorem idleR_fails_brute (enc : Encoder) :
    ¬ Implements enc idleR bruteRefuteFn :=
  idleR_fails enc bruteRefuteFn ⟨0, 0, trivCircuit 0 0, bruteRefuteFn_nontrivial 0 0⟩

/-! ## §3 `enumTM`：真做 `2^n` 次枚举的机器

  状态集 `Fin (2^n + 1)`：状态 `i` 表示「正在枚举第 `i` 个赋值」，
  `i = 2^n` 是接受态（同时兼作拒绝态 —— 本机没有拒绝出口）。
  每个非停机步：`i ↦ i+1`，头右移一格（把当前格符号写回、向右读）。
  于是从 0 起，状态依次为 `0,1,…,2^n`，**恰好 `2^n` 步**后进接受态。 -/

/-- 状态集：`2^n` 个计数器状态 + 1 个接受状态。 -/
abbrev enumQ (n : Nat) : Type := Fin (2 ^ n + 1)

/-- 计数器推进（封顶在 `2^n`）。 -/
def enumStep (n : Nat) (s : enumQ n) : enumQ n :=
  ⟨Nat.min (s.val + 1) (2 ^ n),
    Nat.lt_succ_of_le (Nat.min_le_right (s.val + 1) (2 ^ n))⟩

/-- 起点：状态 0。 -/
def enumStart (n : Nat) : enumQ n := ⟨0, Nat.succ_pos (2 ^ n)⟩

/-- 接受态（= 拒绝态）：状态 `2^n`。 -/
def enumAccept (n : Nat) : enumQ n := ⟨2 ^ n, Nat.lt_succ_self (2 ^ n)⟩

/-- **枚举机**：δ 只看状态（每步 +1），带子只被扫过（不算内容）。 -/
def enumM (n : Nat) : TM (enumQ n) (Fin 3) where
  start := enumStart n
  accept := enumAccept n
  reject := enumAccept n
  blank := 0
  inp := fun b => if b then 1 else 2
  δ := fun s a => (enumStep n s, a, Dir.right)

/-- 一步之后状态恰好推进一格（停机态是 `2^n`，封顶不动）。 -/
theorem enum_step_state (n : Nat) (c : Cfg (enumQ n) (Fin 3)) :
    ((enumM n).step c).state = enumStep n c.state := by
  unfold TM.step
  split
  · rename_i h
    have hs : c.state = enumAccept n := by
      rcases h with h | h
      · simpa [enumM] using h
      · simpa [enumM] using h
    rw [hs]
    apply Fin.ext
    show (2 ^ n : Nat) = Nat.min (2 ^ n + 1) (2 ^ n)
    rw [show Nat.min (2 ^ n + 1) (2 ^ n) = 2 ^ n from Nat.min_eq_right (by omega)]
  · cases c.right with
    | nil => rfl
    | cons b r' => rfl

/-- `Nat.min` 的移位引理：`min (min a N + b) N = min (a+b) N`。 -/
theorem natMin_shift (a b N : Nat) :
    Nat.min (Nat.min a N + b) N = Nat.min (a + b) N := by
  rcases Nat.le_total a N with h | h
  · rw [show Nat.min a N = a from Nat.min_eq_left h]
  · rw [show Nat.min a N = N from Nat.min_eq_right h]
    rw [show Nat.min (N + b) N = N from Nat.min_eq_right (by omega)]
    rw [show Nat.min (a + b) N = N from Nat.min_eq_right (by omega)]

/-- **运行闭式**：跑 `t` 步后状态 = `min (初态 + t) 2^n`。 -/
theorem enum_run_state (n t : Nat) (c : Cfg (enumQ n) (Fin 3)) :
    ((enumM n).run t c).state.val = Nat.min (c.state.val + t) (2 ^ n) := by
  induction t generalizing c with
  | zero =>
    exact (show Nat.min (c.state.val + 0) (2 ^ n) = c.state.val from
      Nat.min_eq_left (by have := c.state.isLt; omega)).symm
  | succ t ih =>
    show ((enumM n).run t ((enumM n).step c)).state.val
      = Nat.min (c.state.val + (t + 1)) (2 ^ n)
    rw [ih ((enumM n).step c)]
    rw [show ((enumM n).step c).state.val = Nat.min (c.state.val + 1) (2 ^ n) from by
      rw [enum_step_state]; rfl]
    rw [show Nat.min (Nat.min (c.state.val + 1) (2 ^ n) + t) (2 ^ n)
        = Nat.min (c.state.val + 1 + t) (2 ^ n) from natMin_shift _ _ _]
    congr 1
    omega

/-- 停机 ⇔ 计数器到顶 `2^n`。 -/
theorem enum_halted_iff (n : Nat) (c : Cfg (enumQ n) (Fin 3)) :
    (enumM n).halted c ↔ c.state.val = 2 ^ n := by
  unfold TM.halted
  constructor
  · rintro (h | h) <;> rw [h] <;> rfl
  · intro h
    left
    show c.state = enumAccept n
    exact Fin.ext (by rw [h]; simp [enumAccept])

/-- `2^n` 步内停机（与输入内容无关）。 -/
theorem enum_haltsWithin (n : Nat) (x : List Bool) :
    (enumM n).haltsWithin x (2 ^ n) := by
  unfold TM.haltsWithin
  rw [enum_halted_iff, enum_run_state]
  have h0 : ((enumM n).init x).state.val = 0 := by cases x <;> rfl
  rw [h0, Nat.zero_add]
  exact Nat.min_self (2 ^ n)

/-- **终止性**：任何输入上 `2^n` 步即停（与输入内容无关）。 -/
theorem enum_halts (n : Nat) (x : List Bool) :
    ∃ t, (enumM n).halted ((enumM n).run t ((enumM n).init x)) :=
  ⟨2 ^ n, enum_haltsWithin n x⟩

/-- 到 `2^n` 步之前**没停**。 -/
theorem enum_not_halted_lt (n t : Nat) (ht : t < 2 ^ n) :
    ¬ (enumM n).halted ((enumM n).run t ((enumM n).init (stdInput n))) := by
  rw [enum_halted_iff, enum_run_state]
  have h0 : ((enumM n).init (stdInput n)).state.val = 0 := by cases stdInput n <;> rfl
  rw [h0, Nat.zero_add]
  intro h
  have ht' : Nat.min t (2 ^ n) = t := Nat.min_eq_left (by omega)
  rw [ht'] at h
  omega

/-- 把枚举机包成 `RefuteMachine`（解码暂不建模：恒 `none`，见文件头 ②③）。 -/
def enumTM (n : Nat) : RefuteMachine (2 ^ n + 1) 3 where
  M := enumM n
  halts := enum_halts n
  decodes := fun _ => none

/-- **`enumTM_steps`（本轮定量主结论）**：`stepsOf` 恰为 `2^n`，
    因而当然 `≥ 2^n`。这是**机器步数**，不是赋值列表的长度。 -/
theorem enumTM_steps (n : Nat) :
    stepsOf (enumTM n).M (enumTM n).halts (stdInput n) = 2 ^ n := by
  unfold stepsOf
  apply le_antisymm
  · exact Nat.find_min' ((enumTM n).halts (stdInput n)) (enum_haltsWithin n (stdInput n))
  · by_contra hcon
    rw [Nat.not_le] at hcon
    exact enum_not_halted_lt n _ hcon (Nat.find_spec ((enumTM n).halts (stdInput n)))

/-- 下界形式：`2^n ≤ stepsOf`。 -/
theorem enumTM_steps_ge (n : Nat) :
    2 ^ n ≤ stepsOf (enumTM n).M (enumTM n).halts (stdInput n) :=
  le_of_eq (enumTM_steps n).symm

/-- `costOf` 版本（`costOf R n = stepsOf R.M R.halts (stdInput n)`，`rfl`）。 -/
theorem enum_cost (n : Nat) : costOf (enumTM n) n = 2 ^ n := enumTM_steps n

/-! ## §4 状态数**随 n 变**（核心发现的形式化）

  `enumQ n = Fin (2^n+1)` ⇒ 基数 `2^n+1`。没有单一 `K` 能覆盖所有 n。 -/

/-- 状态数闭式。 -/
theorem enumTM_stateCount (n : Nat) : Fintype.card (enumQ n) = 2 ^ n + 1 := by
  simp [enumQ]

/-- **状态数不固定**：不存在一个 `K` 使所有 n 的状态数都等于它。 -/
theorem enumTM_no_fixed_stateCount :
    ¬ ∃ K : Nat, ∀ n : Nat, Fintype.card (enumQ n) = K := by
  rintro ⟨K, hK⟩
  have h0 : (2 : Nat) = K := by simpa using hK 0
  have h1 : (3 : Nat) = K := by simpa using hK 1
  omega

/-- **通用枚举机缺口（具名 `Prop`）**：存在**固定有限控制**（状态数、字母表都不随 n 变）
    的单台机器，对每个 n 在输入 `stdInput n` 上至少跑 `2^n` 步。
    U1 的 `UniversalSimulation` 是它的更强版本（还要求带子内容逐字一致）。
    本仓库**没有**这台机器；本文件只把它留成接口。 -/
def UniversalEnum : Prop :=
  ∃ (K G : Nat) (_ : 0 < G) (U : TM (Fin K) (Fin G))
      (h : ∀ x : List Bool, ∃ t, U.halted (U.run t (U.init x))),
    ∀ n : Nat, 2 ^ n ≤ stepsOf U h (stdInput n)

/-- 拆包（审计时一眼看到缺口的具体形状）。 -/
theorem universalEnum_spec (h : UniversalEnum) :
    ∃ (K G : Nat) (_ : 0 < G) (U : TM (Fin K) (Fin G))
        (hu : ∀ x : List Bool, ∃ t, U.halted (U.run t (U.init x))),
      ∀ n : Nat, 2 ^ n ≤ stepsOf U hu (stdInput n) := h

/-- 任何做 `2^n` 步枚举的机器（无论固定状态数与否）都**不是**多项式时间。 -/
theorem enum_steps_not_poly {K G : Nat} (U : TM (Fin K) (Fin G))
    (h : ∀ x : List Bool, ∃ t, U.halted (U.run t (U.init x)))
    (hge : ∀ n : Nat, 2 ^ n ≤ stepsOf U h (stdInput n)) :
    ¬ ∃ e : Nat, ∀ n : Nat, stepsOf U h (stdInput n) ≤ n ^ e + e := by
  rintro ⟨e, he⟩
  exact not_poly_bound ⟨e, fun n => le_trans (hge n) (he n)⟩

/-- `enumTM` 的成本族不是多项式（每个 n 换一台机器也不行）。 -/
theorem enum_cost_not_poly :
    ¬ ∃ e : Nat, ∀ n : Nat, costOf (enumTM n) n ≤ n ^ e + e := by
  rintro ⟨e, he⟩
  exact not_poly_bound ⟨e, fun n => (enum_cost n) ▸ he n⟩

/-! ## §5 `cost_lower_bound_honest`：本轮的三条诚实账 -/

/-- **诚实账（主结论）**：
    (1) 具体枚举机 `enumTM n` 的成本**恰为 `2^n`** —— 成本下界是真的机器步数，
        不是 `allAssignments n` 的列表长度；
    (2) 这台机器的状态数是 `2^n+1`、**随 n 变** —— 我们拿到的是机器族，
        不是一台机器（缺口 = `UniversalEnum` / U1 `UniversalSimulation`）；
    (3) 就算把族做成一台，`2^n` 也不可能被任何 `n^e+e` 界住。
    接口要真接上 `Implements`，必须先有固定状态数的通用机。 -/
theorem cost_lower_bound_honest :
    (∀ n : Nat, costOf (enumTM n) n = 2 ^ n) ∧
    (¬ ∃ K : Nat, ∀ n : Nat, Fintype.card (enumQ n) = K) ∧
    (¬ ∃ e : Nat, ∀ n : Nat, costOf (enumTM n) n ≤ n ^ e + e) :=
  ⟨enum_cost, enumTM_no_fixed_stateCount, enum_cost_not_poly⟩

/-- 枚举机同样过不了 `Implements`（解码 `none`）：成本成立 ≠ 实现成立。 -/
theorem enumTM_not_implements (n : Nat) (enc : Encoder) (F : RefuteFn)
    (hF : ∃ (n' d : Nat) (c : Circuit n' d), F.refute n' d c ≠ none) :
    ¬ Implements enc (enumTM n) F := by
  obtain ⟨n', d, c, hc⟩ := hF
  exact not_implements_of_decodes_none (fun _ => rfl) enc hc

/-! ### `#eval`：枚举机的真实步数（n = 1..4 ⇒ 2, 4, 8, 16） -/
#eval costOf (enumTM 1) 1
#eval costOf (enumTM 2) 2
#eval costOf (enumTM 3) 3
#eval costOf (enumTM 4) 4
#eval Fintype.card (enumQ 3)

end RefuteMachine
end PvsNP
