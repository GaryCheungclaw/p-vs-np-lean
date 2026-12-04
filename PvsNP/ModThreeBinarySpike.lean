/-
  PvsNP/ModThreeBinarySpike.lean  —  UU1（路线 S 第一步：spike）

  缩小版路线 S 要求「`2^d < n` ⇒ 深度 ≤ d、**二元**门电路算不出 MOD₃」。
  本文件**不建整套框架**，只做最小语义 + 一个可判决的有限定理 + 诚实的覆盖账。

  ## 语义（写死，避免歧义）

  * 输入取布尔值 `{0,1}`，但它们被嵌进 `F₃`（值域 `{0,1,2}`）；
    **门一律是 F₃ 值函数**（不是布尔函数），这正是 ACC⁰[3] 的约定。
  * `Gate2` 五类，**每个门恰好接受两个输入**（`BNOT` 语义上只看第一个，
    但仍占两个位置；这样「二元」在类型层面是硬约束，不是口头约定）：

    | 门 | F₃ 上多项式 | 布尔输入上的值 |
    |---|---|---|
    | `band` | `x*y` | AND |
    | `bor`  | `x+y+2xy` | OR |
    | `bnot` | `1+2x` | NOT（忽略第二输入）|
    | `bxor` | `x+y+xy` | XOR（`-2 ≡ 1`）|
    | `mod2` | `1+s+s²`，`s=x+y` | XNOR（`s=1` 时取 0）|

  * 电路：`Circ2 n` = 两个门，`gate1` 读两个输入，`gate2` 读 `n+1` 个节点中的两个
    （`0..n-1` = 输入，`n` = `gate1` 的输出）。**门数 ≤ 2 时这就是全部电路**：
    只有一个中间节点，没有「公式 vs 电路」的差别可以漏掉。
  * 目标：`mod3Fn n v = 1` 当且仅当 `#ones(v) ≡ 0 (mod 3)`（值域仍在 F₃ 里）。

  ## 覆盖规模的先验估计（必须先估再穷举）

  * 电路数：`5 · n² · 5 · (n+1)²`。
    `n = 3` → `5·9·5·16 = 3600`；`n = 4` → `5·16·5·25 = 10000`（≤ 2^16 ✔）
  * 输入数：`2ⁿ`。`n = 4` → 16。
  * 单次判决的求值次数：`10000 × 16 = 160000`；
    `n = 5` 要 `22500 × 32 = 720000`，跳过（超预算，不硬撑）。

  ## 交付

  1. `Circ2.eval` / `circList` / `allInputs` / `mod3Fn`：语义（§1–§2）。
  2. `mod3_binary_depth2_fails`：n = 4，`∀` 深度 ≤ 2 的两个门电路，都算不出 MOD₃（§3）。
  3. `mod3_binary_depth2_nonvacuous`：同类里确实有非平凡函数被算出来（AND、PARITY）（§4）。
  4. `gate_eval_total_degree_two`：每个门在 F₃² 上都是总次数 ≤ 2 的多项式；
     `band_sq_not_degree_two`：复合之后**不再**是 ≤ 2（`(xy)²` 次数 4）——「门是二次」不能
     直接推出「深度 2 是二次」，这一步没有被跳过（§5，代数侧）。
  5. `one_gate_simulated`：每个单门电路都被某个 `Circ2` 模拟，所以 §3 的量化范围真的含深度 1（§3）。
  6. `#eval` 打印电路数 / 输入数 / 互异函数数 / MOD₃ 命中数（§6）。

  零 sorry / 零 admit / 零新 axiom / 零 `native_decide`；只用 `by decide` 在有限可判目标上。
  **本文件不证明的东西**（§7 写明）：深度无界、门数无界、n 任意，全部没做；
  路线 S 里 `2^d < n` 那一步（把有限穷举变成一般界）需要复合/度数论证，本文件没有。
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace PvsNP
namespace ModThreeBinarySpike

/-! ## §1 门与语义 -/

/-- 五类二元门。`bnot` 在语义上只用第一个输入，但类型上同样占两个位置。 -/
inductive Gate2 where
  | band
  | bor
  | bnot
  | bxor
  | mod2
  deriving DecidableEq, Repr, Inhabited

/-- 门的显式枚举（`decide` 与 `#eval` 用的是同一张表）。 -/
def gateList : List Gate2 := [.band, .bor, .bnot, .bxor, .mod2]

instance : Fintype Gate2 := Fintype.ofList gateList (by intro g; cases g <;> simp [gateList])

/-- 门在 F₃ 上求值（输入视为 F₃ 元素，输出落回 `{0,1,2}`）。 -/
def Gate2.eval : Gate2 → Nat → Nat → Nat
  | .band, x, y => (x * y) % 3
  | .bor, x, y => (x + y + 2 * (x * y)) % 3
  | .bnot, x, _ => (1 + 2 * x) % 3
  | .bxor, x, y => (x + y + x * y) % 3
  | .mod2, x, y => let s := x + y; (1 + s + s * s) % 3

/-- 门的输出永远在 `{0,1,2}`：F₃ 值域封闭性（是引理，不是假设）。 -/
theorem Gate2.eval_lt_three (g : Gate2) (x y : Nat) : g.eval x y < 3 := by
  cases g <;> simp only [Gate2.eval] <;> exact Nat.mod_lt _ (by decide)

/-! ## §2 电路、输入、目标函数 -/

/-- 深度 ≤ 2、恰好两个门的电路。`p, q` 是 `gate2` 的源：`< n` 指输入，`= n` 指 `gate1`。 -/
structure Circ2 (n : Nat) where
  t1 : Gate2
  a : Fin n
  b : Fin n
  t2 : Gate2
  p : Fin (n + 1)
  q : Fin (n + 1)
  deriving DecidableEq

/-- 求值：先算 `gate1`，再让 `gate2` 从「输入 ∪ {gate1}」里取两个源。 -/
def Circ2.eval {n : Nat} (c : Circ2 n) (v : Fin n → Nat) : Nat :=
  let w := c.t1.eval (v c.a) (v c.b)
  let src : Fin (n + 1) → Nat := fun i => if h : i.val < n then v ⟨i.val, h⟩ else w
  c.t2.eval (src c.p) (src c.q)

/-- 全部 `Circ2 n`（穷举范围 = 定理的量化范围，一字不差）。 -/
def circList (n : Nat) : List (Circ2 n) :=
  gateList.flatMap fun t1 =>
  (List.finRange n).flatMap fun a =>
  (List.finRange n).flatMap fun b =>
  gateList.flatMap fun t2 =>
  (List.finRange (n + 1)).flatMap fun p =>
  (List.finRange (n + 1)).map fun q => ⟨t1, a, b, t2, p, q⟩

/-- 布尔输入嵌进 F₃。 -/
def boolVal {n : Nat} (v : Fin n → Bool) : Fin n → Nat := fun i => if v i then 1 else 0

/-- 全部 `2ⁿ` 个布尔输入（第 `k` 个输入的第 `i` 位 = `k` 的二进制第 `i` 位）。 -/
def allInputs (n : Nat) : List (Fin n → Bool) :=
  (List.range (2 ^ n)).map fun k => fun i => (k / 2 ^ (i : Nat)) % 2 == 1

/-- 1 的个数。 -/
def onesCount {n : Nat} (v : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc i => if v i then acc + 1 else acc) 0

/-- `MOD₃`：1 当且仅当 1 的个数 ≡ 0 (mod 3)，输出仍是 F₃ 元素。 -/
def mod3Fn {n : Nat} (v : Fin n → Bool) : Nat := if onesCount v % 3 == 0 then 1 else 0

/-- 「这个电路在输入 `v` 上算出 MOD₃ 的值」——整条判决就是这一个 Bool。 -/
def correctMod3 {n : Nat} (c : Circ2 n) (v : Fin n → Bool) : Bool :=
  c.eval (boolVal v) == mod3Fn v

/-- 电路算出的函数（真值表，按 `allInputs` 的顺序）。 -/
def truthTable {n : Nat} (c : Circ2 n) : List Nat := (allInputs n).map fun v => c.eval (boolVal v)

/-- 「电路完全算对 MOD₃」。 -/
def computesMod3 {n : Nat} (c : Circ2 n) : Bool :=
  (allInputs n).all fun v => correctMod3 c v

/-! ## §3 主定理：n = 4、深度 ≤ 2 的两个二元门，算不出 MOD₃ -/

/-- n = 4：穷举 10000 个电路 × 16 个输入 = 160000 次求值，没有一个命中 MOD₃。 -/
theorem mod3_binary_depth2_fails :
    (circList 4).all (fun c => !computesMod3 c) = true := by
  decide

/-- 同一个结论在 n = 3（3600 个电路 × 8 个输入）上也成立：不是 n = 4 的巧合。 -/
theorem mod3_binary_depth2_fails_three :
    (circList 3).all (fun c => !computesMod3 c) = true := by
  decide

/-- 穷举表覆盖了**所有** `Circ2 n`（防空真：没有漏掉的连接方式）。 -/
theorem mem_circList {n : Nat} (c : Circ2 n) : c ∈ circList n := by
  obtain ⟨t1, a, b, t2, p, q⟩ := c
  cases t1 <;> cases t2 <;> simp [circList, gateList, List.mem_finRange]

/-- 外部可用的形式：`∀` 电路都不算 MOD₃。 -/
theorem mod3_binary_depth2_fails' (c : Circ2 4) : computesMod3 c = false := by
  have h := mod3_binary_depth2_fails
  rw [List.all_eq_true] at h
  have := h c (mem_circList c)
  simpa using this

/-- 布尔输入上门的输出只有 `0/1`：所以单门电路总可以用 `band(w,w)` 的两门电路模拟。 -/
theorem Gate2.eval_bool_lt_two (g : Gate2) {x y : Nat} (hx : x < 2) (hy : y < 2) :
    g.eval x y < 2 := by
  have hx' : x = 0 ∨ x = 1 := by omega
  have hy' : y = 0 ∨ y = 1 := by omega
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> cases g <;> decide

/-- `w ∈ {0,1}` 时 `band(w,w) = w`（这就是模拟要用的那一句）。 -/
theorem band_self_eq {w : Nat} (h : w < 2) : Gate2.band.eval w w = w := by
  have h' : w = 0 ∨ w = 1 := by omega
  rcases h' with rfl | rfl <;> rfl

/-- 覆盖：**每一个**单门电路（任意门、任意两个源）都被某个 `Circ2 n` 精确模拟，
    所以 §3 的量化范围确实包含深度 1 的全部电路（不是只含两门电路）。 -/
theorem one_gate_simulated {n : Nat} (g : Gate2) (a b : Fin n) :
    ∃ c : Circ2 n, ∀ v : Fin n → Bool, c.eval (boolVal v) = g.eval (boolVal v a) (boolVal v b) := by
  refine ⟨⟨g, a, b, .band, ⟨n, by omega⟩, ⟨n, by omega⟩⟩, fun v => ?_⟩
  have hb : boolVal v a < 2 := by unfold boolVal; split <;> omega
  have hc : boolVal v b < 2 := by unfold boolVal; split <;> omega
  have h : g.eval (boolVal v a) (boolVal v b) < 2 := g.eval_bool_lt_two hb hc
  have hn : ¬ (n < n) := by omega
  simp only [Circ2.eval, dite_eq_right hn]
  exact band_self_eq h

/-! ## §4 非平凡性：同类电路确实能算出真函数（防「根本没有电路」的空真） -/

/-- `band(band(x₀,x₁), band(x₀,x₁))`：`w ∈ {0,1}` 时 `w*w = w`，算的就是 AND。 -/
def andCirc : Circ2 4 := ⟨.band, 0, 1, .band, 4, 4⟩

theorem and_reachable :
    (allInputs 4).all (fun v => andCirc.eval (boolVal v) == (if v 0 && v 1 then 1 else 0)) = true := by
  decide

/-- `bxor(x₀,x₁)`：在布尔输入上就是 XOR，所以该类至少还覆盖 PARITY。 -/
def xorCirc : Circ2 4 := ⟨.bxor, 0, 1, .band, 4, 4⟩

theorem xor_reachable :
    (allInputs 4).all (fun v => xorCirc.eval (boolVal v) == (if v 0 != v 1 then 1 else 0)) = true := by
  decide

/-- 非平凡 = 至少有一个电路取值不是常数。 -/
theorem mod3_binary_depth2_nonvacuous :
    ∃ c : Circ2 4, ∃ v w : Fin 4 → Bool, c.eval (boolVal v) ≠ c.eval (boolVal w) := by
  refine ⟨andCirc, (fun _ => false), (fun _ => true), ?_⟩
  decide

/-! ## §5 代数侧：每个门在 F₃² 上总次数 ≤ 2（机检版） -/

/-- 总次数 ≤ 2 的一般二次型在 F₃ 上求值。 -/
def poly2 (c00 c10 c01 c20 c11 c02 x y : Nat) : Nat :=
  (c00 + c10 * x + c01 * y + c20 * x * x + c11 * x * y + c02 * y * y) % 3

/-- 五个门的系数见证（`mod2`: `1+s+s²`，`s=x+y`，展开成 `1+x+y+x²+2xy+y²`）。 -/
def degTable : List (Gate2 × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [ (.band, 0, 0, 0, 0, 1, 0)
  , (.bor,  0, 1, 1, 0, 2, 0)
  , (.bnot, 1, 2, 0, 0, 0, 0)
  , (.bxor, 0, 1, 1, 0, 1, 0)
  , (.mod2, 1, 1, 1, 1, 2, 1) ]

/-- 机检：五个门在 F₃² 全部 9 个点上都被某个总次数 ≤ 2 的二次型精确表示。 -/
theorem gate_eval_total_degree_two :
    degTable.all (fun (g, c00, c10, c01, c20, c11, c02) =>
      (List.range 3).all fun x => (List.range 3).all fun y =>
        g.eval x y == poly2 c00 c10 c01 c20 c11 c02 x y) = true := by
  decide

/-- 「门在 F₃² 上是二次」**不等于**「深度 2 还是二次」。反例就在本文件里：
    `band(band(x,y), band(x,y))` 在 F₃ 上的多项式是 `(xy)² = x²y²`（总次数 4），
    它不是任何总次数 ≤ 2 的二次型：穷举 `3^6 = 729` 组系数，每组都在 9 个点中**至少一个**上失配。 -/
theorem band_sq_not_degree_two :
    (List.range 3).all fun c00 => (List.range 3).all fun c10 => (List.range 3).all fun c01 =>
    (List.range 3).all fun c20 => (List.range 3).all fun c11 => (List.range 3).all fun c02 =>
      !((List.range 3).all fun x => (List.range 3).all fun y =>
        Gate2.band.eval (Gate2.band.eval x y) (Gate2.band.eval x y)
          == poly2 c00 c10 c01 c20 c11 c02 x y) = true := by
  decide

/-! ## §6 规模与覆盖（`#eval` 打印，和定理用的是同一批列表） -/

/-- 电路数：`5 · n² · 5 · (n+1)²`。 -/
def circCount (n : Nat) : Nat := (circList n).length

/-- 互异函数数（按真值表去重）。 -/
def distinctFnCount (n : Nat) : Nat :=
  ((circList n).map (fun c => truthTable c)).eraseDups.length

/-- 命中 MOD₃ 的电路数。 -/
def mod3HitCount (n : Nat) : Nat := (circList n).countP (fun c => computesMod3 c)

/-- 命中 PARITY(x₀,x₁) 的电路数（对照组：说明穷举确实能「命中」非平凡函数）。 -/
def parity4HitCount : Nat :=
  (circList 4).countP fun c =>
    (allInputs 4).all fun v => c.eval (boolVal v) == (if v 0 != v 1 then 1 else 0)

#eval ("circuits n=3", circCount 3)
#eval ("circuits n=4", circCount 4)
#eval ("inputs n=4", (allInputs 4).length)
#eval ("distinct fns n=3", distinctFnCount 3)
#eval ("distinct fns n=4", distinctFnCount 4)
#eval ("MOD3 hits n=3", mod3HitCount 3)
#eval ("MOD3 hits n=4", mod3HitCount 4)
#eval ("PARITY hits n=4", parity4HitCount)

/-! ## §7 这不算什么（判死条件的自我申报）

  * 本文件是 **n = 4、门数 = 2** 的有限穷举；`2^d < n`（d=2, n=4）**不成立**，
    所以它不是路线 S 的那条一般界，只是它的第一块砖。
  * §5 只机检了「每个门总次数 ≤ 2」。从这条走到「深度 2 电路总次数 ≤ 4」
    需要**多项式复合**的机器化（`MvPolynomial` 代入 + 求值一致性），本文件没做；
    再从「总次数 ≤ 4」走到「MOD₃ 算不出」还需要目标函数的次数下界（在 char 3、
    布尔立方体上这本身就不平凡：`MOD₃` 在 3 位上次数只有 2），本文件也没做。
  * 判死条件的现状：第 2 条**在 n = 4 上是真定理**（不是空真，§4 有非平凡见证），
    但它没有跳出有限实例。
-/

end ModThreeBinarySpike
end PvsNP
