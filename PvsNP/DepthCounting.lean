/-
  PvsNP/DepthCounting.lean — M2l：把 Shannon 计数法推到**深度 d**，结论是一句否定：

  ## 一句话

  **计数法对深度完全瞎。** 加深深度既不能放宽鸽笼的不等式，也抬不动 `2^n` 的天花板。
  这不是「技术没做到」——是**证明出来的**：分层电路扁平化后求值不变（`layerEval_eq_flatEval`），
  而扁平语法本来就允许每个门读**任意**更早的门，所以「层」只是记账，白加。

  ## 建模（有限片段，和 `CountingBound.GC` 同一套门）

  * 门 = `GC n s` = (输入 / ⋀ / ⋁ / ¬ / 常数) ⊕ (mod 门，模数 `∈ [2,s+1]`，两个下标)；
    下标落在 `Fin (n+s+1)`（`n` 输入 + ≤ `s` 门值 + 1 越界位，越界读 `false`）。
  * **分层电路** = `List (List (GC n s))`（外层分层、层内按拓扑序），`size` = 门总数，`depth` = 层数。
  * 扁平电路 = `List (GC n s)`（只是把层拍平）。

  ⚠️ 这是 `ACC0Concrete.Gate` 的**有界片段**（扇入 ≤ 2、模数 ≤ `s+1`、下标有界）。
  完整 `Gate` 的 `modG` 允许无界模数与无界扇入，是无限类型，根本不可数——计数必须先落在有限片段上。

  ## 结果

  1. `layerEval_eq_flatEval`：**扁平化不改变函数**（分层求值 = 层拼接后的扁平求值）；
  2. `layerVals_eq` / `layered_to_flatLe`：分层可算 ⊆ 扁平可算（`size ≤ s`）；
  3. `card_FlatCodeLe_le`：扁平 `size ≤ s`（输出取最后一个门）的编码数 ≤ `(s+1)·K(n,s)^s` —— **这个界里没有 d**；
  4. `exists_hard_flatLe` / `exists_hard_depth_d` / `counting_blind_to_depth`：
     同一个数值不等式 `(s+1)·K^s < 2^(2^n)` 对**每一个** `d` 都成立 ⇒ 存在函数，任何 `depth ≤ d`、
     `size ≤ s` 的电路都算不出来（`d` 任意）；
  5. `counting_ceiling_indep_depth`：`s ≥ 2^n` 时前提对**所有** `d` 必假 —— 天花板仍是指数，`d` 帮不上忙。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.CountingBound

set_option linter.unusedVariables false

namespace PvsNP
namespace DepthCounting

open PvsNP.BitsOfN (bitsOf)
open PvsNP.CountingBound (GC GK GK_eq evalG card_GC card_bool_funs)

/-! ## §1 两种求值：分层 vs 扁平 -/

/-- 把一扇门的求值追加到值表末尾。 -/
def step {n s : Nat} (x : List Bool) (v : List Bool) (g : GC n s) : List Bool :=
  v ++ [evalG x v g]

/-- 扁平门序列的值表。 -/
def flatVals {n s : Nat} (x : List Bool) (gs : List (GC n s)) : List Bool :=
  gs.foldl (step x) []

/-- 扁平求值：值表最后一项；空序列为 `false`。 -/
def flatEval {n s : Nat} (x : List Bool) (gs : List (GC n s)) : Bool :=
  (flatVals x gs).getLastD false

/-- 分层门表的值表：外层折层、层内折门。 -/
def layerVals {n s : Nat} (x : List Bool) (Ls : List (List (GC n s))) : List Bool :=
  Ls.foldl (fun v l => l.foldl (step x) v) []

/-- 分层求值。 -/
def layerEval {n s : Nat} (x : List Bool) (Ls : List (List (GC n s))) : Bool :=
  (layerVals x Ls).getLastD false

/-- 规模 = 门总数。 -/
def size {n s : Nat} (Ls : List (List (GC n s))) : Nat := (Ls.map List.length).sum

/-- 深度 = 层数。 -/
def depth {n s : Nat} (Ls : List (List (GC n s))) : Nat := Ls.length

/-! ## §2 关键引理：分层 = 扁平 -/

/-- 一般初值的「折层 = 折层拼接」。 -/
theorem layerVals_gen {n s : Nat} (x : List Bool) :
    ∀ (Ls : List (List (GC n s))) (init : List Bool),
      Ls.foldl (fun v l => l.foldl (step x) v) init
        = Ls.flatten.foldl (step x) init := by
  intro Ls
  induction Ls with
  | nil => intro init; simp
  | cons l rest ih =>
      intro init
      simp only [List.foldl_cons, List.flatten_cons]
      rw [ih, List.foldl_append]

/-- **分层值表 = 扁平（层拼接）值表**。 -/
theorem layerVals_eq {n s : Nat} (x : List Bool) (Ls : List (List (GC n s))) :
    layerVals x Ls = flatVals x Ls.flatten := by
  simp only [layerVals, flatVals]
  exact layerVals_gen x Ls []

/-- **扁平化不改变函数**（本文件的枢纽）。 -/
theorem layerEval_eq_flatEval {n s : Nat} (x : List Bool)
    (Ls : List (List (GC n s))) :
    layerEval x Ls = flatEval x Ls.flatten := by
  simp only [layerEval, flatEval, layerVals_eq]

/-! ## §3 可算性：分层 ⊆ 扁平 -/

/-- `size ≤ s`、`depth ≤ d` 的分层电路能算出的函数。 -/
def ComputableLayered (n s d : Nat) (f : Fin (2 ^ n) → Bool) : Prop :=
  ∃ Ls : List (List (GC n s)),
    Ls.length ≤ d + 1 ∧ (Ls.map List.length).sum ≤ s ∧
    f = fun i => layerEval (bitsOf n i.val) Ls

/-- `size ≤ s` 的扁平电路能算出的函数（输出取最后一个门）。 -/
def ComputableFlatLe (n s : Nat) (f : Fin (2 ^ n) → Bool) : Prop :=
  ∃ gs : List (GC n s),
    gs.length ≤ s ∧ f = fun i => flatEval (bitsOf n i.val) gs

/-- **分层可算 ⇒ 扁平可算**：把层拍平，函数不变，规模不变。 -/
theorem layered_to_flatLe {n s d : Nat} {f : Fin (2 ^ n) → Bool}
    (hf : ComputableLayered n s d f) : ComputableFlatLe n s f := by
  obtain ⟨Ls, -, hsz, rfl⟩ := hf
  refine ⟨Ls.flatten, ?_, ?_⟩
  · rw [List.length_flatten]; exact hsz
  · funext i; exact layerEval_eq_flatEval (bitsOf n i.val) Ls

/-! ## §4 扁平电路的计数上界（**与 d 无关**） -/

/-- 扁平码空间：门数 `m ≤ s`，每门从 `GC n s` 里挑。`Fin m.val → GC n s` 是长度 `m` 的门表。 -/
abbrev FlatCodeLe (n s : Nat) : Type :=
  Sigma (fun m : Fin (s + 1) => Fin m.val → GC n s)

/-- 码的求值（门表由 `ofFn` 还原成列表）。 -/
def evalFlatCode {n s : Nat} (c : FlatCodeLe n s) (x : List Bool) : Bool :=
  flatEval x (List.ofFn c.2)

/-- 码空间大小：`Σ_{m=0}^{s} K(n,s)^m`。 -/
theorem card_FlatCodeLe (n s : Nat) :
    Fintype.card (FlatCodeLe n s) = ∑ m : Fin (s + 1), GK n s ^ m.val := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [Fintype.card_fun, card_GC, Fintype.card_fin]

/-- `K > 0`（天花板定理要用）。 -/
theorem GK_pos (n s : Nat) : 0 < GK n s := by
  rw [GK_eq]; positivity

/-- **计数上界**：`≤ (s+1)·K(n,s)^s`。左边只有 `s`、`K`，**没有 `d`**。 -/
theorem card_FlatCodeLe_le (n s : Nat) :
    Fintype.card (FlatCodeLe n s) ≤ (s + 1) * GK n s ^ s := by
  rw [card_FlatCodeLe]
  calc ∑ m : Fin (s + 1), GK n s ^ m.val
      ≤ ∑ _m : Fin (s + 1), GK n s ^ s := by
        refine Finset.sum_le_sum ?_
        intro m _
        exact Nat.pow_le_pow_right (GK_pos n s) (by omega)
    _ = (s + 1) * GK n s ^ s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp

/-- 把门表 `gs`（长度 ≤ s）打成码：`⟨长度, 成员函数⟩`。 -/
def encodeFlat {n s : Nat} (gs : List (GC n s)) (h : gs.length ≤ s) : FlatCodeLe n s :=
  ⟨⟨gs.length, by omega⟩, fun k => gs.get k⟩

/-- 打包/还原往返：`evalFlatCode (encodeFlat gs) = flatEval gs`。 -/
theorem evalFlatCode_encode {n s : Nat} (gs : List (GC n s)) (h : gs.length ≤ s)
    (x : List Bool) :
    evalFlatCode (encodeFlat gs h) x = flatEval x gs := by
  simp only [evalFlatCode, encodeFlat, List.ofFn_get]

/-! ## §5 主定理：鸽笼（界里没有 d） -/

/-- **主定理（扁平版，无任何假设，除可判定的数值不等式）**：
    若 `(s+1)·K(n,s)^s < 2^(2^n)`，则存在 `n` 变量函数，任何 `size ≤ s` 的扁平电路都算不出来。 -/
theorem exists_hard_flatLe (n s : Nat)
    (h : (s + 1) * GK n s ^ s < 2 ^ (2 ^ n)) :
    ∃ f : Fin (2 ^ n) → Bool, ¬ ComputableFlatLe n s f := by
  by_contra hnot
  have hcov : ∀ f : Fin (2 ^ n) → Bool, ComputableFlatLe n s f := by
    intro f; by_contra hf; exact hnot ⟨f, hf⟩
  have hsurj : Function.Surjective
      (fun c : FlatCodeLe n s => fun i : Fin (2 ^ n) => evalFlatCode c (bitsOf n i.val)) := by
    intro f
    obtain ⟨gs, hlen, hf⟩ := hcov f
    refine ⟨encodeFlat gs hlen, ?_⟩
    rw [hf]
    funext i
    exact evalFlatCode_encode gs hlen (bitsOf n i.val)
  have hle := Fintype.card_le_of_surjective _ hsurj
  rw [card_bool_funs] at hle
  have h2 := card_FlatCodeLe_le n s
  omega

/-- **同一个不等式，对任意深度都给出难函数**（`d` 不进界）。 -/
theorem exists_hard_depth_d (n s d : Nat)
    (h : (s + 1) * GK n s ^ s < 2 ^ (2 ^ n)) :
    ∃ f : Fin (2 ^ n) → Bool, ¬ ComputableLayered n s d f := by
  obtain ⟨f, hf⟩ := exists_hard_flatLe n s h
  exact ⟨f, fun hc => hf (layered_to_flatLe hc)⟩

/-- **`counting_blind_to_depth`（本轮的真结论，一条否定式）**：

    只要那条数值不等式对 `(n,s)` 成立，它对**每一个**深度预算 `d` 都给出同一个保证：
    存在函数，任何 `depth ≤ d`、`size ≤ s` 的电路都算不出来。
    ⇒ **加深深度对计数法完全无影响**：没有哪个 `d` 能救活一个失败的不等式。 -/
theorem counting_blind_to_depth (n s : Nat)
    (h : (s + 1) * GK n s ^ s < 2 ^ (2 ^ n)) :
    ∀ d, ∃ f : Fin (2 ^ n) → Bool, ¬ ComputableLayered n s d f :=
  fun d => exists_hard_depth_d n s d h

/-- 非空性：空分层电路算常函数 `false`，所以「算不出来」不是关于空集的废话。 -/
theorem computableLayered_false (n s d : Nat) :
    ComputableLayered n s d (fun _ => false) := by
  refine ⟨[], by simp, by simp, ?_⟩
  funext i
  simp [layerEval, layerVals]

/-! ## §6 天花板：`s < 2^n`，与 `d` 无关 -/

/-- `K(n,s) ≥ 2`。 -/
theorem GK_ge_two (n s : Nat) : 2 ≤ GK n s := by
  rw [GK_eq]
  have hs : 2 ≤ s + 6 := by omega
  have hq : 1 ≤ (n + s + 1) ^ 2 := by
    have h1 : 1 ≤ n + s + 1 := by omega
    have := Nat.mul_le_mul h1 h1
    simpa [pow_two] using this
  calc 2 = 2 * 1 := by norm_num
    _ ≤ (s + 6) * (n + s + 1) ^ 2 := Nat.mul_le_mul hs hq

/-- **天花板不随深度移动**：`s ≥ 2^n` 时前提对**所有** `d` 都必假。 -/
theorem counting_ceiling_indep_depth (n s : Nat) (hs : 2 ^ n ≤ s) :
    ∀ d : Nat, ¬ ((s + 1) * GK n s ^ s < 2 ^ (2 ^ n)) := by
  intro d h
  have hK : 2 ≤ GK n s := GK_ge_two n s
  have h1 : 2 ^ s ≤ GK n s ^ s := Nat.pow_le_pow_left hK s
  have h2 : 2 ^ (2 ^ n) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have h3 : GK n s ^ s ≤ (s + 1) * GK n s ^ s := by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ (by omega : 0 < s + 1)
  omega

/-! ## §7 具体实例：`(n,s) = (5,3)`

`K(5,3) = 729`；`(3+1)·729³ = 4·387 420 489 = 1 549 681 956 < 2³² = 4 294 967 296`。
⇒ 存在 5 变量函数，**任何深度** `d`、`size ≤ 3` 的电路都算不出来。 -/

/-- `K(5,3) = 729`。 -/
theorem GK_5_3 : GK 5 3 = 729 := by norm_num [GK]

/-- **具体下界（对每个 `d`）**：存在 5 变量函数，`depth ≤ d`、`size ≤ 3` 的电路都算不出来。 -/
theorem hard_depth_5_3 (d : Nat) : ∃ f : Fin 32 → Bool, ¬ ComputableLayered 5 3 d f :=
  exists_hard_depth_d 5 3 d (by norm_num [GK])

/-- 例：`n = 5` 时，`s ≥ 32 = 2^5` 处前提对**一切** `d` 必假。 -/
theorem dies_at_32_all_depth (d : Nat) :
    ¬ ((32 + 1) * GK 5 32 ^ 32 < 2 ^ (2 ^ 5)) :=
  counting_ceiling_indep_depth 5 32 (by norm_num) d

/-! ## §8 `#eval`：n=5, s=3, d=1..4

两列并排：**(A)** 鸽笼用的 d-free 界 `(s+1)·K^s`（对每个 `d` 都相同）；
**(B)** 真实的分层电路码数（按层数精确数：`Σ_{m≤s} (把 m 门切成 k+1 段非负整数的方案数)·K^m`，`k=0..d`）。
真实码数随 `d` 增长，但**始终压在同一个 d-free 界 `(A)` 之下** —— 这正是「加深深度没用」的数值形态。 -/

-- (A) d-free 界：对 d=1..4 完全相同；与 2^32 对照（true = 不等式成立，计数法可用）
#eval (List.range 4).map (fun d =>
  let bound := (3 + 1) * GK 5 3 ^ 3
  (d + 1, bound, 2 ^ (2 ^ 5), decide (bound < 2 ^ (2 ^ 5))))

-- (B) 真实分层码数（允许空层，**会随 d 增长**）vs 扁平码数（进鸽笼的对象，**与 d 无关**）。
-- 真实分层码数可以超过 d-free 界，因为大量分层码扁平化后**坍缩到同一个扁平码**——
-- 这正是「层只是记账」的数值形态：鸽笼数的是扁平码（= 函数上界），不是分层写法。
#eval (List.range 4).map (fun d =>
  let s := 3; let K := GK 5 3
  let exact := (List.range (s + 1)).foldl (fun acc m =>
    acc + (List.range (d + 1)).foldl (fun a k => a + Nat.choose (m + k) k) 0 * K ^ m) 0
  let flat := (List.range (s + 1)).foldl (fun a m => a + K ^ m) 0
  (d + 1, exact, flat, decide (flat ≤ (s + 1) * K ^ s)))

-- K(5,3)、单门选项数因子、以及 (s+1)*K^s 的字面值
#eval (GK 5 3, 3 + 1, (3 + 1) * GK 5 3 ^ 3, 2 ^ (2 ^ 5))

end DepthCounting
end PvsNP
