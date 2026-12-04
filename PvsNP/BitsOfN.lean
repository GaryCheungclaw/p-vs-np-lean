/-
# R6 · 位重建：`bitsOf` / `ofBits` 与 `Fin (2^m) ≃ (Fin m → Bool)`

`PvsNP/EngineWiring.lean` 里 `SuccSATCorrect` 归结为一条位重建引理：
给定 `n` 的低 `m` 位（`List Bool`）要能无损重建出 `0..2^m-1` 的全部索引，
即 `Fin (2^m) ≃ (Fin m → Bool)`。

本文件只提供这一块**自足**的齿轮（不依赖仓库其它文件）：

* `bitsOf m x`：`x` 的低 `m` 位，**LSB 在前**（第 `j` 位 = `x / 2^j % 2`）。
* `ofBits v`：LSB 在前的布尔串解释成自然数（Horner 展开）。
* `ofBits_bitsOf` / `bitsOf_ofBits`：两条互逆引理。
* `finEquivBool m : Fin (2^m) ≃ (Fin m → Bool)`：集合版双射。

零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import Mathlib.Tactic
import Mathlib.Data.List.OfFn

set_option autoImplicit false

namespace PvsNP
namespace BitsOfN

/-! ## §1 定义 -/

/-- `x` 的低 `m` 位，**LSB 在前**：第 `j` 位 = `x / 2^j % 2`。 -/
def bitsOf (m : ℕ) (x : ℕ) : List Bool :=
  match m with
  | 0 => []
  | m + 1 => decide (x % 2 = 1) :: bitsOf m (x / 2)

/-- LSB 在前的布尔串解释成自然数：`ofBits [b0,b1,…] = b0 + 2*b1 + 4*b2 + …`。 -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

@[simp] theorem ofBits_nil : ofBits [] = 0 := rfl

@[simp] theorem ofBits_cons (b : Bool) (bs : List Bool) :
    ofBits (b :: bs) = (if b then 1 else 0) + 2 * ofBits bs := rfl

theorem bitsOf_length (m x : ℕ) : (bitsOf m x).length = m := by
  induction m generalizing x with
  | zero => simp [bitsOf]
  | succ m ih => simp [bitsOf, ih]

/-! ## §2 算术核心：截断 `2^(m+1)` 与 `2^m` 的关系 -/

/-- `x % 2^(m+1)` 拆成最低位加两倍的高 `m` 位。 -/
theorem mod_two_pow_succ (m x : ℕ) :
    x % 2 ^ (m + 1) = x % 2 + 2 * (x / 2 % 2 ^ m) := by
  have hr : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hq : x / 2 % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hle : 2 ≤ 2 * 2 ^ m := by
    have := Nat.two_pow_pos m
    nlinarith
  have hx : x = 2 * (x / 2) + x % 2 := by
    have := Nat.div_add_mod x 2
    omega
  rw [pow_succ']
  conv_lhs => rw [hx]
  rw [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (lt_of_lt_of_le hr hle)]
  rw [Nat.mod_eq_of_lt (by nlinarith)]
  omega

/-! ## §3 往返引理 -/

/-- 编码再解码：`ofBits (bitsOf m x) = x % 2^m`（一般式，无需界）。 -/
theorem ofBits_bitsOf_mod (m x : ℕ) : ofBits (bitsOf m x) = x % 2 ^ m := by
  induction m generalizing x with
  | zero => simp [bitsOf, Nat.mod_one]
  | succ m ih =>
    simp only [bitsOf, ofBits_cons, ih]
    rw [mod_two_pow_succ m x]
    have hr : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : x % 2 = 1 <;> simp [h]
    omega

/-- **往返 1**：当 `x < 2^m` 时 `ofBits (bitsOf m x) = x`。 -/
theorem ofBits_bitsOf {m x : ℕ} (hx : x < 2 ^ m) : ofBits (bitsOf m x) = x :=
  (ofBits_bitsOf_mod m x).trans (Nat.mod_eq_of_lt hx)

/-- `ofBits` 的结果落在 `2^length` 以下。 -/
theorem ofBits_lt_two_pow : ∀ (v : List Bool), ofBits v < 2 ^ v.length
  | [] => by simp
  | b :: bs => by
    have ih := ofBits_lt_two_pow bs
    have hb : (if b then 1 else 0) < 2 := by cases b <;> simp
    rw [ofBits_cons, List.length_cons, pow_succ']
    nlinarith

/-- 解码再编码（长度形式）。 -/
theorem bitsOf_ofBits_length : ∀ (v : List Bool), bitsOf v.length (ofBits v) = v
  | [] => rfl
  | b :: bs => by
    have ih := bitsOf_ofBits_length bs
    show bitsOf (bs.length + 1) (ofBits (b :: bs)) = b :: bs
    rw [show bitsOf (bs.length + 1) (ofBits (b :: bs))
        = decide (ofBits (b :: bs) % 2 = 1) :: bitsOf bs.length (ofBits (b :: bs) / 2) from rfl,
      ofBits_cons]
    have hb : (if b then 1 else 0) < 2 := by cases b <;> simp
    have h1 : ((if b then 1 else 0) + 2 * ofBits bs) / 2 = ofBits bs := by omega
    have h2 : ((if b then 1 else 0) + 2 * ofBits bs) % 2 = (if b then 1 else 0) % 2 := by omega
    rw [h1, ih, h2]
    cases b <;> simp

/-- **往返 2**：长度恰为 `m` 的布尔串，解码再编码还原。 -/
theorem bitsOf_ofBits (v : List Bool) (m : ℕ) (hv : v.length = m) :
    bitsOf m (ofBits v) = v := by
  subst hv
  exact bitsOf_ofBits_length v

/-! ## §4 集合版双射 `Fin (2^m) ≃ (Fin m → Bool)` -/

/-- `getD` 在下标合法时就是 `l[n]`（本地副本，避免依赖未构建的 `List.GetD`）。 -/
theorem getD_getElem (l : List Bool) {n : ℕ} (hn : n < l.length) :
    l.getD n false = l[n] := by
  simp [List.getD, List.getElem?_eq_getElem hn]

/-- `ofFn (getD …)` 还原原表（长度形式）。 -/
theorem ofFn_getD_eq_length (l : List Bool) :
    List.ofFn (fun j : Fin l.length => l.getD j.val false) = l := by
  apply Eq.trans _ (List.ofFn_get l)
  rw [List.ofFn_inj]
  funext j
  exact getD_getElem l j.isLt

/-- `bitsOf m x` 的 `ofFn (getD …)` 还原（集合版交给 §4 用）。 -/
theorem ofFn_getD_bitsOf (m x : ℕ) :
    List.ofFn (fun j : Fin m => (bitsOf m x).getD j.val false) = bitsOf m x := by
  rw [List.ofFn_congr (bitsOf_length m x).symm]
  exact ofFn_getD_eq_length _

/-- `Fin (2^m)` 与 `Fin m → Bool` 的双射：整数 ↔ 其低 `m` 位（LSB 在前）。 -/
def finEquivBool (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) where
  toFun x := fun j => (bitsOf m x.val).getD j.val false
  invFun f := ⟨ofBits (List.ofFn f), by
    have h := ofBits_lt_two_pow (List.ofFn f)
    simpa using h⟩
  left_inv x := by
    apply Fin.ext
    show ofBits (List.ofFn (fun j : Fin m => (bitsOf m x.val).getD j.val false)) = x.val
    rw [ofFn_getD_bitsOf]
    exact ofBits_bitsOf_mod m x.val |>.trans (Nat.mod_eq_of_lt x.isLt)
  right_inv f := by
    funext j
    show (bitsOf m (ofBits (List.ofFn f))).getD j.val false = f j
    rw [bitsOf_ofBits (List.ofFn f) m (by simp)]
    rw [getD_getElem _ (by simp)]
    simp

/-! ## §5 `#eval` 实测（m = 3，0..7） -/

-- 往返 1：0..7 全部编码再解回，应全 `true`
#eval (List.finRange 8).map (fun x => ofBits (bitsOf 3 x.val) == x.val)

-- 编码结果本身（LSB 在前）
#eval (List.finRange 8).map (fun x => (finEquivBool 3).toFun ⟨x.val, by have := x.isLt; omega⟩)

-- 往返 2（集合版）：8 个函数解码再编码应全 `true`
#eval (List.finRange 8).map (fun k =>
  let f : Fin 3 → Bool := fun j => decide (k.val / 2 ^ j.val % 2 = 1)
  let g := (finEquivBool 3).toFun ((finEquivBool 3).invFun f)
  (List.finRange 3).all (fun j => g j == f j))

end BitsOfN
end PvsNP
