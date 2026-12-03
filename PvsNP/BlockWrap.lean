/-
# L15s · 块宽溢出必须归零，不许饱和

只新建本文件 `PvsNP/BlockWrap.lean`，不改任何已有文件。
**纯算术**：不引真机、不跑模拟。零 `sorry` / `admit` / 新 `axiom`。

## 这一卡做了什么

L15n 只证了取模关系（`wrap w k = k % 2^w`，`k < 2^w` 时不丢信息），
但「跑到第 `2^w` 圈会**绕回 0**而不是停在最大值」这件事没有一般性定理，
真机上只做过 `16 % 16 = 0` 这一个点。本卡把它补成一般定理：

1. `wrap_succ`：一格的递推 `wrap w (k+1) = (wrap w k + 1) % 2^w`（模加一步）。
2. `wrap_at_cap`：`0 < w → wrap w (2^w) = 0`（第 `2^w` 圈**归零**，不是饱和）。
3. `wrap_after_cap`：`0 < w → wrap w (2^w + j) = j % 2^w`（绕回后继续按模走）。
4. `not_saturating`：存在 `k = 2^w - 1`，`k` 读回满值、`k+1` 读回 `0`
   （顶到最大值后**下一步就归零**，不是停住）。
5. `wrap_periodic`：`wrap w (k + 2^w) = wrap w k`（周期恰为 `2^w`）。
6. 真机对照 `#eval`：`w=4` 时 `16→0`、`17→1`、`32→0`；
   并证 `(16:ℕ) ≠ 0`——取模读数是 `0`，数本身不是 `0`。
-/

import Mathlib.Tactic

set_option linter.unusedVariables false

namespace PvsNP
namespace BlockWrap

/-! ## §0 基本对象 -/

/-- 写回 `w` 位字段后再读出来的值：取模 `2^w`（进位冲出 `w` 位就被丢掉）。 -/
def wrap (w k : ℕ) : ℕ := k % 2 ^ w

/-! ## §1 模加一步（递推） -/

/-- **验收 1**：`wrap` 走一格的递推关系——「当前读数 +1 再取模」。
    这就是计数器每加一圈做的那一步。 -/
theorem wrap_succ (w k : ℕ) :
    wrap w (k + 1) = (wrap w k + 1) % 2 ^ w := by
  unfold wrap
  rcases Nat.eq_zero_or_pos w with hw | hw
  · -- `w = 0`：`2^0 = 1`，两边取模后都是 `0`
    subst hw
    simp
  · -- `w ≥ 1`：`2^w ≥ 2`，故 `1 % 2^w = 1`
    have h2 : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    have hlt : 1 < 2 ^ w := by omega
    have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt hlt
    rw [Nat.add_mod, h1]

/-! ## §2 到顶归零（关键：不是饱和） -/

/-- **验收 2（核心）**：数到第 `2^w` 圈时读数**归零**。
    `w` 位字段装不下的那一刻整个字节翻回 `0`，而不是停在 `2^w - 1`。 -/
theorem wrap_at_cap (w : ℕ) (hw : 0 < w) : wrap w (2 ^ w) = 0 := by
  unfold wrap
  have hne : 2 ^ w ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos w)
  exact Nat.mod_self (2 ^ w)

/-- **验收 2（续）**：绕回之后照常按模走：`wrap w (2^w + j) = j % 2^w`。
    既没有卡在 `0`，也没有卡在最大值。 -/
theorem wrap_after_cap (w j : ℕ) (hw : 0 < w) :
    wrap w (2 ^ w + j) = j % 2 ^ w := by
  unfold wrap
  rw [Nat.add_mod]
  have hne : 2 ^ w ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos w)
  rw [Nat.mod_self, Nat.zero_add, Nat.mod_mod]

/-- **验收 3（饱和的否定）**：存在一个 `k`，读到满值 `2^w - 1`，
    而下一步 `k+1` **立刻归零**——是绕回，不是饱和。
    取 `k = 2^w - 1`：`0 < w` 保证 `2^w ≥ 2`，所以 `k < 2^w`。 -/
theorem not_saturating (w : ℕ) (hw : 0 < w) :
    ∃ k, k < 2 ^ w ∧ wrap w k = 2 ^ w - 1 ∧ wrap w (k + 1) = 0 := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  refine ⟨2 ^ w - 1, by omega, ?_, ?_⟩
  · -- 满值还在 `w` 位内，读回自己
    unfold wrap
    exact Nat.mod_eq_of_lt (by omega)
  · -- `(2^w - 1) + 1 = 2^w`，再套 `wrap_at_cap`
    have hk : 2 ^ w - 1 + 1 = 2 ^ w := by omega
    rw [hk]
    exact wrap_at_cap w hw

/-- **验收 4（周期）**：读数以 `2^w` 为周期——加一圈回到同一个读数。 -/
theorem wrap_periodic (w k : ℕ) (hw : 0 < w) :
    wrap w (k + 2 ^ w) = wrap w k := by
  unfold wrap
  rw [Nat.add_mod]
  have hne : 2 ^ w ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos w)
  rw [Nat.mod_self, Nat.add_zero, Nat.mod_mod]

/-! ## §3 真机对照（`#eval`）+ 数字不许混 -/

/-- 真机对照 1：`w = 4` 数到 `16` 读回 `0`（绕回）。 -/
theorem wrap4_16 : wrap 4 16 = 0 := by decide

/-- 真机对照 2：`w = 4` 时 `17` 读回 `1`（绕回后继续按模走）。 -/
theorem wrap4_17 : wrap 4 17 = 1 := by decide

/-- 真机对照 3：`w = 4` 时 `32` 读回 `0`（整整两圈）。 -/
theorem wrap4_32 : wrap 4 32 = 0 := by decide

/-- 真机对照 4：`w = 4` 满值 `15` 读回 `15`，下一步读回 `0`（不饱和的具体点）。 -/
theorem wrap4_cap : wrap 4 15 = 15 ∧ wrap 4 16 = 0 := by decide

/-- 🔴 数字上的红线：取模读数是 `0`，但**数本身不是 `0`**。
    把 `16 % 16 = 0` 读成 `16 = 0` 是假命题，这里显式否定它。 -/
theorem sixteen_ne_zero : (16 : ℕ) ≠ 0 := by decide

/-- 对照写清：`16 % 16 = 0` **且** `16 ≠ 0`，两件事同时成立、互不矛盾。 -/
theorem sixteen_wrap_and_nonzero : (16 : ℕ) % 16 = 0 ∧ (16 : ℕ) ≠ 0 := by
  refine ⟨by norm_num, by decide⟩

/- 真机读数（`#eval`）：`w = 4` 时 `16→0`、`17→1`、`32→0`。 -/
#eval wrap 4 16   -- 期望 0
#eval wrap 4 17   -- 期望 1
#eval wrap 4 32   -- 期望 0
#eval (16 : ℕ)    -- 期望 16（不是 0）

/-! ## §4 公理表 -/

#print axioms wrap_succ
#print axioms wrap_at_cap
#print axioms wrap_after_cap
#print axioms not_saturating
#print axioms wrap_periodic
#print axioms sixteen_ne_zero

end BlockWrap
end PvsNP
