import PvsNP.TapeL5g

/-!
# L5u · 定长二进制码 `code` / `codeVal`

交接卡：`CARD_L5u_定长码.md`。依赖 `TapeL5g`（`LSym`、`data n`）；
对照参考 `Unary`（变长一元码）。

`Unary.un` 是**变长**（`n` 枚 `st 0`），而 `WriteStateTM` 的覆盖语义是**定宽**：
每个数字占正好 `k` 格。本文件给出定长码、往返定理与定宽拼接单射。

## 位序（务必记住）

`code k n` 的第 `i` 项（`0 ≤ i < k`）是 `n / 2^i % 2`，即 `n` 的第 `i` **位**，所以

```
code k n = [b₀, b₁, …, b_{k-1}],     b_i = n / 2^i % 2
```

**低位在前**（`b₀` 是最低位）。这与 `FixedStateBlock.stateBlock` 的递归形状一致
（那里每步取 `k % 2`，再对 `k / 2` 递归；见 `code_eq_codeR`）。

## `codeVal` 的聚合方向与畸形输入

`codeVal` 从**尾部**往头部做 Horner 折叠：

```
codeVal []          = 0
codeVal (s :: rest) = codeVal rest * 2 + symVal s
```

⇒ `codeVal [b₀,…,b_{k-1}] = Σ_i b_i · 2^i`。

**畸形输入的行为**：`symVal` 只认 `data b ↦ b`，其余记号
（`markL / markH / markR / markS / st`）一律记 **0** —— 不报错、不返回 `Option`。
因此 `codeVal` 在**任意** `List LSym` 上全定义（total），但只有 `data` 串上的值
有编码意义；结构记号混进来会被当成 0 位（见文末 `codeVal [markL, data 1]` 小测）。

## 与卡的微小差异

卡的 `code_app_inj` 写的是**无界**的 `a b a' b'`。但 `code k` 只在 `[0, 2^k)`
上单射：`code k (n + 2^k) = code k n`（定宽截断，见 §4），
所以无界版本**是假命题**（`k = 3` 时 `code 3 0 = code 3 8`）。
这里给带界的正确版本（§3c），§4 给出无界反例。

判据：零 `sorry` / 零 `admit` / 零新 axiom / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace Code

open PvsNP.TapeL5g

/-! ## 1. 定义 -/

/-- 定长二进制码：宽度 `k`，第 `i` 位（`0 ≤ i < k`）是 `n / 2^i % 2`，**低位在前**。 -/
def code (k n : ℕ) : List LSym := (List.range k).map (fun i => LSym.data (n / 2 ^ i % 2))

/-- 单个记号当「数字」：`data b ↦ b`，其余结构记号按 `0`（畸形输入不报错）。 -/
def symVal : LSym → ℕ
  | .data b => b
  | _ => 0

/-- 反向聚合（尾部起 Horner）：`[b₀,…,b_{k-1}] ↦ Σ b_i·2^i`。畸形记号按 0。 -/
def codeVal : List LSym → ℕ
  | [] => 0
  | s :: rest => codeVal rest * 2 + symVal s

/-- 与 `code` **逐位等价**、但便于归纳的递归版：
每步取 `n % 2`，再对 `n / 2` 递归（同 `FixedStateBlock.stateBlock` 的形状）。 -/
def codeR : ℕ → ℕ → List LSym
  | 0, _ => []
  | k + 1, n => LSym.data (n % 2) :: codeR k (n / 2)

/-! ## 2. `code` 与递归版一致 -/

/-- 右移一位对位编号的影响：`n / 2^(i+1) = (n / 2) / 2^i`。 -/
theorem div_pow_succ (n i : ℕ) : n / 2 ^ (i + 1) = n / 2 / 2 ^ i := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]

/-- 定长码 = 递归版（`code` 的第 i 位正是递归版第 i 步取的 `n % 2`）。 -/
theorem code_eq_codeR : ∀ (k n : ℕ), code k n = codeR k n
  | 0, n => by simp [code, codeR]
  | k + 1, n => by
      have ih := code_eq_codeR k (n / 2)
      rw [codeR, ← ih]
      simp only [code, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply]
        rw [div_pow_succ n i]

/-! ## 3. 基本定理：长度、单射、往返 -/

/-- 递归版长度恒为宽度。 -/
theorem codeR_length : ∀ (k n : ℕ), (codeR k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [codeR, codeR_length k (n / 2)]

/-- **`code_length`**：定长码长度恒为 `k`（与数值无关 —— 这就是「定宽」）。 -/
theorem code_length (k n : ℕ) : (code k n).length = k := by
  rw [code_eq_codeR]; exact codeR_length k n

/-- 递归版在 `[0, 2^k)` 上单射：逐位剖开（`n = n % 2 + 2 * (n / 2)`）。 -/
theorem codeR_injective :
    ∀ (k n m : ℕ), n < 2 ^ k → m < 2 ^ k → codeR k n = codeR k m → n = m
  | 0, n, m, hn, hm, _ => by
      simp only [Nat.pow_zero] at hn hm
      omega
  | k + 1, n, m, hn, hm, h => by
      simp only [codeR, List.cons.injEq, LSym.data.injEq] at h
      obtain ⟨hd, ht⟩ := h
      have hn' : n / 2 < 2 ^ k := by
        have h2 : n < 2 ^ k * 2 := by simpa [Nat.pow_succ] using hn
        rw [Nat.mul_comm] at h2
        exact Nat.div_lt_of_lt_mul h2
      have hm' : m / 2 < 2 ^ k := by
        have h2 : m < 2 ^ k * 2 := by simpa [Nat.pow_succ] using hm
        rw [Nat.mul_comm] at h2
        exact Nat.div_lt_of_lt_mul h2
      have hq : n / 2 = m / 2 := codeR_injective k (n / 2) (m / 2) hn' hm' ht
      calc n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
        _ = m % 2 + 2 * (m / 2) := by rw [hd, hq]
        _ = m := Nat.mod_add_div m 2

/-- **`code_injective`**：`n, m < 2^k` 且码字相同 ⇒ `n = m`。 -/
theorem code_injective (k n m : ℕ) (hn : n < 2 ^ k) (hm : m < 2 ^ k)
    (h : code k n = code k m) : n = m := by
  simp only [code_eq_codeR] at h
  exact codeR_injective k n m hn hm h

/-! ## 3b. 聚合：`codeVal` 把位串还原成数值 -/

/-- 位拼接恒等式：`(n / 2 % 2^k) * 2 + n % 2 = n % 2^(k+1)`
（右移一位的商是 `n / 2`，最低位 `n % 2` 接在最右边）。 -/
theorem mod_two_pow_succ (n k : ℕ) : n / 2 % 2 ^ k * 2 + n % 2 = n % 2 ^ (k + 1) := by
  have hb : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have ha : n / 2 % 2 ^ k < 2 ^ k := Nat.mod_lt _ hk
  have hA : n / 2 % 2 ^ k ≤ 2 ^ k - 1 := by omega
  have hlt : 2 * (n / 2 % 2 ^ k) + n % 2 < 2 * 2 ^ k := by
    have h1 : 2 * (n / 2 % 2 ^ k) ≤ 2 * (2 ^ k - 1) := Nat.mul_le_mul_left 2 hA
    omega
  have hbig : 2 * (n / 2) % (2 * 2 ^ k) = 2 * (n / 2 % 2 ^ k) :=
    Nat.mul_mod_mul_left 2 (n / 2) (2 ^ k)
  calc n / 2 % 2 ^ k * 2 + n % 2
      = 2 * (n / 2 % 2 ^ k) + n % 2 := by rw [Nat.mul_comm (n / 2 % 2 ^ k) 2]
    _ = 2 * (n / 2) % (2 * 2 ^ k) + n % 2 := by rw [hbig]
    _ = (2 * (n / 2) % (2 * 2 ^ k) + n % 2) % (2 * 2 ^ k) := by
        have hX : 2 * (n / 2) % (2 * 2 ^ k) + n % 2 < 2 * 2 ^ k := by
          rw [hbig]; exact hlt
        exact (Nat.mod_eq_of_lt hX).symm
    _ = (2 * (n / 2) + n % 2) % (2 * 2 ^ k) := by rw [Nat.mod_add_mod]
    _ = n % (2 * 2 ^ k) := by
        rw [show 2 * (n / 2) + n % 2 = n from by rw [Nat.add_comm, Nat.mod_add_div]]
    _ = n % 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]

/-- `codeVal` 回收递归版：不定宽时结果是 `n % 2^k`（高位被截）。 -/
theorem codeVal_codeR : ∀ (k n : ℕ), codeVal (codeR k n) = n % 2 ^ k
  | 0, n => by simp [codeR, codeVal, Nat.mod_one]
  | k + 1, n => by
      rw [codeR, codeVal, codeVal_codeR k (n / 2)]
      exact mod_two_pow_succ n k

/-- **`codeVal_code`**：界内往返 —— `n < 2^k` 时解码复原。 -/
theorem codeVal_code (k n : ℕ) (hn : n < 2 ^ k) : codeVal (code k n) = n := by
  simp only [code_eq_codeR]
  rw [codeVal_codeR, Nat.mod_eq_of_lt hn]

/-! ## 3c. 定宽拼接单射

宽度定长 ⇒ 两个 `k` 格码字连排后，第 `k` 格处切分是**唯一**的（不存在 `un` 那种
`un 1 ++ un 2 = un 3` 的前缀歧义）。用 `List.append_inj` + `code_length` 直接切。
注意：拼接单射只在**界内**成立（`code k` 在 `[0, 2^k)` 上单射），见文件头的说明。 -/

/-- **`code_app_inj`**：界内两段定宽码连排，左端切分唯一。 -/
theorem code_app_inj (k a b a' b' : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (ha' : a' < 2 ^ k) (hb' : b' < 2 ^ k)
    (h : code k a ++ code k b = code k a' ++ code k b') : a = a' ∧ b = b' := by
  have hlen : (code k a).length = (code k a').length := by
    rw [code_length, code_length]
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  exact ⟨code_injective k a a' ha ha' h1, code_injective k b b' hb hb' h2⟩

/-! ## 4. 溢出（可选）：定宽截断

`n ≥ 2^k` 时高位被截掉：`code k (n + 2^k) = code k n`。
证明走递归版：`2^(k+1) = 2^k * 2` 是偶数，不影响最低位；
右移一位后商正好加 `2^k`，归纳假设收口。 -/

/-- `(n + 2^(k+1)) % 2 = n % 2`（高位是偶数，不影响最低位）。 -/
theorem add_pow_mod_two (n k : ℕ) : (n + 2 ^ (k + 1)) % 2 = n % 2 := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.add_mul_mod_self_left]

/-- `(n + 2^(k+1)) / 2 = n / 2 + 2^k`。 -/
theorem add_pow_div_two (n k : ℕ) : (n + 2 ^ (k + 1)) / 2 = n / 2 + 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.add_mul_div_left n (2 ^ k) (y := 2) (by decide)]

/-- 递归版加 `2^k` 不变（定宽截断）。 -/
theorem codeR_add_two_pow : ∀ (k n : ℕ), codeR k (n + 2 ^ k) = codeR k n
  | 0, n => by simp [codeR]
  | k + 1, n => by
      simp only [codeR]
      rw [add_pow_mod_two, add_pow_div_two, codeR_add_two_pow k (n / 2)]

/-- **`code_add_two_pow`**：定宽码周期 `2^k` —— 加 `2^k` 不改变码字。 -/
theorem code_add_two_pow (k n : ℕ) : code k (n + 2 ^ k) = code k n := by
  simp only [code_eq_codeR]
  exact codeR_add_two_pow k n

/-! ## 5. 小测：`k = 3` 全覆盖（`decide`，不用 `native_decide`）

`code 3 n` 的位序被钉死为「低位在前」；0..7 全部往返；
界内两两不等价（与数值等价性一致）；8 起溢出截断；
畸形输入（结构记号混入）按 0 计、不报错。 -/

/-- 位序：`5 = 101₂` ⇒ `code 3 5 = [1, 0, 1]`（低位在前）。 -/
example : code 3 5 = [LSym.data 1, LSym.data 0, LSym.data 1] := by decide

/-- 全 1：`7 = 111₂`。 -/
example : code 3 7 = [LSym.data 1, LSym.data 1, LSym.data 1] := by decide

example : codeVal (code 3 0) = 0 := by decide
example : codeVal (code 3 1) = 1 := by decide
example : codeVal (code 3 2) = 2 := by decide
example : codeVal (code 3 3) = 3 := by decide
example : codeVal (code 3 4) = 4 := by decide
example : codeVal (code 3 5) = 5 := by decide
example : codeVal (code 3 6) = 6 := by decide
example : codeVal (code 3 7) = 7 := by decide

/-- 0..7 的单行全覆盖往返（同一份 `decide` 可核）。 -/
example :
    List.all (List.range 8) (fun n => decide (codeVal (code 3 n) = n)) = true := by
  decide

/-- 0..7 两两：码字相等 ⇔ 数值相等（界内单射 + 长度一致）。 -/
example :
    List.all (List.range 8) (fun n => List.all (List.range 8)
      (fun m => decide (code 3 n = code 3 m) == decide (n = m))) = true := by
  decide

/-- 溢出：`8 = 2^3`，高位被截 ⇒ 与 `0` 同码。 -/
example : code 3 8 = code 3 0 := by decide
example : code 3 9 = code 3 1 := by decide
/-- 溢出时往返不再复原（只回收低 3 位）。 -/
example : codeVal (code 3 8) = 0 := by decide

/-- 畸形输入：`markL` 按 0 位计，不报错。 -/
example : codeVal [LSym.markL, LSym.data 1] = 2 := by decide
/-- 畸形输入：`st` 也按 0 位计。 -/
example : codeVal [LSym.data 1, LSym.st 5] = 1 := by decide
/-- 空串聚合为 0。 -/
example : codeVal ([] : List LSym) = 0 := by decide
/-- 宽度 0：所有数同码（空串），长度 0。 -/
example : code 0 12345 = [] := by decide

/-! ## 6. 公理表 -/

#print axioms PvsNP.Code.code_length
#print axioms PvsNP.Code.code_injective
#print axioms PvsNP.Code.codeVal_code
#print axioms PvsNP.Code.code_app_inj
#print axioms PvsNP.Code.code_add_two_pow

end Code
end PvsNP
