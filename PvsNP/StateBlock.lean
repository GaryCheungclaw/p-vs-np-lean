import PvsNP.Code

/-!
# L5z · 状态区定长块 `stateBlock`（方案 C 的地基）

交接卡：`CARD_L5z_状态块.md`。

`TapeL5g.encode` 的状态区是**单个** `st c.st`（`st n` 载任意自然数），而
`Unary.cmpSt_accept_un` 的假设是「状态区 = `un n`」（`n` 枚 `st 0`）。
机器只能逐格比**有限符号**，不能比裸自然数，所以状态必须编码成一条**定长**符号串。

本文件把状态区钉成 **`k` 位定长块**：

```
stateBlock k n = [st b₀, st b₁, …, st b_{k-1}],   bᵢ = n / 2^i % 2
```

- 位序与 `Code.code` **完全一致**（低位在前），见 `stateBlock_eq_map_code`；
- 块长恒为 `k`（`stateBlock_length`），与数值无关 —— 状态一变时磁带区**不搬家**；
- 界内 `n < 2^k` 可逆（`stateBlock_injective` / `stateBlockVal_block`）；
- 畸形输入（不是 `st 0`/`st 1` 的记号混入）返回 `none`（`stateBlockVal_some_iff`）。

## 与 `FixedStateBlock.stateBlock` 的区别

`PvsNP/FixedStateBlock.lean` 里也有一个 `stateBlock : ℕ → ℕ → List Sym`（S2-N86 线，
载荷是 `Sym.data`，服务于通用模拟器的磁带布局）。本文件的 `stateBlock` 载
`LSym.st`，服务于 L5 编码层（`XCfg` / `TapeL5g`），两者类型不同、互不干扰。

## 判据

零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

set_option autoImplicit false

namespace PvsNP
namespace StateBlock

open PvsNP.TapeL5g
open PvsNP.SimStepExact

/-! ## 1. 定义 -/

/-- 把 `data` 载荷换上 `st` 的外壳（只用于对齐 `Code.code` 的位序）。 -/
def liftSt : LSym → LSym
  | LSym.data b => LSym.st b
  | _ => LSym.st 0

/-- **定长状态块**：宽度 `k`，第 `i` 位（`0 ≤ i < k`）是 `n / 2^i % 2`，**低位在前**。

这与 `Code.code` 的形状逐项相同，只是载荷从 `data` 换成 `st`。 -/
def stateBlock (k n : ℕ) : List LSym :=
  (List.range k).map (fun i => LSym.st (n / 2 ^ i % 2))

/-- 与 `stateBlock` 逐位等价、便于归纳的递归版：每步取最低位，再右移一位递归。 -/
def stateBlockR : ℕ → ℕ → List LSym
  | 0, _ => []
  | k + 1, n => LSym.st (n % 2) :: stateBlockR k (n / 2)

/-- 单格状态位：只接受 `st 0` / `st 1`；其余记号（包括 `st n`, `n ≥ 2`）一律 `none`。 -/
def stVal : LSym → Option ℕ
  | LSym.st n => if n ≤ 1 then some n else none
  | _ => none

/-- 状态块解码：从**尾部**往头部做 Horner 折叠，方向与 `Code.codeVal` 一致：

```
stateBlockVal []          = some 0
stateBlockVal (s :: rest) = (stateBlockVal rest).map (fun v => v * 2 + stVal s)
```

（`stVal s = none` 时整串为 `none`。） -/
def stateBlockVal : List LSym → Option ℕ
  | [] => some 0
  | s :: rest =>
      match stVal s with
      | some b => (stateBlockVal rest).map (fun v => v * 2 + b)
      | none => none

/-! ## 2. 长度与递归版一致 -/

/-- 递归版长度恒为宽度。 -/
theorem stateBlockR_length : ∀ (k n : ℕ), (stateBlockR k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [stateBlockR, stateBlockR_length k (n / 2)]

/-- **`stateBlock_length`**：块长恒为 `k`，与数值 `n` 无关。 -/
theorem stateBlock_length (k n : ℕ) : (stateBlock k n).length = k := by
  simp [stateBlock]

/-- 定长版 = 递归版（每一位正是递归版那一步取的 `n % 2`）。 -/
theorem stateBlock_eq_stateBlockR : ∀ (k n : ℕ), stateBlock k n = stateBlockR k n
  | 0, n => by simp [stateBlock, stateBlockR]
  | k + 1, n => by
      have ih := stateBlock_eq_stateBlockR k (n / 2)
      rw [stateBlockR, ← ih]
      simp only [stateBlock, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply]
        rw [Code.div_pow_succ n i]

/-! ## 3. 与 `Code.code` 位序一致（证出来） -/

/-- **位序对齐**：`stateBlock` 就是 `Code.code` 逐位换壳（低位在前，完全同序）。 -/
theorem stateBlock_eq_map_code (k n : ℕ) :
    stateBlock k n = (Code.code k n).map liftSt := by
  simp only [stateBlock, Code.code, List.map_map]
  apply List.map_congr_left
  intro i _
  rfl

/-! ## 4. 界内单射 -/

/-- 递归版在 `[0, 2^k)` 上单射：逐位剖开（`n = n % 2 + 2 * (n / 2)`）。 -/
theorem stateBlockR_injective :
    ∀ (k n m : ℕ), n < 2 ^ k → m < 2 ^ k → stateBlockR k n = stateBlockR k m → n = m
  | 0, n, m, hn, hm, _ => by
      simp only [Nat.pow_zero] at hn hm
      omega
  | k + 1, n, m, hn, hm, h => by
      simp only [stateBlockR, List.cons.injEq, LSym.st.injEq] at h
      obtain ⟨hd, ht⟩ := h
      have hn' : n / 2 < 2 ^ k := by
        have h2 : n < 2 ^ k * 2 := by simpa [Nat.pow_succ] using hn
        rw [Nat.mul_comm] at h2
        exact Nat.div_lt_of_lt_mul h2
      have hm' : m / 2 < 2 ^ k := by
        have h2 : m < 2 ^ k * 2 := by simpa [Nat.pow_succ] using hm
        rw [Nat.mul_comm] at h2
        exact Nat.div_lt_of_lt_mul h2
      have hq : n / 2 = m / 2 := stateBlockR_injective k (n / 2) (m / 2) hn' hm' ht
      calc n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
        _ = m % 2 + 2 * (m / 2) := by rw [hd, hq]
        _ = m := Nat.mod_add_div m 2

/-- **`stateBlock_injective`**：`n, m < 2^k` 且块相同 ⇒ `n = m`。 -/
theorem stateBlock_injective (k n m : ℕ) (hn : n < 2 ^ k) (hm : m < 2 ^ k)
    (h : stateBlock k n = stateBlock k m) : n = m := by
  simp only [stateBlock_eq_stateBlockR] at h
  exact stateBlockR_injective k n m hn hm h

/-! ## 5. 单格状态位 `stVal` 的小引理 -/

@[simp] theorem stVal_st_zero : stVal (LSym.st 0) = some 0 := by simp [stVal]

@[simp] theorem stVal_st_one : stVal (LSym.st 1) = some 1 := by simp [stVal]

/-- `st n` 在 `n ≤ 1` 时解出 `n`。 -/
theorem stVal_st_of_le_one {n : ℕ} (hn : n ≤ 1) : stVal (LSym.st n) = some n := by
  simp [stVal, hn]

/-- `st n` 在 `n ≥ 2` 时被拒。 -/
theorem stVal_st_of_not_le_one {n : ℕ} (hn : ¬ n ≤ 1) : stVal (LSym.st n) = none := by
  simp [stVal, hn]

/-- **`stVal` 的值域就是 `{st 0, st 1}`**（`stVal s = none` 当且仅当不是这两枚）。 -/
theorem stVal_eq_none_iff (s : LSym) :
    stVal s = none ↔ s ≠ LSym.st 0 ∧ s ≠ LSym.st 1 := by
  cases s with
  | data n => simp [stVal]
  | markL => simp [stVal]
  | markH => simp [stVal]
  | markR => simp [stVal]
  | markS => simp [stVal]
  | st n =>
      constructor
      · intro h
        constructor
        · intro h0
          rw [h0] at h
          simp [stVal] at h
        · intro h1
          rw [h1] at h
          simp [stVal] at h
      · intro ⟨h0, h1⟩
        by_cases hn : n ≤ 1
        · have hn' : n = 0 ∨ n = 1 := by omega
          rcases hn' with rfl | rfl
          · exact absurd rfl h0
          · exact absurd rfl h1
        · exact stVal_st_of_not_le_one hn

/-- `stVal s = some b` ⇒ `s` 只能是 `st 0` 或 `st 1`。 -/
theorem stVal_some_eq {s : LSym} {b : ℕ} (h : stVal s = some b) :
    s = LSym.st 0 ∨ s = LSym.st 1 := by
  by_contra hc
  have hc' : s ≠ LSym.st 0 ∧ s ≠ LSym.st 1 := by
    constructor
    · intro h0; exact hc (Or.inl h0)
    · intro h1; exact hc (Or.inr h1)
  have hn : stVal s = none := (stVal_eq_none_iff s).mpr hc'
  rw [hn] at h
  simp at h

/-! ## 6. `stateBlockVal` 的展开与值域刻画 -/

/-- 头部可解时：值 = 尾部值左移一位再接最低位。 -/
theorem stateBlockVal_cons_some {s : LSym} {rest : List LSym} {b v : ℕ}
    (hs : stVal s = some b) (hv : stateBlockVal rest = some v) :
    stateBlockVal (s :: rest) = some (v * 2 + b) := by
  simp [stateBlockVal, hs, hv]

/-- 头部不可解时整串为 `none`。 -/
theorem stateBlockVal_cons_none {s : LSym} {rest : List LSym}
    (hs : stVal s = none) : stateBlockVal (s :: rest) = none := by
  simp [stateBlockVal, hs]

/-- 尾部不可解时整串为 `none`（头部无论好坏）。 -/
theorem stateBlockVal_cons_none_of {s : LSym} {rest : List LSym}
    (hv : stateBlockVal rest = none) : stateBlockVal (s :: rest) = none := by
  cases hs : stVal s
  · simp [stateBlockVal, hs]
  · simp [stateBlockVal, hs, hv]

/-- **`stateBlockVal_some_iff`（值域刻画）**：成功解码 ⇔ 每一位都是 `st 0`/`st 1`。

畸形输入（`data`、结构记号、或 `st n`, `n ≥ 2`）混入 ⇒ `none`。 -/
theorem stateBlockVal_some_iff (l : List LSym) :
    (∃ n, stateBlockVal l = some n) ↔ ∀ s ∈ l, s = LSym.st 0 ∨ s = LSym.st 1 := by
  induction l with
  | nil => simp [stateBlockVal]
  | cons s rest ih =>
      constructor
      · rintro ⟨n, hn⟩
        cases hs : stVal s with
        | none =>
            rw [stateBlockVal_cons_none hs] at hn
            exact absurd hn (by simp)
        | some b =>
            have hmap : stateBlockVal (s :: rest) = (stateBlockVal rest).map (fun v => v * 2 + b) := by
              simp [stateBlockVal, hs]
            rw [hmap] at hn
            cases hv : stateBlockVal rest with
            | none => simp [hv] at hn
            | some v =>
                have hrest : ∀ x ∈ rest, x = LSym.st 0 ∨ x = LSym.st 1 :=
                  ih.mp ⟨v, hv⟩
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact stVal_some_eq hs
                · exact hrest x hx'
      · intro h
        have hs : s = LSym.st 0 ∨ s = LSym.st 1 := h s (by simp)
        have hb : ∃ b, stVal s = some b := by
          rcases hs with rfl | rfl
          · exact ⟨0, stVal_st_zero⟩
          · exact ⟨1, stVal_st_one⟩
        obtain ⟨b, hb⟩ := hb
        have hrest : ∀ x ∈ rest, x = LSym.st 0 ∨ x = LSym.st 1 :=
          fun x hx => h x (by simp [hx])
        obtain ⟨v, hv⟩ := ih.mpr hrest
        exact ⟨v * 2 + b, stateBlockVal_cons_some hb hv⟩

/-- **`stateBlockVal_none_iff`**：`none` ⇔ 存在一枚既非 `st 0` 也非 `st 1` 的记号。 -/
theorem stateBlockVal_none_iff (l : List LSym) :
    stateBlockVal l = none ↔ ∃ s ∈ l, s ≠ LSym.st 0 ∧ s ≠ LSym.st 1 := by
  induction l with
  | nil => simp [stateBlockVal]
  | cons s rest ih =>
      constructor
      · intro h
        cases hs : stVal s with
        | none => exact ⟨s, by simp, stVal_eq_none_iff s |>.mp hs⟩
        | some b =>
            have hmap : stateBlockVal (s :: rest) = (stateBlockVal rest).map (fun v => v * 2 + b) := by
              simp [stateBlockVal, hs]
            rw [hmap] at h
            cases hv : stateBlockVal rest with
            | none =>
                obtain ⟨x, hx, hbad⟩ := ih.mp hv
                exact ⟨x, by simp [hx], hbad⟩
            | some v => simp [hv] at h
      · rintro ⟨x, hx, hbad⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact stateBlockVal_cons_none (stVal_eq_none_iff x |>.mpr hbad)
        · exact stateBlockVal_cons_none_of (ih.mpr ⟨x, hx', hbad⟩)

/-! ## 7. 界内往返（解码复原） -/

/-- **递归版往返**：`n < 2^k` ⇒ `stateBlockVal (stateBlockR k n) = some n`。 -/
theorem stateBlockVal_stateBlockR :
    ∀ (k n : ℕ), n < 2 ^ k → stateBlockVal (stateBlockR k n) = some n
  | 0, n, hn => by
      simp only [Nat.pow_zero] at hn
      have hn0 : n = 0 := by omega
      subst hn0
      rfl
  | k + 1, n, hn => by
      have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
      have hb : stVal (LSym.st (n % 2)) = some (n % 2) :=
        stVal_st_of_le_one (by omega)
      have hn' : n / 2 < 2 ^ k := by
        have h2 : n < 2 ^ k * 2 := by simpa [Nat.pow_succ] using hn
        rw [Nat.mul_comm] at h2
        exact Nat.div_lt_of_lt_mul h2
      rw [stateBlockR,
        stateBlockVal_cons_some hb (stateBlockVal_stateBlockR k (n / 2) hn')]
      have hd : n / 2 * 2 + n % 2 = n := by
        rw [Nat.mul_comm (n / 2) 2]
        exact Nat.div_add_mod n 2
      rw [hd]

/-- **`stateBlockVal_block`**：界内往返 —— 定长块能无损解码回原状态。 -/
theorem stateBlockVal_block (k n : ℕ) (hn : n < 2 ^ k) :
    stateBlockVal (stateBlock k n) = some n := by
  rw [stateBlock_eq_stateBlockR]
  exact stateBlockVal_stateBlockR k n hn

/-! ## 8. `k = 1` 特例：旧的单个 `st n` 表示 -/

/-- `k = 1` 时块就是一个 `st` 位（`st 0` / `st 1`）。 -/
theorem stateBlock_k1 :
    stateBlock 1 0 = [LSym.st 0] ∧ stateBlock 1 1 = [LSym.st 1] := by
  constructor <;> decide

/-- 界内 `n < 2` 时，`k = 1` 的块恰好是单元列表 `[st n]`。 -/
theorem stateBlock_one (n : ℕ) (hn : n < 2) : stateBlock 1 n = [LSym.st n] := by
  interval_cases n <;> decide

/-! ## 9. 替换引理：`encodeSt_v3` / `decodeSt_v3`

把 `TapeL5g.encode` 末尾的 `[markS, st c.st]` 换成 `markS :: stateBlock k c.st`；
解码端按同样宽度 `k` 读出状态块。定理 `decodeSt_v3_encodeSt_v3` 给互逆。 -/

/-- 状态区换成 `k` 位定长块的编码（其余布局与 `TapeL5g.encode` 逐字相同）。 -/
def encodeSt_v3 (k : ℕ) (c : XCfg) : List LSym :=
  .markL :: (c.left.map .data ++ (.markH :: .data c.head :: .markR
    :: (c.right.map .data ++ (.markS :: stateBlock k c.st))))

/-- **与旧表示的关系**：`k = 1` 且 `c.st < 2` 时，`encodeSt_v3` 与旧的
`TapeL5g.encode`（状态区单个 `st c.st`）逐字相同。 -/
theorem encodeSt_v3_k1 (c : XCfg) (hst : c.st < 2) :
    encodeSt_v3 1 c = TapeL5g.encode c := by
  obtain ⟨L, h, R, s⟩ := c
  simp [encodeSt_v3, TapeL5g.encode, stateBlock_one s hst]

mutual

/-- 左段扫描（同 `TapeL5g.parseL`，宽度 `k` 贯穿）。 -/
def parseL_v3 (k : ℕ) (acc : List ℕ) : List LSym → Option XCfg
  | .data n :: rest => parseL_v3 k (acc ++ [n]) rest
  | .markH :: .data h :: .markR :: rest => parseR_v3 k acc h [] rest
  | _ => none

/-- 右段扫描：`markS` 之后读**恰好 `k` 枚** `st 0/st 1`（`stateBlockVal` 解码）。 -/
def parseR_v3 (k : ℕ) (L : List ℕ) (h : ℕ) (acc : List ℕ) : List LSym → Option XCfg
  | .data n :: rest => parseR_v3 k L h (acc ++ [n]) rest
  | .markS :: rest =>
      (stateBlockVal rest).bind (fun s =>
        if rest.length = k then some ⟨L, h, acc, s⟩ else none)
  | _ => none

end

/-- 解码入口：只接受 `markL` 开头；状态区按宽度 `k` 读。 -/
def decodeSt_v3 (k : ℕ) : List LSym → Option XCfg
  | .markL :: rest => parseL_v3 k [] rest
  | _ => none

/-! ### 9.1 扫描段规格（`data` 段原样吃回） -/

theorem parseL_v3_map_data (k : ℕ) (acc : List ℕ) (L : List ℕ) (rest : List LSym) :
    parseL_v3 k acc (L.map LSym.data ++ rest) = parseL_v3 k (acc ++ L) rest := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.cons_append]
    rw [show parseL_v3 k acc (LSym.data a :: (L.map LSym.data ++ rest))
        = parseL_v3 k (acc ++ [a]) (L.map LSym.data ++ rest) from rfl]
    rw [ih]
    simp

theorem parseR_v3_map_data (k : ℕ) (L : List ℕ) (h : ℕ) (acc : List ℕ)
    (R : List ℕ) (rest : List LSym) :
    parseR_v3 k L h acc (R.map LSym.data ++ rest) = parseR_v3 k L h (acc ++ R) rest := by
  induction R generalizing acc with
  | nil => simp
  | cons a R ih =>
    simp only [List.map_cons, List.cons_append]
    rw [show parseR_v3 k L h acc (LSym.data a :: (R.map LSym.data ++ rest))
        = parseR_v3 k L h (acc ++ [a]) (R.map LSym.data ++ rest) from rfl]
    rw [ih]
    simp

/-! ### 9.2 状态块的解码规格 -/

/-- `markS` 后接一个宽度为 `k`、解码为 `s` 的状态块 ⇒ 配置还原。 -/
theorem parseR_v3_state (k : ℕ) (L : List ℕ) (h : ℕ) (acc : List ℕ) (s : ℕ)
    (blk : List LSym) (hblk : stateBlockVal blk = some s) (hlen : blk.length = k) :
    parseR_v3 k L h acc (.markS :: blk) = some ⟨L, h, acc, s⟩ := by
  simp [parseR_v3, hblk, hlen]

/-- **`decodeSt_v3_encodeSt_v3`（替换引理，互逆）**：`c.st < 2^k` 时，
含 `k` 位状态块的编码可无损解码回原配置。 -/
theorem decodeSt_v3_encodeSt_v3 (k : ℕ) (c : XCfg) (hst : c.st < 2 ^ k) :
    decodeSt_v3 k (encodeSt_v3 k c) = some c := by
  obtain ⟨L, h, R, s⟩ := c
  simp only [encodeSt_v3, decodeSt_v3]
  rw [parseL_v3_map_data]
  change parseR_v3 k L h [] (R.map LSym.data ++ (.markS :: stateBlock k s))
    = some ⟨L, h, R, s⟩
  rw [parseR_v3_map_data]
  simpa using parseR_v3_state k L h R s (stateBlock k s)
    (stateBlockVal_block k s hst) (stateBlock_length k s)

/-- 由解码互逆立得编码单射（界内）。 -/
theorem encodeSt_v3_injective (k : ℕ) (a b : XCfg)
    (ha : a.st < 2 ^ k) (hb : b.st < 2 ^ k)
    (h : encodeSt_v3 k a = encodeSt_v3 k b) : a = b := by
  have hd := congrArg (decodeSt_v3 k) h
  rw [decodeSt_v3_encodeSt_v3 k a ha, decodeSt_v3_encodeSt_v3 k b hb] at hd
  exact Option.some.inj hd

/-! ## 10. 小测：`k = 3` 全覆盖（`decide`，不用 `native_decide`）

位序与 `Code.code` 相同：`5 = 101₂` ⇒ `[st 1, st 0, st 1]`（低位在前）。 -/

example : stateBlock 3 5 = [LSym.st 1, LSym.st 0, LSym.st 1] := by decide

example : stateBlock 3 7 = [LSym.st 1, LSym.st 1, LSym.st 1] := by decide

example : stateBlock 3 5 = (Code.code 3 5).map liftSt := by decide

example : stateBlockVal (stateBlock 3 0) = some 0 := by decide
example : stateBlockVal (stateBlock 3 1) = some 1 := by decide
example : stateBlockVal (stateBlock 3 2) = some 2 := by decide
example : stateBlockVal (stateBlock 3 3) = some 3 := by decide
example : stateBlockVal (stateBlock 3 4) = some 4 := by decide
example : stateBlockVal (stateBlock 3 5) = some 5 := by decide
example : stateBlockVal (stateBlock 3 6) = some 6 := by decide
example : stateBlockVal (stateBlock 3 7) = some 7 := by decide

/-- 0..7 的单行全覆盖往返。 -/
example :
    List.all (List.range 8) (fun n => decide (stateBlockVal (stateBlock 3 n) = some n))
      = true := by
  decide

/-- 0..7 两两：块相等 ⇔ 数值相等（界内单射）。 -/
example :
    List.all (List.range 8) (fun n => List.all (List.range 8)
      (fun m => decide (stateBlock 3 n = stateBlock 3 m) == decide (n = m))) = true := by
  decide

/-- 溢出：定宽截断（与 `Code.code_add_two_pow` 同现象）。 -/
example : stateBlock 3 8 = stateBlock 3 0 := by decide
example : stateBlockVal (stateBlock 3 8) = some 0 := by decide

/-- 畸形输入被拒：`data` / 结构记号 / `st 2` 混入都返回 `none`。 -/
example : stateBlockVal [LSym.data 1] = none := by decide
example : stateBlockVal [LSym.markL] = none := by decide
example : stateBlockVal [LSym.st 2] = none := by decide
example : stateBlockVal [LSym.st 0, LSym.st 2] = none := by decide

/-- 低位在前：`[st 0, st 1] = 2`、`[st 1, st 0] = 1`。 -/
example : stateBlockVal [LSym.st 0, LSym.st 1] = some 2 := by decide
example : stateBlockVal [LSym.st 1, LSym.st 0] = some 1 := by decide

/-- 空块解码为 `0`（宽度 0 的唯一值）。 -/
example : stateBlockVal ([] : List LSym) = some 0 := by decide

/-- 空块与 `k = 0` 一致；`k = 0` 只有 `n = 0` 能往返。 -/
example : stateBlock 0 0 = [] := by decide
example : stateBlockVal (stateBlock 0 0) = some 0 := by decide

/-! ## 公理自检 -/

#print axioms stateBlock_length
#print axioms stateBlock_eq_map_code
#print axioms stateBlock_injective
#print axioms stVal_eq_none_iff
#print axioms stateBlockVal_some_iff
#print axioms stateBlockVal_none_iff
#print axioms stateBlockVal_block
#print axioms stateBlock_k1
#print axioms stateBlock_one
#print axioms encodeSt_v3_k1
#print axioms decodeSt_v3_encodeSt_v3
#print axioms encodeSt_v3_injective

end StateBlock
end PvsNP
