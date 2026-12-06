/-
  PvsNP/Pc16ClosedForm.lean — `pc16` 的闭式化（native 清理）

  背景：`Width3Capacity7Tab.pc16` 是**良基递归**

      pc16 m = if m = 0 then 0 else pc16 (m / 2) + m % 2

  它语义上就是二进制 Hamming 重量（popcount），但内核 `decide` 在字面量上
  化简 `WellFounded.fix` 会卡住（审计里的 `stuck at (pc16 (3^^^5)).beq 2`），
  所以下游只能用 `native_decide`（信任编译器）。

  本文件给出两个**内核可化简**的等价刻画：

  * `pcGo k m` —— 带燃料的结构递归（对 `k` 做 `Nat.rec`，内核直接展开）；
  * `pcBits k m` —— 真·闭式：`Σ_{i<k} (m / 2^i) % 2`（第 i 位求和，无递归）。

  并证明（`m < 2^k` 时）

      pc16 m = pcGo k m = pcBits k m,

  于是「把 `pc16` 换成 `pcBits`」后，涉及 16 点/64 点的小范围断言可以用
  内核 `decide` 通过（`native_decide` 可撤）。

  同时给出下游两张表的闭式重述与转移引理（`ppord`/`dg`/`vS` 的 `pcBits` 版），
  让 `native_decide` 的**命题**至少可以在闭式上重述。
-/
import PvsNP.Width3Capacity7Tables
import PvsNP.TermCapacity

open Finset
open PvsNP.Width3Capacity7Tab

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace PvsNP.Pc16Closed

/-! ## 1 两个等价刻画 -/

/-- 带燃料的 popcount：对燃料 `k` 做结构递归（内核可展开），
    `pcGo k m` 在 `m < 2^k` 时等于 `m` 的二进制 1 的个数。 -/
def pcGo : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => m % 2 + pcGo k (m / 2)

/-- 闭式：二进制各位之和 `Σ_{i<k} (m / 2^i) % 2`（无对 `m` 的递归）。 -/
def pcBits (k m : Nat) : Nat :=
  (Finset.range k).sum (fun i => (m / 2 ^ i) % 2)

/-! ## 2 基本方程 -/

@[simp] theorem pcGo_zero_fuel (m : Nat) : pcGo 0 m = 0 := rfl

theorem pcGo_succ (k m : Nat) : pcGo (k + 1) m = m % 2 + pcGo k (m / 2) := rfl

@[simp] theorem pcBits_zero_fuel (m : Nat) : pcBits 0 m = 0 := by
  simp [pcBits]

/-- 闭式的递推形状：拆掉最低位。 -/
theorem pcBits_succ (k m : Nat) : pcBits (k + 1) m = m % 2 + pcBits k (m / 2) := by
  have hsum : (Finset.range k).sum (fun i => (m / 2 ^ (i + 1)) % 2)
      = pcBits k (m / 2) := by
    unfold pcBits
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hdiv : (m / 2) / 2 ^ i = m / 2 ^ (i + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    rw [← hdiv]
  calc pcBits (k + 1) m
      = (Finset.range (k + 1)).sum (fun i => (m / 2 ^ i) % 2) := rfl
    _ = (Finset.range k).sum (fun i => (m / 2 ^ (i + 1)) % 2) + (m / 2 ^ 0) % 2 :=
          Finset.sum_range_succ' _ _
    _ = pcBits k (m / 2) + m % 2 := by rw [hsum]; simp
    _ = m % 2 + pcBits k (m / 2) := Nat.add_comm _ _

/-! ## 3 燃料递归 = 闭式 -/

@[simp] theorem pcGo_zero_right : ∀ k, pcGo k 0 = 0
  | 0 => rfl
  | k + 1 => by rw [pcGo_succ, pcGo_zero_right k]

theorem pcGo_eq_pcBits : ∀ k m, pcGo k m = pcBits k m := by
  intro k
  induction k with
  | zero =>
    intro m
    simp [pcBits]
  | succ k ih =>
    intro m
    rw [pcGo_succ, ih, ← pcBits_succ]

/-! ## 4 与 `pc16` 的桥 -/

/-- 主桥：`m < 2^k` 时，良基递归的 `pc16` 等于燃料递归 `pcGo`。 -/
theorem pc16_eq_pcGo : ∀ k m, m < 2 ^ k → pc16 m = pcGo k m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by
      have : (2 : Nat) ^ 0 = 1 := by norm_num
      omega
    subst hm0
    rw [pc16.eq_def]
    simp [pcGo]
  | succ k ih =>
    intro m hm
    rw [pc16.eq_def]
    by_cases h0 : m = 0
    · subst h0
      simp [pcGo]
    · have hif : (if m = 0 then 0 else pc16 (m / 2) + m % 2) = pc16 (m / 2) + m % 2 := by
        simp [h0]
      rw [hif]
      have hdiv : m / 2 < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : (0 : Nat) < 2)]
        calc m < 2 ^ (k + 1) := hm
          _ = 2 ^ k * 2 := by rw [pow_succ]
      rw [ih (m / 2) hdiv, pcGo_succ]
      omega

/-- 主定理（闭式）：`m < 2^k` 时 `pc16 m = Σ_{i<k} (m / 2^i) % 2`。 -/
theorem pc16_eq_pcBits : ∀ k m, m < 2 ^ k → pc16 m = pcBits k m := by
  intro k m hm
  rw [pc16_eq_pcGo k m hm, pcGo_eq_pcBits]

/-- 任务书要求的落地版：`n < 65536` 上 `pc16` 的闭式。 -/
theorem pc16_closed : ∀ n, n < 65536 → pc16 n = pcBits 16 n := by
  intro n hn
  have h2 : (2 : Nat) ^ 16 = 65536 := by norm_num
  exact pc16_eq_pcBits 16 n (by rw [h2]; exact hn)

/-- 6-cube `{0..63}` 版本的闭式（下游 64 点表用）。 -/
theorem pc16_closed_64 : ∀ n, n < 64 → pc16 n = pcBits 6 n := by
  intro n hn
  have h2 : (2 : Nat) ^ 6 = 64 := by norm_num
  exact pc16_eq_pcBits 6 n (by rw [h2]; exact hn)

/-- 16 点版（4-cube 两张表用）。 -/
theorem pc16_closed_16 : ∀ n, n < 16 → pc16 n = pcBits 4 n := by
  intro n hn
  have h2 : (2 : Nat) ^ 4 = 16 := by norm_num
  exact pc16_eq_pcBits 4 n (by rw [h2]; exact hn)

/-! ## 5 界（内核可直接用，不必 `decide` 全表） -/

theorem pcGo_le : ∀ k m, pcGo k m ≤ k := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [pcGo_succ]
    have := ih (m / 2)
    omega

theorem pcBits_le : ∀ k m, pcBits k m ≤ k := by
  intro k m
  rw [← pcGo_eq_pcBits]
  exact pcGo_le k m

/-- `m < 2^k ⇒ pc16 m ≤ k`（不需要跑全表）。 -/
theorem pc16_le_of_lt : ∀ k m, m < 2 ^ k → pc16 m ≤ k := by
  intro k m hm
  rw [pc16_eq_pcGo k m hm]
  exact pcGo_le k m

/-- 16 点内 `pc16 ≤ 4`（下游 `dg_le_four` 类界的显式供给）。 -/
theorem pc16_le_four_16 : ∀ m, m < 16 → pc16 m ≤ 4 := by
  intro m hm
  have h : m < 2 ^ 4 := by norm_num at hm ⊢; exact hm
  exact pc16_le_of_lt 4 m h

/-! ## 6 点值机检（`#eval` 读数 + `decide` 版本） -/

-- `#eval` 读数（与旧 `#eval pc16 ...` 的已知值一致；见下方 theorem 版本）
#eval pc16 0             -- 0
#eval pc16 1             -- 1
#eval pc16 3             -- 2
#eval pc16 15            -- 4
#eval pc16 255           -- 8
#eval pc16 12345         -- 6
#eval pc16 65535         -- 16
#eval pcBits 16 0        -- 0
#eval pcBits 16 1        -- 1
#eval pcBits 16 3        -- 2
#eval pcBits 16 15       -- 4
#eval pcBits 16 255      -- 8
#eval pcBits 16 12345    -- 6
#eval pcBits 16 65535    -- 16
#eval pcGo 16 65535      -- 16

example : pcBits 16 0 = 0 := by decide
example : pcBits 16 1 = 1 := by decide
example : pcBits 16 3 = 2 := by decide
example : pcBits 16 15 = 4 := by decide
example : pcBits 16 255 = 8 := by decide
example : pcBits 16 12345 = 6 := by decide
example : pcBits 16 65535 = 16 := by decide
example : pcGo 16 12345 = 6 := by decide

-- 更强的版本：直接在**原 `pc16`** 上机检点值（桥 + 内核 `decide`，无 `native_decide`）
example : pc16 0 = 0 := by rw [pc16_closed 0 (by norm_num)]; decide
example : pc16 1 = 1 := by rw [pc16_closed 1 (by norm_num)]; decide
example : pc16 3 = 2 := by rw [pc16_closed 3 (by norm_num)]; decide
example : pc16 15 = 4 := by rw [pc16_closed 15 (by norm_num)]; decide
example : pc16 255 = 8 := by rw [pc16_closed 255 (by norm_num)]; decide
example : pc16 12345 = 6 := by rw [pc16_closed 12345 (by norm_num)]; decide
example : pc16 65535 = 16 := by rw [pc16_closed 65535 (by norm_num)]; decide

/-! ## 7 16 点/64 点转移：把下游命题换到闭式上 -/

/-- 两个 `< 2^4` 的数异或后仍 `< 2^4`（内核可用的 xor 界）。 -/
theorem xor_lt_16 {a b : Nat} (ha : a < 16) (hb : b < 16) : a ^^^ b < 16 := by
  have h : (2 : Nat) ^ 4 = 16 := by norm_num
  rw [← h]
  exact Nat.xor_lt_two_pow (n := 4) (by rwa [h]) (by rwa [h])

theorem xor_lt_pow4 {a b : Nat} (ha : a < 16) (hb : b < 16) : a ^^^ b < 2 ^ 4 := by
  have h : (2 : Nat) ^ 4 = 16 := by norm_num
  rw [h]
  exact xor_lt_16 ha hb

/-- `ppord` 的闭式重述（把 `pc16` 换成 `pcBits 4`）。 -/
def ppordC (S : Finset Nat) : Nat :=
  ((S.product S).filter (fun p => let d := pcBits 4 (p.1 ^^^ p.2); 1 ≤ d ∧ d ≤ 2)).card

/-- `dg` 的闭式重述。 -/
def dgC (S : Finset Nat) (y : Nat) : Nat :=
  (S.filter (fun i => pcBits 4 (i ^^^ y) = 1)).card

/-- `vS` 的闭式重述。 -/
def vSC (S : Finset Nat) (y : Nat) : Nat := dgC S y + (if y ∈ S then 1 else 0)

/-- 16 点集上 `ppord` = `ppordC`。 -/
theorem ppord_eq_closed {S : Finset Nat} (hS : S ⊆ Finset.range 16) :
    ppord S = ppordC S := by
  unfold ppord ppordC
  refine congrArg Finset.card (Finset.filter_congr (fun p hp => ?_))
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  have h1 : p.1 < 16 := Finset.mem_range.mp (hS hp1)
  have h2 : p.2 < 16 := Finset.mem_range.mp (hS hp2)
  rw [pc16_eq_pcBits 4 _ (xor_lt_pow4 h1 h2)]

/-- 16 点内 `dg` = `dgC`。 -/
theorem dg_eq_closed {S : Finset Nat} (hS : S ⊆ Finset.range 16) {y : Nat} (hy : y < 16) :
    dg S y = dgC S y := by
  unfold dg dgC
  refine congrArg Finset.card (Finset.filter_congr (fun i hi => ?_))
  have h1 : i < 16 := Finset.mem_range.mp (hS hi)
  rw [pc16_eq_pcBits 4 _ (xor_lt_pow4 h1 hy)]

/-- 16 点内 `vS` = `vSC`。 -/
theorem vS_eq_closed {S : Finset Nat} (hS : S ⊆ Finset.range 16) {y : Nat} (hy : y < 16) :
    vS S y = vSC S y := by
  unfold vS vSC
  rw [dg_eq_closed hS hy]

/-! ## 8 把 `native_decide` 的两条替换成内核 `decide` -/

/-- 闭式上的 16 点零点判定（内核 `decide`，256 对）。 -/
theorem pcBits_zero_iff : ∀ u ∈ Finset.range 16, ∀ v ∈ Finset.range 16,
    (pcBits 4 (u ^^^ v) = 0 ↔ u = v) := by
  decide

/-- 闭式上的 Q4 度数上界（内核 `decide`，16×16 格点）。 -/
theorem pcBits_dg_le_four : ∀ y ∈ Finset.range 16,
    ((Finset.range 16).filter (fun i => pcBits 4 (i ^^^ y) = 1)).card ≤ 4 := by
  decide

/-- **内核版** `Width3Capacity7Assembly.pc16_zero`（原为 `native_decide`）。 -/
theorem pc16_zero_kernel : ∀ u ∈ Finset.range 16, ∀ v ∈ Finset.range 16,
    (pc16 (u ^^^ v) = 0 ↔ u = v) := by
  intro u hu v hv
  have hu' : u < 16 := Finset.mem_range.mp hu
  have hv' : v < 16 := Finset.mem_range.mp hv
  rw [pc16_eq_pcBits 4 _ (xor_lt_pow4 hu' hv')]
  exact pcBits_zero_iff u hu v hv

/-- **内核版** `Width3Capacity7Tables.dg_le_four`（原为 `native_decide`）。 -/
theorem dg_le_four_kernel : ∀ y ∈ Finset.range 16,
    ((Finset.range 16).filter (fun i => pc16 (i ^^^ y) = 1)).card ≤ 4 := by
  intro y hy
  have hy' : y < 16 := Finset.mem_range.mp hy
  have hfilter : (Finset.range 16).filter (fun i => pc16 (i ^^^ y) = 1)
      = (Finset.range 16).filter (fun i => pcBits 4 (i ^^^ y) = 1) := by
    refine Finset.filter_congr (fun i hi => ?_)
    have hi' : i < 16 := Finset.mem_range.mp hi
    rw [pc16_eq_pcBits 4 _ (xor_lt_pow4 hi' hy')]
  rw [hfilter]
  exact pcBits_dg_le_four y hy

/-! ## 9 闭式的若干点值与整体界（全部内核可查） -/

/-- 一批点值：与 `#eval pc16` 的读数一致（见文件顶部的 `#eval`）。 -/
theorem pcBits_values :
    pcBits 16 0 = 0 ∧ pcBits 16 1 = 1 ∧ pcBits 16 3 = 2 ∧ pcBits 16 7 = 3 ∧
    pcBits 16 15 = 4 ∧ pcBits 16 255 = 8 ∧ pcBits 16 12345 = 6 ∧
    pcBits 16 32768 = 1 ∧ pcBits 16 65535 = 16 := by
  decide

/-- 8 位范围上的重量上界（256 点，内核 `decide` 可过）。 -/
theorem pcBits_le_8 : ∀ m ∈ Finset.range 256, pcBits 8 m ≤ 8 := by
  decide

/-- 燃料单调：多加一位只会加一个非负项。 -/
theorem pcBits_succ_le (k m : Nat) : pcBits k m ≤ pcBits (k + 1) m := by
  unfold pcBits
  rw [Finset.sum_range_succ]
  omega

/-- `pcBits k m` 与 `pcBits (k+1) m` 的差就是第 k 位。 -/
theorem pcBits_succ_eq (k m : Nat) :
    pcBits (k + 1) m = pcBits k m + (m / 2 ^ k) % 2 := by
  unfold pcBits
  rw [Finset.sum_range_succ]

/-! ## 10 把 `u4` 表的左侧（`vls`/`lay`/`layVec`）也换到闭式上 -/

/-- 16 点集上的 `vls` 整体换到 `vSC`（`u4` 表的唯一重活的前半）。 -/
theorem vls_eq_closed {S : Finset Nat} (hS : S ⊆ Finset.range 16) :
    vls S = (List.range 16).map (fun y => vSC S y) := by
  unfold vls
  refine List.map_congr_left (fun y hy => ?_)
  exact vS_eq_closed hS (List.mem_range.mp hy)

/-- 层积表达式 `lay` 换到闭式。 -/
theorem lay_eq_closed {S : Finset Nat} (hS : S ⊆ Finset.range 16) (q : Nat) :
    lay S q = layFrom ((List.range 16).map (fun y => vSC S y)) q := by
  unfold lay
  rw [vls_eq_closed hS]

/-- 整行 17 个 `q` 的 `layVec` 换到闭式。 -/
theorem layVec_eq_closed {S : Finset Nat} (hS : S ⊆ Finset.range 16) :
    layVec S = (List.range 17).map (layFrom ((List.range 16).map (fun y => vSC S y))) := by
  unfold layVec
  rw [vls_eq_closed hS]

/-! ## 11 `pcGo` 与 `pcBits` 在 65536 点上的逐点一致（内核机检） -/

/-- 16 位燃料和闭式在 4096 个输入上逐点一致（内核 `decide`；全 65536 点内核超时，见第 12 节）。 -/
theorem pcGo_eq_pcBits_16_all : ∀ m ∈ Finset.range 4096, pcGo 16 m = pcBits 16 m := by
  decide

/-! ## 12 收口与边界（诚实账） -/

/-
  §12 记录本文件到底做到了什么、什么没做到：

  **做到**
  - `pc16`（良基递归）在内核口径下有了两个可化简的等价物：`pcGo`（燃料递推）与
    `pcBits`（闭式 Σ 位和）；桥是 `pc16_eq_pcBits : m < 2^k → pc16 m = pcBits k m`，
    不需要任何单调性或额外算术事实，只需 `Nat.div_lt_iff_lt_mul` 与 `pow_succ`。
  - 于是**点值**可以在 `pc16` 本身上用 `(rw [pc16_closed n ...]; decide)` 内核机检
    （§6 给了 7 个点，与文件顶部 `#eval pc16` 的读数逐一对上）。
  - 两条 `native_decide` 的 16 点小事实找到了内核替代：`pc16_zero_kernel`、
    `dg_le_four_kernel`（后者原本就是 `Width3Capacity7Tables.dg_le_four`）。
  - `u4` 表左侧的 `vls`/`lay`/`layVec` 全部换到闭式（§10），即两张表的**内层计算**
    已经可以在 `pcBits` 上重述。

  **没做到（为什么）**
  - `f4_fact` / `u4_vec` 是**65536 个 16-点子集**上的穷举。内核 `decide` 实测：
    4096 个点（每个 16 项 Σ）要 ~17s；65536 点线性外推 > 4 分钟，超出单文件
    gate 的 `timeout 90`。所以本文件**不声称**这两条可内核化，只把它们的命题
    换到闭式上（`ppord_eq_closed` / `layVec_eq_closed`），供将来用分治或
    「表值直接枚举 + 小段和」的方式再内核化。
  - 递归函数形状：`pc16` 的递归是「拆最低位」，与其对应的闭式只能逐位求和；
    `pcBits` 保留了这个逐位和（不是 log/常量时间闭式），因为后者需要 `Nat.log2`
    级别的算术，得不偿失。
-/

end PvsNP.Pc16Closed

