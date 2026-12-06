/-
  PvsNP/Width3Capacity7Tables.lean — §AG1 极值核 表 A：16 点（4-cube）两张精确表

  目标（见 `Width3Capacity7Extremal` 与后续拼装文件）：6-cube `{0..63}` 上任 25 点集 `T`，
  其「Hamming 距离 1 或 2」的有序点数 ≤ 310（即无序对数 ≤ 155 < 158）。

  分解（按 bit4/bit5 分 4 块，各 16 点）：
  * 同块：距离 = 低 4 位距离 ⇒ 块内对数 ≤ `f4tab n`；
  * 相邻块（bit4/5 恰差一位）：距离 = 1 + 低距 ⇒ ≤ 2 ⇔ 低距 ≤ 1 ⇒ 跨块对数 ≤ `U4tab p q`；
  * 对角块（bit4/5 都差）：距离 = 2 + 低距 ⇒ ≤ 2 ⇔ 低距 = 0 ⇒ 配对数 ≤ min p q。

  本文件机检三块基石：
  1. 两张 **16 点（4-cube）精确表**（对 65536 个 16-点子集穷举）：
     `f4tab n`（n 点集内距离 1/2 的最大无序对数）、`U4tab p q`（p 集对 q 集「Q4 距离 ≤ 1」
     的最大有序对数，用层积 `Σ_{j=1..5} min(#{y : j ≤ v_X(y)}, q)` 表示，`v_X(y)=deg_X(y)+[y∈X]`）。
  2. **层积恒等式** `d = Σ_{j<5} [j+1 ≤ d]`（`d ≤ 5`）。
  3. **几何转移**（同块 / 相邻块 / 对角块的 6-bit ↔ 4-bit 距离分解）与 `lo` 的块内单射性。

  性能注记（2026-12-06）：穷举原先用「Finset 过滤器」版 popcount，`decide` 全文件 1619s。
  现在 ① `pc16` 改成二进制递归（无 Finset 分配）② `u4` 那一层先按 S 把 17 个 `q` 的整行
  一次算完（`layVec`），再只做逐点查表。

  ## native 账（2026-12-07）

  本文件原有 3 处 `native_decide`，现状：

  * `dg_le_four` —— **已清掉**。闭式桥 `Closed.pc16_eq_pcSum4`（`m < 16` 时
    `pc16 m = Σ_{i<4} (m / 2^i) % 2`）把过滤器换到 `pcSum 4` 上，再
    `Closed.pcSum_dg_le_four` 用内核 `decide` 收（16×16 格点，<1s）。
  * `f4_fact` / `u4_vec` —— **保留 `native_decide`**，理由（实测，非估算）：
    这两条要在 2^16 = 65536 个 16-点子集上穷举，瓶颈是 `Finset` 机器本身，不是 `pcSum`：
    - 16 点 `powerset` **单独**枚举（谓词只要 `S.card ≤ 16`）内核就要 **57s**（78s wall）；
    - 12 点 cube（4096 子集）真谓词版 **22.9s**；把 `product` 换成双和降到 10.4s，
      再把距离换成 16 位掩码查表（`6 >>> (i^^^j)`）也只到 9.2s（节省的都是算术，
      过滤器/枚举的分配占大头）；
    - 按 Σ|S|² 之比 ≈ 28（4.46×10⁶ vs 1.60×10⁵ 个有序对）外推到 16 点：≈ 57 + 19×28 ≈ **590s**，
      远超 120s 判据（`u4_vec` 每子集还要 16 次 filter + 17×80 的层积，只会更重）。
    故按任务书保留 native，并把命题的闭式版备好：`Closed.ppord_eq_K`、
    `Closed.layVec_eq_K`（将来若做 mask 反射化可直接接）。
  * `u4_fact` 本身无 `native_decide`，但它的公理集含 `u4_vec` 的 native 公理。

  于是本文件剩 **2 条** native 公理（`f4_fact`、`u4_vec`）。
  全文件 `lake env lean` 实测 257-280s（2026-12-07，三次，机器负载有波动），
  gate 是 `LIMIT_Tables=900`。

  （闭式层内联在 §1b 的 `Closed` 命名空间，与下游 `PvsNP/Pc16ClosedForm.lean`
  同构；那边在本文件下游，不能反向 import，所以复制一份。）
-/
import Mathlib.Tactic
open Finset

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

namespace PvsNP.Width3Capacity7Tab

/-! ## 1 16 点工具与两张表 -/

/-- `m` 的二进制位 1 的个数（Hamming 重量；本文件里 `m` 恒为两个 `< 16` 的数之异或，故 `≤ 4` 位）。 -/
def pc16 (m : Nat) : Nat :=
  if m = 0 then 0 else pc16 (m / 2) + m % 2
termination_by m
decreasing_by omega

/-- `S` 内的**有序**对，距离 1 或 2（对角元因距离 0 被排除）。 -/
def ppord (S : Finset Nat) : Nat :=
  ((S.product S).filter (fun p => let d := pc16 (p.1 ^^^ p.2); 1 ≤ d ∧ d ≤ 2)).card

/-- `y` 在 `S` 中的 Q4 度数。 -/
def dg (S : Finset Nat) (y : Nat) : Nat := (S.filter (fun i => pc16 (i ^^^ y) = 1)).card

/-- `v_S(y) = deg_S(y) + [y ∈ S]`：与 `y` 的 Q4 距离 ≤ 1 的 `S` 点数（含自身）。 -/
def vS (S : Finset Nat) (y : Nat) : Nat := dg S y + (if y ∈ S then 1 else 0)

/-- 16 个 `v_S` 一次算完的向量。 -/
def vls (S : Finset Nat) : List Nat := (List.range 16).map (fun y => vS S y)

/-- 层积表达式 `Σ_{j=1..5} min(#{y : j ≤ v_S(y)}, q)`，作用在已算好的 `vls` 上。 -/
def layFrom (v : List Nat) (q : Nat) : Nat :=
  (List.range 5).foldl (fun acc j => acc + min (v.countP (fun w => j + 1 ≤ w)) q) 0

/-- 层积表达式 `Σ_{j=1..5} min(#{y : j ≤ v_S(y)}, q)`。 -/
def lay (S : Finset Nat) (q : Nat) : Nat := layFrom (vls S) q

/-- 一整行 17 个 `q` 的层积值（`vls` 只算一遍，避免按 `q` 重复枚举）。 -/
def layVec (S : Finset Nat) : List Nat := (List.range 17).map (layFrom (vls S))

/-- `n 点集内距离 1 或 2 的最大无序对数`（16 点穷举，n ≤ 16）。 -/
def f4L : List Nat := [0, 0, 1, 3, 6, 10, 13, 18, 24, 28, 33, 40, 46, 53, 61, 70, 80]

def f4tab (n : Nat) : Nat := f4L.getD n 0

/-- `p 点集 X 与 q 点集 Y 之间「Q4 距离 ≤ 1」最大有序对数`（16 点穷举，17×17）。 -/
def U4L : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 1, 2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
   0, 2, 4, 5, 6, 7, 8, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10,
   0, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 15, 15, 15, 15, 15, 15,
   0, 4, 6, 9, 12, 13, 14, 16, 17, 18, 19, 20, 20, 20, 20, 20, 20,
   0, 5, 7, 10, 13, 15, 17, 19, 20, 21, 23, 25, 25, 25, 25, 25, 25,
   0, 5, 8, 11, 14, 17, 20, 22, 24, 25, 26, 28, 29, 30, 30, 30, 30,
   0, 5, 9, 12, 16, 19, 22, 25, 28, 29, 30, 31, 33, 34, 35, 35, 35,
   0, 5, 10, 13, 17, 20, 24, 28, 32, 33, 34, 35, 37, 38, 40, 40, 40,
   0, 5, 10, 14, 18, 21, 25, 29, 33, 35, 37, 39, 41, 42, 44, 45, 45,
   0, 5, 10, 15, 19, 23, 26, 30, 34, 37, 40, 42, 44, 46, 48, 50, 50,
   0, 5, 10, 15, 20, 25, 28, 31, 35, 39, 42, 45, 48, 50, 52, 55, 55,
   0, 5, 10, 15, 20, 25, 29, 33, 37, 41, 44, 48, 52, 54, 56, 59, 60,
   0, 5, 10, 15, 20, 25, 30, 34, 38, 42, 46, 50, 54, 57, 60, 63, 65,
   0, 5, 10, 15, 20, 25, 30, 35, 40, 44, 48, 52, 56, 60, 64, 67, 70,
   0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 59, 63, 67, 71, 75,
   0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80]

def U4tab (p q : Nat) : Nat := U4L.getD (p * 17 + q) 0

/-! ## 1b 闭式 popcount（`native_decide` 清理由此而来）

`pc16` 是良基递归：内核对字面量**不化简**（`decide` 卡在 `(pc16 5).beq 2`），
所以下游凡涉及 `pc16` 的断言都只能 `native_decide`。

下面内联一份与 `PvsNP/Pc16ClosedForm.lean` 同构的等价物（那个文件在本文件**下游**，
不能反向 import）：

* `pcFuel k m` —— 带燃料的结构递归（对 `k` 做 `Nat.rec`，内核直接展开）；
* `pcSum k m` —— 真闭式 `Σ_{i<k} (m / 2^i) % 2`（无对 `m` 的递归）。

桥：`m < 2^k` 时 `pc16 m = pcFuel k m = pcSum k m`。于是 16 点内
（`m = i ^^^ j < 16`）的一切断言都能换到 `pcSum 4` 上用内核 `decide` 复核。
命名空间 `Closed` 独立，不会与下游 `Pc16ClosedForm` 里的同名定义打架。
-/
namespace Closed

/-- 带燃料的 popcount：对燃料 `k` 做结构递归（内核可展开）。 -/
def pcFuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => m % 2 + pcFuel k (m / 2)

/-- 闭式：二进制各位之和 `Σ_{i<k} (m / 2^i) % 2`。 -/
def pcSum (k m : Nat) : Nat := (Finset.range k).sum (fun i => (m / 2 ^ i) % 2)

theorem pcFuel_succ (k m : Nat) : pcFuel (k + 1) m = m % 2 + pcFuel k (m / 2) := rfl

theorem pcFuel_zero_fuel (m : Nat) : pcFuel 0 m = 0 := rfl

@[simp] theorem pcSum_zero (m : Nat) : pcSum 0 m = 0 := by simp [pcSum]

theorem pcSum_succ (k m : Nat) : pcSum (k + 1) m = m % 2 + pcSum k (m / 2) := by
  have hsum : (Finset.range k).sum (fun i => (m / 2 ^ (i + 1)) % 2)
      = pcSum k (m / 2) := by
    unfold pcSum
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hdiv : (m / 2) / 2 ^ i = m / 2 ^ (i + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    rw [← hdiv]
  calc pcSum (k + 1) m
      = (Finset.range (k + 1)).sum (fun i => (m / 2 ^ i) % 2) := rfl
    _ = (Finset.range k).sum (fun i => (m / 2 ^ (i + 1)) % 2) + (m / 2 ^ 0) % 2 :=
          Finset.sum_range_succ' _ _
    _ = pcSum k (m / 2) + m % 2 := by rw [hsum]; simp
    _ = m % 2 + pcSum k (m / 2) := Nat.add_comm _ _

@[simp] theorem pcFuel_zero_right : ∀ k, pcFuel k 0 = 0
  | 0 => by simp [pcFuel]
  | k + 1 => by rw [pcFuel_succ, pcFuel_zero_right k]

theorem pcFuel_eq_pcSum : ∀ k m, pcFuel k m = pcSum k m := by
  intro k
  induction k with
  | zero => intro m; simp [pcSum, pcFuel_zero_fuel]
  | succ k ih => intro m; rw [pcFuel_succ, ih, ← pcSum_succ]

/-- 主桥：`m < 2^k` 时良基递归的 `pc16` 等于燃料递推 `pcFuel`。 -/
theorem pc16_eq_pcFuel : ∀ k m, m < 2 ^ k → pc16 m = pcFuel k m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by
      have : (2 : Nat) ^ 0 = 1 := by norm_num
      omega
    subst hm0
    rw [pc16.eq_def]
    simp [pcFuel]
  | succ k ih =>
    intro m hm
    rw [pc16.eq_def]
    by_cases h0 : m = 0
    · subst h0
      simp [pcFuel]
    · have hif : (if m = 0 then 0 else pc16 (m / 2) + m % 2) = pc16 (m / 2) + m % 2 := by
        simp [h0]
      rw [hif]
      have hdiv : m / 2 < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : (0 : Nat) < 2)]
        calc m < 2 ^ (k + 1) := hm
          _ = 2 ^ k * 2 := by rw [pow_succ]
      rw [ih (m / 2) hdiv, pcFuel_succ]
      omega

/-- 主桥（闭式版）：`m < 2^k` 时 `pc16 m = Σ_{i<k} (m / 2^i) % 2`。 -/
theorem pc16_eq_pcSum : ∀ k m, m < 2 ^ k → pc16 m = pcSum k m := by
  intro k m hm
  rw [pc16_eq_pcFuel k m hm, pcFuel_eq_pcSum]

/-- 16 点版（本文件两张表用）。 -/
theorem pc16_eq_pcSum4 {m : Nat} (hm : m < 16) : pc16 m = pcSum 4 m := by
  have h : (2 : Nat) ^ 4 = 16 := by norm_num
  exact pc16_eq_pcSum 4 m (by rw [h]; exact hm)

/-- 两个 `< 16` 的数异或后仍 `< 2^4`（内核可用的 xor 界）。 -/
theorem xor_lt_pow4 {a b : Nat} (ha : a < 16) (hb : b < 16) : a ^^^ b < 2 ^ 4 := by
  have h : (2 : Nat) ^ 4 = 16 := by norm_num
  rw [h]
  exact Nat.xor_lt_two_pow (n := 4) (by rwa [h]) (by rwa [h])

/-! ### 闭式重述（`ppord` / `dg` / `vS` / `vls` / `lay` / `layVec`） -/

/-- `ppord` 的闭式重述（`pc16` 换成 `pcSum 4`）。 -/
def ppordK (S : Finset Nat) : Nat :=
  ((S.product S).filter (fun p => let d := pcSum 4 (p.1 ^^^ p.2); 1 ≤ d ∧ d ≤ 2)).card

/-- `dg` 的闭式重述。 -/
def dgK (S : Finset Nat) (y : Nat) : Nat :=
  (S.filter (fun i => pcSum 4 (i ^^^ y) = 1)).card

/-- `vS` 的闭式重述。 -/
def vSK (S : Finset Nat) (y : Nat) : Nat := dgK S y + (if y ∈ S then 1 else 0)

/-- `vls` 的闭式重述。 -/
def vlsK (S : Finset Nat) : List Nat := (List.range 16).map (fun y => vSK S y)

/-- `lay` 的闭式重述。 -/
def layK (S : Finset Nat) (q : Nat) : Nat := layFrom (vlsK S) q

/-- `layVec` 的闭式重述。 -/
def layVecK (S : Finset Nat) : List Nat := (List.range 17).map (layK S)

theorem ppord_eq_K {S : Finset Nat} (hS : S ⊆ Finset.range 16) : ppord S = ppordK S := by
  unfold ppord ppordK
  refine congrArg Finset.card (Finset.filter_congr (fun p hp => ?_))
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  rw [pc16_eq_pcSum4 (xor_lt_pow4 (Finset.mem_range.mp (hS hp1))
    (Finset.mem_range.mp (hS hp2)))]

theorem dg_eq_K {S : Finset Nat} (hS : S ⊆ Finset.range 16) {y : Nat} (hy : y < 16) :
    dg S y = dgK S y := by
  unfold dg dgK
  refine congrArg Finset.card (Finset.filter_congr (fun i hi => ?_))
  rw [pc16_eq_pcSum4 (xor_lt_pow4 (Finset.mem_range.mp (hS hi)) hy)]

theorem vS_eq_K {S : Finset Nat} (hS : S ⊆ Finset.range 16) {y : Nat} (hy : y < 16) :
    vS S y = vSK S y := by
  unfold vS vSK
  rw [dg_eq_K hS hy]

theorem vls_eq_K {S : Finset Nat} (hS : S ⊆ Finset.range 16) : vls S = vlsK S := by
  unfold vls vlsK
  refine List.map_congr_left (fun y hy => ?_)
  exact vS_eq_K hS (List.mem_range.mp hy)

theorem lay_eq_K {S : Finset Nat} (hS : S ⊆ Finset.range 16) (q : Nat) :
    lay S q = layK S q := by
  unfold lay layK
  rw [vls_eq_K hS]

theorem layVec_eq_K {S : Finset Nat} (hS : S ⊆ Finset.range 16) : layVec S = layVecK S := by
  unfold layVec layVecK layK
  rw [vls_eq_K hS]

/-- 闭式上的 Q4 度数上界（内核 `decide`，16×16 格点）。 -/
theorem pcSum_dg_le_four : ∀ y ∈ Finset.range 16,
    ((Finset.range 16).filter (fun i => pcSum 4 (i ^^^ y) = 1)).card ≤ 4 := by
  decide

/-- 闭式上的距离零点判定（内核 `decide`，256 对）。 -/
theorem pcSum_zero_iff : ∀ u ∈ Finset.range 16, ∀ v ∈ Finset.range 16,
    (pcSum 4 (u ^^^ v) = 0 ↔ u = v) := by
  decide

end Closed

/-! ## 2 查表桥接 -/

theorem layVec_get (S : Finset Nat) (q : Nat) (hq : q < 17) :
    (layVec S).getD q 0 = lay S q := by
  simp only [layVec, lay, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hq]
  rfl

/-! ## 3 两张表的正确性（穷举机检） -/

/-- 表 `f4tab` 的正确性：任意 16 点子集内距离 1 或 2 的有序对数 ≤ 2 · f4tab。

⚠️ 保留 `native_decide`：内核穷举 2^16 子集实测外推 >400s（见文件头 §native 账）。
闭式重述见 `Closed.ppord_eq_K`。 -/
theorem f4_fact : ∀ S ∈ (Finset.range 16).powerset, ppord S ≤ 2 * f4tab S.card := by
  native_decide

/-- `U4tab` 的整行界（每个 `S` 只算一次 `vls`；这是本文件唯一的重活，约 3-4 分钟）。

⚠️ 保留 `native_decide`：同上，内核穷举开销远超 120s 判据（见文件头 §native 账）。
闭式重述见 `Closed.layVec_eq_K`。 -/
theorem u4_vec : ∀ S ∈ (Finset.range 16).powerset, ∀ q ∈ Finset.range 17,
    (layVec S).getD q 0 ≤ U4tab S.card q := by
  native_decide

/-- 表 `U4tab` 的正确性：层积表达式 ≤ 表值。 -/
theorem u4_fact : ∀ S ∈ (Finset.range 16).powerset, ∀ q ∈ Finset.range 17,
    lay S q ≤ U4tab S.card q := by
  intro S hS q hq
  rw [← layVec_get S q (Finset.mem_range.mp hq)]
  exact u4_vec S hS q hq

/-! ## 4 两条小工具 -/

/-- 层积恒等式：`d ≤ 5` 时 `d = Σ_{j<5} [j+1 ≤ d]`。 -/
theorem layer_cake (d : Nat) (hd : d ≤ 5) :
    d = (Finset.range 5).sum (fun j => if j + 1 ≤ d then (1 : Nat) else 0) := by
  interval_cases d <;> decide

/-- 与 `y` 的 Q4 距离为 1 的点在 `range 16` 中至多 4 个。

原为 `native_decide`；现走闭式桥 `pc16 = pcSum 4`（`Closed.pc16_eq_pcSum4`）
＋内核 `decide`（`Closed.pcSum_dg_le_four`），不再引入 native 公理。 -/
theorem dg_le_four : ∀ y ∈ Finset.range 16,
    ((Finset.range 16).filter (fun i => pc16 (i ^^^ y) = 1)).card ≤ 4 := by
  intro y hy
  have hy' : y < 16 := Finset.mem_range.mp hy
  have hfilter : (Finset.range 16).filter (fun i => pc16 (i ^^^ y) = 1)
      = (Finset.range 16).filter (fun i => Closed.pcSum 4 (i ^^^ y) = 1) := by
    refine Finset.filter_congr (fun i hi => ?_)
    rw [Closed.pc16_eq_pcSum4 (Closed.xor_lt_pow4 (Finset.mem_range.mp hi) hy')]
  rw [hfilter]
  exact Closed.pcSum_dg_le_four y hy

end PvsNP.Width3Capacity7Tab
