/-
  PvsNP/Width3LinearOnly.lean — S1：width3_count_linear_only
  「宽度 3 的容量乘计数路线只给线性下界」的一般 n 判死定理。

  报告原文（`paper/DEPTH3_ASSESSMENT.md` §4，逐字抄录，未改一字）：

  ### S1 `width3_count_linear_only`：宽度 3 的计数路线只给线性下界（1 到 2 天）

  内容：用 `PigeonholeN.card_le_of_definableN`（已机检，一般 n：`n·|A| ≤ 3·2^{n-1}`）
  接计数引擎，得 `M ≥ 2^{n-1} / (3·2^{n-1}/n) = n/3`；再证 `n/3 < 2^{n/2-1}`
  （n ≥ 6 起，`norm_num` 加 `nlinarith`）。打包成一条：宽度 3 的容量乘计数路线对
  每个 n 只给 `⌈n/3⌉` 项，与宽度 2 的真值 `2^{n/2-1}` 差一个指数。

  为什么值：把 11 个 per-n 容量文件（`Width3Capacity5` 到 `Width3Capacity11`，见
  `LADDER.md` 十四）的方法论一次性收口，结论从「每个 n 一个区间」升级为「这条路线的
  天花板是线性」。`LADDER.md` 里 `count_bound_degenerates` 只在 n=4 说了「只剩 2 项」，
  一般 n 的版本还没有。

  风险：低。唯一坑是 `Definable3N`（集合口径）到 `Term`（列表口径）的一般 n 桥；
  per-n 版本 `definable_of_term`（`Width3Capacity7.lean:189`）有，一般 n 要 30 到 60 行。

  失败退到：桥写不动就只证算术部分（`n/3` 与 `2^{n/2-1}` 的比较），把「计数路线」
  标成纸面结论，其余照发。

  ── 本文件的读法（三种可能读法，取最弱的那种） ──

  (A) 「路线保证」读法（弱，最可辩护）：凡 `m` 个 3-CNF 可定义、只含奇重量点的
      term 覆盖全部奇点，就有 `n ≤ 3m`，即 `m ≥ ⌈n/3⌉`。本文件 `width3_count_linear`。
  (B) 「除法定值」读法：`m ≥ 2^{n-1} / (3·2^{n-1}/n) = n/3`，取整恰为 `⌈n/3⌉`。
      作为 (A) 的推论 `/ 3` 形式给出（`width3_terms_ceil`）。
  (C) 「够不着指数」读法：`⌈n/3⌉ < 2^{n/2-1}`（n ≥ 6）。`count_route_under_width2`。
  三条互不冲突；(A) 与 (C) 都不需要把 `Definable3N` 桥回 `Term` 列表，直接吃
  `PigeonholeN` 的一般 n 定理。报告说的「桥」在本路线里其实已由
  `PigeonholeN.card_le_of_definableN` 的 `Definable3N` 口径替我们做完。

  ── 数字先验（写界之前代具体数，按 AGENTS.md 第 5 条） ──
  n=4：鸽笼上界 ⌊3·8/4⌋=6，路线给 ⌈4/3⌉=2，宽度 2 真值 2^{2-1}=2 ⇒ 打平（门槛前）。
  n=5：鸽笼 ⌊3·16/5⌋=9（真值 8），路线 ⌈5/3⌉=2，宽度 2 真值 2^{2-1}=2 ⇒ 打平。
  n=6：鸽笼 ⌊3·32/6⌋=16（真值 16），路线 ⌈6/3⌉=2，宽度 2 真值 2^{3-1}=4 ⇒ 2<4。
  n=7：鸽笼 ⌊3·64/7⌋=27（Lean 内 26，真值 24），路线 ⌈7/3⌉=3，真值 2^{3-1}=4 ⇒ 3<4。
  n=8：鸽笼 ⌊3·128/8⌋=48（Lean 内 47），路线 ⌈8/3⌉=3，真值 2^{4-1}=8 ⇒ 3<8。
  所以判死的严格门槛是 n ≥ 6（n=4/5 打平，正是`2^{⌈n/2⌉-1}` 还没拉开的地方）。

  零 `sorry` / 零 `admit` / 零新增 `axiom` / 不用 `native_decide`。
-/
import PvsNP.PigeonholeN
import PvsNP.Depth3LowerGeneral

namespace PvsNP.Width3LinearOnly

open PvsNP.EvenCovered
open Finset

set_option linter.unusedVariables false

/-! ## 0 奇点集的基数（一般 n） -/

/-- `#OddSetN n = 2^{n-1}`（`n ≥ 1`）。由 `EvenSetN` 对半分得。 -/
theorem oddSetN_card {n : Nat} (hn : 1 ≤ n) : (OddSetN n).card = 2 ^ (n - 1) := by
  have hsum := PvsNP.PigeonholeN.evenSetN_add_oddSetN n
  have heq := PvsNP.PigeonholeN.evenSetN_card hn
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [pow_succ]
  omega

/-! ## 1 覆盖引理：`2^{n-1} ≤ Σ |A i|`（双计数，一般 n） -/

/-- 被一族集合覆盖的奇点：基数不超过各项基数之和。
    逐点指示函数求和再交换次序（不是并集基数不等式）。 -/
theorem oddCover_sum {n m : Nat} (A : Fin m → Finset Nat)
    (hsub : ∀ i, A i ⊆ OddSetN n) (hcov : ∀ x ∈ OddSetN n, ∃ i, x ∈ A i) :
    (OddSetN n).card ≤ ∑ i : Fin m, (A i).card := by
  calc (OddSetN n).card
      = ∑ _x ∈ OddSetN n, (1 : Nat) := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ x ∈ OddSetN n, ∑ i : Fin m, (if x ∈ A i then 1 else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨i, hi⟩ := hcov x hx
        have hsingle := Finset.single_le_sum
          (f := fun j : Fin m => if x ∈ A j then (1 : Nat) else 0)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        simpa [hi] using hsingle
    _ = ∑ i : Fin m, ∑ x ∈ OddSetN n, (if x ∈ A i then 1 else 0) := Finset.sum_comm
    _ = ∑ i : Fin m, (A i).card := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.card_filter]
        congr 1
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub i h, h⟩⟩

/-! ## 2 主判死定理：任何「容量 ≤ 鸽笼」的路线都只给 `n ≤ 3m` -/

/-- **一般化的路线定理**：每项容量 `≤ C`，只要 `C ≤ ⌊3·2^{n-1}/n⌋`（鸽笼的那个
    上界），覆盖全部 `2^{n-1}` 个奇点就强制 `n ≤ 3m`。
    这条形式让「容量收得更紧」（如 n=8 的 47、n=7 的 26）也能直接代入：
    收得更紧只是 `C` 更小，前提更容易满足，结论不变。 -/
theorem width3_count_linear_of_cap {n m C : Nat} (hn : 1 ≤ n)
    (hC : C ≤ 3 * 2 ^ (n - 1) / n) (A : Fin m → Finset Nat)
    (hsub : ∀ i, A i ⊆ OddSetN n) (hcap : ∀ i, (A i).card ≤ C)
    (hcov : ∀ x ∈ OddSetN n, ∃ i, x ∈ A i) : n ≤ 3 * m := by
  have hcover : 2 ^ (n - 1) ≤ ∑ i : Fin m, (A i).card := by
    rw [← oddSetN_card hn]
    exact oddCover_sum A hsub hcov
  have hle : ∑ i : Fin m, (A i).card ≤ m * C := by
    calc ∑ i : Fin m, (A i).card ≤ ∑ _i : Fin m, C :=
          Finset.sum_le_sum (fun i _ => hcap i)
      _ = m * C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hbase : 2 ^ (n - 1) ≤ m * (3 * 2 ^ (n - 1) / n) :=
    le_trans (le_trans hcover hle) (Nat.mul_le_mul_left m hC)
  have hK : n * (3 * 2 ^ (n - 1) / n) ≤ 3 * 2 ^ (n - 1) :=
    Nat.mul_div_le (3 * 2 ^ (n - 1)) n
  have hmul : n * 2 ^ (n - 1) ≤ n * (m * (3 * 2 ^ (n - 1) / n)) :=
    Nat.mul_le_mul_left n hbase
  have hchain : n * 2 ^ (n - 1) ≤ m * (3 * 2 ^ (n - 1)) := by
    calc n * 2 ^ (n - 1) ≤ n * (m * (3 * 2 ^ (n - 1) / n)) := hmul
      _ = m * (n * (3 * 2 ^ (n - 1) / n)) := by ring
      _ ≤ m * (3 * 2 ^ (n - 1)) := Nat.mul_le_mul_left m hK
  have hpos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by norm_num)
  have h2 : 2 ^ (n - 1) * n ≤ 2 ^ (n - 1) * (3 * m) := by
    calc 2 ^ (n - 1) * n = n * 2 ^ (n - 1) := Nat.mul_comm _ _
      _ ≤ m * (3 * 2 ^ (n - 1)) := hchain
      _ = 2 ^ (n - 1) * (3 * m) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hpos

/-- **S1 主定理（一般 n）**：`m` 个 3-CNF 可定义、只收奇重量点的 term 覆盖全部
    奇点 ⇒ `n ≤ 3m`。即计数路线保证的项数只有 `⌈n/3⌉`，与 n 线性。 -/
theorem width3_count_linear {n m : Nat} (hn : 1 ≤ n) (A : Fin m → Finset Nat)
    (hsub : ∀ i, A i ⊆ OddSetN n) (hdef : ∀ i, Definable3N n (A i))
    (hcov : ∀ x ∈ OddSetN n, ∃ i, x ∈ A i) : n ≤ 3 * m :=
  width3_count_linear_of_cap (C := 3 * 2 ^ (n - 1) / n) hn (le_refl _) A hsub
    (fun i => PvsNP.PigeonholeN.card_le_div_of_definableN hn (A i) (hsub i) (hdef i)) hcov

/-- 取整形式：条数至少 `⌈n/3⌉ = (n+2)/3`。 -/
theorem width3_terms_ceil {n m : Nat} (hn : 1 ≤ n) (A : Fin m → Finset Nat)
    (hsub : ∀ i, A i ⊆ OddSetN n) (hdef : ∀ i, Definable3N n (A i))
    (hcov : ∀ x ∈ OddSetN n, ∃ i, x ∈ A i) : (n + 2) / 3 ≤ m := by
  have h := width3_count_linear hn A hsub hdef hcov
  omega

/-! ## 3 算术判死：`⌈n/3⌉ < 2^{⌊n/2⌋-1}`（n ≥ 6） -/

/-- 关键算术（带 +2 的强形式，便于归纳）：`n + 2 < 3·2^{n/2-1}`，n ≥ 6。
    两步归纳：`n → n+2` 时右边翻倍，左边只加 2。
    代数字：n=6 8<12；n=7 9<12；n=8 10<24；n=9 11<24。 -/
theorem shift_lt_exp : ∀ n, 6 ≤ n → n + 2 < 3 * 2 ^ (n / 2 - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 8 with hlt | hge
    · interval_cases n <;> norm_num
    · have ih' := ih (n - 2) (by omega) (by omega)
      have hexp : n / 2 - 1 = (n - 2) / 2 - 1 + 1 := by omega
      have hpow : 2 ^ (n / 2 - 1) = 2 ^ ((n - 2) / 2 - 1) * 2 := by
        rw [hexp, pow_succ]
      rw [hpow]
      have h2 : 3 * (2 ^ ((n - 2) / 2 - 1) * 2)
          = 2 * (3 * 2 ^ ((n - 2) / 2 - 1)) := by ring
      rw [h2]
      omega

/-- **S1 判死（主形式）**：n ≥ 6 时，路线保证的条数 `⌈n/3⌉` 严格小于
    宽度 2 的精确容量 `2^{⌈n/2⌉-1}` 的弱化版 `2^{⌊n/2⌋-1}`。
    因此「宽度 3 容量乘计数」这条路线即使容量定理完美，也差一个指数。 -/
theorem count_route_under_width2 {n : Nat} (hn : 6 ≤ n) :
    (n + 2) / 3 < 2 ^ (n / 2 - 1) := by
  have h := shift_lt_exp n hn
  rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)]
  calc n + 2 < 3 * 2 ^ (n / 2 - 1) := h
    _ = 2 ^ (n / 2 - 1) * 3 := by ring

/-- 不带取整的版本（报告原文的字面陈述）：`n/3 < 2^{n/2-1}`，n ≥ 6。 -/
theorem linear_under_width2 {n : Nat} (hn : 6 ≤ n) : n / 3 < 2 ^ (n / 2 - 1) :=
  lt_of_le_of_lt (Nat.div_le_div_right (by omega)) (count_route_under_width2 hn)

/-! ## 4 代数字核对（n = 5/6/7/8；门槛 n ≥ 6，n = 5 处打平） -/

example : (5 + 2) / 3 = 2 ∧ 2 ^ (5 / 2 - 1) = 2 := by norm_num
example : (6 + 2) / 3 = 2 ∧ 2 ^ (6 / 2 - 1) = 4 := by norm_num
example : (7 + 2) / 3 = 3 ∧ 2 ^ (7 / 2 - 1) = 4 := by norm_num
example : (8 + 2) / 3 = 3 ∧ 2 ^ (8 / 2 - 1) = 8 := by norm_num

/-! ## 5 11 个 per-n 容量文件的方法论表（LADDER.md 十四 + 补四/五/六） -/

/-- 鸽笼那一步的容量上界 `⌊3·2^{n-1}/n⌋`（`PigeonholeN.card_le_div_of_definableN`）。 -/
def pigeonholeCap (n : Nat) : Nat := 3 * 2 ^ (n - 1) / n

/-- per-n 容量阶梯：每行 `(n, 下界, Lean 内上界)`，单位是「单个宽 ≤3 term
    最多装多少个全奇重量点」（点计数，非规模）。

    来源（全部机检，n=7 的上界 24 例外见下）：
      n=4  `maxCapacity3_4_eq`（6 = 6）
      n=5  `maxCapacity3_5_eq`（8 = 8）
      n=6  `maxCapacity3_6_eq`（16 = 16）
      n=7  下界 `maxCapacity3_7_ge` = 24；Lean 内上界 `maxCapacity3_7_le_26` = 26
           （真值 24 由 `tools/n7_audit.py` 完整枚举，非 Lean 机检）
      n=8  `maxCapacity3_8_ge` = 36，`cap8_le_47` = 47
      n=9  `maxCapacity3_9_ge` = 64，`cap9_le_84` = 84
      n=10 `maxCapacity3_10_ge` = 96，`cap10_le_152` = 152
      n=11 `maxCapacity3_11_ge` = 136，`cap11_le_278` = 278

    注意每行上界都 ≤ `pigeonholeCap n`（第 6 节的 `ladder_le_pigeonhole`），
    这正是第 2 节判死定理能吃下的前提；收得更紧（47 而非 48、26 而非 27）
    只会让项数下界更强，不会与 `n ≤ 3m` 冲突。 -/
def width3CapacityLadder : List (Nat × Nat × Nat) :=
  [(4, 6, 6), (5, 8, 8), (6, 16, 16), (7, 24, 26), (8, 36, 47), (9, 64, 84),
   (10, 96, 152), (11, 136, 278)]

example : width3CapacityLadder.length = 8 := by decide

/-- 鸽笼值的具体数（n=4..11）：6, 9, 16, 27, 48, 85, 153, 279。 -/
example : pigeonholeCap 4 = 6 := by norm_num [pigeonholeCap]
example : pigeonholeCap 5 = 9 := by norm_num [pigeonholeCap]
example : pigeonholeCap 6 = 16 := by norm_num [pigeonholeCap]
example : pigeonholeCap 7 = 27 := by norm_num [pigeonholeCap]
example : pigeonholeCap 8 = 48 := by norm_num [pigeonholeCap]
example : pigeonholeCap 9 = 85 := by norm_num [pigeonholeCap]
example : pigeonholeCap 10 = 153 := by norm_num [pigeonholeCap]
example : pigeonholeCap 11 = 279 := by norm_num [pigeonholeCap]

/-- 表内每行都满足 `下界 ≤ 上界 ≤ 鸽笼值`（逐行数值验证）。 -/
theorem ladder_le_pigeonhole (p : Nat × Nat × Nat) (hp : p ∈ width3CapacityLadder) :
    p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ pigeonholeCap p.1 := by
  simp only [width3CapacityLadder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h <;>
    (subst h; norm_num [pigeonholeCap])

/-! ## 6 与 `cap8_le_47`、n=7 的 24 的相容性 -/

/-- 相容性（n=8）：`cap8_le_47` 给容量 ≤ 47，而鸽笼给 48；47 ≤ 48，
    所以判死定理的前提（容量 ≤ 鸽笼）自动满足，结论 `8 ≤ 3m` 不变。
    两端数字：36 ≤ 47 ≤ 48。 -/
example : (8 + 2) / 3 = 3 ∧ (47 : Nat) ≤ pigeonholeCap 8 := by
  refine ⟨by norm_num, by norm_num [pigeonholeCap]⟩

/-- 相容性（n=7）：Lean 内区间 `24 ≤ cap ≤ 26`（`maxCapacity3_7_bounds_26`），
    真值 24（非 Lean 枚举）；26 ≤ 27，结论仍是 `7 ≤ 3m`。 -/
example : (7 + 2) / 3 = 3 ∧ (26 : Nat) ≤ pigeonholeCap 7 := by
  refine ⟨by norm_num, by norm_num [pigeonholeCap]⟩

/-- 用更紧的容量直接喂第 2 节的路线定理：n=8、C=47 时结论仍是 `8 ≤ 3m`。
    这条把「收紧了容量会不会逃脱判死」变成一句 `omega`：
    因为 47 ≤ 48，任何满足 47 上界的族也满足鸽笼上界。 -/
example {m : Nat} (A : Fin m → Finset Nat)
    (hsub : ∀ i, A i ⊆ OddSetN 8) (hcap : ∀ i, (A i).card ≤ 47)
    (hcov : ∀ x ∈ OddSetN 8, ∃ i, x ∈ A i) : 8 ≤ 3 * m :=
  width3_count_linear_of_cap (n := 8) (C := 47) (by norm_num)
    (by norm_num [pigeonholeCap]) A hsub hcap hcov

/-- 同型（n=7、C=26）：结论 `7 ≤ 3m`。 -/
example {m : Nat} (A : Fin m → Finset Nat)
    (hsub : ∀ i, A i ⊆ OddSetN 7) (hcap : ∀ i, (A i).card ≤ 26)
    (hcov : ∀ x ∈ OddSetN 7, ∃ i, x ∈ A i) : 7 ≤ 3 * m :=
  width3_count_linear_of_cap (n := 7) (C := 26) (by norm_num)
    (by norm_num [pigeonholeCap]) A hsub hcap hcov

/-- 一句话总结（也代了数字）：n=7 与 n=8 上，路线给出的条数下界
    `⌈n/3⌉ = 3` 与「真值容量 24 / 上界 47 直接相除」的条数下界
    `⌈64/24⌉ = 3`、`⌈128/47⌉ = 3` 完全一致，故不矛盾。 -/
example : (64 + 24 - 1) / 24 = 3 ∧ (128 + 47 - 1) / 47 = 3 := by
  refine ⟨by norm_num, by norm_num⟩

end PvsNP.Width3LinearOnly
