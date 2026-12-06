/-
  PvsNP/Width3Capacity7Witness310.lean — 交接卡 C1 的实测结论

  **结论：310 不可达。** 对全部 25 点集 `T ⊆ {0..63}`，「Hamming 距离 1 或 2 的有序点数」
  的真实最大值是 **306**，由 `T = {0,…,24}`（即 `Finset.range 25`）取到，本文件机检：
    * `T306_subset` / `T306_card` / `T306_count`（`native_decide`，实值 306）。
  `Width3Capacity7Assembly.assembly_25_le_310` 给出的 310 只是「四块各项上界之和」的
  算术上界，不是可达值——它把每个块对的**各自**上界相加，但这些上界无法同时取到
  （见下方不可达性说明）。因此原任务「造 310 的见证点集」不可能完成。

  不可达性证据（Python 穷举，脚本与日志见 `/tmp/feas.py` / `/tmp/feas_out.txt`）：
  按 bit4/bit5 分四块，块大小 `(p0,p1,p2,p3)` 和为 25。总有序点数
      = 2Σ f4(Aᵢ) + Σ_相邻 U4(Aᵢ,Aⱼ) + Σ_对角 2·|Aᵢ ∩ Aⱼ|，
  故「达到某项上界之和」⇔ 每一项都取到各自最大值。逐项最大值只可能来自
  `f4tab`/`U4tab` 的极值集，枚举这些极值集（C(16,8)=12870 全枚举，8 点集里
  `f4 = 24` 的仅 10 个；7 点 80 个、6 点 400 个、5 点 16 个、4 点 120 个 …）并检查
  「所有块对同时取到上界」的相容性：
    * 上界 310 的 20 组块大小 `(p0..p3)`（如 `(1,8,8,8)`、`(8,8,7,2)` …）——全部无解；
    * 上界 308 的 8 组（如 `(8,7,5,5)` …）——全部无解；
    * 上界 306 的 80 组——有解（例如 `(8,6,7,4)`：`A0={0..7}`, `A1={0..5}`,
      `A2={0..6}`, `A3={0,1,2,4}`；以及退化的 `(16,9,0,0)`）。
  所以最大值恰为 306，且被 `{0,…,24}` 达到（块大小 `(16,9,0,0)` 的特例）。
  独立的模拟退火搜索（多 restart，2 分钟）最好值也停在 306，与穷举结论一致。

  注意：本文件**不改**任何既有文件；只新增本文件。命名沿用手交卡约定的
  `Width3Capacity7Witness310.lean`，但内容如实记录 310 不可达、306 可达。
-/
import PvsNP.Width3Capacity7Tables
open Finset

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

namespace PvsNP.Width3Capacity7Witness310

open PvsNP.Width3Capacity7Tab

/-- 真实极值见证：25 个连续点 `{0,…,24}`（`Finset.range 25` 的字面量版）。 -/
def T306 : Finset Nat :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
   13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24}

theorem T306_subset : T306 ⊆ Finset.range 64 := by
  decide

theorem T306_card : T306.card = 25 := by
  decide

/-- `T306` 上「Hamming 距离 1 或 2 的有序点数」的**实测值 = 306**（不是 310）。 -/
theorem T306_count :
    ((T306.product T306).filter
        (fun p => let d := pc16 (p.1 ^^^ p.2); 1 ≤ d ∧ d ≤ 2)).card = 306 := by
  native_decide

/-- 与 `Finset.range 25` 一致（同一集合的两种写法）。 -/
theorem T306_eq_range : T306 = Finset.range 25 := by
  decide

end PvsNP.Width3Capacity7Witness310
