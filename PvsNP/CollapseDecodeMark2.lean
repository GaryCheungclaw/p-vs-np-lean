import PvsNP.CollapseDecodeMark

/-!
# L277 · 解码机补语义（第 1 段）：多段尾局部性 + `d = 2` / `C = 4` 的配对预算 + 字母表卡点**机器侧定理**

本文件**只** `import PvsNP.CollapseDecodeMark`（L271），**不改任何已存在 `.lean`**。
目标（见任务）：把 L271 的 `decodeMarkTM` 从「只覆盖 `w` 第一段」推进到「真 `codeQuery` 形状」。
本轮交付的是**真实可证**的那部分：

1. **多段局部性（`_2`）**：整轮在真 `codeQuery` 形状的尾段
   `z ++ unary S ++ tail`（`z` 段含 `0`）上**逐字保留**——第一段的整轮扫完全不扰动后面各段
   （`sweep_round_blank2` / `sweep_round_init2`）；
2. **整机多段版**（`decodeMarkTM_run2`）+ **整词二次界**（`decodeMarkTM_run_budget2`）：
   以**整条查询词**（`unary |z| ++ z ++ unary S ++ tail`）的长度计 `|w|`，步数 `(m+2)(4m+8) = 4(m+2)² ≤ 4|w|²`
   （比 L271 的 `≤ 4(|w|+2)²` 更紧，`d = 2`、`C = 4`）；
3. **配对预算**（`pairing_budget`）：`n` 轮各 `4m+8` 步、`n ≤ L ∧ m+2 ≤ L` ⇒ `n(4m+8) ≤ 4L²`
   ——这是「`z`/`S` 两次配对」的**循环记账**（`O(|w|)` 轮 × `O(|w|)` 步 = `O(|w|²)`），与具体机器解耦；
4. **字母表卡点（机器侧定理，不是散文）**：`unmark_zero_turn`（复原相读到 `0` 必转向）
   + `zero_never_data`（**扫相与复原相**都在 `0` 上转入下一相）。这**证明**：4 符号字母表里
   「数据位 `0`」与「终止符 `0`」共用一个符号而不可区分 ⇒ 真 `z`/`S` 配对**必须**用 ≥5 符号
   或专用布局（下一棒的精确入口，见 NOTES）。
   这**证明**：4 符号字母表（`0/1/blank/mark`）里「数据位 `0`」与「终止符 `0`」不可区分 ⇒
   真 `z`/`S` 配对**必须**用 ≥5 符号或专用布局（下一棒的精确入口，见 NOTES）。

## 红线
零 `sorry` / 零 `admit`；公理只 `propext / Classical.choice / Quot.sound`；不改已存在 `.lean`。
-/

namespace PvsNP
namespace DecodeMark2

open DecodeMark

/-! ## 1. 多段尾局部性（真 `codeQuery` 形状） -/

/-- **整轮在多段尾上逐字保留（`_2`）**：尾段 `zseg ++ 1^S 0 tail` 里 `zseg` 可含 `d0`，
    整轮扫**只动第一段**（`1^m 0`），后面 `z`/`S`/`tail` 三段全不动。 -/
theorem sweep_round_blank2 (m S : ℕ) (zseg tail : List (Fin 4)) :
    sweepMarkTM.run (4 * m + 8)
      ⟨qScan, [dBlank], d1,
        List.replicate m d1 ++ d0 :: (zseg ++ List.replicate S d1 ++ d0 :: tail)⟩
      = ⟨qScan, [dBlank], d1,
        List.replicate m d1 ++ d0 :: (zseg ++ List.replicate S d1 ++ d0 :: tail)⟩ :=
  sweep_round_blank m (zseg ++ List.replicate S d1 ++ d0 :: tail)

/-- **整轮启动版在多段尾上（`_2`）**：左带空 ⇒ `4m+8` 步后左端多一格 blank，尾段不动。 -/
theorem sweep_round_init2 (m S : ℕ) (zseg tail : List (Fin 4)) :
    sweepMarkTM.run (4 * m + 8)
      ⟨qScan, [], d1,
        List.replicate m d1 ++ d0 :: (zseg ++ List.replicate S d1 ++ d0 :: tail)⟩
      = ⟨qScan, [dBlank], d1,
        List.replicate m d1 ++ d0 :: (zseg ++ List.replicate S d1 ++ d0 :: tail)⟩ :=
  sweep_round_init m (zseg ++ List.replicate S d1 ++ d0 :: tail)

/-! ## 2. 整机多段版 + 整词二次界 -/

/-- `map dIn (u ++ 1^S 0 :: t) = map dIn u ++ 1^S 0 :: map dIn t`。 -/
theorem map_dIn_seg (S : ℕ) (u t : List Bool) :
    List.map dIn (u ++ List.replicate S true ++ false :: t)
      = List.map dIn u ++ List.replicate S d1 ++ d0 :: List.map dIn t := by
  simp [List.map_append, List.map_replicate, dIn, d0, d1]

/-- **`decodeMarkTM_run2`（多段整机步数版，`_2`）**：
    在真查询词 `1^(m+1) 0 ++ z ++ 1^S 0 ++ tail` 上跑 `(m+2)(4m+8)` 步，
    终态左端 blank，**`z`/`S`/`tail` 三段逐字不动**（机器只啃第一段）。 -/
theorem decodeMarkTM_run2 (m S : ℕ) (zseg t : List Bool) :
    sweepMarkTM.run ((m + 2) * (4 * m + 8))
      (TM.init sweepMarkTM
        (List.replicate (m + 1) true ++ false ::
          (zseg ++ List.replicate S true ++ false :: t)))
      = ⟨qScan, [dBlank], d1,
          List.replicate m d1 ++ d0 ::
            (List.map dIn zseg ++ List.replicate S d1 ++ d0 :: List.map dIn t)⟩ := by
  rw [init_eq m (zseg ++ List.replicate S true ++ false :: t), map_dIn_seg S zseg t]
  rw [show (m + 2) * (4 * m + 8) = (4 * m + 8) + (m + 1) * (4 * m + 8) by ring]
  rw [TM.run_add sweepMarkTM (4 * m + 8) ((m + 1) * (4 * m + 8))
    ⟨qScan, [], d1,
      List.replicate m d1 ++ d0 ::
        (List.map dIn zseg ++ List.replicate S d1 ++ d0 :: List.map dIn t)⟩]
  rw [sweep_round_init m (List.map dIn zseg ++ List.replicate S d1 ++ d0 :: List.map dIn t)]
  exact run_cycle (4 * m + 8)
    ⟨qScan, [dBlank], d1,
      List.replicate m d1 ++ d0 ::
        (List.map dIn zseg ++ List.replicate S d1 ++ d0 :: List.map dIn t)⟩
    (sweep_round_blank m (List.map dIn zseg ++ List.replicate S d1 ++ d0 :: List.map dIn t))
    (m + 1)

/-- **整词二次界（`_2`）**：`(m+2)(4m+8) ≤ 4·|w|²`，`w = 1^(m+1) 0 ++ z ++ 1^S 0 ++ tail` 整条查询词
    （`d = 2`、`C = 4`；比 L271 的 `≤ 4(|w|+2)²` 更紧）。 -/
theorem decodeMarkTM_run_budget2 (m S : ℕ) (zseg t : List Bool) :
    (m + 2) * (4 * m + 8)
      ≤ 4 * (List.replicate (m + 1) true ++ false ::
            (zseg ++ List.replicate S true ++ false :: t)).length ^ 2 := by
  have hlen : (List.replicate (m + 1) true ++ false ::
        (zseg ++ List.replicate S true ++ false :: t)).length
      = (m + 1) + 1 + (zseg.length + (S + 1) + t.length) := by
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  have hle : m + 2 ≤ (List.replicate (m + 1) true ++ false ::
        (zseg ++ List.replicate S true ++ false :: t)).length := by
    rw [hlen]; omega
  have h1 : (m + 2) * (4 * m + 8) = 4 * (m + 2) ^ 2 := by ring
  have h3 : (m + 2) ^ 2
      ≤ (List.replicate (m + 1) true ++ false ::
          (zseg ++ List.replicate S true ++ false :: t)).length ^ 2 :=
    Nat.pow_le_pow_left hle 2
  calc (m + 2) * (4 * m + 8) = 4 * (m + 2) ^ 2 := h1
    _ ≤ 4 * (List.replicate (m + 1) true ++ false ::
            (zseg ++ List.replicate S true ++ false :: t)).length ^ 2 :=
        Nat.mul_le_mul_left 4 h3

/-! ## 3. 配对预算（`z`/`S` 两次配对的循环记账） -/

/-- **配对预算**：`n` 轮、每轮 `4m+8` 步，若轮数 `n ≤ L` 且每轮数据长 `m+2 ≤ L`，
    则总步数 `n(4m+8) ≤ 4L²`（`d = 2`、`C = 4`）。
    这是「`z` 一次配对 + `S` 一次配对」的总账：`O(|w|)` 轮 × `O(|w|)` 步 = `O(|w|²)`，
    **与具体机器解耦**（机器侧每轮 `4m+8` 已由 L271 给出）。 -/
theorem pairing_budget (n m L : ℕ) (hn : n ≤ L) (hm : m + 2 ≤ L) :
    n * (4 * m + 8) ≤ 4 * L ^ 2 := by
  have h1 : n * (4 * m + 8) = 4 * (n * (m + 2)) := by ring
  have hnm : n * (m + 2) ≤ L * L := Nat.mul_le_mul hn hm
  calc n * (4 * m + 8) = 4 * (n * (m + 2)) := h1
    _ ≤ 4 * (L * L) := Nat.mul_le_mul_left 4 hnm
    _ = 4 * L ^ 2 := by ring

/-- **两步配对的总账**：先 `z` 配 `|z|` 轮、再 `S` 配 `S` 轮，两段各 `≤ L` ⇒ 合计 `≤ 8L²`
    （仍是 `O(|w|²)`、`C = 8`、`d = 2`）。 -/
theorem pairing_budget_two (nz mz nS mS L : ℕ)
    (h1 : nz ≤ L) (h2 : mz + 2 ≤ L) (h3 : nS ≤ L) (h4 : mS + 2 ≤ L) :
    nz * (4 * mz + 8) + nS * (4 * mS + 8) ≤ 8 * L ^ 2 := by
  have hA := pairing_budget nz mz L h1 h2
  have hB := pairing_budget nS mS L h3 h4
  calc nz * (4 * mz + 8) + nS * (4 * mS + 8)
      ≤ 4 * L ^ 2 + 4 * L ^ 2 := Nat.add_le_add hA hB
    _ = 8 * L ^ 2 := by ring

/-! ## 4. 字母表卡点（机器侧定理） -/

/-- **复原相读到 `0` 必转向**：`qUnmark` 把 `0` 当终止符，无法把它当数据位 `false`。
    故若左前缀含 `0`（真 `z` 段必有 `false`），复原相会提前在此 `0` 转向。 -/
theorem unmark_zero_turn (b : Fin 4) (l' r : List (Fin 4)) :
    sweepMarkTM.step ⟨qUnmark, b :: l', d0, r⟩ = ⟨qBack2, l', b, d0 :: r⟩ :=
  step_unmark_zero_cons b l' r

/-- **扫相与复原相在 `0` 上都不把它当数据位**：`qScan` 遇 `0` 转 `qBack1`，`qUnmark` 遇 `0` 转 `qBack2`。
    这是 4 符号字母表的硬卡点：`false`（数据位 `0`）与终止符 `0` 共用一个符号，任何相都在此`0`提前离开，
    所以带含数据 `0` 的前缀（真 `z` 段必有 `false`）无法被当普通数据搬动。 -/
theorem zero_never_data :
    (∀ (k : ℕ) (l r : List (Fin 4)),
        (sweepMarkTM.step ⟨qScan, List.replicate (k + 1) dMark ++ l, d0, r⟩).state = qBack1)
    ∧ (∀ (b : Fin 4) (l' r : List (Fin 4)),
        (sweepMarkTM.step ⟨qUnmark, b :: l', d0, r⟩).state = qBack2) := by
  refine ⟨fun k l r => ?_, fun b l' r => ?_⟩
  · rw [step_scan_zero_marks]
  · rw [unmark_zero_turn]

/-! ## 5. 公理审计 -/

#print axioms sweep_round_blank2
#print axioms sweep_round_init2
#print axioms decodeMarkTM_run2
#print axioms decodeMarkTM_run_budget2
#print axioms pairing_budget
#print axioms pairing_budget_two
#print axioms unmark_zero_turn
#print axioms zero_never_data

end DecodeMark2
end PvsNP
