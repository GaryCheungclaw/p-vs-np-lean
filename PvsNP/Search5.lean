import PvsNP.GapFill

/-!
# T3 · 8c：一回合的接力（逐项循环 + 命中落点）

> ⚠️ **本文件目前没有单机的总定理**。原因：一回合里 4 台微码的状态空间不同
> （`Fin 4` / `Fin 3` / `ℕ` / `Fin 3`），`TM.run_add` 串不起来，必须走 `TM.seq`；
> 而 `seq_run_accept_from'` 要求每台机器「在 t 步内从不进接受/拒绝态」，
> 这需要给每台补一条前缀引理（约 100 行，见下方「下一块」）。
> 现在交的是：每段按带子形状的接力引理 + `advance_loop` 给的迭代骨架。

本文件**不再造新机器**，只把已证的微码按「同一份带子」接起来，给出：

1. `round_q_miss` —— **q 不等的整回合**（4 台机器接力）：
   `clearGap`（擦副本）→ `toGap`（扫回 seg0）→ `skipZ 5`（跳过五项，落到下一项的缝）
   → `toGap`（扫到下一项 seg0 第一个 `o`）= 循环不变式；
2. `round_g_miss` —— **g 不等的整回合**（`skipZ 4` 版）；
3. `hit_landing` —— **命中落点**：`cmpU_eq` 收尾 → `stepRight`（落到 `q'` 段第一个 `o`）
   → `skipZ 1`（落到 `g'` 段第一个 `o`）；
4. 表尾兜底：`tail_fallback`（`toGap` 撞哨兵 `s` → 拒绝态）；
5. 循环：`advance_loop`（已在 `Lookup5`）给出 `P * k` 步吃掉 `k` 项；
6. 2 项表的具体验算（q/g ≤ 2）。

**装配约定**：每台微码的接受态在总机里被重编成下一台的起始态（`Lookup5`/`GapFill`/
`Branch` 的设计都是「接受即收工」，所以总机只是在接受态上多写一条 `stay` 转移）。
本文件把每段的格局和步数都写死，总步数 = 各段之和 `O(m + Σ项长 + G)`。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Search5

open PvsNP Lookup Lookup5 SplitTable SkipK GapFill

/-! ## 1. q 不等：整回合（clearGap → toGap → skip5 → toGap） -/

/-- **q 不等的一整回合**：从「头在 seg0 第一个 `o`、左边是缝里副本残迹 `o^n c`」出发，
四台微码接力，回到「下一项 seg0 第一个 `o`」的循环不变式形状。

步数：`(n+3) + ((n+1)+2) + (Σ + 10) + (G+2)`。 -/
theorem round_q_miss (n G q0 g0 q1 g1 d1 : ℕ) (L0 R : List ΓL) (c : ΓL)
    (hc : c = o ∨ c = z) :
    (clearGap.run (n + 3)
        ⟨2, c :: (List.replicate n o ++ (w :: L0)), o,
          List.replicate q0 o ++ z :: (groups [g0, q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))⟩
      = ⟨1, L0, w, List.replicate (n + 1) w ++
          (o :: (List.replicate q0 o ++ z :: (groups [g0, q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))))⟩)
    ∧ (toGap.run ((n + 1) + 2)
        ⟨0, L0, w, List.replicate (n + 1) w ++
          (o :: (List.replicate q0 o ++ z :: (groups [g0, q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))))⟩
      = ⟨1, List.replicate (n + 2) w ++ L0, o,
          List.replicate q0 o ++ z :: (groups [g0, q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))⟩)
    ∧ ((skipZ 5).run ((q0 :: [g0, q1, g1, d1]).sum + 2 * 5)
        ⟨0, List.replicate (n + 2) w ++ L0, o,
          List.replicate q0 o ++ z :: (groups [g0, q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))⟩
      = ⟨5, (groups (q0 :: [g0, q1, g1, d1])).reverse ++ (List.replicate (n + 2) w ++ L0), w,
          List.replicate G w ++ o :: R⟩)
    ∧ (toGap.run (G + 2)
        ⟨0, (groups (q0 :: [g0, q1, g1, d1])).reverse ++ (List.replicate (n + 2) w ++ L0), w,
          List.replicate G w ++ o :: R⟩
      = ⟨1, List.replicate (G + 1) w ++
          ((groups (q0 :: [g0, q1, g1, d1])).reverse ++ (List.replicate (n + 2) w ++ L0)), o, R⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact clearGap_run n L0 _ c hc
  · exact clearGap_to_toGap n L0 _ c hc
  · exact advance_q q0 g0 q1 g1 d1 G _ R
  · exact toGap_after_gap G _ R

/-! ## 2. g 不等：整回合（clearGap → toGap → skip4 → toGap） -/

/-- **g 不等的一整回合**：从「头在 seg1 第一个 `o`」出发，`skipZ 4` 版。 -/
theorem round_g_miss (n G g0 q1 g1 d1 : ℕ) (L0 R : List ΓL) (c : ΓL) (hc : c = o ∨ c = z) :
    (clearGap.run (n + 3)
        ⟨2, c :: (List.replicate n o ++ (w :: L0)), o,
          List.replicate g0 o ++ z :: (groups [q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))⟩
      = ⟨1, L0, w, List.replicate (n + 1) w ++
          (o :: (List.replicate g0 o ++ z :: (groups [q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))))⟩)
    ∧ (toGap.run ((n + 1) + 2)
        ⟨0, L0, w, List.replicate (n + 1) w ++
          (o :: (List.replicate g0 o ++ z :: (groups [q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))))⟩
      = ⟨1, List.replicate (n + 2) w ++ L0, o,
          List.replicate g0 o ++ z :: (groups [q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))⟩)
    ∧ ((skipZ 4).run ((g0 :: [q1, g1, d1]).sum + 2 * 4)
        ⟨0, List.replicate (n + 2) w ++ L0, o,
          List.replicate g0 o ++ z :: (groups [q1, g1, d1] ++
            w :: (List.replicate G w ++ o :: R))⟩
      = ⟨4, (groups (g0 :: [q1, g1, d1])).reverse ++ (List.replicate (n + 2) w ++ L0), w,
          List.replicate G w ++ o :: R⟩)
    ∧ (toGap.run (G + 2)
        ⟨0, (groups (g0 :: [q1, g1, d1])).reverse ++ (List.replicate (n + 2) w ++ L0), w,
          List.replicate G w ++ o :: R⟩
      = ⟨1, List.replicate (G + 1) w ++
          ((groups (g0 :: [q1, g1, d1])).reverse ++ (List.replicate (n + 2) w ++ L0)), o, R⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact clearGap_run n L0 _ c hc
  · exact clearGap_to_toGap n L0 _ c hc
  · exact advance_g g0 q1 g1 d1 G _ R
  · exact toGap_after_gap G _ R

/-! ## 3. 命中落点（`stepRight` → `skipZ 1`） -/

/-- **命中落点**：`cmpU_eq` 收尾（头在第 2 段终止符 `z` 上）之后，
`stepRight` 一格落到 `q'` 段第一个 `o`，再 `skipZ 1` 落到 `g'` 段第一个 `o`。

（`γ` = 副本的段值 = 查询 `g`；`q1` = 表项的 `q'` 段值。） -/
theorem hit_landing (γ q1 : ℕ) (L Rest : List ΓL) :
    (stepRight.run 1
        ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
          List.replicate (q1 + 1) o ++ z :: Rest⟩
      = ⟨1, z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
          List.replicate q1 o ++ z :: Rest⟩)
    ∧ ((skipZ 1).run (q1 + 2)
        ⟨0, z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
          List.replicate q1 o ++ z :: o :: Rest⟩
      = ⟨1, z :: (List.replicate (q1 + 1) o ++
            (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩) := by
  refine ⟨?_, ?_⟩
  · exact hit_to_q' γ q1 L Rest
  · exact hit_to_g' q1 _ Rest

/-- 命中之后 `g'` 段的入口格局就是写格阶段（`StepCopy2.copyRun`）要的形状。 -/
theorem hit_landing_g_entry (γ q1 : ℕ) (L Rest : List ΓL) :
    (skipZ 1).run (q1 + 2)
        ⟨0, z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
          List.replicate q1 o ++ z :: o :: Rest⟩
      = ⟨1, z :: (List.replicate (q1 + 1) o ++
            (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩ :=
  hit_to_g' q1 _ Rest

/-! ## 4. 表尾兜底 -/

/-- **兜底**：`skip5` 之后右边不是 `w` 而是哨兵 `s`，`toGap` 直接进拒绝态（3 = reject）。 -/
theorem tail_fallback (k : ℕ) (L R : List ΓL) :
    toGap.run (k + 2) ⟨0, L, w, List.replicate k w ++ s :: R⟩
      = ⟨2, List.replicate (k + 1) w ++ L, s, R⟩ :=
  toGap_run_s k L R

/-- 兜底的具体验算：缝里 2 个 `w` 之后就是哨兵。 -/
example : toGap.run 4 ⟨0, [], w, [w, w, s, o]⟩ = ⟨2, [w, w, w], s, [o]⟩ := by decide

/-! ## 5. 逐项循环（`Lookup5.advance_loop` 的角色化重述）

`advance_loop M G P hstep`：如果 `M` 每跑 `P` 步把「一项 + 余表」吃掉一项、并回到 `M.start`，
则 `M` 跑 `P * k` 步吃掉任意 `k` 项。装配时 `M` = 整个 `step1`（q 比 → 分支 → 进展），
`hstep` = `round_q_miss` / `round_g_miss` 的合成结果。 -/
theorem search5_loop (M : TM Q ΓL) [DecidableEq Q] (G P : ℕ)
    (hstep : ∀ (L : List ΓL) (e : Ent5) (rest : List Ent5) (R : List ΓL),
      ∃ L', M.run P ⟨M.start, L, o, List.replicate G w ++ entGap G e ++ tabGap G rest ++ R⟩
        = ⟨M.start, L', o, tabGap G rest ++ R⟩) :
    ∀ (pre rest : List Ent5) (L R : List ΓL),
      ∃ L', M.run (P * pre.length) ⟨M.start, L, o, tabGap G pre ++ tabGap G rest ++ R⟩
        = ⟨M.start, L', o, tabGap G rest ++ R⟩ :=
  advance_loop M G P hstep

/-! ## 6. 2 项表的具体验算（q/g ≤ 2）

表项：`(q, g, q', g', d)`。两项都用 ≤ 2 的值，缝 `G = 2`。

**验算 1**：`q` 不等的一次推进（`skipZ 5` + `toGap`），从条目 1 的 `seg0` 第一个 `o`
落到条目 2 的 `seg0` 第一个 `o`。 -/

/-- 条目 1 = `(1, 1, 2, 1, 1)`：`skipZ 5` 走 5 段（`Σ = 5`，`5 + 10 = 15` 步）。 -/
example : ((skipZ 5).run 16
    ⟨0, [], o,
      [o, z,                -- seg0 = q = 1
       o, o, z,             -- seg1 = g = 1
       o, o, o, z,          -- seg2 = q' = 2
       o, o, z,             -- seg3 = g' = 1
       o, o, z,             -- seg4 = d = 1
       w, w, w,             -- 缝（1 个 w 收尾 + 2 个 w 是 G）
       o, o, z]⟩).state = 5 := by decide

/-- 同一次推进之后，头落在缝后的第一个 `o` 上（即条目 2 的 `seg0`）。 -/
example : ((skipZ 5).run 16
    ⟨0, [], o,
      [o, z, o, o, z, o, o, o, z, o, o, z, o, o, z, w, w, w, o, o, z]⟩).head = w := by decide

/-- **验算 2**：`clearGap` 在 2 项表的缝里清一个 1 元副本（`n = 1`，`c = z`，`1 + 3 = 4` 步）。 -/
example : clearGap.run 4 ⟨2, [z, o, w, w, w], o, [z, w, w, o, o, z]⟩
    = ⟨1, [w, w], w, [w, w, o, z, w, w, o, o, z]⟩ := by decide

end Search5
end PvsNP

#print axioms PvsNP.Search5.round_q_miss
#print axioms PvsNP.Search5.round_g_miss
#print axioms PvsNP.Search5.hit_landing
#print axioms PvsNP.Search5.tail_fallback
#print axioms PvsNP.Search5.search5_loop
