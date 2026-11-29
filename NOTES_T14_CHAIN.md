# T14 · 从裸输入到枚举起跑：三段接线 + 空输入严格 `noHalt`

文件：`PvsNP/ChainWire.lean`（新文件，未改任何已存在 `.lean`）。验证：
`lake env lean PvsNP/ChainWire.lean` → **EXIT=0**，零 sorry / admit，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（`seam_zone_enum` 连公理都不用）。

## 1. 交付

| 定理 | 内容 | 步数 |
|---|---|---|
| `zone2_not_halted_inr` | `Sum.inr x`（`x ≠ rej`）不是 `zoneTM2` 的停机态（`zone_not_halted_inr` 的 `zoneTM2` 版） | — |
| **`zone_empty_nh`** | `NH (zoneTM2 t q) (init []) 4` —— **对所有 `t`**（含 `t = 0`）前 4 步沿途不停机 | 4 |
| `zone_empty_lands` | `init []` 4 步落 `homeAt (nx q t) (0^2)`（`zone_empty_start` 的别名） | 4 |
| **`zone_run_from_home`** | B 段从 A 的落点形状起跑：`⟨g(t+1), [none], some true, pack (1^(n-1))⟩` → `homeAt (Sum.inl q) (0^m)` | `2n+2tn+2t²+6t+4` |
| **`seam_shift_zone`** | A→B 接缝：两段落点带子逐字相同，只差状态一格 | 0 |
| **`seam_zone_enum`** | B→C 接缝：B 的落点带子 + 状态重贴**就是** `homeAt (Sum.inl (Sum.inl q)) (0^m)` | 0 |
| `chainSteps` / `chainSteps_eq` | 总步数闭式 `4n + 2tn + 2t² + 6t + 6` | — |
| **`chain_run`** | 全链：A 段方程 ∧ B 段方程 ∧ C 段入口等式（右嵌套 `∧`） | 见上 |
| `chain_run_steps` | 同上的「两段运行账」压缩版 | — |

`decide` 小例：`n=1,t=0`（6 步 → `0^3`）、`n=1,t=1`（16 步 → `0^5`），硬算通过。

## 2. 三段入口/出口形的精确差异（brief 第 3 条）

| | 入口 | 出口 |
|---|---|---|
| A `ShiftOne.shiftOneTM`（`Q⊕ShiftOne.WS`） | 裸 `init x`：`⟨p1, [], some x₀, pack x₁..⟩` | `homeAt (Sum.inl q₀) x` = `⟨inl q₀, [none], some x₀, pack x₁..⟩` |
| B `ZoneCtl2.zoneTM2`（`Q⊕CandZone.WS`） | `init (1^n)`：`⟨inr (g(t+1)), [], some true, pack (1^(n-1))⟩` | `homeAt (Sum.inl q) (0^m)` |
| C `EnumLoop.loopTM B`（`Qb⊕Fin 6`） | `homeAt (Sum.inl B.start) bs` | — |

差在三处，全部**只差状态那一格 / 左底一格空白**，带子像素不动：

1. **A 出口 vs B 入口**：左文 `[none]`（A 落点）vs `[]`（B 的 `init` 形）；
   台面和头完全相同（`some true, pack (1^(n-1))`）。
   *补法（最省）*：**不补转移，直接换入口形状**。`ZoneCtl2.round_run`/`all_run` 本来就带
   `P₀ : List (Option Bool)` 参数 + `hP₀ : P₀ = [] ∨ P₀ = [none]`，落点与 `P₀` 无关 ——
   所以 `zone_run_from_home` 只是把 `all_run` 在 `P₀ := [none]` 上实例化（12 行），A 段落的
   带子可以原样喂进 B 段。状态从 `Sum.inl q₀` 换成 `Sum.inr (g (t+1))` 是纯重贴，0 步。
   ⚠️ 注意由此 **B 段不走 `init`**：`init` 的左底恒 `[]`，故 `chain_run` 的 B 段前提写成
   显式配置（不是 `(zoneTM2 t q).init ...`）；`zone_contract2` 仍是「从 `init` 起跑」的版本，
   两者并存、互不干扰。
2. **B 出口 vs C 入口**：状态空间 `Q⊕WS` vs `(Q⊕WS)⊕Fin 6`，带子同形。
   *补法（最省）*：`EnumLoop.homeAt_inl` 就是为这个准备的 —— `seam_zone_enum` 直接是它的
   `.symm` + 一次 `homeAt_state_self` 重写，**0 步、零公理**。
3. **A→B 的 `n = 0` 边界**：`n = 0` 时 `1^0 = []`，A 段落点是 `homeAt (inl q₀) []` =
   `⟨inl q₀, [none], none, []⟩`，头在空白的**左端外侧**（`left = [none]` 而头是 `none`），
   而 B 的起跑形要求头是 `some true`。这不是接线能修的：空输入本来就没有「第一个 `1`」。
   *结论*：A 段只对 `n ≥ 1` 接得上（`chain_run` 的 `hn : 1 ≤ n`）；`n = 0` 走
   `ZoneCtl2.zone_empty_run2` 那条独立腿（已是绿件），不需要接线。

## 3. 为什么不是「一台机器跑完」的一句话

项目底层 `TM` 没有组合子（`TuringMachine.lean` 只有 `run`/`step`），三段又各有自己的状态空间，
所以链是由 **`run` 方程 + 接缝等式** 拼出来的，而不是单机 `run`。这不是拼凑：`TM.seq` 之类
一旦出现，需要的正是本文这两个接缝引理（带子逐字相同 + 状态重贴 0 步）作为它的正确性前提。
若后续要做 `TM.seq`，`seam_shift_zone` / `seam_zone_enum` 可直接作为其 `run` 引理的粘合件。

## 4. 剩余（非阻塞）

* `zoneTM2` 的**全趟**严格 `noHalt`（`2n+2tn+2t²+6t+4`、所有 `n`）仍未证：
  需要 `zoneTM2` 版的 `round_nh`/`all_nh`（`ZoneControl2` 只重放了 `_run` 那一族，没有 `_nh`）。
  最小补法：把 `ZoneControl.round_nh`/`all_nh` 的证明在 `zoneTM2` 上逐条重放
  （`zδ2` 与 `zδ` 在 `n ≥ 1` 路径上逐条同式，参照 T13 已做的 6 条 `_run` 重放），约 100–130 行。
  本轮只交付 4 步版（brief 要求的那条），全趟版非接线阻塞项。
* `chain_run` 的 C 段只到「入口等式」；枚举真正起跑后的一轮/整趟由 `EnumLoop.loop_round` /
  `loop_*` 提供，不需要在本文重复。
