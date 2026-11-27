# S3 回程机（carryBack）· 落库记录

> 2026-11-28 00:2x，S3 线。方案 A（去程留痕、回程沿痕左行）。
> 三件：`PvsNP/CarryBack.lean`（157 行）、`PvsNP/CarryBackCfg.lean`（111 行）、
> `PvsNP/CarryBackRead3.lean`（199 行）。零 sorry、零 admit；公理只有 `propext` / `Quot.sound`。

## 0. 结论先行

1. **方案 A 不需要给 `skipDynTM` 加字形**。`NOTES_COST_LEDGER.md` §3 原来写「要动 `skipMulTM` 的跳项相」，
   实测不成立：计数器块 `hw^q` 在计数相被擦成 `hx^q`（这就是去程留痕），表项区只有
   项体 `o` 和段尾 `z`，两侧唯一的 `hm` 正是 `SkipDyn.hctr`（计数器左墙）。所以
   「一直左行、读 `hm` 就跨过去、读 `hs` 就停」本身就是沿痕回程。
   **`skipDynTM` / `read3TM` / `skipMulTM` 一个 δ 都没动。**
2. 步数闭式（`|tbl|`、`|cfg|` 对固定机器是常数，无 big-O）：
   * 回程到计数器墙：`|A| + 1`；
   * 跨墙 + 走到配置段右墙：`|A| + |C| + 4`；
   * 读表 → 回程：`2((a+1)+(b+1)+(c+1)) + skipSteps (tbl.take q) + q + 1`。
3. 线路仍 `T·O(S)`，账是平的（每模拟一步常数 + O(S)）。

## 1. 机器 `cbTM`（`CarryBack.lean`）

状态 `0/1/2`（`2 = accept = reject = 停机`）：

| 状态 | 行为 |
|---|---|
| `0` | 读 `hm` → 写回、左移、转 `1`（跨计数器墙）；否则写回、左移、留 `0` |
| `1` | 读 `hs` → 写回、不动、转 `2`（停在配置段右墙）；否则写回、左移、留 `1` |
| `2` | 固定点 |

所有写回都是原符号：墙 `hm/hs`、擦痕 `hx^q`、项体 `o`、段尾 `z` 全部保留，下游 S4/S6 原样可用。

主规格：

```
walkGen   : ⟨0, A ++ hm :: L0, a, t⟩ ──|A|+1──▶ ⟨0, L0, hm, A^rev ++ a :: t⟩
            （hm ∉ A、a ≠ hm）
carryToCfg: ⟨0, A ++ hm :: c0 :: C ++ hs :: L1, a, t⟩
            ──|A|+|C|+4──▶ ⟨2, L1, hs, C^rev ++ c0 :: hm :: A^rev ++ a :: t⟩
            （hm ∉ A、hs ∉ C、a ≠ hm、c0 ≠ hs）
```

`A` = 表段（`o` 项体 + `z` 段尾）+ 擦痕 `hx^q`；`C` = 配置段内容（状态块 + 格块，字面无 `hs`）。

## 2. 串接 `read3TM`（`CarryBackRead3.lean`）

入口左带 = `trail tbl q ++ hm :: L0`，`trail = (segs (tbl.take q))^rev ++ hx^q`。
`read3TM` 不动左带，所以回程起点是 `out3 a b c (trail ++ hm :: L0) = pre3 ++ trail ++ hm :: L0`
（`pre3 = z o^c z o^b z o^a`）。`hm ∉ pre3`、`hm ∉ trail` 已证，直接套 `walkGen`。

```
read3_then_carry      : cbTM.run (|pre3|+|trail|+1) (hand 0 (read3Run …)) = ⟨0, L0, hm, …⟩
read3_then_carry_tape : 带子 = L0^rev ++ hm :: ((pre3 ++ trail)^rev ++ x :: r)
totalSteps            : 2((a+1)+(b+1)+(c+1)) + skipSteps (tbl.take q) + q + 1
```

`hand s c` 只换状态、带子原样（两台机器状态类型不同，按 S1b/S2 惯例给带子等式）。

## 3. 没做的事

* 回程后**进配置段内部**（定位唯一 `hx` 头标格）属于 S4，本件只到配置段右墙 `hs`。
* 与 `skipDynTM` 的整链复合（跳 q 项 → 读一项 → 回程）没做：`segs` 的项体是 `o`，
  而 `read3TM` 吃的项是 `hw` 块，两种表形态在 `SkipTM` / `Read3TM` 里还没统一（见 §4）。

## 4. 留给下一轮的问题（不是本件缺陷）

`SkipTM.segs tbl` 把每项编码成 `o^v z`（v = 项长），`Read3TM.hwEntry a b c` 是
`hw^a z hw^b z hw^c z`。跳项相 `δ` 只在 `hz` 上减计数，所以 `hw` 项体也能被「跳过」，
但一项里有 3 个 `z` 会被数成 3 项。**表项的真实存储形态**（`hw` 三块 vs `o` 块）
需要在 S2/S4 定稿时统一；本件只保证「读一项 → 回程」这一段与 `out3`/`pre3` 口径一致。
