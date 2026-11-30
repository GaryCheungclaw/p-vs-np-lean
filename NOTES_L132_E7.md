# L132 · `EngineFrameGen` 收尾（相 3b）——判决：目标形**为假**，已给出机检反例 + 可无条件兑现的「像窗口」版

接 L124 的 `PvsNP/UniversalEngineFrameGen.lean`（相位 1/2/3a 已在此前三次 commit）。本轮只加该文件
**新内容**（§5），不改任何已存在 `.lean`。零 `sorry` / 零 `admit` / 零 `native_decide`；
`#print axioms` 全部 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 结论（一句话）

`EngineFrameGen k w U q a d0`（`PvsNP/UniversalStep6RouteA.lean:140`）**没有 `EntFits` 假设**，
对 `d0 ≥ w` 时为**假**。所以 `engineFrameGen_proof : EngineFrameGen k w U q a d0` 不存在——
不是「难证」，是命题本身不真。正确形态必须补 `EntFits w ⟨q,a,d0⟩ / EntFits w (entryOf U q a) /
q+2<w / a+2<w`（与 `deltaEngine_run_any` 一字不差），且「裸 `g` + 任意左帧」那一格才是相 3b 的守卫账。

## 反例的机理（§5.0/§5.1）

- `bitsList w e = (padEnt w e).map some`，`padEnt w e = padU w dst ++ padU w sym ++ padU w dir`。
- `padU w n = 1^(n+1) 0^(w-(n+1))`，长度 = `w` **仅当** `n+1 ≤ w`（`padU_length`）。
  否则长 `n+1`（新引理 `padU_length_of_le : w ≤ n → (padU w n).length = n+1`）。
- `d0 = 99, w = 3`：第三段长 `100`，入口串长 `3+3+100 = 106 ≠ 9 = 3w`（机检 `bitsList_99_len`）。
  引擎固定只走 `7w+3 = 24` 步，落点不可能是「整条 `padEnt w (entryOf U q a)` 反向 ++ L」。
- 机检（纯 `decide`，核验用）：`engineFrameGen_false : ¬ EngineFrameGen 1 3 testU 0 0 99`，
  其中 `testU` 是 `δ ≡ (0,0,stay)` 的平凡机，`lhsCfg ≠ rhsCfg` 由 `decide` 直接判定。

## 本轮新增（全部零 sorry，已 gate）

| 名 | 内容 |
|---|---|
| `padU_length_of_le` | `w ≤ n → (padU w n).length = n+1`（定宽失效的一般机制） |
| `testU` / `bitsList_99_len` / `lhsCfg` / `rhsCfg` / `lhsCfg_ne_rhsCfg` | 反例装置（`w=3,d0=99`），`decide` 机检 |
| **`engineFrameGen_false`** | **`¬ EngineFrameGen 1 3 testU 0 0 99`**（机检，`decide`，无 `native_decide`） |
| **`engineFrameGen_image`** | **像窗口版（无条件成立）**：`L0.map f6 / f6 b / rest0.map f6` 时 `EngineFrameGen` 结论逐字成立，**不需要任何守卫**——由 `UnivFinS6.mapTM_run` + 本文件 `deltaEngine_run_any`（哨兵任意 `b`）一步给出 |

`engineFrameGen_image` 就是 `EngineFrameGen` **唯一可无条件兑现**的形态（等价于已存在 `deltaEngine6_run`，
但哨兵从 `none` 放宽到任意 `b`，且逐字对上 `EngineFrameGen` 的结论形状）。

## 相 3b 还差什么（诚实记账）

要把 `EngineFrameGen`「补上假设后」从像窗口推到「裸 `g` + 任意左帧 `L`」，唯一的路是
`mapTM_run_frameS`（本文件 §2，已证）配**逐相位置追踪**：

1. 帧引理跑 `n = 7w+1`（或 `7w`，视末端计数），帧取 `Lp = L`（左，任意 `Sym6`）、`Rp = g :: rest`（右，裸）。
   底层配置取 `X = []`、`Y = (bitsList).tail`、`a = some true`。
2. **右守卫**（`Y = [] → δ ≠ right`）在整跑中**除最后一步外**为真：head 恰在 `wr q a (3w-1) → wr q a (3w)`
   那一步**右移进帧首 `g`**（此即「哨兵格原样留在头上」，`b` 的本意）。
   ⇒ 帧引理只能跑到最后一步**之前**，剩下的 2 步显式走：一步右移（写像、头落到 `g`）、
   一步 `stay`（写 `f6 (dec6 g)` = `f6 (dec6 g)`，停机）——`f6 (dec6 g)` 正是目标结论的头部。
3. **左守卫**（`X = [] → δ ≠ left`）需两条不变式：head 从不走到起点左侧（`back` 只回到 `0` 即 `back q a 0`）；
   且 `X = []` 的两个时刻 δ 分别为 right（`go1 0`）/ right（`wr q a 0`）。
4. 剩下的都是列表簿记：`(out.reverse ++ L)` 与 `(out.map f6).reverse ++ L` 的换算，
   已有 `cons_dropLast_reverse_map` / `List.map_reverse` 够用。

**这三条不变式（尤其 `back` 的落点与 `wr` 末步方向）目前没有现成定理**，需要把 `deltaEngine_run_any`
的相位分解按「左列表长度」重做一遍——这是本卡未完成的部分，也是唯一剩余的真活。
门槛清楚、无逻辑障碍，只是量大（≈ 一次完整的引擎轨迹位置账）。

## 建议（给下一棒）

1. 把目标形改成带 4 个假设的 `EngineFrameGenFits`（放进**可写**文件，别动 `UniversalStep6RouteA`），
   或直接在 A 路装配处用 `engineFrameGen_image` + 一步 `wAnchor`（L115 §7 已证一步回锚），
   绕开裸 `g`：**即让帧里永不含裸锚**——那样 §5.2 的无条件版就够，不需相 3b。
2. 若坚持证裸 `g` 的一般版：先证 `deltaEngine_run_any` 的「按位置版」——
   `∀ i ≤ 7w+3, (run i).left.length = |pre| + pos(i) ∧ dirAt i`——再喂 `mapTM_run_frameS`。

## gate（原始输出）

```
$ lake env lean PvsNP/UniversalEngineFrameGen.lean
EXIT=0   （零 error；新段落零 warning）
# print axioms engineFrameGen_false  → [propext, Classical.choice, Quot.sound]
# print axioms engineFrameGen_image  → [propext, Classical.choice, Quot.sound]
```
