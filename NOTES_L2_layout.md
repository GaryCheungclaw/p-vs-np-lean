# L2 结案：工作带布局 `Layout`（2026-11-26 深夜，`PvsNP/PolyLayout.lean`）

**一句话**：`NOTES_G1.md` 说「缺的不是常数，是一份布局定义」。这份定义在这里：
`Layout`（15 个可计算字段）+ `Legal`（10 条物理合法性）。`Legal` 把 `npad / u / pad2 / kk`
**全部压到 `≤ W`**，于是 `tail3steps_unbounded`（`npad` 真自由）在合法布局上不再成立，
五条长度账**除 `|A|` 外全部无条件**；`perRound_stepsOnInput` 的十一条前提**全部消掉**。

零 sorry / 零 admit；公理只有 `propext / Classical.choice / Quot.sound`（Audit 已加 13 条）。

---

## 1. layout 是什么（`PvsNP/PolyLayout.lean`）

```lean
structure Layout where
  W : ℕ                     -- 格宽（CfgCodec.encCellW 的 W）
  m : ℕ                     -- 候选格值（oneStep 的新状态）
  q : ℕ                     -- 状态号
  a : ℕ                     -- 头格值
  v : ℕ                     -- 下一格值
  k : ℕ                     -- 抄写源段长度（阶段 6/7 的 o^(k+1)）
  A : List (ℕ × Bool)       -- 被模拟配置的格区（.2 = false ⇒ 格已写满）
  npad : ℕ                  -- 阶段 9 本格前导空白
  u : ℕ                     -- 阶段 9 本格一元段
  pad2 : ℕ                  -- 阶段 10 目标格宽度
  kk : ℕ                    -- 阶段 10 新状态源长
  pad1 : ℕ                  -- 阶段 8 搬运目标格宽
  k1 k2 k3 : ℕ              -- 阶段 8 三个搬运段（q' / g' / dir）
```

**每一项都是 `ℕ` 或 `List`，没有 `∃`。** 合法性（= 「带上真的摆得下」）：

```lean
structure Legal (L : Layout) : Prop where
  mW  : L.m  + 2 ≤ L.W - 1        -- slotWriteS 的前提（逐字同 oneStepSteps_le_quad）
  qW  : L.q  + 2 ≤ L.W
  aW  : L.a  + 2 = L.W            -- stepA 的 ha 是等式
  vW  : L.v  + 2 ≤ L.W
  kW  : L.k  + 2 ≤ L.W - 1        -- 阶段 6 copyRun 的前提
  Acell    : ∀ p ∈ L.A, p.1 + 2 ≤ L.W ∧ p.2 = false   -- stepA_run 的 hA
  headFits : L.npad + L.u + 1 ≤ L.W                   -- ★ 光标在格内
  nextFits : L.pad2 + 1 ≤ L.W                         -- ★ 下一格在格内
  srcFits  : L.kk + 2 ≤ L.pad2                        -- ★ 源段放得进目标格
  pad1W    : L.pad1 + 1 ≤ L.W
  pad1fits : L.k1 + 2 ≤ L.pad1 ∧ L.k2 + 2 ≤ L.pad1 ∧ L.k3 + 2 ≤ L.pad1
```

★ 那三条是**本批的关键**：`npad`、`u`、`pad2`、`kk` 不是「随便什么值」，
而是「格子里的位置」——格子只有 `W` 宽，所以它们必然 `≤ W`。
`tail3steps_unbounded` 说的是「**任意**段长」，这里给的是「**布局给**的段长」，
两者不矛盾：反例仍然成立、且已被 `Legal` 排除。

规范实例（合法性非空，不是空谈）：

```lean
def canon (s : SpaceDecider) (S : ℕ) : Layout where
  W := cfgW s;  m := cfgW s - 3;  q := cfgW s - 2;  a := cfgW s - 2;  v := cfgW s - 2
  k := cfgW s - 3;  A := List.replicate S (0, false)
  npad := cfgW s - 3;  u := 0;  pad2 := cfgW s - 2;  kk := 0
  pad1 := cfgW s - 1;  k1 := 0;  k2 := 0;  k3 := 0

theorem canon_legal (s) (S) : Legal (canon s S)          -- ✅
theorem canon_A_length (s) (S) : (canon s S).A.length = S -- ✅（等式）
```

---

## 2. 五条长度账：证出 5 条（`|A|` 那条只能给等式 + 外部多项式前提）

| 账 | 结论 | 定理 | 无条件？ |
|---|---|---|---|
| `npad` | `≤ W ≤ n+1` | `Legal.npad_le` | ✅ 由 `headFits` |
| `u` | `≤ W ≤ n+1` | `Legal.u_le` | ✅ 由 `headFits` |
| `pad2` | `≤ W ≤ n+1` | `Legal.pad2_le` | ✅ 由 `nextFits` |
| `kk` | `≤ pad2 ≤ W ≤ n+1` | `Legal.kk_le` | ✅ 由 `srcFits` + `nextFits` |
| `|A|` | `= S`（`canon`） | `canon_A_length` | ⚠️ **等于分配的空间**，多项式性是**外部前提**（= G5 的 `S`）；取 `S x = |x|^d + d` 时自动（`stepsOnInput_pow_add`） |

另外顺带（同一套 `Legal`）：`m, q, a, v, k ≤ W`、`k1, k2, k3 ≤ pad1 ≤ W`、
每格值 `≤ W`（`Legal.m_le` / `q_le` / `a_le` / `v_le` / `k_le` / `pad1_le` / `A_cells`）。

**为什么 `|A|` 不是「证不出来」而是「本来就不是输入的函数」**：`A` 是被模拟机器跑起来
占的格数。布局把它**分配**成 `S` 格（`canon_A_length` 是等式），核账变成「`S` 是多项式」——
这条在 `SpaceDecider.d` 的口径下就是 `S = |x|^d + d`，`stepsOnInput_pow_add` 证明它自动是
多项式（`C = 2d+2, D = d`）。所以 `|A|` 的账是**有条件成立、条件可自动满足**，不是空白。

---

## 3. 收口

1. **任何合法布局**：`perRound_steps_le_of_legal`
   ```
   Legal L → W ≤ n+1 → |A| ≤ n → oneStepSteps + 1 + tail3steps ≤ 600·(n+1)²
   ```
   零 `PolyStep` / 零 `StepsOnInput` 假设。
2. **`StepsOnInput` 版**：
   * `perRound_stepsOnInput_of_space`：前提只剩 `StepsOnInput S`（**唯一真外部的** = 空间界）。
   * `perRound_stepsOnInput_canon`：**完全无条件**（`S x = |x|^d + d`）。
     实现方式是**直接调 `G1.perRound_stepsOnInput`**，把它的 11 条前提逐条消掉
     （10 条是 `stepsOnInput_const`，`|A|` 那条是 `stepsOnInput_pow_add`）。
3. 附带 `stepBsteps_le_of_legal`：阶段 7▸11 整链 `≤ 420·(n+1)²`（含 4 个 `csteps`）。
4. **`PolyStep` 层（长度口径，`SpaceDecider.d` 那一侧吃的正是这个）**：
   * `polyStep_pow_add : PolyStep (n ↦ n^d + d)`；
   * `perRoundSteps_polyStep_of_space`：前提只剩 `PolyStep S`；
   * `perRoundSteps_polyStep_canon`：**完全无条件**。

也就是两个口径（`List Bool → ℕ` 与 `ℕ → ℕ`）都收口了：
`perRound_stepsOnInput_canon`（输入带）+ `perRoundSteps_polyStep_canon`（长度）。

---

## 4. 还没做的（别哄）

* **铺带机不存在**：`canon` 是一条 `Layout`，**不是** `TM`。把「表头 `TapeTable.layoutOf`
  + 本文件的工作区」真的写到输入带上、并证 `run` 起点等于 `stepAIn` / `stepBIn` 的
  那个机器，仍然没有。G2（整链步数 ↔ 真实 decider 整趟）还是空着。
* **`rounds = 2^m` 仍然不是多项式**（`not_polyStep_enum_loop`）。所以
  `perRound_stepsOnInput_canon` 只解决「**一趟**」，不解决「整趟」。
* `Legal` 的 `kW`（`k + 2 ≤ W - 1`）是仓库既有定理的前提，比物理需要（`k + 2 ≤ W`）
  紧 1；我没有改它（改既有陈述 = 另一件事），只把布局钉在它允许的范围内。

## 5. `SpaceDecider.d` 能不能填？

**能填，但只到「一趟」**：

* `perRound_stepsOnInput_canon : ∀ s d, StepsOnInput (每趟步数)` —— **无条件**，
  于是 `SpaceDecider.d` 里「一趟的步数是 `|x|^d` 量级」这一项**不再是假设**。
* 但 `d` 要管「整趟」，就还要 `rounds = 2^m` 那一项，而它**不是多项式**
  （`routeA_unavailable_for_enum_loop`），只能走路线 B 的 `configCount`，
  缺 **G4 的纯算术**（`2^m ≤ (m+1)^S` 一类）。
* 所以：`d` 的**形状**现在可以写成 `max (每趟的 C, D) + 1`，其中 `C = 2d+2`、
  `D = d` 都是显式的；**但「一个 `d` 管所有输入」的最后一步仍然卡在 G4**，
  不是卡在布局上 —— 布局这块（本文件）已经补完。

**结论**：布局定义 ✅；五条长度账 ✅（`|A|` 靠 `S = n^d+d` 自动）；每趟步数无条件 ✅；
`d` 的整趟版 ❌（缺 G4，与布局无关）。
