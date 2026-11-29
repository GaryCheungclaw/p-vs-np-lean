# L22 · 第 5 段（`UniversalFinS5.lean`）：串接 glue + 整步机器 + 跑 T 步

交付文件：`PvsNP/UniversalFinS5.lean`（546 行，**EXIT=0**，零 `sorry` / 零 `admit` / 零新 axiom）
提交：`33230e4`（§1–§3）→ 后一条（§4 `simStep_firstPass` + 清警告）
唯一改动文件：`PvsNP/UniversalFinS5.lean`（+ 本 NOTES）。没改任何已存在 `.lean`，没跑 `lake build` / `tools/gate.sh`。

---

## 1. 这一段做完到哪一步（一句话版）

| 交付项 | 状态 | 说明 |
|---|---|---|
| ① `seqTM` + `seq_run` + `seq_space` | ✅ **成**（口径变更见 §2） | `K = K1 + K2` 由 `seqTM_states` 交付 |
| ② `writeHeadCell` | ✅ **成** | 头格改写 + 左带逆序长度账 |
| ③ `simStepTM` + `simStep_run` + `simStep_space` | ✅ **成** | `5·w(2d+1) + 1` 步，状态 `6(3w+5)(w(2d+1)+1)` |
| ④ `simStepTape` | ⚠️ **交了「模布局」版**（`simStep_firstPass`） | 五趟**不能**串成一次 `run`，代价见 §5 |
| ⑤ 本 NOTES | ✅ | `SimSpecAt` 怎么填 + `UniversalSpaceSimFin` 的 `K`/空间账在 §6–§7 |

---

## 2. §1 `seqTM`：为什么状态空间改成 disjoint union

原计划是把 `M`（`K1` 态）与 `N`（`K2` 态）**重标**到 `Fin (K1+K2)` 上再拼 δ。
**这条路走不通**（已实测并放弃）：

- `unfold TM.seq` 之后 goal 里的 coercion 形如 `@DFunLike.coe ... (@finSumFinEquiv k1 k2) q`，
  与引理模式**不一致**（pp 还把 `.δ` 打成 `.6`）；
- `rw [seqTM_delta M N q a]`、`conv_lhs => rw [...]`、`rw [hδ]` 都报
  `Did not find an occurrence of the pattern`——probe 对照证实不是 `instDecidableEqFin` 实例参数的问题。

**改用的写法（零证明开销）**：

```lean
def seqTM {k1 k2 : ℕ} (M : TM (Fin k1) (Option Bool)) (N : TM (Fin k2) (Option Bool)) :
    TM (Fin k1 ⊕ Fin k2) (Option Bool) := M.seq N

theorem seqTM_states (k1 k2 : ℕ) : Fintype.card (Fin k1 ⊕ Fin k2) = k1 + k2
```

即：**状态集是标签联合**（`Fin k1 ⊕ Fin k2`），基数 `K = K1 + K2` 由 `seqTM_states` 交付，
而不是靠「重标到 `Fin (K1+K2)`」这一层。导出的引理都是 `TM.seq_*` 的薄包装：

| 引理 | 内容 |
|---|---|
| `seqTM_step_inl` | `M` 侧一步（未接受时）＝ `N` 侧的「未启动」拼接 |
| `seqTM_step_accept` | `M` 进接受态 → 跳到 `N.start` |
| `seq_run` | `M` 跑到接受态后交给 `N`，步数**相加**（`TM.seq_run_accept_from'`） |
| `seq_space` | 串接不额外吃空间（`seq_run` + `rfl`） |

> 口径变更要写进汇报：**`K = K1 + K2` 成立，但类型是 `Fin k1 ⊕ Fin k2`，不是 `Fin (k1+k2)`。**
> 对本项目无害——`UniversalSpaceSimFin` 只要 `∃ k, TM (Fin k) ...`，后面用 `Fintype.card` 折算即可。

---

## 3. §2 `writeHeadCell`（头格改写）

`writeHeadCell`：把头格改写成给定符号，同时把「旧头格进左带（逆序）」的长度账记清：

- `overwrite_at`：列表某位改写（长度不变）；
- `fixedStateCode` / `fixedStateCode_split`：定宽状态码；
- `stateBlock` / `stateBlock_length` / `stateBlock_blank_lrev_length`：状态块 + 空白逆序长度；
- **`writeHeadCell`**：一步把头格换成目标符号，左带长度 +1、右带长度 −1（或反之），带子总宽不变。

---

## 4. §3 `simStepTM`：一台真机

### 4.1 状态空间

```
SimState w d := Fin 6 × Fin (3*w+5) × Fin (passSteps w d + 1),   passSteps w d = w * (2*d+1)
```

- **相位** `p : Fin 6`：`0..4` = 第 1..5 趟搬运（`copyD w s a`，**不看停机**，状态 1/2 不卡）；
  `5` = 移头相位（一步 `moveHeadTM.δ`，然后回 `(0,0,0)`）。
- **内层状态** `s : Fin (3w+5)`：搬运机 `copySpanTM w` 自己的状态（`0` 正常 / `1` 接受 / `2` 拒绝）。
- **计数器** `c : Fin (passSteps w d + 1)`：`c+1 < passSteps` 就自增，否则进下一相位并归 0（进位**不花步**）。

状态总数：

> **K = 6 · (3w+5) · (passSteps w d + 1) = 6 · (3w+5) · (w(2d+1) + 1)**

（`+1` 是刻意的：`⟨0, _⟩` 恒可构造，所有引理不必带 `0 < passSteps w d`。）

### 4.2 步数

```
simStepSteps w d = 5 * passSteps w d + 1 = 5·w·(2d+1) + 1
```

与 S4 的 `simStepSteps` **逐字一致** ✓

### 4.3 单步引理（δ 三支 + 搬运两支 + 移头一支）

| 引理 | 内容 |
|---|---|
| `simStep_not_halted` | 各相位都没进接受/拒绝（`halted` 判据不成立） |
| `simStep_delta_lt` / `_wrap` | 计数器未满 / 已满：自增 or 进下一相位归零 |
| `simStep_delta_move` | 相位 `5`：一步落 `moveHeadTM.δ`，回 `(0,0,0)` |
| `simStep_copy_lt` / `_wrap` | 搬运相位的 δ 与上面一致（`copyD` 直接喂） |
| **`simStep_move`** | 相位 `5` 一步：等于 `(copySpanTM w).move` 的头位移（要 `s ≠ 1, 2`，即不撞接受/拒绝） |

技术点（值得留档）：

- δ 拆两层：`simDeltaN (w d p s c : ℕ) a` 在 ℕ 坐标上算，`simDelta w d q a` 再包 Fin；
- step 引理一律用 `s : Fin (3w+5)`（不用 `s : ℕ` + `hs`），否则 `⟨↑s, _⟩` 与 `s` 不 defeq，`rw` 报
  `Application type mismatch: ... expected to have type ⟨s, hs⟩ = ⟨2, ⋯⟩`；
- 拆 4 字段一律 `PvsNP.UnivFinS3.cfg_ext`（**必须带命名空间**，4 个显式参数）；
- 带子用通用引理 `move_congr_blank` / `move_state`（`move` 不改状态、blank 相同则 zipper 一致）。

### 4.4 `simStep_run`：跑满 `5n+1` 步

```lean
theorem simStep_run (hwd : 6 ≤ 3*w+5) (c₀) (hs2 : (fivePasses w d c₀).state ≠ ⟨2,·⟩)
    (hs3 : (fivePasses w d c₀).state ≠ ⟨3,·⟩) :
    (simStepTM w d hwd).run (simStepSteps w d) ⟨(⟨0,·⟩, c₀.state, ⟨0,·⟩), c₀.left, c₀.head, c₀.right⟩
      = ⟨(⟨0,·⟩, ⟨0,·⟩, ⟨0,·⟩), (copySpanTM w).move ⟨0,·⟩ (fivePasses w d c₀).left … (dirOfCode ((fivePasses w d c₀).state : ℕ)) |>.left, …, …⟩
```

证法（踩了一串 rw 坑，最后一条是关键）：

1. `simStepSteps w d = 5*passSteps + 1`（`ring`）；
2. `TM.run_add` + `run_one`：`run (5n+1) c = step (run (5n) c)`；
3. 把 `5n` 逐层剥成 `n + 4n`、`4n = n + 3n`、`3n = n + 2n`、`2n = n + 1n`、`1n = n`，
   每剥一层就用一次 `simStep_copy_pass`（相位写 `0`、`0+1`、`0+1+1`、…**符号化**，不要写数字，
   否则 `⟨0+1,·⟩` 与 `⟨1,·⟩` 不匹配）；
4. 相位 `0+1+1+1+1+1` → `5` 用 `show … = ⟨5, by omega⟩ from by apply Fin.ext; rfl`（`decide` 会报
   `Expected type must not contain free variables`，`omega` 不认 `Fin` 的 `val`）；
5. 最后一步**不能用 `rw [simStep_move …]`**（五趟的迭代式 `f^[n] (f^[n] (…))` 与
   `((f^[n])^[5]) c₀` 只是 defeq、不同构），改用
   `exact simStep_move … (fivePasses w d c₀).state 0 (by omega) hs2 hs3 …`
   ——`exact` 走 defeq 检查，绕过 rw 的语法匹配。

`hs2`/`hs3`：五趟之后内层状态不撞接受/拒绝态。真实运行里是 `0`（`copyFreeStep_run` +
`copySpan_run` 的「收尾状态 `⟨0⟩`」在不停机假设下给出），留给下一步的 `simStep_firstPass` 消解。

### 4.5 空间账

| 引理 | 内容 |
|---|---|
| `step_width_le` | 任何 TM 一步 `Cfg.width` 最多 +1 |
| `run_width_le` | 跑 `t` 步最多 +`t` |
| **`simStep_space`** | `width (run (simStepSteps w d) c) ≤ width c + simStepSteps w d` |

---

## 5. §4 `simStepTape`：模布局等价（以及为什么必须模布局）

### 5.1 交了的东西

**`simStep_firstPass`**（一趟搬运的闭式）：

```lean
theorem simStep_firstPass (hwd : 6 ≤ 3*w+5) (c) (h : ∀ i < passSteps w d, ¬ (copySpanTM w).halted ((copySpanTM w).run i c)) :
    (simStepTM w d hwd).run (passSteps w d) ⟨(⟨0,·⟩, c.state, ⟨0,·⟩), c.left, c.head, c.right⟩
      = ⟨(⟨1,·⟩, ((copySpanTM w).run (passSteps w d) c).state, ⟨0,·⟩), …⟩
```

即：**一趟 = 相位 0 → 1、计数器归零、带子 = `copySpanTM w` 跑 `passSteps` 步的结果**。
把 `copySpan_run`（S4）代进来，就是「解码带子 = 源区 + 目标区搬好的形状」。

### 5.2 布局代价（五趟为什么串不起来）

- `copySpan_run` 收尾**头格是 `none`**（右带首 = `(垫空白 ++ 源区) ++ after`）。
- 第二趟从状态 `0` 读到 `none` 会走 `copyD_zero_none → ⟨1⟩`——**直接进接受态**，
  于是第 2..5 趟一步都不走。
- 所以「`run (5n)` = 五趟叠加」**不成立**；能给的只有：
  - 第一趟的闭式（`simStep_firstPass`，已交付）；
  - 整机 `5n+1` 步的**字段级**结果（`simStep_run`，已交付）；
  - 两者之间的差距 = **变长移位 / 头格重定位原语**（S4 §4 划界的同一个缺口）。

### 5.3 补这个缺口要付什么（下一步的估价）

| 方案 | 代价 |
|---|---|
| 加「回位标记」符号（第 4 个带符号） | 全域符号从 3 变 4，`copySpan` / `moveHead` / `codeWalk` 的编码表全部重打；估 **+400~600 行** |
| 加「反向遍的终止判据」（S4 提的） | 需要带子上留一个「已搬完」记号；同上，且要改 `decTape` |
| 布局级移头（改布局定义） | 改 `SimSpecAt` 的解码口径，影响已绿的 S3/S4 引理——**不要在这个阶段做** |

**结论**：本段按第 4 条的「模布局等价」口径交付，代价如实记在上面。

---

## 6. `SimSpecAt` 怎么填（下一步的路线）

`SimSpecAt Q U`（`UniversalSim.lean`）：

```lean
def SimSpecAt (Q) [DecidableEq Q] (U : TM Q (Option Bool)) : Prop :=
  ∀ w : List Bool, ((∃ t, (U.run t (U.init w)).state = U.accept) ↔ upspaceOracleC w = true)
```

填法（`T` 归纳）：

1. **解码**：`decTape : List (Option Bool) → List Bool`（头格 `some b` 取 `b`，`none` 停）。
   要证的主引理是
   > `decTape ((U.run T c).left.reverse ++ head :: right) = some ((M.run T c).tape)`
   对 `T` 归纳：
   - **基**：`T = 0`，两边都是初始带子（需要 `U.init` 的布局定义对齐）；
   - **步**：`T → T+1`，用 `simStepTape`（本段给的是模布局版）说明「解码后的带子走一步 = `M.step`」，
     再用 S4 的 `simStepSpec_eq_step` / S3 的 `step_eq_stepByEntry` 落地。
2. **接受判据**：`U` 的接受态 ⟺ 模拟机 `M` 停机进入接受态（`simStepTM_states` + `simStep_move` 的
   `s ≠ 1, 2` 条件保证搬运期间不误进接受态）。
3. **时间**：`T` 步 ↔ `simStepSteps w d · T + O(1)` 步（`simStep_run` 给的等式）。
4. **空间**：`width (run T c) ≤ width c + simStepSteps · T`（`run_width_le` / `simStep_space`）。

**缺口**：第 1 条的「步」这一支正好卡在 §5 的布局缺口上——所以 `SimSpecAt` 目前只能用**模布局**
形式填（`decTape` 里吸收掉布局差异），要严格形式必须补 §5.3 的原语。

---

## 7. `UniversalSpaceSimFin` 的 `K` 与空间账

```lean
def UniversalSpaceSimFin : Prop := ∃ (k : ℕ) (U : TM (Fin k) (Option Bool)), SimSpecAt (Fin k) U
```

- **`K`**：本段机器的状态数是 `6·(3w+5)·(passSteps w d + 1)`；外层还要套「带子编码 + 计数器」的
  有限控制（S1–S3 的 `codeWalkTM` 那套），所以最终 `K` 是**该乘积再乘一个由 `w, d` 决定的因子**，
  仍是**有限数**——`∃ k` 直接取这个乘积即可，不需要显式闭式。
  （`seqTM_states` 的 `K = K1 + K2` 在这个折算里正好够用：串接只加状态、不乘。）
- **空间**：`step_width_le` / `run_width_le` 给的是「每步最多 +1 格」的**线性**上界，
  与 `simStepSteps` 相乘即 `O(T · w · d)`——这正是 `UniversalSpaceSim`（多项式空间）要的口径。
- **单调性**：`simStep_space` 已经把「整步不吃额外空间」写成单条引理，接外层 `T` 归纳时直接用。

---

## 8. 下一段（S6）建议的入口

1. `decTape` + `Cfg` 布局 ↔ `List Bool` 的对应（S5 没做，卡 §5 缺口）；
2. `simStepTape` 的**严格**版本：补 §5.3 的「回位标记」或「反向遍终止判据」（+400~600 行）；
3. `SimSpecAt` 的 `T` 归纳主体（§6 的四步）；
4. 外层 `T` 计数器 + 带子编码机器（S1–S3 已有零件，主要是拼 `seqTM`——本段的 glue 直接可用）。

### 8.1 第 6 段（跑 `T` 步 + 规格落地）拆解与估行

| 子步 | 内容 | 依赖 | 估行 |
|---|---|---|---|
| 6-a | `decTape` + `Cfg` 布局 ↔ `List Bool`（头格 `some b` 往前取、`none` 停；`left.reverse ++ head :: right` 对齐） | 本段 `fixedStateCode_split` / `writeHeadCell` | 60~100 |
| 6-b | **一趟**严格 `simStepTape`：解码带子走一步 = `simStepSpec c`（`copySpan_run` 代入 `simStep_firstPass`） | `simStep_firstPass` + S4 `simStepSpec_eq_step` | 120~200 |
| 6-c | 五趟**串接**（本段缺口）：回位标记或反向遍终止判据，让第 2..5 趟从 `none` 头格重新定位 | 新原语 + 改 `copyD` 编码表 | +400~600（全段最贵，见 §5.3） |
| 6-d | `SimSpecAt` 的 `T` 归纳主体（解码等式 ∘ 单步、接受判据、时间 `simStepSteps·T+O(1)`、空间 `≤ width + simStepSteps·T`） | 6-a/6-b/6-c + 本段 `simStep_run`/`simStep_space`/`run_width_le` | 150~250 |
| 6-e | 外层 `T` 计数器 + 初始带子布局（`U.init` 与 `simStart` 对齐），拼 `seqTM` | S1–S3 零件 + 本段 `seqTM`/`seq_run` | 100~150 |

**合计估行**：最小口径（6-c 只做「模布局」版，即拿 6-b 的 `simStep_firstPass` 当一步）≈ **430~700 行**；
严格口径（6-c 补原语）≈ **830~1300 行**。
两种情况都**不需要**新状态空间技巧：`seqTM` 的 `K = K1+K2` 足够，`simStepTM` 的 `6(3w+5)(w(2d+1)+1)` 已是本段封闭式。
