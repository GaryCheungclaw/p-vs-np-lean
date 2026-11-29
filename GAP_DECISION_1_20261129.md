# 洞#1 判定 · `W` 运行期 + 一致版 `stepHTM` 的机器数/状态数

> 2026-11-29 · G1 子会话 · **只读判定，0 行 Lean，未改任何 `.lean`，未 build**
> HEAD `c3b250c`。证据等级：全部 `[R]`（grep + 读定义）。行号以当前 HEAD 为准。
> 回答 `GAP_AUDIT_2_20261128.md` §4 第 1 行，解除对 洞#2（组合引理）与 洞#4（一致版 patch）的阻塞。
> 所有数字是**从定义数出来的上界**，不是从 build 报错测出来的。

## 0 四问四答（一句话版）

| # | 问 | 答 |
|---|---|---|
| 1 | `W` 运行期还是定值 | **必须运行期**：`W = s.m` 在查询串 `codeTail` 的第 2 个一元段上，机器每步从带上数出来再装进工作区计数器 |
| 2 | 机器数 / 状态数上界 | **1 台机**（`seq` 串 8 段，仍是一个 δ）；k 两条路：现架构 `2·k₀m₀+6m₀+37`（只仿一台），真通用机把计数器搬上带 ⇒ **k ≈ 45，取 64 作安全上界** |
| 3 | 洞#4 拆几台 | **3 台机 + 1 份重述**：A1 `wRead`(~150) · A2 `patchSymFrom`(~450) · B `setStateFrom`(~350) · C `dirDecode`(~100)；**风险最高 = A2** |
| 4 | 洞#8 `AnsMachine` | **一台带相位**（不是几台串）：layout ▸ core ▸ verdict 是同一台的三个 phase，同一个 δ |

---

## 1 `W` 必须运行期算

### 结论
`W` 不能是编译期常数。`applyTM` 把 `W` 烧进了转移表的三处，且这三处**同时**决定「写几个格」和「写在哪」：

- `PvsNP/ApplyTM.lean:132` `def aδ (W g' : ℕ) (d : Dir) : St → ΓH → St × ΓH × Dir` —— `W` 是 δ 的**参数**；
- `:141` `.seekL (2 * W)` —— 回程寻墙的步数被 `W` 直接定死；
- `:126` `wsym W g' c = if c ≤ W - (g' + 2) then hz else ho` —— 每位写什么取决于 `W`；
- `:43` `cbody W v` + `:58` `cbody_length` 要求 `v + 2 ≤ W` —— **`W` 是格宽**，必须 ≥ 被仿真机的符号数。

而 `W` 的语义值是**被仿真机的符号数 `s.m`**，它由查询串决定：
`PvsNP/CodeOracleRoute.lean:48-49` `codeTail s = unary s.k ++ unary s.m ++ unary s.d ++ …`。
`PvsNP/StepHTM.lean:63` `stepHTM (q' W g' : ℕ) (d : Dir)` 把 `W` 当 Lean 参数 ⇒ 现在是**每步一族机**。
`PvsNP/StepHSafe.lean:551` `stepHTM_run` 里 `W g' v u` 也只是前提/出口里的量，机器本体看不见它们 ⇒ 读侧一致、写侧不一致（与审计一致）。

### `W` 在带子哪儿、怎么算
- **位置**：右带「代码区」里 `codeTail` 的**第二个一元段**。`codeQuery` 布局
  `unary |z| ++ z ++ unary S ++ codeTail s`（`CodeOracleRoute.lean:64`），`codeTail` 头两段是 `unary s.k`（第一个）、`unary s.m`（第二个）。
- **算法**：从代码区左边界起，跳过第一段 1 串（遇第一个 `0` 为止 = `s.k`），再数下一段 1 串的长度 = **`W`**；数完原样把 `hw^W` 写进工作区一个预留块（配置段右墙 `hs` 左边、`BL` 那块 `hz` 区里），后面各段把它当一元计数器读。
- **交叉校验**（免费的第二份）：`encNats (tableFlat s)` 定的表格块宽也是 `m`（`CodeOracleRoute.lean:54`）⇒ `W` 与表块宽必须相等，可作一条引理 `W = s.m`，顺手抓编码错。
- **代价**：O(W + |code 前缀|) ≈ O(n) 步，每步重读一次（单带机必须）。⚠️ **不能用「相邻格首标记的间距」去量 `W`**：`cell W v = hz :: cbody W v`（`ApplyTM.lean:46,49`）里填充符号和格首标记都是 `hz`，padding 与下一个标记连续，间距量不准（只有 `hhd` 唯一可辨）。这条坑写进 §5。

---

## 2 一致版 `stepHTM`：1 台机，k 给两个数

### 机器数 = 1
`TM.seq` 的状态类型是**和类型**（`StepHTM.lean:54` `TM ((ℕ ⊕ ℕ) ⊕ ℕ)`、`:63` `TM (((ℕ⊕ℕ)⊕ℕ) ⊕ (ℕ ⊕ (St ⊕ St')))`），串几段都还是**一个 `δ`、一台机**。所以「机器数」永远是 1；要数的是**段数**。

一致版段序（前 4 段已有、后 4 段是 洞#4 的活）：

```
skipMul ▸ read3 ▸ s1cTail ▸ cbTM ▸ wRead ▸ dirDecode ▸ patchSymFrom ▸ setStateFrom
   ℕ        ℕ        ℕ         ℕ      ℕ         ℕ            ℕ            ℕ      = 8 段
```

### 状态数（路线 a：照现状把计数器留在 state 里）
段间是 `⊕`，基数相加。逐段可达状态：

| # | 段 | 状态形状 | 可达个数 |
|---|---|---|---|
| 1 | `skipMulTM` | `2c+1`(计数相) / `2c`(跳项相) / `0`，`c ≤ idx` | `2·idx+2` |
| 2 | `read3TM` | `{0,1,2,3}` | 4 |
| 3 | `s1cTailTM` | `{3,4}` | 2 |
| 4 | `cbTM` | `{0,1,2}` | 3 |
| 5 | `wRead`（新） | 3 相 + 一元计数 `c ≤ W` | `W+4` |
| 6 | `dirDecode`（新） | 3 支 × 2 相 + 共用 | 8 |
| 7 | `patchSymFrom`（≙`applyTM`） | `halt/scan/wr c/seekL c/home`，`c ≤ 2W` | `3W+4` |
| 8 | `setStateFrom`（≙`setStateTM`） | 8 名，计数 `≤ W+2` | `2W+10` |

其中 `idx = q·m + g`（`SkipMulTM.cntRev`，`PvsNP/SkipMulTM.lean:127`），`W = s.m`：

**k ≤ 2·idx + 6W + 37 ≤ 2·k₀·m₀ + 6·m₀ + 37**（`k₀, m₀` = 被仿真机状态数、符号数）

例：`k₀=m₀=10` ⇒ 297；`k₀=50, m₀=5` ⇒ 567。⚠️ 这个 k **随被仿真机变**，所以路线 a 只仿一台，**当通用机会在「机器数有限」上崩**（正是审计 §5-1 那条）。

### 状态数（路线 b：真通用机，**推荐**）
把 `idx`、`c`、`W` 全部搬到**带上**当一元计数器，state 只留「相位」。8 段 × 5–6 相位 + `halt/accept/reject`：

**k ≈ 45；写规格时取 k = 64 安全上界。** 与 `s` 无关 ⇒ 一台机真能仿所有 `SpaceDecider`。代价：每步多重读计数器，步数常数变大（不影响多项式账，`W, idx ≤ n^O(1)`）。

> 判定：**采路线 b**。路线 a 只能用来给「固定被仿真机」的结论做临时样板，不能进 `AnsMachine`。

---

## 3 洞#4：3 台机 + 1 份重述

| 机 | 做什么 | 行数估计 | 风险 |
|---|---|---|---|
| **A1 `wRead`** | 代码区跳 `unary s.k`、数 `unary s.m`=W、把 `hw^W` 装进工作区块、归位 | 120–200 | 一次过（纯数一数、搬一块，模板 `moveBlk_run`/`addG_run`） |
| **A2 `patchSymFrom`** | 从 `out3` 的 `o^a` 块取值 → 用带上 `W` 计数、按 `wsym` 逐位写 `W-1` 格 → `d` 三分支 | **400–500** | **最高**：W 计数器 + 格宽逐字对齐 `cellsOf/headcell` + `seekL 2W` 三处同时带驱动 |
| **B `setStateFrom`** | 从 `o^b` 块取 `q'`、写 `encU q'` 覆盖旧状态段 | 300–400 | 中（模板齐，长） |
| **C `dirDecode`** | 读 `o^c` 分 `right/stay/left` 三支，写相位标志 | 80–120 | 低（可并入 A2 省一段，但不建议——省了 A2 更大） |
| **D 重述** | `stepHSteps`/出口式/`stepHTM_run` 全部改写（有 `stepHTM_run` 现成骨架可照抄，`StepHSafe.lean:551`） | 250–350 | 中（机械但量) |

合计 **≈ 1150–1570 行**（比审计 §4 的 800–1200 高，因为 A 拆成 A1/A2 且把 `W` 读取算进去了）。
最高风险 = **A2**；建议 A1 先单独落地并出 `wRead_run` 规格（出口 `… hw^W …`），A2 拿这条规格当入口，能把「W 结构性」风险隔离成一个小文件。

---

## 4 洞#8 `AnsMachine`：一台带相位

**一台，不是几台串。** 三条硬理由：

1. `ComputesBoolInSpace` 要的是**一个** `TM (Fin k)(Fin m)` 从 `M.init x`（裸查询串）起跑（审计 §3「装配」②）⇒ 铺带只能是**同一台的前缀**，不能是「先跑布局机再跑核心机」。
2. 缺口 ③「爆空间 → `none` → `false`」（`SpaceSim.lean:58-66`）本质是**语义分支**，必须落在一个 phase 里（数符号 → 与 `S` 比 → 超了走 reject 支），天然是相位不是独立机。
3. 一台机只有一个 `δ`；几台串最终也要 `seq` 合成一台（见 §2）——那不如一开始就按相位写，省掉 3 次「出口/入口逐字对齐」证明。

**建议相位**：`lay`（铺九段+表）▸ `core`（跑 stepHTM 循环，内部带 `stepHTM` 的 8 段子相位）▸ `count`（数符号、比 `S`）▸ `verdict`（`accept/reject` 收口）。
`k` = `AnsMachine` 自身相位(~12) + `stepHTM` 路线 b 段(~45) ≈ **60，取 64 或 96**；起点 = `lay` 首相。

---

## 5 三条给后面子线的提醒（血泪位）

1. **别用「相邻格首标记间距」量 `W`**（§1 末尾）：`hz` 既是填充又是标记，只有 `hhd` 唯一，量不出格宽。老老实实读 `codeTail` 第 2 段。
2. **`W` 是每步重读的**，不能「第一步算一次缓存进 state」——那样 k 又随 `W` 变，路线 b 白废。
3. **`A2` 的出口必须逐字等于 `cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR`**（`stepHTM_run` 出口原式，`StepHSafe.lean:551` 末行）；先抄这条式子再写机，别反过来。

---

_证据索引：`ApplyTM.lean:43,46,49,58,126,132,141,147` · `StepHTM.lean:54,58,63` · `SkipMulTM.lean:127,174,426` · `Read3TM.lean:43` · `S1cTailTM.lean:82` · `CarryBack.lean:67` · `SetStateTM.lean:63` · `PatchStateTM.lean:95,108` · `CodeOracleRoute.lean:48,54,64` · `StepHSafe.lean:551` · `SpaceSim.lean:77,58-66` · `CntRefill3H.lean:237` · `MoveBlkH.lean:377`_
