# L168 · `hInterpB` 开工判定 + 第一块（2026-11-30）

> 交付：`PvsNP/InterpBStep1.lean`（EXIT=0，零 sorry，零 warning；`#print axioms` 只有
> `propext / Classical.choice / Quot.sound`）。

## §一 判定结论：**可行**（无条件版是**假**的，条件版可行）

三条定死的机检事实：

1. `SpaceInterpB A := ∀ k m (M : OTM (Fin k) (Fin m)) d, ∃ s : SpaceDecider, ∀ x,
   OAcceptsInSpaceB M A x (|x|^d+d) (configCount k m (|x|^d+d)) ↔ acceptsInSpace s.M x (|x|^s.d+s.d)`
   （`PSPACEWithB.lean:423`，逐字如上）。
2. **`SpaceInterpB A` 不是恒等式**：`InterpBBypass.lean:55` 已证 `SpaceInterpB A ⇒ oracleLang A ∈ PSPACE`，
   `:61` 证 `oracleLang A ∉ PSPACE ⇒ ¬ SpaceInterpB A`。
   ⇒ **无条件 `hInterpB` 是假命题**（取 `A` 不可判定即可）。所以「要证 `hInterpB`」这句话
   严格说是错的，**唯一可证的形态是条件式**：
   `A ∈ PSPACE → SpaceInterpB A`，且已由 `spaceInterpB_of_memPSPACE`（`PSPACEWithB.lean:462`）
   归约到**与 `A` 无关**的机器义务 `InlineSimSpecB`。
3. `InlineSimSpecB`（`PSPACEWithB.lean:453`）就是真正要证的东西：
   ```
   ∀ k m M sA d e, (∀ n, (n^d+d) + askCells sA (n^d+d) ≤ n^e + e) →
     ∃ s : SpaceDecider, s.d = e ∧ ∀ x,
       OAcceptsInSpaceB M (oracleAsDecider sA) x (|x|^d+d) (configCount k m (|x|^d+d))
       ↔ acceptsInSpace s.M x (|x|^e+e) = true
   ```
   —— 串行内联模拟器做成一台真机。**它不提到 `A`**，是纯机器构造。

**所以这条路是可行的，但要 4.5k–8k 行，且有两处接口必须处理（见 §四）。**

## §二 路线图与行数（每段都能独立机检）

| 段 | 内容 | 估行 | 风险 |
|---|---|---|---|
| **1（本轮已做）** | 步数预算吸收：`configCount k₁m₁S₁ · configCount k₂m₂S₂ ≤ configCount ((k₁+1)(k₂+1)) (4(m₁+1)(m₂+1)) S` | **~110（已 0 剩余）** | ✅ 已排除 |
| 2 | 布局+字母表桥接：外层带（原生格）+ 内层工作区（`simCells` 位打包）+ 边界；`Fin k → Fin K` 相位嵌入 | 800–1500 | ⚠️ 常数松量（§四-①） |
| 3 | 外层单步模拟引理：读带/改带/写 `buf`；`ask` 时把 `buf` 搬进内层区 | 1500–2500 | 中 |
| 4 | 内层 `sA` 子程序化：冻结外层带、跑 `sA` 到停机、答案写回 `yes/no`（要用整条 `runInSpace` 轨迹，不是单步） | 1500–2500 | 中 |
| 5 | 双向组装：接受方向用「步数账（段1）+ 空间账（`interp_space_le`）」；拒绝方向要证「模拟器不进 accept」 | 500–1000 | 中（含 `n=0,1` 边界） |
| 6 | 与 `InlineSimSpecB` 逐字对齐（`s.d = e` 或 `e+slack`） | 200–400 | ⚠️ §四-② |
| | **合计** | **4.5k–8k** | |

时间账的**数**（本轮已机检）：外层 `T ≤ configCount k m S`，每步（含一次应答）
成本 `≤ C+1 ≤ configCount kA mA S`，总步数被
**`configCount ((k+1)(kA+1)) (4(m+1)(mA+1)) S`** 吸收 —— 空间界**一格不涨**。
`4` 不是随手取的：需要 `(S+1)² ≤ 4^S`，即底数按 `2²` 抬（`pow_succ_le_two_pow_pow`）。

## §三 第一块（已证）：`PvsNP/InterpBStep1.lean`

- `succ_le_two_pow : S+1 ≤ 2^S`
- `pow_succ_le_two_pow_pow : (S+1)^h ≤ (2^h)^S`（多项式开销塞进指数底数）
- `configCount_le : configCount k m S ≤ (k+1)·(S+1)·(m+1)^S`
- `mul_pow_le_configCount : K·M^S ≤ configCount K M S`
- **`configCount_mul_le`**（主引理：两台机步预算之积被一台新机吸收，`S` 不变）
- **`budget_absorb`**（应用形态：`T · (C+1)` 的总账）

gate：
```
export PATH="$HOME/.elan/bin:$PATH"; nice -n 10 lake env lean PvsNP/InterpBStep1.lean
EXIT=0
#print axioms configCount_mul_le / budget_absorb → [propext, Classical.choice, Quot.sound]
```

## §四 两处必须处理的接口（不改已存在文件，只在此报告）

### ① 空间常数松量（**这条最可能让 `InlineSimSpecB` 按现形不可证**）

`peak_space_poly`（`SpaceInterp.lean:476`）给的是**无松量**的
`(n^d+d) + askCells sA (n^d+d) ≤ n^e + e`，而 `InlineSimSpecB` 又要求 `s.d = e`
**逐字相等**。可是段 2 的布局天然是
`空间 ≤ 外层实际用量 + askCells(buffer) + O(1)`（分隔/边界格）。
外层实际用量 `≤ n^d+d`，但把 `S=n^d+d` 代进去只得到 `≤ n^e+e`，**没有 `O(1)` 的余量**；
只有 `simCells` 内部的 `+4` 在**内层区域里**，管不到外层与内层之间的边界格。

两条出路，都不需要重写任何已证东西：
- **(a) 零开销布局**：证明边界可由内层工作区首尾格兼任（需给 `simCells` 的 `+4` 一个
  逐格解释，工作量小但要小心 `m=1`）；
- **(b) 改形（推荐）**：把 `InlineSimSpecB` 的前提换成带常数松量的
  `∀ n, (n^d+d) + askCells sA (n^d+d) + C ≤ n^e + e`（`C` 取定数，如 16）。
  这不是加码：`Growth.exists_pow_add_bound` 对 `q + C` 重跑一遍就给新的 `e`，
  所以松量**总能被吸收**（`peak_space_poly` 的证明结构逐字支持）。
  代价：`spaceInterpB_of_memPSPACE`（`PSPACEWithB.lean:462`）要换一行调用
  带松量的 `peak_space_poly_slack`。**本文件没动它**，等主线拍板。

### ② `s.d = e` 的精确相等

无数学内容，纯粹是接口形状：若走 (b)，第 6 段要证「`e_slack` 下的 `s` 满足 `s.d = e_slack`」。
建议连带把 `InlineSimSpecB` 的 `∃ s, s.d = e` 放宽成 `∃ s, s.d ≤ e`——两者可互推
（`spaceB_mono` 已在），但省掉一堆 `rfl` 对齐。

## §五 需要盯的边界（段 5 的清单）

- `n = 0`：`S = 0^d + d = d`，`S' = 0^e + e = e`。若 `d = e = 0`，`configCount = K`，
  步预算**只有 K**（没有指数余量），段 1 的吸收在这种退化点会给出 `K·(S+1)=K` 的紧界。
  必须单独核「退化点是否两侧同为 false」（`0^0 = 1` 在 Lean 里是 1，要显式算）。
- `n = 1`：`1^d + d = 1+d`，`4^S ≥ (S+1)²` 成立（`S≥1`），但 `2^S ≥ S+1` 在 `S=1` 取等，
  链条不能依赖严格不等。
- 拒绝方向：`acceptsInSpace = false` 有三个来源（超空间→`none`／跑满步数仍在非终态／
  进 `reject`），模拟器只能落进**其中一个**，`↔` 的 `←` 方向必须对三种都成立。

## §六 下一步建议（按性价比）

1. 先做 §四-① 的判定（半小时级）：证明 `peak_space_poly_slack`（带 `+C`），
   一次性锁死接口形状，避免段 2 建到一半发现要返工。
2. 再做段 2 的**最小子块**：`Fin k → Fin K` 相位嵌入 + 单格读写往返
   （`read_write_roundtrip`），这是后面所有段的公共地基。
3. 段 4 之前，先把 `runInSpace` 的「子程序冻结/恢复」做成两条纯函数引理
   （不碰 TM 构造），这样段 3/4 各自 ≤ 15 轮工具调用。
