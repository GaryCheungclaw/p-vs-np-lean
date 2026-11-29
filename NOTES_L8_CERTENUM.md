# NOTES · L8 证书枚举机（`PvsNP/CertEnum.lean`）

日期：2026-11-29 21:0x– ｜ 分支：当前工作树 ｜ 规矩：不改任何已存在 `.lean`

## 交付状态（按段）

| 段 | 内容 | 状态 |
|---|---|---|
| 1 | `bitCounterTM` + `bitCounter_run/_at/_enum_complete/_space` | ✅ EXIT=0，零 sorry， axioms `[propext, Classical.choice, Quot.sound]` |
| 2 | `certWriteTM`（计数器值 → 候选证书 → 跑内层判定 `p.eval m`） | ❌ 未造（见缺口 A/B） |
| 3 | `certEnumTM` = 计数器 ▸ 内层机循环；两出口 | ✅ `certEnum_run_prefix` / `certEnum_run_found`（修复缺口 C）/ `certEnum_run_exhausted` / `certEnum_accepts_only_on_witness` / `certEnum_halts_space`；EXIT=0、零 sorry |
| 3b | `certEnum_halts_space`：两出口都停机，步数 `≤ 2^m(b+2m+7)+b+m+2`，空间 `≤ m+2` | ✅ |
| 4 | 语义核心 `certEnum_accepts_iff_exists_reject` | ✅ 已证（TM 层：接受 ⟺ 存在长度 m 的被拒候选） |
| 4 | `certSearchable_codeOracle2` / `sliceGapStrictForO_full` | ❌ 未交付（依赖缺口 A/D 的机器层） |

**`sliceGapStrictForO_full`：0 行，未证。** 不写 sorry、不加 axiom、不塞前提冒充。

## 段 1 的做法（复用，不重造）

- 机器本体：`Count.countTM : TM (Fin 5) (Option Bool)`（`CountFix.lean:53`），
  名字对齐为 `bitCounterTM`。
- 步数/枚举：直接吃 `CountAll.count_all`（`≤ 2^m(2m+6)` 溢出）、
  `CountAll.count_at`（第 k 个值 `≤ k(2m+6)`）、`CountBits.b2n_lt/b2n_inj`。
- **空间账是本轮新证**：`bitCounter_space : 全程 ≤ m+2`。
  用 `SpaceBoundTM.run_space_le_of_final`（空间单调：终点装得下 ⇒ 全程装得下）
  + 溢出终格局带长 = `m+2`。这替掉了「每步最多涨一格 ⇒ ≤ m+1+K」那种废界
  （K 是指数，接不进 `CertSearchable` 的 `|x|^d+d`）。

## 缺口 A：内层验证器不是 `Option Bool` 机器

`enumDecider j : OracleDecider` 的 `M : OTM (Fin k) (Fin m)`（`Enumeration.lean:81`），
字母表 `Fin m` 任意（含 `m=1` 的单符号字母表）。
`EnumLoop.loopTM` 的签名固定 `TM Qb (Option Bool)`（`EnumLoop.lean:88`）。
全仓 grep 无「字母表编码 / `Fin m → Option Bool` 桥」类引理。

- 若 `m ≥ 2`：需把每格 `Fin m` 的符号用 `Option Bool` 多格编码，并把 `δ`/`wr`/`ask`
  整体搬运 —— 相当于重造一台解释器（`Interp.lean` 那条线，数千行）。
- 若 `m = 1`：`inp : Bool → Γ` 是常函数 ⇒ 所有同长候选的初格局相同 ⇒
  `oracleRelativeLang j` 对同长字符串**要么全收要么全拒**，枚举退化为「测一个」。
  这条路反而短，但需要按 `enumDecider j` 的字母表大小分支 —— 也是新代码。
- 本质：`enumDecider j` 是 `Classical.choose` 出来的**任意**机器，
  对它做任何统一构造都要覆盖退化字母表。

## 缺口 B：段 2 的「写候选 + 跑内层」不存在

`loopTM` 不是「写候选再跑」：它让候选**一直住在带子上**（`homeAt` 形），内层机就地跑、
计数器在候选格上原地自增。所以段 2 作为独立机器其实**不需要**——但前提是内层机
吃同一字母表的「同址」候选（缺口 A 挡住了）。

另外：`enumDecider j` 在候选 `y` 上的运行是 `orun A (p.eval |y|) (oinit y)`，
**不保证**在 `p.eval` 内停机，也不保证回到原位；`loopTM` 的 `CleanHalts`
（`EnumLoop.lean:761`）要「逐字回原位」。`EnumInner.lean` 已证字面
`CleanHaltsB` 对需要知道候选边界的验证器是**假**的（`Bpar_not_cleanHaltsB`），
修正接口 `CleanHaltsPTB` 只接进了 `chainFront_accept_iff`（`EnumChainFull.lean:210`）。

## 缺口 C（旧库缺陷，重要）：`loop_found` 的前提对可满足实例不可用

`EnumLoop.loop_found`（`:521` 附近）与 `SpaceBoundTM.loopTM_found_halt_space`（`:261`）
的 `hacc` 是：

```
∀ bs, bs.length = m → ∃ t ≤ b, B.run t (homeAt B.start bs) = homeAt B.accept bs ∧ 之前不停机
```

它对**见证候选 `s₀` 本身**也要求「接受」，同时又给
`hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀`。
`hne : reject ≠ accept` + 停机态吸收 ⇒ 前提矛盾 ⇒ 定理对真实内层机**永远用不上**
（证明本身没用到 `hacc s₀`，只用前 `k₀` 个候选，所以定理仍真，但是**空的**）。

修法：把 `hacc` 换成「只对第 `0..k₀-1` 个候选」的前缀形。
**已修**：`CertEnum.certEnum_run_prefix`（前缀归纳：第 `k` 轮只喂第 `k` 个候选的前缀假设）
+ `CertEnum.certEnum_run_found`（见证轮用 `hbody`，不再要求见证候选接受）。
`certEnum_run_exhausted`（全接受 ⇒ 拒绝）不受影响，可直接用旧 `loop_none`。

## 缺口 D：输入打印机缺失（段 3/4 的总闸）

`EnumChain.chainTM B T` 的入口是 `encInput (q.eval |x|) tab (0^{q.eval |x|})`
（`EnumChainTM.chainTM_init_eq`，`EnumChainFull.lean:19` 原话：
「那台机器本体不在本文件（它需要一元物化 + 多项式取值落带）」）。
现有 `LenPrinter.lenPrinter : OTM (Fin 4) Γ₃` 只打印 `|x|`，不是 `q.eval |x|`。
`LayoutInputTM.lean` 打印的是 `SpaceDecider` 的代码字（`codeWord`），不是 `q.eval |x|`。

要点：`q.eval |x|` 是固定多项式在 `|x|` 上的值，用「平方-乘」在带上算需要
多项式求值机（`CountedPow`/`CountedLog` 有预算版，但产物是**二进制数**，
`encInput` 要的是**一元块** `0^m`），中间缺「二进制 → 一元」的展开机
（`CountedPad` 系列做的是给固定串加空白，不是按数值展开）。

## 结论（给主代理）

- 段 1 完成、可编译、公理干净（本文件既有产物）。
- 段 3 的**组合核心**在旧库已经证了，但有缺口 C 这个「空前提」缺陷：
  **已修**（前缀版，`certEnum_run_prefix` / `certEnum_run_found`，~90 行）。
- 段 4 的**语义核心已证**：`certEnum_accepts_iff_exists_reject`（接受 ⟺ 存在被拒候选，
  用最小被拒候选编号 + `first_halt_reject`）。剩下的是机器层（A/D）。
- 段 4 无条件形态**不是 1500–3000 行能收的**：现有三处硬缺口
  A（字母表桥）/ B（干净停机）/ D（一元打印机），每一处都是独立的中型机器构造。
  交接卡「1500–3000 行」只覆盖了段 1+3 的**重述**，没覆盖 A/D。
- 建议：先把 `CertSearchable` 的目标机器**降级**为「内层验证器以 `Option Bool` 给定、
  输入以 `encInput` 给定」的**条件版**（可证），再单独立项补 A/D；
  否则这条线会一直以「差 1500 行」的名义空转。
