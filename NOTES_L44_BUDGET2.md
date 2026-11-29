# L44 · `hloopB` 填进预算半 + 发现并修掉 `hloopS` 的真空性（`SliceFamilyBudget2.lean`）

上游：`NOTES_L41_SLICEBUDGET.md`（三段打包）、`NOTES_L43_LOOPBUF.md`（`oreInvB` + `hloopB_proof`）。
复跑：`export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyBudget2.lean` → **EXIT=0**，
`#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。

## 0. 一句话

* **第 1 条 ✅**：`sliceMachineOracle_bufBudget'` —— `BufBudgetRun (sliceMachineOracle B l m D).M A D`，
  前提只剩 `hpre` / `hloopS`（`hloopB` 已由 `hloopB_proof` 提供）。
* **但**：顺手发现 L41（以及照抄它的第 1 条）里 `hloopS` 的 `∀ PL PH PR` 形式**不可满足** ⇒
  定理**真空**。于是补了 §5–§7，给出**非真空**的最终形态 `sliceMachineOracle_bufBudget''`
  （`hloopS` 已被推出，前提只剩 `hpre` + 「枚举跑完」）。
* **第 2 条（完全无条件）❌ 不可得**，原因见 §8：剩下的两条是真·机器事实，不是逻辑恒真。

## 1. 第 1 条做了什么（`hloopB` 的搬运）

L43 的 `hloopB_proof` 只在**理想入口** `⟨homeAt (inl B.start) (replicate m false), []⟩` 上给 `buf ≤ b`；
L41 的 `hloopB` 要的是**任意** `loopEntry B PL PH PR`（`PL/PH/PR` 由前缀机产出，不可逐字指定）。
缺的一环是搬运：`chainOTMRaw_orun_prefix` 直接给

```
Padded (homeAt (inl B.start) (replicate m false)) ⟨inl B.start, PL, PH, PR⟩
```

而 `PaddedO` / `paddedO_orun`（SliceFamilyOracle §1）说「只差远端空白」的两趟 run **缓冲逐字相同**
（单步 `wr` 只看 `state/head`，`ask` 分支清空）。于是：

| # | 名字 | 内容 | axioms |
|---|---|---|---|
| 1 | `loopEntry_buf_eq_home` | 链入口 run 的缓冲长 = 理想入口 run 的缓冲长（任意 `t`） | `propext` |
| 2 | `hloopB_chain_buf` | 链实际入口上 `buf ≤ b`（= 1 + `hloopB_proof`） | 无 `sorryAx` |
| 3 | `chainOTMRaw_space_add_buf_le_clean` | L41 条目 6 的**去 `hloopB` 版**（`hpre`+`hloopS`） | 无 `sorryAx` |
| 4 | `sliceMachineOracle_bufBudget'` | `BufBudgetRun …`，**前提只剩 `hpre` / `hloopS`** | 无 `sorryAx` |

## 2. ⚠️ 发现的真问题：`hloopS` 的 `∀ PL PH PR` 形式不可满足

`Cfg.space = left.length + 1 + right.length`（`#print Cfg.space` 确认）。
`hloopS : ∀ PL PH PR t, space(loopOTM at loopEntry B PL PH PR, t) ≤ S` 在 `t = 0` 就要求
`PL.length + 1 + PR.length ≤ S`；取 `PL = List.replicate N none` 即 `S ≥ N` 对一切 `N` ⇒ **无 `S`**。

后果：L41 的 `sliceMachineOracle_bufBudget_of_segments` 和本次第 1 条 `sliceMachineOracle_bufBudget'`
**都真空**（假前提 ⇒ 真命题）。这不是错，但**不能当终稿前提用**。

（同理，L41 原 `hloopB` 的 `∀ PL PH PR t` 形式在「机器不跑完时缓冲可无限涨」意义下也不可信；
L43 只在具体入口上证了它，这正是本次搬运必须做的原因。）

**正解**：把枚举段的空间/缓冲**绑到这条链的实际入口**上算，而不是假设「对所有带子都 ≤ 常数」。
§5–§7 就是这件事。

## 3. §5 垫子账（把 `Padded` 变成可算的空间差）

| 名字 | 内容 |
|---|---|
| `PaddedN c c' p q` | 显式垫子版 `Padded`（左 `p`、右 `q` 格空白） |
| `space_paddedN` | `c'.space = c.space + p + q` |
| `paddedN_step` | `TM` 单步后垫子和 `p'+q' ≤ p+q`（**非增**；`EnumLoop.padded_step` 的带尺寸版） |
| `paddedN_run` | 跑 `k` 步后垫子和仍 `≤ p+q` |
| `PaddedON` / `paddedON_ostep` / `paddedON_orun` | `OCfg` 版（带上缓冲相等） |
| `ospace_orun_padded_le` | `space(垫子跑 t) ≤ space(理想跑 t) + (p+q)` |

## 4. §6 `hloopS`（非真空）：由「枚举跑完」的见证给出

`hloopS_of_halts`：给定理想入口跑 `K` 步落在出口 `e`（`hK`）且 `e` 形状合法（`LoopExitShape m e`）：

```
∀ t, space(loopOTM at loopEntry B PL PH PR, t) ≤ m + 2 + space(loopEntry)      -- 对 Padded 的任意入口
```

* 理想跑：`loopOTM_halts_space` 给 `t ≤ K` 的 `m+2`；`t > K` 用 `OTM.orun_eq_of_halted_le` 冻结；
* 链入口：垫子和非增 ⇒ 空间只多 `p+q ≤ 入口空间`。

## 5. §7 非真空终稿形态 `sliceMachineOracle_bufBudget''`

前提只剩两件**真·机器事实**：

1. `hpre`：前缀逐时刻空间 `≤ Spre`（L37 §5 缺口 ①）。
2. `hhalts`：`∀ x`，枚举段**跑完**——`∃ K e, run K 理想入口 = ⟨e, []⟩ ∧ LoopExitShape m e`
   （终稿「L 可判定」的那一面；不是逻辑恒真，但是决定子必须具备的属性）。

外加机器良构（`hblank/hne/hsA/hsR/haskA/haskR/hwrA/hwrR`）+ `CleanHaltsB_O B A m b`（内层验证器）。

结论：`BufBudgetRun (sliceMachineOracle B l m D).M A D`，**`S = m + 2 + Spre` 是统一常数**。

## 6. `D` 的最终式子

```
D 需满足：∀ x,
  max (Spre + prefixTime l m x)  (max Spre (m + 2 + Spre) + b)  ≤  |x|^D + D
```

* 前缀：`Spre + prefixTime`；枚举段：`S + b = (m+2+Spre) + b`（缓冲 `Bb = b`，L43 同一常数，**不加项**）。
* 对固定 `m`，左侧是 `|x|` 的线性量。

## 7. 交付清单

| 文件 | 内容 |
|---|---|
| `PvsNP/SliceFamilyBudget2.lean`（508 行） | §1–§4 第 1 条（`bufBudget'`）；§5 垫子账；§6 `hloopS_of_halts`；§7 `bufBudget''` |
| `NOTES_L44_BUDGET2.md` | 本文件 |

未改任何已存在 `.lean`。oleans 已补建：`SliceFamilyBudget.olean`、`EnumLoopBufInv.lean` 的 olean（均 EXIT=0）。

## 8. 为什么「完全无条件」不可得（第 2 条 ❌）

两条剩余前提都是**真·机器事实**，不是能从定义直接推的东西：

1. **`hpre`** = L37 §5 缺口 ①：前缀三段（打印机/剥段/补白）逐时刻长度账（`space = left+1+right`，
   显式常数）。仓库里没有成品（`grep 'Spre'` 只命中 L41 假设位）。机械但约 150–250 行。
2. **`hhalts`** = 枚举段**终止**。仓库里 `loopOTM_halts_space` 把它当假设（`hK`），
   没有「`loopOTM` 必停」的定理（`grep 'loopOTM_halts'` 只命中这一条）。
   这是「L ∈ 决定语言」的实质内容，要真证得做枚举计数 + 出口论证（L28 系那一摊）。

所以「无条件 `BufBudgetRun`」= 先证 `hpre` + 证枚举终止；本文件把**缓冲**这条彻底填死，
把**空间**从「假前提」变成「真前提 + 由停机见证推出」，这是当前能诚实落地的最强形态。
