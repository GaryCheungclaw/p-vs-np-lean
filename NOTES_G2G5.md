# G2/G5 结案：真实机器的**空间界**与**停机**（`PvsNP/SpaceBoundTM.lean`）

**一句话**：`PolyRouteB.spaceDecider_d_of_enumSteps` 要的两条机器层前提里，
**`hspace`（每一步都 ≤ 多项式）被证明是冗余的** —— 单带 TM 的带长单调不减，
所以「`t` 步后装得下」⇒「`0..t` 每步都装得下」（`run_space_le_of_final`）。
停机上，`EnumLoop.loopTM` 那条主链**证完**（含空间）；整链还差**铺带机**那一段。

零 sorry / 零 admit；公理只有 `propext / Classical.choice / Quot.sound`（12 条主轴，Audit 已登记）。
`lake build` 绿、`tools/gate.sh` 全过（211 条定理公理全白）。

---

## 1. 先说清楚：证的是**空间**，不是**步数**

单带 TM 上这两件事数值上相关、逻辑上不同，和任务书的提醒一致：

| 定理 | 结论 | 是什么 | 能用吗 |
|---|---|---|---|
| `step_space_le_succ` | `space(step c) ≤ space c + 1` | 单步局部事实 | 引擎 |
| `space_le_step_space` | `space c ≤ space(step c)` | **单调性**（带子只增不减） | 引擎 |
| `run_space_le_add` | `space(run t c) ≤ space c + t` | **步数形状**的界 | ❌ 指数 `t` 时毫无用处 |
| `run_space_le_of_final` | `space(run t c) ≤ B ⇒ ∀ i≤t, space(run i c) ≤ B` | **空间**命题 | ✅ 正是 `hspace` |

`run_space_le_add` 我照样保留并证明，但**不当空间界用**：枚举循环里
`t = 2^m · perRound` 是指数，`初值 + t` 也是指数。它只说明「每步最多涨一格」。
真正交付的是 `run_space_le_of_final`：**把「全程」压成「终点」一个时刻**。

> 这条是本次最重要的一句：`hspace : ∀ i ≤ T, space ≤ B` 与
> `hfin : space (run T) ≤ B` **等价**（由单调性）。所以机器层的活从
> 「每一步都要单独估空间」变成「**跑完时带上占了多少格**」——后者是编码长度账，能算。

## 2. 交付清单（`PvsNP/SpaceBoundTM.lean`）

### §1–4 空间

| 定理 | 内容 |
|---|---|
| `step_space_le_succ` | 一步最多多写一格（`+1`） |
| `space_le_step_space` | 一步之后带长不减（**单调性**） |
| `init_space_le_sb` | `space (init x) ≤ |x| + 1` |
| `run_space_le_add` | `space (run t) ≤ 初值 + t`（步数形状，见 §1） |
| `init_run_space_le_linear` | `≤ |x| + 1 + t` |
| `run_space_le_run` | `i ≤ t ⇒ space(run i) ≤ space(run t)` |
| **`run_space_le_of_final`** | **终点装得下 ⇒ 全程装得下** |
| `init_run_space_le_of_final` | 上一行的 `TM.init x` 版（= `hspace` 逐字形状） |

### §5 停机

| 定理 | 内容 |
|---|---|
| `haltsWithin_mono` | 停机时刻可上抬（`run_stable` 的包装） |
| `halted_run_of_halted_le` | `T` 步停机 ⇒ `t ≥ T` 步仍是同一格局且停机 |
| `seq_halt_from` | 两段 `seq` 链：`M` 跑到接受态、`N` 再跑到接受态 ⇒ 整链停机（`t+1+s` 步） |

### §6 真机实例：`EnumLoop.loopTM`（证明 §4 的形状不空）

| 定理 | 内容 |
|---|---|
| `homeAt_space_le` | 「在家」格局空间 `≤ |候选| + 2` |
| `loopRejectCfg_space` | 计数器溢出的出口格局空间 `= m + 2` |
| `loopTM_none_halt_space` | 全部候选接受 ⇒ **停机**（拒绝）、步数 `≤ 2^m·(C·m^D)`、**全程**空间 `≤ m+2` |
| `loopTM_found_halt_space` | 某候选被拒 ⇒ **停机**（接受）、同两条界 |

注意这两条是**全程**（`∀ i ≤ K`）而不只是终点 —— 直接就是 `loopTM` 的 `hspace`。

### §7 收口

| 定理 | 内容 |
|---|---|
| `spaceDecider_d_of_finalSpace` | 把 `hspace` 换成 `hfin`（终点空间），其余全同 `spaceDecider_d_of_enumSteps`，`d = routeBd …` |
| `spaceDecider_d_of_halt_le` | 更贴真机：停机在**某个** `T x ≤ 2^m·perRound` 的时刻，不要求走满预算 |
| `spaceDecider_d_of_workspace` | **工作区口径**：终点 = 输入 `n+1` 格 + 多项式工作区 `work n`，`space` 的系数自动给 `(Cw+1, max Dw 1)` |

## 3. 能不能直接喂 `PolyRouteB`？

**能，而且是加强版的喂法**：

```
spaceDecider_d_of_finalSpace  ≡  spaceDecider_d_of_enumSteps  +  (hspace 由 hfin + §4 推出)
```

形状逐字对上：结论仍是 `acceptsInSpace M x (n^d + d) = decide (state = accept)`，
`d` 仍是 `routeBd Cs Ds C1 D1`（显式）。所以 `SpaceDecider.d` 那一格不需要新算术。

## 4. 停机证成了没有？

**`loopTM` 证成了；整链没证成**（如实说）。

* ✅ `loopTM`：§6 两条，步数 `≤ 2^m·(C·m^D)`，用的是仓库里已有的
  `loop_none_poly` / `loop_found_poly`（我没有重证机器），只是把它们重打成
  「停机 + 空间」的接口。
* ❌ 从 `TM.init x` 到枚举机起点的那台**铺带机**不存在（`EnumStrip` 只做到
  `Padded` 等价，且已证「逐字接 `TM.init` / `homeBlanks` 入口」是构造性不可能）。
  所以「整链在 `2^m·perRound` 步内停机」这条，对**整链**没有证 —— 差的就是这一段。

## 5. `spaceDecider_d_of_halt_le` 现在还有几条外部前提？（逐条）

| # | 前提 | 是什么层 | 现在状态 |
|---|---|---|---|
| 1 | `1 ≤ k`、`1 ≤ K` | 字母表/状态非空 | 真机器自动（`M.blank : Fin K`） |
| 2 | `perRound n ≤ C1(n+1)^D1` | 每趟步数多项式 | **L2 已无条件证**（`perRound_stepsOnInput_canon`） |
| 3 | `m n ≤ n` | 候选个数 ↔ 输入长 | **G1 已证**（`candLen_le_input`） |
| 4 | `T x ≤ 2^(m n)·perRound n` | 整趟步数上界 | 结构层：`loopTM` 已证；整链差铺带机 |
| 5 | `space (run (T x) (init x)) ≤ space n`，`space n ≤ Cs(n+1)^Ds` | **终点带上多少格**（空间） | G5 剩下的唯一实质活：逐段长度相加 |
| 6 | `halted (run (T x) (init x))` | 停机 | 同 #4 |

**`hspace` 这一条已经从表里消失**（被 §4 消掉，换成了 #5）。所以从「6 条前提里 2 条是
机器层硬骨头」变成「只剩 #5 一条空间账 + #4/#6 的铺带机」。

#5 具体差什么：仓库里有逐段长度界（`tabBits ≤ |A|·W`、计数器 `2m+6`、`stepA` 的 `W` 行、
`oneStep` 的格宽），但**没有**把它们加成整链的一行。这正是 `run_space_le_of_final`
要的那一行 —— 账本身是纯长度的，不再需要「每一步都不超」这种时空混合陈述。

## 6. 一小段点评（不哄）

* 我一开始以为要「分轮边界」引理（每 `P` 步回到小空间），写完单调性才意识到
  **根本不需要**：带子只增不减，终点就是最大值。这让整件事从「要设计机器让每轮复位」
  变成「只要算终点格数」。日志留在这里，免得下次又绕一圈。
* 这条也解释了为什么 `EnumStrip` 的 `Padded` 理论不影响空间界：远端多几格空白会让
  `space` 变大，但只多 `p+q` 格，而 `p ≤ m+1+|tab|` 是多项式 —— 只要把它算进 #5 就行。
* `routeBd` 的 `d` 依然浪费（`2^(Cs+Ds)` 级），但 PSPACE 口径不在乎；要小 `d` 是另一件事。
