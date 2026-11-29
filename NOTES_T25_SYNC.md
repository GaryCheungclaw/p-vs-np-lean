# T25 · 同步引理 `sync_prefix`：输入末尾追加不改变前 `t` 步

仓库 `projects/frontier/p-vs-np-lean`，起点 HEAD `9e4fda9`（T22）。
本笔记对应 `PvsNP/SyncLemma.lean`（零 sorry / admit，公理 ⊆ {propext, Classical.choice, Quot.sound}）。

## 0. 一句话（最重要）

同步引理**成了**；但它给出的结论与 T22 §4 **拟证的方向相反**：

* 成：`home_reach_extension` —— `s ≠ []` 且 `s` 上 `t` 步能回 `homeAt accept s`，
  则 `s ++ extra` 上**同一步数**也能回（`sync_prefix` 的直接推论）。
* 成：`flipAccept_not_otmAccept_extension` —— `FlipAccept B j` ⇒
  `¬ OtmAccept j s → ¬ OtmAccept j (s ++ extra)`（`s ≠ []`）。
* ❌ **不成（而且我判断它是假的）**：T22 §4 拟证的 `FlipAccept B j → ∀ s, OtmAccept j s`。
  理由见 §3：`OtmAccept` 恒假时「立刻接受」机、恒真时「永不接受」机**都满足** `FlipAccept`
  （两者都机器化了：`flipAccept_attains_false` / `flipAccept_attains_true`）。
  更进一步，`flipAccept_does_not_force_all` 在**真实编号** `FlipAcceptSat.jReject` 上
  把拟证**直接否掉**（`eagerTM` 满足 `FlipAccept`，而 `OtmAccept jReject []` 假）。
  所以「`homeAt` 逐字返回」不是被宽度守恒排除的形状，**hflip 形状没有被这一棒否掉**。

## 1. 为什么（语义，讲人话）

`homeAt q s` 的窗口里**已经装着整个输入**：`left = [none]`（头左边一格空白）、
头 = 首符号、`right = 其余符号`。宽度 `|left|+|right| = max 1 |s|` 恰好覆盖它。

T22 的结论「轨迹上宽度恒等 ⇒ 一次也没走进新格」的确对，但它的含义是
「机器**出不了这个窗口**」，不是「机器读不到输入末端」——末端就在窗口里。
能挡住机器的只有「它分不清自己是不是在末端」：`δ` 只看 (状态, 当前符号)，
而「后面还有没有符号」是不可观测的。于是：

* 追加 `extra` 后，前 `t` 步的状态/位置/读数**完全一样**（同步引理）；
* 到第 `t` 步时，两边格局只差「右边多接 `extra`」——而出口 `homeAt accept (s++extra)`
  **也**正好是这个形状 ⇒ 追加之后**同一步数**就到家了。

所以「能回家」这个性质对追加是**单调**的（会保持），不是会破的。
`hflip` 说的「能回家 ⟺ OTM 不接受」，就变成「`¬ OtmAccept` 对追加封闭」——一条
**真的、但不是矛盾**的限制。

## 2. 交付（`PvsNP/SyncLemma.lean`）

| 件 | 内容 | 状态 |
|---|---|---|
| `Cfg.cellR / Cfg.cellL` | 窗口读取：`right[k]?` / `left[k]?`（`none` = 未记录） | 定义 |
| `Cfg.cellR_append_of_lt` | 追加不动窗口内已记录位置的读数 | ✅ |
| `Cfg.cellR_append_add` | 追加段本身的读数 = `γ[k]?` | ✅ |
| `Cfg.cellL_append` | 追加不动左边读数 | ✅ |
| `AheadBy γ c c'` | 局部一致性：状态/左边/头符号逐字相同，`c'.right = c.right ++ γ` | 定义 |
| `halted_congr` | 停机只看状态 ⇒ `AheadBy` 两边同时停机 | ✅ |
| **`step_ahead`** | 宽度一步不变 ⇒ `AheadBy` 一步后仍成立（唯一破口「`right=[]` 还右移」被宽度 +1 排掉） | ✅ |
| `run_ahead` | 宽度恒 `W` 的 `t` 步轨迹上 `AheadBy` 保持 | ✅ |
| `homeAt_append` | `homeAt q (s++extra) = ⟨q, left, head, right ++ extra.map some⟩`（`s ≠ []`） | ✅ |
| `homeAt_ahead` | 起点一对格局 `AheadBy (extra.map some)`（`s ≠ []`） | ✅ |
| **`sync_prefix`** | **`s ≠ []` 且 `t` 步到家 ⇒ 前 `t` 步每一步都 `AheadBy (extra.map some)`** | ✅ |
| `eq_homeAt_of_ahead` | `AheadBy` 到 `homeAt q s` 的格局就是 `homeAt q (s++extra)` | ✅ |
| **`home_reach_extension`** | **能回家 ⇒ 追加后同步数也能回家** | ✅ |
| **`flipAccept_not_otmAccept_extension`** | `FlipAccept B j` ⇒ `¬A(s) → ¬A(s++extra)`（`s ≠ []`） | ✅ |
| `flipAccept_otmAccept_prefix_closed` | 等价正面式：`A(s++extra) → A(s)` | ✅ |
| `neverTM` / `eagerTM` | 永不接受机 / 立刻接受机（`Fin 3`） | 定义 |
| **`flipAccept_attains_true`** | `(∀s, A s) ⇒ ∃ B, FlipAccept B j`（永不接受机） | ✅ |
| **`flipAccept_attains_false`** | `(∀s, ¬A s) ⇒ ∃ B, FlipAccept B j`（立刻接受机） | ✅ |
| **`hflip_shape_not_refuted`** | 上两条打包：`hflip` 形状两端都有机器 ⇒ 宽度/同步引理否不掉它 | ✅ |
| `flipAccept_eagerTM` / `flipAccept_neverTM` | 两台极端机各自的 `FlipAccept`（显式 `B` 版，供 §9 用） | ✅ |
| **`flipAccept_does_not_force_all`** | **T22 §4 拟证为假**（在 `jReject` 上用 `eagerTM` 反例；引 `FlipAcceptSat.not_otmAccept_jReject`） | ✅ |

公理审计（文末 `#print axioms`）全部 ⊆ `{propext, Classical.choice, Quot.sound}`。

## 3. 为什么 T22 §4 的拟证方向是假的（两句话版）

T22 §4 的推理链是：「`s` 上能回家 ⇒ `s++[c]` 上状态也到 accept ⇒ 但带子形状不对（`right` 多一格）
⇒ 到不了 ⇒ 矛盾」。**第三步错了**：`s++[c]` 的出口 `homeAt accept (s++[c])` 的 `right`
**本来就**比 `homeAt accept s` 多一格（`homeAt_append`），多出来的那段恰好就是追加的符号。
所以「状态到 accept 且带子只多接一段」= 已经到家了（`eq_homeAt_of_ahead`）。

机器层证据（本文件已证）：`OtmAccept` 恒假 ⇒ `eagerTM`（读一格就进 accept）满足 `FlipAccept`；
恒真 ⇒ `neverTM`（永远不动）也满足。T19 `FlipAcceptSat` 已证这两个极端在真实
`OtmAccept j` 上都由具体 `j` 实现（`jReject` 恒假、`jAccept` 恒真）⇒
**「`FlipAccept → ∀s A s`」在 `j = jReject` 上直接假**。

## 4. 对 `hsem` 路线的判断（给主代理）

* `hflip` 的 `homeAt` 逐字返回**不是**病态到不可满足：它有具体实例（两端都有）。
  想用「宽度/空间」把它否掉，**此路不通**。
* 宽度守恒真正白送的东西只有 `flipAccept_otmAccept_prefix_closed`
  （`A(s++extra) → A(s)`）。要把它变成矛盾，还需要另一条**独立**事实，例如
  `OtmAccept` 存在「长证书真、短前缀假」的实例——那是关于 `enumDecider` 的具体行为，
  需要真机工程（T19/T20 那一路），不是引理层能拍的。
* 建议：要么回到 `init` 形状（`complementDeciderInit_all` 已 `∀ j` 成立，零代价），
  要么承认 `hflip` 是一条**真假设**（它等价于「内层机复现 OTM 且带子原位返回」），
  把缺口老实记成「缺那台机器」，别再指望宽度论证。

## 5. 还剩什么（精确）

1. `s = []` 的边角：`homeAt start []` 的头是 `none`，与任何非空串的起点不同一，
   所以 `AheadBy` 起不了步。`¬A([]) → ¬A(extra)` 这一格本文件**没给**（也不需要给，
   因为结论只对 `s ≠ []` 用）。若将来要全串版，得单独处理「空输入」这条轨迹
   （它连右移都被宽度禁掉，只能原地打转）。
2. `UniversalSpaceSimFin`（`Q = Fin k` 真 UTM）：T22 就缺，本棒没动。
3. 若要真否掉 `hflip`：需要 `OtmAccept` 的**非前缀封闭**实例（依赖 `enumDecider` 的具体
   多项式与 OTM 行为），或改用 `init` 形状。前者是机器工程，后者是零成本的规格修改。
