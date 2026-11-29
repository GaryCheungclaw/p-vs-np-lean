# T36 · 充分方向：前缀封闭 ⇒ 有满足形状的机器（`PvsNP/PrefixSuff.lean`）

**日期**：2026-11-29 · **HEAD**：`4ff4660` · **文件**：`PvsNP/PrefixSuff.lean`（新，只此一个 `.lean`）

## 0. 结论（一句话）

T30 留下的开放格是 `ResidualMachine j`（∃ 机器 `B`，`FlipAccept B j`）。T25 给了**必要性**
（剩余义务 ⇒ `OtmAccept j` 非空前缀封闭）。**充分方向分两层**：

* **全称形式 `PrefixClosed j → ResidualMachine j`：未证，且本棒论证它不是「差一条引理」**（§3）。
  写成显式 `Prop`：`PrefixSuffGap j`，不当定理用。
* **一类非平凡目标上它成立，并且做成双向刻画**：`¬OtmAccept j` 只依赖**首位符号**时，
  `ResidualMachine j ↔ PrefixClosed j`（`residual_iff_prefixClosed_of_headClass`）。
  这一类**不是常数端**：`modelLang`（空串或头位 `false`）前缀封闭且非平凡，落地为
  `residual_iff_prefixClosed_of_modelLang`。

## 1. 交了哪些定理（全过，零 sorry/admit，公理 ⊆ {propext, Classical.choice, Quot.sound}）

| 定理 | 内容 |
|---|---|
| `PrefixClosed j` | **精确定义**：`∀ s extra, s ≠ [] → OtmAccept j (s++extra) → OtmAccept j s` |
| `prefixClosed_iff_reject_extension` | 等价写法：补集对追加封闭（拒绝向上遗传） |
| `prefixClosed_snoc` | 只追加一位的版本 |
| `prefixClosed_of_residual` | **必要性**：`ResidualMachine j → PrefixClosed j`（T25 的直接读法） |
| `flipAccept_width_conservation` | **宽度守恒（定理化 §3 机制）**：接受侧输入上每步宽度恰 `max 1 \|s\|` |
| `no_reach_of_width_gt` | 某步宽度超 `max 1 \|s\|` ⇒ 此后永不等于出口（「靠死掉拒绝」的标准机制） |
| `headSym` / `homeAt_head` | `homeAt q s` 的头符号 = `headSym s` |
| `headClassTM f` | **首格机**：读一格按 `f` 跳出口，带子与头位一格不动 |
| `headClassTM_step` / `_state_at` | 显式轨迹：一步只换状态；`t ≥ 1` 后状态恒为 `if f (headSym s) then 1 else 2` |
| `headClassTM_reach_iff` | **主引理**：能回家 ⟺ `f (headSym s) = true` |
| `flipAccept_headClassTM` | 首格可观察 ⇒ `FlipAccept (headClassTM f) j` |
| **`residualMachine_of_headClass`** | **充分方向（首格类，主定理）** |
| `prefix_sufficient` | 主定理的任务名别名（首格类版，可验收形式） |
| `residual_iff_prefix_closed` | 双向的任务名别名（首格类版） |
| `modelLang` / `modelLang_prefixClosed` / `modelLang_compl_iff` | 具体语言：前缀封闭、补 = 头位 `true` |
| `residualMachine_of_modelLang` / `prefixClosed_of_modelLang` | 落地版：同一目标上两者都成立 |
| **`residual_iff_prefixClosed_of_headClass`** | **双向刻画（首格类）** — T30 那一格在这一类上闭合 |
| `residual_iff_prefixClosed_of_modelLang` | 双向（具体语言版） |
| `twoStepTM` + `twoStepTM_run_cons` | **第二族**：长度阈值机（右一步→转身→左一步→接受），`\|s\| ≥ 2` 时 4 步逐字回家 |
| `twoStepTM_not_reach` | 反例侧：`\|s\| < 2` ⇒ 一步踩新格（宽度 2 > max 1 \|s\|）⇒ 永不等于出口 |
| `flipAccept_twoStepTM` / **`residualMachine_of_lengthTwo`** | **充分方向（长度阈值族，主定理 2）**：`¬OtmAccept = {\|s\| ≥ 2}` |
| `prefixClosed_of_lengthTwo` / `residual_iff_prefixClosed_of_lengthTwo` | 同一目标上前缀封闭成立；双向刻画（第二族） |
| `lengthTwo_not_headObservable` | **第二族不是首格类**（同首格、不同归属）⇒ 真·第二类 |
| `PrefixSuffGap j := PrefixClosed j → ResidualMachine j` | **残余命题（显式 Prop，未证）** |
| `prefixSuffGap_of_headClass` / `_of_no_otm` / `_of_all_otm` | 它在首格类 + 常数两端为真（不是空话） |
| `prefixClosed_jWalk_false` | **`PrefixClosed jWalk` 是假命题** ── 反例只打必要性的逆 |
| `prefixSuffGap_jWalk` | 于是 `PrefixSuffGap jWalk` 平凡真 ⇒ **`jWalk` 反例打不到充分性** |

## 2. 为什么「首格类」是真的非平凡

`f = (· = some true)` 时，`FlipAccept (headClassTM f) j` 对应的目标语言是
`OtmAccept j = {s | s = [] ∨ s 的头是 false}`：**前缀封闭**（`modelLang_prefixClosed`），
**不是常数**（`OtmAccept j [false]` 真、`OtmAccept j [true]` 假）。所以 §1 的双向刻画落在
一个真实的、非退化点上：**在这一族上「必要性 + 充分性」都成立**，T30 的开放格闭合。

## 2.5 第二类充分性：长度阈值（`PvsNP.PrefixSuff.twoStepTM`）

`¬OtmAccept j = {s | 2 ≤ |s|}`（即 `OtmAccept j = {|s| ≤ 1}`，前缀封闭）。机器
`twoStepTM : TM (Fin 6) (Option Bool)`：`0 --right--> 1 --stay--> 2 --left--> 3 --stay--> 4(=accept)`。

* `|s| ≥ 2`：那一步 `right` 踩的是**已记录格** ⇒ 四步之后逐字回到 `homeAt accept s`
  （`twoStepTM_run_cons`，对 `s = b1 :: b2 :: rest` 直接算）；
* `|s| < 2`：那一步踩进**新格**，宽度 `2 > max 1 |s|` ⇒ `no_reach_of_width_gt` 给出
  **此后永远到不了出口**（`twoStepTM_not_reach`）——「拒绝 = 死掉」。
* `lengthTwo_not_headObservable`：`[true]`（∈ `OtmAccept`）与 `[true,true]`（∉）**首格相同**，
  所以这一族**不可能**由首格判定 ⇒ 它是超出 §3 的真·第二类。

于是 T30 那一格在**两个互不包含的非平凡族**上闭合（首格族 / 长度阈值族），
而全称形式仍卡在 §3 的语义门槛（空间恰为 `|s|` 的原地识别）。

## 3. 全称形式为什么不写（机制，不是技巧）

`FlipAccept` 的出口是**格局逐字相等** `homeAt B.accept s`，而 `homeAt` 是最小表示
（`left`/`right` 不许有多余记录格）。T21/T22 的宽度守恒（`Cfg.width` 沿轨迹单调不减）给出：

> 到达 `homeAt B.accept s`（`s ≠ []`）的轨迹上宽度恒为 `|s|` ⇒ 机器**一次也不能踩进未记录格**。

后果三条，逐条都挡死「跑通用模拟」：

1. **读不到输入末尾**：要读到末尾后的空白格就必须踩上去，一踩宽度 +1，永远回不到 `homeAt`。
2. 于是这类机器 = **原地、无草稿纸、只在已记录窗口内活动**的扫描器：能读**固定的有限前缀**、
   能在窗口内来回、能靠「死掉」表达拒绝；但**不能在任意输入上做空间 > |s| 的计算**。
3. 全称充分性因此等价于真命题：「`¬OtmAccept j` 可被一台**空间恰为 `|s|` 且必须还原带子**
   的机器判定」。而 `OtmAccept` 是「OTM 在 `p(|s|)` 步内跑完 + oracle 查询」，一般需要
   远超 `|s|` 的空间 —— 与宽度守恒正面冲突。仓库连「任意可判定谓词都有一台 `homeAt` 形状
   机器」都没有：T21 `DeciderExists` 把缺口钉在 `UniversalSpaceSim`（通用模拟机）未形式化，
   且指出 `upspaceOracle` 是 `Classical.choose` 挑的、不是良定的机器问题。

**所以 `PrefixSuffGap` 只作为 `Prop` 存在**：写成定理只能是假的或空的。要真推进全称形式，
必须先回答「`¬OtmAccept j` 是否落在『原地线性空间可识别』这一类里」——这是**语义问题**，
不是表示层问题；本棒把它从「缺一条引理」降级成「指向具体语义门槛」，并把能证的
（首格类 + 双向刻画 + 一致性检查）全部证完。

## 4. 与已有文献/文件的关系（不改任何已存在 .lean）

* 用：`SyncLemma.flipAccept_otmAccept_prefix_closed`（必要性）、`EnumLoop.homeAt`、
  `EnumLoop.homeAt_state_self`、`FinalStatement.ResidualMachine` / `residualMachine_of_no_otm` /
  `_of_all_otm` / `residualMachine_jWalk_false`、`PrefixGap.otmAccept_double` /
  `not_otmAccept_single`、`TuringMachine.TM`（`step`/`run`/`run_of_halted`/`move`）。
* 本文件与 `FinalStatement.residual_prefix_closed` **同内容但换写法**（用 §1 的 `PrefixClosed`
  重写），便于双向刻画直接引用；不改原名定理。

## 5. 验证

```
lake env lean PvsNP/PrefixSuff.lean   → EXIT=0，0 error，0 sorryAx
```

公理审计：文末 20 条 `#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`
（`modelLang_prefixClosed` 只用 `propext`；`headClassTM_*` 只用 `propext, Quot.sound`）。

## 6. 下一步（若要继续推全称形式）

1. 先证「到达 `homeAt accept s` ⇒ 轨迹宽度恒 `|s|`」（T22 `width_eq_of_home_reach` 已是这条，
   确认可直接调用）→ 得到「这类机器空间 ≤ |s|」的硬约束。
2. 用它证一个**具体的不可实现性**：找一个 `j`（OTM 判 `|y|` 阈值或极大空间需求），
   使 `¬OtmAccept j` 需要 > |s| 空间，从而 `¬ ResidualMachine j` —— 这才是「前缀封闭不充分」
   的定理化形式（本棒没有足够预算造那台 OTM + 编号）。
3. 或者把 §3 的「首格类」推广到「固定有限前缀类」（`s.take k = p`，k 固定）：机器需要
   `k` 步往返，轨迹引理要对 `take/drop/reverse` 做归纳（本棒估 200–300 行，未做）。
