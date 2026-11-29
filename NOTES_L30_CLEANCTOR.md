# NOTES_L30 — 造机侧干净：`wr ≡ none` + 带子可复原 ⟹ `CleanHaltsB_O`

文件：`PvsNP/CleanVerifierCtor.lean`（492 行，`lake env lean` EXIT=0，零 sorry，
零新公理，`#print axioms` 只有 `propext` / `Quot.sound`）。

## 0. 交付清单（逐条对表）

| 交付 | 定理 | 签名要点 |
|---|---|---|
| 3 个 error 修掉 | — | 见 §4；EXIT=0 |
| 三段式构造器 | `cleanCtor M` | `:= cleanWrap M`，见 §2「为什么不是改名」 |
| 语言不变 | `cleanCtor_decides` | `p x.length + 1`，只多出口那 1 步，与码长无关 |
| **干净（全部价值）** | `cleanCtor_clean` | **`CleanHaltsB_O (cleanCtor M) A m (b + 1)`**（逐字沿用 `EnumLoopOracle.lean:785` 的定义，未改动） |
| 接口非空（落地例） | `nopM_cleanCtor` | `CleanHaltsB_O (cleanCtor nopM) A m 2` |
| 不可省性（机检反例） | `wipeM_not_clean` | `¬ CleanHaltsB_O wipeM A 1 b`，对**任意** `b` |
| 路线说明 | 本文件 | — |

`CleanHaltsB_O` **没有出现在任何前提里**（`grep` 只有第 258 行作结论、§5 反例作否命题）。

## 1. 路线：把 L29 的两堵墙搬进接口，再证接口够用

L29（`NOTES_L29_CLEANVERIFIER.md`）机检证否的是**包装路线** `cleanWrap M` 无条件把
`ODecidesInTime` 提升为 `CleanHaltsB_O`。两堵墙：

1. **缓冲残留**。`ostep` 里 `buf` 唯一清零口是 `ask` 分支（`answer` 置 `[]`），`plain`
   只追加 `(wr …).toList`。包装机的 `ask` 只有一个落点（全局 `yes`/`no`），
   「这次到 `ask` 是从内层 `M` 的正常询问来的、还是停机后出口清缓冲来的」这一 bit
   无处安放。反例 `sloppyM`：1 步接受，`wr 0 = some true`，包装后缓冲永远残留 `[true]`。
2. **带子还原**。`CleanHaltsB_O` 要求出口格局与 `ohomeAt start bs []` **逐字相等**
   （含带子）；`ODecidesInTime` 对此一无所知。单带上包装机无法复原已被内层机覆盖的内容。

本文件**不重复包装**，而是把这两条变成**内层机身上的接口条件**，再证接口充分：

* 根因 1 由 `hwr : ∀ q g, M.wr q g = none`（**静态**、逐机器可核、无运行期 bit）消掉：
  `ostep_buf_nil` / `orun_buf_nil` 证明缓冲从 `[]` 出发恒为 `[]`。**没有东西要清，
  就不需要 ask 落点那一 bit** —— 这正是 `sloppyM` 卡住的地方，而 `sloppyM` 恰恰违反 `hwr`。
* 根因 2 由 `TapeRestores M A m b`（只要带子回原位 + 首次停机 + 步数上界，**不管缓冲**）
  承接：内层机自己负责复带，`cfg_eq_homeAt` 把「拉链三元组相等 + 状态指定」翻成
  `cfg = homeAt q bs`，与 `orun_buf_nil` 合起来用 `ocfg_eq_of_cfg_buf` 拼成
  **整格逐字等于 `ohomeAt accept/reject bs []`**。

三段式（存带 → 跑 `M` → 复带 + 清缓冲）在接口成立时**退化**：
存带段 0 步（带子留给人跑，`saveTape` 只提供规格，且 `saveTape_homeAt_state_irrel`
说明它只依赖带子、可搬进受保护区）；跑 `M`（≤ `b` 步，`M` 自己复带）；出口 1 步
（`cleanWrap` 的 `δ (inl accept) = (inr 0, g, stay)`）。

## 2. 为什么这不是 L29 证否路线的改名

L29 的 `cleanWrap_clean_of_clean` 要求内层机**已经**满足 `CleanHaltsB_O`
（`B.orun … = ohomeAt …` 整格，含缓冲空）。本文件的前提严格更弱且**逐条可独立机检**：

* `hwr` 是 `∀ q g, M.wr q g = none` —— 定义等式，`rfl`/`decide` 级别；
* `TapeRestores` 里**没有** `buf = []` 这一项（结构体字段只有带子三元组 + 状态 + 步界 + 早停）。

而结论仍是 `CleanHaltsB_O (cleanCtor M)`。所以新增内容是**充分性**：缓冲空不再是前提，
而是从 `hwr` **推**出来的。这一点在 L29 里不可能成立（`sloppyM` 即反证）。

机器本体确实复用 `cleanWrap`（避免重复造 30 行 δ），但**语义增益全部来自两个前提
+ §1 的推导**；`cleanCtor` 与 `cleanWrap` 的差别正是「它只在接口机身上被使用」。

## 3. 诚实的边界（未做项）

1. `hwr ≡ none` 是**真限制**：禁止一切「把询问结果暂存到缓冲」的机器。对它成立的机器类
   非空（`nopM`、以及 `OCat` 线上 `wr` 恒 `none` 的组合机），但不是所有 `P^A` 机。
2. `TapeRestores` 必须由**造机侧**交付：§5 机检说明从 `ODecidesInTime` 推不出来 ——
   `wipeM` 一步接受全集且首步把输入格抹成 `none`，`Collapses` 成立，
   `no_clean_of_collapses` 给出 `¬ CleanHaltsB_O wipeM A 1 b`（任意 `b`）。
   单带下唯一出路是造机时保证复带（或加第二条带）。
3. 入口点错位（`ODecidesInTime` 从 `oinit x`，`left = []`；`CleanHaltsB_O` 从 `ohomeAt`，
   `left = [none]`）仍由 L29 §0 记的「补白不变」桥接负责，**不在本文件**。

## 4. 三处 error 的修法（给未来的自己）

* `312:4` / `314:38`（`orun_eq_of_collapses`，一对）：`rw [OTM.orun_succ, …]; simpa using h`
  在 `k+1+1` 这种**非字面** `n+1` 上只会改写等式左边，右边形状没动，随后 `ih` 找不到模式。
  改法：**先 `have hk` 钉住 `orun (k+1)` 的中间等式，再用 `calc` 逐段给 `orun_succ`
  显式参数**（`OTM.orun_succ B A (k+1) _` / `.symm`），完全不依赖 `simp`/`rw` 的模式搜索。
* `421:73`（`wipeM_decides`）：`simp [OTM.orun, wipeM, TM.init]` 把 `wipeM` 展开成
  匿名结构字面量后就停在 `{…}.ostep A ({…}.oinit [])`（`ostep`/`oinit` 不在 simp 集），
  留下 unsolved goals。具体机器用 **`cases x <;> rfl`** 一步到底（`Fin` 字面量相等
  是定义层可判的）。

## 5. `b` 对 `p` / 码长的依赖

* `cleanCtor_clean`：界是 **`b + 1`**。`b` 是 `TapeRestores M A m b` 里 `M` 自己的复带步界，
  `+1` 是出口那一步。**与码长无关**；若 `M` 在 `p m` 步内决定，取 `b = p m` 即得
  `p m + 1`。
* `cleanCtor_decides`：`p x.length + 1`，同样只多 1 步。
* 两者一致：构造器不引入任何依赖码长的开销（存带段 0 步的原因就在这；真正的存带
  多项式开销在「加第二条带」的方案里才会出现）。
