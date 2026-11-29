# T19 · `FlipAccept` 的可满足性（设计判断）

仓库：`projects/frontier/p-vs-np-lean`，HEAD `cb0eefb`（T18）。
本笔记对应 `PvsNP/FlipAcceptSat.lean`（零 sorry，公理 ⊆ {propext, Classical.choice, Quot.sound}）。

## 0. 一句话

**`FlipAccept` 里那台 `B` 是普通 TM（`TM` 结构没有 oracle 槽），所以 `hsem` 要的是「造出判定器」，
不是「允许调 oracle」。`FlipAccept` 不是矛盾（有具体可满足实例），也不是定理（`B` 是自由参数，
全接受机就是反例）——它是一台机器的规格。T7 只判死了「单一固定多项式空间预算」那一款，
判不死「空间不设限的一台 TM」，所以不能拿 T7 说 `FlipAccept` 不可满足。**

## 1. Q1：`B` 是普通 TM 还是 OTM？（逐字依据）

| 位置 | 内容 | 说明 |
|---|---|---|
| `PvsNP/TuringMachine.lean:33` | `structure TM (Q Γ : Type)` 字段 `start accept reject blank inp δ` | 第二个参数 `Γ` 是**带字母表**；整台机器**没有 oracle 字段** |
| `PvsNP/Relativization.lean:24` | `structure OTM (Q Γ : Type) extends TM Q Γ`，加 `ask yes no wr` | 带 oracle 的是**另一个**结构 |
| `PvsNP/Relativization.lean:50` | `def orun (O : List Bool → Bool) : ℕ → OCfg → OCfg` | **oracle 是运行时的显式参数**，`OTM` 自己也不存 oracle |
| `PvsNP/HFlipReal.lean:76` | `def FlipAccept (B : TM Qb (Option Bool)) (j : ℕ) : Prop` | `B` 的类型是 `TM`，**不是** `OTM` |
| `PvsNP/SelfRefSem.lean:63` | `def OtmAccept (j) (y) := ((enumDecider j).M.orun upspaceOracle …).cfg.state = accept` | oracle 含量全在**另一侧** |

`(Option Bool)` 是三符号带字母表 `{none, some false, some true}`（同款见 `TagPrinter.lean:29`
`def tagPrinter : TM (Fin (j+6)) (Option Bool)`、`ChainWire.lean` 全文用 `Cfg _ (Option Bool)`），
是**设备把 oracle 答案当带符号读**的载体，不是查询接口。

→ **Q1 答案：普通 TM。** `B` 的每次运行都是 `TM.run`（两参：步数、格局），没有任何位置能塞
`List Bool → Bool`。这已形式化为 `flipAccept_unfold`（`Iff.rfl`，展开后只剩 `TM.run`）。

## 2. Q2：可满足吗？（本文件的形式化答案）

| 定理 | 内容 |
|---|---|
| `flipAccept_of_never_otm` | `B` 全接受 ∧ `OtmAccept j` 恒假 ⇒ `FlipAccept B j` |
| `not_flipAccept_of_always_accept` | `B` 全接受 ∧ `OtmAccept j` 有真点 ⇒ `¬ FlipAccept B j` |
| `not_otmAccept_jReject` | 取 `j` = 一律拒绝的 OTM（`p = 0`，零步停在 reject）：`OtmAccept j` 恒假 |
| `otmAccept_jAccept` | 取 `j` = 一律接受的 OTM：`OtmAccept j` 恒真 |
| **`flipAccept_satisfiable`** | **`∃ j B, FlipAccept B j`** ✅ 具体实例 |
| **`flipAccept_not_universal`** | **`∃ j, ¬ ∀ Q _ B, FlipAccept B j`** ✅ 反例 |

所以：

* **不是「不可满足」** —— 有实例。
* **不是命题（定理）** —— 对某些 `j` 全称形式直接假（这跟 T18 §0 的判断一致：`B` 是自由参数，
  `∀ B, FlipAccept B j` 不可能成立，只能是「`B` 长这样」的规格）。
* 真正待建的，是**对感兴趣的 `j`** 找一台 `B`。那不是逻辑问题，是机器问题。

## 3. 和 T7 的边界（不许越界，越界就是假定理）

`OracleAsk.query_space_unbounded (D) : ∃ i z, 2 ≤ |z| ∧ |z|^D + D < |z|^(d_i) + d_i`
（`OracleAsk.lean:104`）否定的是 `AnswersUpspaceInSpace D`（`OracleAsk.lean:60`）：

```
∃ (k m) (M : TM (Fin k) (Fin m)), ComputesBoolInSpace M upspaceOracle (fun n => n ^ D + D)
```

即「**一台**不带 oracle 的机器、在**固定**空间预算 `|n|^D + D` 内忠实回答所有 tag」。
`FlipAccept` 的签名里**没有 `D`**、**没有空间上界**；它要求的是「一台机器、预算不设限」。

* `no_single_D_suffices` / `query_space_unbounded` ⇒ **任何用固定指数子机去接的做法都失败**
  （`upspaceOracleTrunc_ne` 同一条理由：截断 = 换了 oracle）。
* 但 ⇒ **不**出「不存在任何普通 TM」。空间不设限的 TM 不在 T7 的射程内。
* 因此：**不能**写「`FlipAccept` 在这套框架里不可满足」。能写的只有
  「**固定多项式空间的设备**不可能给出 `FlipAccept`」，这正好是 `DeviceLayer`（T17）那条路的死因。

形式化上这条边界表现为：`FlipAccept` 的定义式里不出现 `D`（`flipAccept_unfold` 的类型即证据，
量化只有 `m s`），所以任何 `∀ D, …` 形状的定理都**不可能**直接作用在它身上。

## 4. Q4：`hsem` 要「能造出判定器」还是「允许调用 oracle」？

**要造出判定器。** `hsem_of_device`（`HSemAssembly`）的语义前提是 `FlipAccept B j`，
`B : TM Qb (Option Bool)`（`HFlipReal.lean:76`），跑的是 `TM.run`（`flipAccept_unfold`），
**没有任何 oracle 参数可填**。对比：`OtmAccept` 那一侧才写 `orun upspaceOracle …`
（`otmAccept_unfold`，`rfl`）。

也就是说，`hsem` 把「oracle 含量」全部压在被判定语言那一侧（`OtmAccept` 内部），
判定机这一侧必须**自己复现**那些答案 —— 这正是 T7 说固定空间子机做不到的事，
也正是 `hflip`/`FlipAccept` 在整个自指证明里成为「最后一条账」的原因。

**补充（设计判断，未形式化）**：若框架**允许** `B` 是 `OTM`（把类型改成 `OTM Qb (Option Bool)`），
`FlipAccept` 会**塌成几乎免费**：给 `B` 的 oracle 就填 `upspaceOracle`，内层机的查询原样转出去即可，
连「符号翻转」都不用做（T18 已证翻转免费）——这等价于说「假设 `B` 能问 oracle」时
`hsem` 的前提退化为「`B` 就是内层机本身（换 accept/reject）」，一字信息量都没有。
框架坚持 `TM` 而不是 `OTM` 是**正确**的设计：`hsem` 想说的正是「设备**不**能问 oracle、必须自己算」。
把 `OTM` 放进去会把这条最后一条账偷偷抹平（collapse 那一步需要的 `SpaceDecider` 仍然缺，
但 `hsem` 会假绿）。

## 5. 剩余缺口（精确，不拿 sorry 糊）

要真正把 `FlipAccept` 证成（对 `hsem` 用到的那些 `j`），只有两条路：

1. **造机器**：一台普通 TM，把 `s` 解成 tag → 选 `spaceDeciderOf i` → 按 `d_i` 跑 → 取反。
   框架里缺的是「按 `d_i` 动态选空间」的运行时机制（现有 `AskDevice`/`DeviceLayer` 都是**固定**指数），
   且 `query_space_unbounded` 证明固定指数一定错。→ 这是机器工程，不是逻辑。
2. **改规格**：把 `hsem` 的前提换成 `OTM` 版（或用「设备 + oracle 直连」的架构），
   但那会让 collapse 那一步（需要 `SpaceDecider`，`CollapseFinal.lean:109` `SliceGap`）与
   `hsem` 的前提不再匹配 —— 即「省了 `hsem`，丢了 collapse」。

**判断：这套框架的 `hsem` 要「能造出判定器」，而且这台判定器必须不靠 oracle、
不靠固定空间预算自己复现 `upspaceOracle` —— 这正是本框架目前唯一没有机器的那一格。**
