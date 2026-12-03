# CARD S2-N131 · 修 D13：给自然证明屏障一个**可满足**的前提

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`cc8de67`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 现状（先读，别重证）

`SECOND_STEP_STATUS.md` 附录 B + `PvsNP/SecureDagUnsat.lean`：
`SecureAgainstSmallDag C c n₀` 在 `c ≥ 1` 且该层有见证时**不可满足**（单点测试一击必杀）。
⇒ 26 条屏障头条全真空。

`hsize`（小电路）在证明体里**从未被使用**。所以这套形式化其实没表达 RR。

## 2. 任务：新建 `PvsNP/NaturalRepair.lean`（300–500 行）

### ① 候选口径（先在注释里写清，再挑一条实现）
- **(P) 概率化**：`∀ m ≥ n₀, ∀ S 小, E_{h ← uniform(C m)}[advPoint S h] ≤ (1/2)·2^{-c·m}`
  （把「对所有 `h ∉ C m`」换成「对随机 `h ∈ C m` 的期望」）
- **(Q) 密度浮动**：`advPoint S h ≤ (1/2) - δ(S)`，其中 `δ(S)` 与 `S` 的密度挂钩
- **(R) 只对 `S = C m` 要求**：`advPoint (C m) h ≤ …`（最弱，但可满足性显然）

**先判断哪条能在本库现有定义（`advPoint`、`Large`、`TestSmallDag`）下证出「可满足 + 能推屏障」。**

### ② 必须先证「可满足」
```lean
theorem repair_satisfiable : ∃ (C : Property) (c n₀ : ℕ), <候选口径> C c n₀
```
**这条不过，整个修复没意义**——D13 就是这么来的。

### ③ 再证「能推出点什么」
```lean
theorem repair_implies_<某种结论> : <候选口径> C c n₀ → … → False
```
结论可以弱（比如「`C m` 不能同时 largeness + 有逃逸 + 构造性」），
但**不许**重复 D13 的结构（即不许把「该层有见证」当下设 —— 那还是空）。

### ④ 诚实登记
- 若三条候选都做不到（可满足 + 有内容），**照实说**，并在文件里写清每条卡在哪（附反例或不可满足性证明）。
- 文件头必须写：**这修的是前提，不是推翻 RR**；RR 的「小电路 ⇒ 可区分」若仍未进入证明，要明说。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/NaturalRepair.lean`；不改任何已存在文件（尤其不改 `NaturalSecureDag.lean`、`NaturalBarrier.lean`）
- 单独一次 commit；只 `git add` 自己那个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/NaturalRepair.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- 引理名 `#check` 现查；`PrFunSet`/`PrPoint`/`advPoint` 的定义先抄清楚

## 4. 形状别信我（今天第 25 次）

`advPoint` 是 `ℚ` 上的绝对值差（`|PrFunSet S - PrPoint h S|`）。
期望值要用 `Finset.sum / card`，注意 `C m` 可能为空（空集上的平均没定义）⇒ 候选口径里要处理 `C m = ∅`。
单点测试在概率化口径下**仍然是** 1/2，所以 (P) 若只改「对谁量化」而不改界，**照样不可满足**——先想清楚这一点再动笔。

## 5. 汇报格式

1. commit + 行数
2. 你选了哪条口径，为什么
3. ② 可满足性的见证（具体 `C`、`c`、`n₀`）
4. ③ 推出了什么；推不出就说卡在哪
5. lean 退出码
6. 一句话：D13 修好了 / 修不了，因为……
