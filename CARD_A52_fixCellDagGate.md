# CARD A52 — 修 `cellDag_gate` 的未解目标（A46 唯一一处漏洞）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
可写文件：**只有 `PvsNP/SavitchCellStep.lean`**（它现在不在仓库里，在 `quarantine/broken_20261203_2350/`）

## 背景（硬事实，别人已经核过）
- A46（commit `0afa5c6`）的 `SavitchCellStep.lean` **`lake build` 失败**，已在 `2f39fbb` 被移出仓库，存进 `quarantine/broken_20261203_2350/SavitchCellStep.lean`。
- 失败点就一处：`cellDag_gate`（原文第 ~508 行附近）收尾 `simp` 留下 `Int.toNat` 目标没关。
- 公理表里 `cellDag_gate` 显示 **`sorryAx`** —— 说明它其实依赖了 `sorryAx`，这个必须清掉（`sorry` 字样可能藏在 tactic 里，`grep` 找不到就按公理表判定）。
- 文件里其他 20 条定理（`step_local` / `step_decompose` / `cellDag_agrees` / `step_cells_eq` / `tape_len_not_invariant` …）公理表都干净，**别动它们**。

## 要做
1. `cp quarantine/broken_20261203_2350/SavitchCellStep.lean PvsNP/SavitchCellStep.lean`（**只 cp，不动 quarantine 原件**）。
2. 只修 `cellDag_gate` 这一处：
   - 先看它到底想要什么等式（`Int.toNat` 目标 ⇒ 十有八九是「`Int` 偏移取 `toNat` 后与 `Nat` 下标对不上」，需要一条 `Int.toNat_of_nonneg` / 显式 `Nat` 化的桥）。
   - 补一条小引理（例如 `toNat_offset` 之类）把 `Int` 与 `Nat` 的换算拆出来证，再喂回原证明。**不要 `omega` 一把梭碰运气**（碰不出来就白烧）。
3. **不许降级**：`cellDag_gate` 的陈述一个字都不许改弱（它接 A45 的 `dagOut`，改弱了就断链）。真的证不出来，就把陈述原样留在文件里、但**用 `example` + 注释标明「未完成」并把整个定理注释掉**，然后在报告里写清「断在哪一步、缺哪条 `Int`→`Nat` 引理」。注释掉比留 `sorry` 诚实。
4. 修完必须跑**真的** `lake build PvsNP.SavitchCellStep`，并贴出：
   - `grep -c "error:" ` 的结果必须是 **0**
   - 公理表里 `cellDag_gate` 不再出现 `sorryAx`
5. 全库回归：`lake build` 整体 EXIT=0（别把别人弄坏）。

## 硬规矩（这条是重点，上个卡就是栽在这）
- ❌ **不许** `lake env lean x.lean | head` 然后报「EXIT=0」——管道会把真实退出码吃掉，`head` 还会把末尾的 error 截掉。
- ✅ 正确做法：`set -o pipefail` 之后再接管道；或者把输出重定向到文件，然后 `grep -n "error:" out.txt`、`echo EXIT=$?` 直接取 lean 的退出码。**只有 `error:` 计数 = 0 才算过。**
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只 `git add PvsNP/SavitchCellStep.lean`，严禁 `git add -A`
- 零新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- 编译过立刻 commit，message：`A52 修 cellDag_gate: Int.toNat 桥引理补齐/或诚实注释(写明缺口), error: 0, 公理表无 sorryAx; 零sorry零axiom lake build EXIT=0`

## 报告（≤10 行）
`cellDag_gate` 修成了还是注释掉了｜根因是哪条 `Int`↔`Nat` 换算｜补的引理叫什么｜`grep -c "error:"` 的数（必须 0）｜`cellDag_gate` 公理表还有没有 `sorryAx`｜全库 `lake build` EXIT｜commit｜行数
