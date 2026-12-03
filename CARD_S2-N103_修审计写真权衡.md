# CARD S2-N103 · 修审计的六条 + 造一条真权衡

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`dc8da78`，审计报告：`AUDIT8_今晚四个文件.md`（commit `24c4db9`）

**两种动作，严格分开：**

### A. 只改注释（不许动任何以 `theorem` / `def` / `lemma` / `instance` / `import` 开头的行）

这四条按审计报告改注释或换个诚实的说法：

| | 位置 | 怎么改 |
|---|---|---|
| M3 | `CarryTradeoff.blind_write_needs_states` 的 docstring | 把「写出 m 个不同符号」改成「δ 表把状态映到 m 个不同符号」。另加一句：取 `f i := accept`（停机态）时一步也不写，所以这只是 δ 表的约束，不是「写出」 |
| M4 | `CarryTradeoff.blockWidth` 的 docstring | 「⌈log₂ m⌉」是错的：`blockWidth 4 = 3` 而 ⌈log₂4⌉ = 2。改成正确的表述（例如「最小 w 使 `m ≤ 2^w`…」——**先机检核对再写**，别又写错） |
| M5 | `StateMoveTM` §0 | 删掉「两条边界都在正文给成定理」这半句；改成「`|Q| ≥ |Γ|` 未形式化（`NOTES` 有记录）；`|Qmv| = 4+|Sym|` 无法陈述，因 `Sym` 无限无 `Fintype`」 |
| M6 | `CarryTradeoff` 文件头表 + `:349` | B 栏的「`D·s·(s+2)` 步」注明这是 `def BSteps` 的定义，**不是实测 run**；顺手清掉 LaTeX 残渣 `$c^0$$|Γ|^1$` |
| M1 的一半 | `carry_tradeoff` 的 docstring | 名字改不动（定理行不许动），那就把 docstring 改成诚实版：「本定理**不**表达权衡，只是并排陈述 A/B 两栏各自的数字；真正的权衡见 `CarryTradeoffSharp`」 |
| M2 的一半 | `C_cannot_deliver_three` docstring | 注明真因是「读啥写啥」（δ 只看读到的符号），与「只有 2 个状态」无关 |

改完逐条回读，并在汇报里贴「改前 / 改后」原句。

### B. 新建文件，造一条**真的**权衡

新建 `PvsNP/CarryTradeoffSharp.lean`，200 到 350 行。

要求：**同一个实例下**对 A、B 两栏做真正的对照。也就是说，固定 `m`（字母表大小）和 `|left| = L`（搬运距离），
给出两条量：

- A 栏：状态数 `2m+1`，搬运步数（**run 出来的**，不是 `def` 出来的）
- B 栏：状态数 `4`，搬运步数（同样 run 出来）

然后证明一个**真正的不等式型权衡陈述**，例如：
「存在常数 `c`，使得对每个 `m ≥ 2`，A 的状态数 > B 的状态数 且 A 的步数 < c·B 的步数」，
或者反过来给出「不可能同时最优」的否证型定理。

关键判据（审计线会按这个卡复核）：
1. 两栏的数字必须出现在**同一条定理**里，且是同一个 `m`、同一个 `L`
2. 步数必须来自 `run`（可以是已有的 `carryM` / `carryAt` 的 `_run` 定理），不许用 `def` 直接规定
3. 必须有不等于常数倍的实质内容（例如 `2m+1 > 4` 对 `m ≥ 2` 成立，且步数比有个不依赖 `m` 的上界）
4. 如果发现「真权衡」其实不成立，**照实说并给出反例**，这也算合格交付

## 2. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 新建只许 `PvsNP/CarryTradeoffSharp.lean`；注释修改只许碰上面四条 + 两处 docstring
- **不许**改 `tools/check_docs.py` 放宽检查；改完必须让 `tools/check_docs.py` 仍然 `OK`
- 验证：`~/.elan/bin/lake env lean PvsNP/CarryTradeoffSharp.lean`（PATH 里没有 `lake`）；
  注释修改后要重跑 `~/.elan/bin/lake env lean PvsNP/CarryTradeoff.lean`
- **不许** `lake build`、不许全库
- 两次 commit：一次注释修正（`CarryTradeoff.lean` + `StateMoveTM.lean`），一次新文件

## 3. 形状别信我

见 AUDIT8：`carry_tradeoff` 就是因为我给了个假形状才成了伪定理。开工前 `/tmp` 用 `example` 试真假、
试空前提、试是不是只证到上界。汇报逐条回答。

## 4. 汇报格式

1. 两个 commit hash
2. 注释修正逐条「改前 → 改后」
3. 新定理完整签名 + 它在 `m = 2, L = 3` 与 `m = 5, L = 10` 两个实例上的具体数字
4. lean 退出码 + `tools/check_docs.py` 的输出
5. 三条自检结论 + 卡点
