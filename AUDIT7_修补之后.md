# AUDIT7_修补之后 —— `dc3dcb9` 的四个文件复查

日期：2026-12-01　执行：S2-N91-audit7（只查账；仓库源码零改动；探针全在 `/tmp`，已删）
前置：`AUDIT6_InterpStep.md`、`CARD_S2-N89_修InterpStep.md`
方法：读源 + 手推 + 小探针（`lake env lean /tmp/*.lean`，只 import 已编 olean、只用 `-o /tmp`，没跑 `lake build`/gate）

## 0. 一句结论

四条修得都**真**：反例是真一步（`decide` 零公理）、下界是真下界且**紧**（第 `|left|+3` 步就到 `turn`，我按步打表核过）、
删 `halt` 零连带、`C=5` 的算术没错。新问题不在定理，在**账**：这四个文件**不在 `lake build PvsNP` 的图里**
（`PvsNP.lean` 一条都没 import），`Audit.lean`/`HEADLINES` 也不覆盖 ⇒ gate 绿不绿跟它们无关；
`C=5` 里的 `width` 那一段**没有机器**（`setState_local` 是静态改写），`9` 是四段之和的下界估计，不是某台复合机跑出来的。

## 1. 总表

| 对象（文件:行） | 查什么 | 结论 | 证据 |
|---|---|---|---|
| `cEx`（Fix:28） | 状态 3 是不是停机态 | **不是**：`accept=1 reject=2`，3 两者皆非 | 探针 `#eval` → `(1,2)` |
| `layout_grow_one_step`（Fix:41） | 真一步？ | **真**：`simStep` 一步 `state 0→3`、`layout 3→6`、`cellsUsed 1→1` | 探针；`layout_length` InterpStep:133 |
| 同上 | 第二步还活不活 | **活**（state 仍 3，非停机，是合法中间配置） | 探针连跑两步 |
| 跳变归因 | 是不是只怪一元块 | **是**：Δ长 3 = Δstate 3，`cellsUsed` 不动；`layoutFixed` 长度 `width+1+(cellsUsed+1)` 无 state 项 | FixedStateBlock:122；InterpFull:115 已证 `+1` |
| `scanL_state`（Fix:53） | 前提会不会漏一般情形 | **不漏**：`bs=mark::left.reverse`，`left : List ℕ` ⇒ 靠 `data_ne_sep`/`mark_ne_sep` 对**任意** cfg 成立 | Fix:82-88；InterpStep:219-229 |
| `interpStep_read_no_early`（Fix:79） | 对所有 cfg？紧不紧 | **对所有 cfg**；**紧**：`left=[5,7]` 时 t=0..4 全 `toLeft`、t=5(=`|left|+3`) 才 `turn` | 探针步表 |
| `interpStep_roundtrip_no_early`（Fix:160） | 往返下界 | 紧：同例 t≤8 不 `ready`，t=9=`2·2+5` 才 `ready` | 探针步表 |
| 下界三条的公理 | 有没有 sorry | 干净：`propext, Quot.sound`；反例那条**零公理** | `#print axioms` |
| `stateCountOf_eq_four`（InterpStep:204） | 有谁依赖过 5 | **没有**：全库无引用（除文档） | `grep stateCountOf` 只命中本文件+HEADLINES |
| `FixedStateBlock` 引 InterpStep | 删 halt 后还对不对 | **对**：我在 HEAD 上重编，`EXIT 0`，13 条 `#print axioms` 全绿 | `lake env lean ... -o /tmp/fsb_probe.olean` |
| `InterpFull` | 能不能编译 | **能**（源码级 `EXIT 0`），但 `.lake` 里**从来没有过**它的 olean | 重编 + `find -name InterpFull.olean` 为空 |
| `interpBudget`（InterpFull:57） | 9 怎么来、有没有重复 | 9 = 3+3+3（读/搬/移各一段常数）；`|left|` 没重复 | :57-70；见 §D |
| `interpBudget_le`（InterpFull:68） | 5 是否最省 | **不是最省**：`2(cellsUsed+1)+width+5` 严格更紧；无加性项时 5 是最小整数 | 手算，见 §D |
| 四个文件的 gate 覆盖 | 在不在构建图 | **不在**：`PvsNP.lean` 无一条 import；`Audit.lean` 无一条 | `grep` 空 |

## §A 下界：真下界，而且顶到头了

- **范围**：定理是 `∀ (c) (cfg) (t)`，只谈 `interpBase.run t (startCfg cfg)` —— 即读相位从**标准起点**出发。
  读相位每次都从 `startCfg` 起，所以这个范围就是它该有的范围，不是偷窄。
- **前提不漏**：`scanL_state` 要 `bs ++ sep :: tail` 且 `bs`、`b` 都 ≠ `sep`。代入 `bs = mark :: left.reverse.map data`、
  `b = data head`，两个不变量对**任意** cfg 都成立（`left : List ℕ` 造不出 `Sym.sep`）。所以不存在「left 里本来就有 sep」的漏网情形。
- **紧**：`left=[5,7]` 打表：t=0..4 `toLeft`，t=5 `turn`（= `|left|+3`），t=6..8 `toMark`，t=9 `ready`（= `2|left|+5`）。
  定理卡在 `t ≤ |left|+2`，正好差一步，**不能加强**；`interpStep_read_exact` 在 `|left|+3` 兑现，所以「恰好」这次是名副其实。
- 小账：下界三条**没有任何下游使用者**（只有 Fix 文件自己 `#print`），属「补账用的护栏」，留着对、不承重。

## §B 删 `halt`：零连带，但账外没跟上

- 源码级：`git diff 5026c28 dc3dcb9` 只有 ①`Ctrl` 少一个构造子、②`reject := ready`、③文档、④两条 `#print`；
  **没有一条定理陈述被改弱**。`halted := state=accept ∨ state=reject`（TuringMachine:54），`accept=reject=ready` 合法且语义不变（ready 本来就停）。
- 依赖面：`stateCountOf` 全库只在本文件与文档出现；`InterpStep.lean:204` 之后的东西（`states_covered` 等）仍对。
  我把 `FixedStateBlock` 在 HEAD 上**重编过**：`EXIT 0`，公理全绿 ⇒ 「引 InterpStep 的地方仍然对」这句成立。
- **账外三笔（要记账，不是定理问题）**：
  1. `FixedStateBlock.olean` 比 `InterpStep.lean` 旧（18:42 vs 18:46）——修完没重编下游；只因不在构建图里才没人发现。
  2. `HEADLINES.md:381` 还在写 `stateCountOf_eq_five` / `InterpStep.lean:196`（旧行号），且 `tools/gen_headlines.py` 的 `FILES` 名单**没有** `InterpStepFix/FixedStateBlock/InterpFull`。
  3. `CARD_S2-N86:5`、`CARD_S2-N88:5` 仍写「5 状态」。

## §C 反例：成立，且跳变 100% 是一元块的锅

- `accept=1, reject=2`，一步后 `state=3` ⇒ **不是停机态**；再走一步仍 `state=3`（规则表里没有 `(3,·)`，`getD` 给原地不动）⇒ 是**活着的中间配置**，反例不是「到终点才涨」的假象。
- 长度账：`cellsUsed` 一步 `1→1` 不动（`stay`），`layout` 长度 `3→6` 全来自 `state 0→3` 的一元 `tick` 块（`layout_length`，InterpStep:133）。
- **所以二进制版不受影响**：`layoutFixed` 长度 = `width+1+(cellsUsed+1)`（FixedStateBlock:122），与 state 无关；`InterpFull:115` 已证它对任意 cfg 至多 `+1`。
  结论：破 `+2` 是编码选择的病，不是模拟机的病 —— 这正是这张卡要的答案，而且这条现在是机检的（我重编 InterpFull 通过）。

## §D `C=5`：算术对，但 `9` 是估计不是实测，`width` 那段没有机器

- **拆 9**：读 `|left|+3`（常数 3 = mark 格 + sep 格 + 转向那一步）、搬 `|left|+3`（常数 3 = sep + mark + 写 `a'` 那一步）、移 3。
- **`|left|` 没有重复计**：读是「出去」（head→sep），搬是「回来」（sep→head），终点/起点严丝合缝
  （`probeCfg`（FixedStateBlock:224）就是读相位终点，逐字段对上 InterpStep:377-381）。一趟出、一趟回，是两趟真路，不是同一趟算两次。
- **少计/虚计三处**：
  1. **改状态在这一套 `Sym` 布局里没有机器**。`setState_local`（FixedStateBlock:99）是「列表静态改写」，`width` 是它改的格数，不是某台 TM 的步数。
     粗算：从 `sep` 走进块、边走边写要 `width` 步，停在块最左端；接着搬 `a'` 还得再穿块（`width`）+`sep` ⇒ 那段变 `|left|+width+3`。
     **`width` 出现两次**，加性项更可能是 `2·width`（`C` 不受影响：`width` 不进乘数）。
     ⚠️ 账外还有一个**未跟踪**的 `PvsNP/SetStateFrom.lean`（189 行）——真机器，步数 `2q'+2q+12`（:68，注释 :66），
     是 **Θ(k) 不是 Θ(width)**（用的另一套 `ΓH` 编码）。要用它替换 `width`，先得统一字母表，否则这项对不上。
  2. **控制态桥接没算**。`Ctrl.turn → CarryCtrl.scan a'`、`CarryCtrl.done → 移位态` 各需 ≥1 步；好在 TM 一步能「换态+原地不动」，可折进相邻步，最坏每处 +1。
  3. **移位记 3 是拍的**。`step_local`（TapeLayout:347）里 `∃ k ≤ 6` 是装饰（`k` 后面一次不用，证明里硬写 2）；真实改写是 2 格交换 / 3 格窗，步数 2–3，没机检。
- **C 能压多少**：`2|left|+width+9 = 2(cellsUsed+1)+width+5-2|right| ≤ 2(cellsUsed+1)+width+5` ⇒
  **写成 `2·(cellsUsed+1)+width+5` 严格优于 `5·(cellsUsed+1)+width`**（同样的定理，更好的常数）。
  若坚持「无加性项」的形式，则 `C` 最小值就是 **5**（退化例 `|left|=|right|=0`：`9 ≤ 2C` ⇒ `C≥4.5`），`C=1` 永远不行（`2|left|` 项）。
  若 `width` 真是两次，形式得改成 `+2·width`——`|left|` 可以等于 0，所以 `width` **吸收不进** `C`。

## 账外（我认为比定理更该修）

- 四文件不在构建图：`PvsNP.lean` 487 条 import 里没有 `TapeLayout / InterpStep / InterpStepFix / FixedStateBlock / InterpFull`（整条 InterpB* 支线也都不在）。
  `tools/gate.sh` 跑的是 `lake build PvsNP` + `Audit.lean` ⇒ **这几份账 gate 一概看不见**；oleans 只有 `InterpStep`(18:46:22)、`InterpStepFix`(18:46:46) 是新的，`FixedStateBlock` 旧 4 分钟，`InterpFull` 从无。
- `InterpStepFix` 是**孤儿文件**：没有任何文件 import 它，它的 6 条定理没有下游引用 ⇒ 删掉不影响任何东西（但它是本轮唯一让「恰好」成立的证据）。

## 装饰品（4 条 + 2 条文档级）

1. 下界五条（`scanL_state`/`scanR_state`/`turnScan_no_ready`/`interpStep_read_no_early`/`interpStep_roundtrip_no_early`）：零下游，纯护栏。
2. `layout_grow_counterexample`（InterpStep:142）留着但已标「弱」——唯一引用是注释/文档，属负资产（容易被误引成「一步反例」）。
3. §3 全体定理的 `c : MachineCode` 白带（已在 :371-374 注明）。
4. `blank/inp`、`T` 的 `c`（已注明）。
5. 文档：`HEADLINES:381` 的 `stateCountOf_eq_five`+旧行号；`CARD_S2-N86/88` 的「5 状态」。
6. `step_local` 的 `k ≤ 6`（上轮已认定装饰，本轮复核仍是）。

## 不确定 / 没机检

- `C=5` 的 **`9`** 是不是真机器能跑出的步数：**没证**，也没法证——`InterpFull` 自己承认没造复合 TM（:129-134）。我这次只证了它**能编译**。
- 改状态到底是 `width`、`2·width` 还是 `2q'+2q+12`：三者都说得通（静态改写 / 走两趟 / 账外那台真机器），取决于字母表怎么统一。
- 桥接步数 0 还是 2：取决于复合机的 δ 怎么接，两种都能设计成 0（折进相邻步），但没写。
- 全库 `lake build` 我没跑（铁规矩禁止）；`FixedStateBlock`/`InterpFull` 只做了**单文件重编**（`-o /tmp`），所以「全库仍然绿」这句我没资格说。
- 探针：`/tmp/a9..a12.lean`、`/tmp/fsb_probe.olean`、`/tmp/if_probe.olean` —— 已删；仓库内零新增 `.lean`。
