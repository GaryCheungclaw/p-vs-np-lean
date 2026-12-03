# CARD S2-N101 · 第八轮审计：把今晚新增的四个文件逐条机检

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
当前 HEAD：`ac963f9`

**审计对象（只看，不改）**：
- `PvsNP/StateMoveTM.lean`（459 行，commit `966a840`）
- `PvsNP/CarryTradeoff.lean`（399 行，commit `c695bb7`）
- `PvsNP/WalkTM.lean`（400 行，commit `ac963f9`）
- `PvsNP/InterpComposite.lean`（514 行，commit `0c03e55`）
- 参照用：`PvsNP/TapeLayout.lean`、`PvsNP/FixedStateBlock.lean`、`PvsNP/InterpStep.lean`

## 1. 干什么

**这是一条只读审计线。不许建 `.lean` 文件，不许改任何源码。** 探针一律放 `/tmp`，跑完删。

对上面四个文件逐个做五件事：

### ① 签名核对
把每条 `theorem` 的**实际**签名抄下来（用 `lake env lean` 跑 `#check`），与文件里 docstring/注释的说法逐字对齐。
找出「注释说的比定理强」的地方。

### ② 装饰性前提
找那些**去掉也不影响结论**的前提，或者**恒真**的前提。判定方法：在 `/tmp` 里把该前提换成 `True`（或用 `example` 直接给结论）看能不能证出来。
已知历史案例：`∃ k ≤ 6` 不约束 `w'`、`w'.length 不变` 由换序等式自动、`Ctrl.halt` 从未进入、`T` 的 `c` 参数白带、`blank/inp` 零使用。

### ③ 空前提
每条主定理的前提是否**可达**（有具体见证）。给不出见证的，标为可疑。

### ④ 数字对不对
文档里出现的具体数字（步数、状态数、行数、`|Q|` 等）逐个机检核对。
已知历史案例：「9」是估计不是实测。

### ⑤ 公理与 sorry
`#print axioms` 每条主定理，确认 ⊆ `{propext, Classical.choice, Quot.sound}`；grep 全文件确认无 `sorry`/`admit`/`native_decide`。

## 2. 特别重点（这三条最可能有坑）

1. **`CarryTradeoff` 的 `carry_tradeoff`**：它把 A/B 两栏做成定理，检查它的结论是不是真的「权衡」，还是只是把两个不相干的数字并排写在一起（伪定理）。
2. **`blind_write_needs_states`**：`hg : Function.Injective g` 这个前提是不是**必要**的？去掉它结论还成立吗？如果不成立，给一个反例。
3. **`WalkTM` 的 `rewindM_run_ge`**：下界和精确等式是不是同一个证明的不同包装（那样下界就是装饰品）。

## 3. 交付

只写一个文件：`AUDIT8_今晚四个文件.md`（仓库根目录，Markdown，不建 .lean）

结构：
1. 总表：文件 / 定理数 / 干净数 / 可疑数
2. 逐条清单：定理名 → 实际签名 → 判定（干净 / 装饰前提 / 空前提 / 假声称 / 数字不符）+ 证据
3. 「必须修」清单（如果发现问题），每条给最小修法（改注释 or 改定理陈述）
4. 「我没能判定的」清单，写清楚为什么

## 4. 硬约束

- **不许**创建任何 `.lean` 文件（包括 scratch）；探针放 `/tmp`，跑完删
- **不许**修改任何源码、不许 `git add` 源码；只 `git add AUDIT8_今晚四个文件.md`
- 验证用 `lake env lean /tmp/probe.lean` 这种形式，**不许** `lake build`、不许全库
- 看到 `materializing` / `fetching` / `checkout` 立刻停手回报
- macOS 没有 `timeout`

## 5. 汇报格式

1. 一句话结论：今晚这四个文件干净到什么程度
2. 「必须修」清单（有就贴，没有就写「零」）
3. 各文件定理数与可疑数
4. commit hash（只含 md）
