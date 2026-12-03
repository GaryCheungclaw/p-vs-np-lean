# CARD S2-N109 · 代数化屏障的两处定义缺陷 + 一个「世界分离」最小件

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`9654a79`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

来源：远端只读分析 R1 交回的报告（本卡已把它落成可执行任务，**不要**再去远端取东西）。

必读（只读，不改）：
- `PvsNP/AlgStatement.lean`：`OracleStatement`、`Algebrizing`（:66）、`Relativizing`、`Algebrizing_not_impl_relativizing`（:82）
- `PvsNP/AlgSharp.lean`：`AlgebrizingSharp`（:92）
- `PvsNP/AlgAW.lean`：`AlgebrizingOnAlg`（:76，注释说恒真）、`AlgebrizingOnAlgAsked`（:106）、`algOracleBit_ne_top`、`algOracleBit_nil`
- `PvsNP/AlgOracleBit.lean`：`algOracleBit`、`encQuery`、`degQuery`
- `ALGEBRAIZATION.md` §「明确的缺口」

## 1. 背景（R1 的两个实测结论，你要机检复核）

**缺陷 A**：`AlgStatement.lean:66` 的 `Algebrizing` 量化了**所有** `nbits : ℕ`，漏了 `0 < nbits`。
而 `nbits = 0` 时 `encQuery p 0 m x j` 长度为 0，查询串恒 `[]`，于是 `algOracleBit p 0 m f` 是**常值函数**。
下游三处（`AlgAW:76`、`AlgAW:106`、`AlgSharp:92`）都主动加了 `hnb : 0 < nbits`，**只有最宽松的 L1 没加**。

**缺陷 B**：`Algebrizing_not_impl_relativizing`（`AlgStatement.lean:82`）注释说它是「AW 的实质内容」，
但它 3 行就可证：取 `S := fun _ => False`。
```lean
theorem algebrizing_not_impl_relativizing_trivially :
    ∃ S : OracleStatement, Algebrizing S ∧ ¬ Relativizing S :=
  ⟨fun _ => False, fun _ _ _ _ _ h => h.elim, fun h => h default⟩
```
所以它**不能**当成就登记，只能当「L1 太弱」的退化性诊断。

## 2. 任务：新建 `PvsNP/AlgWorldSeparation.lean`（80–200 行）

**只新建这一个文件，一个字都不许改旧文件**（缺陷 A 的修补方式就是「另立一个带 `0<nbits` 的新谓词」，不是改 `Algebrizing`）。

做四件事：

### ① 立新谓词
```lean
def AlgebrizingPos (S : OracleStatement) : Prop :=
  ∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool),
    0 < nbits → S A → S (algOracleBit p nbits m f)
```
并机检：`Algebrizing S → AlgebrizingPos S`（新谓词更严，方向别搞反）。

### ② 守门定理（缺陷 A 的机器可检证据）
机检 `nbits = 0` 时代数 oracle 是常值：给出定理
「`algOracleBit p 0 m f` 与 `algOracleBit p 0 m g` 逐点相等」（对任意 `f g`）。
这条是缺陷 A 的硬证据，必须真证出来，不许绕过。

### ③ 世界分离件（R1 §2.3）
```lean
theorem exists_world_separating_statement :
    ∃ S : OracleStatement,
      AlgebrizingPos S ∧ (∀ … 代数世界 …, 0 < nbits → S (algOracleBit …)) ∧ S topOracle ∧ ¬ S botOracle
```
取 `S := fun O => O ≠ topOracle`，用 `algOracleBit_ne_top` 收。
⚠️ 这条**内容刻意空洞**（它说的不是复杂度命题），交付时必须原样标注：
「形状正确、内容空洞；它钉死的是『缺的是求值机，不是缺逻辑』」。**不许**把它说成屏障。

### ④ 缺陷 B 的诊断定理
机检上面那条 `algebrizing_not_impl_relativizing_trivially`，并在文件头写一行：
「此定理平凡可证，故 `Algebrizing`（软版 L1）不能承载 AW；`AlgStatement.lean:82` 的注释登记有误」。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/AlgWorldSeparation.lean`；不改任何已存在文件（包括 `AlgStatement.lean` 的注释）
- 单独一次 commit
- 只跑 `~/.elan/bin/lake env lean PvsNP/AlgWorldSeparation.lean`
- 不许 `lake build` / 全库 / `gate.sh`（N108 正在跑全库，别撞）
- 别的线正在写 `SliceGapProbe.lean` / `NaturalMinimal.lean` / `Audit.lean`：**只 git add 你自己的文件**

## 4. 形状别信我（今天第 9 次）

R1 的代码**全部未经编译**（它那台机没有 Lean），你落地时逐条试：
`/tmp` 里先 `example` 试真假、试空前提（`nbits = 0` 边界就在这）、试是否只证到界。
R1 若把 `AlgebrizingPos` 的蕴含方向写反，你要按实际定义纠正并说明。

## 5. 汇报格式

1. commit + 行数
2. ① 的蕴含定理签名 + 方向是否正确
3. ② 的守门定理签名（`nbits = 0` 常值证据）
4. ③ 的定理签名 + 明确标注「内容空洞」
5. ④ 的平凡定理 + 诊断结论
6. lean 退出码 + 三条自检 + 卡点（含 R1 报告里被你证伪的地方）
