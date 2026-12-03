# AUDIT_REVIEW.md — 定义语义审计（第二步漏洞修补）

- 目标：对 `AUDIT.md` 的 40 条定义/假设做**语义层**复核：名字 → 教科书标准 → 我们写法 → 是否等价 → 差在哪 → 风险。
- 方法：只读 `AUDIT.md` + 对每条定义用 `grep/sed` 读所在段落（每处 ≤ 60 行），**未编译、未跑 `lake`、未跑任何内核检查器、未通读仓库、未改任何 `.lean` / `AUDIT.md`**。
- 审计范围：从 40 条中挑出真正影响主定理语义的 **15 组（覆盖 25 个名字）**。优先级按要求放在图灵机模型、空间/时间界、`acceptsInSpace`、`PSPACE`、`OracleP`、`codeOracle2`、`PrintsExactQueryAt/PrintsExactQuery`、`ExactGapSmallD/BigD`。
- 结论先行：**没有发现会让主定理变成假命题的定义错误**；但发现 **2 条高风险口径问题**（`acceptsInSpace` 的弱/超时语义，及其消费者 `PSPACE`），以及 **4 条中风险的口径差异**（含输入的空间计数、OTM 查询缓冲、`codeOracle2` 的 oracle 身份、`PrintsExactQueryAt` 的偏宽）。主定理的证明链本身（`ExactGap*` → `PrintsExactQuery` → `OracleP`）在语义上是自洽的；问题在于“形式化口径”与“教科书口径”之间还缺一层**未形式化的桥**。

> 读法说明：下面“等价”不是“我签了字说 Lean 已证”，而是“我读了定义后判断语义是否相同”。凡拿不准的都写了“不确定，需要读完整证明”。

---

## §0 风险总表（15 组）

| # | 审计对象（AUDIT #） | 位置 | 教科书标准（一句话） | 我们的写法 | 等价？ | 差在哪 | 风险 |
|---|---|---|---|---|---|---|---|
| 1 | `Language` / `TM` / `Cfg`（#1–#3） | `TuringMachine.lean:25/33/42` | 单带确定型 TM，二进制输入，格局 = 状态 + 左带 + 头格 + 右带 | `Set (List Bool)`；`TM (Q Γ)` 六字段；`Cfg` zipper | 是 | `Q/Γ` 类型参数化，`SpaceDecider` 用 `Fin k/Fin m`；`δ` 全函数；`init` 不要求 `inp` 单射（但类量化所有机器，不损失） | 低 |
| 2 | `Cfg.space`（#4） | `SpaceSim.lean:24` | 空间 = 访问过的带格数（单带；通常工作带、输入只读不计） | `left.length + 1 + right.length` | 基本等价；口径偏“整条带” | **把输入格和头格都算进空间**；zipper 不裁剪中间空白，所以等于“最左到最右访问区间长度”。多项式因子可吸收；但 `d=0` 时预算 1 只能容纳长度 ≤1 的输入 | 中 |
| 3 | `configCount`（#5） | `SpaceSim.lean:27` | 空间 `S` 下格局数上界，用来做鸽笼/超时 | `k*(S+1)*(m+1)^S + 1` | 是（是上界） | 比真实数大：真实是 `k·Σ_{ℓ=1..S} ℓ·m^ℓ`，我们用 `(m+1)^S` 代替 `m^S` 并多 `+1`；只多跑步数，安全。上界不等式我手工验了（见 §2）；仓库没有单独命名这条引理 | 低 |
| 4 | `TM.runInSpace`（#6） | `SpaceSim.lean:30` | 每步检查空间，超界失败；停机则固定 | 递归：先判 `c.space ≤ S`，再 `halted` / `step` | 是 | 初始格局也检查；`halted` 是吸收态；语义标准 | 低 |
| 5 | `acceptsInSpace`（#7） | `SpaceSim.lean:64` | 标准：`M` 在空间 `S` 内**停机**并接受 | 跑 `configCount k m S` 步；接受则 `true`，超界/超时一律 `false` | **否（弱口径）** | 不区分“拒绝”与“永不停机”；**接受对 `S` 不单调**（更大预算可能把 `false` 变 `true`）；根因是 `S` 同时当“空间帽”和“超时尺度”。对**停机**机器则与标准一致 | **高** |
| 6 | `SpaceDecider`（#8） | `SpaceSim.lean:77` | 图灵机 + 多项式指数 | `(k, m, M, d)` | 是 | `k,m` 隐式 ≥1（否则无 `start/blank`）；`d` 同时作指数和加数；枚举用 `Classical.choose`（不在主链） | 低 |
| 7 | `PSPACE`（#11） | `SpaceSim.lean:130` | `∪_c DSPACE(n^c)`（多带、工作带、停机） | `∃s ∀x, x∈L ↔ acceptsInSpace s.M x (|x|^s.d + s.d)` | **形式上否；数学上应等价（桥未证）** | 单带、输入计入空间、弱口径超时；`d=0` 预算恒 1，只覆盖 `|x|≤1`，**不是**教科书 `SPACE(1)`；仓库自己标“弱口径”，`PSPACE ⊆ DSPACEStrict` 未证（`PSPACEHalting`）；反向 `DSPACEStrict ⊆ PSPACE` 已证 | **高**（口径解释风险） |
| 8 | `OTM` / `OCfg` / `ostep`（#12–#14） | `Relativization.lean:24/31/45` | 单带 oracle 机：工作带 + 只写查询带，进问状态取答案 | `TM` 上加 `ask/yes/no/wr`；`buf` 只追加，`answer` 清空 | 基本等价（未证模拟） | 标准查询带可重写/擦除；这里 `buf` 只能追加、每次 `answer` 清空。任何查询串可从左到右写出，工作带可当草稿，时间多项式等价；`wr` 每普通步最多发 1 bit；`buf` 不计空间（`OracleP` 只用时间，无碍） | 中 |
| 9 | `ODecidesInTime`（#15） | `Relativization.lean:109` | 在 `T(n)` 步内停机且判 `L` | 恰在 `T` 步 `halted` 且 `accept ↔ x∈L` | 是 | `halted` 是吸收态，所以“恰在 `T`”=“`T` 内”；oracle answer 算一步，标准 | 低 |
| 10 | `OracleP`（#16） | `Relativization.lean:115` | `P^A` = 多项式时间 OTM 判定的语言 | `∃k m M p, ODecidesInTime M A L (p.eval ·)` | 是 | `p : ℕ[X]`，`p.eval |x|`；允许 `p(n)<n`，但只增加可在更长时间内模拟的平凡语言，类不变；无空间限制 | 低 |
| 11 | `CodeBits.unary` / `encNats` / `codeQuery` / `codeBits`（#19–#24） | `CodeOracle.lean:48/79`；`CodeOracleRoute.lean:63`；`CodeCodec.lean:100` | 自定界（前缀码）编码；查询串 = 机器 + 输入 + 预算 | `unary n = 1^{n+1}0`；逐项拼接；`codeQuery = unary |z| ++ z ++ unary S ++ codeTail s` | 是 | `unary` 以 `0` 终止，前缀自由；`codeQuery` 是 `codeBits` 的字段重排，注入性由 `codeBits_inj` 推出；查询含机器全码（常数长） | 低 |
| 12 | `codeOracle2`（#25） | `CodeOracleRoute.lean:99` | oracle 语言：编码三元组 `(机器, 输入, 预算)` 且该机在预算内接受 | `∃s z S, w = codeQuery s z S ∧ acceptsInSpace s.M z S = true` | 是（作为 oracle 合法） | 不是“标准 PSPACE oracle”，而是**通用空间有界接受 oracle**；`codeQuery_inj` 保证唯一解码；`S < |w|`（`codeQuery_budget_lt_length`）；它量级上是 PSPACE-完全，`P^A = PSPACE` 是标准事实但仓库未形式化 | 中 |
| 13 | `PolyBoundedSteps`（#32） | `ExactPrinter.lean:63` | `T(n) ≤ C(n+1)^D` | 同 | 是 | 允许 `C=0/D=0` 的退化；对非负 `T` 等价于多项式上界 | 低 |
| 14 | `PrintsExactQueryAt` / `PrintsExactQuery`（#34–#35） | `ExactPrinter.lean:84/94` | “打印机在多项式时间内输出精确查询串” | `∃M,T poly`，在 `codeOracle2` 下 `T` 步后 `state=ask` 且 `buf = codeQuery s x (g|x|)`，另加 ask/yes/no 接口 | **充分但偏宽** | 不要求打印过程 oracle-无关、不要求空间、只查最终 `buf`；允许打印期间问 oracle（`answer` 会清 `buf`，所以最终串必须在最后一次 answer 之后写出）；桥定理只用最终状态/缓冲，故 sound；但“printer”概念比直觉弱 | 中 |
| 15 | `ExactQueryPrinter` / `ExactGapSmallD` / `ExactGapBigD`（#33/#37/#38） | `PspaceOracle.lean:212`；`CollapsePrinterExact.lean:83/87` | 对每台 `SpaceDecider` 有多项式时间 oracle 判定机，判 `{x | acc(s,x,n^d+d)}`；按 `d` 分段义务 | 定义如上；`SmallD = d∈{0,2}`，`BigD = 3≤d`，`d=1` 单列 | 是 | 分段穷尽（0,1,2,≥3）；`BigD` 已无条件证（`ExactGapBigD_uncond`），`SmallD` 由 `d0` + `D2` 证（`ExactGapSmallD_final`）；无隐藏假设；但依赖 #34 的宽口径 | 低（若 #34 签字） |

**计数**：15 组；高 2（#5、#7）；中 4（#2、#8、#12、#14）；低 9。

---

## §1 高风险 1：`acceptsInSpace` 是“限时模拟”，不是标准 `DSPACE` 判定

代码（`PvsNP/SpaceSim.lean:58-65`）：

```lean
def TM.acceptsInSpaceBound {Q Γ : Type} [DecidableEq Q]
    (M : TM Q Γ) (x : List Bool) (S tmax : ℕ) : Bool :=
  match M.runInSpace S tmax (M.init x) with
  | none => false
  | some c => decide (c.state = M.accept)

def acceptsInSpace {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ) : Bool :=
  M.acceptsInSpaceBound x S (configCount k m S)
```

教科书口径（一句话）：`M` 在空间 `S(n)` 内**对每个输入都停机**，且 `x∈L ↔ M 接受 x`；空间通常只算工作带，输入只读不计。

我们的写法与标准的差异（逐条）：

1. **超时 = 拒绝**：跑满 `configCount k m S` 步还没进 `accept`，返回 `false`；这和“机器拒绝”不可区分，也和“机器永不停机”不可区分。标准 `DSPACE` 要求两个方向都真停机（仓库自己在 `ClockStrict.lean:23-29` 把标准口径写成 `InSpaceStrictly`，并注明 `acceptsInSpace` 只是 `InSpaceWeakly`）。
2. **接受对 `S` 不单调**：对**非停机**机器，存在 `M,x` 使 `acceptsInSpace M x S = false` 而 `acceptsInSpace M x S' = true`（`S' > S`）。直观例子：机器先向右走两步（在 `S=1` 时第二步越界 → `none → false`），在 `S'=3` 时走完再回到接受态。原因是 `S` 同时决定“空间帽”和“步数帽” `configCount`，两个帽一起放大。标准空间界不会这样：若机器在空间 `S` 内停机，它也在任何 `S' ≥ S` 内以同一轨迹停机。
3. **对停机机器，弱口径与标准一致**：若 `M` 在空间 `S` 内停机，则停机时间 ≤ 该空间下的格局数 ≤ `configCount`（否则必重复格局 → 死循环，与停机矛盾），因此 `runInSpace` 一定在 `configCount` 步内到达停机格局；`acceptsInSpace` = 标准判定。这一点很关键：它保证 `DSPACEStrict ⊆ PSPACE`（仓库已证 `DSPACEStrict_subset_PSPACE`），也让主定理至少覆盖“真停机”的单带类。

**对主定理的影响**：没有发现 soundness 漏洞。主定理的打印机义务（`ExactQueryPrinter`）要求打印机判定的语言**逐字**是 `{x | acceptsInSpace s.M x (|x|^s.d+s.d)}`；打印机把**同一个** `S` 写进查询，`codeOracle2` 用**同一个** `acceptsInSpace` 回答，所以不需要单调性。问题只在“`PSPACE` 这个名字是否等于教科书 `PSPACE`”（见 §2）。

**签字意见**：不能签“等价于标准 `DSPACE`”。应签“这是刻意的弱口径；对停机机器等价；主定理的证明只依赖弱口径，且弱口径 ⊇ 严格口径”。如果要对外说“PSPACE”，必须补 §2 的桥。

---

## §2 高风险 2：`PSPACE` 的定义与教科书之间缺一层未形式化的桥

代码（`PvsNP/SpaceSim.lean:130-132`）：

```lean
def PSPACE : Set Language :=
  {L | ∃ s : SpaceDecider,
    ∀ x, x ∈ L ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true}
```

教科书口径（一句话）：`PSPACE = ∪_c DSPACE(n^c)`，其中 `DSPACE` 是多带、工作带计空间、机器处处停机的类。

### 2.1 两个方向我手推的结论

- **教科书 → 我们**（需要多带 → 单带模拟）：给定多带 `DSPACE(n^c)` 的停机机器，标准单带模拟用空间 `n + O(n^c) = O(n^c)`（输入也在带上）。选 `d` 足够大，使 `n^d + d ≥ C·n^c` 对所有 `n` 成立（常数因子和有限个短输入都能吸收；`n=0,1` 单独用有限状态处理）。模拟机仍停机，且停机时间 ≤ 格局数 ≤ `configCount`，所以 `acceptsInSpace` 判对。故 textbook ⊆ 我们的 `PSPACE`。
- **我们 → 教科书**（需要“超时计数器”）：固定一台 `s`，语言 `L = {x | acceptsInSpace s.M x (n^d+d)}`。造一台单带机器：模拟 `s.M`，同时用二进制计数器数到 `configCount(k,m,S)`；到步数或越界就拒绝。计数器需要 `log configCount ≈ S·log(m+1) = O(S)` 位，加上被模拟的 `S` 格，总共 `O(S) = O(n^d)`；它处处停机。故 `L ∈ DSPACE(O(n^d)) ⊆ 教科书 PSPACE`。

所以**数学上** `PSPACE_weak = 教科书 PSPACE`（在单带模型内；多带靠标准模拟）。但这两段都**不在 Lean 里**：仓库只证了 `DSPACEStrict ⊆ PSPACE`（`ClockStrict.lean:42-45`），反方向 `PSPACE ⊆ DSPACEStrict` 等价于 `PSPACEHalting`（`PspaceOracle.lean:118-125`），明确未证。`SpaceSim.lean` 的注释也自己写“现行弱口径”。

### 2.2 `d = 0` 的边界：不是“常数空间”

`init` 的初始格局空间 = `|x|`（非空输入）或 1（空输入）。`PSPACE` 的预算是 `|x|^0 + 0 = 1`。因此 `d=0` 的 `SpaceDecider` 只能处理 `|x| ≤ 1` 的输入；对 `|x| ≥ 2`，`runInSpace` 在初始格局就返回 `none`，`acceptsInSpace = false`。所以：

- `d=0` 这一片**不是**教科书 `SPACE(1)`（常数空间通常可以读完整输入，包含所有正则语言）；它只是“总空间 1”的极小子类。
- 但 `PSPACE` 作为并集仍然对：`d=1`（预算 `n+1`）覆盖线性空间/正则；`d ≥ c+1` 覆盖 `n^c`。`d=0` 只是义务 A 的一个分支，不影响并集。
- 如果有人在文档/论文里把 `d=0` 说成“常数空间分支”，那是**口径错误**，应改成“预算 1 的退化分支”。

### 2.3 风险判断

- 对**主定理的证明**：没有发现错。`pspace_subset_OracleP_unconditional_final` 证的是上面这个 `PSPACE`；打印机用同一预算，语义闭合。
- 对** headline 的解释**：高风险。形式化定理的字面类是“单带 + 输入计入空间 + 弱超时”的类；要说“教科书 PSPACE ⊆ P^codeOracle2”，需要补多带→单带模拟 + 弱=严格（或至少 `DSPACEStrict` 覆盖）。这两步都是标准定理，但当前 artifact 里没有。
- **建议的降险写法**：主定理同时陈述为 `DSPACEStrict ⊆ OracleP codeOracle2`（由 `DSPACEStrict_subset_PSPACE` + 主定理立即得到）。这个推论的字面类更接近教科书（单带、停机、`n^d+d`），只差多带模拟；比直接说“PSPACE”更不容易被审稿人抓口径。

---

## §3 中风险 1：`Cfg.space` 把输入/头格都算进空间

代码（`PvsNP/SpaceSim.lean:24`）：

```lean
def Cfg.space {Q Γ : Type} (c : Cfg Q Γ) : ℕ :=
  c.left.length + 1 + c.right.length
```

标准（单带）：空间 = 访问过的带格数，等价于“最右访问位置 − 最左访问位置 + 1”。我们的 zipper 在 `move` 里越界时插入空白、且不裁剪中间空白，所以 `Cfg.space` 正是这个“访问区间长度”。**在单带模型内，这与标准空间计数等价**（都把空白格算作访问过的格子）。

差异在于：教科书 `DSPACE` 常用“工作带”，输入只读、不计入 `S`；我们只有一条带，输入在带上，`S` 包含输入。后果：

- 对多项式类：差一个 `+n`，可被 `d → d+1` 吸收；不影响 `PSPACE`。
- 对小预算：`S=1` 时连长度 2 的输入都放不下（见 §2.2）；所以不能把 `d=0` 当常数空间。
- 对 `OracleP`：没有空间限制，完全无碍。

**签字意见**：中风险；单带模型内可接受，但文档必须写明“空间含输入和头格；`d=0` 不是 `SPACE(1)`”。

---

## §4 中风险 2：`OTM` 的查询缓冲是“只追加、answer 清空”，标准是“可重写查询带”

代码（`PvsNP/Relativization.lean:24-47`）：

```lean
structure OTM (Q Γ : Type) extends TM Q Γ where
  ask : Q
  yes : Q
  no : Q
  wr : Q → Γ → Option Bool

def plain (c : OCfg Q Γ) : OCfg Q Γ :=
  ⟨M.toTM.step c.cfg, c.buf ++ (M.wr c.cfg.state c.cfg.head).toList⟩

def ostep (O : List Bool → Bool) (c : OCfg Q Γ) : OCfg Q Γ :=
  if M.toTM.halted c.cfg then c
  else if c.cfg.state = M.ask then M.answer c (O c.buf)
  else M.plain c
```

标准 OTM：一条工作带 + 一条只写查询带；机器把查询串写在查询带上，进问状态，oracle 读整条查询带作答，之后可以擦除/重写查询带。我们的模型：`buf` 是独立 bit 流，**只能追加**（每普通步最多 1 bit，由 `wr(state, head)` 决定），`answer` 时清空；不能回退/改写 `buf`。

等价性论证（语义层）：

- 任何查询串都可以从左到右逐位写出：让机器在带上走到一个标记格，用状态编码“下一位是 0/1”，`wr` 输出该位，再走到下一格。工作带可以当草稿；标准机器若把查询带当草稿用，我们改在工作带上做，时间多项式等价。
- `answer` 清空 `buf` 正好对应“每次查询后查询带可重用”；标准机器也可以选择不擦除而重写，我们强制清空，反而更简单。
- 限制：`buf` 不计入 `Cfg.space`（`OCfg` 没有 space 函数）；但 `OracleP` 只限制时间，不限制空间，所以不影响主定理。若将来做空间受限的 oracle 机，这是一处必须补的口径。

**签字意见**：中风险；对多项式时间 `OracleP` 等价性可信，但没有形式化模拟。若要求严格签字，应补一条“标准 OTM → 本模型”的多项式时间模拟定理，或至少在文档里声明这是“只写一次查询带”的受限模型。

---

## §5 中风险 3：`codeOracle2` 是一个合法的通用 oracle，但不是“标准 PSPACE oracle”

代码（`PvsNP/CodeOracleRoute.lean:99-102`）：

```lean
noncomputable def codeOracle2 (w : List Bool) : Bool :=
  @decide (∃ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      w = codeQuery s z S ∧ acceptsInSpace s.M z S = true) (Classical.propDecidable _)
```

语义：`w` 解码成 `(机器 s, 输入 z, 预算 S)`，且 `s` 在预算 `S` 内接受 `z`。`codeQuery_inj`（`:81`）保证唯一解码；`codeQuery_budget_lt_length`（`:75`）保证 `S < |w|`。

评价：

- 作为 oracle 合法：任意 `List Bool → Bool` 都是 oracle；`codeOracle2_iff` / `codeOracle2_codeQuery` 给出点值语义。
- 它不是“标准的 PSPACE 完全语言”（如 TQBF），而是一个**通用空间有界接受语言**；量级上它是 PSPACE-完全的（判 `w` 只需 `poly(|w|)` 空间，且能编码任意 PSPACE 计算），所以 `P^codeOracle2 = PSPACE` 是标准事实。主定理不需要这个事实：它直接构造打印机，属于“显式归约”。
- 一个容易被忽略的点：`codeOracle2` 回答的是**查询里写的 `S`**，不是 `s.d`；打印机必须写 `S = |x|^s.d + s.d`。`PrintsExactQuery` 的定义正是这个预算，所以闭合。
- `codeOracle2` 是 `noncomputable def`（`Classical.propDecidable`），但它定义的集合是确定的；oracle 不需要可计算。风险不在“不可计算”，而在“它是否是你想宣称的那个 oracle”。**签字意见**：中风险；作为“存在一个 oracle 使 PSPACE ⊆ P^A”的见证，合法；不要把它误写成“标准 PSPACE oracle”。

---

## §6 中风险 4：`PrintsExactQueryAt` 是充分条件，但比直觉的“打印机”宽

代码（`PvsNP/ExactPrinter.lean:84-92`）：

```lean
def PrintsExactQueryAt (s : SpaceDecider) (g : ℕ → ℕ) : Prop :=
  ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (T : ℕ → ℕ),
    PolyBoundedSteps T ∧ M.ask ≠ M.accept ∧ M.ask ≠ M.reject ∧
      M.yes = M.accept ∧ M.no = M.reject ∧ M.accept ≠ M.reject ∧
      ∀ x : List Bool,
        (M.orun codeOracle2 (T x.length) (M.oinit x)).cfg.state = M.ask ∧
        (M.orun codeOracle2 (T x.length) (M.oinit x)).buf =
          codeQuery s x (g x.length)
```

标准直觉：打印机在多项式时间内**不依赖 oracle** 地写出查询串，然后问一次。我们的定义：

- 只要求**在 `codeOracle2` 下**跑 `T` 步后 `state=ask`、`buf=codeQuery`；不要求这 `T` 步里不问 oracle。
- 不要求空间（只要求时间多项式）；对“打印机”通常也不要求空间，OK。
- 允许打印机在写最终查询之前问 oracle；由于 `answer` 会清空 `buf`，最终查询必须在**最后一次 answer 之后**整段写出，所以不能用“边问边拼”来伪造最终串——这一点让定义没有明显的 soundness 漏洞。
- 桥定理 `exactQueryPrinterAt_of_prints`（`ExactPrinter.lean:107` 起）只用“最终状态 + 最终 buf”，所以即使打印机中途问过 oracle，桥仍然 sound：第 `T+1` 步回答最终查询，`yes=accept/no=reject`，一步落停。

**签字意见**：中风险；定义**足够**推出主定理，但比“oracle-无关打印机”弱。若想加强，可加一条 `∀ i < T, state ≠ ask`（打印期间不问），或要求 `buf` 的逐步轨迹与 oracle 无关；现有 `ExactGap*` 的构造大概率满足更强版本（它们本来就是机械打印），但需要检查/补证。至少应在文档里写清：“这是带 oracle 辅助的打印机；桥只用最终缓冲”。

---

## §7 低风险条目：一句话理由

1. **`Language` / `TM` / `Cfg`**：单带确定型 TM 的标准 zipper 表示；`δ` 全函数、`halted` 吸收、`init` 头在首符号。`Q/Γ` 类型参数化不改变“有限机器”类（`SpaceDecider` 用 `Fin`）。
2. **`configCount`**：是上界。手工证明：真实格局数 `k·Σ_{ℓ=1}^S ℓ·m^ℓ`；对 `1≤ℓ≤S-1` 有 `ℓ ≤ S ≤ C(S,ℓ)`，对 `ℓ=S` 有 `S ≤ (S+1)C(S,S)`，故 `Σ ℓ m^ℓ ≤ (S+1)Σ C(S,ℓ)m^ℓ = (S+1)(m+1)^S`。所以 `configCount` 合法；`+1` 只多跑一步。**建议补一条 `configCount_ge` 引理**（证明很短），但风险低。
3. **`runInSpace`**：标准“每步查空间、超界/超时返回 none、停机固定”。初始格局也查，正确。
4. **`ODecidesInTime`**：`halted` 吸收 ⇒ “恰在 `T` 步停” = “`T` 步内停”；oracle answer 一步，标准。
5. **`OracleP`**：`p : ℕ[X]` 的 `p.eval |x|` 是标准多项式时间界；允许 `p(n)<n` 不扩大类（可加长到 `n+1+p(n)` 再模拟）。
6. **`CodeBits.unary` / `encNats` / `codeQuery` / `codeBits`**：`unary n = 1^{n+1}0` 前缀自由；`encNats` 是逐项拼接，唯一可解码；`codeQuery` 是 `codeBits` 的字段重排，`codeBits_inj` 给出注入性。查询含机器全码（常数长），不影响多项式性。
7. **`PolyBoundedSteps`**：`∃C D, T(n) ≤ C(n+1)^D` 就是多项式上界的标准写法；`C=0,D=0` 只覆盖 `T=0`，无碍。
8. **`ExactQueryPrinter` / `ExactGapSmallD` / `ExactGapBigD`**：`ExactQueryPrinter` 的语言逐字是 `{x | acceptsInSpace s.M x (n^d+d)}`；`SmallD/BigD` 的分段 `d=0,2` / `d≥3` 加上 `d=1` 穷尽 `ℕ`；`ExactGapBigD_uncond` 与 `ExactGapSmallD_final` 已给出，无隐藏假设。风险低（前提是 §6 的宽口径被接受）。

---

## §8 拿不准 / 需要读完整证明的地方（诚实清单）

1. **`PSPACE = 教科书 PSPACE`**：我只给了双向语义论证（§2.1），**没有**在 Lean 里读/验多带→单带模拟、计数器机器的完整构造。签字前需要读 `SpaceSim.lean`、`ClockStrict.lean`、`SpaceAccount.lean` 的相关证明，或补一份 `SEMANTIC_BRIDGE.md`。
2. **`OTM` 缓冲 ≡ 标准查询带**：我只做了“工作带当草稿”的语义论证，**没有**读 `orun`/`unfold` 的完整证明，也没有形式化模拟。若要把 `OracleP` 的结论搬回标准 OTM，需要补这条。
3. **`codeOracle2` 的 PSPACE-完全性 / `P^A = PSPACE`**：这是标准事实，但仓库没有形式化；主定理不依赖它（直接构造打印机），但 headline 解释依赖它。
4. **`PrintsExactQueryAt` 的宽口径是否“够用且不虚”**：桥定理我只读了定义和证明骨架（`ExactPrinter.lean:107-170` 未逐行读完）；需要确认 `orun` 在第 `T+1` 步确实进入 `yes/no` 并停，以及 `PolyBoundedSteps` 到 `p.eval` 的算术没有边界漏洞（`T=0`、`n=0`）。
5. **`configCount` 的 `k=0` / `m=0` 边界**：`SpaceDecider` 要求 `start : Fin k`、`blank : Fin m`，所以 `k,m ≥ 1` 隐含成立；我没有单独读 `Fin 0` 的空类型证明，但结构上不可能有 `k=0` 的 `SpaceDecider`。若 `TM` 被单独用于 `k=0`，`configCount` 的语义会退化；不在主链。
6. **`d=0` 分支的 `|x|≤1` 结论**：由 `init` 的 `space=|x|` 和预算 1 直接推出；我没有读 `ExactGapSmallD_d0` 的完整构造，但定义层结论确定。

---

## §9 建议下一步（按性价比排序）

1. **补口径桥（最高优先）**：写 `SEMANTIC_BRIDGE.md`，至少把 §2.1 两个方向写成可检查的引理/证明草图；或者在 Lean 里把主定理同时陈述为 `DSPACEStrict ⊆ OracleP codeOracle2`（由 `DSPACEStrict_subset_PSPACE` + 主定理立即得到），并在标题里注明“弱 PSPACE”。这一步不改变任何 `.lean` 证明，只是把“我们证了什么”说准。
2. **补 `configCount_ge`**：用 §7 的二项式证明（`ℓ ≤ (S+1)C(S,ℓ)`）形式化一条 `configCount_ge : k * (Σ_{ℓ=1}^S ℓ*m^ℓ) ≤ configCount k m S`，把“超时帽足够”从“使用处隐含”变成“独立引理”。
3. **补 `acceptsInSpace` 的两条语义引理**：
   - `acceptsInSpace_mono_of_halts`：若 `M` 在 `S` 内停机，则 `S' ≥ S` 时 `acceptsInSpace M x S' = acceptsInSpace M x S`。
   - `acceptsInSpace_not_mono`：给出 §1 的反例（非停机机器，`S=1` false、`S=3` true），把“弱口径”的边界写死，防止后人误用。
4. **决定 `PrintsExactQueryAt` 是否加强**：若要更接近“打印机”的直觉，加 `∀ i < T, state ≠ ask`；现有 `ExactGap*` 构造大概率满足，但需要逐条检查/补证。若不加强，就在文档里明确“允许 oracle 辅助，桥只用最终缓冲”。
5. **`d=0` 文档修正**：把“常数空间”改成“预算 1 的退化分支（仅 `|x|≤1`）”；避免审稿人把 `d=0` 当成 `SPACE(1)`。
6. **可选**：为 `codeOracle2` 写一条“PSPACE-完全”的说明（不必形式化），把 `P^codeOracle2 = PSPACE` 的标准论证与主定理的显式构造对齐；这能让 headline 的“为什么可能”更好讲。

---

_本文件只新增 `AUDIT_REVIEW.md`；未改 `AUDIT.md`、未改任何 `.lean`、未编译、未跑 `lake`、未跑内核检查器。所有“等价/不等价”判断均基于所读定义段落；拿不准处已在 §8 列出。_
