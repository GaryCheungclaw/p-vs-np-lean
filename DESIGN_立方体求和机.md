# DESIGN —— 立方体求和机（S2-N47，只设计不写 Lean）

日期：2026-12-01 12:5x　性质：侦察/判定　规矩：只读，没跑 `lake build`

## 0. 一句话结论

**造得出来，但现在不值得造。** 仓库里「计数器 / 一元加乘 / Horner 迭代 / 询问缓冲」全是现成的，
**唯一缺的是「域算术」——`ZMod p` 的加减乘从来没进过机器层**（`grep -l ZMod` 只命中 5 个
`Alg*.lean`，全是纯函数，没有一台 `TM`/`OTM` 的定义里出现过 `ZMod`）。
补这一块 ≈ 2600–4000 行，是今天 `BridgeClosed`（633 行）的 4–6 倍；而**下游没有任何定理消费它**
（`AlgP`/`AlgNP` 把 oracle 当自由函数参数，`AlgClasses.lean:37`、`:42`）。

---

## 1. 基建盘点（都带行号）

### 1.1 机器模型长什么样（决定「造机器」难不难）

- `structure TM (Q Γ)` 的转移是**函数式**：`δ : Q → Γ → Q × Γ × Dir`（`TuringMachine.lean:33-39`）。
  确定性、单带、**一步只读当前格、写当前格、移动一格**——没有寄存器、没有第二条带。
- 配置就是「状态 + 左串 + 头下格 + 右串」（`TuringMachine.lean:42`），`step` 停机即恒等（`:78`）。
- oracle 版只是加 `ask/yes/no/wr` 四个字段 + 一个查询缓冲（`Relativization.lean:24-28`、`:31`），
  单步 `ostep`（`:45`）、`orun`（`:50`）、查询树 `unfold`（`:56`，`QTree` 在 `QueryDiag.lean:27`，
  被问过的串在 `QueryDiag.lean:39` 的 `asked`）。
- **造机器的最短模板**：`incTM`（`Counter.lean:23-33`）——3 个状态、字母表 `Option Bool`、
  `inp := some`、`δ` 一串 `if`，**11 行**。所有大机器都是这个模板加相位。

### 1.2 现成的「计数器」（数到 N 停）—— 有，且不止一台

| 件 | 位置 | 干什么 |
|---|---|---|
| `incTM` | `Counter.lean:23` | 二进制位串加一，低位在头下，带子不涨（`Counter.lean:4-11` 的设计理由） |
| `countTM` | `CountFix.lean:53` | 同上细化（「在家」形状 `st1`） |
| `run_enum` / `enum_candidates` | `CountBits.lean:116`、`:131` | **第 k 个候选（k<2^m）一定走到，步数 ≤ k(2m+6)** |
| `incN_zero_overflow` | `CountBits.lean:83` | 走满 `2^m` 轮必然溢出 = 数到顶 |
| `powTM` | `PowTM.lean:31` | 用一元计数器驱动「连跑 m 轮加倍」，造出 `2^m`（步数账 `CountedPow.lean`） |
| `cntTM` | `CtrCount.lean:154` | `ΓH` 上的一元计数（数 `hw` 块） |

⇒ **「2^m 次迭代」这一层不用新写**，`run_enum` + `powTM` 已经覆盖「数满 / 造出 2^m」。

### 1.3 现成的「算术」——只有自然数，而且是一元的

| 件 | 位置 | 语义 |
|---|---|---|
| `mulU` | `MulU.lean:1096`（`mulSteps` `:1091`） | `hw^a hx hw^b ↦ hw^{a*b}`，**步数二次方** `O((a·b)²)`（`MulU.lean:31`） |
| `addU` | `AddU.lean:248`（`addSteps` `:246`） | `hw^p hx hw^q ↦ hw^{p+q}`，线性 `2(p+q)+3` |
| `dblH` | `DblH.lean:61` | `hw^n ↦ hw^{2n}` |
| 字母表 | `HeadTM3.lean:62` | `ΓH = Fin 10`，`hz/ho/hx/hy/hw/hm/hs` 都是**一元块**的记号 |

### 1.4 现成的「多项式求值 / 迭代」——一元、单变量、无取模

`mulRound`（`MulVarRound.lean:625` = `mulU` 接 `sepAdd`）→ `iterStep`（`HornerIter.lean:48`，
一拍 = 乘 + 搬 + 加 + 模板重发）→ `hornerTM`（`MulVarHornerTM.lean:68`，单机版 K 轮）
→ `hornerPolyTM`（`MulVarHornerPoly.lean:43`，每轮换系数 `c_k`）。
**这条链是 `acc := acc*n + c` 的一元 Horner**：`n` 是自然数，不是 `ZMod p` 的元素；没有取模，没有负系数。

### 1.5 现成的「问 oracle」（把带上东西变成查询串）

`emitOTM`（`EmitOTM.lean:22`）、`padQueryOTM`（`PadQueryOTM.lean:22`，回卷+逐格发位+分隔符）、
`bitsEmitOTM`（`BitsEmit.lean:23`，每格发自己的位）、`tagEmitOTM`（`TagEmit.lean:26`）、
`codeEmitOTM`（`CodeEmit.lean:31`）。⇒ 把一次 `(x,j)` 编成位串去问 `f` 的积木，齐了。

### 1.6 其它盘点项（结论：都用不上或不够用）

- `Enumeration.lean`：`OTMData` 平坦编码（`:20`）、`Fintype`/`Countable`（`:47`）、
  `OracleDecider`（`:70`）。这是**机器清单**（用于对角化），不是计数器机器。
- `AnsMachine.lean`：64 状态 OTM，但 `core/count` 两相位是**空转占位**，G1/G2 缺口写在文件头
  （`AnsMachine.lean:9-30`）——照抄它只会照抄缺口。
- `BufMon.lean`：只监视「缓冲写了几位」（`monStep` `:75`、`monRun` `:88`），是记账机，不做算术。
- `CircuitSim.lean`：电路路线在 `hasCircuit_comp`（`:163`）处是通的，但**`stepFn_hasCircuit` 未完成**
  （`:29`、§5），整层电路规模界断在那里——走电路路线得先把这块补上。

---

## 2. 设计要点（真要开工时的具体账）

1. **输入编码**：直接用 `encQuery`（`AlgOracleBit.lean:107`），长度正好 `(m+1)·nbits`
   （`:243` = `m·nbits + nbits`：前 `m` 个元素各 `nbits` 位，尾部 `nbits` 位是 `j`），LSB-first。
   机器字母表取 `Option Bool`、`inp := some`（`Counter.lean:23` 的先例），**读入不用改一行模型**。
2. **解码到哪**：位的值**不能进状态空间**——`2^nbits` 个值塞进 `Fin k` 就是 k 指数级，
   而复杂度口径要 `OTM (Fin k) (Fin m)`（`Relativization.lean:24`、`Enumeration.lean:21`）。
   所以每个坐标必须落在带上（一元块 `hw^v` 或二进制块）。仓库有「把 4 格读进状态」的先例
   （`MulVarBits.lean` 的 `readBlk`/`writeBlk`，文件头第 13-15 行），但那只够装 `Fin 10` 的字母表。
3. **2^m 次迭代**：计数器已有（`run_enum`），但 `y` 是 `m` **位**，得要么 m 个独立计数器，要么一个
   m 位计数器逐位读（`b2n` 在 `CountBits.lean:20` 一带）。这一步是接线，不是原理。
4. **`∏ i, (y i ? x i : 1 - x i)` 是死结**：每个因子是一次「二选一」+ 一次**域乘**；
   机器上一元域乘 = 乘完要「减到 `< p`」，而**仓库没有减法机、没有取模机**
   （`ls PvsNP | grep -iE "div|mod|sub"` 只有 `AddU/AskSub*`，全是 Bool 或加法）。
5. **`p` 是参数还是硬编码**：源码里是 Lean 参数 `{p : ℕ} [Fact p.Prime]`（`AlgOracleBit.lean:196`）。
   硬编码进状态 = `TM ℕ ΓH` 那种写法（`EvalPolyMachine.lean:45` 的 `constTM c`），**文件自己承认非一致**
   （`EvalPolyMachine.lean:28`：「状态数随 n 增长，不能当复杂度结论」）。**这是真正的岔路口**：
   要「一台机器对所有 p」⇒ 必须在带上做 `mod p`；要「每个 p 一台机器」⇒ 定理退化成逐例，没有复杂度内容。
6. **单带上的中间结果**：`TM.move` 只增长、**从不删格**（`EvalPolyMachine.lean:23`），
   `MulU` 出口左带多出 `a+b+1` 个空白（`MulU.lean:20-22`），`HornerIter` 每轮再留
   `hz :: hz^{a+n+1}` 前缀（`HornerIter.lean:9-12`、`:55-60`）。2^m 轮下垃圾按轮数线性长（可接受），
   但**每轮都要走一遍当前累加器长度** ⇒ 累加器宽 `O(p)` 时单轮 `O(p)`，总 `O(2^m·p²·m)`
   （二次方来自 `MulU.lean:31`）。
7. **最省力的写法并不省**：`cubeSum` 已经是「加权枚举 + 累加」的最省函数形（`AlgOracleCompute.lean:33`），
   搬到机器上并不减少一次域乘——省的是「不去构造 `extPoly`」，那本来就是函数层省掉的事。

---

## 3. 诚实评估：三条路线

### 路线 A：一元 `ΓH` 全机器（复用 `MulU`/`addU`/`mulRound` 那条链）

- **要新写**：① `mod p` 加法（比较 + 减，仓库无减法机）② `mod p` 乘法（乘 + 反复减 `p`）
  ③ 2^m 主循环 + 每点问 `f`（查询积木有，接线新写）④ 累加器与位提取（`HeadBitEval` 可借）。
- **预估行数**：**2600–3800**（`mulU` 一个一元乘就 1208 行、`mulUCnt` 1262 行、`EvalPolyTM` 1214 行是尺子）。
- **风险**：**算出来的是指数时间机器**。`(x i).val < 2^nbits`（`AlgOracleCompute.lean:54`），
  一元块长可达 `2^nbits`，乘一次 ≈ `(2^nbits)²` 步 ⇒ 输入一长就爆。
  花 3000 行换来一台「没有复杂度内容」的机器，是本卡最大的坑。

### 路线 B：二进制 `Option Bool` + 自建算术库

- **要新写**：① 二进制加法器 ② 移位加乘法器 ③ **除法/取模器**（mod p 归约，全新地基）
  ④ 主循环 + 接线 ⑤ 步数账。
- **预估行数**：**3200–4000**。
- **风险**：③ 是全新地基（仓库从没在带上做过除法），最可能拖成一个月；好处是能真说
  「`poly(2^m, m, nbits)`」——但 `2^m` 依旧指数，所以只在 `m = O(log n)` 时才有用，
  **而这句话函数层已经写好了**（`AlgOracleCompute.lean:82-87`）。

### 路线 C：不造机器，造账

- **要新写**：一条抽象引理「若域运算每次代价 `μ`，则整台机 ≤ `2^m·(m·μ + c)` 步」，
  配 N48 卡的 `askCount`（`QueryDiag.lean:39` 那套）盖住查询次数。
- **预估行数**：**60–150**（甚至 0：`cubeSum_cost` 已在 `AlgOracleCompute.lean:73`）。
- **风险**：无。代价：拿不到「可计算」这一句——而这一句现在没人用。

### 规模对比

| | 行数 | 与 `BridgeClosed`（633 行）比 |
|---|---|---|
| 路线 A | 2600–3800 | **4–6 倍** |
| 路线 B | 3200–4000 | **5–6 倍** |
| 路线 C | 60–150 | 0.1–0.2 倍 |

仓库实测：**800 行一件 ≈ 560 万 token / 25 分钟修错循环**（`NOTES_COST_LEDGER.md` §0.3）。
按这个尺子，3000 行 ≈ **2000 万 token、3–4 天**。

---

## 4. 值不值得现在做

**不值得，现在不做。**

三条硬理由：

1. **没有消费者**。`AlgP` / `AlgNP` 就是 `OracleP` / `OracleNP` 换了个 oracle 参数
   （`AlgClasses.lean:37`、`:42`），oracle 是**自由函数**；`AlgContainsP` 的机器工作全在
   *decider* 一侧，一句话「oracle 用什么都行」（`AlgContainsP.lean:22-23` 的 §3 描述）。
   造一台求和机不会让任何现有定理变强。
2. **要的复杂度信息已经有了**。真正要说的那句是「`2^m` 项 ⇒ `m = O(log n)` 时可算，大了就不可算」
   （`AlgExtFormula.lean:74` 的 `sum_terms_count`、`AlgOracleCompute.lean:73-87`）。
   机器层只会再加一句「而且它真的算得出来」，这一句不改变任何结论。
3. **代价不成比例**。缺口在**域算术**（`ZMod` 从未进机器层），而它只服务一个没被引用的定理；
   4–6 倍 `BridgeClosed` 的量、2000 万 token，直接撞 token 纪律。

### 建议的替代动作（顺序）

1. **先做 N48 查询账**（`AlgQueryBound.lean`，卡上写 ≤ 400 行）：它直接喂 `otm_congruent`
   那条链（`AlgClasses.lean:58-70` 已在用 `asked` 口径），性价比高一个量级。
2. 求和机**推迟**，等真有一条定理需要「oracle 可计算」时再启动。
3. 那时也**先走路线 C**（60–150 行拿到抽象账），只有在「必须一台真机」时再上 A/B。
4. 若一定现在动手，**只做样板**：`p = 3`、`m = 1`、`nbits = 2` 的具体小机器，
   像 `addU_run_1_1`（`AddU.lean:288`）那样用 `decide` 真跑，**≤ 200 行**验证「域乘在单带上走得通」，
   走不通就到此为止——不要在 3000 行的路上才发现第 2 节第 4 条的减法机缺口。

---

## 5. token 账（本卡）

读：5 个指定文件全文 + 约 20 个文件的头部 + 十几条 grep。**粗估 9 万 token**（上限 25 万）。
