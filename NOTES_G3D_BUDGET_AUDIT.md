# NOTES · G3d 预算审计：`S = n^D + D` 到底要怎么“上带”（只读审计，2026-11-28）

> 没改任何 `.lean`，没写证明。口径：`[M]`=机器检查过的陈述，`[R]`=读源文件陈述，`[设计]`=我的提案。

## 0. 一句话

**`S = n^D + D` 不需要、也不应该在带上“造出来”**：它是 `ComputesBoolInSpace` 的**空间上限参数**，
不是带上的对象；必须在带上的只有**步数钟的“宽度”**（二进制位数 ≤ 3(n+1)²，多项式），
而这块用现有 `padChainTM` 就够 —— `expandTM` 迭代路线能走但严格更差，唯一缺件是 `spreadTM`。
`padChainTM` 造的是**一元长度块（喂 |y|）**，不是时间预算；拿它当步数倒计时是**不忠实**的。

## 1. ① `padChainTM` 能不能造“一元预算块”，预算从哪来

- 定义 `PvsNP/PadTM.lean:27` = `logTMd d ▸ renTM ▸ powTM`。输入/出口（`Chain3.lean:105-113` `pad_run_shape`）`[M]`：
  入口 `⟨0, 1^n ++ [cH], 0, []⟩`（一元 n + 分隔符，读头块首、左空）；
  出口 `⟨6, [], 0, blkL ++ [0]⟩`，`∀h∈blkL, h≠0`，**`n^d ≤ blkL.length`**，读头在块右的空白上。
- 预算**完全一致地从输入算**，不查表：`logTMd d` 在带上算 `m = d·(⌊log₂n⌋+1)`（一元）；`renTM` 改写成
  `1^{n+1} H^{m+2}`；`powTM` 跑 `m+2` 轮倍增 ⇒ `≥ (n+1)·2^{m+2} ≥ n^d`。`d` 是机器参数（`LogQd d` 状态型），
  因 `D` 在 `∃ D k m M` 里是**常数**，合法。步数 `padBudget d n = 2^24(d+3)16^d(n+1)^{2d+4}`（`CountedPadPoly:260`）`[M]`，多项式。
- 三条要紧口径：**(a)** 给的是 `≥ n^d` 而非 `= n^d`；**(b)** 没有 `+D` 常数项 —— 要么补一个常数相（~20 行），
  要么直接用 `d = D+1`（`n≥2` 时 `n^{D+1} ≥ n^D+D`；`n=1` 走常数项，同 `SpaceMono2.pow_add_le_padLen_succ` 的分支）；**(c)** 入口要求**一元 n**，前端是 `Chain2.chain_to_prep`（位块 x → `1^{|x|} #`，已绿）。
- 结论：**能造“一元长度块”，而且是一致的**；但它的角色是长度（旧 chain 里喂 `padQueryOTM` 生成 `|y|`，`Chain4/5`），**不是时间预算**。

## 2. ② 用 `expandTM` 迭代能不能在带上做到 `n^d`，缺哪台机

- `expandTM`（`ExpandTM.lean`，已绿）输入 `segs tbl ++ hm :: rest`（a 段 `o^b z` + 终止符 `hm`），出口 `pile`，
  `nHw = Σvᵢ`（`tbl = replicate a b` 时 `= a*b`），步数 `sum+len+1`。它**只做乘法，两个操作数必须已以“段”的形式躺在带上**
  —— 这正是 `NOTES_G3B_PLAN` 记的洞：“缺把计数块 materialize 成 k 段的零件”。
- 要用它迭代出 `n^d`，每轮必须先把“当前块 L”重新铺成 `a=n` 段 ⇒ 缺一台
  **`spreadTM`（设计）**：`input`：`1^a z hw^b z`（一元 a + 当前块 b）；`output`：`segs (replicate a b) ++ hm`
  （`a(b+1)+1` 格）；步数/空间 `Θ(a·b)`，估 250–350 行。每轮写 `n·L` 格，d 轮总 `Θ(n^{d+1})`；
  而 `padChainTM` 的倍增路只要 `m = d(log₂n+1)` 轮、总 `Θ(n^d)`。**严格更差。**
- 另：`dupTM`（`DupTM.lean`，`1^a → 2a`）只管 ×2，d 次只到 `a·2^d ≠ a^d`；**头注释里“d 次再来一遍”的说法是错的**，别当规格抄。
- 结论：**不推荐走 expandTM**。真要写，唯一缺件就是上面那台 `spreadTM`（规格与阶已给），代价 300 行 + 多 2 倍幂次时间。

## 3. ③ 最小可交付路径

**核心修正（[R] 定义 + 我判断）**：`ComputesBoolInSpace M f S`（`OracleAsk:47`）里的 `S` 是 `runInSpace` 的**空间上限参数**，
证明手段是“M 全程带长 ≤ n^D+D”。`D` 在 `∃ D k m M` 里是**等空间账算完才挑**的（挑实际多项式次数 + 1，常数项吸收小 n）
⇒ `S` 是**事后选的**，不上带、不需要造。
**真正必须在带上的只有步数钟的“宽度”**：`configCount k m S = k(S+1)(m+1)^S+1`（`SpaceSim:27`），
`Interp.queryAnswer_configCount_le`（`:97`）已给 `configCount ≤ 2^{3(w+1)²}` ⇒ 钟按二进制存，**位数 `L ≤ 3(n+1)²`**。

因此这一项**不需要新机器**，全是胶水（估 150–200 行）：
1. **`clockWidthTM`（~60 行）**：`1^n #` → `1^{L}`，`L := n³+21`（已验证 `n≥1` 时 `n³+21 ≥ 3(n+1)²`）。
   `pad_run_shape (d=3)` 给 `≥ n³`，再接 21 格常数相。**这里用 padChainTM，不用 expandTM。**
2. **`tickTM`（~60 行）**：把 `incTM`（`Counter.lean`，进位不改带长，`incTM_carry`）经 `mapSym`/`padTM` 抬到 ΓH
   （`Interp.lean` §3 已有 `optBoolΓ₃` retract + `incTM_carry_Γ₃`）。妙处：`padChainTM` 出口是**全非空白块**，
   正好当“全 1”初值 ⇒ 只需二进制**减一**（借位骨架 = 进位取镜像），省掉置初值相。
3. **接线（~60 行）**：`queryAnswer_configCount_le` + `acceptsInSpace_eq_state`（`Interp:238`）拼出
   “内层停机 ⇒ 答对；钟溢出（≥2^L ≥ configCount）⇒ 按 false 收 = `acceptsInSpace` 的原口径，忠实”。
4. 大件不变：G5 的动态单步机 + `AnsMachine`（1600–1900 行）仍是唯一实体缺口。**预算项不加机器、不加阶。**

## 4. 别做（红线）

- 🔴 **别拿 `padChainTM` 的 `n^D` 块当步数倒计时**：`configCount` 是 `S` 的**指数**（`S` 可到 `n`），`n^D ≪ configCount`
  ⇒ 会早停并答 false，破坏忠实性 —— 这是 `BudgetGap.naive_padLen_bridge_fails` 的同型错误。
- 🔴 **别把 G3 的 witness 长度和 G5 的空间上限混成一块 pad**：G3 要**精确** `m = q.eval|x|`（`encInput m tab 0^m` 语义，`padChainTM` 只给 `≥`）—— 那归 `LayoutInputTM`，不归这里。
- 🔴 别为 `n^d` 新造 expand 迭代链；别把 `DupTM` 头注释当规格。
