# CARD A54 — `popRd`/`popMv` 的口右移一格（A51 明确留给下游的口径账）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/SavitchPopAlignShift.lean`（**唯一可写文件**）

## 背景（A51 的诚实边界第 2 条，直接接）
A51（`PvsNP/SavitchBackPopTst.lean`，commit `0e94e24`，365 行）把 `back→popTst` 做成 **1 真 δ 步、0 新相**（距离只有 1 格，因为 `back` 头的左邻格就是栈顶格）。
但它登记了一个代价：`TM.move` 的 `left` 支必然把当前头格（进位格）推进右带 ⇒ `popTst` 口的右带 = `symOf carry :: scratch`，**比 `enc9` 的同名口多一格**（`enc10_popTst_ne_enc9`）。
A51 原话：「下游 `popRd`/`popMv` 要接着走，口得同样右移一格——**不是本卡范围**」。

## 要做
1. 在 `realTM10`（A51 定义，直接 import）之上，把 `popRd` / `popMv` 两个相位各自定义成**口右移一格**的版本（`enc11` 之类），并证：
   - `popRd` / `popMv` 的**出边**在 `realTM11` 上仍是真 δ 单步（`edge_popRd_popMv11`、`edge_popMv_back11` —— 名字按实际定义）
   - 这两相在 `realTM11` 里**除了口位置**之外的 δ 与 `realTM10` 逐字相同（`rfl` 级别，照 A51 的 `delta10_agrees_off_back` 写法）
2. **必须报「右移几格」**：`mouthShift`（具体数，应为 1）。并证 `mouthShift = 1`（`decide`）。
3. **累计账**：给出「跑满一圈后右带比 `enc9` 口径多几格」的公式和具体值：
   - 每卸一层栈多留 1 格 ⇒ 跑 `k` 圈后多的格数 = ?（给出式子，`#eval` 至少两个 `(w,k)` 实例，数字必须带 ≠）
   - 如果这个累加会**破坏 BandOK（绑带宽度上界）**，这就是一条真缺口——必须写清「在 `k` 多大时撞上」，并给出那个具体 `k` 值。
4. `#eval`：`w = 4, k = 5` 与 `w = 5, k = 13` 各跑一次，打印「口位移 / 右带长度 / 与 enc9 的差」，必须全 `true` 或数字自洽。
5. 证不动就写清断在哪，**不许出假定理**。

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- **只写 `PvsNP/SavitchPopAlignShift.lean`**；不改 `SavitchBackPopTst.lean` / `SavitchEdgeClose.lean` / `SavitchPopAlignFix.lean`
- 不要 `ls` 仓库；只读卡片 + `SavitchBackPopTst.lean`（`grep -n "^def\|^theorem"`）+ `SavitchPopAlignFix.lean` 的对齐口径
- 只 `git add PvsNP/SavitchPopAlignShift.lean`，严禁 `git add -A`
- ❌ 验证不许用 `lake env lean x.lean | head` 后报 EXIT：输出重定向到文件，只看 `grep -c "error:"` == 0
- 只跑本文件 `lake env lean` + `lake build PvsNP.SavitchPopAlignShift`
- 零 sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- 编译过立刻 commit，message：`A54 popRd/popMv 口右移: mouthShift=1 + 两出边真δ + 累计多格公式(具体k撞界); 数字<带≠>; 零sorry零axiom lake build EXIT=0`

## 报告（≤10 行）
`mouthShift` 是几｜两条出边成没成｜`rfl` 级一致有没有｜累计多格公式与两个实例数字（带 ≠）｜会不会撞 BandOK，撞在 `k = ?`｜断点（若有）｜commit｜行数｜error: 计数｜公理表
