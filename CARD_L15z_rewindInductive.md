# CARD L15z — 回扫 11 步的符号归纳（把 decide 换成一般证明）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/RewindInductive.lean`（唯一可写文件）

## 背景
到现在的诚实边界（L15x 自己写的）：

> 头位/带长上界是在 `cLap` 这条参数族的 **34 个具体点上 `decide`**，不是「回扫只走 11」的符号归纳；沿 δ 表的结构不变式本卡没做；L15q 只证了「`BandOK` ⇒ 回扫 11 步」这个计数事实。

也就是说：**「回扫正好 11 步」目前只有计数，没有沿 δ 表的结构论证**。这张卡要把它变成符号归纳。

## 要做
1. `scan_invariant`：定义回扫阶段的带面不变式（建议：`扫描相位下，头左边 11 格全是非空白，头下第 11 格是空白`），并用 `decide`/`cases` 对 δ 表的**扫描分支**逐条验证保持
2. `scan_steps_eq_11`：`BandOK c → 从回扫起点出发恰好 11 步后进入 `done` 相位`（一般证明，不是 34 点枚举）
3. `head_le_11`：回扫期间头位单调左移，且相对起点偏移 ≤ 11（由 1、2 推出）
4. `no_out_of_band`：`BandOK c → 回扫期间头不出带面`（这才是 L15x 那条「右带非空/头位 ≤ 17」的一般版）
5. 把 2、4 与 `BandSuffices.band_ok_implies_rewind11`（或实际名字）**对上**：证 `scan_steps_eq_11` 与既有计数引理一致（给一条并列定理，写清两边的数）
6. `#eval` 对照：`cLap` 上实测回扫步数与头位轨迹，打印 `true`，并证一个具体不等（如 `11 ≠ 10`）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/RewindInductive.lean`；不改 `HeadStayBound.lean` / `BandSuffices.lean` / `BandPrecondition.lean`
- 只 `git add PvsNP/RewindInductive.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.RewindInductive`
- 零 sorry / admit / 新 axiom
- 若 δ 表扫描分支太多、`decide` 无法收敛，**必须报出是哪条分支炸的**，并改用「只验证读到的格」的收窄形式——不许把不变式写弱到空成立
- 编译过立刻 commit，message：`L15z 回扫符号归纳: scan不变式+恰好11步+头不出带面; 数字11≠10; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..6 各成了没有｜δ 表哪条分支最难｜不变式的真实形式｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
