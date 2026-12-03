# CARD L15ai — `Q24` 与 `Q18`：两台机器到底是不是一台

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/Q24VsQ18.lean`（唯一可写文件）

## 背景（L15ah 报出的硬事实）
L15ah（`PvsNP/ParamBlockMachine.lean`，commit `27ab3d2`）如实报了：

> `one_lap_w` 在 `w=4` 的界 `14`（= `2^4−2`）与 `SavitchK14` 的 `k ≤ 14` **数值一致**，但 `SavitchK14` 证在**硬连线机 `realTM24`（`Q24`，24 状态）**上，本卡在**参数化机 `realTM18b`（`Q18`，18 状态）**上——**类型 `Q24 ≠ Q18`，不是同一个 Lean 项**；只有 `w=5` 才与 `CapstoneW5` 真正同机。

这意味着论文里「一台机器两个实例」这句话**目前只对 5 位线成立**，4 位线是另一台机器。这张卡把这个缝查清。

## 要做（三条出路，任一都算成果）
### 路线 1：证明等价（最好）
- 给出 `Q24 → Q18` 的显式映射 `π`（或反向），并证：机器一步在 `π` 下交换（`π (step24 c) = step18 (π c)`）
- 得出 `sim24_18`：4 位线的每一圈结论都能搬到 18 状态机上（或反之）
- 若是「状态子集嵌入」而非全同构，**必须写清埋进了哪些状态、没埋哪些**

### 路线 2：证明不同构 / 不可压缩
- 找出 `Q24` 里真实用到、而 `Q18` 里没有对应物的状态（用 `#eval` 打印 4 位机跑圈时实际访问过的状态集合，与 `Q18` 的状态集合比对）
- 给出 `not_iso` 的机器可检验形式：某个 `Q24` 状态在 18 状态机里**没有**行为等价物（列出行为表差异）

### 路线 3：证明「对本问题够用」
- 不证同构，只证：**4 位线的收口定理与 5 位线的收口定理在数上相容**（`14 = 2^4−2`、`30 = 2^5−2` 同一条公式 `2^w − 2`），因此论文可以说「两条线的界来自同一公式」，但**不能说同一台机器**
- 这条最容易，产出是把表述彻底钉死

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/Q24VsQ18.lean`；不改 `SavitchK14` / `CapstoneW5` / `ParamBlockMachine`
- 不要 `ls` 仓库；只读卡片 + 上述三文件签名
- 只 `git add PvsNP/Q24VsQ18.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.Q24VsQ18`
- 零 sorry / admit / 新 axiom
- **不许为了让「同一台机器」成立而改动机器定义**
- 编译过立刻 commit，message：`L15ai Q24vsQ18: <路线>+映射或反例或数值相容; 数字14≠30; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
走哪条路｜状态数各自多少、实际访问多少｜论文该改口成什么（一句话）｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
