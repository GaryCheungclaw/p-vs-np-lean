# CARD L15ak — `ReadsWithin` 从假设变成定理（或证它不成立）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/ReadsWithinTheorem.lean`（唯一可写文件）

## 背景
`PvsNP/ReadSetBound.lean`（commit `c1cb1aa`）给的结论是：`ReadsWithin`（读偏移 ≤ 10）⇒ `BandOK`。

它如实标注了：**`ReadsWithin` 是假设，不是定理**。论文 §7 Limitations 里第一条就是它。

这条假设的意思是：机器在一圈里读头只在离起点 10 格以内活动。如果这条能被证成（对 `realTM18b` / `realTM24` 具体成立），那么 `BandOK` 就不再需要外部假设，整条链变成无条件的。

## 要做（三条出路，任一都算成果）
### 路线 1：证明成立
- 定义 `offW (w k : ℕ) : ℕ` 为「跑 `lapCostW w k` 步期间，头相对起点的最大偏移」（可用 `Finset.sup` 或逐点界）
- 证 `readsWithin_w : offW w k ≤ 10`（对 `w` 在某个明确范围，例如 `11 ≤ w`、`k ≤ 30`）
- 允许用参考跑法 `decide` 建立「窗界」（L15af 已有 `ref_bound` 的先例）；若是 `decide` 级，**必须照实写 `decide`，不许包装成结构证明**
- 若只能在有限 `k` 上成立（如 `k ≤ 30`），写清 `k` 的上界怎么来的，不许说「任意 k」

### 路线 2：证明不成立（给出反例）
- 找出某个 `(w, k)` 使 `offW w k > 10`，并用 `#eval` 打印实际轨迹（第几步、偏移多少）
- 那么论文必须改口：`ReadsWithin` 得带上界条件，或换成更弱的窗口假设

### 路线 3：证明「处处成立但界更松」
- 证 `offW w k ≤ C·w` 这类一般界（不要求 10），并说明 `BandOK` 需要多宽的带面才够
- 这样能把「假设」换成「定理 + 更大的常数」

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/ReadsWithinTheorem.lean`；不改 `ReadSetBound` / 机器定义
- 不要 `ls` 仓库；只读卡片 + `ReadSetBound.lean` / `CapstoneW5.lean` 签名
- 只 `git add PvsNP/ReadsWithinTheorem.lean`
- 只跑本文件 `lake env lean` + `lake build PvsNP.ReadsWithinTheorem`
- 零 sorry / admit / 新 axiom
- **不许把 `ReadsWithin` 直接加进前提然后循环论证**（那等于什么都没做，必须报出来）
- 编译过立刻 commit，message：`L15ak ReadsWithin: <路线>+<结果>; 数字10≠<实测>; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
走哪条路｜实测最大偏移多少（带 w/k）｜是结构证明还是 decide（如实说）｜成立范围（任意 k / k≤30 / 有限档）｜论文该改什么｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
