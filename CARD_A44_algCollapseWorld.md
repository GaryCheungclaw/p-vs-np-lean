# CARD A44 — 代数坍缩世界：试 `alg_collapse_world_exists`

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/AlgCollapseWorld.lean`（唯一可写文件）

## 背景（先说清这是硬卡）
`PvsNP/BarrierSummary.lean` §3 登记得很清楚：

- ①相对化：无条件成立
- ②自然证明：成立
- ③代数化：**只有条件式**——`barrier_algebrization` 需要 `∃ A, AlgCollapseWitness A ∧ OracleP A = OracleNP A`
- 缺口就是 `alg_collapse_world_exists`：现有坍缩见证落不进 `algOracleBit` 的像里，**没人证过**

第三道屏障能不能从「条件式」变「无条件」，全看这一条。

## 要做（按顺序，前一步不成不许跳）
1. **摸清像的结构**：`algOracleBit p nbits m f` 的像是什么形状？写出 `A ∈ 像 ↔ ...` 的判定引理（若库里已有，直接引用并写明定理名）
2. **试改造**：拿现有 `bgs_collapse` 的见证 `B`，看能否用「位宽填充 / 分块重编码 / 直和」把它放进像里，同时保住 `OracleP A = OracleNP A`
   - 若成功：`alg_collapse_world_exists : ∃ A, AlgCollapseWitness A ∧ OracleP A = OracleNP A`，然后**引用** `barrier_algebrization` 得到无条件的 `¬ Algebrizing sepStatement`，并单独写一条 `barrier_algebrization_unconditional`
3. **若改造失败，必须给出「为什么失败」的机器可检验形式**：例如
   - `no_padding_preserves`：任何填充都改变某一侧（给出 `#eval` 反例）
   - 或 `image_carries_bit`：`algOracleBit` 的像在某类输入上必然读出固定值，与坍缩见证需要的非平凡行为冲突
4. **弱形式（第二好的成果）**：证「**若** 坍缩见证的支撑集落在像的定义域内，**则** 可代数化排除」——把条件降到比现在更弱一层，并写清弱在哪
5. **诚实登记**：算不出就明确写「缺 X」，不许新增 `axiom`，不许把命题塞进 `Prop` 假装定理

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/AlgCollapseWorld.lean`；不改 `BarrierSummary.lean` / `AlgBarrierConditional.lean`
- 不要 `ls` 仓库；只读卡片 + 上述两文件 + `AlgOracleBit.lean` / `AlgCollapseUncond.lean` 的签名
- 只 `git add PvsNP/AlgCollapseWorld.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.AlgCollapseWorld`
- 零 sorry / admit / 新 axiom
- 编译过立刻 commit，message：`A44 代数坍缩世界: <证成或反例或弱形式>; 数字<带≠>; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤10 行）
走了哪条路（证成 / 反例 / 弱形式）｜像的判定引理叫什么｜改造用了什么手法｜**如果没证成：差的那一条用一句话说清**｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
