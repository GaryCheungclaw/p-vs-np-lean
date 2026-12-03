# CARD L15t — 任意带配置 c 的写回：要么二元化，要么证死

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/BandAnyC.lean`（唯一可写文件）

## 背景
L15q 只做到了「参数化带长（18..22）」，没做到任意带配置 `c`。原因它自己说了：`R24p` 是**三元**关系（c + 两个机器状态），单给 `c` 没有模型侧，相位推进还要 δ 表符号不变式。

## 两条合法收口（二选一，不许含糊）
### 路线 A：证成二元关系
- 定义 `R24b (c : Cfg Q24 Alph) (n : ℕ) : Prop`（只看 c 与圈数，相位由 `phaseOf c` 唯一决定）
- `phase_det`：同一 `c` 不可能同时处于两个相位（用 δ 表在带面偏移 0..10 上的读取结果做判别）
- `R24b_iff_R24p`：新的二元关系与旧三元关系在 `BandOK` 下等价
- `suffices_any_c`：`BandOK c → 跑完一圈后 `R24b c 1`

### 路线 B：证明二元化不可能（也算成果）
- 找出两个带配置 `c₁ c₂`，两者带面读数完全相同、但下一相位不同
- 形式化：`¬ ∃ R : Cfg → ℕ → Prop, ∀ c, BandOK c → (R c 0 ↔ ...) ∧ 步进保持`
- 给出具体反例（用 `decide` 或 `#eval` 打印两个配置的差异位）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/BandAnyC.lean`，不改 L15q 的 `BandSuffices.lean`、不改 `BandOK` 定义
- 只 `git add PvsNP/BandAnyC.lean`，严禁 `git add -A`
- 只跑本文件的 `lake env lean` + `lake build PvsNP.BandAnyC`
- 零 sorry / admit / 新 axiom
- 编译过就立刻 commit，message：`L15t 任意c写回: <路线A或B>+等价/反例; 数字<带≠的具体数>; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
走的是 A 还是 B｜核心定理名｜等价或反例怎么给的｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表｜还剩什么没证
