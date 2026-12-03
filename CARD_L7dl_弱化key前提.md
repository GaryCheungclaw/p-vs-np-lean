# CARD L7dl · 弱化合流前提：从「全部 key 逃出」到「正比例 key 逃出」

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `d8cb8c8`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/UsefulnessWeak.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`d8cb8c8`，173 行）
- ✅ **`large` 字段首次被消费**：`usefulDense_from_large`（`PrFunSet ≥ δ`）
- ✅ **B.3 的反例**：`large_alone_not_useful`（`C ≡ univ` 每层 LargeAt 但无 witness），mass 与 witness 互不蕴含
- ✅ 显式关系：`usefulnessDelta_eq_two_prfEps : δ = 2ε`，`δ > ε` 严格
- ✅ **合流点**：`usefulDense_beats_prf : IsPRF F c n₀ → TestSmallDag (C m) → UsefulDense C c m → (∀k, F m k ∉ C m) → False`

## 🔴 本卡要打的：最后那个前提太强
`(∀k, F m k ∉ C m)` 要求**所有** key 都在 `C m` 外。RR 的标准形式只要**正比例**。

## 任务（120–200 行）
1. **`KeyMassOutside`**：定义「`C m` 外的 key 质量 ≥ λ」（相对 key 均匀）
2. **弱化版合流**：`IsPRF` + `TestSmallDag` + `UsefulDense` + `KeyMassOutside λ` + λ > ε ⇒ `False`
   - 关键算术：`advKey = PrKeyOutside · PrFunSet ≥ λ · δ`，要 `λ · δ > ε`
3. **给出 `λ` 与 `δ`、`ε` 的可行关系**（例如 `λ > 1/2` 时 `λδ > ε` 是否成立，算清）
4. 若 `λ·δ > ε` 推不出（因为 δ 只有 2ε），**说明需要多强的 λ**，别硬凑

### 硬要求
- **第 2 条是唯一验收**
- 算术要显式，不许写「显然 `λδ > ε`」
- 若结论是「λ 必须 = 1 才行」，**那就是原前提换了个写法**，照实说

## 判据
单文件 `lake env lean` + `lake build PvsNP.UsefulnessWeak` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
弱化版合流成没成（首句）、需要多强的 λ、还是 λ 必须等于 1、commit、行数、EXIT、公理表。
