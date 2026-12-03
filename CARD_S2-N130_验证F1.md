# CARD S2-N130 · 验证 R2 的 F1：`SecureAgainstSmallDag` 是不是不可满足

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`bc5a1ca`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景（远端只读分析提出，**未机检**）

远端 R2 提出 F1：`SecureAgainstSmallDag C c n₀`（`NaturalSecureDag.lean:44`）对 `c ≥ 1` **不可满足**。
论据：取单变量投影 `S := {f | f i = true}`，其 DAG 规模是 1（`DagModel.lean:486 hasDag_var`），
密度恰好 `1/2`；取 `h` 满足 `h i = false`，则 `advPoint S h = 1/2`，
而要求是 `≤ (1/2)·2^{-c·m} < 1/2` ⇒ 矛盾。

**如果成立，5 条以它为前提的「屏障头条」全是空定理**（真空真）。这是必须自己证一遍的事。

## 2. 任务：新建 `PvsNP/SecureDagUnsat.lean`（200–350 行）

### ① 核心（先做这条）
```lean
theorem not_secureAgainstSmallDag_of_pos (C : Property) {c n₀ : ℕ} (hc : 0 < c) :
    ¬ SecureAgainstSmallDag C c n₀
```
思路：
- 取 `m := max n₀ 1`，则 `n₀ ≤ m` 且 `0 < m`
- 取 `i : Fin m`、`S := {f | f i = true}`
- `TestSmallDag S (2^(c*m))`：由 `hasDag_var i` 加上 `1 ≤ 2^(c*m)` 得
- 取 `h`：`h i = false`（构造 `fun _ => false` 即可）
- `advPoint S h = 1/2`（密度 1/2，生成侧 0）
- 而 `(1/2)·2^{-c*m} < 1/2` 因为 `0 < c*m` ⇒ `2^(c*m) ≥ 2` ⇒ `1/2^{c*m} ≤ 1/2`

### ② 若能证通，顺带回答
```lean
theorem secureAgainstSmallDag_iff_zero (C) (n₀) :
    SecureAgainstSmallDag C c n₀ ↔ (c = 0 ∧ …)   -- 若 c=0 那侧也证不出，就别写这条
```
**证不出就只交 ①。**

### ③ 影响面清单（只读 + 报告，不改）
`grep -rn "SecureAgainstSmallDag\|natural_barrier_secure_dag\|natural_barrier_single_dag\|SecureDag" PvsNP/*.lean`
→ 列出**所有**以它为假设的定理，逐条标：① 若不可满足 ⇒ 该定理真空。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/SecureDagUnsat.lean`；**不改任何已存在文件**（尤其不许改 `NaturalSecureDag.lean` 的定义）
- 单独一次 commit；只 `git add` 自己那个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/SecureDagUnsat.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- ⚠️ 若 `advPoint` 的定义（`NaturalBarrier.lean`？先 grep）与上面假设不同（比如带绝对值/另一个归一化），**以实际定义为准**，我的推导可能整条作废——那就照实报告「R2 的 F1 不成立，因为……」

## 4. 形状别信我（今天第 24 次）

`advPoint` 的确切定义先 `grep -n "def advPoint" -A6`。
`TestSmallDag` 的定义域是 `Fin (2^m) → Bool`（经 `decode`），`hasDag_var` 给的是 `Fin n → Bool`——**要确认能对接**。
`m = 0` 时必须排除（`Fin 0` 没有 `i`）。

## 5. 汇报格式

1. commit + 行数
2. `advPoint` 实际定义（抄一遍）
3. ① 证成了没有；没成，卡在哪一步
4. ③ 影响面：几条定理、逐个列名
5. lean 退出码
6. 一句话：R2 的 F1 成立 / 不成立
