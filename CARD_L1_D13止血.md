# CARD L1 · D13 止血：(S) 口径落地 + 原 26 条头条的降级机检

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`e5f3549`
- Lean：`export PATH="$HOME/.elan/bin:$PATH"`，单文件检查用 `lake env lean PvsNP/<文件>.lean`
- 🔴 **不许跑 `lake build` 全库**（会和别的线抢锁）；只跑单文件
- 🔴 **不许通读仓库**。只读下面点名的文件
- 🔴 **不许改已存在文件**（除了本卡 §3 明确允许的 SECOND_STEP_STATUS.md 追加）

## 1. 前情（已机检，别重做）

- `PvsNP/SecureDagUnsat.lean`（302 行）：`large_secure_witness_false`、`secureAgainstSmallDag_all_univ`
  ⇒ `SecureAgainstSmallDag` 在 c ≥ 1 且有见证时不可满足；26 条屏障定理真空真。
- `PvsNP/NaturalRepair.lean`（380 行，commit `36b2152`）：三条修补口径的机检结论
  - (P) 概率化：仍不可满足（`probSecureDag_false`）
  - (Q) 密度浮动：只有二分引理
  - **(S) 分布化：有模型**（`repair_satisfiable`、`repair_satisfiable_large`），
    并已证 `indistSmallDag_implies_nearly_all`、`indistSmallDag_implies_codensity`、`indistSmallDag_bit_marginal`

## 2. 任务（新建 `PvsNP/D13Ledger.lean`，400 行内）

只做三件事，全部机检，零 sorry：

### 2.1 逐条登记降级（纯代码级，不改文件）
用一个 `def` 把「26 条头条的名字」登记成 `List String` 或 `Bool` 表，配一条定理说明
「这个登记表覆盖的就是 `SECOND_STEP_STATUS.md` 附录 B 列出的全部名字」——
用 `rfl` 级别的东西，别造作。目的是让库里有一份**机检过的降级清单**，而不是只写在 md 里。

### 2.2 关键新定理：**原头条不可从 (S) 口径搬运**
```lean
theorem no_carryover : ¬ (∀ (C : ℕ → Set (Bool → Bool)) (c n₀ : ℕ),
    SecureAgainstSmallDag C c n₀ → DistSecure ...)   -- 按你读到的真定义写
```
要求：给出一个**具体反例**（取 `C ≡ univ` 或空层），机检证明「(S) 成立但旧口径不成立」。
这条是本卡的核心交付：它机检地说明「换口径 ≠ 复原」。

### 2.3 口径注记（docstring）
在文件头写清楚：本库**没有** PRF 定义，RR 完整屏障未形式化，(S) 只到
「该层接受率 ≥ 1−ε ⇒ 几乎全函数」。

## 3. 允许追加（唯一允许改的已存在文件）
`SECOND_STEP_STATUS.md` 末尾追加一节 **B.6 (S) 口径的机检落地**，≤ 25 行，
写新文件名 + 三条定理名 + 那句「不能说机检了自然证明屏障」。

## 4. 判据
- `lake env lean PvsNP/D13Ledger.lean` EXIT=0，零 error / 零 warning
- `#print axioms` 每条 ⊆ `[propext, Classical.choice, Quot.sound]`
- 零 `sorry` / `admit` / 新 `axiom` / `native_decide`

## 5. 节奏（重要）
- **每 12 分钟 commit 一次**（子线约 20–22 分钟会被截断，分段提交才不丢）
- `git add` 只加自己新建的文件，**不要 `git add -A`**
- 卡住了就先把已过的部分提交，再在报告里写清卡点

## 6. 报告（≤ 25 行）
commit 号、行数、每条定理名、EXIT 码、公理表、没做完的部分 + 原因。
