# CARD L3f · 给 `SliceNTM` 立界限（防以后被误用）

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：先 `git log --oneline -3`（应在 `44d995d` 之后）
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件
- 新文件：`PvsNP/SliceNTMLimit.lean`（只 import `PvsNP.SliceNTM`）

## 1. 前情（**这是本次任务的原因，先读懂**）

`PvsNP/SliceNTM.lean` 里 `SliceNTM.NAccepts S x t` 的定义**就是猜测机接受**
（`(guessTM (q.eval n)).NAccepts x t`），它**完全不看 `dAccepts`，也不看 x 的内容**。
而 `link` 是结构字段（未证前提），承担了全部语义。

⇒ 这条线如果没人钉住，以后会被误当成「切片语言已有机实现」。

## 2. 任务（新文件，150–300 行，全部机检）

### 2.1 输入无关性（核心）
```lean
theorem guess_accepts_indep_of_content (x x' : List Bool) (h : x.length = x'.length) (t : ℕ) :
    (guessTM N).NAccepts x t ↔ (guessTM N).NAccepts x' t
```
只允许依赖长度。再给一条推论：存在 x、x' 同长但切片语言真假不同时，`SliceNTM` 判定不了
（把「dAccepts 在某个猜测词上真、另一个上假」写成前提，别假装证明它）。

### 2.2 `link` 的强度
```lean
theorem link_implies_nonempty (S : SliceNTM q n) :
    (∀ x, S.NAccepts x (q.eval n + 1)) → ∀ x, ∃ y, y.length = q.eval n ∧ S.dAccepts y
theorem link_inconsistent_of_empty (S : SliceNTM q n) (h : ∀ y, y.length = q.eval n → ¬ S.dAccepts y) :
    ¬ S.link
```
第二条要机检：`link` 不是免费的，`dAccepts` 在该长度上为空时 `SliceNTM` 根本装不出来。

### 2.3 文件头的界限声明（docstring，≤ 10 行）
写清：`SliceNTM` 不是切片语言的判定机；它只是「猜测阶段 + 语义挂钩」的壳；
真判定机缺的是 OTM→TM 的确定性模拟（Savitch 栈机器）。

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning；零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 10 分钟 commit；只 add 自己的新文件
- 20 分钟内收不掉就先提交已过部分并报告

## 5. 报告（≤ 20 行）
commit、行数、定理名、EXIT、公理表、有没有发现比卡里更强的结论。
