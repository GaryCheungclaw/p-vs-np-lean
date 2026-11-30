# L62b · 退化格 `hzero`（`q.eval |x| = 0`）

日期：2026-11-30 · 文件：`PvsNP/SliceFamilyZero.lean`（339 行，零 sorry）· commit 见 git log `feat(L62)`

## 0. 一句话结论

**`hzero` 不是「待证缺口」，是「对 `W` 的先决条件」**：

```
hzero 的语言半  ⟺  ¬ RejB B []  ⟺  [] ∉ W
```

（第二、三个 `⟺` 之间用 `hbr` 取 `m = 0, y = []`；`hbr` 已把 `W` 钉成 `{y | RejB B y}`，
因为每个 `y` 都有 `y.length = y.length`。）

所以「填 `hzero`」= 把语言半换成 `[] ∉ W`；机器半（零预算链不接受）留成显式残余 `hchain0`。
本文件已把**语言半证到底**，并把装配定理 `sliceFamilyCorrect_all_pigeon_zero` 交出来。

## 1. `m = 0` 时链到底长什么样（判据）

* **带形**：`ctContent l m = replicate m true ++ [false] ++ tabOf l ++ replicate m false`
  ⇒ `ctContent l 0 = [false] ++ tabOf l`，即 **入口没有任何 `1`**（零个 `1`，任务书说的
  「`[0] ++ tab`」）。`entryTape` 内容 = `up (ctContent l m)`。
* **剥段**（`stripTM T`，状态 `2` 是计数相）：
  `strip_delta_count`：`q = 2` 且符号 `= some true` → 留 `2`；否则 → `fidx T 5`。
  `m = 0` 时入口头是 `some false`（那条唯一的 `0`）⇒ **一步进状态 `5`，跳过整个计数相**
  （`strip_step_false` 就是这个事实）。从此走段相：`strip_delta_seg`/`last` 对
  「非 `true`」都推进，`T = l.length` 段之后进剥段接受态（`fidx T 0`），剥掉的是 `tab`。
* **枚举相**（`closeTM B = padBlankTM ▸ loopTM B`）：唯一候选是 `[]`（`replicate 0 false = []`），
  `loopTM` 对 `[]` 跑 `B` —— **接受 ⟺ `B` 干净拒绝 `[]`**，即 `RejB B []`。
* **推测（未证）**：所以机器半大概率**也**只等价于 `¬ RejB B []`（与语言半同一个条件），
  而不是「零预算 ⇒ 链必然拒绝」（后者在 `B` 拒绝空串时为假）。

## 2. 交付（全部零 sorry，公理只有 `propext / Classical.choice / Quot.sound`）

| 名字 | 内容 |
|---|---|
| `mem_sliceOf_eval_zero` | `q.eval |x| = 0 ⇒ (x ∈ sliceOf W q ↔ [] ∈ W)`（**无条件**）|
| `sliceOf_eval_zero_dichotomy` | 零预算切片与 `x` 无关（`univ` 或 `∅`）|
| `not_mem_sliceOf_of_nil_not_mem` | `[] ∉ W` ⇒ 零预算格不在切片 |
| `rejB_nil_iff` | `hbr` 取 `m=0`：`RejB B [] ↔ [] ∈ W` |
| **`evalZero_lang_iff`** | 语言半 **⟺ `¬ RejB B []`**（双向，只需 `hbr` 那一条）|
| `hzero_fst_imp_not_rejB_nil` / `hzero_fst_of_not_rejB_nil` | 两个单向形式（后者就是填槽用的）|
| `hzero_fst_forces_nil_not_mem` | 语言半 ⇒ `[] ∉ W`（不需要 `hbr`，取 `q = 0, x = []`）|
| **`hzero_shape`** | `hzero ⟺ ⟨¬ RejB B [], 机器半⟩`（把机器半抽成 `P`，纯逻辑）|
| `rejAllTM`（§4）| 3 态「一步落拒绝」具体机器；`rejAllTM_meets_hypotheses` 一次交齐 `hblank/hne/hsA/hsR/hbr(W=univ)/hclean(∀m,b=1)/RejB B []` |
| `rejAllTM_clean` | `CleanHaltsPTB rejAllTM m 1 1` 对**所有** `m` 成立（一步、带子逐字回） |
| `hzero_language_half_fails` | `W = univ` 时语言半恒假（`q=0, x=[]` 即反例）|
| **`sliceFamilyCorrect_all_pigeon_zero`** | `hzero` 槽 = `hnil : [] ∉ W` + `hchain0`（机器半，诚实残余）|

`rejAllTM` 的意义：**「机器侧前提会排除 `RejB B []`」是假的**。这台机同时满足
`hblank / hne / hsA / hsR / hclean` 且 `RejB rejAllTM []` 为真；配上 `W = univ`，
`hbr` 也成立。所以 `hzero` 恒真不了，只能当前提（或改 `sliceOf`）。

## 3. 还差什么（诚实清单）

1. **机器半 `hchain0`**：零预算链不接受。仓库里机器层定理**全部**以 `1 ≤ m` 为前提
   （`chainTM_init_eq`、`stripClose_decides`、`revInv_allPT_gen`、`strip_exit_space`、
   `chainTM_space_le`…），`m = 0` 一条都没有。要证得新写：
   * `strip_segs_run` 的 `m = 0` 变体：入口 `some false`（跳过计数相）+ tab 之后**只有空白**
     （现版本要求 tab 后面跟 `c :: cs`，`m=0` 时 tab 后没内容，这是硬卡点）；
   * `loopTM` 在 `replicate 0 false` 上的轨迹账（`loop_walkPT` 本身不吃 `hm`，算好消息）；
   * 两段拼起来 ⇒ 零预算接受 ⟺ `RejB B []`（推测）。
   估计 200–400 行新机器层，属于独立任务。
2. **另一条修复路线**（更便宜，供 Gary 拍板）：把 `sliceOf` 的定义改成
   「`∃ y, y.length = q.eval |x| ∧ y ∈ W`」以外加 **`1 ≤ q.eval |x|` 的守卫**，
   或把 `hzero` 换成 `[] ∉ W` 直接进前提清单。本文件已把 `[] ∉ W` 那一半证到底，
   换前提是零成本的。
3. `hspace`（D 那条线）不在本文件范围。

## 4. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyZero.lean; echo EXIT=$?
warning: mathlib: repository has local changes:
  /Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/.lake/packages/mathlib
EXIT=0
'PvsNP.SliceFamilyZero.mem_sliceOf_eval_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZero.evalZero_lang_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZero.hzero_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZero.hzero_fst_forces_nil_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZero.hzero_language_half_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZero.rejAllTM_meets_hypotheses' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyZero.hzero_not_derivable' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZero.sliceFamilyCorrect_all_pigeon_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（`mathlib: repository has local changes` 是环境既有状态，与本次改动无关；本文件未改任何已存在 `.lean`。）

## 5. 给主线的接口

* 想直接用：`sliceFamilyCorrect_all_pigeon_zero`（前提 = 原定理 − `hzero` + `hnil` + `hchain0`）。
* 只想要语言半：`hzero_fst_of_not_rejB_nil B hbr h` 一行填 `hzero` 的前一半。
* 想审计「`hzero` 是不是必需的」：`hzero_not_derivable` + `rejAllTM_meets_hypotheses`。
