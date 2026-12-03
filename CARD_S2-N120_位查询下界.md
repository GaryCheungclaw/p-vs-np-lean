# CARD S2-N120 · 代数 oracle 的位查询下界核心（AW 缺口的第二块）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`96cfbc9`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景

`ALGEBRAIZATION.md` 缺口 ② 是「代数查询复杂度的下界 —— 全球无 Lean 版」。
整条做不了，但它的**核心一句话**是可证的：

> 若两个函数 `f ≠ g` 在某点 `y` 不同，而机器对两者的输出不同，
> 则它**必须**问到能解出 `y` 的那个查询串。

这就是「不查就问不出来」，是 AW 下界的唯一实质。本卡只做这一块。

必读（只读，不改）：
- `PvsNP/AlgOracleBit.lean`：`algOracleBit`、`encQuery`、`decQuery`、`encQuery_bit_cost`
- `PvsNP/AlgOracleCompute.lean`：`algOracleBit_eq_cubeSum`
- `PvsNP/OracleMono.lean`：`otm_congruent`
- `PvsNP/AlgClasses.lean`：`algOracle_congruent`
- `PvsNP/AlgQueryBound.lean`：`askCount_unfold_le`、`distinct_queries_le`

## 2. 任务：新建 `PvsNP/AlgQueryLower.lean`（300–500 行）

### ① 集合层面的核心（先证这条，最稳）
```lean
theorem agree_on_queries_forces_same {
    (M) (t : ℕ) (f g : (Fin m → Bool) → Bool) (x)
    (hagree : ∀ q ∈ queriesOf M t x, algOracleBit p nbits m f q = algOracleBit p nbits m g q) :
    run M t x (oracle := f) = run M t x (oracle := g)
}
```
（签名按实际能证通写；`queriesOf` 若库里没有，用 `OracleMono`/`AlgClasses` 里现成的「会问到的点」概念，别新造。）

### ② 差异点必被问到（核心定理）
```lean
theorem differs_at_iff_queried
    (hfg : f y ≠ g y) (hout : 输出不同) :
    ∃ q ∈ queriesOf M t x, decQuery p nbits m q = some (y, _)
```
也就是：`y` 的某个编码坐标必然出现在查询路径上。

### ③ 计数式推论（把下界说成数字）
```lean
theorem queries_at_least_log …
    -- 若机器能区分「任意改动一点的 f」，则查询串数 ≥ m（或 2^m / nbits 之类，按实际能证的写）
```
这是**最弱但有内容**的形式：一次查询只覆盖一个坐标，改动点在 `2^m` 个里挑，想全区分就得问够。
⚠️ 如果这条只能证出平凡界（比如 `≥ 1`），**照实降级**并在注释里写明「这是平凡界，不是 AW 的下界」。

### ④ 诚实登记
文件头必须写：
- 本文件**不是** AW 的查询下界（那需要 `2^m` 级别的一般下界与代数化语义）
- 只交了「差异点必被问到」这一条核心
- 因此**不能**用它声称 `¬ Algebrizing (P ≠ NP)`

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/AlgQueryLower.lean`；不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件（N116/N117/N119 在写/核别的文件）
- 只跑 `~/.elan/bin/lake env lean PvsNP/AlgQueryLower.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- 引理名一律 `#check` 现查；`decQuery`/`encQuery` 是部分函数，`Option` 的坑要小心

## 4. 形状别信我（今天第 16 次）

`decQuery` 可能是 `Option`、可能对非编码串返回 `none`——先看清楚。
边界：`t = 0`（不问就什么都不知道）、`m = 0`（单点）、`nbits = 0`（退化，N109 已证是常值 ⇒ 这条下界在 `nbits = 0` 处**必然是假的**，你要么加 `0 < nbits`，要么证它退化）。

## 5. 汇报格式

1. commit + 行数
2. ①②③ 三条实际签名
3. ③ 的下界是**非平凡**还是平凡界（照实说）
4. `nbits = 0` 你怎么处理的
5. lean 退出码 + 边界自检
6. 一句话：离 AW 的真下界还差什么
