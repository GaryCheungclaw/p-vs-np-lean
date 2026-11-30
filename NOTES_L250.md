# L250 · 两趟栈机 · 第一趟：`mvFrontTM`（把符号逐个「搬上」左栈，1 格延迟线流水）

新文件：`PvsNP/MvFrontPass1.lean`（不改任何已存在 `.lean`）。零 `sorry` / 零 `admit`。
Gate：`lake env lean PvsNP/MvFrontPass1.lean` → **EXIT=0**。仅 import `PvsNP.TuringMachine`。

## §1 约定（物理顺序口径，写死）

* `Cfg.left` 是 **nearest-cell-first**（`TuringMachine.lean` 原注释），故整带物理从左到右
  = `left.reverse ++ [head] ++ right`。
* 本卡「搬上左栈」= 每次读头符号 `g`：把延迟线里的 `a` **写进读头格**（于是 `a` 进入 `left`），
  **左移一格**，延迟线吞下 `g`。即 `ins1TM`（L234）那台 1 格延迟线的**镜像**（`ins1TM` 写 `a` 右移；
  本机写 `a` 左移）。
* 一趟精确步数 = **读(1) + 左走(`|L|`) + 写(1) = `|L| + 2`**（`pass1Cost |L| = |L|+2`）。
  无「回位」：第一趟出口就停在最左空白，直接是第二趟入口（见 §4）。
* 出口左栈列表 = `([a] ++ (g :: L)).reverse ++ L₀`，**左栈列表的逆序逐字 = 原串物理正序**；
  即约定「第一趟后左栈的逆序 = 原串正序」**成立**（见 §3 的 `run` 闭式实际形态）。

## §2 交付

| # | 名字 | 内容 |
|---|---|---|
| 1 | `MvPh` / `MvSt` / `mvFrontTM` | 状态 `⟨a, ph⟩`（1 格延迟线 + 相位 `run`/`done`）；`run` 相：`a=⊥ ∧ g=⊥` 则 `done`，否则写 `a`、左移、延迟线←`g` |
| 2 | `mvFront_blank` | `.blank = blank`（`rfl`，`Station.blank_none` 类字段用） |
| 3 | `mvFront_not_halted` | 非 `done` 相位不停机 |
| 4 | `mvFront_step_cons` / `_nil` / `_cons_blank` / `_nil_blank` | 单步语义四情形（当前格非空白/空白 × 左栈非空/空） |
| 5 | **`mvFront_run`** | 单趟闭式：`run (|L|+1+1)` 从 `⟨⟨a,run⟩, L, g, R⟩`（`g≠⊥`、`L` 全非空白）到 `⟨⟨⊥,run⟩, [], ⊥, ([a]++(g::L)).reverse ++ R⟩` |
| 6 | `pass1Cost` / `mvFront_cost_eq` | 成本 `|L|+2`；步数账 `|L|+1+1 = pass1Cost |L|` |
| 7 | `pass1_cost_poly` | `pass1Cost n ≤ 3·(n+1)·(n+1)`（即落在 `C·L²` 包络，`C=3`） |
| 8 | **`pass1_run`** | `run (pass1Cost |L|)` 的同形闭式（`pass1Cost` 展开后即 `mvFront_run`） |
| 9 | `pass1_out_ph` / `pass1_out_a` | 出口相位仍 `run`、延迟线 `a = ⊥` |

## §3 关键证明手法（40 行）

`mvFront_run` 用 **对 `L` 的归纳**（`generalizing a g R`），与 `ins1_run` 逐字同构：
`cons` 情形的 `ih (a := g) (g := g₁) (R := a :: R)`；`nil` 情形两次单步（`g≠⊥` 走 `_nil`，
随后 `a=g≠⊥` 走 `_nil_blank`）再 `simp [TM.run]` 收尾（`([a]++[g]).reverse = g::a`）。

诚实口径：**单趟成本是线性 `|L|+2`**（延迟线流水，每格恰走一步），远优于 `C·L²`；
`C·L²` 只是外层信封。真正的 `Θ(k²)` 出现在「从右端逐个取符号、每取一个就整趟搬一遍」的
**外层循环**（fetch-from-right 层，下一张卡）；本卡把「一整趟」这台机钉死。

## §4 第二趟入口形状（给下一张卡，精确）

`pass1_run` 出口（`L`=原左栈、`g`=原头符号、`a`=原延迟线、`R`=原右带）：

```
Cfg = ⟨⟨⊥, run⟩, [], ⊥, ([a] ++ (g :: L)).reverse ++ R⟩
```

展开成 **物理从左到右**（`left.reverse ++ [head] ++ right`，此时 `left=[]`、`head=⊥`）：

```
⊥  ::  L.reverse ++ [g] ++ [a] ++ R
       ^^^^^^^^^^^^^^^^^^^^^^^^  这一段逐字 = 原物理串 L.reverse ++ [g]，末尾再补上 a
```

即：

1. **左栈已空**、读头在 **最左空白**；
2. 读头右侧（nearest-first 的 `right`）逐字为 `L.reverse ++ [g] ++ [a] ++ R`——
   **原物理串顺序完整保留**（`L.reverse` 正是原左栈的物理左→右读数），末尾多一个原延迟线符号 `a`；
3. 相位仍是 `run`、延迟线 `a = ⊥`，第二趟可在**同一台机、同一相位**续跑（不必新建入口态）。

第二趟（物理解码成 4 格块）从「头在最左空白、右侧 `s := L.reverse ++ [g] ++ [a] ++ R`」开始：
向右逐符号 `quad` 展开（`o ↦ ⟨o,o,o,o⟩`，见 `MvFrontEncTape.quad`）即可落到 `encLeft4` 形态；
建议复用 `exStepTM`/`expandOneTM` 的 `ins` 相做「写 4 格 + 后缀移位」。
