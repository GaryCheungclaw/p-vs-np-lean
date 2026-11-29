# NOTES_L29 — 验证器包装 `cleanWrap`：`ODecidesInTime` → `CleanHaltsB_O`？

文件：`PvsNP/CleanVerifier.lean`（555 行，EXIT=0，零 sorry / 零新公理；`#print axioms`
只有 `propext` / `Classical.choice` / `Quot.sound`）。

## 0. `CleanHaltsB_O` 的真实签名（逐字，`EnumLoopOracle.lean:785`）

```lean
def CleanHaltsB_O (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m b : ℕ) : Prop :=
  ∀ (bs : List Bool), bs.length = m →
    ∃ t, t ≤ b ∧ (B.orun A t (ohomeAt B.start bs []) = ohomeAt B.accept bs [] ∨
          B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs []) ∧
      ∀ i < t, (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.accept ∧
               (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.reject
```

三个必须注意的点（后面都用到）：

1. **按长度 `m` 量化，不提输入 `x`**。这是「枚举循环的内层机」接口：对**每个**长度 `m`
   的候选都干净停机。`ODecidesInTime` 是**按输入 `x`** 量化的。两者不是同一个维度。
2. **起点是「在家」`ohomeAt B.start bs []`**（`left = [none]`），不是 `oinit x`
   （`left = []`）。只差一个显式空白格，但 `rw` 层面不等。
3. **出口是逐字相等的格局**：带子必须回原位（`homeAt accept bs`）+ **缓冲必须 = `[]`**。
   缓冲要空这一条是关键：`ostep` 只在 `ask` 分支把 `buf` 清成 `[]`，其它路径（`plain`）
   只会 `buf ++ (wr …).toList` 追加。

`hwrA` / `hwrR` 的逐字签名（`EnumLoopOracle.lean:399,432`）：

```lean
(haskA : B.ask ≠ B.accept) (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
(haskR : B.ask ≠ B.reject) (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
```

## 1. 包装机

```lean
def cleanWrap (M : OTM Q (Option Bool)) : OTM (Q ⊕ Fin 2) (Option Bool)
-- toTM.start = inl M.start, accept = inr 0, reject = inr 1
-- ask = inl M.ask, yes = inl M.yes, no = inl M.no, blank = M.blank, inp = M.inp
-- δ (inl q) = 若 q = M.accept → (inr 0, g, stay)，若 q = M.reject → (inr 1, g, stay)
--            否则逐字 M.δ q
-- wr (inl q) = 若 q ∈ {M.accept, M.reject} 则 none，否则 M.wr q
-- wr (inr _) = none
```

设计要点：

* `wr (inl M.accept/reject) = none` **语义无害**：`ostep` 先查 `halted`，`M` 的停机态上
  `wr` 根本读不到；所以这个改动只影响「出口那一步」——而出口那一步正好由它管住（不写缓冲）。
* 询问通道完全继承：仿真阶段 `ask/yes/no` 逐字接 `inl`，所以**询问序列与 `M` 一模一样**
  （语言不变，见 §2）。这是关键：任何「清空缓冲」的花招都不能碰仿真阶段的 `ask`。
* 出口态 `inr 0/1` 的 `wr` 恒 `none` ⇒ `hwrA/hwrR` 无条件成立（§4）。

## 2. 第 2 条：语言不变 —— ✅ 成了

```lean
theorem cleanWrap_decides (M : OTM Q (Option Bool)) (A) (L : Language) (p : ℕ → ℕ)
    (haskA : M.ask ≠ M.accept) (haskR : M.ask ≠ M.reject) (hne : M.reject ≠ M.accept)
    (h : ODecidesInTime M A L p) :
    ∀ x, ((cleanWrap M).orun A (p x.length + 1) ((cleanWrap M).oinit x)).cfg.state
          = (cleanWrap M).accept ↔ x ∈ L
```

路线：`cw_orun_sim`（`M` 未停机的 `i ≤ t` 步内包装机逐字套 `Sum.inl`，缓冲一样）→
`t₀ := Nat.find` 取**首次**停机时刻（`ODecidesInTime` 只给「在 `T` 步停下」，可能更早就停了）
→ `t₀` 那一步用 `cw_ostep_acc/rej` 进出口 → 之后 `cw_exit_frozen` 冻结。
时间账：**`M` 停于 `T` ⇒ 包装机停于 `T+1`**（第 3 条，步数 `+1`，常数是 1，不是只「≤ +c」）。

需要的三条机器合法性假设（都是标准假设，`loopOTM` 系列也同样的假设）：
`M.ask ≠ M.accept`、`M.ask ≠ M.reject`、`M.reject ≠ M.accept`。
（前两条不能省：若 `M.ask = M.accept`，`inl M.accept` 会先撞上 `ask` 分支而不是进 `inr 0`。）

## 3. 第 3 条：步数

`cleanWrap_decides` 已含：`T ↦ T+1`。更强的形态也在文件里：
`cw_orun_sim`（`i ≤ t` 逐步对应）+ `cw_exit_frozen`（出口后 0 步）。

## 4. 第 5 条：`hwrA` / `hwrR` —— ✅ 逐字成立

```lean
theorem cleanWrap_hwrA (M) : ∀ g : Option Bool, (cleanWrap M).wr (cleanWrap M).accept g = none
theorem cleanWrap_hwrR (M) : ∀ g : Option Bool, (cleanWrap M).wr (cleanWrap M).reject g = none
```

（`accept = inr 0`、`reject = inr 1`，`cleanWrap_wr_inr` 是 `rfl`。）

## 5. 第 6 条：`ODecidesInTime → CleanHaltsB_O (cleanWrap M)` —— ❌ **证否**

### 5.1 反例

```lean
def sloppyM : OTM (Fin 3) (Option Bool)
-- start 0 --δ--> accept 1（stay，带子不动），ask = reject = 2（永不到达）
-- wr 0 = some true：**停机那一步就把一个 bit 写进缓冲**
-- accept 1 / reject 2

theorem sloppyM_decides (A) : ODecidesInTime sloppyM A Set.univ (fun _ => 1)
theorem not_cleanWrap_sloppy (A) (b : ℕ) : ¬ CleanHaltsB_O (cleanWrap sloppyM) A 1 b
theorem decides_not_imp_clean (A) :
    ODecidesInTime sloppyM A Set.univ (fun _ => 1) ∧
      ∀ b, ¬ CleanHaltsB_O (cleanWrap sloppyM) A 1 b
```

`sloppyM` 1 步决定全集，`CleanHaltsB_O` 前置全满足；但它的包装机在 `t ≥ 2` 时停在
`cwExit (inr 0) ⟨homeAt 1 bs, [true]⟩`（出口冻结），**缓冲是 `[true]` 不是 `[]`**，所以
`CleanHaltsB_O` 对任何 `b` 都假。逐条情况：`t = 0` 状态是 `inl 0`（≠ `inr _`）；
`t = 1` 状态是 `inl 1`（≠ `inr _`）；`t ≥ 2` 缓冲 `[true] ≠ []`。

### 5.2 为什么「清空缓冲」与「语言不变」真的冲突（一般性论证）

`buf` 的唯一清零口是 `ostep` 的 `ask` 分支（`M.answer` 把 `buf := []`，状态改写成
`yes`/`no`）。所以出口前清空缓冲 = 必须走一次 `ask`。但：

* 包装机的 `ask` 只有一个（`ask = inl M.ask`），它的答案只会落到 `yes`/`no` 两个态；
* 这两个态在**仿真阶段**必须分别等价于 `M.yes` / `M.no`（否则询问语义变了，语言会变）；
* 出口清空那一次 `ask` 的答案**只能**落到同样这两个态 ⇒ 无从知道「这次 ask 是为了清空」
  ⇒ 「从接受出口来还是拒绝出口来」这个 bit 丢了；
* 想靠第二次 `ask` 把答案找回来也不行：`ask` 清空缓冲后就没了查询串（`q` 本身也丢了）。

⇒ 对**会残留缓冲**的 `M`，任何「询问序列逐字不变」的包装机都无法在出口给出空缓冲。
加上 §0 第 3 点（带子必须逐字回原位，而 `ODecidesInTime` 允许机器随便涂改带子，
单带模型下包装机没有多余空间存原带子），`CleanHaltsB_O` 从 `ODecidesInTime` 推不出来。

（这两条障碍是**独立**的：即使 `M` 不涂改带子，缓冲残留也足以证否；反之亦然。）

### 5.3 另有一处可修的接口错位（不是反例，但会被 `rw` 卡住）

`ODecidesInTime` 的起点是 `oinit x = ⟨init x, []⟩`，`init (b::bs) = ⟨start, [], some b, pack bs⟩`
——`left = []`；`CleanHaltsB_O` 的起点是 `ohomeAt start bs []`
——`homeAt q (b::bs) = ⟨q, [none], some b, pack bs⟩`，`left = [none]`。
两者是**同一盘带子**的两种记法（`TM.move .left` 对 `[]` 与 `[none]` 给出同一结果，
多余的只是 `left` 尾巴上的显式空白）。要桥接需要一条「补白不变」引理
（`left` 相差 `++ [none]` 时 `run` 逐字对应），写法与 `AlphaBridge` 那套换字母表桥类似。
这只是技术债，**不是**第 6 条假的原因（第 6 条假是因为 §5.1 的反例）。

## 6. 第 4/6 条的最强真形式（已交付）：对干净内层机透明

```lean
theorem cleanWrap_clean_of_clean (M) (A) (m b) (hc : CleanHaltsB_O M A m b)
    (haskA : M.ask ≠ M.accept) (haskR : M.ask ≠ M.reject) (hne : M.reject ≠ M.accept) :
    CleanHaltsB_O (cleanWrap M) A m (b + 1)
```

即：**包装机不改变内层机的干净性质，只多 1 步**。这是第 6 条在「清空缓冲与语言不变冲突」
下能拿到的最强真形式，而且正是枚举循环需要的方向：

* `loopOTM` 的接口要求内层机满足 `CleanHaltsB_O`；
* 所以 `loopOTM (cleanWrap M)` 与 `loopOTM M` 的假设**可以互换**（同 `m`、预算 `b+1`）；
* 反过来，`CleanHaltsB_O` **不能**由 `ODecidesInTime` 造出来。

## 7. 索引（文件里的定理）

| 块 | 内容 |
|---|---|
| §1 | `cleanWrap` + 全套 `cleanWrap_*` simp 引理 |
| §2 | `cwOCfg` / `cwExit` / `cwOCfg_ohomeAt` / `cwExit_ohomeAt` / `cwExit_ohomeAt_state` |
| §3 | `cw_step_inl` / `cw_step_acc` / `cw_step_rej` |
| §4 | `cw_ostep_sim` / `cw_ostep_acc` / `cw_ostep_rej` |
| §5 | `cw_orun_sim` / `cw_exit_frozen` |
| §6 | `cw_orun_exit_acc` / `cw_orun_exit_rej` / `cleanWrap_oinit` |
| §7 | **`cleanWrap_decides`**（第 2 条） |
| §8 | `cleanWrap_ohomeAt_start/acc/rej`、**`cleanWrap_clean_of_clean`**（第 4/6 条最强真形式） |
| §9 | **`cleanWrap_hwrA` / `cleanWrap_hwrR`**（第 5 条） |
| §10 | `ohomeAt_state_self` / `sloppyM` / `sloppyM_run_one` / **`not_cleanWrap_sloppy`** / `sloppyM_decides` / **`decides_not_imp_clean`** |

## 8. 给 L30 的建议

1. **别再试图从 `ODecidesInTime` 推 `CleanHaltsB_O`**；改在「造机」那一侧满足它
   （`OCat` / `ApplyCompose` 线：出口带子逐字回原位 + 缓冲不残留 + 不出血）。
2. 若确实需要一个「包装后就能干净」的通用器，把接口放宽成
   `CleanHaltsRelaxed B A m b`：出口带子 = **`B` 自己跑完留下的带子**（而不是入口带子）、
   缓冲不要求空、但 `wr 出口 = none`。这条对本文件的 `cleanWrap` 是**真的**
   （`cw_orun_exit_acc/rej` + `cw_exit_frozen` 直接给出），但不满足循环的需求
   （循环的计数器半边要带子可继续用）。
3. 「补白不变」桥接（§5.3）是一条独立、便宜、有用的引理，值得单独做掉；
   做完后 `CleanHaltsB_O` 的 `ohomeAt` 起点就能接到 `ODecidesInTime` 的 `oinit` 起点。

## 9. 复跑

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/CleanVerifier.lean   # EXIT=0
```

注：本文件 `import PvsNP.EnumLoopOracle`，而 L28 之后 `.lake/build` 里**没有**
`EnumLoopOracle.olean`（`lake env lean <file>` 不产 olean）。我补了一次
`lake env lean -o .lake/build/lib/lean/PvsNP/EnumLoopOracle.olean PvsNP/EnumLoopOracle.lean`
（3 秒，源文件一字未改），否则任何 `import PvsNP.EnumLoopOracle` 都报
「oleans does not exist」。这是缓存产物，不影响源码。
