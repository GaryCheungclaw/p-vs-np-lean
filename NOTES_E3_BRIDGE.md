# E3 · `bridge` 交接卡（2026-11-29，接 `d3cb101` 那一棒）

## 0. 一句话状态

- 上一棒留下的 **4 处错误全修绿**（`fillW`/`fillL` 两条定宽改写整趟定理，零 sorry）；
- 新加 **`rightBy K`**（计数右走机，run/不停机/decide 全绿）——`bridge` 每段导航都要它；
- 新加 **格区补一格的列表恒等式**（`encCellsW_append_cell` / `encCfgW_append_cell` / `.tail` 版）——
  这就是 `bridge` post-condition 要用的那一格；
- **`bridge` 那台机本身还没接**（`bridge_run` / `bridge_noHalt` / `bridge_hlink` 都未写）。
  下面 §3 把剩余工作压成了「两个原位写 + 一条算术前提」，可直接照做。

编译：`lake env lean PvsNP/StepBridge.lean` 绿，836 行，`sorry`/`admit` 0 处，无新公理。
提交：`df01b4e`（4 处修绿）、`f513e6f`（`rightBy`）、`990fb8f`（格区拼接恒等式）。

## 1. 那 4 处错到底是什么（根因，别重踩）

| 位置 | 报错 | 根因 | 修法 |
|---|---|---|---|
| L549 / L595 | `omega` 反例 `↑c.length - ↑k ≤ -2` | **不是缺引理**，是 Lean 的一条硬行为：定理类型里写成 `∀ (k) (Xs), Xs.length + k = W - 1 → ∀ L …, ⟨k, by omega⟩` 时，那个**箭头前提在类型位置的 `by` 块里根本不在上下文中**（`trace_state` 实测只有 k/Xs/L/a/b/R）。于是 `k < W+2` 无界 | 把 `k Xs hXs` 提到**冒号前**当显式 binder（类型里的 `by omega` 才看得到），证明体改成 `revert hXs; induction Xs generalizing k with \| nil => intro hXs …` |
| L579 / L625 | `` `simp` made no progress `` | 两个原因叠加：① `List.cons_append` 在 Lean 4 里是 `(a :: l₁) ++ l₂ = a :: (l₁ ++ l₂)`，方向反了；② 目标里是 `a :: (b ++ L)`，要**先**反向用它 | `rw [← List.cons_append, take_succ_reverse c k hkcl]` |

顺带踩到的两个坑（同样记下来）：

3. `a :: b ++ c` 在 Lean 里按 `(a :: b) ++ c` 解析（`::` 优先级 67 > `++` 65）——
   `show` 里必须写足括号，否则 `rw` 找不到模式。
4. `(0 : Fin (W+2))` 与 `⟨0, ⋯⟩` **不是 defeq**（`instOfNatFin` 不是 reducible），
   `simpa` 收不通 → 加 `have h0 : (0 : Fin (W+2)) = ⟨0, by omega⟩ := rfl` 当 simp 引理。
5. `revert` 后 `induction` 会把 nil 分支的 `Xs` 代成 `[]`，目标里留下 `[] ++ b :: R` 这种**字面**，
   而 `fillW_step` 的模式要 `b :: R` → nil 分支加一句 `simp only [List.nil_append]`。

## 2. 现在可用的零件（都在 `PvsNP/StepBridge.lean`）

- `navR` / `navRstop` / `navLpass` / `navLthenR`（撞 `s` 的符号驱动导航，含 `run`+不停机）
- `leftBy K`（计数左走）、**`rightBy K`**（计数右走，新增）：
  `rightBy_run`：`run i ⟨q,L,a,R⟩ = ⟨⟨q+i,·⟩, ((a::R).take i).reverse ++ L, (a::R).getD i z, (a::R).drop (i+1)⟩`
  （前提 `q+i ≤ K`、`i ≤ R.length`，即右边得真有 `i` 格）
- `fillW W c` / `fillL W c`：**原位**把 `W` 格改写成 `c`（`|c| = W`），头停在第 `W+1` 格。
  `fillW_run` / `fillL_run` 已证（就是本棒修绿的那两条）。
- `take_succ_reverse_d`（任意默认值版）、`cfg_mk_eq`（四字段拼配置相等）
- `encCellsW_append_cell`：`encCellsW W (vs ++ [(v,false)]) = encCellsW W vs ++ encCellW W v`
- `encCfgW_append_cell` + `.tail` 版（出口是 `.tail` 形状时直接用）
- **`fillW_run_cell`**（§5d）：`fillW W (encCellW W v)` 在 `W` 步内把一格原位写成 `encCellW W v`
  —— 这就是 `bridge` 的 B 段（写镜像格）和 D 段（补目标格）本身，不用再包装。
- `encCellW_tail_length`：`(encCellW W v).tail.length + 1 = W`（喂 `fillW_run` 的前提）

## 3. `bridge` 到底要干什么（逐字算过，剩下的是接线）

入口（`oneStepOut W q m k a v A L R6`）：

```
state = Sum.inr^5 (1 : Fin 4)              -- oneStep.accept
left  = s :: L          head = o
right = (encCfgW W m ((m,false) :: (A ++ [(a,false),(k,true)]))).tail
          ++ (s :: o^(k+1) :: z :: R6)
```

出口（`oneStepIn W q' m' k' a' v' A' L R6'`），查表给出 `δ(q',a') = (m',k',dir)`，按 `NOTES_E1_SIMLOOP.md` §4：
`q' = m`、`a' = k`、`A' = A ++ [(a,false)]`、`v' = k'`：

```
right = (encCfgW W m ((m',false) :: (A ++ [(a,false),(k,true),(k',false)]))).tail
          ++ (s :: o^(k'+1) :: z :: R6')
```

**逐字对比的结论**（这是本棒核过的事实，上一棒的类型直觉在这里其实更简单）：

1. `left`、`head` **完全相同**（`s :: L`、`o`）⇒ `NOTES_E1` 里的第 ③④ 条（挪标记位 / 搬状态格）**在这条路上是空的**。
2. 状态格（`encCfgW` 的第一个参数 `m`）**两边一样**，不用动。
3. 格区：`cellsIn = cellsOut ++ [(k',false)]` —— 只多**一格**，且**只改两处**：
   第 2 格 `(m,false) → (m',false)`（原位，宽 `W`）；末尾**补一格** `(k',false)`（宽 `W`）。
   `encCellsW_append_cell` 已经把这一格的列表层钉死。
4. ⚠️ **真正麻烦的地方（本棒新发现，下一棒必须先解决）**：尾部残留段
   `s :: o^(k+1) :: z :: R6` → `s :: o^(k'+1) :: z :: R6'`。
   一元段长度从 `k+1` 变到 `k'+1`，**长度变了**，所以
   `|R6'| = |R6| - W - (k' - k)` —— 必须 ≥ 0，且这是「垫片」的存在性条件。
   也就是说 `bridge` 的定理**不能对任意 `R6` 陈述**，得从 `PolyLayout` 拿一条
   「格区尾部预留了 `≥ W + k' - k` 个 `w` 垫片」的算术前提（`R6 = w^(垫片) ++ R6'` 的形状），
   否则这台机在物理上做不到（要挪段）。这一点必须在动手机器前先定下来。

### 建议的机器接法（每段都是现成零件）

设 `X := encCfgW` 的格区物理串（从状态格头开始）。

| 段 | 做什么 | 用哪台 | 步数 |
|---|---|---|---|
| A | 跳过状态格 + 一个 `s`，停在 `(m,false)` 格头 | `rightBy (W+1)` | `W+1` |
| B | 原位改写该格为 `encCellW W m'` | `fillW W (encCellW W m')` | `W` |
| C | 跳过 `A` 的格（`W*\|A\|`）与 `(a,false)` 格（`W`），停在 `(k,true)` 格头 | `rightBy (W*(\|A\|+1))` | `W*(\|A\|+1)` |
| D | 跳过 `(k,true)` 这一格（`W`） | `rightBy W` | `W` |
| E | 在 `s` 处原位写新格 `encCellW W k'`，再补 `s :: o^(k'+1) :: z` | `fillW W (encCellW W k')` + 小写入器（`fillW`/`leftBy` 拼） | `W + (k'+3)` |

`bridgeSteps W A k' = (W+1) + W + W*(\|A\|+1) + W + W + (k'+3)` —— 具体系数等 §3.4 的垫片前提定了再定稿（一元段长度按真实布局算）。
串接一律走 **`PvsNP/Seq.lean` 的 `TM.seq`**（`seq_run_inl` / `seq_step_bridge` / `seq_step_inr`），
**不要**用 `PvsNP/SeqTM.lean`（那里的同名 `seq` 签名不同，文件头已标死代码）。
不停机：每段都有 `*_run_state`（状态 = 步数，`< K`），逐段搬即可（照 `fillW_run_state` 的写法）。

## 4. 还没做的（按顺序，都在本文件里加，不改别人）

1. §3.4 的垫片算术前提（要从 `PolyLayout` 的分配里取，或作为 `bridge` 的显式前提收进来）。
2. `bridge` 的 `def`（`TM.seq` 串接）+ 五段 `run` 引理 + `bridge_run` + `bridgeSteps` 闭式 + `bridge_noHalt`。
3. `bridge_hlink`：`bridge ▸ oneStep` 从第 `i` 趟出口走到第 `i+1` 趟入口，形状 = `LoopSpec.step_run`。
4. `decide` 小例：`W=4, |A|=1` 走一遍整段（像 `SimLoopTM`/`StepOneStep` 里的 `#eval` 例子那样）。

## 5. 铁律（沿用）

零 sorry / 零 admit；公理只 `propext` / `Quot.sound` / `Classical.choice`；
验证只 `lake env lean PvsNP/StepBridge.lean`；不改任何已存在的 `.lean`（除本文件）。
