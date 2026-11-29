# NOTES D30：修正相块宽度 + 三条 bound + `rm2 → cross` 的桥（判定）

验证：`export PATH=$HOME/.elan/bin:$PATH; lake env lean PvsNP/SingleFix.lean` → **EXIT=0**（只有 `if_neg/if_pos` 已弃用警告）。
`#print axioms`（`SingleFix.lean` + 一份临时 `ax.lean`）：全部 ⊆
`[propext, Classical.choice, Quot.sound]`。零 sorry / 零 admit；**未改任何已有 `.lean`**（只新增文件和 NOTES/audit）。

## 1. 相表修正（`singleδ2` / `singleTM2`）

`mulU` 块放宽到 `[0,31)` 的代价：`10..30` 被 `mulU` 占了，其后四相基址必须整体 `+21`。
所以**原样复用 `singleTM` 不可能**（`accept = reject = 49+c+n` 这个常数在 `run_shift` 里写死），
本文件给 `singleTM2`（`accept = reject = 70+c+n`）和它自己的 `step_shift2/run_shift2`（`run_shift` 的同一份证明）。

| 相 | 块 | 相接（δ 出来的状态） |
|---|---|---|
| `mulU` | `[0,31)` | accept `9` → `40`（= 31 + rm1 的起点 9） |
| `roundMove c` | `[31, 43+c)` | accept `32` → `43+c`（addU 起点）；reject `33` → 停机 |
| `addU` | `[43+c, 53+c)` | accept `52+c` → `62+c`（rm2 起点） |
| `roundMove n` | `[53+c, 65+c+n)` | accept `54+c` → `65+c+n`（cross 起点）；reject `55+c` → 停机 |
| `crossTM` | `[65+c+n, 70+c+n)` | 无（`delta_lt` 保证不落 5） |
| 停机 | `70+c+n` | `accept = reject` |

⚠️ **相接规则形式不变、字面数必须变**：D28 表的 `9 → 19` 在 `mulU` 块变宽后
`19 ∈ [0,31)` 会落到 `mulU` 自己的 `δ`（`_` 分支 → 立刻 accept），所以必须是 `9 → 40`。
`NOTES_D28_MERGE` 那张表里的 `10 / 22+c / 32+c / 44+c+n / 49+c+n` 全部 `+21`。

单步/相接引理（全部绿）：`step_mulU2`（**注意块内 `q < 31` 且 `q ≠ 9`**，不是 `q < 9` ——
`mulU` 的收尾工作态 `10..30` 也在块里）、`switch_mulU2`、`step_rm1_2`、`switch_rm1_2`、
`switch_rm1_rej2`、`step_addU2`、`switch_addU2`、`step_rm2_2`、`switch_rm2_2`、
`switch_rm2_rej2`、`step_crossN2`。

## 2. 三条 bound（全绿，`#print axioms` 均 ⊆ 允许集）

| 引理 | 陈述 | 手法 |
|---|---|---|
| `mulUδ_lt` | `q < 31 → (mulU.δ q g).1 < 31`（工作态最大 `30`） | `interval_cases q <;> fin_cases g <;> decide` |
| `addUδ_lt` | `q < 10 → (addU.δ q g).1 < 10` | 同上（工作态只有 `0/1/2`，`≥3` 落 `9`） |
| `rmδ_lt` | **无条件** `(rmδ c q g).1 ≤ 11 + c` | `unfold rmδ` + `by_cases` 链 + `split <;> omega`（照抄 `rmδ_snd_ne_reject` 的骨架，只换结论） |

`mulUδ_lt` 必须覆盖 `[0,31)` 而不是 `[0,9)` —— 这是 D29 容易漏的一点（`hbd` 拿到的前提是
`o+q < bnd`，不是 `q < 9`）。

## 3. `run_shift2` 五相实例

| 实例 | 偏移 `o` / 块 `bnd` | 残余前提 |
|---|---|---|
| `run_shift2_mulU` | `0 / 31` | `hsafe`（沿途 `< 31`、`≠ 9`、`≠ 99`） |
| `run_shift2_rm1` | `31 / 43+c` | `hsafe` |
| `run_shift2_addU` | `43+c / 53+c` | `hsafe` |
| `run_shift2_rm2` | `53+c / 65+c+n` | `hsafe` |
| `run_shift2_cross` | `65+c+n / 70+c+n` | **无**（`delta_lt`/`run_lt` 放电） |

`hsafe` = `∀ j, 状态在块内 ∧ 状态 ≠ accept ∧ 状态 ≠ reject`。这一条**不能**用「δ 局部封闭」凑：
`mulU.δ 0 hz = (9, g, stay)`（直接 accept）、`addU.δ 0 hz`(=hw) 也会 `(9,…)`，
所以 `mulU/addU` 根本没有 `noHalt` 类引理（`grep` 已确认：全仓库只有 `cross_noHalt` / `roundMove_noHalt`），
必须**带带形**：从 `mulU_run` / `addU_run` / `roundMove_run` 的**分段中间态**（各文件里已有的
`scan_phase`/`emit_run`/`approach_*`/分段 run 引理）逐步拼 `∀ j` 的那条断言。这是下一棒唯一的活。

## 4. `rm2 → cross`：**顺序换不动，必须桥机**（机器检查）

`crossAll_run` 入口（`CrossAll.lean:109`）：`⟨0, hz :: hz :: (K ++ hw^c ++ L), hd, T⟩`，
`hd ∉ {hk1,hz,hw}`、`L ≠ []`；出口 `⟨4, hw^c ++ hz :: hz :: (K ++ L), hd, T⟩`。
`roundMove_run`（`RoundMove.lean:304`）出口：`cfH 0 (hz :: P') (hw^an ++ hx :: (hw^c ++ [hz]))`。

三条机器检查的障碍（`SingleFix.lean` §6）：

* `cross_entry_left_ne_single (K L)` : `hz :: hz :: (K ++ L) ≠ [hz]` —— 长度就不对。
* `rm2_exit_left_shallow (an n) (han : 1 ≤ an)` : `P' = []` 时 rm2 出口 `.left = [hz]`（一格）。
* `rm2_exit_head_is_block (an n) (han) (P')` : rm2 出口 `.head = hw`（**块内格**）。
* `rm2_exit_head_blocks_cross` : 故 `hd ∉ {hk1,hz,hw}` 这条**恒假**（`hw ≠ hw`）。

**为什么「把 cross 提到 rm2 之前」也不行**：`crossAll` 搬的是**左带**的 `hw^c` 块（`left = … ++ hw^c ++ …`），
而五个相（`mulU` / `roundMove c` / `addU` / `roundMove n`）的出口**全部**把块留在**右带**
（`mulU_run`/`addU_run`/`roundMove_run` 的结论形态逐条可见）。所以任何重排都拿不到
`left = hz :: hz :: (K ++ hw^c ++ L)`；**必须桥机**。

### `tailIn` 的契约（下一棒照这个写）

入口 = rm2 出口（取 `an ≥ 1`、`P' = hz :: (K ++ L)` 以实现「左带补到 2 个 hz」）：

```
入口：⟨0, hz :: P', hw, hw^(an-1) ++ hx :: (hw^c ++ [hz])⟩        （= roundMove_run 出口）
出口：⟨0, hz :: hz :: (K ++ hw^c ++ L), hd, T⟩                      （= crossAll_run 入口）
```

要做三件事，一次右行 + 一次右移就够：
1. **换锚**：`hw` 读头往右挪一格（读头变成 `hx` 或后面那个 `hw^n` 段的首格 —— 注意必须挑一个
   `∉ {hk1,hz,hw}` 的符号，`hx` 正好合格，所以「往右一格」后读头选在 `hx` 上最省）；
2. **把右带 `hw^(an-1) ++ hx` 段并进 `T`**（`T' = 那段 ++ T`，这就是 `crossAll` 的 `T` 参数）；
   同时把 `hw^c ++ [hz]` 这段**留成右带**，等 `cross` 用完后右侧再对账；
3. **左带深度 1 → 2**：`hz :: P'` → `hz :: hz :: …` 靠 `P'` 自己以 `hz` 开头（`K = P'` 的前缀），
   这一步不需要动机器，只是**形状重排**（`hz :: (hz :: X) = hz :: hz :: X` 一类 `simp`/`List` 引理）。

⚠️ 但第 3 条有个**真问题**：`cross` 要搬的块在**左带**，而 rm2 之后 `hw^c` 在**右带**。
所以 `tailIn` 光「右移 + 归档」不够，它得**把 `hw^c` 从右带搬到左带**（等价于「先把读头开到块
右端，再让块成为左带前缀」）。这台机至少需要「右行到块尾 + 回程改写 + 换锚」三段，
**不是一个 20 分钟能证的机器**。下一棒二选一：
* (A) 写 `tailIn`（约 5–8 个状态，步数 `O(an + c)`），证 `tailIn_run`；
* (B) 绕开：证明「`cross` 其实可以按右带工作」——即另写一台 `crossR`（块在右带、读头在块左端、
  把左边那串 `hz` 搬到块的右边），入口正好是 rm2 出口的 `P'` 版；这是**新机器**，但形状与
  `crossTM` 镜像，可大量复用 `CrossMove` 的单步引理。

推荐 (B)：`rm2` 出口已经是「块在右、左侧一串 `hz`」，`crossR` 的入口形可以做到**逐字相等**
（左带 `hz :: P'` 原样，只要 `P'` 全 `hz` 且非空），比重排左带省一半状态。

## 5. 剩下什么（按优先级）

1. `hsafe` ×4：从 `mulU_run` / `addU_run` / `roundMove_run` 的分段中间态拼 `∀ j`（每条 ~30–60 行）。
2. `tailIn`（或 `crossR`）见 §4，定下之后 `singleTM_run = 相一 + 相接 + … + 相五` 的 `k` 才是对的。
3. 相接那 8 条 `switch_*` 各接一步（`Dir.stay`，带子不动）——已有引理，纯拼装。

## 6. 踩坑（给下一棒）

1. `PvsNP.SinglePhase` 里**没有** `move_state`；`move_state M` 在 `PvsNP.SingleRun` 里，
   而 `open PvsNP.CrossMove` 会把 `CrossMove.move_state (s l a r d)` 拉进作用域 —— 不限定命名空间时
   `move_state M` 会解析到错的签名（报 "expected ℕ"）。写 `PvsNP.SingleRun.move_state M`。
2. `run_shift2` 里 `o + q` / `o + (δ).1` 不会自动退化成 `q` / `(δ).1`：`Nat.zero_add` 不是 rfl
   （Lean4 的 `Nat.add` 对**第二个**参数递归），实例化后要用 `simpa` 或 `by omega` 过桥。
3. `by simpa using h1` 不能把 `q ≠ MulU.mulU.accept` 变成 `q ≠ 9`（`accept` 是结构投影，
   `simp` 不展开结构字面量）——用 `fun h => h1 h`（defeq 直接换）。
4. `cfH 0 L (List.replicate an hw ++ …)` 在 `an` 未 `cases` 时**不归约**（`replicate` 不是语法 cons），
   `.left`/`.head` 的 `rfl` 会失败：先 `cases an`（`| zero => omega`）。
