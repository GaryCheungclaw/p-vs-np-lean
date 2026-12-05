# CARD A55 — 把「k=52 撞界」落成正式条件（Savitch 收口的最后一道门槛）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/SavitchLapBound.lean`（**唯一可写文件**）

## 背景（A54 刚报的硬边界，别重新调研）
A54（`PvsNP/SavitchPopAlignShift.lean`，commit `52fd050`，517 行）：
- `mouthShift = 1`，整圈 `back→popTst→popRd→popMv→back` 4 真步后残格 `res ↦ symOf c :: res`
- 累计 **`extraCells k = k`**（每圈多 1 格）
- `BandOK` 是 `Cfg Q24 Alph` 的谓词，**套不到 `Fin 76` 配置**；A54 改用同式满深预算
  `bandBudget n = W n · (3·W n + 1)`，实测：`n = 4` 在 **k = 52** 撞（`k = 51` 不撞）、`n = 8` 在 **k = 80** 撞（`k = 79` 不撞）；
  带草稿长 `s` 时提前到 `k = bandBudget n − s`。

## 要做（范围：只做「门槛」这一层，不重做机器）
1. 定义正式条件 `LapBoundOK (n k s : ℕ) : Prop`，形如 `k + s ≤ bandBudget n`（或你核出来的等价式），并说明它**为什么正好**对应 A54 的撞界点。
2. **主定理（数字必须落在结论里）**：
   - `lap_bound_n4 : LapBoundOK 4 k s → k + s ≤ 52`（用 `n = 4` 的实际数）
   - `lap_bound_n8 : LapBoundOK 8 k s → k + s ≤ 80`
   - 以及反向的**紧性**：`¬ LapBoundOK 4 52 0`、`¬ LapBoundOK 8 80 0`（证明这个界不能被随手放宽）
3. **接机器一条**：`run_k_laps_band_ok`：在 `LapBoundOK n k s` 下，`realTM11s` 跑 `k` 圈的残格累计 `≤ bandBudget n`（引用 A54 的 `extraCells k = k`，不要重新算）。
4. `#eval`：`n = 4, k = 51/52`、`n = 8, k = 79/80` 各打一次「是否满足 / 累计 / 预算」，必须与 A54 的数**逐字对上**（51 过 52 不过、79 过 80 不过）。
5. **诚实边界**：如果 `LapBoundOK` 与 A54 的 `bandBudget` 对不上（式子里差一个 `s` 或常数），必须报出差几，不许硬凑。
6. 写一句给论文用的判词：「任意 k 圈」的措辞**只能**在 `LapBoundOK` 下成立；超出即破。这句话要能直接贴进 §5。

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- **只写 `PvsNP/SavitchLapBound.lean`**；不改 `SavitchPopAlignShift.lean` / `SavitchEdgeClose.lean` / `SavitchBackPopTst.lean` / `SavitchK14.lean`
- 不要 `ls` 仓库；只读卡片 + `SavitchPopAlignShift.lean` 的 `grep -n "^def\|^theorem"`（找 `bandBudget` / `extraCells` / `mouthShift`）
- 只 `git add PvsNP/SavitchLapBound.lean`，严禁 `git add -A`
- ❌ 验证不许用 `lake env lean x.lean | head` 后报 EXIT：输出重定向到文件，只看 `grep -c "error:"` == 0
- 零 sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- 编译过立刻 commit，message：`A55 圈数门槛: LapBoundOK= k+s<=bandBudget, n4 52 / n8 80 双向紧(51过52不过); 数字<带≠>; 零sorry零axiom lake build EXIT=0`

## 报告（≤10 行）
`LapBoundOK` 的准确形式｜52/80 两个数与 A54 对上了没（差几）｜正反两向都证了没｜`run_k_laps_band_ok` 成没成｜4 个 `#eval` 结果｜断点（若有）｜commit｜行数｜`error:` 计数｜公理表
