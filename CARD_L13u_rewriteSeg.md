# CARD L13u · 重排段：`107 → 重排 → 16`，把 `cField` 铺到带上

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchRewriteSeg.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchRewriteSeg.lean`｜**25 分钟**
- 背景：L13s 把 `bkJoin z1(107) → descend(16)` 接进了 δ，整机真跑 `init →(23) 107 →(1) 16`。
  但它钉死：到 16 时头 = `blankA`(4)、右带空，**`cField` 不在带上**（4 ≠ 2），扫描入口要头 `z0`(2) + field。
  本卡补这次重排。

## 只读这几个
- `PvsNP/SavitchDepthEntrySeam.lean`（`delta16x` / 107→16 / 差项 4≠2）
- `PvsNP/SavitchDepthScan.lean`（扫描入口 `18,[],z0,cField` 的精确形状）
- `PvsNP/SavitchFrameDepth.lean`（`cField` / `frameDepth` 偏移 `1+2w`）

## 任务（110–160 行）

1. **重排段**：在 `107` 和 `16` 之间插「造 `cField` + 置头 `z0`」的临时态段（2–4 个态）。
   要造几位 `c`？按 `depthTst` 需要什么（`W n` 位）—— **位数由源码定**，写清。
2. **旧边不变（验收 1）**：`delta16y_elsewhere` + 差异格数（实测）。
3. **形状对上（验收 2）**：
   ```lean
   theorem rewrite_to_scan_entry (…) :
       ∃ n, (run delta16y n ⟨107, [3,3,2], blankA, []⟩).state.val = 18 ∧ 头 = z0 ∧ 右带/左带 = cField…
   ```
   逐字段写清落点，差一格就报差哪格。
4. **整机（验收 3）**：`init →(23+k) 18` 的链，串通就给闭式步数。
5. **数字**：`#eval`：107 / 16 / 18 / 重排步数；证 `(4:ℕ) ≠ 2`、`(18:ℕ) ≠ 16`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`delta16x` 原封不动
- 编译一过立刻 commit
- ⚠️ L13s 报过一个冲突：**全局放开 `descend→depthTst` 会断入口**（入口第 3 步要落 `pushRd z0`=10，放开会变 110）。
  → 本卡**不许全局改 `descend` 出口**，只许走「107 → 重排段 → 18」这条新路。若发现必须全局改，如实报并说明为什么

## 判据
两条命令 EXIT=0；`rewrite_to_scan_entry`（或逐字段报差哪格）；`4 ≠ 2`

## 报告（≤ 9 行）
重排成没成（首句）｜要造几位 c｜还差哪格（如有）｜整机串到哪｜数字｜
commit｜行数｜EXIT｜公理表
