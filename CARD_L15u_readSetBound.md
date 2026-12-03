# CARD L15u — 读集上界：δ 一圈内只读偏移 ≤ 10

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/ReadSetBound.lean`（唯一可写文件）

## 背景
L15q 明确退了一步：它只 decide 了带长 18..22，推不到**任意带长**，缺的正是这条——「δ 跑完一圈，读头相对块起点的偏移**永远不超过 10**」。有了它，`BandOK` 的 11 格前提就能一般化。

## 要做（全部纯组合 / 算术，不许引真机语义）
1. `reads_in_lap`：给定一圈的读位置列 `L : List ℕ`，若每个元素 `≤ 10`，则 `L.max? ≤ some 10`（或你的等价形式）。给出你实际定义（用 `List.all (· ≤ 10)` 更好证）
2. `offsetBound_of_all`：`(L.all (fun x => x ≤ 10)) = true → ∀ x ∈ L, x ≤ 10`
3. `lap_reads_bound`：假设（作为具名前提 `ReadsWithin c`）一圈读集全 ≤ 10，则回扫 11 步足够（这一步只许**引用** L15o 的回扫事实，不许重证 11 步细节）
4. `band_ok_follows`：`ReadsWithin c → BandOK c`（把读集上界变成带面前提的充分条件）
5. `arbitrary_width_suffices`：`ReadsWithin c → 任意带长下整圈保持`（结论可以引用 `BandSuffices` 里已有的保持定理，但**不许**把 `BandOK` 改成 `ReadsWithin` 来偷换）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/ReadSetBound.lean`；不改 `BandSuffices.lean`、不改 `BandOK`
- 只 `git add PvsNP/ReadSetBound.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.ReadSetBound`
- 零 sorry / admit / 新 axiom
- 若 `ReadsWithin` 无法从现有 δ 表推出（只能作为假设），**必须明说「它是假设不是定理」**，并给出 `#eval` 实测：现有 δ 一圈读偏移的实际最大值是多少（带 ≠ 的比较）
- 编译过立刻 commit，message：`L15u 读集上界: ReadsWithin(≤10)→BandOK→任意带长; 数字10≠11; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..5 各成了没有｜`ReadsWithin` 是定理还是假设｜实测读偏移最大值（带 ≠）｜commit｜行数｜EXIT｜公理表
