# CARD L15ag — 5 位块的主表轨迹

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/MainTableW5.lean`（唯一可写文件）

## 背景
L15ad（`PvsNP/MainTableTrace.lean`，commit `ecf5876`）已证 4 位块线的主表轨迹：

- `step ⟨z116,l,a,r⟩ = ⟨z110,l,a,r⟩`（δ 只看状态）
- 轨迹 `116→110→114→44→32→84`，`run (w+13) (startKw w (2^w−2))` 落在 `⟨z84, bl :: replicate w z1 ++ [blankA], blankA, []⟩`
- `penultimate_general : w ≥ 1 → ¬ LapCloseable w (2^w − 2)` 真证

**缺**：5 位块线（`CapstoneW5`，`realTM18b` + `startKw 5 k`）上没人对过同一段轨迹。这张卡做对照。

## 要做
1. `trace_w5`：`startKw 5 (2^5 − 2)` 跑 `5+13 = 18` 步，状态码序列应为 `116,110,114,44,32,84`，逐点 `decide` 核对，全 `true`
2. `penultimate_w5`：`¬ LapCloseable 5 (2^5 − 2)` = `¬ LapCloseable 5 30`（引用 4 位线的一般定理 `penultimate_general`，写清它是 w 参数的，直接代 w=5）
3. `same_trace_both`：并列定理——4 位线 `w=4` 与 5 位线 `w=5` 走的是**同一条状态码序列**，只是带面长度不同（写清 `replicate 4` vs `replicate 5`）
4. `#eval`：`(4,84)`,`(5,84)`,`(6,84)` 三行，打印状态码 + 与 127 的差；并证 `84 ≠ 127`
5. 若 5 位线复用的是同一台机器（`realTM18b`），**必须写清「复用」而不是「新机器」**，不许模糊

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/MainTableW5.lean`；不改 `MainTableTrace.lean` / `CapstoneW5.lean`
- 不要 `ls` 仓库；只读卡片 + 上述两文件签名
- 只 `git add PvsNP/MainTableW5.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.MainTableW5`
- 零 sorry / admit / 新 axiom
- 编译过立刻 commit，message：`L15ag 5位块主表轨迹: 116→110→…→84同串+端点圈一般版; 数字84≠127; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..4 各成了没有｜5 位线是复用还是新机｜两线轨迹是否逐字同串｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
