# CARD L4 · 全库复核 + Audit 扩展 + 验收报告

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`e5f3549`
- `export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 **只有这条线可以跑 `lake build`**（其他三条只跑单文件）。先等 5 分钟再开始，避免和别人抢锁；抢锁就 `sleep 20` 重试，最多 3 次

## 1. 任务

### 1.1 全库体检
`lake build` 一次，记录：总 jobs 数、EXIT 码、ERROR 数、WARNING 数。
若有 error：**只报前 3 条**（文件:行 + 一句话），不要整段贴日志。
然后 `grep -rn "sorry\|admit\|native_decide"` 扫 `PvsNP/` 和 `Main.lean`，只统计 `sorry` 作为**证明占位**的（docstring/注释里的不算），确认唯一真 sorry 是不是仍是 `P_ne_NP`。

### 1.2 Audit.lean 扩展（允许改这一个已存在文件）
把以下新增定理加进 `Audit.lean`（先确认它们在树里，名字以实际为准）：
- `large_secure_witness_false`、`secureAgainstSmallDag_all_univ`（SecureDagUnsat）
- `repair_satisfiable`、`indistSmallDag_implies_nearly_all`（NaturalRepair）
- `tblTM_support`、`item3`（TableDeckTM）
- `naccepts_iff_reachable`（NondetTM）
用 `#print axioms` 的形式登记，风格照 Audit.lean 现有写法。加完单文件验 `lake env lean Audit.lean`。

### 1.3 今日验收报告
写 `DAILY_REPORT_20261202.md`（≤ 80 行）：
1. 全库状态（jobs / EXIT / 真 sorry 数 / 公理集合分布）
2. 三条屏障今天的真实口径（一字不改照 SECOND_STEP_STATUS 的降级结论）
3. 第一步：条件式闭合到哪、无条件部分是什么
4. 机器链三条线（L1/L2/L3）今天的预期交付 —— 只写「本报告时点」的树内事实，不预测
5. 对外口径铁律那两行（只能说 BGS 方向塌缩定理；不能说证明 P≠NP；不能说机检了自然证明屏障）

### 1.4 口径体检（重要）
`grep` 全库 docstring 里出现「屏障已机检」「证明」等字样的地方，**只列出来不改**，
给 Gary 判断。这个清单进报告第 6 节。

## 2. 判据
- `lake build` 的 EXIT 码和 jobs 数写进报告
- Audit.lean 单文件 EXIT=0
- 报告里每个数字都要是你**跑出来的**，不许抄旧文件

## 3. 节奏
- 每 12 分钟 commit 一次（20–22 分钟会被截断）
- `git add` 只加 `Audit.lean` 和新的报告文件

## 4. 报告（≤ 20 行，直接回给主会话）
jobs/EXIT/真 sorry 数/公理分布/Audit 加了什么/口径体检命中几条（列名字）。
