# VERIFY.md — 主定理的第三方内核验证手册

> 目标模块：`PvsNP.CollapseExactD0Final`
> 主定理：`PvsNP.pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`
> 仓库 HEAD（本文实测）：`e84fcd9`
> 本文写作时间：2026-12-04 01:30（各内核状态见 §6 表的"截至"）

本文件只讲**怎么复现**，不讲证明内容。所有命令都在仓库根目录跑：

```bash
cd /Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
```

---

## 0. 环境事实（先对齐，否则后面全是玄学）

| 项 | 值 | 怎么查的 |
|---|---|---|
| toolchain | `leanprover/lean4:v4.35.0`（release） | `cat lean-toolchain` |
| Lean 版本串 | `4.35.0` | `lean --version` |
| Lean githash | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` | `lean --githash` |
| mathlib rev | `56a005855ea17e0b0958f73ec801ae140b0a1679`（inputRev `v4.35.0`） | `lake-manifest.json` |
| olean 数量 | 4432 个（`.lake/` 全树） | `find .lake -name '*.olean' \| wc -l` |
| 导出文件 | 2,449,744,673 B ≈ 2.28 GiB / 43,199,977 行 | `/tmp/pnpverify/READY_target` |
| 导出耗时/峰值 | 78 s，peak memory footprint 126 MiB | `/tmp/pnpverify/export.time.err` |

olean 头长这样（`xxd -l 96` 任一 olean 可复现）：

```
6f6c 6561 6e02 01    "olean" + 格式版本 2.1
34 2e 33 35 2e 30    "4.35.0"        ← versionString
... 补齐到 32 字节 ...
65 62 36 63 61 66 62 37 ...  "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"  ← githash
```

**内核读 olean 时会逐字比对 versionString 和 githash，任一不等就报 `incompatible header`。** 这一条是后面 lean4lean 卡死的全部原因，也是判断任何"内核读不动 olean"问题的第一把尺子。

### 内存纪律（Gary 的机器爆过两次，别再来一次）

1. 同一时刻只允许一个重活，锁目录 `/tmp/pnpverify/heavy.lock.d`：
   ```sh
   while ! mkdir /tmp/pnpverify/heavy.lock.d 2>/dev/null; do sleep 20; done
   trap 'rmdir /tmp/pnpverify/heavy.lock.d 2>/dev/null' EXIT
   ```
2. 开跑前 `memory_pressure | tail -3`，空闲 < 45% 就等。
3. 禁止并行两个 checker；单次重活超 40 分钟没结果就杀，记录原因。

---

## 1. 六个检查器（bin 里那六个可执行）

`$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/` 里：

| 二进制 | 版本 | 吃什么 | 作用 |
|---|---|---|---|
| `leanexport` | lean4export 3.1.0 | `.olean`（经 `lake env`） | **导出器不是检查器**：把目标模块的依赖闭包导成 ndjson |
| `nanoda_bin` | 0.4.19（Rust） | ndjson + JSON 配置 | 独立内核 #1：ammkrn/nanoda_lib，纯 Rust，与 Lean 实现零共享 |
| `con-leche` | —（Rust） | ndjson | 独立内核 #2：带**机器可检证明**的检查器（`--verified` 模式下"接受一个 `False` 定理"被证明不可能） |
| `con-ron` | —（Rust） | ndjson | 独立内核 #3：con-leche 同一套 checker 的 arena 版（u32 handle，无 Arc/引用计数），并带 Aeneas 模型上的证明 |
| `lean4lean` | 内置版本串 `4.35.0-nightly-2026-09-06` | **`.olean`，不吃 ndjson** | 独立内核 #4：Lean 里重写的 Lean 内核（Kha/lean4lean），**另一条路径**（见 §5） |
| `leanchecker` / `leanchecker-paranoid` | 官方 | `.olean` | 官方内核的**独立重放**（非第三方，但是另一份可执行，能抓"编译期被优化掉"的检查） |

辅助：`leantar` 0.1.20 只是 (de)compression 工具，不是检查器。

> 一句话记住分工：**ndjson 三件套 = nanoda / con-leche / con-ron；olean 两件 = lean4lean / leanchecker。**

---

## 2. 命令 1：导出 ndjson

```bash
cd /Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"

/usr/bin/time -l lake env leanexport PvsNP.CollapseExactD0Final \
  > /tmp/pnpverify/target.ndjson 2> /tmp/pnpverify/export.time.err
echo "rc=$?"
```

- **必须** `lake env`。裸跑 `leanexport Module` 会 panic（拿不到 LEAN_PATH / 包配置）。
- 实测（2026-12-04 01:26）：`rc=0`，78 s，2.45 GB，43,199,977 行，peak footprint 126 MiB。
  > 注意：BRIEF 里"740MB～1GB"的估计偏低，实际 2.45 GB，磁盘先留 5 GB。
- 顺带产出依赖闭包：`lake env leanexport` 前先 `lake build PvsNP.CollapseExactD0Final` 确保 olean 是新的（源码改了不重编，导出的是旧证明——这一步会静默骗人）。

---

## 3. 命令 2：nanoda

配置**全文**（`/tmp/pnpverify/nanoda_cfg.json`，实测用过的就是这份）：

```json
{
  "export_file_path": "/tmp/pnpverify/target.ndjson",
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true
}
```

```bash
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
/usr/bin/time -l nanoda_bin /tmp/pnpverify/nanoda_cfg.json \
  > /tmp/pnpverify/nanoda.out 2> /tmp/pnpverify/nanoda.time.err
echo "rc=$?"
```

关键点：
- **没有 CLI 参数**，一切走这个 JSON（nanoda 的设计选择）。
- `nat_extension` / `string_extension` 必须 `true`，否则大整数/字符串字面量直接 `disallowed` 报错。
- `export_file_path` 换成 `"use_stdin": true` 可走 stdin 流式，省一次读盘。
- 可选键：`num_threads`、`print_success_message`、`print_axioms`、`unpermitted_axiom_hard_error`（false＝遇到未许可公理只警告不退出非零；正式验收应设 `true`）、`pp_declars`/`pp_options`（做 pretty-print 对照用）。
- 退出码：0 通过；非 0 失败。峰值 RSS 预期 ~2.3 GB（BRIEF 实测口径），跑前留够内存。

---

## 4. 命令 3：con-leche / con-ron

```bash
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
FILE=/tmp/pnpverify/target.ndjson

# 主检查器（默认就是 --verified，写出来是为了留痕）
/usr/bin/time -l con-leche --verified --jobs=8 --progress=100000 "$FILE"

# 同一套 checker 的 arena 版（独立实现，独立证明）
/usr/bin/time -l con-ron   --verified --jobs=8 --progress=100000 "$FILE"
```

- 退出码（con-ron 帮助里明说"沿用 con-leche 的退出码"）：**0 接受 / 1 拒绝 / 2 拒答(declined) / 3 用法或输入格式错**。验收只认 **0**。
- `--verified` 是默认值，也正是"主定理"所谈论的模式：该模式下 `--verified` 的接受蕴含"流里声明 `False` 定理"不可能（`ConLeche.no_False_declaration` / `ConRon.no_False_declaration`）。
- `--trusted` 关掉证书类检查，**接受结果落在定理之外**，只能当调试用。
- `--no-pins`（只有 con-ron 有）：把 pin 列表置空，**仅测试用**。后果是 `Nat.div`/`Nat.mod` 的流会被 **decline（退出码 2）**；并且按它的帮助文本，"带 `--pins`/`--no-pins` 跑的运行在已证定理之外"。**正式验收不要加。**
- `--no-mark-persistent` 是 con-ron 的 no-op（它根本没有引用计数），加不加一样。
- 内存：`--jobs` 默认每硬件线程一个、上限 16，每 worker 预留 1 GiB 栈，`ulimit -v` 要放开；内存紧张时 `--jobs=4`。
- 无 `timeout` 命令（macOS 没有 GNU timeout），用 `gtimeout` 或自己写 watchdog（B lane 的 `run_nanoda.sh` 就是模板）。

---

## 5. 命令 4：lean4lean（当前**跑不了**，原因已定位）

### 5.1 现状

```bash
$ lean4lean --version
lean4lean found a problem in LeanExport.Json:
failed to read file '.../lib/lean/LeanExport/Json.olean', incompatible header
...（把 toolchain 自带 olean 全部报一遍）
```

注意：它连 **toolchain 自己的 `Lean.olean`/`Init.Core.olean`** 都读不了 → 不是我们的 olean 脏了，是**这个二进制和整套 4.35.0 不认识**。

### 5.2 根因（可复现的三条证据）

```bash
B=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin
strings $B/lean4lean | grep -E '^[0-9a-f]{40}$'                      # c155094f54eab345cca3da867dbd888a34fbf0d2
strings $B/lean4lean | grep -E '^[0-9]+\.[0-9]+\.[0-9]+-nightly'      # 4.35.0-nightly-2026-09-06
lean --githash                                                        # eb6cafb7290e8bd5f2937522d8d804f58f02bafc
md5 -q .../v4.35.0/bin/lean4lean .../v4.37.0-rc1/bin/lean4lean        # 两个 toolchain 里是同一个文件
```

结论：**`lean4lean` 是 2026-09-06 的 nightly（commit `c155094`）编的，我们的 olean 全是 release `v4.35.0`（commit `eb6cafb`）产的。版本串和 githash 双双不等 → 每个 olean 都在头部被拒。** 与文件损坏、lake 配置、路径都无关；把同一二进制放进 v4.37.0-rc1 也一样错（md5 相同，根本没按 toolchain 重编）。

另外一条常被忽略的事实：**lean4lean 不吃 ndjson**。它直接读 `.olean` 并在自己的 search path 里找依赖，所以它不属于 ndjson 三件套那条流水线，而是"另一条腿"：

```bash
# 修好之后大概长这样（先 --help 确认当前用法）
lake env lean4lean PvsNP.CollapseExactD0Final     # 或整个包：lake env lean4lean
```

### 5.3 三条可行路径与成本

| # | 做法 | 成本 | 备注 |
|---|---|---|---|
| A（推荐） | 从源码重编，pin 到本机已装的 v4.35.0 | **5–12 分钟**：`git clone` 1 min + 覆盖 `lean-toolchain` 为 `leanprover/lean4:v4.35.0`（本机已有，不下载）+ `lake build` 3–8 min | lean4lean 不依赖 mathlib，依赖量比 mathlib 小两个数量级；产物 `.lake/build/bin/lean4lean`，用 `lean4lean --version` 自检（此时它应能读自己的 olean） |
| B | 找 prebuilt（GitHub Releases / CI artifact）匹配 v4.35.0 release | **2 分钟**确认 | 有就用；没有就回 A，别耗 |
| C | 不跑 lean4lean | **0** | nanoda + con-leche + con-ron + leanchecker 已覆盖；lean4lean 的边际价值是"第四份、Lean 内自实现的独立内核" |

**反路径（别走）**：把 toolchain 换成 `nightly-2026-09-06` 去迁就这个二进制 —— 那要求 mathlib 整库重编（小时级 + 建缓存），成本比 A 高一到两个数量级。

---

## 6. 五个内核 × 本机状态

| 内核 | 输入 | 本机是否跑通 | 阻塞点 |
|---|---|---|---|
| nanoda_bin 0.4.19 | ndjson | 导出已完成（rc=0），内核检查 01:28 起跑，见 `/tmp/pnpverify/nanoda.log` | 无（等结果）；峰值 ~2.3 GB |
| con-leche | ndjson | 待跑 | 排 heavy 锁（一次只许一个） |
| con-ron | ndjson | 待跑 | 同上；`--no-pins` 只测试用 |
| lean4lean | `.olean` | ❌ | **版本不匹配**：binary=nightly `c155094`，olean=release `eb6cafb`；需按 §5.3-A 重编 |
| leanchecker（官方独立重放） | `.olean` | 待跑 | 需 `PATH` 里有 `lean`（裸跑会 `could not execute external process 'lean'`） |

> 状态截至 2026-12-04 01:30，后续由各 lane 在 `/tmp/pnpverify/RESULT_*.md` 更新；本表只锁"机制"与"阻塞点"。

---

## 7. 通过意味着什么 / 不意味着什么（make.fun 口径）

**通过（某个内核退出码 0）意味着**：`target.ndjson` 这一份导出流，在该内核的重建规则下，每条声明都重新类型检查通过；也就是说——"从空环境出发，按导出给出的定义与证明项，这个定理成立"这件事，**不依赖 Lean 编译器本身的正确性**，只依赖该内核的实现（以及它声明的公理表）。

**不意味着**：
- 不意味着原 `.lean` 源文件没有 `sorry` —— 导出里若有 `sorryAx`，内核会把它当一条公理接受（`permitted_axioms` 里没列它时，nanoda 的 `unpermitted_axiom_hard_error` / `print_axioms` 才是抓它的地方；con-leche/`--verified` 只保证"没声明 `False`"）；
- 不意味着定理"数学上重要/非平凡"——类型检查只核对证明项，不评价命题价值；
- 不意味着 `PSPACE ≠ P` 或任何 P vs NP 断言——本库的定位见 `BARRIER_CLOSEOUT.md`：它形式化的是"哪些手段推不出分离"；
- 不意味着零假设：`PSPACE ⊆ OracleP codeOracle2` 里的 `codeOracle2` 是具体定义，但读定理时要看清它是否带参数化前提（`#print axioms` 只查公理，不查定理里的 `→` 前提）。

一句话：**内核通过 = "这份证明项在另一套规则下也成立"；它买的是"编译器没骗你"，不是"命题是真的/重要的/无前提的"。**

---

## 附：复现这套侦查的最小命令集

```bash
B=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin
lean --version; lean --githash
cat lean-toolchain
xxd -l 96 $B/lib/lean/Lean.olean
$B/con-leche --help | head -5
$B/con-ron --help | sed -n '1,3p'
$B/nanoda_bin --help | head -3
$B/lean4lean --version 2>&1 | head -3     # 预期：incompatible header
```

---

## 实测结果（2026-12-04 凌晨，本机 16 GB / macOS）

目标：`PvsNP.CollapseExactD0Final`（主定理 `pspace_subset_OracleP_unconditional_final`）

| 检查器 | 命令 | 结果 | 耗时 | 峰值内存 |
|---|---|---|---|---|
| leanexport | `lake env leanexport PvsNP.CollapseExactD0Final > target.ndjson` | 2,449,744,673 B / 43,199,977 行，exit 0 | 78 s | 132 MB |
| **con-leche** | `con-leche --jobs=2 target.ndjson` | **accepted 397,993 declarations (--verified)，exit 0** | **161 s** | **1.1 GB** |
| con-ron | `con-ron --no-pins --jobs=2 target.ndjson` | 两次不一致：一次 accepted，一次 declined（`unsupported Nat.div/mod spelling`），均 exit 2 | 9 s（declined 那次） | 3.5 GB |
| nanoda | `nanoda_bin nanoda_cfg.json` | SIGTERM，exit 143；峰值 **17.7 GB**，触发 swap 洪峰 | 1040 s | 17.7 GB |
| leanchecker | `LEAN_PATH=... leanchecker PvsNP.CollapseExactD0Final` | exit 0（无输出即通过） | 2 s | 332 MB |
| lean4lean | 不适用 | 二进制是 2026-09-06 nightly，与 release olean 头不兼容 | — | — |

**结论**：主定理导出文件被 con-leche（独立 Rust graded checker，`--verified` 模式）完整接受 397,993 条声明，exit 0。leanchecker（Lean 内核重放）亦 exit 0。

**已知不可行**：nanoda 在 16 GB 机器上对 2.2 GB 导出需要 17.7 GB，会打爆 swap 并连带网关健康检查超时。要用 nanoda，必须另建不依赖 Mathlib 的 `Verify/` 小模块。

---

## 补充：Mathlib-free 小模块跑通三个内核（2026-12-04 02:15）

`PvsNP/VerifyCore.lean`（无 import，纯 Lean core，3 条算术引理）：
- 导出：336 MB / 645 万行 / 9.5 s
- **nanoda：RC=0，16 s，峰值 786 MB**（提示 `sorryAx` 声明但未使用，按配置跳过）
- **con-leche：RC=0，17 s，accepted 57,922 declarations**
- con-ron：RC=2，`declined: unsupported Nat.div/mod spelling`（它需要 pin 变体，`--no-pins` 不覆盖 Nat.div/mod，属工具限制）
- leanchecker：RC=0

结论：**在本机 16 GB 上，只要目标模块不依赖 Mathlib，nanoda 完全可行**。下一步该把主线关键引理在 core 里重述一遍，让 nanoda 也覆盖真实内容。

### 更正：con-ron 的正确用法（2026-12-04 02:40）
`--no-pins` / `--pins` 都是**测试开关**，帮助文本明确写着：正常跑不需要任何 flag，pin 表嵌在已验证核心里；加 `--no-pins` 会让 `Nat.div/Nat.mod` 流 decline。实测：

| 命令 | 结果 |
|---|---|
| `con-ron --no-pins target.ndjson` | RC=2，declined: unsupported Nat.div/mod spelling（自己造成的） |
| `con-ron target.ndjson` | **RC=0，accepted 397,993 declarations，33 s，峰值 4.27 GB** |
| `con-ron core.ndjson` | RC=0，accepted 57,922 declarations，4 s |

至此主定理导出文件有两个独立 Rust 内核（con-leche、con-ron）双双 RC=0。按 make.fun 的口径，这两个属同一设计的两份实现（con-leche 与 con-ron），加上 Lean 自带内核的独立重放（leanchecker），共三个设计。

### lean4lean：已跑通（2026-12-04 03:00）
不用现成二进制（它是 2026-09-06 nightly，和 release olean 头不兼容）。改成从源码重编，固定到对应版本：

```bash
git clone https://github.com/digama0/lean4lean && cd lean4lean
git checkout b73a4e7          # "chore: bump Lean toolchain to v4.35.0"
lake build lean4lean          # 55 jobs，约 1 分钟
```

实测（LEAN_PATH 指向本仓库 .lake 全部包）：
- `lean4lean PvsNP.VerifyCore` → `checked 3 declarations`，RC=0，3 s
- `lean4lean PvsNP.CollapseExactD0Final` → `checked 18 declarations`，RC=0，7 s，峰值 308 MB

注意口径：lean4lean 只重检**该模块自己声明的 18 条**，依赖模块的 olean 视为可信；con-leche / con-ron 检查的是整份导出（397,993 条，含 Mathlib）。两者覆盖面不同，不能混着说。

## 覆盖扩展（2026-12-04 02:45，两个模块）

| 模块 | con-leche | con-ron | lean4lean（本模块声明） | 耗时 |
|---|---|---|---|---|
| PvsNP.CollapseExactD0Final | ✅ 397,993 | ✅ 397,993 | ✅ 18 条 | 161s / 33s / 7s |
| PvsNP.AlgCollapseUncond | ✅ 390,142 | ✅ 390,142 | ✅ 9 条 | 120s / 35s / 9s |
| PvsNP.SavitchCore | ✅ 389,429 | ✅ 389,429 | ✅ 78 条 | 115s / 35s / 5s |
| PvsNP.ExactPrinter | ✅ 396,396 | ✅ 396,396 | ✅ 18 条 | 120s / 60s / 9s |
| PvsNP.SpaceSim | ✅ 389,845 | ✅ 389,845 | ✅ 109 条 | 125s / 66s / 2s |

- 两内核（con-leche / con-ron）在每个模块上接受的声明条数**逐字相等**，这是交叉验证的核心证据。
- ⚠️ 口径更正：**lean4lean 不是完全独立的内核**。它重放 Lean 自身的类型检查逻辑，只校验"本模块自己声明的"那几条（因为依赖代码被视为可信）。所以正确说法是"olean 级重放"，不能说"第四个独立内核"。
- 真正独立的第三方检查器目前只有 con-leche 与 con-ron（两个独立 K 内核）。
- 公理复查：`collapse_ext_uncond_of_sliceGap`、`upspace_collapse_iff`、`savitch_graph_space`、`reachable_iff_doubling_bdd` 全部只依赖 `[propext, Classical.choice, Quot.sound]`。

**2026-12-04 02:30 追加（ExactPrinter / SpaceSim）**：两模块按同一流程（导出 → `con-leche --jobs=2` → `con-ron --jobs=2`（无 `--no-pins`）→ `LEAN_PATH=... lean4lean`）全绿。`PvsNP.ExactPrinter`：导出 2.43 GB / 4,278.8 万行，con-leche 与 con-ron 各接受 **396,396** 条（120 s / 60 s），lean4lean 重检本模块 18 条；`PvsNP.SpaceSim`：导出 2.35 GB / 4,137.8 万行，两内核各接受 **389,845** 条（125 s / 66 s），lean4lean 重检本模块 109 条。四组 RC 全 0，条数逐字相等，无 decline、无超时、无降级（未动用 `PspaceOracle`/nanoda）。明细见 `/tmp/pnpverify/RESULT_V3.md`。
