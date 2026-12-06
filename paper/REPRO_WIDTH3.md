# 从零复现：6-cube 25 点链（`Width3Capacity7*`）

目标：干净 Mac（arm64，≥16 GB 内存，≥25 GB 空闲磁盘）从 `git clone` 开始，独立得到与本机一致的结论：
`T ⊆ {0..63}`、`#T = 25` 时，Hamming 距离 1 或 2 的**有序**点数 ≤ **306**（可达）、**无序**点数 ≤ **153** 且 **< 158**。

基线：commit `344e1ba2c62f85a029fa3642d9600f344a382e6b`（2026-12-06 23:25）；下文数字均在此 commit 重数/重跑过，与文件不符处已在 §3、§8 注明。

## 1. 环境（实测）

```bash
git clone <repo-url> p-vs-np-lean && cd p-vs-np-lean
cat lean-toolchain          # leanprover/lean4:v4.35.0
grep -A2 '"name": "mathlib"' lake-manifest.json | grep rev
# rev 56a005855ea17e0b0958f73ec801ae140b0a1679（lakefile 里写的是 tag v4.35.0）

# 装 elan（Lean 版本管理器），再按 lockfile 装工具链
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$(cat lean-toolchain)"

# 拉 Mathlib 预编译缓存（不重编 Mathlib 源码）
lake exe cache get
```

| 项 | 本机实测 |
|---|---|
| Lean | `v4.35.0` |
| Mathlib | `56a00585…`（manifest 锁定） |
| `lake exe cache get` | **未从零重测**；按 Mathlib 体量经验值 5–15 分钟（看网络），下载数 GB |
| 解压后 Mathlib `.lake` | **8.0 GB**（`du -sh .lake/packages/mathlib/.lake`） |
| 本仓 `.lake` 合计 | **14 GB**（`build` 5.3 GB + `packages` 8.6 GB） |
| 缓存后首次编译本链 | ≈5 分钟（见 §2） |

只复现这条链**不需要**跑全库 `lake build`：`PvsNP/ReadsWithinTheorem.lean` 单文件峰值约 9.9 GB，是全库唯一内存炸弹，本链不 import 它。

## 2. 快路：核心门（7 条，推荐先跑）

```bash
grep -c '^  Width3Capacity7' verify_core_width3.sh   # 应为 7
bash verify_core_width3.sh
```

预期输出 `7 passed, 0 failed`；清单按 import 依赖排序：`Tables → Extremal → Assembly → Witness310 → Exact → Cor158 → Summary`。

- 空载约 **5 分钟**；有并发编译时实测 **510s（≈8.5 分钟）**。
- `Width3Capacity7Tables` 是最重的一条：空载 **216s**，并发时 **405s**，所以脚本给它单独
  放宽到 `LIMIT_Tables=600`，其余 `LIMIT=400`。
- 任何一条失败，脚本打印前 3 条错误并 `exit 1`，不会继续。

## 3. 全路：`verify_all.sh`（清单实际 152 条）

```bash
# 自己数清单，别信注释
bash -c 'eval "$(sed -n "/^FILES=(/,/^)/p" verify_all.sh)"; echo ${#FILES[@]}'
# → 152（每个名字都对应真实存在的 PvsNP/<name>.lean，无重复；2026-12-06 23:35 awk 实测）
bash verify_all.sh
```

**如实说明**：脚本头部注释与 `FILES` 数组现在一致，均为 **152 条**（2026-12-07 00:10 awk 实测）。
152 条**没有**做过全量复跑；最近几次全量记录是：

| 清单条数 | 结果 | 耗时 |
|---|---|---|
| 117 / 120 / 129 | 各有记录：117→936s；120→1177s；129→**1358s**（`/tmp/verify_all_129.log`） | 均 0 failed |
| 141 | 未全量复跑（当时计数；现为 143） | — |
| 152 | **未全量复跑** | 预估 25–27 分钟 |

单条上限 `LIMIT=600`，`Width3Capacity7Tables` 为 `LIMIT_Tables=900`。

## 4. 在 GitHub 上复现（本机跑不动的那部分）

**为什么**：`PvsNP/ReadsWithinTheorem.lean` 单文件峰值 **9.9 GB**。8-face 系列每条 3.8–5.5 GB。本机只有 16 GB，跑起来直接打到交换，还会把网关挤崩。2026-12-06 出过真实事故，网关重启，几条跑了八小时的子线一起被掐死。GitHub runner 一次性给 16 GB 内存，跑炸了不伤本机，是这几条重路的唯一现实跑法。

全库现状（2026-12-06 口径）：清单 **152 条**，定理 **2807 条**（theorem 2300 + lemma 507，`scripts/count_theorems.py` 数的）。

**手动派一条**（逐字可复制）：

```bash
gh workflow run 441895673 -R GaryCheungclaw/p-vs-np-lean -f target="PvsNP.ReadsWithinTheorem"
```

`441895673` 是 workflow `lean-build` 的 ID（`.github/workflows/lean.yml`）。`target` 填模块名，一次跑一个。

看结果：

```bash
gh run list -R GaryCheungclaw/p-vs-np-lean --limit 5
```

**两个坑**：

1. 不带 `-R` 会打到 `origin`，也就是别人 fork 的 `neardws/p-vs-np-lean`，结果是 404。`-R` 必须写全 `GaryCheungclaw/p-vs-np-lean`。
2. CI 缓存命中时日志打 `Replayed`，不是重新编译。想真验证，得先改文件内容再推。`touch` 改时间戳不算，缓存键看的是内容哈希。

**自动化**：`tools/ci_pump.sh` 每 20 分钟跑一次，读 `ci/CI_QUEUE.txt`。GitHub 上有 run 在跑就不派，闲了按指针取下一个 target 派出去，跑完一轮指针回到开头。这是「GitHub 也要自动一直跑，像子对话一样」的落实（2026-12-06 23:55 定）。

**已验证的事实**：

| run | 目标 | 结果 |
|---|---|---|
| `47668466427` | `PvsNP.ReadsWithinTheorem` | success |
| `47667621381` | push 触发的全库 build | success，12–13 分钟 |
| `47668267810` | push 触发的全库 build | success，12–13 分钟 |

## 5. 定理引用点（文件:行区间）

| 结论 | 文件 | 行 |
|---|---|---|
| `width3_25_exact`（单点入口，四条合取） | `PvsNP/Width3Capacity7Summary.lean` | 41–52（合取体 42–45） |
| `assembly_25_le_310`（有序 ≤310） | `PvsNP/Width3Capacity7Assembly.lean` | 522–586 |
| `assembly_25_le_306`（≤306，主上界） | `PvsNP/Width3Capacity7Exact.lean` | 348–515 |
| `witness306`（306 可达） | `PvsNP/Width3Capacity7Exact.lean` | 519–533 |
| `exact_max_306`（上界 + 见证） | `PvsNP/Width3Capacity7Exact.lean` | 535–544 |
| `card_le_306` | `PvsNP/Width3Capacity7No307.lean` | 37–40 |
| `no_307` / `no_308` / `no_309` | `PvsNP/Width3Capacity7No307.lean` | 42–46 / 48–52 / 54–58 |
| `not_310`（310 不可达） | `PvsNP/Width3Capacity7No307.lean` | 60–64 |
| `no_value_above_306` | `PvsNP/Width3Capacity7No307.lean` | 69–74 |
| `partition_complete`（2588+28 无漏组） | `PvsNP/Width3Capacity7Coverage.lean` | 27–38 |
| `unordered_le_153` | `PvsNP/Width3Capacity7Cor158.lean` | 136–142 |
| `lt_158`（无序 <158） | `PvsNP/Width3Capacity7Cor158.lean` | 144–149 |
| `exact_max_153`（153 紧） | `PvsNP/Width3Capacity7Cor158.lean` | 167–172 |

表定义：`f4tab` / `U4tab` 在 `PvsNP/Width3Capacity7Tables.lean:66 / 88`；
按类表 `wtab/dtab/rtab` 在 `PvsNP/Width3Capacity7Exact.lean:85 / 87 / 89`。

## 6. 预期数字（全部本机复核）

| 量 | 值 | 怎么核 |
|---|---|---|
| 有序点数上界 | **306** | `exact_max_306.1` |
| 有序点数可达值 | **306**（`T306 = {0,…,24}`） | `witness306` |
| 无序点数上界 | **153** | `unordered_le_153` |
| 无序点数严格界 | **< 158**（153 与 158 差 **5**） | `lt_158` |
| 块大小四元组总数 | **2616** | `p_i ∈ [0,16]`、Σ=25 的枚举；Lean `#eval` 与 Python 各数一遍 |
| 粗界支 / 细化支 / 没落支 | **2588 / 28 / 0** | 28 = 20 组 `arithF=310` + 8 组 `=308`；`partition_complete` + `#eval` |
| 310 | **算术上界，不可达** | `not_310`；307/308/309 亦不可达（`No307`） |

> 注意区分：**310 是分块算术式的最大值，不是可达点数**；真实最大值是 306。

## 7. 信任基（别写成「无公理」）

```bash
cat > /tmp/w3ax.lean <<'EOF'
import PvsNP.Width3Capacity7Summary
#print axioms PvsNP.Width3Capacity7Summary.width3_25_exact
EOF
lake env lean /tmp/w3ax.lean
```

本机输出共 **24 条**：内核 `propext / Classical.choice / Quot.sound` 3 条，加
`native_decide` 生成的私有公理 `…_native.native_decide.ax_1_1` **20 条**（2026-12-07 01:10 `#print axioms` 实测）
（`Width3Capacity7Asm` 8 + `Width3Capacity7Exact` 9 + `Width3Capacity7Tab` 3 +
`Width3Capacity7Witness310` 1）。

- 这些是**编译器求值信任**，不是数学公理，但也不是「零信任」；论文引用时必须如实标注。
- `sorry`：`PvsNP/*.lean` 源码中没有真正的 `sorry`/`admit`（grep 命中全是文件头注释）。
- `PvsNP/Main.lean` 现在**没有** `P_ne_NP`：占位已于 `89a90ec` 删除（无 importer）。仓库**不声称**证明 P ≠ NP。

## 8. 常见坑（都是实际踩过的）

1. **`lake env lean` 报「绿」可能是旧 `.olean` 在顶班**：它只 elaboration 当前文件，依赖用磁盘旧 olean。
   改了上游要 `lake build PvsNP.<模块>`，或删 `.lake/build/lib/lean/PvsNP/<模块>.olean*` 再跑。
2. **并发编译会让 Tables 从 216s 涨到 405s**，所以单文件限时 900s；手动跑别用 300s 掐它。
3. **`Finset.sum_product` 在这版 Mathlib 是 uncurried 的**（吃 `f : α × β → M`）。
   本仓代码用的是 `Finset.sum_product'`（curried，`f : α → β → M`），见
   `Width3Capacity7Extremal.lean:65`、`Width3Capacity7Assembly.lean:93`。照抄旧版 Mathlib
   写法会报 application type mismatch。
4. **不要跑裸 `lake build`**：全库会拉进 `ReadsWithinTheorem`（9.9 GB）。
5. **`verify_all.sh` 头注释的历史数字已过期**，实际 152；引用「全绿」时以自己的运行输出为准。
6. **不要 `cp -r .lake`**：本机 14 GB，其中 `.lake/build/ir` 独占 4.4 GB；多份拷贝会塞满盘。

## 9. 一分钟自检清单

```bash
git log -1 --format=%h                      # □ 344e1ba
lake build PvsNP.Width3Capacity7Summary     # □ exit 0
bash verify_core_width3.sh                  # □ 7 passed, 0 failed
grep -c '^  Width3Capacity7' verify_core_width3.sh   # □ 7
bash -c 'eval "$(sed -n "/^FILES=(/,/^)/p" verify_all.sh)"; echo ${#FILES[@]}'  # □ 152
lake env lean /tmp/w3ax.lean | wc -l         # □ 输出含 20 条 ax_* + 3 条内核
```

再补两条人工确认：

- □ `#print axioms` 里除 `propext/Classical.choice/Quot.sound` 外**只有** `_native.native_decide.ax_*`；
- □ `grep -rEn ':= *by +sorry|^[[:space:]]*sorry[[:space:]]*$' PvsNP/*.lean` 无输出（`Main.lean:6` 的 `:= sorry` 只在注释里）。
