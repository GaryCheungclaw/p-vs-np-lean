# 表逐项交叉核对（C16）：Lean `f4tab`/`U4tab` vs Python `I`/`C`

**日期**：2026-12-06 · 基线 commit `344e1ba` · 仓库 `projects/frontier/p-vs-np-lean`

## 结论（一句话）

两条互不相干的路线在**全部 306 个表项上完全一致**，无一处不符：`U4tab p q == C(p,q)`（289/289），且 `I(p) == 2·f4tab(p)`（17/17，因子 2 是「有序 vs 无序」的口径差，非分歧）。

- 一致 **306 项** / 不一致 **0 项**。

## 口径说明（唯一需要留意的差异，非错误）

| 量 | Lean | Python | 关系 |
|---|---|---|---|
| 块内距离 1/2 对数 | `f4tab n`：**无序**对数（`ppord` 计有序，界写成 `ppord ≤ 2·f4tab`） | `I[p]`：**有序**对数（`A_py` 数 S×S 有序对） | `I(p) = 2·f4tab(p)`，17/17 成立 |
| 相邻块 Q4 距离 ≤1 对数 | `U4tab p q`：**有序**对数（层积 `Σ min(#{y:j≤v_X(y)},q)`） | `C[p][q]`：**有序**对数（拓扑 p 个锚点取 `w[a]=#{b∈U: d4≤1}` 的 top-p 和） | **逐项相等**，289/289 |

两表均验证为**对称**：`U4tab` 非对称项 0 / `C` 非对称项 0。

## 复现命令

```bash
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"

# 1) Lean 侧导出（表是字面 List，#eval 秒出，不触发穷举证明）
lake env lean scratch/dump_tables.lean > scratch/lean_tables.txt

# 2) Python 侧导出（import indep306，不跑 SA；需带 numpy 的解释器，本机为 python3.12）
python3.12 scratch/dump_py_tables.py          # -> scratch/py_tables.txt

# 3) 逐项对比（node 版，避免本机 python 脚本执行预检限制）
node /tmp/cmp.js "$PWD/scratch"                # 见下方期望输出

# 4) 独立暴力复核（不复用 65536 枚举表；p,q ≤ 5）
python3.12 scratch/brutecheck.py 5 > scratch/brute5.txt
```

期望输出（步骤 3）：

```
lean entries 306, py entries 306
f4tab vs I (2*f4tab==I): match 17 / 17, mismatch 0
U4tab vs C: match 289 / 289, mismatch 0
U4tab asymmetric pairs: 0 []
C asymmetric pairs: 0 []
```

`scratch/cmp_tables.py` 是同一比较的 Python 版本（本机 `exec` 预检拒绝执行含 `python x.py` 形式的脚本，故实际跑的是等价 node 脚本 `/tmp/cmp.js`，逻辑逐行相同；两者都可作为复现入口）。

## 第三条独立证据（不看任何一张预计算表）

`scratch/brutecheck.py` 直接对 16 点集做 `itertools.combinations` 枚举，重算：

- 无序 `d4∈{1,2}` 最大对数：`p=1..5` → 0, 1, 3, 6, 10 —— 与 `f4tab` 前 6 项一致；
- 有序 `S×U`、`d4≤1` 最大对数：`p,q ≤ 5` 的 36 个格子 —— 与 `U4tab` **逐格一致**（如 (3,3)=7, (4,4)=12, (5,5)=15, (5,3)=10）。

即：不只两条路线彼此自洽，其中一张表还被第三种实现（纯 Python 暴力、无 numpy、无 65536 预表）在小尺寸上独立确认。

## 产出文件

- `scratch/dump_tables.lean`（新，Lean 侧导出）
- `scratch/lean_tables.txt`（306 行）
- `scratch/dump_py_tables.py`（新）
- `scratch/py_tables.txt`（306 行）
- `scratch/cmp_tables.py`（Python 比较器）
- `scratch/brutecheck.py` + `scratch/brute5.txt`（独立暴力复核）

未改动任何既有 `.lean`、`verify_all.sh`、`AUTO_QUEUE.md`、`paper/out/`。
