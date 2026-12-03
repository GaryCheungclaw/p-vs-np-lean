# CARD S2-N125 · 空间账算术：`Cfg.space` 与 `doublingSpace` 的桥

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`0fe1f07`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景（N117 亲口留下的缺口）

N117 的 `CfgCode.lean` 证了 `encCfg c < 2 ^ (nQ * ((2*(nΓ+1)) ^ nS + 1))`，
但**没写**「`log₂` 这个界 = `O(nS log nΓ + log nQ)`」这笔账。没有它，
`SavitchCore.doublingSpace` 的 `O(k log n)` 就接不上编码后的 `n`。

本卡**只做算术**，不写机器、不碰语义。

## 2. 任务：新建 `PvsNP/SpaceAccounting.lean`（200–350 行）

### ① 带子用量
```lean
def Cfg.space (c : Cfg Q Γ) : ℕ := c.left.length + c.right.length + 1
```
（若 `Cfg` 已有类似定义就复用，不新造。）

### ② 编码位数上界（核心）
```lean
theorem log2_encCfg_bound {nQ nΓ nS : ℕ} (c : Cfg Q Γ)
    (hQ : Fintype.card Q ≤ nQ) (hΓ : Fintype.card Γ ≤ nΓ) (hS : c.space ≤ nS) :
    Nat.log2 (encCfg c) ≤ nQ * (nS * (Nat.log2 (2 * (nΓ + 1)) + 1) + 1) + 1
```
（形状按实际能证的写；目标是把 `log₂` 压到 `nQ · nS · log nΓ` 这种显式式子上。）

### ③ 与 `doublingSpace` 拼起来
```lean
theorem doublingSpace_le_of_enc (k nQ nΓ nS : ℕ) … :
    doublingSpace k (encCfg c + 1) ≤ 4 * (k+1) * (Nat.log2 (…上界…) + 2)
```
目的：**让「Savitch 的空间 = O(k · log²(编码长度))」这句话有一个可机检的算术版本**。

### ④ 诚实登记
文件头写：本文件只是**算术**，不含机器；`O(...)` 的常数来自 `doublingSpace` 的显式定义，
不是手挥。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/SpaceAccounting.lean`；不改任何已存在文件（N122/N123/N124 在写别的）
- 单独一次 commit；只 `git add` 自己那个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/SpaceAccounting.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- 引理名 `#check` 现查（`Nat.log2` 一族在 Mathlib 里名字很偏）

## 4. 形状别信我（今天第 19 次）

边界：`nS = 0`（带子至少 1 格，`Cfg.space ≥ 1`，注意别让自己写出 `nS = 0` 的矛盾情形）、
`nΓ = 0`（空字母表，`2*(0+1) = 2`）、`nQ = 0`、`encCfg c = 0`（`log₂ 0 = 0`，小心）。
`Nat.log2` 对 `0` 的行为先 `/tmp` 试清楚。

## 5. 汇报格式

1. commit + 行数
2. ② 的实际签名
3. ③ 的实际签名
4. 常数：`log₂` 界里的显式常数是多少
5. lean 退出码 + 四个边界自检
6. 一句话：这笔账现在能不能支撑「O(k·log²n)」的说法
