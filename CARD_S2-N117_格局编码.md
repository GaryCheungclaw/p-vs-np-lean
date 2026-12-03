# CARD S2-N117 · 格局编码：把 `Cfg` 单射进 `ℕ`（Savitch 抬升的第三块拼图）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`5dbb9ff`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景：Savitch 抬升缺三块

| 块 | 状态 |
|---|---|
| 二分可达性（图论核心） | ✅ `SavitchCore.lean`（N111） |
| 非确定性机器语法 | 🔄 `NondetTM.lean`（N116 在写） |
| **格局编码 `Cfg → ℕ`（单射 + 有界）** | ❌ **本卡** |

`SavitchCore.reachable_iff_doubling_bdd` 需要 `hbound : ∀ a b, b ∈ adj a → b < n`，
也就是「编码后的格局编号有上界」。没有编码就没这个界，Savitch 抬不上去。

## 2. 任务：新建 `PvsNP/CfgCode.lean`（250–400 行）

### ① 参数化的编码（不做哥德尔配对数论，用最朴素的）
假设字母表与状态都已编号：
```lean
variable {Q Γ : Type} [Fintype Q] [Fintype Γ]
-- 用 Fintype.equivFin 拿到编号，不必手写
def encSym (a : Γ) : ℕ := (Fintype.equivFin Γ a).val
def encState (q : Q) : ℕ := (Fintype.equivFin Q q).val
```

格局编码用「左带 + 头 + 右带」的定长块拼接：
```lean
def encCfg (c : Cfg Q Γ) : ℕ := …     -- 你需要定一个明确的拼接方案（长度前缀或定长块）
```
要求 **`encCfg` 是单射**，并给出：
```lean
theorem encCfg_injective : Function.Injective encCfg
theorem encCfg_bound (hQ : Fintype.card Q ≤ nQ) (hΓ : Fintype.card Γ ≤ nΓ) (hsp : 带子总长 ≤ nS) :
    encCfg c < 2 ^ (…显式指数…)      -- 把界写成 nQ/nΓ/nS 的显式函数
```
界必须是**显式**的（给出指数里的确切式子），不许写「存在某个 `N`」。

### ② 解码（只需「够用」的解码）
```lean
def decCfg (k : ℕ) : Option (Cfg Q Γ)
theorem decCfg_encCfg (c) : decCfg (encCfg c) = some c
```
不需要 `decCfg (encCfg c) = c` 之外的任何性质。

### ③ 接 `SavitchCore`（这是本卡的验收点）
```lean
theorem cfgAdj_bound (M : NTM Q Γ) … :
    ∀ a b, b ∈ cfgAdj M … a → b < 2 ^ (…同一式子…)
```
（`cfgAdj` 在 `NondetTM.lean` 里，若 N116 还没落盘，**先用你自己文件里定义的 local 版本**，
并在汇报里说明；落盘后再由我这条线接。）

### ④ 诚实登记
文件头写：本文件只做编码，**不含** Savitch 空间模拟，**不含** `NP ⊆ PSPACE` 的声称。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/CfgCode.lean`；不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件（N112/N115/N116 正在写别的文件）
- 只跑 `~/.elan/bin/lake env lean PvsNP/CfgCode.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- ⚠️ 需要 `Fintype`/`Finset` 的引理时，用 `#check` 现查名字，**不许凭记忆写引理名**（今天已经有过两次引理名写错）

## 4. 形状别信我（今天第 15 次）

边界：`Q` 或 `Γ` 为空（`Fintype.card = 0`，此时 `encSym` 无定义域——要么加 `Nonempty` 前提，要么承认这条不适用）；
带子全空（`left = []`, `right = []`）；单格带子。
这三处必须 `/tmp` 先试。

## 5. 汇报格式

1. commit + 行数
2. `encCfg` 的实际方案（一句话） + `encCfg_injective` 签名
3. `encCfg_bound` 的**显式指数式子**
4. `decCfg_encCfg` 签名
5. ③ 接上了没有；没接上，为什么（`NondetTM` 是否已落盘）
6. lean 退出码 + 三个边界自检
7. 一句话：Savitch 抬升现在还差什么
