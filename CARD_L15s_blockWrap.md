# CARD L15s — 块宽溢出必须归零，不许饱和

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/BlockWrap.lean`（唯一可写文件）

## 背景
L15n 只证了取模关系（`wrap w k = k % 2^w`，`k < 2^w` 时不丢信息）。但「跑到第 2^w 圈会**绕回 0**而不是停在最大值」这件事没有一般性定理，真机上只做过 `16 % 16 = 0` 这一个点。

## 要做
1. `wrap_succ`：`wrap w (k+1) = (wrap w k + 1) % 2^w`
2. `wrap_at_cap`：`0 < w → wrap w (2^w) = 0`
3. `wrap_after_cap`：`0 < w → wrap w (2^w + j) = j % 2^w`（绕回后继续按模走）
4. `not_saturating`：`0 < w → ∃ k, k < 2^w ∧ wrap w k = 2^w - 1 ∧ wrap w (k+1) = 0`（顶到最大值后**下一步就归零**，不是停住）
5. `wrap_periodic`：`0 < w → wrap w (k + 2^w) = wrap w k`（周期 = 2^w）
6. 真机对照只做 `#eval`：`w=4` 时 `16→0`、`17→1`、`32→0`；并证 `(16:ℕ) ≠ 0`（别把取模结果和数本身混了）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/BlockWrap.lean`，不改任何已有文件
- 只 `git add PvsNP/BlockWrap.lean`，严禁 `git add -A`
- 只跑 `lake env lean PvsNP/BlockWrap.lean` + `lake build PvsNP.BlockWrap`，不跑全库
- 零 sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- 编译过就立刻 commit（先 commit 再写报告）
- commit message：`L15s 块宽绕回: cap归零+周期+不饱和+真机16→0; 数字16≠0; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤8 行）
绕回归零证成没有｜周期证成没有｜饱和否定怎么写的｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
