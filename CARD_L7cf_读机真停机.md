# CARD L7cf · 读机的 accept 也要真（三槽非零时也得能停）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/Read3Accept.lean`

## 缺口（`f15febd` 原文）
> `read3FixedTM.accept = accQf` 三槽恒 0，`phDone` 末态带真值 ⇒ **末态不 halted**；
> 已证 `read_all_not_halted`（`q' % 2^k ≠ 0` 时）。
> 「三值到位且停机」需下游改 accept 状态。

## 为什么必须修
跟 `stepV2` 那条是同一个病：**accept 写死成一个固定构型，而真实出口带值**。
结果就是「跑完了但没停」，下游没法判。今天已经栽过一次（`AUDIT_ACCEPT_20261202.md`），不能再留。

## 任务（150–250 行）
**不改 `Read3Fixed.lean`**，在新文件里做：
1. 读机变体 `read3AccTM`：`Ph` 加 `phHalt`，`phDone` 完成后一步跃迁到 `phHalt`
2. `accept := ⟨phHalt, 任意⟩`（**或**改判定口径：`IsReadDone cfg := cfg.state 是 phHalt/接近态`）
3. `read_all_halted`：三值到位**且** `TM.halted`
4. 步数 = `7k+10 + 1`（若不是，写实际）
5. 顺带：如果 `read3Fixed_q`/`_qa` 那两条也需要同样处理，说明要不要同步

### 硬要求
- **先判断该改 accept 还是改判定口径**（跟 `stepV2Decide` 的选择保持一致：那边选了出口构型）
- 若决定走「出口构型」路线，就给一个 `IsReadDone` 谓词 + 证它在末态成立、别处不成立
- 别硬做 250 行，做不到就交第 1、3 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.Read3Accept` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
选了哪条路线（首句 + 理由）、`read_all_halted` 成没成、步数、commit、行数、EXIT、公理表。
