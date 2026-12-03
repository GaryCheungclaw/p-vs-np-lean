# CARD L7ab · 表遍历机 `scanTableV3TM`（逐项比对直到命中或表尾）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/ScanTableV3TM.lean`

## 1. 缺口
`MatchScanTM` 只比对**一项**。真实 `stepTM` 要「逐项比对，命中就停，到表尾就 reject」。
本卡先把**控制流**立起来：循环结构 + 表尾判定，**比对可以先留成一个孔**（见 §3）。

## 2. 任务（250–350 行）

```lean
def scanTableV3TM (k m : ℕ) : TM (Fin (…)) (Option V3Sym)
```
- `m` = 表项数（机器参数，编译期常量；先用 `m` 具体小值验证，再看能否做成参数）
- 状态要带**已扫项数**（记在状态里，不许用 `List`）
- 每项：跳到项首 → 比对（可调 `MatchScanTM` 或留孔）→ 命中就 accept，不符就跳过 `5(k+1)` 格
- 扫满 `m` 项仍不中 ⇒ reject

### 2.1 最小可交付（15 分钟内更可能做到的）
1. 循环骨架：`scanTable_step`（单步）、`scanTable_wf`
2. **带项计数**的不变量：`ctr` 单调增，满 `m` 时进 reject
3. `scanTable_reject_full`：m 项全不符 ⇒ reject，步数 = `m * (每项代价) + 常数`
4. 若时间够：命中路径 `scanTable_accept_hit`

## 3. 允许留孔（明确写进文件头）
- 比对交给 `MatchScanTM`，若接不上就写清接不上的原因（入口形态差在哪），**不许 sorry 假完**

## 4. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态不许 `List`

## 5. 判据
单文件 `lake env lean` + `lake build PvsNP.ScanTableV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 6. 报告（≤ 15 行）
循环骨架成没成（首句必答）、每项代价公式、命中路径成没成、commit、行数、EXIT、公理表、孔在哪。
