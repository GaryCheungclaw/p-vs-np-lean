# CARD L5s · 布局 v2（就地标记头，挪头不用搬带子）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`TapeL5g.lean`/`LayoutInv.lean` 保持原样）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 新文件 `PvsNP/TapeV2.lean`

## 1. 背景（L5q 施工图结论）
现布局 `markL · 左带 · markH · 头符号 · markR · 右带 · markS · 状态区`：头标记与头符号分居两格，
每挪一格要把整段左带搬一次（Θ(n)），有限控制做不到。
**改法**：把头信息**就地标在格子上**，左带反序存放。

## 2. 任务（300–450 行）

### 2.1 符号
```lean
inductive V2Sym
| d (n : ℕ)        -- 普通数据格
| hd (n : ℕ)       -- 头所在格，载荷 = 该格符号
| start | endCfg | endSt   -- 左端 / 配置区结束 / 状态区结束
```
（名字随你，语义必须满足：**头上只有一格，且它自己带载荷**）

### 2.2 编码
顺序：`start · 左带(近→远，即原 left 直接顺序) · hd x · 右带(近→远) · endCfg · 状态区 · endSt`
- 关键点：`hd` 就是位置本身，挪头 = 把 `hd x` 和邻居 `d y` 换成 `d x` 与 `hd y`（**同格改写，不搬带子**）

### 2.3 定理
- `decodeV2_encodeV2`：往返互逆
- `encodeV2_injective`
- `encodeV2_length`：长度公式
- `wfV2_encode` / `wfV2_iff_exists`：良形判定与值域刻画（照 `LayoutInv.lean` 的写法）
- **挪头语义引理（核心）**：`shiftLeft_cells` / `shiftRight_cells`
  —— 只对「`hd x` 与相邻 `d y`」这一对做同格改写，证明改写后解码出的配置正好是头左移/右移一格，且**长度不变、其它格逐字不变**
  （这类引理可以纯 `List` 操作写，不必造 TM）

### 2.4 禁止
不造 TM；不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.TapeV2` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
符号表、编码顺序、`shiftLeft_cells` 的确切形式、「长度不变」怎么证、commit、行数、EXIT、公理表。
