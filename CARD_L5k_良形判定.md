# CARD L5k · 布局良形判定（`decode` 的值域刻画）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，HEAD `b2b3d13`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件 `PvsNP/LayoutInv.lean`

## 1. 依赖
`TapeL5g.lean`：`LSym`、`encode`、`decode`、`decode_encode`、`encode_injective`

## 2. 任务（250–400 行）
把 `decode` 的**值域**刻画成一个可判定的谓词，让后面机器能说「带子仍是良形」。

```lean
def WF (l : List LSym) : Prop := (decode l).isSome
-- 或者更结构化的 Rec 谓词，你自己选（要求：可判定、能证明下面的引理）
```

### 2.1 定理
- `wf_encode`：`WF (encode c)`（所有合法配置的编码都良形，空带两种极端也要有）
- `wf_decode_decode_encode`：`decode l = some c → l = encode c`（值域就是编码的像）
- `decode_none_iff`：`decode l = none ↔ ¬ WF l`
- `wf_app_markL`（可选）：布局前后接无关符号会破坏良形（说明边界唯一）
- 判定实例：`Decidable (WF l)` + 两个 `decide` 小测（良形一条 / 畸形一条）

### 2.2 禁止
不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.LayoutInv` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
WF 的定义形式（为何可判定）、定理名、commit、行数、EXIT、公理表。
