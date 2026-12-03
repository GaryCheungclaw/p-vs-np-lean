# CARD L5g · 带布局（config ↔ 一段真带子）与往返互逆

## 0. 交接卡

- 目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`7b5ef8e`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`；缺 olean 用单模块 `lake build PvsNP.xxx`
- 🔴 不许跑全库；🔴 不许通读仓库；🔴 不改已存在文件；🔴 只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件：`PvsNP/TapeLayout.lean`

## 1. 目标（300–450 行，纯函数 + 互逆）

模拟器要在**一条真带子**上放下：被模拟机的左带、读头、右带、当前状态。
本卡只做布局与往返互逆，不造机器。

### 1.1 符号集
```lean
inductive LSym : Type
| data (b : Bool)   -- 被模拟机的 0/1/blank 编码
| markL | markH | markR | markS   -- 左端 / 头 / 右端 / 状态区 分隔
| st (n : ℕ)        -- 状态区内容
```
`data` 里 blank 的编码自己定（例如 `data false` = 0、`data true` = 1、blank 用 `markB` 或 none，写清）。

### 1.2 编码
```lean
def encode (c : XCfg) : List LSym
-- 建议顺序：[markL] ++ 左带(远→近) ++ [markH] ++ 头符号 ++ [markR] ++ 右带(近→远) ++ [markS] ++ 状态区
def decode (l : List LSym) : Option XCfg
```

### 1.3 主定理
```lean
theorem decode_encode (c : XCfg) : decode (encode c) = some c
theorem encode_injective : Function.Injective encode
```
（若解码在某类畸形输入上必须失败，写 `decode_encode` + `encode_inj` 即可，不用证 `decode` 全定义域）

### 1.4 边界
- 左右带为空时仍要能唯一解码（`[]` 情形单独给引理）
- 记号不冲突：`data` 与 `mark*` 互不相等（`DecidableEq` + 具体引理）
- 单格往返：`decode (encode c) = some c` 对 `c.left = []` / `c.right = []` 两种极端都有实例（`example` 或 `decide` 小测）

### 1.5 不做
- 🔴 不造机器、不证「机器能维护布局」
- 🔴 不引新 axiom；不用 `native_decide`（小测用 `decide`/`rfl`）

## 2. 判据
- 单文件 `lake env lean` + `lake build PvsNP.TapeLayout` 均 EXIT=0，零 error / 零 warning
- 零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 3. 节奏
- 每 10 分钟 commit（只 add 自己的文件）

## 4. 报告（≤ 25 行）
`LSym` 形状、`encode` 顺序、空带两种极端怎么处理、commit、行数、定理名、EXIT、公理表。
