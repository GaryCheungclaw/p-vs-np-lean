# E18 · tail-tolerant 入口（`polyEvalTail_run` / `streamEndTail_run` / `seamThenEval_run`）

新文件：`PvsNP/EvalTail.lean`（**不动**任何已存在 `.lean`）。
验证：`lake env lean PvsNP/EvalTail.lean` → `EXIT=0`；零 sorry / 零 admit；
`#print axioms` 三条全是 `[propext, Quot.sound]`。

## 1. 成了什么

| 定理 | 内容 | 前提 |
|---|---|---|
| `scan_list_tail` | 扫过 `{hw,hx}` 流 `l`、见一格 `hz` 即 accept，**尾巴 `T` 原封不动**：`run (|l|+2) (cfH 0 L (l ++ (hz :: T))) = cfH 9 (hz :: l.reverse ++ L) T` | 无（除 `l` 只含 hw/hx） |
| **`streamEndTail_run`** | `roundIn` 形 + 任意尾巴：入口 `cfH 0 L (hw^a ++ hx :: hw^n ++ [hz] ++ T)` → `a+n+3` 步 → `cfH 9 (hz :: hw^n ++ hx :: hw^a ++ L) T` | **无附加前提**（`T : List ΓH` 任意） |
| `streamEndTail_run_nil` | `T=[]` 时就是 `roundIn`（对账 E17 §3 的截断） | 无 |
| **`polyEvalTail_run`** | 迭代 + 收尾的尾巴保持接口：出口带子显式 `… ++ (hzPrefix ++ L')` + **右带 = `T`**，自动 accept，步数 `iterStepsFK + (accFK + n + 3)`（`arbSteps` 的等式 `rfl`） | 一条 `hIter`（见 §2） |
| **`seamThenEval_run`** | `seamSh_run ▸ polyEvalTail_run`：E 侧接缝入口 → `ns + 2*mb + 9` 步 → 尾巴入口（`a=1, n=mb+1, T=hw::r, L'=hw^{ns} ++ (hz::L)`）→ 迭代 → 收尾 → 接受，出口带子逐字含 `hw::r` | 同 `hIter`（`n := mb+1`） |

**关键结论**：`seamSh_run` 的出口正好是 `roundInT 1 (mb+1) L' (hw::r)` —— 也就是
「`roundIn` 形 + 一格 `hw` 起头的尾巴」。收尾相（`streamEnd`）**天然吃尾巴**：
状态 `0` 只认 `{hw,hx}`，遇第一个 `hz` 转状态 `1`，下一步 `(9,g,stay)` 直接 halt，
**从不看 `hz` 右边那一格的值**，所以 `T` 逐字带到终点。这条是无条件真定理。

## 2. 🔴 迭代段**不吃**尾巴（实测，精确账）

`hIter` 不是省事，是真缺口。`MulU.mulU` 的乘积块是写进 `[hz]` **右侧的空白**里的，
所以入口一旦带尾巴，terminator 那一格就不归它写：

```
`#eval` 实测（a=1,b=1，entry tape = hw hx hw hz hx hx hx）:
  mulU.run (mulSteps 1 1) = {state 9, left [hw,hz,hz,hz], head hx, right [hx,hx]}
  ⇒ 带子 = hz^3 ++ hw :: hx hx hx          -- 尾巴 3 格都在、`[hz]` terminator 没写、
                                              读头落在**尾巴首格**（不是积块首格）
  期望（尾巴保持版）= hz^3 ++ hw :: hz :: hx hx hx
```

即 `mulU` 的实际出口是 `hw^{a*b} ++ T`（terminator 被 `T` 的头一格「顶掉」），而
`roundIn` 口径要 `hw^{a*b} ++ [hz]`。两条硬账：

1. **不能补写 terminator**：`blank = hz`，要补就得先**插入**一格 —— 长度 +1，
   `Cfg` 没有插入，只有覆写（E17 §3.1 同款理由）。
2. **不能靠擦**：把 `T` 首格写成 `hz` = 吃掉 D 侧要用的数据（`T = encCellW…`）。

所以迭代段要在尾巴旁边跑，只有两条路：

* **(A') 重证四段的「块 ++ T」形**：每相出口写成 `block ++ T`（不写 `[hz]`），
  最后一相再把 `hz` 补在 `T` 前面 —— 但 §2.1 说补不出来，除非把「terminator 保留」
  写进每一相的入口前提（即 `hz` 那一格算**守卫格**、每相只许读不许写）。
  这是最省的一条：**四段的 tail 版共用「守卫格不写」这条不变量**，工作量在 `mulU`
  （它最大），其余三相是直线。
* **(B') 一台「把尾巴右移一格」的小机**（E17 §3 的 (B)）：入口 `block ++ T`，
  出口 `block ++ hz :: T` —— 需要把 `T` 整体右移一格（`ShiftTM.shiftRTM` 套路），
  步数 `|T| + O(1)`，一次就够（接在 `seamSh` 后面、`runFK` 前面各自跑一次即可）。
  **这台机才是「精确差什么」的答案**：差一台 `shiftRTM` 风格的搬格机。

`hIter` 写在定理里就是这条账的显式化 —— 不给假前提、不假装迭代段免费。

## 3. 还剩什么

1. `hIter` 的证明：走 §2 的 (A') 或 (B')。选 (B') 只需 **一台** `shiftRTM` 变体
   （`ΓH` 上、块后搬尾巴一格），接在 `seamThenEval_run` 前面就闭；选 (A') 要改
   `mulU` 的陈述（`block ++ T` 形），四段逐条重证。
2. `seamThenEval_run` 目前把多项式度数钉成 `mb+1`（因为 `roundIn` 的 `n` 块宽 =
   `runFK` 的乘数 `n`，两者必须相等 —— `runFK_run` 的口径）。若主线要独立选 `n`，
   得先有「`n` 块宽 ≠ 乘数」的迭代器（另一台机）。

## 4. 环境备忘

* `List.reverse_replicate` / `reverse_append` / `reverse_cons` 够用（`hrev` 一行 `simp`）。
* `cfH 0 L (a :: r)` 与结构体字面量 `⟨0,L,a,r⟩` 是 defeq，但 `simpa` 有时展不开
  （`cfH` 在目标里不 unfold）→ **`decide` 小例直接 `exact`，别 `simpa using`**。
* `polyEvalTail_run` 里 `roundInT`→`cfH` 的转换要显式 `show … from rfl`，`rw` 才找得到。
