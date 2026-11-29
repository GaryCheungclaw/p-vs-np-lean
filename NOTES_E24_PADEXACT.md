# E24 · 把 `∃ j ≤ k` 收紧成 `j = k`：**一条收紧成功、两条被证伪**

承接 `NOTES_E23_WALKTAIL.md §5` 最后一行「`hIter_blank_pad` 的 `j = k` 逐字版」。

## 0. 一句话结论

`j = k` **不是普遍真理**：`mulU` / `roundMove`（⇒ `tmplReemit`）的跑程**必然**越出右带末格、
把 `replicate k hz` 吃掉若干格；`addU` 则**一格都不吃**（`j = k` 对它成立，只是还差一条
「跑程右带不空」的不变量没证）。E23 判为「难」的那条，一半是**假命题**。

## 1. 通用层（全绿，本文件正面交付）

`PvsNP/PadExact.lean`，对**任意** `TM Q Γ`：

| 引理 | 内容 |
|---|---|
| `move_pad_stay` / `move_pad_left_cons` / `move_pad_left_nil` / `move_pad_right_cons` | `TM.move` 四个安全分支与 `pad` **精确**交换（`rfl`） |
| `move_pad_right_nil_zero` | `right = []` 且往右、`pad = []` 时平凡成立 |
| `step_pad_eq` | 只要**不是**「右带空 ∧ 往右 ∧ 未停机」，单步 `pad` 精确交换（`j` 不变） |
| `run_pad_exact` | 跑程内处处满足上述条件 ⇒ `M.run n (pad hz^j c) = pad hz^j (M.run n c)` |
| `run_pad_exact_of_right_ne` | 推论：右带全程非空 ⇒ 精确交换 |

**关键机制**（就是 `step_pad_rep` 里 `j` 掉一格的那一支）：`right = []` 时往右走，
`TM.move` 给出 `⟨s, a::l, blank, []⟩`，而 `pad (hz^j)` 侧给出 `⟨s, a::l, hz, hz^{j-1}⟩`
——`pad` 的第一格被当读头格**吃掉**。所以「不吃」⇔「跑程内从不 `right = []` 还往右」。

## 2. 四台机：`decide` 实测（`lake env lean` 现场跑出来的长度表）

右带长度 `= len0 + max(0, k - e)`，`e` = 跑程内「右带空还往右」的次数（缺口量）：

| 机器 | 输入右带 | `len0` | `len(k)` 实测 | `e` | `j = k`？ |
|---|---|---|---|---|---|
| `addU(1,1)` | `hw hx hw hz` | 2 | k=1→3, 2→4, 5→7 | **0** | ✅ 成立 |
| `addU(2,2)` | `hw·2 hx hw·2 hz` | 4 | k=3→7, 6→10 | **0** | ✅ 成立 |
| `mulU(1,1)` | 同上 | 1 | k=1→1, 3→3, 5→5 | **1** | ❌ 假 |
| `mulU(2,2)` | 同上 | 4 | k=3→4, 7→7 | **4** | ❌ 假 |
| `roundMove 1`（m=1） | `hw hz` | 3 | k=2→3, 5→6 | **2** | ❌ 假 |
| `roundMove 1`（m=3） | `hw·3 hz` | 5 | k=5→8, 9→12 | **2** | ❌ 假 |
| `tmplReemit n` | `= roundMove n` | — | 同上 | **2** | ❌ 假 |

正确公式：**`j = k - min(k, e)`**（`e > k` 时尾巴全被吃光，`j = 0`）。

原因（几何）：`mulU` 把乘积块、`roundMove`/`tmplReemit` 把 `c`/`n` 格 `hw` 写进
「输入末尾 `hz` 右侧的空白」——那几格**本来就在右带外面**，`pad` 恰好铺在那儿，于是被当工位用掉。
`addU` 的输出全部落在左侧（进位链），右侧一格不碰，所以它的空白尾巴真能保。

## 3. 落盘的定理（零 sorry / 零 admit，公理 ⊆ `{propext}`）

* `addU_pad_exact_decide`：`addU(1,1)` + `hz^3` 尾巴，**逐字**交换成立（`decide`）；
* `mulU_pad_exact_refute`：`mulU(1,1)` + `hz^3`，**不等**——`j = k` 的直接反例（`decide`）；
* `roundMove_pad_exact_refute`：`roundMove 1`（m=1）+ `hz^5`，**不等**（`decide`）。

## 4. 还剩什么（精确清单）

1. `addU` 的 `run_pad_exact` 实例化：需证 `∀ i < addSteps p q, (addU.run i c).right ≠ []`
   （或弱一点的「右带空 ⇒ δ 往左」）。`addU.lean` 309 行有现成的分段 `_run` 引理可拆，
   但**需要逐相归纳读头位置**（`SeamShift` 的 `peel1`/`back4` 风格），本轮预算不够。
   通用层已就位：只要拿到这条不变量，`run_pad_exact_of_right_ne` 一行落地。
2. `seamThenEval_exact_run`（`WalkTail.lean` 那条链的逐字版）：**依赖 1**。
   且注意：链条里 `polyEvalFull` 段是不是 `addU`-型（不吃空白）要先核——
   若中途夹了 `mulU`/`roundMove`，逐字版就是假的，只能退到「`j = k - e`」的版本。
3. 若要「吃多少」的可证版：把 `step_pad_eq` 换成带计数器的 `step_pad_count`
   （`e` 逐相累加），可得 `run_pad_exact_count : run (pad hz^k) = pad hz^(k - min k e) (run)`。
   本文件已把「掉格」定位到唯一一支，写计数版是纯机械活（估 40–60 分钟）。

## 5. 判据

`lake env lean PvsNP/PadExact.lean -> EXIT=0`（仅 `if_neg` 弃用 warning）；
`#print axioms`：`step_pad_eq / run_pad_exact / run_pad_exact_of_right_ne / addU_pad_exact_decide /
mulU_pad_exact_refute` 全部 `[propext]`；零 sorry / 零 admit；未改任何已存在 `.lean`。
