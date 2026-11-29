# T10 · `shiftOneTM`：n 格右移机（T9 剩余 1，唯一缺件已交）

**结论**：`PvsNP/ShiftOne.lean` 交付一台 **`O(n)` 步、单次往返、2 个携带态** 的机器，
把裸 `init x` 直接变成「位置 0 空白、位置 1 起是 `x`、头在位置 1」的在家形
`EnumLoop.homeAt (Sum.inl q) x`。步数闭式 **`2|x|+2`**（`x=[]` 实际 1 步，`run` 停机后不动，
所以闭式统一）。零 sorry；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。

## 一、机器（两相位，`Q ⊕ WS` 状态）

`WS := p1 | c (v : Option Bool) | back | rej`；`start = inr p1`、`accept = inl q`、
`reject = inr rej`、`blank = none`、`inp = some`。

| 状态 | 读 | 写 | 动 | 下一个 |
|---|---|---|---|---|
| `p1` | `none` | `none` | → | `inl q`（空输入终点） |
| `p1` | `some b` | `none` | → | `c (some b)`（抹首格，符号带走） |
| `c v` | `some b` | `v` | → | `c (some b)`（右移，符号带走） |
| `c v` | `none` | `v` | · | `back`（末格写回，**不走**） |
| `back` | `some b` | `some b` | ← | `back`（左行回家） |
| `back` | `none` | `none` | → | `inl q`（**位置 0 唯一那格空白**，右移一格进在家） |

关键点：**相位一之后位置 0 是全带唯一的空白**，所以相位二左行「读到空白」就等价于
「到了左端」—— 不需要数数、不需要标记符号 ⇒ 一个 n-循环（不是 T8 那台 O(n²) 外循环）。

## 二、交付清单（全绿）

| 定理 | 内容 | 步数 |
|---|---|---|
| `p1_step` / `p1_step_end` / `p1_step_nil` | `p1` 三种起步 | 1 |
| `c_step` / `c_step_end` / `c_step_blank` | `c v` 三种步子 | 1 |
| `back_step_cons` / `back_step_nil` / `home_step` | 左行与末步 | 1 |
| `c_run` | 相位一整体：`⟨c v,P,some ub,pack front++[some wb]⟩ → ⟨back,(pack front).reverse++ub::v::P,wb,[]⟩` | `\|front\|+3` |
| `c_last` | 相位一末格（右边即空白） | 2 |
| `back_run` | 相位二整体：`⟨back,L++[none],some hb,r⟩ → ⟨back,[],none,L.reverse++hb::r⟩` | `\|L\|+1` |
| **`shiftOne_run`** | **`init x → homeAt (inl q) x`** | **`2\|x\|+2`** |
| `shiftOne_halt` / `shiftOne_run_stable` | 终点已在 `inl q`（accept）⇒ 再多跑不动 | — |
| `shiftOne_run'` | 同上，步数写成 `shiftSteps x` | — |
| `enumFromInit_run` | 与 `enumEnc_run` **同一落点** `homeAt (inl B.start) (0^m)`（两半状态嵌法不同） | — |

`decide` 小例：`|x| = 0/1/2/3` 各一条（空输入用 `shiftOne_run`，其余 `by decide` 硬算整条配置）。

## 三、怎么接上 `enumEnc_run`（T10 之后 `hsem` 缺什么）

`enumFromInit_run` 是合取：`shiftOneTM` 从裸 `init x` 落到 `homeAt (inl B.start) x`；
`SelfRefEnum.eraseTM` 从 `init (false :: x)` **1 步**落到同一个 `homeAt (inl B.start) x`。
两个陈述各自活在 `Qb ⊕ WS` 与 `Qb ⊕ Fin 6` 里，但落点的 `homeAt` 同参 ——
`EnumLoop.loop_decides` 只认 `homeAt (inl B.start) bs`，所以两条路线此后完全等价。
**含义**：`hsem` 的字面形式（吃裸 `x`）不再需要 dummy 符号，也不再需要
`hsem_of_encoding` 的 `List.tail` 账；剩下的是 T9 剩余 2（`0^(q.eval n)` 那块怎么长出来），
与本文无关。

## 四、踩坑（省下一轮）

* `rw [show (3:ℕ) = ...]` 里 `run_succ` 只认**语法上的 `k + 1`**：步数写成 `((1+1)+1)+1`
  这种左嵌套才逐个匹配；`1 + (1 + 1)`（右嵌套）匹配不上 —— 我第一版就栽在这。
  改用 `TM.run_add`（认任何 `m + n`）+ `run_one` + `simp only [单步引理]` 后一次通过。
* `List.append` 在**变量前缀**上不 delta 展开，所以
  `(X ++ [a]) ++ [b]` 与 `X ++ [a,b]` 只有**引理**相等、不是 defeq：
  跨相位拼接时必须 `rw [List.append_assoc]`（本文用一条 `show ... from by simp [List.append_assoc]` 桥）。
* `(a :: l) ++ l'` 与 `a :: (l ++ l')` 在 `rw` 里也**不认**，得先 `rw [List.cons_append]`。
* `Count.pack` 是 `def`，`Count.pack_append` 的 LHS 是 `Count.pack (bs ++ cs)`（delta 后是
  `List.map some`），所以对 `List.map some (front ++ [w])` 这种**已展开**形式
  `rw [Count.pack_append]` 会报 "did not find an occurrence"；要么先
  `rw [show Count.pack f = List.map some f from rfl]` 统一形式，要么改用 `List.map_append`。
* `simp [Count.pack]` 会把一侧展开、另一侧留成 `Count.pack`，最后卡在
  `List.map some front = Count.pack front`（其实是 rfl 但 simp 不再收）。
  别指望 `simp`，写 `rw [show ... from rfl]` 显式统一。
* `List.eq_nil_or_concat` 的右分支给的是 `front.concat w`；用
  `List.eq_nil_or_concat'`（`l = [] ∨ ∃ L b, l = L ++ [b]`）就直接是 `++ [w]` 形，省一条 rewrite。
* `TM.run_stable` 的隐式参数顺序是 `(M := ...) (x := ...)`，且方向是 `run t' = run t`（t' 更大在左）。

## 五、还剩什么（精确）

1. **严格「全程不停机」（`padTM_noHalt` 那种紧致版）**：本文只给了
   `shiftOne_halt`（终点在 accept）与 `shiftOne_run_stable`（到站后不动），
   **没给** `∀ k < 2|x|+2, ¬ halted (run k (init x))`。要做得再证一条
   「相位一的中间态都是 `inr (c _)`、相位二都是 `inr back`，且 `back` 只在末步读到
   `none`」—— 约 40–60 行（把 `c_run`/`back_run` 各自加强成带「每步状态」的版本）。
   下游若只需要「`run (2|x|+2)` 的结果」，本文够用。
2. T9 剩余 2：`0^(q.eval n)` 的生产（与本文解耦，见 `NOTES_T9_ENUM.md` §三.2）。
3. T8 遗留：`m = 1` 分支、`padTM_noHalt` 紧致版（与 hsem 无关）。
