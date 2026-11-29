# T11 · 候选区生产：`0^(q.eval n)` 是**二进制计数器**，不是 `2^m` 的空白区

日期：2026-11-29　文件：`PvsNP/CandidateZone.lean`（新增）
验证：`lake env lean PvsNP/CandidateZone.lean` → **EXIT=0**（零 sorry / 零 admit）

## 一、判断（先做的第一件事）

`NOTES_T9_ENUM.md` 剩余 2 说的是「`0^(q.eval n)` 的生产」。问题是：候选区到底是

* **(A) 一块 `2^m` 长的空白区**，还是
* **(B) `m` 个格子的二进制计数器，`2^m` 只活在「取值」里**？

**答案：B。** 证据是 `EnumLoop.loop_decides` 的陈述本身：

```
(loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false)) = homeAt (Sum.inr 4) s
  ↔ ∃ k < 2^m, incN k (0^m) = some s ∧ …
```

带上的脚印是 `m` 格（`replicate m false`），`2^m` 只出现在「跑多少轮」这个**计数**里；
每一轮由 `Count` 那套二进制自增（`step_false` / `step_carry` / `step_overflow`，
`≤ 2m+6` 步一轮）在同一块 `m` 格上走。所以：

* 物化 `2^m` 格空白是**错读**，也是白烧指数步；
* 「生产候选区」= 把输入 `1^n`（`n` 格）变成 `0^m`（`m = q.eval n` 格）+ 左边 `[none]`
  —— 即 `homeAt` 那个形。任务规模是 **`m` 格 / 多项式步**，不是指数。

最小可行规格（本文实现的）：

| 项 | 规格 |
|---|---|
| 机器 | 一族 `zoneTM t q`（轮数 `t+1` 进状态 `g (t+1)`），单带、符号 `Option Bool` |
| 一轮 | 候选区**加宽 2 格**，并把内容统一洗成 `false`（顺手把 `1^n` 改成 `0^n`） |
| 一轮步数 | `2k+4`（`k` = 当前宽度，两次右行 + 一次回程） |
| 总步数 | `2n + 2tn + 2t² + 6t + 4`（对 `n` 线性、对轮数平方 —— 多项式） |
| 宽度 | `n → n + 2(t+1)` |
| 落点 | `homeAt (Sum.inl q) (0^(n+2(t+1)))`，正是 `loop_decides` 的起跑形 |

## 二、机器（一轮 = 标记 + 补两格 + 回程洗回 `false`）

一格内容 `some b`，`none` = 空白。

* **标记相位** `g j` / `m j`（右行）：经过的内容格一律写 `some true`（记号，`1`/`0` 都吃）；
  碰第一个空白 → 写 `some false` 并右行一格（`m → w`），`w` 再写一个 `some false` 后左行。
  净效果：**宽度 +2，新格是 `false`，且右端那格空白被填掉**（这就是「不留尾随空白」的关键，
  和 `ShiftOne` 的 `Dir.stay` 是同一个道理）。
* **回程相位** `b j`（左行）：沿途一律写 `some false`（洗掉记号），
  碰第一个空白（位置 `-1`，**唯一**那格，因为右端已被填）→ 右移一格：
  左文正好 `[none]`、头在位置 0 → `homeAt (nx q j)`。
  `nx q 0 = Sum.inl q`（进家、可按受）；`nx q (k+1) = Sum.inr (g (k+1))`（下一轮）。
* `Sum.inr WS.rej` 只占 `reject`。

坑（值得记）：**在带上来回扫的机器不可能留下「干净的」`homeAt`**——
只要头踩过右端那格空白又离开，那格 `none` 就进了左/右文，`Cfg` 的表示里就多一格。
唯一的出路是「踩过的空白必须被写成内容」（本机的 `m → w` 那两步），
`ShiftOne` 的 `c_step_blank`（写携带值 + `Dir.stay`）是同一招。

## 三、交付（全绿）

| 定理 | 内容 | 步数 |
|---|---|---|
| `rep_cons_swap` | `replicate k a ++ (a :: P) = a :: (replicate k a ++ P)` | — |
| `m_run` / `fwd_run` | 标记相位：`⟨g (j+1), P, some b, pack cs⟩` → `⟨m (j+1), true^(|cs|+1) ++ P, none, []⟩` | `\|cs\|+1` |
| `bwd_run` | 回程：`⟨b (j+1), true^k ++ P₀, some a, r⟩` → `⟨nx q j, [none], some false, false^k ++ r⟩`（`P₀ = []` 或 `[none]`） | `k+2` |
| **`round_run`** | 一轮：`⟨g (j+1), P₀, some b, pack cs⟩` → `homeAt (nx q j) (0^(|cs|+3))` | `2\|cs\|+6` |
| **`all_run`** | `j ≥ 1` 轮：宽度 `\|cs\|+1` → `\|cs\|+1+2j`，落 `homeAt (Sum.inl q)` | `2j(\|cs\|+1)+2j²+2j` |
| **`zone_run`** | **`init (1^n)`（`n ≥ 1`）→ `homeAt (Sum.inl q) (0^(n+2(t+1)))`**（`t+1` 轮） | `2n+2tn+2t²+6t+4` |
| `zone_enough` | 宽度对上 `q.eval n = n + 2(t+1)` 时，落点直接是 `homeAt (Sum.inl B.start) (0^(q.eval n))`，`loop_decides` 原样可接 | — |

公理（实测 `#print axioms`）：`fwd_run` → `[propext]`；`bwd_run` / `round_run` →
`[propext, Quot.sound]`；`all_run` / `zone_run` / `zone_enough` →
`[propext, Classical.choice, Quot.sound]`。全在允许集合内。
小实例硬算：`n=2,t=0`（`8` 步 → `0^4`）、`n=1,t=1`（`16` 步 → `0^5`）各一条 `decide`。

## 四、还剩什么（精确）

1. **长度控制器（唯一实质缺口）**：`zoneTM` 是**一族**（轮数写死在状态里，和 `padTM`
   的常数偏移同一档次）。宽度停在恰好 `m = q.eval n` 需要「知道 `q.eval n`」：
   * 路 A：`HornerPoly` / `PolyEvalTM` 那套先在带上算出 `q.eval n`（二进制），
     再用它当循环计数（`Count` 已是二进制自增，直接可当外循环计数器）；
   * 路 B：接受「输入宽度 = 目标宽度」的设计（`NOTES_T9_ENUM` 剩余 2 的第二半），
     即跳过变长追加，只把 `1^n` 洗成 `0^n` 并把左边摆成 `[none]`（`round_run` 取 `cs = replicate (n-1) true`、
     `t = 0` 就是这一段，`2n+4` 步）。
   两条都不在本文；A 是「把已有的多项式求值机接上」，B 是「改接口约定」。
2. **`n = 0` 边角**：`zone_run` 要求 `1 ≤ n`（空输入时 `init` 的头是 `none`，标记相位
   少一格，另需一条 7 步的首轮引理）。枚举的实际调用点 `n = |x| ≥ 1` 用不到。
3. **严格 `noHalt`**（`∀ k < 步数, ¬ halted`）：和 `ShiftOne` 一样没做，约 40–60 行。

## 五、踩坑

* `TM.run_add` 是 `run (m+n) c = run n (run m c)`（**第一段在最里层**）——拆步数时
  `show` 必须右嵌套，否则 `rw` 全都对不上（本轮踩了一次）。
* `replicate (k+1) a ++ (a :: P)` 与 `a :: (replicate k a ++ P)` 不是 `replicate_succ` 能一趟
  搞定的，要专门的 `rep_cons_swap`（`|cs|+1` 那一族账全靠它）。
* `omega` 不做非线性；`2*(m+2)*(w+1) + 2*(m+2)²` 这种换 `nlinarith`，且先 `have` 出来
  再 `rw`，别塞进 `show ... from by omega`。
* 想「扫过空白再回来」地留下 `homeAt` 是死路（见 §二末），要么填空白、要么别踩。
