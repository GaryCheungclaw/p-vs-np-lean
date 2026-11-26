# T7 第二批（2026-11-26 晚）：反向定理 / 判定语义 / 多项式界 / 输入编码

分支 `t7_261126`，文件 `PvsNP/EnumLoop.lean`（687 → 1315 行）。零 sorry，公理只有
`propext / Classical.choice / Quot.sound`。

## 一、反向定理：`loop_accepts_only_on_reject`

**陈述**（逐字）：若 `loopTM B` 从「在家」起点停在接受态

```
(loopTM B).run K (homeAt (inl B.start) (replicate m false)) = homeAt (inr 4) s
```

则**存在** `k < 2^m` 与 `t`，使 `incN k base = some s` 且 `B.run t (homeAt B.start s) = homeAt B.reject s`。
是「存在」不是「对所有」。

**证法（前驱唯一性）**：不用良基递归切轨迹，用**四形态不变量 + 停机态是永驻点**：

1. `wrapInl`：把内层机格局包进 `Qb ⊕ Fin 6` 的左半边。
2. **不变量 `revInv`**（四种形态）：
   - ① 内层机在跑：`c = wrapInl (B.run i (home bs))`，`i ≤ t`，`t` 是首次停机时刻，
     之前状态不在 `{accept, reject}`；
   - ② 计数器在自增：`c = run j (homeAt (inr 1) bs)`，`j ≤ k₁`，且 `k₁` 处
     **或是下一轮起点、或是 `inr 2`**（终点用「存在终点」的方式带上，避免逐格重算带子形状）；
   - ③ 已接受：`c = homeAt (inr 4) bs` **并带见证** `B.run t (home bs) = home B.reject bs`；
   - ④ 已溢出：`c.state = inr 2`。
3. `revInv_zero`（初始格局是形态 ① 的 `i = 0`）、`revInv_step`（一步保持，见下）、
   `revInv_all`（归纳）。
4. 一步保持的四个关键点：
   - 内层在跑 ⇒ 用 `loop_step_wrap`（由 `loop_step_inl` 得来）跟着走一步；
   - 内层接受 ⇒ 交接进 ②（`j = 0`），终点由 `loop_round`（有进位）或 `loop_overflow`（全 1）给出；
   - 内层拒绝 ⇒ 交接进 ③（`loop_step_home_reject`），见证就是当前这一个；
   - ② 里 `j < k₁` 时**原地不动**（`c' = run (j+1)`，纯定义），`j = k₁` 时按终点翻到 ① 或 ④ ——
     所以**根本不需要逐格核对计数器的中间形状**。
5. 判据「形态 ② 里不可能出现接受态」：接受态是永驻点（`TM.run_of_halted`），
   而终点不是 `inr 4`，矛盾。这就是「停在 4 只能来自 reject 交接」的严格版本。

**接口假设 `CleanHalts B m`**（必须写明，不许默认成立）：每个长度 `m` 的候选，从「在家」
出发，在某个**首次**时刻停在接受或拒绝态，且**带子逐字回原位**。没有它结论是假的：
内层机若把带子弄乱，本机可以在被弄乱的格局上接受，而没在任何候选上拒绝过。

辅助：`pack_inj` / `homeAt_inj` / `homeAt_state_inj`（位串与「在家」形状互相唯一）、
`one_le_haltTime`（首次停机 ≥ 1，靠 `B.start ∉ {accept, reject}`）、
`inc_none_eq_replicate`（溢出 ⇒ 全 1）。

## 二、内层机接口束 + 判定语义

- `CleanHaltsB B m b`：同上但**带步数上界 `b`**；`CleanHalts_of_bound : CleanHaltsB → CleanHalts`。
- `structure InnerOK B m b`：把四条假设写成字段 —— `blank : B.blank = none`、
  `ne : B.accept ≠ B.reject`、`start_acc / start_rej`、`clean : CleanHaltsB B m b`。
- `clean_reject_of_run_reject`：若某时刻停在拒绝态，则「干净停机」那一次就是拒绝
  （用两个停机态都是永驻点排除接受分支）。
- `loop_walk`：**走 `k` 轮 —— 要么回到第 `k` 个候选的起点，要么早就接受了**，
  步数 ≤ `k(b+2m+7)`。对 `k` 归纳，每轮按 `clean` 的停机型分叉。
- `loop_some_reject_accepts`：存在被拒候选 ⇒ 接受，步数 ≤ `k₀(b+2m+7)+b+1`。
- **`loop_decides`**（主定理）：
  `(∃ K s, run K c₀ = homeAt (inr 4) s) ↔ (∃ k t s, k < 2^m ∧ incN k base = some s ∧ B.run t (home s) = home B.reject s)`。
  正方向 = 反向定理；反方向 = `clean_reject_of_run_reject` + `loop_some_reject_accepts`。

## 三、多项式时间界（给 T9）

- `loop_none_poly`：`b + 2m + 7 ≤ C·m^D` 时，全试完拒绝 ≤ **`2^m · (C·m^D)`** 步（安全版照留）。
- `loop_found_poly`：第 `k₀ < 2^m` 个候选被拒 ⇒ ≤ **`2^m · (C·m^D)`** 步内接受（安全版照留）。

换算：`(2^m-1)(b+2m+7)+b+1+(m+1) ≤ 2^m(b+2m+7) ≤ 2^m·C·m^D`
（`b+1+m+1 ≤ b+2m+7`、`2^m ≥ 1`）。

## 四、输入编码（`m` + 表 + 候选）

- `encM m = replicate m true ++ [false]`（一元 + 终止符）；`encInput m tab y = encM m ++ tab ++ y`。
- `decM`（读一元段）、`decInput`（尾巴里**最后 `m` 位是候选**）。
- `decInput_encInput`：`y.length = m ⇒ decInput (encInput m tab y) = some (m, tab, y)`（解码∘编码）。
- `encInput_inj`：编码是单射（同一 `m` 下三件都还原）。
- `encInput_length`：`(encInput m tab y).length = m + 1 + tab.length + y.length`（线性，T9 步数账用）。
- 与 `TM.init` 的关系：`tapeContent_init_loop` —— 本机初始带子内容就是 `pack x`
  （`inp = some`）；`homeAt_read` —— 「在家」格局读出来是 `none :: pack bs`。
- **硬事实 `init_ne_home`**：`TM.init x` 的左文恒为 `[]`，而「在家」形状左文恒为 `[none]`，
  两者**永不相等**。所以「输入直接落成在家形状」不成立，必须靠
  `NOTES_T7_loop.md` 里那台 `initWork` 前置机（T9 的活）。这条是对既有设计文档的修正性事实，
  不许默认跨过。

## 五、`#eval` 实测（`scratch/probe_t7b.lean`、`scratch/probe_rev_run.lean`）

内层机 `Bmix`（状态 `Fin 6`）：只拒绝候选 `10`、其余接受、带子原样回原位。
`bmix_innerOK : InnerOK Bmix 2 3` 是**真证出来的**（`by decide` 逐候选），假设束不空。

| 检查 | 实测 |
|---|---|
| `loopTM Bmix`、m=2，第 9 步 | `B3 ｜ _ ⟨1⟩ 0`（还在内层机拒绝态，未接受）|
| 第 10 步 | `C4 ｜ _ ⟨1⟩ 0` = `homeAt (inr 4) [true,false]`（接受，带子就是候选）|
| 被拒候选 | `[true,false]`，`t = 3`，`b2n = 1`（即 `k = 1 < 4`）|
| `Bacc`（全接受）、m=2，第 25 步 | 状态 `inr 2`（溢出拒绝）|
| `decInput (encInput 2 [t,f,t] [f,t])` | `some (2, [t,f,t], [f,t])` |
| `(encInput 2 [t,f,t] [f,t]).length` | `8 = 2+1+3+2` |
| `decInput [t,t,f,f,t]` | `some (2, [], [f,t])` |
| `encInput 0 [] []` | `[false]` |
| m=2、b=1 时 `b+2m+7` | `12`（`C=7, D=1` 时上界 `2^2·14 = 56`）|

## 六、T7 还差什么（T9 直接接手）

1. `initWork` 前置机：`TM.init x → homeAt (inl B.start) (replicate m false)`（`init_ne_home` 说明必须做）。
2. 表在带上的布局（`lookup` 段）与 `encInput` 的字段对应关系（现在编码是抽象的 `tab`）。
3. 把真实验证器（T3 的 stepB/link7 那套，`Γ₃` 世界）搬到 `Option Bool` 并**证出** `CleanHaltsB`
   —— 难点是「带子逐字回原位」，需要验证器读完就复位（或加一段复位相位）。
