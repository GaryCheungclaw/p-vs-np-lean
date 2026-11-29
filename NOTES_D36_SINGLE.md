# NOTES D36：`singleTM2` 整趟拼装 —— 拼到第 2 相，第 3 相接口是坏的（机器检查）

验证：
```
export PATH=$HOME/.elan/bin:$PATH
lake env lean PvsNP/SingleFull.lean  → EXIT=0
```
零 sorry / 零 admit；`#print axioms`：全部 ⊆ `[propext, Quot.sound, Classical.choice]`。
未改任何已存在 `.lean`。新文件 `PvsNP/SingleFull.lean`（顺手 `-o` 了 olean）。

## 1. 成了什么（按相计）

| 件 | 内容 | 状态 |
|---|---|---|
| `run_shift2_lt` | `SingleChain.run_shift2_upto` 的**开区间版**（`hsafe : ∀ j, j < k`，末态可为 accept）——D31 §4.1 说的「拼装正确的形」 | ✅ |
| `run_shift2_lt_cfH` | 同上，配置写成 `cfH q L R`（省掉到处 `cases R`） | ✅ |
| `run_state_lt` | 机器无关：`δ` 在 `[0,bnd)` 闭合 ⟹ `run j` 状态不出块（把「不停机」升级成 `< bnd`） | ✅ |
| `not_halted_ne` / `step_state` / `move_state` | 小件（`step` 的状态 = `δ` 给的那个） | ✅ |
| `rmδ_zero` / `rm_snd_ne_accept/reject` / `rm_run_ne` / `rm_noHalt(_cfH)` | `roundMove` 全程不停机（D34 思路，本文件自足重证，**不 import `SingleBounded2`**） | ✅ |
| **相一 `phase1_run`/`phase1_exit`** | `mulU` 跑 `mulSteps a b` 步，出口逐字 = `mulU_run`（`cfH 9 (hz^(a+b+1) ++ L) (hw^(a*b) ++ [hz])`） | ✅ |
| 相接 | `switch_cfH`：`run 1 (cfH 9 L R) = cfH 40 L R`（吃 `SingleChain.switch_step_mulU`） | ✅ |
| **相二 `phase2_run`** | `rm1`（`roundMove c`，偏移 `31`）跑 `roundMoveSteps (a*b) c` 步，出口状态 **`0` ⇒ 全局 `31`** | ✅ |
| **`singleTM2_upto_31`** | 整趟：`mulSteps a b + 1 + roundMoveSteps (a*b) c` 步，入口 → `⟨31, hz :: (hz^(a+b) ++ L), hw, hw^(a*b-1) ++ hx :: (hw^c ++ [hz])⟩` | ✅ |
| `decide` 小例 | `decide_switch` / `decide_stuck` / `decide_upto_31`（`a=b=c=n=1`） | ✅ |

## 2. 🔴 缺陷（机器检查，不是我没证出来）

`roundMove_run` 的出口状态是 **`0`**（它自己的 `accept` 是 `1`，`rmδ` 全域**从不输出** `1`/`2`，
见 `rm_snd_ne_accept`），而 `SingleFix.singleδ2` 的换相点在
`q = 32`（`= 31 + 1`，即 rm1 的「名义 accept」）和 `q = 33`（名义 reject）。
于是 `singleTM2` 在 rm1 段走完之后落在全局 `31`，而 `singleδ2 n c 31 g = (31, g, Dir.stay)`：

* `singleδ2_31`：`31` 上的 δ 是**恒等**（`rmδ c 0 g = (0, g, stay)`，`lift 31 (43+c)` 给 `31+0 = 31`）；
* `singleTM2_step_31` / `singleTM2_stuck`：从 `31` 出发任意步都原地不动；
* `singleTM2_noHalt_from_31`：永不停机（`31 ≠ 70+c+n`）；
* **`singleTM2_upto_31_stuck`**：`run (mulSteps + 1 + roundMoveSteps + j)` 从标准入口出发，
  对**任意** `j` 都还是 `31` 那个配置。

⇒ **`mulU → rm1` 拼成了，`rm1 → addU` 的接口差 1**：`SingleChain.switch_step_rm1`（`32 → 43+c`）
在现在的 `singleTM2` 上**不可达**。所以「五相依次拼 + `singleTM2_run` 跑到 accept」在这台机上**是假的**，
不是缺引理。

## 3. 修法（给下一棒，二选一，都不许改已存在文件 ⇒ 得新建 `singleδ3`）

1. **在 `31 → 43+c` 补一条换相**（`if q = 31 then (43 + c, g, Dir.stay)`），
   即把 rm1 段的出口当「结束态」用；rm2 段同理（`53+c → 65+c+n`）。
   语义上等于把 `roundMove` 的 `0`（idle）当出口 — 但注意 `rmδ` 的**兜底**也是 `0`，
   若在乎「意外符号 ⇒ 不该换相」，得改成 `lift` 里把 `0` 映射到 block 内的专用态（如 `31+22`）。
2. **给 `roundMove` 补一条 `0 → 1` 的收尾步**（单步 `(1, g, stay)`，`0` 只在真出口出现），
   这样 `roundMove_run` 的出口变 accept `1`，`switch_step_rm1` 立刻可用；
   但 `rmδ_zero`（出口恒等）要跟着改，且 `roundMove_run` 步数 +1（会影响 D32/D33 的既有结论 ⇒ 只能新造 `roundMoveR`）。

我的建议：**1**，改动小、不影响既有引理；把 `singleδ3` 里 `31`/`53+c` 两处换相 + 五相 run 全部照本文件搬。

## 4. 踩坑（本轮新增，重要）

1. **`cfH` 的投影不定义归约**（`(cfH q L R).state` 在目标里是**原子**）：
   `omega` 会把 `(cfH 0 L R).state` 和 `0` 当成两个变量 ⇒ 「possible counterexample」。
   要么先 `rw [RoundMove.cfH_state]`，要么 `have h0 := RoundMove.cfH_state …` 再 `omega`。
   `rfl` 也一样不认 ⇒ 末尾一律 `rw [RoundMove.cfH_state, cfH_left]` 后用 `rfl`。
2. **`run_shift2_upto` 的 `hsafe : j ≤ k` 版本在 `k = 0` 处会卡**：`| succ k` 分支要
   `hsafe 1`，`1 ≤ k+1` 在 `k = 0` 时**假**。所以开区间版（`j < k`）不是「更弱更省事」，
   而是**唯一能用的形**。而 `hb'`（走一步后的状态界）**不能用 `hsafe 1`**，只能用 `hbd`（δ 界）。
3. **`Cfg` 的 `right` 不含读头**：`cfH q L (a :: r)` = `⟨q, L, a, r⟩`。
   凡是「出口形」写成 `⟨…, hw, hw^(k) ++ …⟩` 的，**右带多了一格**（我第一次就写错，
   与 `roundMove_run` 的 `cfH` 形对不上）。要么全用 `cfH`，要么 `right` 写 `hw^(k-1) ++ …`。
4. `(roundMove c).δ` 与 `RoundMove.rmδ c` 是**同一函数**（`roundMove.δ := rmδ c`），
   但 `rw [rmδ_zero]` 若引理陈述在 `rmδ` 上会匹配不上 ⇒ 引理**直接陈述在 `(roundMove c).δ` 上**。
5. 投影型的停机态（`(singleTM2 n c).accept`）`omega` 不认成 `70+c+n`：
   先 `have ha : (singleTM2 n c).accept = 70 + c + n := rfl`，再 `omega`。
   同理 `(⟨31,l,a,r⟩ : Cfg).state` 不是字面 `31` ⇒ `have hs : … = 31 := rfl; rw [hs] at h`。
6. `mulU_run`/`addU_run` 的出口是 accept `9`（`hsafe` 到 `j < N` 正好），
   但 `roundMove_run` 的出口是 `0` —— 两者「末态语义」不一致，这正是本轮的缺陷来源。
