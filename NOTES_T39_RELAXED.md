# T39 · 放松「逐字回 `homeAt`」→「状态回位 + 右端多一格空白」

仓库 `projects/frontier/p-vs-np-lean`，基线 HEAD `6837b98`（T33 收口）。
新文件：`PvsNP/RelaxedClean.lean`（不改任何已存在 `.lean`）。零 sorry / admit；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 16 条 `#print axioms`）。
`lake env lean PvsNP/RelaxedClean.lean` → EXIT=0。

## 1. 规格怎么写的（§1）

```lean
def TapeUp (c : Cfg Q (Option Bool)) (s : List Bool) : Prop :=
  c.left = [none] ∧ c.head = hdD none (pack s) ∧
    (c.right = tlL (pack s) ∨ c.right = tlL (pack s) ++ [none])

def HomeUpTo (c) (q) (s) := c.state = q ∧ TapeUp c s

def CleanHaltsB' (B) (m b) :=
  ∀ bs, bs.length = m → ∃ t, t ≤ b ∧
    (HomeUpTo (B.run t (homeAt B.start bs)) B.accept bs ∨
     HomeUpTo (B.run t (homeAt B.start bs)) B.reject bs)
```

即任务书的「状态回位 + 左带/头回位 + 右带**允许多一格空白**」。
`tapeUp_homeAt` / `homeUpTo_homeAt`：字面 `homeAt` 取「左支」。

**有两处刻意的选择（都不削弱结论，且都写进了注释）：**

1. **保留了「头回到最低位」（`head = hdD none (pack s)`）**。原因是 `loopTM` 的计数器相位
   从内层机停机时的**头位置**起步（状态 0 在左端空白上一步右移回 `inl B.start`）。
   如果连头也放飞，下一轮的自增整条线就断了。所以「回到原位」只放松右带长度，不放飞头。
2. **没有把「首次停机」放进 `CleanHaltsB'`**。`homeUpTo_of_state_reject` 只需要「存在一次
   回位停机」＋「停机态冻结」——首次性是 T33 证 `width_eq_of_home_reach` 时才需要的，
   放宽后宽度不再守恒，那条路本来就没法走。旧的 `CleanHaltsB` 自带首次性，所以
   `clean_relaxed_of_clean` 依然是严格的「旧 ⇒ 新」。

## 2. 放宽是真的放宽 + 宽度松弛（§2，全绿）

| 定理 | 内容 |
|---|---|
| `clean_relaxed_of_clean` | 字面 `CleanHaltsB` ⇒ `CleanHaltsB'`（**旧接口是特例**）|
| `tapeUp_width_le` | 放松形态 `⇒ width ≤ max 1 |s| + 1` |
| `relaxed_width_slack` | 从 `homeAt start s` 走到放松出口，**沿途**宽度 ≤ `max 1 |s| + 1` |
| `tapeUp_width_grew` | 走「+1 空白」出口 ⇒ 终点宽度**恰** `max 1 |s| + 1` |
| `relaxed_width_not_constant` | 于是 T33 `width_eq_of_home_reach` 的前提（宽度恒等）**不成立** |
| `homeUpTo_of_state_reject` | 放松版 `config_of_state_reject`：`∃` 干净停机 + 状态 `reject` ⇒ `HomeUpTo reject`（只用冻结，不用宽度守恒）|

`homeUpTo_of_state_reject` 是本棒「下游可接」的那一根：T31 的 `loopSem_iff_exists_otm_state`
在放松接口下的 `OtmAccept → LoopSem` 方向要的正是「状态 `reject` ⇒ 回位形态」。✓（已交付）

## 3. 真机器：读满输入、回来多一格空白（§3，全绿 —— 关键验收点）

`walkTM`（状态 `rs f` / `ls f` / `yes` / `no`，`f` = 「见过 `true` 没有」`anyT`）：

1. 右走 `|s|` 步（`run_rs`）：停到右端空白，左带累积 `(pack s).reverse ++ [none]`；
2. 转左走 + 左走 + 迈回原位（`run_ls1` / `run_ls2`）：
   终点 `⟨verdict, [none], some b₀, pack rest ++ [none]⟩`。

| 定理 | 内容 |
|---|---|
| `walkTM_run_home_nonempty` | `2|s|+2` 步后 = **`homeAt` 形态 + 右端恰多一格空白**（`s ≠ []`）|
| `walkTM_run_home_nil` | 空输入 2 步回 `⟨no, [none], none, []⟩` |
| `walkTM_clean` | `∀ m, CleanHaltsB' walkTM m (2m+4)` —— 放松接口**可满足** |
| `walkTM_reject_iff` | `∃t, 状态 = reject ⟺ anyT s = false`（放松接口下的 `hS` 形状）|
| **`relaxed_clean_full_reader`** | **上面两条同时成立，而 `anyT` 对延长不变是假的**（`[false]` vs `[false,true]`）|

这就是「T33 矛盾解开」的形式化说法：

* T33：`InnerOK + hS ⇒ OtmAccept` 延长不变 ⇒ 不延长不变的目标上**不存在**这样的 `B`；
* T39：把「逐字回」换成「回位 + 右端多一格空白」后，**存在**一台读满整个输入的机器
  同时满足接口与 `hS` 形状，而它的判决**不**延长不变。

差别只在宽度：字面回位把沿途宽度钉死在 `max 1 |s|`（踩不了新格 ⇒ 读不到末端），
放松后宽度可以是 `max 1 |s|` **或** `max 1 |s| + 1`，最后一格空白正好够读末端。

## 4. 做到哪、还剩什么

已交付：§1 规格、§2 三件（放宽性 / 宽度松弛 / 放松版 `config_of_state_reject`）、
§3 整台机器 + 非延长不变的见证。

**未做（精确剩余）**：`loop_rounds_relaxed`（任务第 4 件）——在放松语义下重证
`EnumLoop.loop_rounds` 那一族。前置已就绪，缺的是这三步（按顺序）：

1. `loop_step_accept_relaxed`：`loopTM B` 在内层机以「右端多一格空白」形态停在
   `B.accept` 时，计数器相位从**同一头位置**起步（注意状态 1 读到 `none` 直接进 2 =
   本机拒绝，所以头必须已在最低位 —— 这正是规格里保留「头回位」的原因）。
2. `loop_inc_keeps_slack`：`Count` 的自增在「末尾多一格空白」的带子上行为与标准带相同，
   只是新候选的 `right` 再多一格空白（宽度不会回收：`run_width_ge`）。要把
   `Count.countTM` 的整条 `δ` 轨迹重放一遍，预计是 `EnumLoop` §5–§8 的逐条镜像。
3. `loop_walk_relaxed` 归纳：环不变式从 `homeAt (inl B.start) sₖ` 换成
   `homeAt (inl B.start) sₖ` + 右端一格空白，`hacc` 从 `HomeUpTo` 取。
   终态变成 `⟨inr 4, [none], ..., pack y ++ [none]⟩`，于是 `LoopSem'` 的证书形态要跟着改，
   `SelfRefSem.loopSem_iff_exists_reject_candidate` 也需要一个放宽版（**不改原文件**，
   在 `RelaxedLoop.lean` 里另立）。

预计 1.5–2 小时（大部分是 (2) 的轨迹重放）。风险点：`Count` 的自增里「溢出」判定读的是
空白，多出来的一格空白会不会让 `countTM` 的「找高位」扫描多走一格从而改变
`count_at` 的步数上界 —— 需要单独验一条 `countTM` 在「尾部多一格空白」上的步数界。

## 5. 一句话

T33 的 no-go 是**字面接口**的 no-go，不是问题的 no-go；放松一格空白后，
一台「读满输入 + 回位」的判定器在 Lean 里被真的造出来并证完了（`walkTM`），
它同时满足 `hS` 形状且判决不延长不变 —— 下一棒只剩 `loopTM` 那一族的镜像。
