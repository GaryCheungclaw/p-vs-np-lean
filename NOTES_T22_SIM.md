# T22 · `UniversalSpaceSim`：规格、构造、以及一个「空心规格」发现

仓库：`projects/frontier/p-vs-np-lean`，起点 HEAD `033326c`（T21）。
本笔记对应 `PvsNP/UniversalSim.lean`（零 sorry，公理 ⊆ {propext, Classical.choice, Quot.sound}）。

## 0. 一句话（最重要）

`universalSpaceSimAt` **证成了** —— 但顺手证明了一件比它更重要的事：
**T21 的 `UniversalSpaceSim` 规格是「空心」的**。`TM Q Γ` 对状态集 `Q` 不要求有限
（`TM` 结构只有 `start/accept/reject/blank/inp/δ`，`run` 只要 `DecidableEq Q`），
所以「状态寄存器里放一个 `List Bool`」是台合法机器，`∀ w` 的忠实复现是**定理**。
⇒ 「缺一台机器」的正确形式是 **`UniversalSpaceSimFin`（`Q = Fin k`，真 UTM）**，
它仍然缺。本棒把这条判断证死了，而不是证了一条漂亮但无意义的假胜利。

## 1. 规格（三条，`PvsNP/UniversalSim.lean` §1）

```
def SimSpecAt (Q : Type) [DecidableEq Q] (U : TM Q (Option Bool)) : Prop :=
  ∀ w, ((∃ t, (U.run t (U.init w)).state = U.accept) ↔ upspaceOracleC w = true)

def UniversalSpaceSimAt : Prop := ∃ (Q : Type) (inst : DecidableEq Q), ∃ U, @SimSpecAt Q inst U
def UniversalSpaceSimFin : Prop := ∃ (k : ℕ) (U : TM (Fin k) (Option Bool)), SimSpecAt (Fin k) U
```

* `bool_spec_iff`：T21 字面量 `UniversalSpaceSim`（`TM Bool (Option Bool)`）
  就是 `∃ U, SimSpecAt Bool U`（`Iff.rfl`）。
* `universalSpaceSimAt_of_fin`：`Fin k` 版 ⇒ 无约束版。

## 2. 构造（§2，全部证完）

`simTM v`（任意 `v : List Bool → Bool`）：

| 件 | 内容 |
|---|---|
| `SimSt` | 状态 = `⟨buf, phase, acc⟩`：已读前缀 / 是否读完 / 答案（无限状态集） |
| `simDelta v` | 读到 `some b` ⇒ `buf := buf ++ [b]`、写回同符号、右移；读到 `none` ⇒ 跳答案态（`v buf`） |
| `simTM v` | `accept := ⟨[],true,true⟩`、`reject := ⟨[],true,false⟩` |
| `rdCfg buf rest` | 格局族：左 = `buf.reverse.map some`，头 = `rest` 的头 |
| `step_rdCfg_cons` / `step_rdCfg_nil_state` | 一步读一格 / 出答案 |
| `run_rdCfg_take` | `t ≤ |w|` ⇒ 状态前缀 = `w.take t` |
| `run_rdCfg_full` | `|w| + 1` 步后状态 = `⟨[],true,v (buf++w)⟩` |
| **`universalSpaceSim_run`** | **`∀ w, ((∃t, run t (init w)).state = accept) ↔ v w = true`**（任意 `v`）|
| **`universalSpaceSimAt`** | `UniversalSpaceSimAt` 成立（`v := upspaceOracleC`，`Q := SimSt`）|

注意 `universalSpaceSim_run` 是**任意 `v`** 的：不只 tag oracle ——
`δ` 可以带任意查表（甚至 `Classical.propDecidable`），这正是空心性的来源。

## 3. `FlipAccept`：可实现的那一半 vs 精确障碍

`FlipAccept B j`（`HFlipReal.lean:76`）的出口是 **`homeAt B.accept s`（格局逐字相等）**，
入口是 `homeAt B.start s`。注意 `homeAt` 只差状态那一格 —— 所以它**不是**在要求
「跑到某台机器」；它要求「带子逐字原位 + 状态到 accept」。

| 件 | 内容 | 状态 |
|---|---|---|
| `ComplementDeciderInit j` | 出口换成 `B.init` 形状（只看**状态**到 accept，不管带子）| 定义 |
| **`complementDeciderInit_all`** | **`∀ j, ComplementDeciderInit j`** —— 任何 `j` 都有补判定器 | ✅ 证 |
| `Cfg.width c := c.left.length + c.right.length` | 已记录窗宽（`= space - 1`）| 定义 |
| **`step_width_ge`** | **一步宽度只增不减**（stay/带内移动不变；走进新格 +1）| ✅ 证（通用 TM）|
| **`run_width_ge`** | 跑 `t` 步宽度只增 | ✅ 证 |
| **`homeAt_width`** | `homeAt q s` 的宽度 = `max 1 |s|` | ✅ 证 |
| **`home_run_width_ge`** | 从 `homeAt start s` 出发，宽度恒 ≥ `max 1 |s|` | ✅ 证 |
| **`width_eq_of_home_reach`** | **到达出口 ⇒ 沿途宽度恒 = `max 1 |s|`（一次也没走进新格）** | ✅ 证 |
| `flipAccept_ignores_extension` | 见 §4（**未形式化**，有精确计划）| ❌ |

### §4 的结论（判断，未形式化；但根据已证）

`homeAt accept s` 与 `homeAt start s` **宽度相同**（都是 `max 1 |s|`），
加上 `step_width_ge` ⇒ 任何「从入口跑到出口」的轨迹上，**宽度恒等于 `max 1 |s|`**，
即机器**一次也不能走进「未记录的新格」**（右边 `right = []` 时不能右移、
左边 `left = []` 时不能左移）。

推论（拟证 `flipAccept_ignores_extension`）：
若 `run t (homeAt start s) = homeAt accept s` 且 `t` 最小，则对任意 `c`，
`run t (homeAt start (s ++ [c]))` 的**状态也是 `accept`**（前 `t` 步的
状态序列与 `homeAt start s` 上相同：`δ` 只看状态 + 当前格符号，而访问过的格子内容完全一样），
但它的带子是 `homeAt accept s` 的带子（`right = tail s`），而出口要求 `right = tail (s++[c])` ——
**到不了**。既然 `accept` 是停机态，之后永远到不了。

⇒ **`FlipAccept B j` ⇒ 机器对 `s` 与 `s ++ [c]` 的答案相同**（出口不可达的一方必须是
「不该接受」的一侧），也就是 **`FlipAccept B j` 强迫 `∀ s, OtmAccept j s`**。
这与 `hsem` 的意图（`B` 决定 `OtmAccept j` 之**补**，即存在被拒的证书）正面冲突。
判断：**`hsem` 的 `hflip` 形状（`homeAt` 逐字返回）是病态的**；应该改成
`B.init` 形状（那一半本棒已证 `∀ j`）。

缺口（精确到步）：只差一条**同步引理**：对 `s' = s ++ extra`，
`∀ i < t`，`run i (homeAt start s')` 与 `run i (homeAt start s)` **状态相同、头所在格相同**。
需要的形式化工具：给 `Cfg` 一个「第 k 格内容」的读取函数（`Cfg.cellAt`），
再证 `step` 在「窗口内」的两条一致性。估计 150–250 行，机械但啰嗦。

## 5. 还剩什么（精确，两条）

1. **`UniversalSpaceSimFin`**（`Q = Fin k`，真 UTM）：仍然缺。本棒证明的是它的**弱化版**
   `UniversalSpaceSimAt` 成立；`Fin k` 版需要真机器工程（表驱动解释器 + 码表上带），
   仓库里 `Interp.lean` 已有语义接口（`acceptsInSpace_eq_state`、`Pigeonhole.card_cfg_le`），
   缺的确实是「机器」本身。
2. **`flipAccept_ignores_extension`**（§4 的同步引理）：有了它就能把
   「`FlipAccept` 强迫 `OtmAccept` 恒真」写成定理。这是**下一棒最值钱的一条**。

## 6. 建议（给主代理）

* 不要再去造 `UniversalSpaceSimAt` 的机器了（已证成了，且它是空的）；
  要么补 `Fin k` 版（真机器），要么走 §4 的同步引理把 `hflip` 形状**否掉**并改规格。
* 后者的性价比更高：一条同步引理 + 一个规格修改，就能把 `hsem` 从「缺机器」变成
  「原假设不可满足、需换成 `init` 形状」，而 `init` 形状**已经证完**。
