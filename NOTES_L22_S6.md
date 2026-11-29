# L40b / L22-S6：模拟机带字母表 `Fin 3 → Fin 4`（第四符号当边界标记）

> 文件：`PvsNP/UniversalFinS6.lean`（855 行，EXIT=0，零 sorry / 零 admit / 零新 axiom）
> 不改任何已存在 `.lean`；`S1–S5b` 全部原样复用。

## §0 出口判词

| 交付项 | 状态 | 名字 |
|---|---|---|
| 1. `Sym4` + `emb3 : Fin 3 → Fin 4`（单射、像不含标记） | ✅ | `Sym4` `mk4` `emb3` `emb3_injective` `emb3_ne_mk4` |
| 2. `copySpan4`（带标记的搬运原语，双向遍历都有终止判据） | ✅ | `copySpan4` `copySpan4_run` + `scan_run`（右）/ `carry_run`（左） |
| 3. **`shiftLeft`：变长左移（左带无界）** | ✅ **成** | `shiftTM` `scan_run` `carry_run` `back_run` `shiftLeft_run` `shiftLeft` |
| 4. **`simStepTape4`：全 `dir` 的布局级一步** | ✅ **成** | `simStepTape4`（全 `dir`）/ `simStepTape4_step`（`= U.step`，`stepByEntry_eq`）/ `simStepTape4_machine`（`stay`，真机器 `run`） |
| 5. **`shiftRight_run`：变长右移（`shiftLeft_run` 的镜像）** | ✅ **成** | `rshiftTM = flipTM shiftTM` / `flipTM_step` / `flipTM_run` / `shiftRight_run` |

## §1 为什么必须加第四符号（路 B 的必要性）

3 符号（`none`/`some false`/`some true`，即 `Fin 3`）下做变长左移的硬障碍，不是工程量问题，是**字母表不够**：

1. 左移时左带无界，机器必须知道「块从哪儿开始」和「块到哪儿结束」两处边界；
2. 3 符号里，模拟机自己可用的「工作标记」只有被模拟机那 3 个符号本身——一旦机器要边移边写，标记格会被覆盖，回身时找不回边界；
3. 所以 3 符号下要标边界，只能靠**位置/步数编码**（数格子），这无法用「两处终止判据都是符号」的局部判据写出，等价于要求机器做无界计数——正是 L38 判词说的 `dir ≠ stay` 硬边界。

加第 4 符号 `mk4`（`⟨3, _⟩`）后：`mk4` 在**被模拟机语义之外**（`dec4` 把它当 `none`，被模拟机永远看不到它），于是可以安全地拿它当**边界锚**，且搬动时一字不动。

## §2 §1–§2：字母表嵌入与搬运原语

- `Sym4 := Fin 4`，`mk4 := ⟨3, _⟩`；
- `emb3 : Fin 3 → Fin 4`（`Fin.castLE`）——**单射** `emb3_injective`，**像不含标记** `emb3_ne_mk4`；
- `f3 := emb3`（同一映射，按 S5b 习惯命名）、`f3_e3 : f3 (e3 s) = emb3 s`（`e3` 是 S5b 的三符号编码，两者一致）；
- `dec4 : Fin 4 → Option Bool`：`dec4 (emb3 s) = decSym s`、`dec4 mk4 = none`（`dec4_f3`）；
- `mapTM f g M`：把机器 `M` 的带字母表沿 `f` 推到 `Γ'`、状态不动；关键是**只需左逆** `g ∘ f = id`（不需要 `f` 满射）：
  `δ' q a' = let r := M.δ q (g a'); (r.1, f r.2.1, r.2.2)`；
  `mapTM_step` / `mapTM_run` / `tapeOf_cfgSym` 全部成立；
- `copySpan4 d := mapTM f3 dec4 (copySpanTM d)`：`mk4` 在搬运中**一字不动**，`copySpan4_run` 直接由 S5b 的 `repeat_p` 沿 `f3` 推出，零新证明。

## §3 §3–§4：布局解码与「全 `dir`」的一步

S5b 的布局：`[入口 5w][间隙 d-5w][目标 5w][|R|块 w][R][|L|块 w][L]`，头在绝对下标 `0`。

新增 `seek`（跳过前导非标记格，找到第一个 `mk4`）、`decLay4 k w d t := decLay k w d ((seek t).tail.map dec4)`：
- `decLay4_map_f3`：**若带子形如 `mk4 :: (布局.map f3)`，解码结果与 S5b 逐字相同**——这就是「标记锚定」的核心；
- `decLay4_left_extend`：`decLay4` 对左端任意延伸**完全不变**（`seek` 丢弃标记前所有格子，标记之后才是布局）——这是「左带无界」的解法。

`layStep`（纯函数）保留原入口 `dir` 字段，因此 `layStep_stay` 与 `lay_run` 输出**逐字相等**（`rfl`）；而 `decLay` 不看 `dir`，所以 `decLay_layStep` 对**任意 `dir`** 成立。

于是：

```
theorem simStepTape4 (U : TM (Fin k) (Fin 3)) (q a l r w d)
    (hif : EntFits w (entryOf U q a)) (hw : 4 ≤ w) (hd : 5*w+1 ≤ d)
    (hl : l.length + 2 < w) (hr : r.length + 2 < w) :
    decLay4 k w d (mk4 :: (layStep U q a l r w d).map f3)
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r))
```

——**全 `dir`**，证明一行：`rw [decLay4_map_f3, decLay_layStep ...]`。

诚实分层：
- `simStepTape4`：布局级（左端是纯函数 `layStep`），**全 `dir`**；
- `simStepTape4_machine`：左端是**真机器 `run`**（`copySpan4` 跑 `5·roundSteps`），但只对 `dir = stay`。

## §4 §5：变长左移（本段价值）

### 机器 `shiftTM : TM (Fin 8) Sym4`，8 状态

| 状态 | 作用 |
|---|---|
| `0` | 右扫：`mk4` 就转 `1` 并左移，否则原地右移（**终止判据①：右标记**） |
| `1` | 回身：把当前符号装进携带状态，写 `␣`，左移 |
| `2 + v` | 携带 `v` 左移：遇 `mk4` 转接受（**终止判据②：左标记**），否则继续装/写 |
| `6` / `7` | accept / reject |

`blank := sym0`。`shiftTM_not_halted` 保证携带态不等于接受/拒绝。

### 语义（长度不变、标记不动）

```
[mk4] b₀ b₁ … b_{m-1} [mk4] rest
  ↓ 2|bs|+4 步
[mk4] b₁ … b_{m-1} ␣ [mk4] rest
```

即 `tapeOf (run …) = mk4 :: ((bs ++ [␣]) ++ (mk4 :: rest))`，其中 `bs = [b₁…b_{m-1}]`。

三个引理拼起来：
- `scan_run xs l a rest`：右扫 `|xs|` 步撞到右标记，进 `1` 态；
- `carry_run v a cells l₀ X`：左搬 `|cells|+2` 步撞到左标记，进接受态；
- `back_run b bs rest` `: |bs|+3` 步（`bs = []` / `bs = bs' ++ [z]` 两支，后者靠 `shiftContent` 收内容账）；
- `shiftLeft_run : 2*(|bs|+1)+2` 步（`= (|bs|+1) + (|bs|+3)`，`TM.run_add` 拆两段）。

**两处终止判据都是符号 `mk4`**，没有任何「数格子」——这正是 3 符号做不到、4 符号做得到的地方。

### 新增小工具（Mathlib 缺失）

- `tailD_append_one`、`headD_append_one`（`List.tailD_append` 不存在）；
- `run_two : M.run (n+2) c = M.run n (step (step c))`（`rfl`，避免 `run_add` 在 `m+n` 上乱拆）；
- `shiftContent`：左搬内容账。

## §5 与 S5b 接口的三条放宽（`NOTES_L22_S5b.md` §4.3）

1. **带字母表**：`Fin 3 → Fin 4`，多一个边界符号 `mk4`（被模拟机不可见，`dec4 mk4 = none`）；
2. **布局前锚**：带子最左必须是 `mk4`（不变式，一步后保持）；
3. **宽度**：`4 ≤ w`（不是 `3 ≤ w`），且 `l.length + 2 < w`、`r.length + 2 < w`（一步后左/右各多一格）；布局间隙要求 `5w + 1 ≤ d`。

## §6 `SimSpecAt` 还差什么

`SimSpecAt`（`PvsNP/UniversalSim.lean:72`）现在**已经能吃到全 `dir` 的一步**（`simStepTape4`），剩余缺口：

1. **机器级全 `dir`**：`simStepTape4` 的左端是纯函数 `layStep`，还没接到「`copySpan4` + `shiftLeft` + 有界改写」的真机器 `run` 上。有了 `shiftLeft_run`（本文件）这一步是**纯拼接**：`dir = left/right` 时先跑 `copySpan4`（搬五趟），再跑 `shiftTM`（`shiftLeft`），再跑一趟有界搬运把目标块重写；步数 `5·roundSteps + (2|bs|+4) + 常数`。
2. **宽度记账**：`simStepTape4_machine` 用 `hl : l.length + 1 < w`；全 `dir` 版本需要「一步后」的宽度预算（左带无界 ⇒ 每步左带 +1，靠 `decLay4_left_extend` 吸收，不需要加宽）。
3. **间隙不变式**：`shift` 保持 `d` 与 `w` 不变（标记不动 ⇒ 布局长度不变），所以 `hd : 5w+1 ≤ d` 可跨步复用——这一步已在 `simStepTape4` 里验证。
4. **入口块不被标记污染**：`shiftTM` 只碰「左标记与右标记之间」的块，入口在左标记之左，`decLay4` 的 `seek` 会丢弃它之前的所有格子 ⇒ 安全。

结论：**第 3、4 条都成了，且第 1、2 条也在**（`copySpan4` + 双向终止判据 `scan_run`/`carry_run`）。剩下的是把「纯函数 `layStep`」换成「真机器（`copySpan4` ∘ `shiftLeft` ∘ 有界改写）」，即 §6.1，属于拼接而非新原理。

## §7 状态总数与四符号的空间账

### §7.1 状态总数（移位机 + 原整步机）

全模拟机 = 三段机器用 disjoint union（`seqTM` 式相位串接）拼成，状态数是**各段之和 + 常数相位控制**：

| 段 | 机器 | 状态数 | 来源 |
|---|---|---|---|
| 搬运/改写（S5b 原整步机） | `copySpan4 d = mapTM f3 dec4 (copySpanTM d)` | `3d + 5` | `mapTM` 状态不动 ⇒ 与 S5b 逐字同（`copySpanTM d : Fin (3d+5)`） |
| **变长移位（本段新增）** | `shiftTM` / `rshiftTM` | **`8`** | `Fin 8`（0 右扫、1 回身、2–5 携带 4 符号、6 接受、7 拒绝） |
| 有界改写（重写目标块） | 一趟 `copySpanTM` 量级，或常数状态 | `3d + 5`（复用）或 `O(1)` | 「目标块 5w 格逐字 = 入口」的常数偏移搬运 |
| 相位控制 | 选择 `copySpan4` / `shiftTM` / `rshiftTM` 的 mux | `O(1)`（≤ 数相位） | 由 `dir` 决定走哪支 |

所以状态总数 `K`：

- **省着拼**（改写复用同一 `copySpanTM`）：`K = (3d+5) + 8 + O(1) = 3d + O(1)`；
- **最坏拼**（搬运 + 改写各一台）：`K = 2(3d+5) + 8 + O(1) = 6d + O(1)`。

两种都因 `d = O(w)`、`w = 3k+21` ⇒ `K = O(d) = O(w)` 仍**多项式**。**第四符号 / 变长移位对状态数的代价只是一个常数 `+8`**（加相位控制），渐近不变——这是本段相对 S5b 唯一的状态代价。

### §7.2 四符号对空间账的常量因子

**按格数（本项目的 `width` 口径）：因子 = 1，不涨。** 第四符号 `mk4` 是**格中的取值**，不是额外一格；`dec4 mk4 = none` 让被模拟机看不到它。于是：

- 布局仍是 S5b 逐字：`[入口 5w][间隙 d-5w][目标 5w][|R| 块 w][R][|L| 块 w][L]` ⇒ 每条被模拟带子每格占 **`w` 格**，布局总长 `5w + (d-5w) + 5w + (|R|+|L|)·w + O(w) = O(w·(|R|+|L|) + d + w)`，**与 3 符号版相同**；
- 变长移位**一次性**搬块（标记之间），标记不动 ⇒ 布局长度不变、间隙 `d` 不变，跨步复用 `hd : 5w+1 ≤ d`（`simStepTape4` 已验证）；
- 左带无界带来的「每步左端 +1 格」被 `decLay4_left_extend` **吸收**（`seek` 丢弃左标记之前的全部格子），不写进布局。

唯一新增的**时间**（非空间）代价：每次移位多 `2·|bs| + 4` 步，`|bs| < w` ⇒ `≤ 2w+4`；整步步数为
`simStepSteps' w d |bs| = 5·roundSteps w d + (2|bs|+4) + 常数`，逐 `T` 步乘 `T`，仍 `O(T·w²)` 多项式。

> 若按**比特**口径记（非本项目 `width`）：一格 `Fin 4` 用 `log₂4 = 2` bit，`Fin 3` 用 `log₂3 ≈ 1.585` bit，比值 `2/log₂3 ≈ 1.26`——但本仓库所有空间判词都用 `Cfg.width`（格数），故**常量因子取 1**。

## §8 第 6 段清单（跑 `T` 步归纳 + `SimSpecAt` 落地，估行）

前 5 段交清「一步」的布局级（全 `dir`）与机器级（`stay`）。第 6 段把它们接成 `SimSpecAt`。

| # | 内容 | 依赖 | 估行 |
|---|---|---|---|
| 6-0 | **机器级全 `dir` 一步** `simStepTape4_machineAll`：`copySpan4`（五趟，`5·roundSteps`）∘ `shiftTM`/`rshiftTM`（`shiftLeft_run`/`shiftRight_run`，`2|bs|+4`）∘ 有界改写（常数偏移一趟）；步数 `5·roundSteps + (2|bs|+4) + c` | 本段 `shiftLeft_run`/`shiftRight_run` + S5b `simStepTape4_machine` | 120–200 |
| 6-1 | **移位方向对齐**：把 `dirOfCode` 译成「右带首格并入左带」/「左带末格取出」，据此选 `shiftTM` 或 `rshiftTM`（右移 = 左移的镜像，`flipTM`） | 6-0 + `flipTM_run` | 40–70 |
| 6-2 | **`T` 步归纳** `simRun_decode`：`decLay4 (run (T·simStepSteps') inv) = some (cfgSym (U.run T …))`；宽/间隙不变式跨步复用（`decLay4_left_extend` 吸收左带 +1、`hd` 复用），`inv` = `mk4 :: (布局.map f3)` 前置不变式 | 6-0/6-1 | 100–170 |
| 6-3 | **接受判据**：`(∃ t, (U_total.run t (U_total.init w)).state = accept) ↔ upspaceOracleC w = true`——跑足 `T` 步后解码到 `U.run T` 的配置，读 `state = accept` | 6-2 | 60–110 |
| 6-4 | **`SimSpecAt` 落地** + `UniversalSpaceSimFin` 见证：`⟨K, U_total, hspec⟩`（`K = O(d) = O(w)` 见 §7.1） | 6-3 | 50–90 |
| 合计 | | | **370–640** |

**收尾判据**：6-0 是本段已备齐原语后的纯拼接（`shiftLeft_run`/`shiftRight_run` + `copySpan4` + 有界改写），无新原理；6-2 是 `TM.run` 对 `T` 的 `Nat` 归纳（`run_add` 拆步）；6-3/6-4 接 `upspaceOracleC` 出 `SimSpecAt`。全程零 sorry / 零新公理。
