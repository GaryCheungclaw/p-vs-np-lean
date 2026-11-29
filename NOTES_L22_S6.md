# L40b / L22-S6：模拟机带字母表 `Fin 3 → Fin 4`（第四符号当边界标记）

> 文件：`PvsNP/UniversalFinS6.lean`（730 行，EXIT=0，零 sorry / 零 admit / 零新 axiom）
> 不改任何已存在 `.lean`；`S1–S5b` 全部原样复用。

## §0 出口判词

| 交付项 | 状态 | 名字 |
|---|---|---|
| 1. `Sym4` + `emb3 : Fin 3 → Fin 4`（单射、像不含标记） | ✅ | `Sym4` `mk4` `emb3` `emb3_injective` `emb3_ne_mk4` |
| 2. `copySpan4`（带标记的搬运原语，双向遍历都有终止判据） | ✅ | `copySpan4` `copySpan4_run` + `scan_run`（右）/ `carry_run`（左） |
| 3. **`shiftLeft`：变长左移（左带无界）** | ✅ **成** | `shiftTM` `scan_run` `carry_run` `back_run` `shiftLeft_run` `shiftLeft` |
| 4. **`simStepTape4`：全 `dir` 的布局级一步** | ✅ **成** | `simStepTape4`（全 `dir`）/ `simStepTape4_machine`（`stay`，真机器 `run`） |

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
