# L272 · 工单① 焊完：`|x| ≤ 1` 派发（`PvsNP/CollapseExactSmallRun.lean`）

**状态：工单① 已闭合**（`small_run_nil` / `small_run_one` / 短输入打包全绿，零 sorry）。
工单②（`d = 0`）未动，留给下一张。

## 交出的东西（全部 `lake env lean` 通过，公理 ⊆ {propext, Classical.choice, Quot.sound}）

* `sq0/sq1/sq2`、`sqL0/sqL1/sqAsk`、`sqBand = sq0 ++ [false] ++ sq1 ++ [false] ++ sq2`
* `sqNext`（状态即程序计数器）+ `qNext_lt` / `qNext_zero` / `qNext_succ` / `qNext_jump`
* 程序带索引：`band_block0/1/2`（三段 `sqBand[v-1]` 的取值）、`sq0_length/sq1_length/sq2_length`
* `smallOTM s : OTM (Fin (sqAsk s + 3)) Γ₅`（`δ` 恒 `Dir.stay`，纸带不动，靠 `wr` 追加缓冲）
* 单步语义：`smallOTM_ostep_zero`（派发）、`smallOTM_ostep_jump`（三个跳转态 → ask）
* `orun_add'`（本地 `orun` 可加性，避免依赖重文件 `SliceFamilyOracle`）
* **`small_run_nil`**：`orun (sqL0+2) []= ⟨ask, [], ␣, []⟩`，缓冲 `codeQuery s [] (0^d+d)`（要求 `1 ≤ d`）
* **`small_run_one`**：`orun (sqL1+2) [b] = ⟨ask, [], inp b, []⟩`，缓冲 `codeQuery s [b] (1+d)`
* 打包：`smallSteps_poly`（`PolyBoundedSteps (fun _ => sqAsk+3)`，`D=0`）+
  **`small_run_small`**（`|x| ≤ 1 ⇒ ∃ T ≤ sqAsk+3，停在 ask 且缓冲 = codeQuery s x (|x|^d+d)`）

## 设计定稿（比 L268 草稿改了两处，都是必须的）

1. **状态布局加了「跳转态」**：块 0 发射 `1..L₀`、跳转 `L₀+1`；块 1 发射 `L₀+2..L₀+L₁+1`、
   跳转 `L₀+L₁+2`；块 2 发射 `L₀+L₁+3..L₀+2L₁+2`、跳转 `L₀+2L₁+3`；`ask = L₀+2L₁+4`。
   理由：`emitRun` 的 `hδ` 要求 `δ ⟨i0+j⟩ = ⟨i0+j+1⟩` 对所有 `j < |C|` 成立，所以块末态必须
   右走到一个**独立**跳转态，不能直接从块末态跳 `ask`（L268 草稿就是死在这）。
2. **程序带插假符号**：单条带 `sqProg[v-1]` 在跳转态会错位一格（块 1 的索引对不上 `sq1[0]`）。
   改成 `sqBand = sq0 ++ [false] ++ sq1 ++ [false] ++ sq2`，两个假符号正好落在两个跳转态的
   索引位；跳转态 `wr = none`（`smallOTM_wr_none`），假符号永远发不出去。

## 四个 Lean 坑（比 L268 多两条）

1. 匿名 binder 让 `omega` 失明 ⇒ 签名 binder 必须命名（`(hj : j < C.length)`）。
2. `M.toTM.6 ≠ M.δ`（语法不同，虽然 defeq）⇒ 手工单步证明里 **`rw` 的 pattern 会写成 `.δ`
   而目标里是 `.toTM.6`**，`rw` 找不到。解法（本文件实测）：先 `rw [wr = none]`，再
   `simp only [smallOTM]` 把结构字面量整个展开（`δ` 变成 lambda 应用、`.2.2` 直接归约），
   最后 `simp only [hnext, TM.move, ...]` 收尾。**这一招是本轮的关键突破。**
3. `omega` 不展开 `def` ⇒ 先 `rw [hA] at hv` / `simp only [sqAsk, sqL0, sqL1] at hL1 hj ⊢`。
   注意：`sqL0/sqL1` 是 def，和 `(sq0 s).length` 是两个不同的原子 ⇒ 必须把**含 `hj` 的
   假设也一起 `simp only`**（`at hL1 hj ⊢`），否则 `omega` 看不到 `j < |sq1|` 与 `sqL1` 的关系。
4. `PvsNP.q0/q1/q2` 已被 QTree 占用 ⇒ 短名全加 `sq` 前缀。
5. `simp only [X]` 若对目标无效会**报错**（"made no progress"）而不是静默跳过 ⇒ 在
   `by simp only [sqL1]; omega` 这种地方，若 `sqL1` 不在目标里就得改用
   `by simpa only [sqL1] using hj`。
6. `Fin` 的 `isLt` 是 Prop：两个 `⟨a, h1⟩`/`⟨a, h2⟩` 不是 defeq，`rw`/`show` 会失败。
   单步 δ 等式用 `refine Prod.ext (Fin.ext ?_) rfl` + `simp only [Fin.val_mk]` 绕开。

## 工单②（`d = 0`）—— 未动，下一张

`chain_emit_bits` 前半截已证；注意 `unary 1 = [true, false]`，尾巴是 `[true,false] ++ codeTail s`。
`d = 0` 时 `|x|^0 + 0 = 1`，三条短输入的常数串都要重算（`0^0 = 1`！别沿用 `hd : 1 ≤ d`）。

## 编译

```
export PATH="$HOME/.elan/bin:$PATH"
nice -n 10 lake env lean PvsNP/CollapseExactSmallRun.lean
```
依赖 olean：`PvsNP/CollapseExactSmall.olean`（本轮已用 `-o` 编好；若缺，先
`lake env lean -o .lake/build/lib/lean/PvsNP/CollapseExactSmall.olean PvsNP/CollapseExactSmall.lean`）。
