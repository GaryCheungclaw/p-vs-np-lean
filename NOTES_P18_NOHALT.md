# NOTES_P18 —— NoHaltExtra（「跑满自己步数之前不进停机态」）

更新时间：2026-11-29 00:0x（Gary 的机器，Asia/Shanghai）
提交：`b26b76a`

## 交付状态

| 目标 | 状态 |
|---|---|
| ① `mulTape_noHalt`（`PvsNP.MulOnTapeH`） | ✅ 全绿 |
| ② `moveBlk_noHalt`（`PvsNP.MoveBlkH`） | ✅ 全绿 |

两条都：零 `sorry`；`#print axioms` 只剩 `[propext, Classical.choice, Quot.sound]`
（`moveBlk_noHalt` 实际只用到 `[propext, Quot.sound]`）。
`lake build` 全库通过。

## 已绿的件（都在 `PvsNP/NoHaltExtra.lean`）

### 通用（任意 `M : TM ℕ ΓH`，`hacc = hrej = 0`）
`TM.halted_iff_state_zero`、`NoHalt`、`NoHalt.zero/.mono/.congr/.add/.chain`、
`nohalt_step`、`TM.step_eq_move`、`TM.run_add`、
`run_state_walkR`、`run_state_walkR'`（写入符号可变）、`run_state_walkL`、`moveBlk_run_one`。

### mulTape（①）
`init_nh_full`、`init_nh`（入口 → 内层起点 `2a+10` 步）、
`inner_step_full`（一次迭代 `2P+2j+6` 步）、`inner_step_nh`、
`inner_loop_le_nh`（k 次迭代带界）、`round_step_nh`（一轮：两次界算式照搬 `round_s2a/2b/3`）、
`chain_nh`、`final_phase_nh`、`s8_back_nh`、`s4_scan_nh`、`s5_back_nh`，
**`mulTape_noHalt`**。

### moveBlk（②的伴随件）
`moveBlk_halted_iff`、`nh_step`、`walkHW_nh`、`markHW_nh`、`eraseHS_nh`、
`eraseMix_nh`、`eraseMix3_nh`、`writeHW_nh`、
以及三段手工 helper：`step_L_hs_run`、`step_L_hw_run`、`step_R_hz2_run`。

## 收尾时最后两个坑（已修，记下来免得再踩）

1. 出口左带要「反着并」：`rep (g-1) hw ++ (hw :: X)` → `rep (g-1+1) hw ++ X`，
   必须 `rw [← List.append_assoc, ← List.replicate_add, ← List.append_assoc, ← List.replicate_add]`
   （先 `show` 成 `rep 1 hw ++ …` 形式，再两轮结合律 + 合并）。
2. `congr 1` 只下降一层：`rep a hw ++ L0 = rep b hw ++ L0` 得到的是
   `rep a hw = rep b hw`（**不是** `a = b`），要再 `rw [Nat.add_comm …]` 收尾。
   `omega` 在这种「还是 List 等式」的目标上会报莫名其妙的 a:=q 反例。

## 本轮踩过的四个语义坑（下次直接照抄）

1. ⑧ `step_L_hs_run` 的 `x'`（写入符号）是 **`ho`**，不是 `hs`（新 head 才是 `hs`）。
   写成 `ho hs` 会报 `mvδ 4 ho = (5, ho, …)` vs `(5, hs, …)`。
2. ⑩ 的 `L` 必须是 **`ho :: LM`**（`eraseHS` 的结论左带是它传进去的 `L`，不是 `LM`）。
3. ⑪ 的 `L` 必须是 **`ho :: LQ2`**（`step_L_hw_run` 的 `rep j hw ++ L` 要吃出
   `rep (m-1) hw ++ (ho :: LQ2)`）。
4. `NoHalt.congr` 要的是 **整个 `Cfg` 等式**，不是 `List` 等式 ——
   要用 `congrArg (fun rr => (⟨…, rr⟩ : Cfg ℕ ΓH)) hswap`。

## 下一步（谁接谁看）

1. 打开 `scratch/moveBlk_noHalt_wip.lean`，把文件头换成 `import PvsNP.MoveBlkH` 需要的
   上下文（或直接把定理体粘回 `PvsNP/NoHaltExtra.lean` 的 `end MoveBlkH` 之前）。
2. 只改最后那段 `e14.trans (…)`：按上面的 `hx1` 思路做左带并合 + 右带 `simp only [List.length_replicate]; omega`。
3. 绿了之后：`#print axioms PvsNP.MoveBlkH.moveBlk_noHalt`
   只应剩 `[propext, Classical.choice, Quot.sound]`。
4. 把 §「本轮踩过的四个语义坑」保留在文件注释里，别删。
