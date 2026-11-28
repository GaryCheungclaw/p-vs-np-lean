# NOTES_P18 —— NoHaltExtra（「跑满自己步数之前不进停机态」）

更新时间：2026-11-29 00:0x（Gary 的机器，Asia/Shanghai）
提交：`b26b76a`

## 交付状态

| 目标 | 状态 |
|---|---|
| ① `mulTape_noHalt`（`PvsNP.MulOnTapeH`） | ✅ 全绿（`PvsNP/NoHaltExtra.lean`，无 sorry） |
| ② `moveBlk_noHalt`（`PvsNP.MoveBlkH`） | 🟡 15 段伴生引理全绿；主定理只差**最后一条带子重排**，草稿在 `scratch/moveBlk_noHalt_wip.lean` |

`PvsNP/NoHaltExtra.lean` 编译：`lake build PvsNP.NoHaltExtra` → `Build completed successfully`。
`PvsNP/MulOnTapeH.lean`、`PvsNP/MoveBlkH.lean` **一行未改**（全绿文件保持只读）。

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

## ② 剩下的一步（`scratch/moveBlk_noHalt_wip.lean`）

草稿里 15 段（p1/r1 … p15/r15）**全部通过**，15 次 `chain` 也全部通过；
唯一报错在最后：

```
error: PvsNP/NoHaltExtra.lean:1126:67: Tactic `rewrite` failed: Did not find an occurrence …
```

即 `e14.trans (by rw [rep_cons (g - 1) hw …, ← List.replicate_add, show …, show …])`
里 `rep_cons` 的方向/形状不对。需要的等式是：

```
List.replicate (g - 1) hw ++ (hw :: (List.replicate (p - 1 + 1) hw ++ L0))
  = List.replicate (p + g) hw ++ L0
```

`rep_cons` 是 `rep (n+1) x ++ L = x :: rep n x ++ L`（左端消耗），而这里要把
`rep (g-1) hw ++ (hw :: X)` **并成** `rep ((g-1)+1) hw ++ X`，方向相反。写法定型建议：

```lean
have hx1 : List.replicate (g - 1) hw ++ (hw :: (List.replicate (p - 1 + 1) hw ++ L0))
    = List.replicate (p + g) hw ++ L0 := by
  rw [← List.replicate_succ]            -- rep (g-1+1) hw = hw :: rep (g-1) hw  … 反向
  ...
-- 或直接用 rep_cons_rep + replicate_add：rep a hw ++ (hw :: rep b hw ++ L)
--   = rep (a+1+b) hw ++ L，再 show a+1+b = p+g by omega
```

以及右带：

```
List.replicate (UG + 1) hz ++ (ho :: T) = List.replicate (q + m + 2) hz ++ (ho :: T)
-- UG = (List.replicate (m-1) hw).length + (List.replicate (q-1+1) hw).length + 2
-- 先 simp only [List.length_replicate] 再 omega（`show … from by simp only […]; omega`）
```

> ⚠️ 关键坑：`eraseMix3` 的结论里带子长度是**未化简的**
> `(List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2`。
> 想让它和 `(m-1)+(q-1+1)+2` 这种漂亮写法对上，必须 `simp only [List.length_replicate]`
> 显式过渡（`simpa`/`show` 都试过：在 `NoHalt.congr` 的 `Cfg` 等式里 `simp` 会报
> “After simplification, term … has type … but is expected …”）。草稿的办法是
> **全程用未化简形式（UG）**，只在最后一步化简。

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
