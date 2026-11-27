# G5b 进度（HeadTM，2026-11-27）

分支 `g5b_261127`。交付文件 `PvsNP/HeadTM.lean`（已加入 `PvsNP.lean` 的 import）。

## 设计（已定稿，机器已实现）

`ΓH = Fin 10`：`0..6` = `ΓL` 的像（`hz=0, ho=1, hx=3, hy=5`），`7 = hm`（跳过标记）、
`8 = hw`（已数过的计数器格）、`9 = hs`（第一段 `z` 的哨兵）。

状态机（Nat 状态）：`0` 扫第一段（`o→y`，撞 `z` 时写 `hs` 右移）、`1` 扫第二段（`o→x`，
撞 `z2` 右移）、`2` 查位、`3` 左行过 `hm`、`4` 数计数器格（`hw` 左行，`hx→hw` 右转 `5`，
撞 `hs` 转 `7`）、`5` 右行回块、`6` 右行过 `hm` 并写标记、`7/8` 收尾右行、`9` 停机。

停机布局（左→右）：`y^S  hs  hw^n  z2  hm^n  rest`，读头在 `rest` 首符号。
精确步数：`headSteps S n = (S+1) + (n+1) + loopFrom 0 n + (4*n+6)`，
`loopFrom m (k+1) = loopFrom m k + (4*(m+k)+5)`。**Θ(S+n²)**。

⚠️ **几何校正（本轮实测，重要）**：`z2 = hz`，所以状态 5「右行回块」不会跨进 `z` 块 ——
它在计数器块里右行（跨 `hw`），到 `z2` 就停（`d5_z`）。`z` 块里的标记行走由状态 6 干
（`d6_other` 写 `hm`）。因此循环体里 `z` 块可以含任意符号（含 `hz`）也不影响正确性 ——
这一点上一轮的笔记里写反了，写 `loop_iter` 时务必按本条。

## 已完成（编译绿、零 sorry）

* 字母表 + 16 条符号不等引理（`by decide`）。
* `headTM` 定义 + `cfH`（右带为空读空白的等价配置）。
* 21 条逐状态单步转移引理 `d0_o` … `d8_other`。
* `step_run` + 18 条单步引理（`st_chk`, `st_lk_hm`, `st_lk_other`, `st_eat_x`,
  `st_eat_hw`, `st_eat_stop`, `st_bk_hw`, `st_bk_z`, `st_bk2_hm`, `st_bk2_mark`,
  `st_ret_pass`, `st_ret_z`, `st_re2_hm`, `st_re2_stop`, `st_s0_o`, `st_s0_z`,
  `st_s1_o`, `st_s1_z`）。
* 计数格运算：`rep_cons_append` / `rep_succ_append` / `rep_one` / `rep_zero` /
  **`rep_add`**（`rep m a ++ rep n a ++ L = rep (m+n) a ++ L`）。
* **行走引理（本轮新增）**：`walk_lk`（状态 3 左行 `j` 个 `hm`，`j+1` 步）、
  `walk_eat`（状态 4 左行 `j` 个 `hw`）、`walk_bk`（状态 5 右行 `j` 个 `hw` 撞 `hz`）、
  `walk_bk2`（状态 6 右行 `j` 个 `hm` 停 `a`）、`walk_ret`（状态 7 右行 `j` 个 `hw` 撞 `hz`）、
  `walk_re2`（状态 8 右行 `j` 个 `hm` 停 `a`）。
* **收尾合成**：`ret_run`（`(j+1)+1` 步，状态 7 → `cfH 8`）、
  `re2_run`（`(j+1)+1` 步，状态 8 → `cfH 9`）。
* **扫描合成**：`scan1`（状态 0，`j+1+1` 步，`o^(j+1) ↦ y^(j+1)`，`z ↦ hs`）、
  `scan2`（状态 1，`j+1+1` 步，`o^(j+1) ↦ x^(j+1)`，`g ↦ g` 转状态 2）、
  `phase1`（`(S+2)+(n+2)` 步，两段合一，得 `cfH 2 (z2 :: x^(n+1) :: hs :: y^(S+1) :: L0) t`）。
* `headTM_pure`（= `Tape.readHeader_append`）。

## 踩过的坑（照抄，别再撞）

1. **`rw` 的自动闭环用 reducible 透明度**：`List.replicate 0 a ++ L` 与 `L` 是 defeq
   （`rep_zero` 靠 `rfl` 就绿），但 `rw [Nat.zero_add]` 之后**不会**自动 `rfl` 收口
   （报 "unsolved goals"）。解决：`rw [Nat.zero_add, List.replicate_zero, List.nil_append]`
   或 `exact`（`exact`/`apply` 用默认透明度，能展开 `replicate`）。
2. **`TM.run_add` 的显式参数顺序是 `(M) (m) (n) (c)`** —— `M` 在最前，直接
   `TM.run_add (j+1) 1` 会把 `j+1` 塞给 `M`。必须写 `TM.run_add (M := headTM) (j+1) 1`。
3. **`replicate` 下标记账统一用 `rep_cons_append` 收口**：succ 分支的右端总是
   `replicate k a ++ a :: (a :: X)`，用 `rep_cons_append k a (a :: X)` 一步变成
   `replicate (k+1) a ++ a :: X`，不需要 `simp`/`append_assoc`。
   步数下标一律写成 `j + 1 + 1` 形态，succ 时用 `show k+1+1+1 = 1 + (k+1+1) from by omega`。
4. **`cfH` 在符号列表上不 reduce**（`cfH q L X` 只在 `X` 语法上是 `[]` 或 `a :: r` 时才归约），
   所以批量行走的中段一律用 `⟨⟩` 形态的单步引理（要求右带非空），只在**最后一步**用
   `cfH` 形态（`st_lk_other`/`st_s0_z`/`st_re2_stop` …）；需要 `cfH` 展开时显式
   `rw [cfH_cons]`。

## 下一步（留给下一轮；顺序别乱）

1. **`eat_run`**：状态 4 段 = `walk_eat` 后 `st_eat_x`（右转 5）或 `st_eat_stop`（撞 `hs` 转 7）。
   注意状态 4 的头一格是 `hx` 还是 `hw` 要分两支。
2. **`bk_run`**：`walk_bk` + `st_bk_z` → `cfH 6`；再 `walk_bk2` + `st_bk2_mark` → `cfH 2`。
   合起来是一整圈 `loop_iter`：段数 `1, 1+j, 1, 1+j, 1, 1+j, 1, 1+j, 1` = `4*(j+1)+5`。
   末步 `cfH 2 (hm^(j+2) ++ ...)` 的 list 等式：`← rep_succ_append` + `rep_cons_append`。
3. **`final_zero`**（6 步）/`final_succ`（`4*(j+1)+6` 步），用 `ret_run` + `re2_run`。
4. `loop_main`（对 `z` 块列表归纳）→ `headTM_spec` → `headTM_tape` →
   `decHead`/`decHead_spec` → `headTM_decodes` → `init_eq` → `headTM_run_bool`。
5. 所有解码引理记得带 `b ≠ hm` 假设（`decRun` 只能吃尾首不为该符号的串）。

## 预算教训

第一轮在 `List.replicate` 下标上反复撞击，15 轮只绿一半。本轮先补 `rep_add`、
统一 `Nat.add` 形态，再写长链，四步一次通过（编译 3 轮内清零）。以后照此办理。
