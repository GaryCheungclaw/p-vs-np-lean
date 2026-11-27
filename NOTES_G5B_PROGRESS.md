# G5b 进度（HeadTM，2026-11-27）

分支 `g5b_261127`，起点 `34920a8`。交付文件 `PvsNP/HeadTM.lean`（已加入 `PvsNP.lean` 的 import）。

## 设计（已定稿，机器已实现）

`ΓH = Fin 10`：`0..6` = `ΓL` 的像（`hz=0, ho=1, hx=3, hy=5`），`7 = hm`（跳过标记）、
`8 = hw`（已数过的计数器格）、`9 = hs`（第一段 `z` 的哨兵）。

状态机（Nat 状态）：`0` 扫第一段（`o→y`，撞 `z` 时写 `hs` 右移）、`1` 扫第二段（`o→x`，
撞 `z2` 右移）、`2` 查位、`3` 左行过 `hm`、`4` 数计数器格（`hw` 左行，`hx→hw` 右转 `5`，
撞 `hs` 转 `7`）、`5` 右行回块、`6` 右行过 `hm` 并写标记、`7/8` 收尾右行、`9` 停机。

停机布局（左→右）：`y^S  hs  hw^n  z2  hm^n  rest`，读头在 `rest` 首符号。
精确步数：`headSteps S n = (S+1) + (n+1) + loopFrom 0 n + (4*n+6)`，
`loopFrom m (k+1) = loopFrom m k + (4*(m+k)+5)`。**Θ(S+n²)**：单带上「按计数跳 n 格」
每格都要「左行吃一格 + 右行回块」，代价平方级（这是对的，不是 big-O 糊过去）。

## 已完成（本 commit，编译绿）

* 字母表 + 15 条符号不等引理（`by decide`）。
* `headTM` 定义 + `cfH`（右带为空读空白的等价配置）。
* 17 条逐状态单步转移引理 `d0_o` … `d8_other`。
* `step_run` + 13 条单步引理（`st_chk`, `st_lk_hm`, `st_lk_other`, `st_eat_x`,
  `st_eat_hw`, `st_eat_stop`, `st_bk_hw`, `st_bk_z`, `st_bk2_hm`, `st_bk2_mark`,
  `st_ret_pass`, `st_ret_z`, `st_re2_hm`, `st_re2_stop`）。
* 计数格运算 `rep_cons_append` / `rep_succ_append` / `rep_one` / `rep_zero`。
* `headTM_pure`（= `Tape.readHeader_append`）。

## 卡点（唯一）

`List.replicate` 的下标记账。`run_add 1 (k+1)` 把步数变成 `1 + (k+1)`，而
`Nat.add` 只对**第二**参数递归 ⇒ `1 + (k+1)` 与 `k+1+1` **不 defeq**，
所以每条 rw 链的最后都要 `show 1 + (k+1) = k+1+1 from by omega` 收口，
且**不能在链首**做这个 rewrite（会顺手改掉目标侧 `rep (k+2)` 的下标）。
`walk_left`/`walk_right` 的 zero 分支已绿；succ 分支差最后一步收口（已定位到
`rw` 已自动闭环，需删掉多余的 `rfl`）。

## 下一步（照现有骨架补）

1. `walk_left`/`walk_right` succ：删掉多余 `rfl`（`rw` 已闭环）。
2. `ret_run` succ：`st_ret_pass` + `walk_right (m:=k)` 后直接 `rfl`（已定位）。
3. `re2_run` succ：`ih (hm :: L)` + `rep_cons_append k hm (hm :: L)`。
4. `scan_run`（用 `walk_right` 的泛化版，`a ≠ ho` 收尾）、`phase1`/`phase2`（按已写骨架，`cases w`）。
5. `loop_iter`：9 段拆分，段数 1, 1+j, 1, 1+j, 1, 1+j, 1, 1+j, 1（=`4(j+1)+5`），
   末段 `st_bk2_mark` 后 `cfH_2` 的 list 等式用
   `← rep_succ_append (j+1) hm …` + `rep_cons_append (j+1) hw …` 收口。
6. `final_zero`（6 步）/`final_succ`（`4(j+1)+6`，段数 1,j+1,1,j+1,1,j+2,1,j+1,1）。
7. `final_leg` → `loop_main`（对 `z` 块列表归纳，`loopFrom_shift` 已给出思路）
   → `headTM_spec` → `headTM_tape` → `decHead`/`decHead_spec` → `headTM_decodes`
   → `init_eq` → `headTM_run_bool`。
8. 所有解码引理记得带 `b ≠ hm` 假设（`decRun` 只能吃「尾首不为该符号」的串）。

## 预算教训

这次在 `List.replicate` 下标上反复撞击，1 轮编译只报 3 条错、看不出全貌，
导致 15 轮工具调用用完仍只绿了一半。下次应：先写 `rep_add`
（`rep m a ++ rep n a ++ L = rep (m+n) a ++ L`）把所有下标统一成 `Nat.add` 形态，
一次性 `simp`/`omega` 规范化，再写长链，能省 5+ 轮。
