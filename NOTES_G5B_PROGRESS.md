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

---

# 第三轮（2026-11-27 12:2x）：循环主体证完 ✅

## 本轮新增（编译绿、零 sorry、公理只 propext/Quot.sound）

* `rep_shift`（`rep_shift j a X : a^j ++ a::X = a :: (a^j ++ X)`，把 `b :: t` 形态喂给单步引理用）。
* `eat_run j L R0`（`j+2` 步）：状态 4 左行 `j` 个 `hw` 到 `hx`，涂 `hw`，状态 5。`= walk_eat + st_eat_x`。
* `bk_run j L b t`（`j+2` 步）：状态 5 右行 `j` 个 `hw` 撞 `z2`，转 6，左带得 `z2 :: hw^(j+1) ++ hw :: L`。
* `mark_run j L a t`（`j+2` 步）：状态 6 右行 `j` 个 `hm` 停 `a`，写 `hm` 回状态 2。
* **`loop_iter k X' B a t`（`4k+5` 步）**：一整圈。`k=0` 走 5 个单步；`k=k'+1` 走
  `st_chk 1 + walk_lk k' (k'+1) + st_lk_other 1 + eat_run k' (k'+2) + bk_run k' (k'+2) + mark_run k' (k'+2) = 4k'+9 = 4k+5`。
* `loop_iter_cf`：`cfH` 形态（右带可空，空时用 `hz :: []` 恒等 + `hz_ne_hm`）。
* `final_zero`（6 步）/ `final_succ j`（`4(j+1)+6` 步）/ `final_all k`（`4k+6`，含两分支）。
* `mem_drop`（`b ∈ l.drop n → b ∈ l`，纯 `propext`）。
* **`loop_main_aux p k`（`2p² + 7p + 4kp + 4k + 6` 步）** + **`loop_main N`（`2N²+7N+6` 步）**。

## 🔴 几何/步数校正（本轮实测，覆盖上一轮笔记）

上一轮笔记写 `headSteps S n = (S+1)+(n+1)+loopFrom 0 n+(4n+6)`、`loopFrom m (k+1) = loopFrom m k + (4(m+k)+5)`。
**实测不对**：`phase1` 产出 `x^(n+1)` 个计数器格，循环要跑 **`n+1` 圈**（每圈吃一格）——
即 `loopFrom 0 (n+1)`；`(w)` 那个数也只到 `4n+6` 的收尾（对应 `N=n+1` 格）。

正确总量（N := 计数器格数 = `z` 块长度）：
* 一圈 = `4k+5`（k = 已做圈数，0 起）。
* 收尾 = `4N+6`（N=0 时 = 6）。
* 合计 = `Σ_{k<N}(4k+5) + 4N+6 = 2N² + 7N + 6`。`#eval` 实测 N=1/2/3 → 15/28/45 ✓。

整机（接 `phase1`）：`headSteps S n = (S+2) + (n+2) + (2N²+7N+6)`，`N = n+1`；Θ(S+n²)。

布局（停机）：`y^(S+1) hs hw^N z2 hm^N | rest 首符号`（rest 空 → 读头在空白 `hz`）。

下一轮：`headTM_spec`（`phase1` ∘ `loop_main`，注意 `z` 块长度 = `n+1` 这层参数换算）→
`headTM_tape`（带子内容）→ `decHead`/`decHead_spec` → `headTM_decodes` → `init_eq` → `headTM_run_bool`。
解码假设：`rest` 各符号 ≠ `hm`（`loop_main` 要的就是 `∀ b ∈ R0, b ≠ hm`）。

---

# 第四轮（2026-11-27 12:2x）：主规格 + 解码 + Bool 层收口 ✅ 交付完成

## 本轮新增（编译绿、零 sorry、公理只 propext/Quot.sound/propext）

* `headSteps S n := (S+1+1) + (n+1+1) + (2*(n+1)*(n+1) + 7*(n+1) + 6)`，Θ(S+n²)。
* `rep_append_one`（`a^m ++ [a] = a^(m+1)`）、`drop_of_length`（`(Z ++ R).drop Z.length = R`）。
* **`headTM_spec`**：`phase1` ∘ `loop_main`。输入 `o^(S+1) z o^(n+1) z (Z ++ R)`（`|Z| = n+1`、`Z++R` 无 `hm`），
  停机 = `y^(S+1) hs hw^(n+1) z2 hm^(n+1) | R`。
  参数换算：`phase1` 产出 `x^(n+1)` 计数格 → `loop_main (n+1)`；`(Z++R).drop (n+1) = R` 用 `drop_of_length`。
* **`tapeBits`**（整条带子左→右 = `left.reverse ++ head :: right`，右带空时末尾留一格空白），
  `tapeBits_cons` / `tapeBits_nil`、`rev_rep`、**`rev_left`**（左带倒过来 = `y^(S+1) hs hw^(n+1) z2 hm^(n+1)`）。
* **解码器**：`decY`（数 `y` 撞 `hs`）、`decW`（数 `hw` 撞 `hz`）、`skipM`（跳过 `hm` 块）、
  `decHead`（`(decY l).bind (decW p.2).bind … some (p.1-1, q.1, skipM q.2)`）；
  `decY_rep`/`decW_rep`/`skipM_eq_self`/`skipM_rep`/**`decHead_spec`**（读回 `(S, n+1, rest)`）。
* **`headTM_decodes`**（rest 非空 → `some (S, n+1, r::rs)`）、
  **`headTM_decodes_nil`**（rest 空 → `some (S, n+1, [hz])`，那一格是填充空白）。
* **`init_eq`**：`headTM.init (unary (S+1) ++ unary (n+1) ++ z ++ rest) = cfH 0 [] …`。
* **`headTM_run_bool`**：Bool 层整机运行式（`headSteps S n` 步，停机形态写明）。
* **`headTM_decodes_pure`**：`(decHead ·).map (p.1, p.2.1)` = `(readHeader ·).map (p.1-1, p.2.1.length)` ——
  与纯函数 `Tape.readHeader` 对齐（`unary` 的哨兵差 1，和 `segTM_decU` 同一惯例）。

## 本轮踩的坑（重要，别重犯）

1. **`a :: l ++ t` 解析成 `(a :: l) ++ t`**（`::` 结合力 67 > `++` 65）。所以：
   * `cfH ?q ?L (?a :: ?r)` **不能**匹配 `ho :: rep S ho ++ X`（那是 cons 拼 append）；
     必须先 `List.cons_append` 再 `cfH_cons`（`simp only [List.replicate_succ, List.cons_append, cfH_cons]`）。
   * `decHead_spec` 里写 `hz :: rep (n+1) hm ++ rest` 实际是 `(hz :: …) ++ rest`，
     `rw [decW_rep]` 找不到 —— 必须写成 `hz :: (rep (n+1) hm ++ rest)`。
2. **`match c.right with | [] => … | _ => …` 在 `right` 是变量时不归约**（`tapeBits_cons` 报 unsolved goals）；
   要么 `cases`，要么（本轮的选法）定义成纯 `left.reverse ++ head :: right`，
   空尾那一格空白就当字面内容（`headTM_decodes_nil` 给出 `[hz]`）。
3. **`Option.bind` 要分步**：`rw [decY_rep …]` 之后先 `simp only [Option.bind_some]`，再 `rw [decW_rep …]`；
   一次性 `rw [a, b, c]` 里后面的引理匹配不到未归约的 bind。
4. **`readHeader_append` 要求第二段是 `unary z.length`**：goal 里是 `unary (n+1)`，
   先 `rw [← hlen]`（hlen : z.length = n+1）再 `Tape.readHeader_append`，最后 `simp [hlen]` 收口。
5. `headTM.init` 在 `List.map inpB` 上要做 `List.map_cons` / `List.map_nil` 才是 cons/nil 形态。

## 交付状态

`headTM` 全链闭环：`headTM_spec` → `tapeBits`/`rev_left` → `decHead_spec` → `headTM_decodes(_nil)`
→ `init_eq` → `headTM_run_bool` → `headTM_decodes_pure`。gate 全绿（3354 jobs / 527 定理 / 文档 OK）。
**下一步（G5b 之外）**：把 `headTM` 接到 `headTM.init` 的真实 `codeBits` 前缀上，
或者开始 G5c（表内取项的机器化）。
