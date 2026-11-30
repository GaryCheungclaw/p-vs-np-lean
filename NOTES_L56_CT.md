# NOTES_L56_CT · `CT` 站：`1^m ↦ entryTape B l m`（2026-11-30 更新）

机台：`PvsNP/SliceFamilyCT.lean`（1137 行，**green**，零 sorry）。
状态集 `CtSt L`（`2L + 11`）：`ps · ph i · hq · rw · ck · rw2 · l0 · l1 · gl · fl i · hk · acc · rej`。
`ctSteps L m = 2m² + 2mL + 7m + 4L + 6` **= 相0 `2m+2L+3` + `m` 轮 `2m+2L+4` + 末相 `m+2L+3`**。

## 已完成（可引用的定理）

| 段 | 定理 | 内容 |
|---|---|---|
| 相 0 | `ps_phase / ph_walk / ph_last / hq_phase / phase0` | `startCfg m → cfgLoop m 0`，`2m+2L+3` 步 |
| 轮内 | `rw2_phase (m k) (k<m)` | `cfgLoop m k → .l0` 远端写好计数格，`2+(m+L)` 步 |
| 回程 | `l0_phase N l r` / `l1_phase M l r` / `l1_last` | 左行过 `0^N`、过 `1^M`、最后换位 |
| 整轮 | `return_phase` / `cfgLoop_shift` 等 | `cfgLoop m k → cfgLoop m (k+1)`，`2m+2L+4` 步 |
| 归纳 | `iter_phase` / `loop_phase` | `cfgLoop m 0 → cfgLoop m m`，`m(2m+2L+4)` 步 |
| **末相机械件** | `fl_aux n` | `run n ⟨.fl ⟨i⟩, ls, some false, Zeros n ++ rs⟩` = `⟨.fl ⟨L-1⟩, ((tab.take (L-1)).drop i).reverse.map some ++ ls, some false, rs⟩`（`i.val + n = L-1`） |
| | `fl_last ls' b rs` | `run 1 ⟨.fl ⟨L-1⟩, b :: ls', some false, rs⟩` = `⟨.hk, ls', b, some (tab.get ⟨L-1⟩) :: rs⟩` |
| | `hk_nil a ha r` | `run 2 ⟨.hk, [none], a, r⟩` = `⟨.acc, [none], a, r⟩`（`a ≠ none`） |
| | `hk_phase ls' z a hz ha r hne` | `run (ls'.length+3) ⟨.hk, (ls'++[z])++[none], a, r⟩` = `⟨.acc, [none], z, ls'.reverse ++ a :: r⟩` |

自检：`tripleEq / normTape / checkOut` + 一串 `#eval`（编译期实跑，`EXIT=0` 即全过）。

## 本轮修的 3 个 error（上一棒截断处，`rw2_phase`）

1. `718:82` — `List.reverse_cons` 参数名是 `as` 不是 `l`：`(List.reverse_cons (a := X) (as := XS))`。
2. `730:13` / `731:2` — `have h1r : run 1 (cfgLoop …) := h1` 把 **Cfg 当 Prop** 写。
   改成带 RHS 的等式，用 `(run_one (c := …)).trans h1/h2/h4` 桥接（`run_one` 是 rfl）。
   ⚠️ 注意 `h2r/h4r` 的 **RHS 必须写成 `some true :: (some false :: (Ones k ++ [none]))` 那种右嵌套形态**：
   `::`(prec 67) 比 `++`(65) 紧，`a :: b ++ c` = `(a::b) ++ c`，与 `a :: (b ++ c)` 不是同一个语法项，`rw` 不认。
3. 收尾那个 `rw [cfgLoop, …]` 块删掉（`h4r` 之后目标已按 `rfl` 关闭，否则 `No goals to be solved`）。

## 还差什么（下一棒照这个做，全都已验证过形状）

### A. `final_phase : run (m+2L+3) (cfgLoop m m) = ⟨.acc, [none], ↑(contentOf tab m).head!, (contentOf tab m).tail.map some⟩`

记 `V := (tab.take (L-1)).reverse ++ [false] : List Bool`（**恒非空**）。关键恒等式：
* `V.map some = (tab.take (L-1)).reverse.map some ++ [some false]`
* `V.reverse = [false] ++ tab.take (L-1)`（`List.reverse_append` + `tab.take (L-1)` 的 reverse）
* `(tab.take (L-1)).map some ++ some (tab.get ⟨L-1⟩) :: Zeros m = tab.map some ++ Zeros m`
  （`List.take_append_getElem` + `List.map_append`）

步骤（4 段，`1 + 1 + (L-1) + 1 + hk`，合计 `m+2L+3`）：
1. `rw` 步：`cfgLoop m m = ⟨.rw, Ones m ++ [none], some false, Zeros L ++ Zeros m⟩`（`m-m=0`、`Ones 0 = []` 都是 defeq），
   `δ_rw` 写 `0` 右移，`Zeros L = some false :: Zeros (L-1)`（`Zeros_cons`）⇒
   `⟨.ck, some false :: (Ones m ++ [none]), some false, Zeros (L-1) ++ Zeros m⟩`。
2. `δ_ck_false`：只换状态进 `.fl ⟨0,hL⟩`。
3. `fl_aux (L-1) ⟨0,hL⟩`：得
   `⟨.fl ⟨L-1⟩, V.map some ++ (Ones m ++ [none]), some false, Zeros m⟩`（`take 0`/`drop 0` 化掉）。
4. 把 `V.map some` 拆成 `some v :: V'.map some`（`V ≠ []`），`fl_last` ⇒
   `⟨.hk, V'.map some ++ Ones m ++ [none], some v, some (tab.get ⟨L-1⟩) :: Zeros m⟩`。
5. `hk`：**三种情形**（`hk_phase` 要 `ls' ++ [z] ++ [none]` 形态）：
   * `m ≥ 1`：`z = some true`、`ls' = V'.map some ++ Ones (m-1)`。
   * `m = 0 ∧ L ≥ 2`：`V.tail` 末位是 `false`，`z = some false`、`ls' = V.tail.dropLast.map some`。
   * `m = 0 ∧ L = 1`：`V = [false]`、`ls = []` ⇒ 直接用 `hk_nil`（`a = some false`）。
   结果 head = `some true`（m≥1）/`some false`（m=0）；right 归一到 `(contentOf tab m).tail.map some`，用上面三条恒等式。

⚠️ `head` 是 `↑(contentOf tab m).head!`（Triple.head 是 `Option Bool`，Lean 用 `Bool → Option Bool` 的 coercion，别写成 `some`）。

### B. `ct_run`：`phase0` + `loop_phase` + `final_phase` 用 `TM.run_add` 拼；步数 `omega`。
入口 `startCfg tab hL m = ofTap (ctStTM tab hL).start (oneEntry m)` 是 `rfl`。
搬到 `ctTM : TM (Fin (2L+11))` 用 `ctTM_run_map`（`mapCfg e`，`e := ctToFin`）。

### C. `ct_space`（窄带子版，L66 只要这个）
`∀ m j, j ≤ ctsteps m → space (CT.run j (ofTap CT.start (oneEntry m))) ≤ csp*m + ksp`。
`Cfg.space = left.length + 1 + right.length`——**每段各自的「头不动带子」引理给 max 值**即可：
相0 峰值 `2m+2L+2`；轮内峰值 `≤ 2m + 2L + k`；末相峰值 `2m+L+2`。取 `csp = 3`、`ksp = 4L + 6` 这类常数（L 与 m 无关，可进 ksp）。

### D. `ctStation : Station ctTM (fun m => oneEntry m) (fun m => entryTape B l m) (fun m => ctSteps L m)`
* `blank_none`：`rfl`（`ctTM.blank = ctStTM.blank = none`，`mapEquivTM` 保 blank）。
* `exit`：由 B，取 `L' = [none]`、`q = 0`、`p = 1` 填 `PaddedTape`（`entryTape` 的 left 是 `[]`）；
  `entryTape_content` 已给出 `entryTape B l m = ⟨[], ↑(contentOf…head!), …⟩` 的内容形态。
* `safe`（**最重的一块**，还没做）：按段切分时间轴，每段证「状态始终在非停机白名单」：
  * 相0：`ps / ph _ / hq / rw`；轮内：`rw / ck / rw2 / l0 / l1 / gl`；末相：`fl _ / hk`。
  * 每段写一个 `run j`（`j ≤ 段长`）的「状态 ∈ 白名单」小归纳（`δ` 逐条 + `cases`），
    比「精确带子」的归纳便宜得多——**不要**去加强 `fl_aux/hk_phase` 的结论，它们带 head 信息太贵。
  * `acc` 只在最后一步由 `δ_hk_none` 进；`rej` 只在 `l0/l1` 见 `none` 进，而这两段头下永是 `some`。

## 坑（都踩过）

* `::` 比 `++` 紧 → 语法项不同，`rw`/`exact` 不认，务必显式括号或 `List.cons_append` 先归一。
* `cases a with | some b => …` 之后再 `rw [step_of …]` 有时匹配不上 `δ …` 的投影；
  用「**先证全变量版** `h1gen : ∀ a' x', a' ≠ none → x' ≠ none → step ⟨…a'…x'…⟩ = …`，再 `h1 := h1gen a x ha hx`」最稳。
* `induction ls generalizing a r` 后 `ih` 的参数顺序是 `(a) (ha) (r) (hne)`。
* `[...]` 列表字面量 `[y, x] ++ t` 与 `y :: x :: t` 是 defeq，但 `rw` 匹配要 `show … from rfl`。
* `List.drop_eq_nil_of_le` 要显式给长度证据；`List.take_succ` 已弃用（`List.take_add_one`，用 `l[i]?`）。
