# NOTES_F17_CLOSE — F16 剩的三小件（全绿）

文件：`PvsNP/SeqBranchKClose.lean`（新，245 行，`lake env lean` EXIT=0，零 sorry / 零 admit，
公理 `step_lane_fix` / `run_max` / `two_lane_eq` / `wire_out_step` 全部 = `{propext, Quot.sound}`）。
未改任何已存在的 `.lean`；只新增本文件 + 本 NOTES + `scratch/audit_F.txt` 一行。

## 1. 抬步：`LaneIdle` ⇒ `m + 1 + S`（F16 §4.1）

- `def LaneIdle k Br i`：`(Br i).δ (Br i).accept g = ((Br i).accept, g, stay)` 与 reject 同款。
  **写作 `(k) (Br) (i)` 三显式参数**（F16 §5 的坑：别让 `k`/`i` 被 section variable 吃掉）。
- `step_lane_fix`：`q` 是该路自己的停机态 ⇒ 整机一步不动。
  - `i = i0`：本机已停机，`TM.step` 的 `if_pos` 直接返格局；
  - `i ≠ i0`：先证本机**不**停（`Sum.inr` 对 `Sum.inr (i0, …)` 取 `p.1` 得 `i = i0`，矛盾），
    再 `simp [seqBranchK, hidle.1, TM.move]` 收成同一格局。
- `run_lane_fix`：`c` 落在该路停机态 ⇒ `run n (mapSt (laneMap i) c) = mapSt (laneMap i) c`（对 `n` 归纳）。
- `run_max`：`run (m+1+S) = run (S-s) (run (m+1+s))`（`omega` 拆 `m+1+S = (m+1+s)+(S-s)`），
  前段用 F16 的 `run`，后段用 `run_lane_fix`。**多一个前提 `hstop`**：第 `s` 步出口确实落在
  `(Br i).accept` 或 `.reject`（这是「该路恰好 `s` 步跑完」的输入，`hlane` 只给了 `< s` 的不停）。

## 2. `two_lane_eq`：k=2 退化的路侧（F16 §4.2）

`two_lane_eq (hblank : M1.blank = M2.blank) (hidle : ∀ j : Fin 2, LaneIdle 2 (fun _ => M2) j)`
⇒ 两路任取 `j`，`mapSt pairMap (K.step ⟨inr (j,q),…⟩) = (seqBranch …).step ⟨inr q,…⟩`。
- `q = M2.accept` / `q = M2.reject`：两边都「格局不变」（K 侧 `step_lane_fix`：`j = 0` 时靠停机、
  `j = 1` 时靠 idle；`seqBranch` 侧靠 `if_pos`），`pairMap` 投影后 `rfl`。
- 其它：K 侧 `step_lane`（要 `hblank`）→ `mapSt pairMap ∘ mapSt (laneMap j) = mapSt Sum.inr`
  （定义上相等，`rfl`）；`seqBranch` 侧 `seqBranch_step_inr`。

## 3. `OutWire`：`hangHalt` 的 `Fin k` 标签环（F16 §4.3）

- `inductive Ctl (k) (Qs) | scan | pending | sub : Qs → … | out : Fin k → …`
- `hangHaltK k M ask S nout`：与 `hangHalt` 同形，唯一改动是 `Ctl.sub qs` 上
  `nout qs = some i` ⇒ 打 `out i`（`Dir.stay`），`none` ⇒ 继续跑 `S`。
  accept/reject 仍是 `Sum.inl M.accept/reject`，**`out i` 故意不停机**，留给上层 `route` 派发。
- `hangHaltK_step_out`：`nout qs = some i` ⇒ 一步 `sub qs → out i`（带子不动）。
- `hangHaltK_out_idle` / `hangHaltK_out_notHalted`：`out i` 上 `δ` 是 `stay`、且不是本机停机态。
- `routeOut : (Q ⊕ Ctl k Qs) → Option (Fin k)`，`out i ↦ some i`，其它 `↦ none`。
- **`wire_out_step`**：`seqBranchK k (hangHaltK …) Br routeOut e i0` 在
  `⟨inl (inr (out i)), …⟩` 上一**步**进第 `i` 路的 `e i` —— 由 F16 的 `step_bridge` + `rfl`（`routeOut` 定义上等于 `some i`）。

## 4. 还剩什么（给下一棒）

1. `hangHaltK` 的 **run 闭式**（`sub qs` 里 `S` 的停机判定还没接：`none` 支现在只「继续跑 `S`」，
   `S.accept/reject` 到 `nout` 的映射应由调用方在 `nout` 里给全，或补 `nout` 从 `S` 的停机态读）。
   ⚠️ 语义缺口：若 `S` 停在 `S.accept` 而 `nout` 给 `none`，`hangHaltK` 会拿 `S.accept` 当普通态继续跑
   （`S.δ accept` 的值由调用方保证 stay，或用 `LaneIdle` 型前提兜）。
2. `askRoundB` 的 k 版整机：`hangHaltK → routeOut → seqBranchK k …（第 i 路 = writeAnsK 的第 i 入口）`，
   步数账 = `hangHaltK` 闭式 + `1`（派发）+ `writeAnsK_run_one`。
3. `writeAnsK.inp` 仍是 `fun _ => blank`；要真 `init` 就 `[NeZero k]` + `⟨0, NeZero.pos k⟩`（F16 §4.4）。

## 5. 踩坑（新增）

- `subst hi`（`hi : i = i0`）会把 **`i0` 消掉**（用它替换 `i` 的方向），proof 里再写 `i0` 报
  「Unknown identifier」。改成 `rw [← hi] at *`（把 `i0` 换成 `i`，保留两边）。
- `def routeOut : (Q ⊕ Ctl k Qs) → Option (Fin k)` 写在 section 里（`Q Qs` 是 section 的隐式变量、
  不在结果类型里出现）会报「don't know how to synthesize implicit argument `Q`」——
  方程编译器收不了。**挪到 section 外**，显式 `{Q Qs : Type} {k : ℕ}`。
- `routeOut_out` 这种 `simp` 引理里 `Sum.inr (Ctl.out i)` 的左侧类型推不出来，得写
  `(Sum.inr (Ctl.out i) : Q ⊕ Ctl k Qs)`。
- `seqBranchK` 的 olean 不在 `.lake/build` 里（F16 没落盘）。要 typecheck 新文件先跑
  `lake env lean -o .lake/build/lib/lean/PvsNP/SeqBranchK.olean PvsNP/SeqBranchK.lean`（单文件，不是 `lake build`）。
