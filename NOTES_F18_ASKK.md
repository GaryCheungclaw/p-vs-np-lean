# NOTES_F18_ASKK — `k` 版整机（hangHaltK 闭式 + askRoundBK 串联）

文件：`PvsNP/AskRoundK.lean`（新，约 360 行，`lake env lean` EXIT=0，零 sorry / 零 admit）。
未改任何已存在的 `.lean`；只新增本文件 + 本 NOTES + `scratch/audit_F.txt` 一行。
`#print axioms` 逐条查过：全部 ⊆ `{propext, Quot.sound}`（本文件不用 `Classical`）。

## 1. `hangHaltK` 的子机段 run 闭式

- `step_sub_none (hbl : M.blank = S.blank) (h : nout qs = none) (hA : qs ≠ S.accept)
  (hR : qs ≠ S.reject)`：从 `sub qs` 一步 = `S` 自己一步（状态嵌回 `Ctl.sub`，带子原样）。
  要点：`hangHaltK` 的 `sub` 分支**不查停机**，所以两边要同一份 `δ` 才可比 → 必须带
  `hA/hR`（`S` 自己没停）；`hbl` 是 `move` 出空白那一格的账。
- `run_sub_prefix (t) (hnone : ∀ j < t, nout ((S.run j c).state) = none)`：
  `∀ j ≤ t`，`j` 步后格局**逐字**是 `mapSt subMap (S.run j c)`（`subMap qs = inr (Ctl.sub qs)`）。
- `run_sub (t) (hnone) (hsome : nout ((S.run t c).state) = some i)`：
  `run (t + 1) ⟨inr (sub c.state), c 的带子⟩ = ⟨inr (out i), (S.run t c) 的带子⟩`。
  **这就是「`t` 步子机 + `1` 步打标签」的闭式。**
- `run_sub_not_halted`：`sub` 段 `j < t+1` 步后 `.state` 仍 ≠ `hangHaltK.accept/.reject`
  （停机态只在 `Sum.inl` 一侧）；喂给外层 `seqBranchK` 的 `run_inl` 用。

### `none` 支怎么处理（语义缺口）

`hangHaltK` 的 `none` 支原文是「拿 `S.δ` 接着跑」。问题（NOTES_F17 §4.1）：若 `S` 停在
`S.accept` 而 `nout` 给 `none`，`hangHaltK` 会把 `S.accept` 当**普通态**继续跑。
本文件的选择是把它写成**接口条件**：

    hnA : ∀ qs, nout qs = none → qs ≠ S.accept
    hnR : ∀ qs, nout qs = none → qs ≠ S.reject

即「`nout` 必须在 `S` 的**停机态**上给出标签」。有了它，`none` 支永远拿不到已停机的 `S` 态，
`step_sub_none` 的 `δ` 对齐就是真的（不是偷懒）：**这是调用方要交的契约**，
`run_sub / askRoundBK_run` 都把它列成显式前提。缺它时 `hangHaltK` 的语义本来就是「不停机地
乱跑」，没有可证的闭式 —— 这条已在上面的定理签名里写明。

## 2. `askRoundBK` 整机

- `ansLane (v) (blank) (i0) : TM (Q ⊕ Ctl k Qs) Γ` —— `writeAnsK` 在 `Q ⊕ Ctl k Qs` 上的**抬版**：
  入口 `Ctl.out i` 一步写 `v i` 停在 `Ctl.pending`（= accept），`Ctl.scan` = reject，
  两者 `δ` 都是 `stay`（`ansLane_laneIdle : LaneIdle`）；其余态原样不动。
- `askRoundBK k M ask S nout v i0 :=
   seqBranchK k (hangHaltK k M ask S nout) (fun _ => ansLane …) routeOut (fun i => inr (Ctl.out i)) i0`
  停机态 `inr (i0, inr Ctl.pending)`。
- **`askRoundBK_run`（步数账）**：
  前提 `hbl / hnA / hnR / t / hnone / hsome`（同 §1），则

      run (t + 3) ⟨inl (inr (sub c.state)), c 的带子⟩
        = ⟨inr (i, inr Ctl.pending), (S.run t c).left, v i, (S.run t c).right⟩

  即 **`hangHaltK` 闭式 (`t + 1`) + 派发 `1`（`wire_out_step`）+ 写回 `1`（`ansLane_step_entry`）**。
  组装：`run_inl`（route=`routeOut` 在 `Sum.inl` 上恒 `none`）搬 `t+1` 步 → `wire_out_step` 派发 →
  `step_lane`（`hblank` 是 `rfl`，入口 ≠ accept/reject）搬写回步。
- `askRoundBK_halted`：`i = i0` 时出口就是接受态。
- `askRoundBK_init : init x = mapSt Sum.inl ((hangHaltK …).init x)`。

### 踩坑（新增）

1. `routeOut` 的隐式 `Q` 是**左分量**：对状态 `Q' = Q ⊕ Ctl k Qs` 要写
   `routeOut (Q := Q) (Qs := Qs) (k := k)`，写成 `Q := Q ⊕ Ctl k Qs` 会得到
   `((Q ⊕ Ctl k Qs) ⊕ Ctl k Qs) → …`（类型不匹配）。
2. `step_sub_none` 的 `qs` 必须**显式给**（`(qs := c.state)`）：`rw` 会拿 `h : nout ?qs = none`
   里的 `?qs` 去猜，猜到 `(S.run 0 c).state`（`S.run 0 c` 不是语法上的 `c`）就 `rw` 失败。
3. `(hangHaltK …).accept` 不展开时 `Sum.noConfusion h` 报「expected Eq ?m ?m」——
   先 `rw [show (hangHaltK …).accept = Sum.inl M.accept from rfl] at h`，再 `exact (by cases h)`。
4. `run_sub_not_halted` 的结论要在 **`.state` 层**（`run j …` 是 `Cfg`，`accept` 是状态）；
   直接写 `run j … ≠ accept` 类型错。用 `congrArg Cfg.state (run_sub_prefix …)` 降到状态层。

## 3. `decide` 小例（k=2，最小参数）

- `Demo.demo_sub0`：`t = 0`（`nout` 恒 `some 1`）⇒ `run 3`，头格 `v 1 = false`。
- `Demo.demo_sub1`：两态子机 `0 → 1`、`nout 0 = none, nout 1 = some 0` ⇒ 真走 1 步子机
  （`t = 1`）⇒ `run 4`，头格 `v 0 = true`；`demo_sub1_halted`：`i = i0 = 0` ⇒ 停机。
  这两个例子同时把 §1 的接口条件 `hnA/hnR`（`0 ≠ accept`、`1` 上给标签）**用实了**。

## 4. 还剩什么（给下一棒）

1. `hangHaltK` 的**判机段**闭式（`Sum.inl` 一侧：`M` 跑 `t` 步到 `ask` ⇒ `1` 步进 `scan`）——
   `AskSingle.hangHalt_pre_run` 的同构版，纯 `if` 搬（`route` 换成 `q = ask` 判），没做。
2. `hangHaltK` 的**左扫段**（`scan` 左移 `k + 2` 步到 `pending`）——`hangHalt_pre_run` 里
   已有两路版（同样靠 `hbuf : ∀ a ∈ left, a ≠ blank` + `hlen`），k 版只是把 `k` 写进去，
   没做（这是唯一剩的「整机从 `init` 起跑」的缺口）。
3. `ansLane.inp` 还是 `fun _ => blank`；要真 `init` 就 `[NeZero k]` + `⟨0, NeZero.pos k⟩`。
