# NOTES D29：`singleTM` 相间 run（平移不变）

验证：`lake env lean PvsNP/SingleRun.lean` → **0 error**（只有 3 条 `if_false` deprecated 警告）；
`#print axioms`：`run_shift` = `[propext, Quot.sound]`、`step_shift` = `[propext]`、
`cross_shift` = `[propext, Classical.choice, Quot.sound]`。零 sorry / 零 admit；未改任何已有 `.lean`。

> 注：`PvsNP/SinglePhase.olean` 本来不存在（D28 只用 `lake env lean` 验过、没出 olean），
> 为了让新文件能 `import`，我跑了一次
> `lake env lean -o .lake/build/lib/lean/PvsNP/SinglePhase.olean PvsNP/SinglePhase.lean`（0 error，不改源文件）。

## 1. 成了什么（`PvsNP/SingleRun.lean`）

* `move_eq` / `move_eta` / `move_state` / `move_tape`：`singleTM` 与相机器 `M` 共用一张 `TM.move`
  （条件 `M.blank = hz`），且 `move` 的带子部分与状态参数无关。这四条是「平移」的地基。
* `step_shift`：一步平移。
  ```
  (singleTM n c).step ⟨o+q, l, a, r⟩ = ⟨o + (M.step ⟨q,l,a,r⟩).state, (…).left, (…).head, (…).right⟩
  ```
  前提：`o+q < bnd`、`bnd ≤ 49+c+n`、`singleδ (o+q) g = o + M.δ q g`（带 `o+(M.δ q g).1 < bnd`）、
  `q ≠ M.accept`、`q ≠ M.reject`。
* **`run_shift`（主定理，相间 run）**：
  ```
  (singleTM n c).run k ⟨o+q,l,a,r⟩
    = ⟨o + (M.run k ⟨q,l,a,r⟩).state, (M.run k …).left, (…).head, (…).right⟩
  ```
  前提只有一条「安全」假设：`∀ j, o + (M.run j ⟨q,l,a,r⟩).state < bnd ∧ state ≠ accept ∧ state ≠ reject`
  （即**整段都不落 accept/reject、不出块**；比 `j < k` 强一点，换掉了归纳里的下标搬运）。
  归纳只在一处用到 `run_add`（`M.run j (M.step c) = M.run (j+1) c`）。
* `cross_shift`（相五实例）：`q < 5` 时直接套，安全性由现成的 `delta_lt` / `run_lt` 给，
  不用新证任何东西 —— 证明这就是「相间 run 的用法模板」（~10 行）。
* `mulU_block_width_insufficient` + `mulU_step_would_need`：见 §3。

## 2. `singleTM_run` 拼到第几相

只拼到**相五（crossTM）**能无条件套（`delta_lt`/`run_lt` 齐全）。其余三相差的是同一种东西：

| 相 | 缺的前提 | 要补的引理（一句话） |
|---|---|---|
| `mulU` | **块宽本身错了**（§3） | 先把块改成 `[0,31)`（工作态到 30），再补 `mulUδ_lt : q<9 → (δ q g).1 < 31` |
| `roundMove c` | `o + (δ q' g).1 < bnd` 没有现成引理 | `rmδ_lt : q' ≤ 11+c → (δ q' g).1 ≤ 11+c`（`delta` 是 if 链，`split <;> omega` 即可） |
| `addU` | 同上 | `addUδ_lt : q' < 9 → (δ q' g).1 < 10`（`addU` 的 δ 只有 0/1/2 三个工作态，很好证） |

补完这三条，「δ 不出块」就有了，`run_shift` 各套 ~10 行即可得四条 `run_shift_rm1/addU/rm2/mulU`；
再把 4 条 `switch_*` 各接一步（`switch` 都是 `Dir.stay`，带子不动），就是完整的
`singleTM_run = 相一 + 相接 + 相二 + … + 相五`。**本轮没做，卡在上表三条 bound 引理 + §4 的形状**。

## 3. 核对结论 A：`mulU` 块宽 `[0,10)` 不够（机器证明，不是口头）

`PvsNP.MulU.mulU` 的工作态到 **30**：`d2_hz : δ 2 hz = (20, ho, left)`、`d0_hx : δ 0 hx = (30, hz, right)`、
`d2_ho : δ 2 ho = (10, ho, left)`（还有 11/12/13/21）。
`singleδ` 的相一块是 `[0,10)`，`lift` 只要 `o + 出态 ≥ 10` 就把状态改成全程停机态 `49+c+n`：

```lean
theorem mulU_block_width_insufficient (n c : ℕ) :
    singleδ n c 2 hz = (49 + c + n, ho, Dir.left)   -- 而 mulU 走的是 (20, ho, Dir.left)
```

⇒ D28 那台 `singleTM` 在 `mulU` 相**第一次遇到 `b = 0`（`20`）或 `a = 0`（`30`）分支就直接「停机」**，
不会真的跑完 `mulU`。修法：相一块改 `[0,31)`（`9` 仍是 accept，相接规则 `9 → 19` 不变），
其余四相的偏移量只在「`mulU` 块宽」里出现一次（`o` 是字面数），改起来是纯机械替换。
本轮按铁律**没动** `SinglePhase.lean`。

## 4. 核对结论 B：`rm2` 出口形 vs `crossTM` 入口形 —— **不逐字相等**

* `roundMove_run an n P'`（`RoundMove.lean:304`）出口：
  ```
  cfH 0 (hz :: P') (replicate an hw ++ (hx :: (replicate n hw ++ [hz])))
  = ⟨0, hz :: P', hw, hw^(an-1) ++ hx :: (hw^n ++ [hz])⟩        (an ≥ 1；an = 0 时读头是 hx)
  ```
* `crossAll_run`（`CrossAll.lean:109`）入口：
  ```
  ⟨0, hz :: hz :: (K ++ (replicate c hw ++ L)), hd, T⟩
   其中 hd ≠ hk1, hd ≠ hz, hd ≠ hw；K 全 hz；L ≠ []
  ```

差**三处**（逐字对）：

1. **左带深度**：出口是 `hz :: P'`（1 个 `hz`），入口是 `hz :: hz :: (K ++ …)`（2 个 `hz` 起头）。
   ⇒ 要 P' = `hz :: (K ++ hw^c ++ L)`，即第二个 `hz` 得藏在 P' 里。
2. **读头符号**：出口读头是 `hw`（`rm2` 停在刚吐的模板首格），入口要求 `hd ∉ {hk1,hz,hw}`。
   `crossTM` 状态 2 的「落位」判据是「不是 hz/hk1」，读头若是 `hw` 会**提前当成锚点**。
   ⇒ 差一次右移（把 `hw` 让到左边）。
3. **更根本（形状层）**：`crossTM` 搬的是**左带**上的 `hw^c` 块（`left = … ++ hw^c ++ L`），
   而 `rm2` 出口的 `hw^n` 模板在**右带**（`right = hw^(an-1) ++ hx :: hw^n ++ …`），左侧只有 `hz :: P'`。

⇒ 结论：`rm2` 出口**不能**直接喂给 `crossTM`。要么顺序问题（`cross` 该在模板重发**之前**），
要么需要一台桥机（右移一格 + 把 `hw^an` 段收进 `T` + 换锚）。**这是下一棒最该先定的事**：
定了顺序，`singleTM_run` 才有意义；否则拼出来的 `k` 是错的。

## 5. 踩坑（给下一棒）

1. `TM.move` 的参数顺序是 `move s l a r d`（机器人自己的 `r` 在 `d` 之前），别按 `(s,a,d)` 三元组顺序写。
2. `(singleTM n c).δ` 与 `singleδ n c` 是**defeq 但不是语法同一个项**：`simp only [singleTM, …]`
   会把整个结构字面量展开，把 `hs : ¬(singleTM n c).halted c` 一并打破。
   正确做法：把 δ 等式写成 `have hδa : (singleTM n c).δ (o+q) a = … := hδ q a …`（`show` 形态自动 defeq），
   再 `simp only [TM.step, hs, if_false, hδa]`。
3. `¬ M.halted c` 不要交给 `omega`（`M.accept` 是投影，omega 看不到 `= 5` 这类等式）；
   手动 `rw [TM.halted] at h; exact h.elim h1 h2`，或在 hypothesis 里显式给
   `h5 : crossTM.accept = 5 := rfl`。
4. `rw [show k+1 = 1+k]` 会把**目标**里的 `k+1` 也改掉，最后要 `rw [show 1+k = k+1]` 换回来。
5. 安全前提直接写 `∀ j`（不带 `j < k`）归纳最省事；要 `j < k` 版本就在外面加一层单调包装。
