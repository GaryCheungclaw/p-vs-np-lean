# E12 · 两接缝 + `bridgeWhole2` 整趟

本棒交两个文件：`PvsNP/Whole2.lean`（绿）+ `PvsNP/Whole2Run.lean`（绿，但**整趟那一步没接完**）。
没改任何已存在的 `.lean`；零 sorry / 零 admit；公理只有 white-list 那三条。

## 0. 一句话结论

* **接缝 A 几何** ✅（`Whole2.lean` §1）：`seamA_ge` / `seamA_iff` / `split_at_getD`。
* **左重铺机 `reemitL`**（`fillL` 版，E11 `reemitTM` 的镜像）✅：`reemitL_run` 逐字 + `reemitL_noHalt`。
* **两台「写完回锚点」的重铺机** ✅：`relayR`（`4W+3` 步）/ `relayL`（`2W+5` 步），
  `relayR_run` / `relayL_run` 逐字 + `relayR_noHalt` / `relayL_noHalt`（`Whole2Run.lean`）。
* **整趟 `bridgeWhole2_run`** ❌ 没接完：`whole2` 机 + `whole2Steps` 已定义，四段`run` 都已证，
  只差最后「三个交接 + `run_add`」那 6 行；卡点与精确写法见 §4。

## 1. 接缝 A 的几何（`Whole2.lean` §1）

`readHdr` 出口右文 = `(if h then (encHeadW W v).tail else (encCellW W v).tail) ++ encCellsW W t`，
长 `(W-1) + W·|t|`（`Whole2Run.hdrRight_length`）。`relayR` 第一段要吃掉「头 + 右文头 `2W` 格」：

```lean
theorem seamA_ge (W n : ℕ) (hW : 2 ≤ W) (hn : 2 ≤ n) : 2 * W + 1 ≤ (W - 1) + W * n
theorem seamA_iff (W n : ℕ) (hW : 1 ≤ W) : (2 * W ≤ (W - 1) + W * n) ↔ 2 ≤ n
theorem split_at_getD (L : List ΓL) (k : ℕ) (hk : k < L.length) :
    L = L.take k ++ L.getD k z :: L.drop (k + 1)
```

即「格子区 `|t| ≥ 2`」⇔ 右文够 `2W` 格；`2W+1` 格（要一个 `b :: R` 尾巴）也够（`W ≥ 2`）。

## 2. 左重铺机（`Whole2.lean` §2）

```lean
def reemitLStr (W) : List ΓL := List.replicate (W - 1) w ++ [x]
def reemitL (W) : TM (Fin (W + 2)) ΓL := fillL W (reemitLStr W)
theorem reemitL_run (W) (hW : 1 ≤ W) (Ys) (hY : Ys.length + 1 = W) (L) (a t) (R) :
    (reemitL W).run W ⟨0, Ys ++ t :: L, a, R⟩ = ⟨⟨W,_⟩, L, t, (reemitLStr W).reverse ++ R⟩
theorem reemitL_noHalt (W) (L) (a) (R) : ∀ i < W, …
```

**但整趟里用的不是它**：见 §3（`reemitTM` 和它都只写「经过的格子」、头留在区间外，接六段必须补回程）。

## 3. 关键几何（本棒最大的发现）

`readHdr` 出口头压在格子区第一格 `o` 上；**六段入口也要求头压在那里**。
`fillW`/`fillL` 写完 `2W` 格后头留在区间**外**，所以两台重铺机都必须 **写完走回锚点**：

| 机 | 字面 | 段 | 步数 |
|---|---|---|---|
| `relayR W mb` | `o :: reemitStr W mb`（长 `2W+1`，首格 `o` = 现状，保头） | `fillW (2W+1)` ▸ `leftBy (2W+1)` | `(2W+1)+1+(2W+1) = 4W+3` |
| `relayL W` | `[o, s] ++ w^(W-1) ++ [x]`（长 `W+2`，前两格 `o,s` = 现状，保头） | `fillL (W+2)` ▸ `rightBy (W+2)` | `(W+2)+1+(W+2) = 2W+5` |

`relayR_run`（逐字）：
```
(relayR W mb).run (4W+3) ⟨Sum.inl 0, X, o, Lg ++ b :: R⟩
  = ⟨Sum.inr ⟨2W+1,_⟩, X, o, reemitStr W mb ++ (b :: R)⟩      (|Lg| = 2W)
```
`relayL_run`（逐字）：
```
(relayL W).run (2W+5) ⟨Sum.inl 0, Ys ++ t :: L, o, R⟩
  = ⟨Sum.inr ⟨W+2,_⟩, s :: (w^(W-1) ++ x :: t :: L), o, R⟩     (|Ys| = W+1)
```

## 4. 整趟：已就位的与还差的

**已就位**（`Whole2Run.lean`）：

* `hdrRight` + `hdrRight_length`（出口右文及长度）
* `leftBy_step_state` / `leftBy_run_state_any`（`leftBy` 前 `K` 步状态，**不需要左文够长**——BridgeFull 的
  `leftBy_run_state` 多一个 `i ≤ L.length`，整趟里拿不到）
* `relayR_noHalt` / `relayL_noHalt`（`i < 4W+3` / `i < 2W+5`）
* `sixSteps W mb nA kn := bridgeSteps W nA kn + 1 + (writeBackSteps W mb + 1 + (W + 2))`
* `whole2Steps W mb nA kn := (W+1)+1 + ((4W+3)+1 + ((2W+5)+1 + sixSteps))`
* `whole2 W mb mn kb kn nA a := navR.seq ((relayR W mb).seq ((relayL W).seq (sixWrite …)))`
  ——**必须带显式类型**（见下面的坑 1）。

**还差两件**：

* **(a) `navR` 的不停机引理缺**：`navR_run_state` **不存在**（StepBridge 只有 `navR_run`，
  BridgeDet 只在 `readHdr_run` 里证 run，没给 noHalt）。整趟第 1 段要 `seq_run_inl_from`，
  就得自己补一条 `navR_noHalt`（`navR` 的状态 = 已走步数，照 `Whole2Run.leftBy_run_state_any`
  的归纳写，`navR` 的定义在 `StepBridge` 里 `δ = if q < K then ⟨q+1, g, Dir.left⟩` 那种）。
* **(b) 整趟定理本体** `bridgeWhole2_run`：把四段用「交接三件套」串起来：

```
段 1  navR.run (W+1) c0 = c1                       -- BridgeDet.readHdr_run
      再接 1 步交接（TM.seq_step_accept）
段 2  (relayR W mb).run (4W+3) (c1 用 split_at_getD 切成 Lg ++ b :: R) = c2   -- relayR_run
      再接 1 步交接
段 3  (relayL W).run (2W+5) (左文重排成 Ys ++ s :: L) = c3                     -- relayL_run
      再接 1 步交接
段 4  (sixWrite …).run (sixSteps) ⟨Sum.inl (Sum.inl 0), …⟩ = 出口            -- SixWrite.sixWrite_run
```
然后 `whole2Steps = (W+1+1) + ((4W+3+1) + ((2W+5+1) + sixSteps))`，三次 `TM.run_add`
+ 一次 `PvsNP.EnumLoop.seq_run_inr_any`（**无条件**，E11 就是这么用的）。

左文重排：`s :: (tail(q).reverse ++ o :: s :: L) = (s :: (tail(q).reverse ++ [o])) ++ (s :: L)`
（`simp only [List.cons_append, List.append_assoc, List.nil_append]`）。
右文收尾：`reemitStr W mb ++ (b :: R) = brInRight W mb kb a A J y R6s`，
其中 `b :: R = encCellsW W A ++ (encCellW W a ++ (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s)))))`
——这就是我原打算写进 `hrest` 假设的那一条（`reemitStr = tail ++ [s,o] ++ tail`，与 `brInRight` 的
`(tail ++ [s]) ++ (o :: (tail ++ REST))` 只差重结合）。

**卡点（下次直接照这里走，别再踩）**：

1. `def whole2 … : TM _ ΓL` **会炸**：`TM` 的类型参数带 `[DecidableEq Q]` 实例隐参，
   写 `_` 会触发「在元变量上做实例搜索」，Lean 会瞎猜一个类型（我这边猜成
   `Qbr ⊕ (Fin 10 ⊕ Fin 4)`，跟真类型 `Qbr ⊕ ((Fin 4 ⊕ Fin 10) ⊕ Fin 4)` 不一样）。
   → 必须写全类型，且 **`synthInstance.maxSize` 提到 20000**（6 层 `⊕` 的 `DecidableEq`
   在默认 2000 下搜不出来；`set_option synthInstance.maxSize 20000` 已验证可行）。
2. `set X := …` 造局部缩写后 `rw [TM.run_succ]` 会报
   “motive is not type correct” —— 展开式与缩写混用，rw 的 motive 过不了。
   → 别用 `set`，把机器表达式**原样写进 `have` 的类型**，整段用 `exact`/`refine` 收。
3. `TM.seq_run_inl_from` 的 `c` 参数**要显式给**（写成 `Cfg Q ΓL` 带注解的字面量），
   传 `_` 时 Lean 会把它跟 `M.seq N` 里**内层**那台的 `start` 搅在一起
   （我那次的报错是 `Sum.inl {state := Sum.inl 0, …}.state`）。
   注意：给 `(relayR.seq Y)` 用时，`Cfg` 的状态类型是 `relayR.Q ⊕ Y.Q`（不是 `relayR.Q`！）。
4. 交接那一步的状态：`seq_step_accept` 要 `Sum.inl M.accept`；从 `run` 结果拿到的状态是
   `Sum.inl ⟨K, _⟩`（`fillW/fillL` 跑满后），两者只差 `Fin` 的证明项（proof irrelevance 能过），
   但 `rw` 要语法匹配 → 用 `exact`，或用 `fillW_state_ge`/`fillL_state_ge` 先算成 `= .accept`
   （`relayR_noHalt`/`relayL_noHalt` 里的 `hacc` 就是模板）。
5. `Sum.inr.inj` 要求两侧**语法上**都是 `Sum.inr _` —— 目标里如果还是 `(relayR W mb).reject`
   这种投影，先 `simp only [relayR]` 展开再 `inj`。

## 4b. `navR` 那一段（下次直接抄）

```lean
theorem navR_run_state_any (K : ℕ) (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s)
    (L : List ΓL) (a b : ΓL) (ha : a ≠ s) (R : List ΓL) :
    ∀ i < Xs.length + 2, ((navR.run i ⟨0, L, a, Xs ++ s :: b :: R⟩).state.val = i)
```
拿到之后 `state.val = i < K = Xs.length+1 ≠ accept`（`accept.val = Xs.length+1`）→ 两个不等式。

## 5. 状态

* `PvsNP/Whole2.lean`：`lake env lean` 全绿（含 6 条 `#print axioms`，只 white-list）。
* `PvsNP/Whole2Run.lean`：全绿（同上）。**整趟定理本身没证**，文件里没有半句 sorry / admit。
* 下一步（一次就够）：在 `Whole2Run.lean` 末尾按 §4 写 `bridgeWhole2_run`，约 120 行，
  全是 §4 那四段 + 三个交接的机械活。
