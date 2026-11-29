# T35 · `hsem` 的内层机按长度分级（修掉 `hflip` 那条过强义务）

文件：`PvsNP/HsemGraded.lean`（零 sorry/admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`）

## 1. 为什么改

T28（`PvsNP/HsemCounter.lean`）把现场钉死了：

- `sliceLang jWalk (X*X) = {x | 2 ≤ |x|}`；
- `HSem jWalk (X*X) twoTM (|x|+1)` **为真**（4 状态机 `twoTM`）；
- `¬ (DeviceLayer M T B (X*X) bb ∧ HFlip B jWalk)` —— 装配路线假设集在该目标**空集**。

原因是 `hflip` 要**一台** `B` 对所有长度同时当 `OtmAccept j` 的补判定器
（`PrefixGap.flipAccept_needs_prefix_gap`：`OtmAccept` 非前缀封闭 ⇒ 无解），
而装配链从来不跨长度用 `B`：`hsem` 的结论只按 `m = q.eval|x|` 用内层机。

所以修法（T28 建议）＝**内层机按长度分级**：每个 `m` 各一台 `B m`，去掉跨长度的前缀压力。

## 2. 改了哪些东西（三条定义 + 三种写法等价）

| 定义 | 内容 |
|---|---|
| `HFlipGraded` | 分级 `hS`（**状态层**）：`∀ m s, |s| = m → ((∃t, ((B m).run t (homeAt (B m).start s)).state = (B m).reject) ↔ OtmAccept j s)`。主定理用的就是这条 |
| `HFlipGradedW` | 分级 `hflip`（**词级**，对齐 `HFlipReal.HFlip`）：`… = homeAt (B m).reject s` |
| `FlipAcceptGraded` | 分级 `FlipAccept`（**词级 accept**，即任务书里的 `¬ OtmAccept` 写法）|

等价性（都是逐长度 `InnerOK` 下，**零成本**，就是 `HFlipReal` 那几条证明的逐长度复制）：

- `hflipGradedW_of_flipAcceptGraded` / `flipAcceptGraded_of_hflipGradedW`：词级双向；
- `hflipGraded_iff_word`：状态层 ⟺ 词级（`HsemInit.config_of_state_reject` 给「状态 ⟹ 逐字」，反向是投影）；
- `hflipGraded_iff_flipAcceptGraded`：于是任务书写的 `¬ OtmAccept` 版与原版**逐字等价**，没换题；
- `hflipGradedW_exists`：分级版 ⇒ 任务书 `∀ m, ∃ B_m, …` 的逐长度写法（另一方向不成立、也不需要：
  `∃ B_m` 的见证未必是 `B m`）。

## 3. 设备层只改「内层机」，其余逐字不动

`DeviceLayerGraded M T B q bb`：与 `HSemAssembly.DeviceLayer` **同形**，只是把
`B` 换成 `B (q.eval x.length)`、`InnerOK B m (bb m)` 换成 `InnerOK (B m) m (bb m)`。
（`(loopTM (B m)).accept` 恒为 `Sum.inr 4`，验收那一条用 `(loopTM (B 0)).accept` 写，旧定义处逐字相同。）

- `deviceLayerGraded_of_deviceLayer`：`DeviceLayer M T B q bb` **就是**
  `DeviceLayerGraded M T (fun _ => B) q bb`（同一个 `Prop`，`rfl` 都行）。
- `hdev_of_device_layer_graded`：分级设备层 ⇒ `设备接受 ⟺ LoopSem (B (q.eval|x|)) (q.eval|x|)`
  （`hdev_of_device_layer` 的逐字推广，证明同 5 行）。

## 4. 主定理

- `hsem_of_device_graded : DeviceLayerGraded M T B q bb → HFlipGraded B j → HSem j q M T`
  —— 接 `HsemInit.loopSem_iff_exists_otm_state`，与 `hsem_of_device_init` 只差「内层机按 `m` 取」。
- `graded_of_hflip : HFlip B j → HFlipGradedW (fun _ => B) j`（同一台机重复用 ⇒ **放宽**）；
- `graded_of_hflip_state`（要 `hok : ∀ m, InnerOK B m (bb m)` 才把词级转状态级）；
- `hsem_of_device_via_graded : DeviceLayer + HFlip ⇒ HSem`（旧假设集经新路线仍得**同一个**结论）。

这三条就是「不是换题」的凭据：旧的每一组假设都是新假设的特例，结论 `HSem` 逐字不变。

## 5. `jWalk` 上分级版**可满足**（T28 空集变非空）

`hflipGraded_satisfiable_jWalk`：
`∃ B bb, (∀ m, InnerOK (B m) m (bb m)) ∧ HFlipGraded B jWalk`，见证：

- `jWalkInner m := if 2 ≤ m then rejAllTM else accAllTM`（3 状态 / `Γ = Option Bool` / 1 步干净停机）；
- `rejAllTM`：一步进 `reject`（`m ≥ 2` 时 `2 ≤ |s|` 与 `OtmAccept` 同为真）；
- `accAllTM`：一步进 `accept`、**永不停在 `reject`**（`m ≤ 1` 时两边同为假）；
- `bb m = 1`，`InnerOK` 逐长度成立（`rejInnerOK` / `accInnerOK` / `jWalkInner_innerOK`）。

对照 T28 的 `hsem_device_hflip_unsat`：旧整台版在该目标上**空集**，分级版**非空**。

## 6. 剩余缺口（精确）

1. **`DeviceLayerGraded` 的 `sim` 三件**（设备机 `M` 与 `loopTM (B m)` 的同步、时间账）**没证** ——
   这是老 `DeviceLayer` 的同一个缺口（T28 已标为「唯一缺口」），与分级**正交**：
   分级只动了「内层机可随 `m` 变」，没动 `sim`/`Tp`/`LoopBudget` 的结构。
2. 所以本文件交付的是「**路线修好了**」（义务不再空转、旧路线是特例、目标上可满足），
   不是「`hsem` 在具体 `M` 上证完了」。
3. 若要真装 `twoTM` 这条：下一步是在 `jWalkInner` 上真造 `sim`（`twoTM` 的 `|x|+1` 步
   ↔ `loopTM` 的候选扫描），那是机器级工程，不是本条语义缺口。

## 7. 审计

零 sorry/admit；`#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`（见文件尾）；
未改任何已存在 `.lean`；只新增 `PvsNP/HsemGraded.lean` + 本 NOTES + `scratch/audit_F.txt` 追加。
