# C6 接口差：删格机 (`dropTM`) ↔ 执行半边出口 / `regionRight`

> 结论先说：**主件与两条落地定理已绿**（`PvsNP/DropSegOut3.lean`）；下面三处是**真差**，
> 不是没证完，而是接口按字面不可满足或需要一个明确的偏移约定。没有硬凑。

## 差 1（硬的）：逐字删格不可能 —— 所以没有 `stepFetch_all_run`

* `cellCount_run_mono`：`left.length + right.length` 单调不减。
* `drop_exact_impossible_cons`：`⟨s, c₀ :: B ++ T, x, r⟩ ↦ ⟨s', c₀ :: T, x, r⟩`（`B ≠ []`）**不可能**。
* `drop_out3_srcSeg_impossible`：`out3 q' g' dcode T` 跑成 `srcSeg q q' K` **不可能**。

⇒ 「读表出口原样变 `srcSeg`」不存在。可做到的唯一形是
`⟨halt, hz :: (A ++ hctr :: hz^m), x, r⟩`（`drop_run`）：被删的 `m` 格记成深端空白。

**最小补齐**：下游要么接受深端 `hz^m`（`run_pad` 已备：垫片挂在深端不改变运行），
要么在某处用掉这 `m` 个空白（例如后续计数器段把空白当空隙走）。

## 差 2（一个格）：`out3` 的近端共享 `z` 归属

* `out3_split : out3 q' g' dcode T = hz :: (delBlk dcode g' ++ (o^q' ++ T))`
  ⇒ 左带（最近优先）第 0 格是 `hz`，要删的 `delBlk` 在 1..m。
* `drop_run` 删的是左带**前 `|M|` 格**（`M` 必须从第 0 格起）。
* `srcSeg_form` 也以那个 `hz` 开头 ⇒ 它是**要保留的共享格**。

**最小补齐（二选一，都很小）**：
(a) 在删格前把读头挪到这格 `hz` 上（1 步），`delBlk` 自然成为左带首段（前提：这一步后
    标记 `hk1` 立刻在右带首位——实际带子上是 `hs`，所以要一条「挪头 + 补标记」两小步的相）；
(b) 给 `dropTM` 加一个 `off` 参数（`start` 先不删、直接走到 `walk`），删格起点偏移 1。
    证明上等价于把 `iter_run` 的 `M` 与 `A` 互换一段前缀，代价是重证 `pass_run` 的入口形。

## 差 3（约定）：标记 `hk1` 与深端垫片

* `dropTM` 需要「读头右邻就是标记 `hk1`」；执行半边出口那边是 `rtPayload… ++ hm :: hw :: regionRight …`，
  紧接着读头的是 `rtCellsIn`/载荷格，没有 `hk1`。⇒ 需要一条「写标记」小相（`hk1` 在带子上是空闲符）。
* `dropTM` 需要 `hctr` 之后只有空白垫片；执行半边那边 `hctr`(= `hm`) 之后是 `hw :: regionRight …`。

**最小补齐**：把 `iter_run / drop_run` 的 `List.replicate p₀ hz` 泛化成任意深尾 `P`
（现有证明只用 `replicate` 的加法，换成任意 `P` 只会更短），这样 `hm :: hw :: regionRight …`
可以整段当深尾带过去，垫片照样落在它前面。

## 已经接好的部分（不用再补）

* `step_after_seg_{right,stay,left}`：`segOut3TM` 出口 → `patchSymFrom` → `setStateFrom`，
  两个分支载荷 `rtPayloadStay` / `rtPayloadLeft` 真接上（`Sum.inr (Sum.inr SSt.done)`）。
* `step_after_srcSeg_right`：从 `srcSeg` 起「搬运 + 执行 + 分流」**无条件**。
* `drop_out3_landing` / `drop_regionRight_landing`：删格这一棒对 `o^q' ++ T` 与
  `regionRight W g' q' d rest` 两种中间段都逐字接上。
