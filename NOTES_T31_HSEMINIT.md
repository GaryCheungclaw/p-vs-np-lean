# T31 · `hsem` 装配里 `hflip` 到底用了哪一部分

问题：`hsem_of_device`（`HSemAssembly.lean`）把 `hflip`（`FlipAccept` 的环版，逐字 `homeAt` 返回）
整条交给 `SelfRefSem.hsem_of_loop_layer`。若装配只用「状态到 accept/reject」，
就能用状态级版本替换，`hsem` 的语义前提大大减弱。

## 审账

`hflip` 全仓库只在**一处**被消费：`SelfRefSem.loopSem_iff_exists_otm`（`SelfRefSem.lean:141-161`）。

| 方向 | 代码 | 实际用到 |
|---|---|---|
| `LoopSem → OtmAccept` | `(hflip s hlen).1 ⟨t, hbody⟩` | 逐字等式 → **只取** `.state = B.reject` |
| `OtmAccept → LoopSem` | `obtain ⟨t, ht⟩ := (hflip y hy).2 hacc` | 需要**一次真实的 reject 停机**（后续 `loop_head_run_reject` 要逐字式，但那由 `homeAt` 形式的重贴免费给出） |

关键点：反向那一步**不是**要带子形状，而是要「真的停在 `reject`」。
`DeviceLayer` 自带 `hD.1 : ∀ m, InnerOK B m (bb m)`，而 `InnerOK.clean : CleanHaltsB`
已经保证「每候选首次干净停机时带子逐字回原位」。于是：

> 状态到 `reject` ⟹ 逐字 `homeAt B.reject s`（`config_of_state_reject`）。

这就是全部缺口。带子形状**不需要**作为前提，它由 `InnerOK` 免费提供。

## 结果（`PvsNP/HsemInit.lean`，全绿，零 sorry，公理 ⊆ {propext, Classical.choice, Quot.sound}）

| 定理 | 内容 |
|---|---|
| `config_of_state_reject` | `InnerOK` 下，`(B.run t (homeAt B.start s)).state = B.reject` ⇒ `B.run t … = homeAt B.reject s` |
| `loopSem_iff_exists_otm_state` | `LoopSem B m ↔ ∃ y, |y| = m ∧ OtmAccept j y`，前提 = `InnerOK` + **状态级** `hS` |
| **`hsem_of_device_init`** | `DeviceLayer M T B q bb → hS → HSem j q M T`（**无 `FlipAccept`**） |
| `hstate_of_hflip` | `InnerOK` 下 `hflip ⇒ hS`（新定理严格覆盖 `hsem_of_device`） |
| `hsem_of_device_via_hflip` | 旧 `hflip` 路线在 `hsem_of_device_init` 上的复现 |

最小前提（本棒最想要的那条显式 `Prop`，我命名 `hS`，即 `MinimalFlipState`）：

```lean
∀ m s, s.length = m →
  ((∃ t, (B.run t (EnumLoop.homeAt B.start s)).state = B.reject)
    ↔ SelfRefSem.OtmAccept j s)
```

## 为什么 `ComplementDeciderInit` 不能直接顶替

`UniversalSim.ComplementDeciderInit j` 给：`∃ Q B, ∀ s, ((∃t, (B.run t (B.init s)).state = B.accept) ↔ ¬ OtmAccept j s)`。
它只保证「从不到 accept」，允许机器**永远跑下去**。而装配的 `OtmAccept → LoopSem` 方向
要求机器**停在 `reject`**。两者不等价（「永不 accept」≠「reject 停机」）。
所以缺口的精确表述不是「带子形状」（T30 已证死 `InitToHomeAtBridge`），而是：

> **补判定器必须停在 `reject` 态**，而不只是「永不 accept」。

## 剩余

1. `DeviceLayer` 仍是机器层缺口（与 T27 一致，正交）。
2. 要把 `hsem` 做成**无条件**，需要造一台同时满足 `InnerOK`（每候选干净停机有界、带子回位）
   与 `hS`（reject ⟺ OtmAccept）的 `B`。`ComplementDeciderInit` 提供了「accept ⟺ ¬OtmAccept」
   的机器，但既没有 `InnerOK`，也不是 reject 出口 —— 需要一台「`simTM` 的 reject 出口 + 干净停机」的改造机。
   这是 T32 的活，不是本棒的。
3. `B.init s` 与 `homeAt B.start s` 的状态轨迹相同（左边 `[]` vs `[none]`，blank = none，状态不差），
   这条桥能证但本棒未写（不需要：`hS` 直接用 `homeAt` 起跑的形状）。
