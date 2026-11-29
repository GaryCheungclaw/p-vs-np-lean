# P31/C6 交接卡 —— 弃置区删格（`PvsNP/DropSegOut3.lean`）

> 只新增文件，**未改任何已存在的 `.lean`**。零 `sorry`、零 `admit`；
> `#print axioms` 只涉及 `propext` / `Quot.sound` / `Classical.choice`。
> 验证口径：`lake env lean PvsNP/DropSegOut3.lean`（不 `lake build`、不 `tools/gate.sh`）。

## 一、主结论：逐字删格**物理不可能**

`cellCount_run_mono`：一次 `step` 只把读头格推进左带或右带，
`left.length + right.length` **永不减少**（`TM.move` 在边界只会新建格）。

* `drop_exact_impossible`：`M.run n ⟨s, B ++ T, x, r⟩ ≠ ⟨s', T, x, r⟩`（`B ≠ []`）。
* `drop_exact_impossible_cons`：共享首格的形 `c₀ :: B ++ T ↦ c₀ :: T` 也不行。
* `drop_out3_srcSeg_impossible`：`out3 q' g' dcode T` 直接跑成 `srcSeg q q' K` **不可能**。

⇒ 「fetch 出口原样接到 `segOut3TM` 入口」这个接口按字面不可满足，问题不在机器。

## 二、真正做得到的形（`dropTM`，状态机第 7 节）

`DPh = start | walk | sweep c | fin | halt`，状态 `ℕ × DPh`；`ℕ` 是剩余趟数，
**长度与 `q`/`g` 都不进状态**。每趟：`start` 左移一格 → 左行到深端哨兵 `hctr` 写 `hz`
→ 右行逐格写回并携带 → 撞标记 `hk1` 时计数 `k ↦ k-1`；`(0, start)` 读 `hk1` 进 `fin`，
`fin` 把标记改写 `hz` 右移即停。

| 定理 | 步数 | 内容 |
|---|---|---|
| `walk_scan` | `|B|+1` | 左行到 `hctr`，逐字 |
| `sweep_scan` | `|A|+2` | 右行写回、读标记收趟 |
| `core_run` | `2|B|+4` | 一趟（走到底 + 铺回来），深端垫片 +1 |
| `pass_run` | `2|A|+5` | `start` 起步的完整一趟 |
| `iterSteps` | — | 递推定义；`iterSteps_closed : m ≤ N 时 iterSteps m N t + m² = 2·m·(N+t) + 4m` |
| `iter_run` | `iterSteps m N t` | `m` 趟：`M ++ (A ++ hctr :: z^p₀)` → `A ++ hctr :: z^(p₀+m)` |
| **`drop_run`** | `iterSteps |M| |M| |A| + 2` | 状态 `(|M|, start)` → `(0, halt)`，读头在 `hk1` 右邻 |
| `drop_noHalt` | 同上（不含终点） | 全程状态 `≠ (0, halt)`（用 `TM.not_halted_run_le` 倒推） |

**`drop_run` 的出口**（`dropOut A m p₀ := hz :: (A ++ hctr :: hz^(p₀+m))`）：

```
⟨(|M|, start), M ++ (A ++ hctr :: z^p₀), hk1, x :: r⟩
  --(iterSteps |M| |M| |A| + 2)-->
⟨(0, halt), hz :: (A ++ hctr :: z^(p₀+|M|)), x, r⟩
```

即：**被删的 `|M|` 格抹成空白 `hz`，落在 `hctr` 之外的带子深端**；中间段 `A` 一字不动；
读头不动；右带 `x :: r` 原样。`decide` 小例：`drop_demo`（1 格，7 步）、`drop_demo_zero`（0 格，2 步）。

## 三、落位（`dcode`/`g'` 从 `q'` 块外侧删掉）

`delBlk dcode g' = o^dcode · z · o^g' · z`（`|delBlk| = dcode+g'+2`），
`out3_split : out3 q' g' dcode T = z · delBlk dcode g' · o^q' · T`。

* **`drop_out3_landing`**：喂「`out3` 出口带的尾巴」`delBlk ++ (o^q' ++ T ++ hctr :: z^p₀)`，
  跑 `iterSteps m m (|o^q' ++ T|) + 2` 步，得 `hz :: (o^q' ++ T ++ hctr :: z^(p₀+m))`
  —— **`dcode`、`g'` 两块没了，`q'` 块及外侧一字不动**。
* **`drop_regionRight_landing`**：`A := regionRight W g' q' d rest` 时同形（右带参数区原样穿过）。
* 配套：`pRegion_regionRight`（右带参数区三向统一）、`regionRight_dir_blocks`（`dcode` 只选方向 `d`）、
  `hctr_notMem_regionRight` / `hk1_notMem_regionRight`。

## 四、与「执行半边出口」的接缝（第 4 节，已绿）

* `step_after_seg_right / stay / left`：`segOut3TM` 出口 → 换相一步 + `patchSymFrom` +
  `setStateFrom`，落到 `Sum.inr (Sum.inr SSt.done)`，右带 `rtPayload{Stay,Left} ++ hm :: hw :: regionRight …`。
* `step_after_srcSeg_right`：`srcSeg` 入口起整段（搬运 + 执行 + 分流）**无条件**主定理。

## 五、还剩什么（诚实清单）

1. **没有 `stepFetch_all_run`**：`drop_exact_impossible` 说明「删格到 `srcSeg` 逐字」不可能，
   所以「读表 → 删格 → 执行」串成一条**到 `srcSeg` 的**无条件主定理**不可能存在**。
   能串的只有「删格后带 `m` 个深端空白」的形（`drop_out3_landing` 已是这条链的第一半）。
2. **一个格子的接口差**：`out3` 整带是 `hz :: delBlk ++ …`，那个近端 `hz` 是 `srcSeg` 要**保留**的共享格；
   `dropTM` 从带首开始删 `|M|` 格，所以要删 `delBlk` 必须先让首格 `hz` 离开左带
   （或把删格起点改成偏移 1）。详见 `scratch/diff_C6.md`。
3. **深端垫片要下游容忍**：`dropTM` 出口带深端有 `hz^m`；`regionRight` 深端要的是 `hw^(W-1)`。
   最小补齐：把 `iter_run`/`drop_run` 里的 `z^p₀` 换成任意深尾 `P`（证明只会更短，现有证明只用到
   `replicate` 的加法），或者加一台「垫片归一」小机（`run_pad` 已备）。

## 六、文件内已绿清单（按节）

`cellCount*` / `drop_exact_impossible*` / `delBlk*` / `out3_split` / `srcSeg_form` /
`drop_out3_srcSeg_impossible` / `step_pad` / `run_pad` / `pRegion_regionRight` /
`regionRight_dir_blocks` / `step_after_seg_{right,stay,left}` / `step_after_srcSeg_right` /
`dropδ_*` / `step_*` / `walk_scan` / `sweep_scan` / `core_run` / `pass_run` /
`iterSteps`(+`_succ`,`_closed`) / `iter_run` / `dropOut` / `drop_run` / `drop_noHalt` /
`drop_demo` / `drop_demo_zero` / `drop_out3_landing` / `drop_regionRight_landing`。
