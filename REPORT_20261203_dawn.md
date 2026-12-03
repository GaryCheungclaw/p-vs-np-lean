# 2026-12-02 夜 → 12-03 凌晨 报告

## 一句话
今晚三条线里两条成、一条被我否掉，另补两条正确的替代线，**最后把「空间无界」这件事焊回了真机 δ 表**。

## 今晚入库（7 个 commit）

| commit | 文件 | 内容 | 行数 |
|---|---|---|---|
| `fdcabe2` | SavitchAnyDepth | 任意层递归 `accept_iff_true_k`，∀∃ 交替由层号奇偶强制 | 195 |
| `aa622b4` | SavitchSliceGapFinal | 条件式 `slice_gap_for_conditional`，两前提写签名 + 非空转证据 | 215 |
| `f5b31d6` | SavitchDepthBound | `depth_le_log`：减半下潜 ⇒ `d ≤ Nat.log2 n` | 215 |
| `8c3bdd0` | SavitchSpaceCount | `space_le_of_depth`（常数 0，紧）+ `budget_from_depth`（一因子不差） | 378 |
| `a58d92e` | SavitchSpaceUnbounded | 真机层：`back` 恒右移 ⇒ 一步 1→2；无与起点无关的空间常数界 | 74 |

（另有 `b5e457b` L8i 步数闭式、`67166fe` L8h 语义总桥，是同一晚早些时候的）

## 关键结论（可写进论文的）

1. **机器接受 ⟺ 公式真值**，任意层数（`accept_iff_true_k`），不是逐 k 试。
2. **深度界**：`d ≤ log₂ n`，紧（`n=1024` 第 10 层恰好 1）。
3. **空间界**：`space ≤ 1 + d·(3W+1)`，常数 0 且可达（等式能取到）。
4. **接预算**：`d ≤ log₂n+1` ⇒ 该界逐字落进 `spaceBudget n = W(3W+1)`，一个因子不差；`d = log₂n+2` 就差 1 格出预算（`budget_from_depth_sharp`）。
5. **反例（重要）**：`space ≤ spaceBudget n` **无条件为假**。`back` 相恒右移，跑久了无界。真机上已焊实（`a58d92e`）。

## 今晚被否掉的一条（记录在案）

L9a 交的「验收」是 `space ≤ c0.space + t`。这是**假通过**：线性于 t 的平凡界，对 Savitch 毫无用处。
文件已挪到 `_wip/SavitchSpaceInvariant_failed_20261202.lean`，没进主库。
教训：**卡片上的验收条件要写死成目标式子本身**，不然子线会自己降级成一个容易证的弱命题。

## 还缺什么（诚实清单）

- `HSpace` 目前是**具名前提**，不是定理。要无条件拿到，必须先把「深度 ≤ log₂n」和「每层一帧」接到真机轨迹上（L9d/L9e 各自给了两半，**还没合成一条**）。
- `n ≤ |x|`（`NSize`）库内无换算，且无条件换算是假的（反例 `n=5, x=[]`）。只能作外部假设。
- 通用拷贝机（`2·frameWidth n` 步）仍未造。
- `SavitchRound96.lean` 的 `pushRd` 空白支仍指 `halt`，修正版在 `SavitchPushExit.lean`，两份并存。

## 明天的第一步
把 L9d + L9e 合成一条：`depth_le_log` ∧ `space_le_of_depth` ⇒ `HSpace`（在 init 出发、执行受栈纪律约束的前提下）。这条合成做完，`SliceGapFor` 就只剩 `NSize` 一个外部假设。
