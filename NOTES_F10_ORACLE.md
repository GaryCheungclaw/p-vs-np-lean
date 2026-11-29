# F10 · ask 设备 ↔ `boundedOracle D` 对照

`PvsNP/AskVsOracle.lean`（新文件，零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice）。

## 1. 现成 oracle 的口径（`SpaceBound3.boundedOracle`）

```
boundedOracle (D : ℕ) (w : List Bool) : Bool
  = match tagDecode w with
    | none        => false
    | some (i, x) => if (spaceDeciderOf i).d ≤ D
                     then acceptsInSpace (spaceDeciderOf i).M x (|x|^D + D) else false
```

- **接受什么**：一条查询串 `w : List Bool`。**给出什么**：`Bool`。
- **无状态纯函数**：答案只由 `w` 决定（`List Bool → Bool`），没有轮次、历史、机器状态。
- **`D` 的位置**：语言/定理里的固定参数，全称量化在语言**之前**，不是查询的一部分，也不随 `|x|` 变
  ⇒ 答题空间是固定次数多项式 `|w|^D + D`。
- **答案依赖查询整体**：机器由解出来的 `i` 决定（`spaceDeciderOf i`），`i` 和 `x` 都来自 `w`。
- 相对化类 `OracleP A = {L | ∃ k m (M : OTM) p, ODecidesInTime M A L (p.eval ·)}`：
  `A` 先给，机器 `∃` 在其后；机器侧是 **OTM**（有问口），在任意串上拿 `A z`。

## 2. 我们 F9 的设备口径（`AskLoopNDec.askLoopNDecider`）

- 是**纯 `TM`** 收口的 `SpaceDecider`，**没有问口**。
- 每轮 `M` 进 `ask` 态，检测子机清左带、`S` 跑一段，`M` 带着**固定字母 `ans : Fin m`** 继续
  （`askLoopN_run` 的 `h₂ : ∀ r', … ans …`）。
- 诱导的答案映射 = `constOracle ans`，**与查询无关**。
- 设备侧规格 `AskDevice.SubAnswerSpec A D = ∃ s : SpaceDecider, ∀ z, acceptsInSpace s.M z (|z|^D+D) = A z`
  —— 形状与 `boundedOracle` 的答问纪律**同一个**（单台 decider、同指数 `D`、界 `|z|^D+D`）；
  但它没有「从查询解 `i` 再挑机器」那一步（= 通用解释器，仓库缺）。

## 3. 结论：对不上（答案依赖 vs 常数符号）

已证：

| 定理 | 内容 |
|---|---|
| `boundedOracle_not_constant` | `¬ Constant (boundedOracle 1)`；真证书 `spaceDeciderCode ⟨2,2,accIdle,0⟩`（`d=0≤1`，`x=[]`，界 `0^1+1=1`，起始即接受态 ⇒ `true`），假证书 `⟨2,2,accIdle,2⟩`（`d=2>1` 超界 ⇒ `false`） |
| `ask_answer_channel_is_const` / `ask_not_boundedOracle` | `constOracle b ≠ boundedOracle 1`（任何常数通道都不行） |
| `ask_needs_query_dependent` | `¬ ∃ A, Constant A ∧ A = boundedOracle 1` |
| `subAnswerSpec_iff_shape` | `SubAnswerSpec A D ↔ ∃ s, ∀ z, acceptsInSpace s.M z (|z|^D+D) = A z`（接口一级同形，`Iff.rfl`） |
| `acceptsInSpace_of_start_accept` / `runInSpace_of_halted` | 支撑引理：已停机且空间够 ⇒ `runInSpace` 原地；起始即接受态 ⇒ 判真 |

**量化顺序差的具体位置**：设备是 `∃ ans, ∀ 轮/查询, answer = ans`（符号选在 query 之前、且不依 query）；
oracle 是「`A` 固定，但 `∀ z, answer(z) = A z`」，`A` 可随 `z` 变。差的不是 ∃/∀ 的先后，
而是**答案是否依赖查询**：设备答案类型是 `Fin m`（一个符号），oracle 答案类型是 `List Bool → Bool`。

`ask_is_boundedOracle` **不存在**（`ask_not_boundedOracle` 是其否定方向）。

## 4. 还剩什么

1. **自指接线**：把子机 `S` 写回的那格符号接成 `M` 下一轮的读入（F9 之后的下一步）——只有接上，
   答案才可能依赖查询。
2. **通用解释器**：要证 `SubAnswerSpec (boundedOracle D) D`（甚至其否定），都得有「解 tag + 挑
   `spaceDeciderOf i` + 跑起来」的单台 decider；仓库存量没有（`NOTES_COLLAPSE_FINAL.md` §2 Q2 第 3 条）。
3. 真正对上 oracle 口径所需的口径桥：`OTM` 层（问口）与 `TM` 层（写符号）之间的翻译 —— 目前
   `askLoopNDecider` 直接落在 `TM`/`SpaceDecider`，而 `OracleP` 要 `OTM`。
