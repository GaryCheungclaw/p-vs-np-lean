# L145 · 把 `mulU_run` 抬到块编码带上（S3）

**结论先说**：S3 **成了**。`PvsNP/MulVarUEnc.lean`（211 行，`lake env lean` **EXIT=0**，
零 sorry / 零 admit，`#print axioms` = `[propext, Classical.choice, Quot.sound]`）。

剩下的不是「缺什么大件」，而是**一条显式前提 `hhalt` 没被消掉**（见 §2），
以及 S4 的路线选择（见 §3）。

---

## 1. 交付（`PvsNP/MulVarUEnc.lean`）

| 定理 | 陈述（简写） | 状态 |
|---|---|---|
| `mulU_onBlocks_run` | `∃ i' j' ≤ mulSteps a b`，`(blockSim mulU encBlk decBlk).run (11*mulSteps a b) (bz (padCfg start n n)) = bz (padCfg end i' j')` | ✅ |
| `mulU_onBlocks_run_dec` | 上式的块带**解码**：`decTapeL cfg.left = end.left ++ hz^{i'}`、`decTape (cfg.head::cfg.right) = (end.head::end.right) ++ hz^{j'}` | ✅ |
| `mulU_onBlocks_run_1_1` / `_2_2` | 具体实例，`hhalt` 由 `decide` **真跑掉**（`mulSteps 1 1 = 26`、`mulSteps 2 2 = 100`，都是 `decide` 验的） | ✅ |

辅料：`startCfg / endCfg`（照抄 `mulU_run` 的逐字配置）、`decTape / decTapeL`
（块带 → `ΓH` 带，按 `encList4` / `encLeft4` 的格序方向切开）、
`encList4_append / encLeft4_append / decTape_encList4(_append) / decTapeL_encLeft4(_append)`。

**踩坑记录**：`decBlk ⟨(encBlk g).c0,…⟩` 与 `decBlk (encBlk g)` 结构 eta 上 defeq，
但 `simp` 的模式匹配对不上 —— 要一条显式的 `decBlk_encBlk'`（字段展开版）才能让
`decTape` 的 4-格模式接通。

## 2. 唯一没消掉的前提：`hhalt`

```lean
hhalt : ∀ k, k < mulSteps a b → ¬ mulU.halted (mulU.run k (startCfg a b L))
```

* `mulU_run` 本身**零前提**（`cfH` 形式、无条件）——任务里担心的
  `hdec : dec (e g) = g` 那一类前提**不存在**：`hdec` 由 `decBlk_encBlk` 给（`by decide`），
  `blockSim_run_full` 的 `Safe` 也已被 L141 的 `padCfg` 路线吃掉。**这两项都已消掉。**
* 但 `blockSim` 的 11 步模拟前提是 `¬ M.halted`（每一步都要），`mulU_run` 的证明
  （`phase0 / loop_aux / finalize` 三段）**没有把「中途状态 ≠ 9 / ≠ 99」抽成引理**。
  而它**不能**从 `mulU_run` 反推：停机态是吸收态，所以「终点状态 = 9」与
  「中途某一刻状态 = 9」不矛盾。
* 现状：作为**显式假设**保留，并用 `decide` 在 `(a,b) = (1,1)`、`(2,2)` 上真跑掉
  ⇒ 不是空话（不是 vacuous 假设）。
* **消掉它需要什么**：在 `MulU.lean` 里补一条
  `mulU_phase_ne : ∀ k, k < mulSteps a b → (mulU.run k c).state ≠ 9 ∧ ≠ 99`，
  证明方式 = 照 `mulU_run` 的三段结构做「状态集合」归纳（`phase0` 后状态 ∈ {2,10,20,…}、
  `loop_aux` 每轮状态 ∈ {2,3,4,5,6,7,8}、`finalize` ∈ {10,11,12,13}）。
  工程量约 150–250 行，**纯机械**，且 `AddU` 需要同款（S4 一起做更省）。
  → 建议：**不要**按机器分开做，直接做一个通用的
  「`δ` 显式给出 ⇒ 状态不进 `accept/reject`」的小框架（一次性投资）。

## 3. S4（编码版加法 / 单轮 `mulVar`）还差什么

S4 = 「单轮 `mulVar` = 编码版 `mulU` + `addTM` 的编码版」。

**关键判断（会影响 S4 的做法，先说）**：块层**没有**「先跑 `blockSim M₁` 再跑
`blockSim M₂`」的免费合成律 —— 两个 `blockSim` 的 `BState` 不同，不是同一个 TM。
所以 S4 **不要**做成「两段拼」，要做成**一台复合机**：

1. **造机器**：`mulRound : TM ℕ ΓH`（`mulU` 的出口配置正好是 `addU` 的入口形状：
   `cfH 9 (hz^{a+b+1} ++ L) (hw^{a*b} ++ [hz])` vs `addU` 入口
   `cfH 0 L' (hw^p ++ hx :: hw^q ++ [hz])` —— **注意 `hx` 分隔符要补一个**，
   所以复合前要一段「写 `hx`」的接线，或直接把 `addU` 的入口改成允许 `[hz]` 收尾的空 `q`
   （`addU_run 0 0` 那支已经处理 `q = 0`，可复用 `hz` 入口）。
2. **`mulRound_run`**：`addSteps` 与 `mulSteps` 直接相加（`TM.run_add` + 两个 `_run`），
   `LET` 补 `hx` 的那几步。
3. **抬带**：`blockSim_run_full mulRound encBlk decBlk` 一次实例 ⇒ 只有**一个** `hhalt`
   （对复合机），比「两段各自 `hhalt` 再拼」省一半活。
4. **`hhalt` 消掉**：同上 §2 —— 复合机的工作量 ≈ 各段之和，但只用证一次。

**还缺的清单**：

| 缺什么 | 说明 | 估 |
|---|---|---|
| `mulRound` 的定义 + 接线段（写 `hx`） | `addU` 入口要 `hx` 分隔符，`mulU` 出口没有 | 60–100 行 |
| `mulRound_run` | 两个 `_run` + `run_add` | 40–80 行 |
| `hhalt`（`mulRound` 版） | §2 的状态归纳，一次性框架 | 150–250 行 |
| `mulVarBits` 的 `In` 桥（S5 才要） | `oneEntry n ↔ encList` 翻译，见 L129 §4 | S5 |

**不需要**：任何新的编码定理、任何 `enc blank = none⁴` 类假设 —— L141 已证明用不上
（`encBlk hz = some false ×4` 原样可用，`decBlk_hz` 把它解回 `hz`）。

## 4. 复现

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/MulVarUEnc.lean
# EXIT=0（仅 mathlib 本地改动的 warning）
lake env lean -o .lake/build/lib/lean/PvsNP/MulVarUEnc.olean PvsNP/MulVarUEnc.lean
```
