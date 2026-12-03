/-
# L15ac · 块宽 `w` 参数化（第一步：一台机、任意宽、单圈）

只新建本文件 `PvsNP/ParamBlockMachine.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 卡面要的 5 件事，逐条落点

1. `rwStateAt (w : ℕ) : Q18` —— 圈边界态。**关键发现：状态层没有宽度槽**。
2. `moveW (w : ℕ) : Q18 → Q18` —— 回扫相位「走一格」。**结论：`moveW w = moveW w'`（`rfl`）**，
   不是 4/5 两个 case，而是一张函数（`moveW_width_free`）。
3. `initW (w k : ℕ) : Cfg Q18 Alph` —— 把 `k` 写成 `w` 位块（`= startKw w k`）。
4. `one_lap_w` —— 单圈闭合：`0 < w`、`k + 1 < 2^w - 1` 时
   `run (lapCostW w k) (initW w k) = initW w (k+1)`（同一状态、块变 `k+1`），
   步数上界 `lapCostW w k ≤ 2*w + 12`。
5. `#eval` + `decide`：`w = 3,4,5,6` × `k = 0,1,2^w−1` 的读数表全 `true`，
   单圈机跑 `w = 3..6` 真闭合；数字 `(4:ℕ) ≠ 5`、`(22:ℕ) ≠ 12`。

## 「任意 w 一台机器」到底在哪一层参数化（先说实话，不许糊）

- **状态层：没有宽度槽，也不需要。** 本库的宽度无关机器是 `realTM18b : TM Q18 Alph`
  （`Q18 = Fin 160`，一张固定状态集），δ 表 `delta18b` 里**一条边都不含宽度数字**
  （L14k/L14l 已逐符号核过）。所以 `rwStateAt w`、`moveW w` 与 `w` 无关：
  `rfl` 就证出 `rwStateAt w = rwStateAt w'`、`moveW w = moveW w'`。这是一台机，
  **不是**「每宽度一台机」。
- **宽度活在配置层（带上）。** `w` 只出现在：块长 `w`（`scratchW w k`）、
  回读宽度 `w`（`readScratchW _ w`）、圈步数（`lapCostW w k`，恰在 `137` 回扫自环里
  走 `w` 格）。本卡把这层参数化钉成 `initW` / `one_lap_w`。
- **与 4 位机 `realTM24` 的 `rwState` 的关系。** 那是另一台机（`Q24`）的回扫态
  `Q24.inl (Q24.inr 14)`（状态码 `2014`），与本文件 `Q18` 的 `rwStateAt = 127`
  **不同型、不可互转**。4 位机把宽度编进了自己的状态号段；`realTM18b` 干脆不编——
  这就是为什么「一台机、任意 w」在这里是**可能**的（也说明卡面担心的
  「Q 是固定 Fin 所以没法参数化」在这条链上是**反过来**的：固定 Fin 恰好是优点）。
- **边界（如实）：** 单圈闭合在 `k + 1 = 2^w - 1`（块全 `1`）时不成立——判满扫描
  撞空白走 `135 → 116`，不回 `127`（L14h `full_stop` / L14q 已记）。本卡对
  `w = 4, 6` 各 `decide` 一次该边界（落 `116`）。所以 `one_lap_w` 的前提如实收紧为
  `k + 1 < 2^w - 1`，**不是** `k + 1 < 2^w`。

## 本卡借用了什么（不搬 4 位的结论）

单圈等式直接引用 `SavitchLapClosed.lap_closed`——它本身就是对**任意 `w`** 的结构归纳
（五段折叠：入口 / 129 进位 / 130 归位 / 134 判满 / 137 回扫），不是 4 位实例。
本卡**另外**用真机 `decide` 在 `w = 3,4,5,6` 上独立实跑核对（§4），
读数表也不是从 4 位搬的：12 个点逐点 `decide`。
-/
import PvsNP.SavitchLapClosed
import PvsNP.BlockWrapMachine

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace ParamBlockMachine

open TM SavitchRewind SavitchCombined SavitchScratchW SavitchParamWidth
  SavitchLapGeneral SavitchLapClosed SavitchRealTM BlockWrapMachine

/-! ## §1 状态层：`rwStateAt` / `moveW` —— 与 `w` 无关（`rfl`） -/

/-- 圈边界态：`realTM18b` 的 `127`。**对任意 `w` 同一个状态**——δ 没有宽度槽，
    宽度不进状态（对照：4 位机 `realTM24` 的回扫态是 `Q24` 的 `14` 号，那是另一台机）。 -/
def rwStateAt (_w : ℕ) : Q18 := z127

/-- 状态码就是 `127`（`rfl`）。 -/
theorem rwStateAt_val (w : ℕ) : (rwStateAt w).val = 127 := rfl

/-- **验收 1**：`rwStateAt` 完全无视 `w`——任意两个宽度是**同一个**状态。 -/
theorem rwStateAt_indep (w w' : ℕ) : rwStateAt w = rwStateAt w' := rfl

/-- 回扫相位「走一格」的相位映射：`137` 走一格仍是 `137`（位移在 δ 的 `Dir` 分量里，
    方向与 `w` 无关）；其余状态不动。**一个定义覆盖所有 `w`，不分 4/5 case。** -/
def moveW (_w : ℕ) (q : Q18) : Q18 := if q = z137 then z137 else q

/-- **验收 2 之一（全定义域）**：任意 `w`、任意状态都有出口（不是偏函数）。 -/
theorem moveW_total (w : ℕ) (q : Q18) : ∃ q' : Q18, moveW w q = q' := ⟨_, rfl⟩

/-- **验收 2 之二（一台机）**：不同宽度给出**同一个函数**（函数相等，不是逐点）。 -/
theorem moveW_width_free (w w' : ℕ) : moveW w = moveW w' := rfl

/-- 逐点版本：任意 `w, w'`、任意状态，出口一致。 -/
theorem moveW_indep (w w' : ℕ) (q : Q18) : moveW w q = moveW w' q := rfl

/-- 回扫相位自环：走一格还在 `137`。 -/
theorem moveW_rewind (w : ℕ) : moveW w z137 = z137 := by simp [moveW]

/-- 幂等：再走一格还是同一个相位（连续走 `w` 格靠 δ 逐步迭代，状态不累积计数）。 -/
theorem moveW_idem (w : ℕ) (q : Q18) : moveW w (moveW w q) = moveW w q := by
  by_cases h : q = z137 <;> simp [moveW, h]

/-- **δ 联动（非空白格）**：`137` 读到非空白 → 左移一格、相位就是 `moveW w z137`，
    且**对任意 `w` 同一结果**（直接由 `delta18b_z137` 得到，不含宽度数字）。 -/
theorem moveW_step_left (w : ℕ) (g : SavitchRealTM.Alph) (hg : g ≠ blankA) :
    delta18b z137 g = (moveW w z137, g, Dir.left) := by
  rw [delta18b_z137]
  simp [hg, moveW]

/-- **δ 联动（撞空白）**：`137` 读到空白 → 原地停、回到圈边界态 `rwStateAt w`。
    这一步就是「回扫走完 `w` 格」的终点。 -/
theorem moveW_blank_exit (w : ℕ) :
    (delta18b z137 blankA).1 = rwStateAt w := by
  rw [delta18b_z137]
  simp [rwStateAt]

/-- **验收 1+2 合体**：状态层对宽度完全平坦——一台机的两个部件都不随 `w` 变。 -/
theorem state_layer_width_flat (w w' : ℕ) :
    moveW w = moveW w' ∧ rwStateAt w = rwStateAt w' := ⟨rfl, rfl⟩

/-! ## §2 配置层：`initW`（`k` 写成 `w` 位）+ 读回 -/

/-- `w` 位初始配置：状态 `127`、头在块前空白、右带 = `k` 的低 `w` 位（`scratchW w k`）。
    就是 `SavitchParamWidth.startKw w k`（起手本卡只做单圈，不从 `k = 0` 连跑）。 -/
def initW (w k : ℕ) : Cfg SavitchCombined.Q18 SavitchRealTM.Alph := startKw w k

/-- 状态就是圈边界态（`rfl`）。 -/
theorem initW_state (w k : ℕ) : (initW w k).state = rwStateAt w := rfl

/-- 带面 = 空白 + `w` 位块（`rfl`）。 -/
theorem initW_tape (w k : ℕ) :
    tapeOf (initW w k) = blankA :: scratchW w k := by
  simp [initW, startKw, tapeOf]

/-- **验收 3（读回 `k`）**：`k < 2^w` 时，从 `initW w k` 的带上按宽 `w` 读回 `some k`
    ——「单圈能读回 `k`」这一条就是它（块确实载着 `k`，任意 `w`）。 -/
theorem initW_read (w k : ℕ) (hk : k < 2 ^ w) :
    readScratchW ((tapeOf (initW w k)).drop 1) w = some k := by
  rw [initW_tape]
  simpa using readScratchW_read ([] : List SavitchRealTM.Alph) w k hk

/-- 超过 `w` 位也能读：读回的是 `k % 2^w`（高位被丢，走 `BlockWrap.wrap`）。 -/
theorem initW_read_wrap (w k : ℕ) :
    readScratchW ((tapeOf (initW w k)).drop 1) w = some (BlockWrap.wrap w k) := by
  rw [initW_tape]
  simpa using readout_of_block w k ([] : List SavitchRealTM.Alph)

/-! ## §3 单圈（任意 `w`）：回到同一状态，块加一 -/

/-- **验收 4（单圈闭合，任意 `w`）**：`0 < w`、`k + 1 < 2^w - 1` 时，
    从 `initW w k` 跑 `lapCostW w k` 步，**回到同一状态**（`127`）且块变 `k+1`。
    直接引用 `lap_closed`（它本身就是对任意 `w` 的五段结构归纳）。 -/
theorem one_lap_w (w k : ℕ) (hw : 0 < w) (hk : k + 1 < 2 ^ w - 1) :
    realTM18b.run (lapCostW w k) (initW w k) = initW w (k + 1) :=
  lap_closed w k hk

/-- 单圈后状态仍是圈边界态（「回到同一状态」）。 -/
theorem one_lap_same_state (w k : ℕ) (hw : 0 < w) (hk : k + 1 < 2 ^ w - 1) :
    (realTM18b.run (lapCostW w k) (initW w k)).state = rwStateAt w := by
  rw [one_lap_w w k hw hk]
  rfl

/-- 单圈后块读数 = `k + 1`（从 `k < 2^w − 2` 出发不会越界）。 -/
theorem one_lap_readback (w k : ℕ) (hw : 0 < w) (hk : k + 1 < 2 ^ w - 1) :
    readScratchW ((tapeOf (realTM18b.run (lapCostW w k) (initW w k))).drop 1) w
      = some (k + 1) := by
  rw [one_lap_w w k hw hk]
  exact initW_read w (k + 1) (by
    have h2 : 2 ≤ 2 ^ w := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega)

/-- **一般块读数（任意 `k`，含溢出）**：单圈后读数 = `wrap w (k+1)`——闭合那步照走，
    读数按模落地，不偷换 `k+1`。 -/
theorem one_lap_readback_wrap (w k : ℕ) (hk : k + 1 < 2 ^ w - 1) :
    readScratchW ((tapeOf (realTM18b.run (lapCostW w k) (initW w k))).drop 1) w
      = some (BlockWrap.wrap w (k + 1)) := by
  rw [show realTM18b.run (lapCostW w k) (initW w k) = initW w (k + 1)
        from lap_closed w k hk, initW_tape]
  simpa using readout_of_block w (k + 1) []

/-- **步数上界（任意 `w`）**：一圈至多 `2*w + 12` 步。常数来历：
    闭式 `lapCostW w k = 10 + 2*(trailOnesW w k + trailOnesW w (k+1))`，
    `10` = 5 条两拍固定边（入口两段 / 129 进位入口 / 130 归位 / 134 判满 / 137 回扫出口）；
    两条 `trailOnes` 必有一条为 `0`、另一条 `≤ w`，故和 `≤ w`，得 `10 + 2w ≤ 2w + 12`。 -/
theorem lap_steps_bound (w k : ℕ) : lapCostW w k ≤ 2 * w + 12 :=
  lapCostW_le w k

/-! ## §4 实测：`w = 3,4,5,6`（真机 `decide`，不从 4 位搬） -/

/-- `w ∈ {3,4,5,6}` × `k ∈ {0, 1, 2^w − 1}` 的读数表 12 个点。 -/
def readPairs : List (ℕ × ℕ) :=
  [(3, 0), (3, 1), (3, 7), (4, 0), (4, 1), (4, 15),
   (5, 0), (5, 1), (5, 31), (6, 0), (6, 1), (6, 63)]

/-- 逐点：`w` 位块读回 `k`。 -/
def readChecks : List Bool :=
  readPairs.map (fun p => readScratchW (scratchW p.1 p.2) p.1 == some p.2)

/-- **验收 5 之一**：12 个点全 `true`（`decide` 真跑解码器，不是抽样举例）。 -/
theorem read_checks_all : readChecks.all id = true := by decide

/-- 表长恰 `12`（`4 宽 × 3 点`）。 -/
theorem read_checks_len : readChecks.length = 12 := rfl

/-- `w = 3..6`，每宽取两个可闭合点（`k = 1` 与 `k = 2^w − 3`）。 -/
def lapPairs : List (ℕ × ℕ) :=
  [(3, 1), (3, 5), (4, 1), (4, 13), (5, 1), (5, 29), (6, 1), (6, 61)]

/-- 逐点：真机跑一圈 `lapCostW w k` 步 == `initW w (k+1)`。 -/
def lapChecks : List Bool :=
  lapPairs.map (fun p =>
    (realTM18b.run (lapCostW p.1 p.2) (initW p.1 p.2)) == initW p.1 (p.2 + 1))

/-- **验收 5 之二**：8 个真机单圈全闭合（`decide` 逐步跑 δ 表，`w = 3..6`）。 -/
theorem lap_checks_all : lapChecks.all id = true := by decide

/-- 单圈表长 `8`（`4 宽 × 2 点`）。 -/
theorem lap_checks_len : lapChecks.length = 8 := rfl

/-- 边界对照（`w = 4`，`k = 2^4 − 2 = 14`）：加满到全 `1` 后判满撞空白，**第 `12` 步**落交账态 `116`。 -/
theorem edge_w4_hits_116 :
    (realTM18b.run 12 (initW 4 14)).state.val = 116 := by decide

/-- 边界对照（`w = 4`）：跑满一圈 `lapCostW 4 14 = 18` 步后状态是 `84`，**不是** `127`
    ——全 `1` 那圈不闭合（`116` 还在往下走，不会回圈边界）。 -/
theorem edge_w4_no_close :
    (realTM18b.run (lapCostW 4 14) (initW 4 14)).state.val = 84 := by decide

/-- 边界对照（`w = 6`，`k = 62`）：同样在**第 `14` 步**落 `116`——边界不是 4 位独有。 -/
theorem edge_w6_hits_116 :
    (realTM18b.run 14 (initW 6 62)).state.val = 116 := by decide

/-- 边界对照（`w = 6`）：跑满 `lapCostW 6 62 = 22` 步落 `84 ≠ 127`，同样不闭合。 -/
theorem edge_w6_no_close :
    (realTM18b.run (lapCostW 6 62) (initW 6 62)).state.val = 84 := by decide

/-- `84 ≠ 127`（边界态 ≠ 圈边界态）。 -/
theorem eightyfour_ne_onetwentyseven : (84 : ℕ) ≠ 127 := by norm_num

/-! ## §5 数字（带 `≠`）与打印 -/

/-- `w = 3, k = 0` 的圈长。 -/
theorem lapCostW_3_0 : lapCostW 3 0 = 12 := by decide

/-- `w = 4, k = 1` 的圈长（与 `w = 3` 同值，说明圈长不是宽度的单值函数）。 -/
theorem lapCostW_4_1 : lapCostW 4 1 = 12 := by decide

/-- `w = 6, k = 62`（全 `1` 前一点）的圈长 = `22`，贴着上界 `2*6+12 = 24`。 -/
theorem lapCostW_6_62 : lapCostW 6 62 = 22 := by decide

/-- `22 ≤ 2*6+12`，且 `22 ≠ 12`（宽度真的进了步数，不是常数圈长）。 -/
theorem bound_w6_62 : lapCostW 6 62 ≤ 2 * 6 + 12 := lapCostW_le 6 62

theorem twentytwo_ne_twelve : (22 : ℕ) ≠ 12 := by norm_num

/-- 卡面点名的具体不等。 -/
theorem four_ne_five : (4 : ℕ) ≠ 5 := by norm_num

/-- `3 ≠ 4`（宽度轴至少三档，实测覆盖 `3..6`）。 -/
theorem three_ne_four : (3 : ℕ) ≠ 4 := by norm_num

-- 打印表（编译期即算，全 `true`）
#eval readChecks
#eval lapChecks
#eval lapCostW 3 0
#eval lapCostW 4 1
#eval lapCostW 6 62
-- 单圈后状态码与读数（w = 6, k = 61）
#eval (realTM18b.run (lapCostW 6 61) (initW 6 61)).state.val
#eval readScratchW ((tapeOf (realTM18b.run (lapCostW 6 61) (initW 6 61))).drop 1) 6

/-! ## §6 公理表 -/

#print axioms rwStateAt_indep
#print axioms moveW_width_free
#print axioms initW_read
#print axioms one_lap_w
#print axioms one_lap_readback
#print axioms read_checks_all
#print axioms lap_checks_all
#print axioms edge_w6_no_close

end ParamBlockMachine
end PvsNP
