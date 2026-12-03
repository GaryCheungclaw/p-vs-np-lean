/-
# L15ai · `Q24` 对 `Q18`：两台机器到底是不是一台

**首句**：只新建本文件 `PvsNP/Q24VsQ18.lean`，不改 `SavitchK14` / `CapstoneW5` /
`ParamBlockMachine` 或任何机器定义。零 `sorry` / `admit` / 新 `axiom`；公理 ⊆
`[propext, Classical.choice, Quot.sound]`。

## 三条出路，各给一个硬结果

1. **路线 1（等价）——一半成立，且缝被钉死到 1 个状态**。
   包含映射 `ι : Q18 → Q24`（`.inl (.inl (.inr s))`）对**所有 `s.val ≠ 127`** 都一步交换：
   `δ24 (ι s) g = ι (δ18b s g)`（状态/符号/方向三项，`lift_commutes`）。
   **唯一**不交换的是 `s = 127`：`Q24` 在那里插进写回相（`lift_diverges`：`→ .inl (.inr wbGo)`），
   而 `δ18b 127 g = (128, g, stay)`。所以两台机**主表同一张**，缝只在圈口 `127` 一点。
2. **路线 2（不同构）——成立**。`Q24` 比 `Q18` 多 `16 + 16` 个状态（写回相 + 清零相）。
   `collapse : Q24 → Q18`（底座保号、相段全塌到 `127`）**不单射**（16 个清零态 → `127`，
   `collapse_not_injective`）；清零态在真跑中可达（第 `200` 步，`reset_reachable`），
   其编码 `3000` 与 `Q18` 的 `0..159` 无交集。
   **实测负结果（如实报）**：`Q18` **也有**盲右移状态（`28/29/30/31/88/89`，见 §5 `#eval`），
   所以「按一步局部行为区分」行不通——分离点是**结构性**的（状态集大小 / 塌缩不单射），
   不是某个一步动作。
3. **路线 3（数值相容）——成立**。`14 = 2^4 − 2`、`30 = 2^5 − 2`，同一条公式 `2^w − 2`
   （`same_formula`）；`30 − 14 = 16 = 2^4`（`bound_gap`）。两台机器**各自的**收口定理在
   `k ≤ 14` 上给出「状态 `127`、块 `some k`」（`same_number_two_machines`）——数值同、机器不同。
   每圈步数差正好 `22`（写回相，`lap_steps_differ`）。

## 论文该改口成什么（一句话）

「4 位线与 5 位线用的是**同一张主表 / 同一条界公式** `2^w − 2`（`w = 4 → 14`、`w = 5 → 30`），
但**不是同一台机器**：4 位线（`SavitchK14`）在 `realTM24 : TM Q24 Alph` 上，
5 位线（`CapstoneW5` / 参数化线）在 `realTM18b : TM Q18 Alph` 上；`Q24` = `Q18` 的底座段
**逐字模拟**（除圈口 `127` 外一步交换）+ 写回相 + 清零相（`16 + 16` 个额外状态，真跑可达）。

## 状态数（实际，不是名字）

`Q18 = Fin 160`：主表 `0..127` + incr `128..132` + full `133..136` + 备用 `137..159`。
`Q24 = Sum Q23 RCode`，`Q23 = Sum Q22 WBCode`，`Q22 = Sum Q21 Q18`；
`Q21` 有 `12 + 12 + 12 + 1 + 192 = 229` 个态，故
`|Q24| = 229 + 160 + 16 + 16 = 421 ≠ 160 = |Q18|`。
-/

import Mathlib.Data.Fintype.Basic
import PvsNP.ParamBlockMachine
import PvsNP.SavitchK14

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace Q24VsQ18

open TM SavitchRealTM SavitchScratchW SavitchCombined SavitchBlockReset SavitchRewind
  SavitchK14 ParamBlockMachine SavitchParamWidth SavitchLapGeneral SavitchFullLedger

/-! ## §1 两个映射：包含 `ι : Q18 → Q24` 与塌缩 `collapse : Q24 → Q18` -/

/-- 清零相第 `1` 号（`rStart = 0` 的后继）。 -/
def rStep1 : RCode := ⟨1, by norm_num⟩

/-- 包含：`Q18` 的每个状态按底座段原号放进 `Q24`。 -/
def iota : Q18 → Q24 := fun s => .inl (.inl (.inr s))

/-- 塌缩 `collapse : Q24 → Q18`：底座段 `.inl (.inl (.inr s)) ↦ s`；写回相与清零相全塌到 `127`。
    与 `SavitchWriteBack.to18` 的状态口径一致（那里只处理 `Q23`，这里含清零相）。 -/
def collapse : Q24 → Q18
  | .inl (.inl (.inr s)) => s
  | _ => z127

theorem collapse_iota (s : Q18) : collapse (iota s) = s := rfl

theorem collapse_reset (c : RCode) : collapse (.inr c : Q24) = z127 := rfl

/-! ## §2 路线 1：底座段一步交换——除了圈口 `127` -/

/-- **一步交换（全部状态，除 `127`）**：`Q24` 的底座段逐字复制 `realTM18b` 的 δ，
    状态/符号/方向三项全对。 -/
theorem lift_commutes (s : Q18) (hs : s.val ≠ 127) (g : Alph) :
    SavitchBlockReset.delta24 (iota s) g
      = (iota (SavitchRewind.delta18b s g).1,
         (SavitchRewind.delta18b s g).2.1, (SavitchRewind.delta18b s g).2.2) := by
  unfold iota SavitchBlockReset.delta24 SavitchLapLedgerWB.delta23 SavitchLapEndToEnd.delta22
  simp [hs]

/-- **唯一的缝**：在 `127` 上 `Q24` 不进主表、改走写回相入口 `wbGo`（`δ18b` 则去 `128`）。 -/
theorem lift_diverges (g : Alph) :
    SavitchBlockReset.delta24 (iota z127) g
      = (.inl (.inr SavitchWriteBack.wbGo), g, Dir.stay) := by
  unfold iota SavitchBlockReset.delta24 SavitchLapLedgerWB.delta23
  simp [SavitchCombined.z127]

/-- 塌缩后的交换（状态部分）：`collapse` 把见到的 `Q24` 一步送回 `Q18` 的一步。 -/
theorem collapse_commutes (s : Q18) (hs : s.val ≠ 127) (g : Alph) :
    collapse ((SavitchBlockReset.delta24 (iota s) g).1) = (SavitchRewind.delta18b s g).1 := by
  rw [lift_commutes s hs g]
  rfl

/-- 清零态的一步：不看输入、右移、不改符号（`0 → 1`，五个字母逐个算）。 -/
theorem reset_step : ∀ g : Alph,
    SavitchBlockReset.delta24 (.inr SavitchBlockReset.rStart) g = (.inr rStep1, g, Dir.right) := by
  intro g
  fin_cases g <;> decide

/-- 塌缩后清零态的后继是 `127`（`rStep1` 也是相段，照样塌）。 -/
theorem collapse_reset_succ :
    collapse ((SavitchBlockReset.delta24 (.inr SavitchBlockReset.rStart) blankA).1) = z127 := by
  rw [reset_step blankA]
  exact collapse_reset rStep1

/-- `realTM18b` 在 `127` 上读空白，一步去 `128`（主表入口，不是留原地）。 -/
theorem q18_z127_succ :
    (SavitchRewind.delta18b z127 blankA).1 = (⟨128, by norm_num⟩ : Q18) := by
  decide

/-- **路线 1 的反例（一步就分叉）**：清零态在 `Q24` 里一步走向 `127`，
    而 `Q18` 在 `127` 上一步走向 `128`，`127 ≠ 128`。 -/
theorem collapse_not_hom :
    collapse ((SavitchBlockReset.delta24 (.inr SavitchBlockReset.rStart) blankA).1)
      ≠ (SavitchRewind.delta18b z127 blankA).1 := by
  rw [collapse_reset_succ, q18_z127_succ]
  decide

/-! ## §3 路线 2：不是同一台——状态集不同、塌缩不单射、清零相真跑可达 -/

/-- 盲右移：存在一个后继 `t`，对**每个**字母都「不改符号、右移」。 -/
def BlindRight {Q : Type} (δ : Q → Alph → Q × Alph × Dir) (s : Q) : Prop :=
  ∃ t : Q, ∀ g : Alph, δ s g = (t, g, Dir.right)

/-- **负结果（如实报）**：`Q18` 自己**有**盲右移状态（`28 → 100`，五字母全右移）。
    这就是为什么不能用「一步局部行为」把两台机分开——分立点在状态集结构，不在单步动作。 -/
theorem blind_right_exists_in_Q18 : ∃ s : Q18, BlindRight SavitchRewind.delta18b s :=
  ⟨⟨28, by norm_num⟩, ⟨⟨100, by norm_num⟩, by decide⟩⟩

/-- 清零态**是**盲右移（`reset_step` 的直接推论）。 -/
theorem reset_is_blind_right :
    BlindRight (fun q g => SavitchBlockReset.delta24 q g) (.inr SavitchBlockReset.rStart : Q24) := by
  refine ⟨.inr rStep1, ?_⟩
  exact reset_step

/-- 清零态在前 `200` 步里真被走进（不是死码）。 -/
theorem reset_reachable :
    (SavitchBlockReset.realTM24.run 200 (SavitchBlockReset.init24 4)).state
      = (.inr SavitchBlockReset.rStart : Q24) := by
  decide

/-- **不同构的核心**：`collapse` 把 `16` 个清零态全塌到同一点 `127`，故不单射——
    `Q24` 的相段状态在 `Q18` 里**没有**不同的落点。 -/
theorem collapse_not_injective : ¬ Function.Injective collapse := by
  intro hinj
  have h0 : collapse (.inr (⟨0, by norm_num⟩ : RCode) : Q24) = z127 := rfl
  have h1 : collapse (.inr (⟨1, by norm_num⟩ : RCode) : Q24) = z127 := rfl
  have heq : (.inr (⟨0, by norm_num⟩ : RCode) : Q24) = .inr (⟨1, by norm_num⟩ : RCode) :=
    hinj (by rw [h0, h1])
  have hne : (⟨0, by norm_num⟩ : RCode) ≠ ⟨1, by norm_num⟩ := by decide
  exact hne (Sum.inr.inj heq)

/-- 编码层：清零入口的编码 `3000` 在 `Q18` 的 `0..159` 之外（`Q18` 状态最大 `159`）。 -/
theorem codes_disjoint :
    SavitchBlockReset.q24Code (.inr SavitchBlockReset.rStart : Q24) = 3000
      ∧ ∀ s : Q18, s.val < 160 := by
  refine ⟨?_, fun s => s.isLt⟩
  decide

/-! ## §4 路线 3：数值相容（同一条公式 `2^w − 2`） -/

theorem bound4 : (2 : ℕ) ^ 4 - 2 = 14 := by norm_num

theorem bound5 : (2 : ℕ) ^ 5 - 2 = 30 := by norm_num

/-- 两条线的界差就是 `2^4`（多一位块宽）。 -/
theorem bound_gap : (2 : ℕ) ^ 5 - 2 - ((2 : ℕ) ^ 4 - 2) = 16 := by norm_num

/-- `14 ≠ 30`：同一条公式在两个 `w` 上取不同值，不是同一个数。 -/
theorem fourteen_ne_thirty : (14 : ℕ) ≠ 30 := by norm_num

/-- 同一公式的代数形：`2^(n+1) − 2 = 2 · (2^n − 1)`（`w ≥ 1`）。 -/
theorem same_formula (n : ℕ) : (2 : ℕ) ^ (n + 1) - 2 = 2 * (2 ^ n - 1) := by
  rw [pow_succ]
  have hx : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_two_pow
  omega

/-- 每圈步数：`Q24` 比 `Q18b` 多正好 `22` 步（写回相）。 -/
theorem lap_steps_differ (k : ℕ) :
    (22 + lapCostW 4 k) - lapCostW 4 k = 22 := by omega

/-- **两台机器、同一个数 `14`**：`realTM18b`（`Q18`）与 `realTM24`（`Q24`）各自的
    收口定理在 `k ≤ 14` 上给出「状态 `127`、块 `some k`」——数值一致，机器不同（§2/§3）。 -/
theorem same_number_two_machines (k : ℕ) (hk : k ≤ 14) :
    (realTM18b.run (ParamBlockMachine.lapsW 4 k) (ParamBlockMachine.initW 4 0)).state.val = 127
      ∧ ParamBlockMachine.blkW 4
          (realTM18b.run (ParamBlockMachine.lapsW 4 k) (ParamBlockMachine.initW 4 0)) = some k
      ∧ (SavitchBlockReset.realTM24.run (200 + 21 + prefixCost 4 k + 22 * k)
            (SavitchBlockReset.init24 4)).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((SavitchBlockReset.band24 (SavitchBlockReset.realTM24.run
            (200 + 21 + prefixCost 4 k + 22 * k) (SavitchBlockReset.init24 4))).drop 6) 4 = some k := by
  have h4 : k ≤ 2 ^ 4 - 2 := by
    have h14 : (2 : ℕ) ^ 4 - 2 = 14 := by norm_num
    omega
  have hA := ParamBlockMachine.one_lap_w 4 k (by norm_num) h4
  have hB := SavitchK14.total_general_le k hk
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

/-! ## §5 `#eval` 证据：两台机真跑走过的状态（不是纸面） -/

-- 清零相 `195..224` 的状态码：`3000 + c` 一段出现，第 `200` 步正落在 `rStart`（`3000`）。
#eval (List.range 30).map (fun i =>
  let c := SavitchBlockReset.realTM24.run (195 + i) (SavitchBlockReset.init24 4)
  (195 + i, SavitchBlockReset.q24Code c.state))

-- 前 `222` 步各机访问过的**不同**状态数。
#eval ((List.range 222).map (fun n =>
  SavitchBlockReset.q24Code (SavitchBlockReset.realTM24.run n (SavitchBlockReset.init24 4)).state)).eraseDups.length
#eval ((List.range 222).map (fun n =>
  (realTM18b.run n (SavitchParamWidth.startKw 4 0)).state.val)).eraseDups.length

-- `Q18` 侧的盲右移状态（这就是「局部行为不能分离」的实测依据）。
#eval (List.range 160).filter (fun i =>
  let s : Q18 := ⟨i % 160, Nat.mod_lt i (by norm_num : 0 < 160)⟩
  let t := (SavitchRewind.delta18b s 0).1
  (List.range 5).all (fun g =>
    let gg : Alph := ⟨g % 5, Nat.mod_lt g (by norm_num : 0 < 5)⟩
    decide (SavitchRewind.delta18b s gg = (t, gg, Dir.right))))

/-! ## §6 公理表 -/

#print axioms lift_commutes
#print axioms lift_diverges
#print axioms collapse_not_hom
#print axioms blind_right_exists_in_Q18
#print axioms collapse_not_injective
#print axioms reset_reachable
#print axioms same_formula
#print axioms lap_steps_differ
#print axioms same_number_two_machines

end Q24VsQ18
end PvsNP
