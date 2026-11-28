import PvsNP.MoveBlkH
import PvsNP.MulOnTapeH

/-!
# P16 `CntRefill3H`：`hw^(q*m) + hw^g` 加法段 + `cntRefill3` 三段串接

## 为什么不是 `cntRefillH` / `stampTM`

`cntRefillH q m g = stampTM (q*m+g+1)` 把计数器长度写进了 `start`。
但真运行里 `q`（状态数）、`m`（带数）、`g`（头位置）是从查询串里**解出来的**
（`CodeOracleRoute.lean:99`、`codeQuery`），随输入变化 ⇒ 不能当状态参数；
「`q,m,g` 是程序常量」这条捷径不成立。所以必须**在带上**把
`hw^q ho hw^m ho hw^g` 变成 `hw^(q*m+g)`：

1. `MulOnTapeH.mulTape`（无参数，自己数）：`hw^q ho hw^m ho hw^g ho T`
   ↦ `hw^(q*m) hx hw^q ho hw^m ho hw^g ho T`（原块保住，产物前加 `hx` 墙）；
2. `MoveBlkH.moveBlk`（无参数）：把 `hw^g` 块并进乘积块、中间两块擦成 `hz`
   ↦ 左带 `hw^(q*m+g)`、读头落 `hz`；
3. `lwTM`（本文件，无参数）：把读头请回整条带子的最左格，把块摆到**右带**上
   （计数/冲压机要的入口形：左带空、头在最左格、右带 `hw^(q*m+g) :: T`）。

接缝：`mulOut --(srTM 1 步)--> mbIn --(moveBlk)--> mbOut --(lwTM)--> 出口`。
每段的 `run` 定理都在自己的起始状态上陈述，接缝用 `TapeEq`（三条 `rfl`）逐字给出。

## 交付（零 sorry）

* `srTM` / `sr_run`：右移一格（把 `mulTape` 落在乘积块左侧 `hz` 上的头请进块内）；
* `lwTM` / `lw_run` / `lw_steps` / `lw_space` / `lw_space_one`：左走清场。
  `lw_run` 同时吃两种底：左带 `hw^n` 与 `hw^n ++ [hz]`（后者正是 `moveBlk` 出口，
  因为右移一格会在左带留一格 `hz`）；
* `addG_run`：①（`moveBlk` 把 `hw^Q` 与 `hw^g` 相加）+ 清场，出口是冲压机吃的形；
* `cntRefill3_run`：②（`mulTape → srTM → moveBlk → lwTM`，三段真跑 + 1 步缝）；
* 若干 `decide` 实例。

⚠️ 为什么不是「一台机器」：`TM.seq` 的 `seq_run_accept_from'` 要求前段**沿途一步不停机**。
`mulTape` / `moveBlk` 都还没有 `_noHalt`，所以本文件写成**格局级**串接。
`moveBlk_noHalt` 是把 `seq` 复合体拼起来之前的**唯一阻塞点**（见 `NOTES_P16_PREP.md` 续）。
-/

set_option autoImplicit false

namespace PvsNP
namespace CntRefill3H

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 0. 接缝工具：只比带子，不比状态 -/

/-- 两条格局的**带子**逐字相同（状态可以不同：`seq` 的接缝正是这样）。 -/
def TapeEq {Q Q' : Type} (c : Cfg Q ΓH) (c' : Cfg Q' ΓH) : Prop :=
  c.left = c'.left ∧ c.head = c'.head ∧ c.right = c'.right

theorem tapeEq_refl {Q : Type} (c : Cfg Q ΓH) : TapeEq c c := ⟨rfl, rfl, rfl⟩

/-! ## 1. `srTM`：右移一格（缝 1：`mulTape` 出口 → `moveBlk` 入口） -/

/-- 右移一格。状态 `1` 走一步右移，`0` 停机（`accept`），`2` 为占位 `reject`。 -/
def srδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 1 then (0, g, Dir.right) else (0, g, Dir.stay)

/-- 单步右移机。 -/
def srTM : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 2
  blank := hz
  inp := inpB
  δ := srδ

theorem srTM_blank : srTM.blank = hz := rfl

/-- 一步：头在左带空、`x` 上的 `hz` 处，右移进块内（左带留下那格 `hz`）。 -/
theorem sr_run (x : ΓH) (R : List ΓH) :
    srTM.run 1 (⟨1, [], hz, x :: R⟩ : Cfg ℕ ΓH) = ⟨0, [hz], x, R⟩ := by
  show srTM.step (⟨1, [], hz, x :: R⟩ : Cfg ℕ ΓH) = ⟨0, [hz], x, R⟩
  simp [TM.step, TM.halted, TM.move, srTM, srδ]

/-! ## 2. `lwTM`：左走清场（把块摆到右带上，头落最左 `hz`） -/

/-- 状态 `1`：起步（头在块右侧的 `hz` 上，左带是块），左移一格；
状态 `2`：在块里左移（读 `hz` 即到最左端，停机）；`0` 停机、`3` 只作占位 `reject`。 -/
def lwδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 1 then (2, g, Dir.left)
  else if s = 2 then (if g = hz then (0, hz, Dir.stay) else (2, g, Dir.left))
  else (0, g, Dir.stay)

/-- 左走清场机。 -/
def lwTM : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 3
  blank := hz
  inp := inpB
  δ := lwδ

theorem lwTM_blank : lwTM.blank = hz := rfl

/-! ### 2.1 四类单步 -/

/-- 起步左移：左带有格（吃一格进右带）。 -/
theorem lw_kick_cons (p : ΓH) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    lwTM.step (⟨1, p :: L, a, R⟩ : Cfg ℕ ΓH) = ⟨2, L, p, a :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, lwTM, lwδ]

/-- 起步左移：左带空（补一格 `hz`）。 -/
theorem lw_kick_nil (a : ΓH) (R : List ΓH) :
    lwTM.step (⟨1, [], a, R⟩ : Cfg ℕ ΓH) = ⟨2, [], hz, a :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, lwTM, lwδ]

/-- 块内左移一格（左带有格）。 -/
theorem lw_walk_cons (p : ΓH) (L : List ΓH) (a : ΓH) (ha : a ≠ hz) (R : List ΓH) :
    lwTM.step (⟨2, p :: L, a, R⟩ : Cfg ℕ ΓH) = ⟨2, L, p, a :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, lwTM, lwδ, ha]

/-- 块内左移一格（左带空：补一格 `hz`）。 -/
theorem lw_walk_nil (a : ΓH) (ha : a ≠ hz) (R : List ΓH) :
    lwTM.step (⟨2, [], a, R⟩ : Cfg ℕ ΓH) = ⟨2, [], hz, a :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, lwTM, lwδ, ha]

/-- 读 `hz` 停机。 -/
theorem lw_halt (L : List ΓH) (R : List ΓH) :
    lwTM.step (⟨2, L, hz, R⟩ : Cfg ℕ ΓH) = ⟨0, L, hz, R⟩ := by
  simp [TM.step, TM.halted, TM.move, lwTM, lwδ]

/-! ### 2.2 两步收尾（底 `[]` / 底 `[hz]`，结果逐字相同） -/

/-- 底 `[]`：补一格 `hz` 再停机。 -/
theorem lw_two_nil (R : List ΓH) :
    lwTM.run 2 (⟨2, [], hw, R⟩ : Cfg ℕ ΓH) = ⟨0, [], hz, hw :: R⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  rw [show lwTM.run 1 (⟨2, [], hw, R⟩ : Cfg ℕ ΓH) = ⟨2, [], hz, hw :: R⟩ from
    lw_walk_nil hw (by decide) R]
  exact lw_halt [] (hw :: R)

/-- 底 `[hz]`（`moveBlk` 出口形）：吃底那格再停机，结果与 `lw_two_nil` 逐字相同。 -/
theorem lw_two_hz (R : List ΓH) :
    lwTM.run 2 (⟨2, [hz], hw, R⟩ : Cfg ℕ ΓH) = ⟨0, [], hz, hw :: R⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  rw [show lwTM.run 1 (⟨2, [hz], hw, R⟩ : Cfg ℕ ΓH) = ⟨2, [], hz, hw :: R⟩ from
    lw_walk_cons hz [] hw (by decide) R]
  exact lw_halt [] (hw :: R)

/-! ### 2.3 走段与主定理 -/

/-- **走段**：从左带 `hw^m ++ B`（`B` 是 `[]` 或一格 `hz`）走到底、头落 `hz`、停机。
步数恰好 `m+2`。 -/
theorem lw_walk_gen (B : List ΓH) (hB : B = [] ∨ B = [hz]) (m : ℕ) :
    ∀ R : List ΓH,
      lwTM.run (m + 2) (⟨2, List.replicate m hw ++ B, hw, R⟩ : Cfg ℕ ΓH)
        = ⟨0, [], hz, List.replicate (m + 1) hw ++ R⟩ := by
  induction m with
  | zero =>
    intro R
    rcases hB with rfl | rfl
    · exact lw_two_nil R
    · exact lw_two_hz R
  | succ k ih =>
    intro R
    have hs : lwTM.run 1 (⟨2, hw :: (List.replicate k hw ++ B), hw, R⟩ : Cfg ℕ ΓH)
        = ⟨2, List.replicate k hw ++ B, hw, hw :: R⟩ :=
      lw_walk_cons hw (List.replicate k hw ++ B) hw (by decide) R
    rw [show k + 1 + 2 = 1 + (k + 2) by omega, TM.run_add, List.replicate_succ,
      List.cons_append, hs, ih (hw :: R), PvsNP.MulOnTapeH.rep_cons_rep]

/-- **主定理 `lw_run`**：入口「左带 `hw^n ++ B`、头在 `hz`」（`B = []` 或 `B = [hz]`），
出口「左带空、头在最左 `hz`、右带 `hw^n ++ hz :: T`」。`n+2` 步。 -/
theorem lw_run (B : List ΓH) (hB : B = [] ∨ B = [hz]) (n : ℕ) (T : List ΓH) :
    lwTM.run (n + 2) (⟨1, List.replicate n hw ++ B, hz, T⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, List.replicate n hw ++ hz :: T⟩ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rcases hB with rfl | rfl
    · rw [show (0 + 2) = 1 + 1 from rfl, TM.run_add]
      rw [show lwTM.run 1 (⟨1, List.replicate 0 hw ++ [], hz, T⟩ : Cfg ℕ ΓH)
            = ⟨2, [], hz, hz :: T⟩ from lw_kick_nil hz T]
      exact lw_halt [] (hz :: T)
    · rw [show (0 + 2) = 1 + 1 from rfl, TM.run_add]
      rw [show lwTM.run 1 (⟨1, List.replicate 0 hw ++ [hz], hz, T⟩ : Cfg ℕ ΓH)
            = ⟨2, [], hz, hz :: T⟩ from lw_kick_cons hz [] hz T]
      exact lw_halt [] (hz :: T)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hkick : lwTM.run 1 (⟨1, hw :: (List.replicate k hw ++ B), hz, T⟩ : Cfg ℕ ΓH)
        = ⟨2, List.replicate k hw ++ B, hw, hz :: T⟩ :=
      lw_kick_cons hw (List.replicate k hw ++ B) hz T
    rw [show k + 1 + 2 = 1 + (k + 2) by omega, TM.run_add, List.replicate_succ,
      List.cons_append, hkick, lw_walk_gen B hB k (hz :: T)]
    rfl

/-- 步数：`n+2`。 -/
def lwSteps (n : ℕ) : ℕ := n + 2

/-- **空间**：底是 `[]` 时带长恰 `+1`（收尾补一格；起步那步不增不减）。 -/
theorem lw_space (n : ℕ) (T : List ΓH) :
    PvsNP.ChkStateH.cellCount
        (lwTM.run (n + 2) (⟨1, List.replicate n hw, hz, T⟩ : Cfg ℕ ΓH))
      = PvsNP.ChkStateH.cellCount (⟨1, List.replicate n hw, hz, T⟩ : Cfg ℕ ΓH) + 1 := by
  have e : (⟨1, List.replicate n hw, hz, T⟩ : Cfg ℕ ΓH)
      = ⟨1, List.replicate n hw ++ [], hz, T⟩ := by rw [List.append_nil]
  rw [e, lw_run [] (Or.inl rfl) n T]
  show ([] : List ΓH).length + 1 + (List.replicate n hw ++ hz :: T).length
      = ((List.replicate n hw ++ []).length + 1 + T.length) + 1
  simp [List.length_append, List.length_replicate]
  omega

/-- **空间**：底是 `[hz]`（`moveBlk` 出口）时带长**一点不长**。 -/
theorem lw_space_one (n : ℕ) (T : List ΓH) :
    PvsNP.ChkStateH.cellCount
        (lwTM.run (n + 2) (⟨1, List.replicate n hw ++ [hz], hz, T⟩ : Cfg ℕ ΓH))
      = PvsNP.ChkStateH.cellCount
          (⟨1, List.replicate n hw ++ [hz], hz, T⟩ : Cfg ℕ ΓH) := by
  rw [lw_run [hz] (Or.inr rfl) n T]
  show ([] : List ΓH).length + 1 + (List.replicate n hw ++ hz :: T).length
      = (List.replicate n hw ++ [hz]).length + 1 + T.length
  simp [List.length_append, List.length_replicate]
  omega

/-! ## 3. ① `addG_run`：`hw^Q` 与 `hw^g` 相加 + 清场 -/

/-- `moveBlk` 入口（`L0` 是左带余料；来自 `srTM` 时为 `[hz]`）。 -/
def mbIn (Q q m g : ℕ) (L0 T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, L0, hw,
    List.replicate (Q - 1) hw ++
      (hx :: (List.replicate q hw ++
        (ho :: (List.replicate m hw ++
          (ho :: (List.replicate g hw ++ (ho :: T)))))))⟩

/-- `moveBlk` 出口：左带 `hw^(Q+g) ++ L0`、头落 `hz`。 -/
def mbOut (Q q m g : ℕ) (L0 T : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, List.replicate (Q + g) hw ++ L0, hz,
    List.replicate (q + m + 2) hz ++ (ho :: T)⟩

/-- **① `addG_run`**：`hw^Q hx hw^q ho hw^m ho hw^g ho T` → 左带 `hw^(Q+g)`、
头请回最左、右带 `hw^(Q+g) :: 清场残渣`（冲压/计数相能吃的入口形）。
两段：`moveBlk`（加法本体）+ `lwTM`（清场）；接缝是 `TapeEq`。 -/
theorem addG_run (Q q m g : ℕ) (hQ : 1 ≤ Q) (hq : 1 ≤ q) (hm : 1 ≤ m) (hg : 1 ≤ g)
    (L0 T : List ΓH) (hL0 : L0 = [] ∨ L0 = [hz]) :
    MoveBlkH.moveBlk.run (MoveBlkH.moveBlkSteps Q q m g) (mbIn Q q m g L0 T) = mbOut Q q m g L0 T
    ∧ TapeEq (mbOut Q q m g L0 T)
        ⟨1, List.replicate (Q + g) hw ++ L0, hz, List.replicate (q + m + 2) hz ++ (ho :: T)⟩
    ∧ lwTM.run (Q + g + 2)
        ⟨1, List.replicate (Q + g) hw ++ L0, hz, List.replicate (q + m + 2) hz ++ (ho :: T)⟩
      = ⟨0, [], hz,
          List.replicate (Q + g) hw ++ hz :: (List.replicate (q + m + 2) hz ++ (ho :: T))⟩ := by
  exact ⟨MoveBlkH.moveBlk_run_pretty Q q m g hQ hq hm hg L0 T, tapeEq_refl _, 
    lw_run L0 hL0 (Q + g) (List.replicate (q + m + 2) hz ++ (ho :: T))⟩

/-! ## 4. ② `cntRefill3_run`：三段真跑 + 1 步缝

入口：`hw^q ho hw^m ho hw^g ho T`（读头压第一格，左带空）。
出口：左带空、头在最左 `hz`、右带 `hw^(q*m+g) :: hz^(q+m+3) ho :: T`。 -/

/-- 三段入口（`mulTape` 入口：`T` 位置接 g 块与尾巴）。 -/
def c3In (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  MulOnTapeH.entry q m (List.replicate g hw ++ ho :: T)

/-- `mulTape` 出口（= 缝 1 的带子）。 -/
def c3MulOut (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  MulOnTapeH.exit q m (List.replicate g hw ++ ho :: T)

/-- 缝 1 入口（`srTM.start`；带子 = `c3MulOut`）。 -/
def c3SrIn (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, [], hz,
    List.replicate (q * m) hw ++
      (hx :: (List.replicate q hw ++
        (ho :: (List.replicate m hw ++
          (ho :: (List.replicate g hw ++ (ho :: T)))))))⟩

/-- 缝 1 出口（带子 = `moveBlk` 入口，`L0 = [hz]`）。 -/
def c3SrOut (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, [hz], hw,
    List.replicate (q * m - 1) hw ++
      (hx :: (List.replicate q hw ++
        (ho :: (List.replicate m hw ++
          (ho :: (List.replicate g hw ++ (ho :: T)))))))⟩

/-- `moveBlk` 入口（`moveBlk.start`；带子 = `c3SrOut`）。 -/
def c3MbIn (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, [hz], hw,
    List.replicate (q * m - 1) hw ++
      (hx :: (List.replicate q hw ++
        (ho :: (List.replicate m hw ++
          (ho :: (List.replicate g hw ++ (ho :: T)))))))⟩

/-- `moveBlk` 出口（带子 = `lwTM` 入口）。 -/
def c3MbOut (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, List.replicate (q * m + g) hw ++ [hz], hz,
    List.replicate (q + m + 2) hz ++ (ho :: T)⟩

/-- `lwTM` 入口（`lwTM.start`；带子 = `c3MbOut`）。 -/
def c3LwIn (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, List.replicate (q * m + g) hw ++ [hz], hz,
    List.replicate (q + m + 2) hz ++ (ho :: T)⟩

/-- 三段出口：冲压/计数相能吃的形（左带空、头在最左 `hz`、右带计数器块）。 -/
def c3Out (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, [], hz,
    List.replicate (q * m + g) hw ++ hz :: (List.replicate (q + m + 2) hz ++ (ho :: T))⟩

/-- 缝 1：`mulTape` 出口的带子 = `srTM` 入口的带子。 -/
theorem c3_tape1 (q m g : ℕ) (T : List ΓH) : TapeEq (c3MulOut q m g T) (c3SrIn q m g T) :=
  ⟨rfl, rfl, rfl⟩

/-- 缝 2：`srTM` 出口的带子 = `moveBlk` 入口的带子。 -/
theorem c3_tape2 (q m g : ℕ) (T : List ΓH) : TapeEq (c3SrOut q m g T) (c3MbIn q m g T) :=
  ⟨rfl, rfl, rfl⟩

/-- 缝 3：`moveBlk` 出口的带子 = `lwTM` 入口的带子。 -/
theorem c3_tape3 (q m g : ℕ) (T : List ΓH) : TapeEq (c3MbOut q m g T) (c3LwIn q m g T) :=
  ⟨rfl, rfl, rfl⟩

/-- 第一段：`mulTape` 自己数出 `q*m`（无参数）。 -/
theorem cnt3_mul (q m g : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (T : List ΓH) :
    ∃ t, MulOnTapeH.mulTape.run t (c3In q m g T) = c3MulOut q m g T := by
  obtain ⟨t, ht⟩ := MulOnTapeH.mulTape_run q m hq hm (List.replicate g hw ++ ho :: T)
  exact ⟨t, ht⟩

/-- 缝 1 单步（`hw^n` 块版）：右移一格进块内（左带留一格 `hz`）。 -/
theorem sr_run_rep (n : ℕ) (hn : 1 ≤ n) (R : List ΓH) :
    srTM.run 1 (⟨1, [], hz, List.replicate n hw ++ R⟩ : Cfg ℕ ΓH)
      = ⟨0, [hz], hw, List.replicate (n - 1) hw ++ R⟩ := by
  rw [show n = (n - 1) + 1 by omega, List.replicate_succ, List.cons_append]
  exact sr_run hw (List.replicate (n - 1) hw ++ R)

/-- 缝 1 单步：右移一格进块内（左带留一格 `hz`）。 -/
theorem cnt3_seam1 (q m g : ℕ) (hqm : 1 ≤ q * m) (T : List ΓH) :
    srTM.run 1 (c3SrIn q m g T) = c3SrOut q m g T := by
  unfold c3SrIn c3SrOut
  exact sr_run_rep (q * m) hqm _

/-- 第二段：`moveBlk` 把 `hw^g` 并进乘积块（中间两块擦成 `hz`）。 -/
theorem cnt3_mb (q m g : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hg : 1 ≤ g)
    (hqm : 1 ≤ q * m) (T : List ΓH) :
    MoveBlkH.moveBlk.run (MoveBlkH.moveBlkSteps (q * m) q m g) (c3MbIn q m g T)
      = c3MbOut q m g T :=
  MoveBlkH.moveBlk_run_pretty (q * m) q m g hqm hq hm hg [hz] T

/-- 第三段：`lwTM` 把块摆到右带、头落最左 `hz`。 -/
theorem cnt3_lw (q m g : ℕ) (T : List ΓH) :
    lwTM.run (q * m + g + 2) (c3LwIn q m g T) = c3Out q m g T :=
  lw_run [hz] (Or.inr rfl) (q * m + g) (List.replicate (q + m + 2) hz ++ (ho :: T))

/-- **② 主交付 `cntRefill3_run`**：三段串接（接缝逐字）。

`hw^q ho hw^m ho hw^g ho T` ↦ 计数器块 `hw^(q*m+g)` 摆在「左带空、头在最左格」的入口形；
原件三块被擦成 `hz`（`moveBlk` 的语义），`ho :: T` 尾巴保住。 -/
theorem cntRefill3_run (q m g : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hg : 1 ≤ g) (T : List ΓH) :
    ∃ t1,
      MulOnTapeH.mulTape.run t1 (c3In q m g T) = c3MulOut q m g T
      ∧ TapeEq (c3MulOut q m g T) (c3SrIn q m g T)
      ∧ srTM.run 1 (c3SrIn q m g T) = c3SrOut q m g T
      ∧ TapeEq (c3SrOut q m g T) (c3MbIn q m g T)
      ∧ MoveBlkH.moveBlk.run (MoveBlkH.moveBlkSteps (q * m) q m g) (c3MbIn q m g T)
          = c3MbOut q m g T
      ∧ TapeEq (c3MbOut q m g T) (c3LwIn q m g T)
      ∧ lwTM.run (q * m + g + 2) (c3LwIn q m g T) = c3Out q m g T := by
  have hqm : 1 ≤ q * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨t1, h1⟩ := cnt3_mul q m g hq hm T
  exact ⟨t1, h1, c3_tape1 q m g T, cnt3_seam1 q m g hqm T, c3_tape2 q m g T,
    cnt3_mb q m g hq hm hg hqm T, c3_tape3 q m g T, cnt3_lw q m g T⟩

/-! ## 5. `decide` 实例 -/

/-- `lwTM`：3 格块、底 `[]`：5 步清场。 -/
theorem lw_demo :
    lwTM.run 5 (⟨1, [hw, hw, hw], hz, [ho]⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, [hw, hw, hw, hz, ho]⟩ := by decide

/-- `lwTM`：3 格块、底 `[hz]`（`moveBlk` 出口形）：5 步，结果与上面逐字相同。 -/
theorem lw_demo_one :
    lwTM.run 5 (⟨1, [hw, hw, hw, hz], hz, [ho]⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, [hw, hw, hw, hz, ho]⟩ := by decide

/-- `srTM`：一格缝。 -/
theorem sr_demo :
    srTM.run 1 (⟨1, [], hz, [hw, ho]⟩ : Cfg ℕ ΓH) = ⟨0, [hz], hw, [ho]⟩ := by decide

end CntRefill3H
end PvsNP
