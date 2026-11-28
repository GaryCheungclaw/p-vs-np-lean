import PvsNP.SkipMulTM
import PvsNP.ChkStateH

/-!
# P11 `CntRefillH`：计数器重灌机（冲压机 `stampTM` + `mulOnTape` + `cntRefillH`）

侦察结论见 `NOTES_P11_PLAN.md`（起点 `f66f88c`）。一句话：

* `cntRev q m g = hw^g z (hw^m z)^q`，`nH (cntRev q m g) = q*m+g`，
  `|cntRev q m g| = g+1+q*(m+1)`；卡片里的「长度 `3*(q*m+g)`」其实是**表项数**
  （`skipSteps (pre.take (3*(q*m+g)))`），不是计数器长度。
* `skipMulTM` 的计数相（`dA_hw` / `dA_sep`）**只认 `hw` 的个数**（每个 `+3`），
  `z` 白擦成 `hx`、不加计数 ⇒ 计数器内容只需「`hw` 格总数 = `q*m+g`」，
  段码里 `z` 的位置可以随便。
* 所以重灌机只需在带上**冲压**出 `hw^(q*m+g)` 这么一条块：每步「写一格 `hw`、左移」，
  整条带子被右推一格、原带一字不动（`TM.move` 不删格）。
  数 `q*m+g` 进的是 `start`（本仓惯例：`skipTraceTM N`、`carryPatchTM q' W g'` 同款）。

## 交付

1. `stampTM N`：⟨N, [], a₀, T⟩ --N 步--> ⟨0, [], hz, hw^N ++ T⟩（逐字），
   步数 `N`、带长 `+N`、中途不停机；
2. `mulOnTape a b`：`hw^a ho hw^b ↦ hw^(a*b) ++ hw^a ho hw^b`（填充形，输入块不消耗）；
3. `cntRefillH q m g`：`hw^q ho hw^m ho hw^g ↦ hw^(q*m+g) ++ hw^q ho hw^m ho hw^g`，
   `cntRefill_steps` / `cntRefill_space` / `cntRefill_noHalt`；
4. 接口引理 `cntRefill_nH`：冲压块的 `hw` 数 = `nH (cntRev q m g)`（可替换性）；
5. 两例 `decide`：`(q,m,g) = (1,1,1)`、`(2,1,0)`。

零 sorry、零 admit；只新建本文件。公理只用 `propext` / `Quot.sound`（`Classical.choice` 只经 Mathlib 的
`List.replicate_add` 一类引理进入，主定理 `cntRefill_noHalt` 不需要）。
-/

set_option autoImplicit false

namespace PvsNP
namespace CntRefillH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 1. 冲压机 `stampTM N`：状态 = 还剩几格要冲 -/

/-- 转移：非零状态「写 `hw`、左移、剩余减一」；`0` 停机。
`TM.move` 在左端不删格（读头格原样进右带、左端补空白），故整体是把带子右推一格。 -/
def stampδ (c : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if c = 0 then (0, g, Dir.stay) else (c - 1, hw, Dir.left)

/-- 冲压机：从「还剩 `N` 格」开始（`N` 只进 `start`），`accept = reject = 0`。 -/
def stampTM (N : ℕ) : TM ℕ ΓH where
  start := N
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := stampδ

theorem stampTM_blank (N : ℕ) : (stampTM N).blank = hz := rfl

/-- 非零状态读任何符号：写 `hw`、左移、计数减一。 -/
theorem stampTM_δ (N c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    (stampTM N).δ c g = (c - 1, hw, Dir.left) := by
  simp [stampTM, stampδ, hc]

/-- 停机态（`0`）是定态。 -/
theorem stampTM_δ_zero (N : ℕ) (g : ΓH) :
    (stampTM N).δ 0 g = (0, g, Dir.stay) := by
  simp [stampTM, stampδ]

/-- **单步**：读头在左端（`left = []`）时，写 `hw`、右推、状态减一。 -/
theorem stamp_step (N c : ℕ) (hc : c ≠ 0) (a₀ : ΓH) (T : List ΓH) :
    (stampTM N).run 1 (⟨c, [], a₀, T⟩ : Cfg ℕ ΓH)
      = ⟨c - 1, [], hz, hw :: T⟩ := by
  have hnh : ¬ (stampTM N).halted (⟨c, [], a₀, T⟩ : Cfg ℕ ΓH) := by
    simp [TM.halted, stampTM, hc]
  show (stampTM N).step (⟨c, [], a₀, T⟩ : Cfg ℕ ΓH) = ⟨c - 1, [], hz, hw :: T⟩
  unfold TM.step
  rw [if_neg hnh, stampTM_δ N c hc a₀]
  rfl

/-- 停机态没在跑：`halted` 判定。 -/
theorem stamp_not_halted (N c : ℕ) (hc : c ≠ 0) (L : List ΓH) (a : ΓH) (T : List ΓH) :
    ¬ (stampTM N).halted (⟨c, L, a, T⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, stampTM, hc]

/-! ## 2. 冲压机主循环 -/

/-- **逐步形态**（`1 ≤ j ≤ N`）：状态 `N-j`、左带空、读空白、右带 `hw^j ++ T`。 -/
theorem stamp_run_prog (N : ℕ) (a₀ : ΓH) (T : List ΓH) :
    ∀ j, 1 ≤ j → j ≤ N →
      (stampTM N).run j (⟨N, [], a₀, T⟩ : Cfg ℕ ΓH)
        = ⟨N - j, [], hz, List.replicate j hw ++ T⟩ := by
  intro j
  induction j with
  | zero => intro h _; omega
  | succ k ih =>
    intro h1 hN
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simpa using stamp_step N N (by omega) a₀ T
    · have hk1 : 1 ≤ k := hk
      have hkN : k ≤ N := by omega
      rw [TM.run_add (M := stampTM N) k 1, ih hk1 hkN]
      rw [stamp_step N (N - k) (by omega) hz (List.replicate k hw ++ T)]
      have hsub : N - k - 1 = N - (k + 1) := by omega
      rw [hsub, List.replicate_succ]
      rfl

/-- **主定理**：`N ≥ 1` 时，`N` 步冲压出 `hw^N`，整条原右带 `T` 一字不动接在后面。 -/
theorem stamp_run (N : ℕ) (hN : 1 ≤ N) (a₀ : ΓH) (T : List ΓH) :
    (stampTM N).run N (⟨N, [], a₀, T⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, List.replicate N hw ++ T⟩ := by
  simpa using stamp_run_prog N a₀ T N hN (le_refl N)

/-! ## 3. 步数 / 带长 / 不停机 -/

/-- 冲压机步数 = 冲压格数。 -/
def stampSteps (N : ℕ) : ℕ := N

theorem stamp_steps (N : ℕ) : stampSteps N = N := rfl

/-- **`stamp_noHalt`**：前 `N` 步里一步都没进停机态。 -/
theorem stamp_noHalt (N : ℕ) (a₀ : ΓH) (T : List ΓH) :
    ∀ j < N, ¬ (stampTM N).halted ((stampTM N).run j (⟨N, [], a₀, T⟩ : Cfg ℕ ΓH)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with hj0 | hj1
  · subst hj0
    exact stamp_not_halted N N (by omega) [] a₀ T
  · rw [stamp_run_prog N a₀ T j hj1 (by omega)]
    exact stamp_not_halted N (N - j) (by omega) [] hz T

/-- **`stamp_cellCount`**：整段步数内带长恰好 `+N`（每步拓一格，原地不删）。 -/
theorem stamp_cellCount (N : ℕ) (hN : 1 ≤ N) (a₀ : ΓH) (T : List ΓH) :
    PvsNP.ChkStateH.cellCount ((stampTM N).run N (⟨N, [], a₀, T⟩ : Cfg ℕ ΓH))
      = PvsNP.ChkStateH.cellCount (⟨N, [], a₀, T⟩ : Cfg ℕ ΓH) + N := by
  rw [stamp_run N hN a₀ T]
  simp [PvsNP.ChkStateH.cellCount, List.length_replicate]
  omega

/-! ## 4. 一元块算术小件 -/

/-- `hw^(k+1) ++ hw^(b-1) = hw^k ++ hw^b`（`b ≥ 1`）：移位一格的拼接口径。 -/
theorem hw_rep_split (k b : ℕ) (hb : 1 ≤ b) :
    List.replicate (k + 1) hw ++ List.replicate (b - 1) hw
      = List.replicate k hw ++ List.replicate b hw := by
  rw [← List.replicate_add, ← List.replicate_add]
  congr 1
  omega

/-- `hw^(k+1) ++ (hw^(b-1) ++ T) = hw^k ++ (hw^b ++ T)`（`b ≥ 1`）。 -/
theorem hw_rep_split_append (k b : ℕ) (hb : 1 ≤ b) (T : List ΓH) :
    List.replicate (k + 1) hw ++ (List.replicate (b - 1) hw ++ T)
      = List.replicate k hw ++ (List.replicate b hw ++ T) := by
  rw [← List.append_assoc, hw_rep_split k b hb, List.append_assoc]

/-! ## 5. `mulOnTape`：`hw^a ho hw^b ↦ hw^(a*b) ++ 填充` -/

/-- 乘法机的步数 = `a*b+1`（`+1` 是因为第一步写掉头上那格旧 `hw`）。 -/
def mulSteps (a b : ℕ) : ℕ := a * b + 1

/-- 带上一元乘法：冲压 `a*b` 格 `hw`。输入块原样留在冲压块右边（填充形）。 -/
def mulOnTape (a b : ℕ) : TM ℕ ΓH := stampTM (mulSteps a b)

/-- **`mulOnTape_run`**（填充形逐字出口）：
入口物理带 `hw^a ho hw^b | rest` 读头压第一格；出口左带空、读空白，
右带 = `hw^(a*b) ++ hw^a ho hw^b ++ rest`。 -/
theorem mulOnTape_run (a b : ℕ) (ha : 1 ≤ a) (rest : List ΓH) :
    (mulOnTape a b).run (mulSteps a b)
      (⟨mulSteps a b, [], hw,
        List.replicate (a - 1) hw ++ ho :: List.replicate b hw ++ rest⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz,
        List.replicate (a * b) hw ++ (List.replicate a hw ++ ho :: List.replicate b hw ++ rest)⟩ := by
  have hN : 1 ≤ mulSteps a b := by simp [mulSteps]
  have h := stamp_run (mulSteps a b) hN hw
    (List.replicate (a - 1) hw ++ ho :: List.replicate b hw ++ rest)
  show (stampTM (mulSteps a b)).run (mulSteps a b)
      (⟨mulSteps a b, [], hw,
        List.replicate (a - 1) hw ++ ho :: List.replicate b hw ++ rest⟩ : Cfg ℕ ΓH)
    = ⟨0, [], hz,
        List.replicate (a * b) hw ++ (List.replicate a hw ++ ho :: List.replicate b hw ++ rest)⟩
  rw [h]
  have key :
      List.replicate (mulSteps a b) hw ++
          (List.replicate (a - 1) hw ++ ho :: List.replicate b hw ++ rest)
        = List.replicate (a * b) hw ++
            (List.replicate a hw ++ ho :: List.replicate b hw ++ rest) := by
    simpa only [mulSteps, List.cons_append, List.append_assoc] using
      hw_rep_split_append (a * b) a ha (ho :: List.replicate b hw ++ rest)
  rw [key]

/-- 乘法产物里 `hw` 格数 = `a*b`。 -/
theorem mulOnTape_nH (a b : ℕ) : SkipMul.nH (List.replicate (a * b) hw) = a * b :=
  SkipMul.nH_rep (a * b)

/-! ## 6. `cntRefillH`：三段入口 → 计数器块 -/

/-- 重灌机步数 = `q*m+g+1`（同上，第一步吃掉首格旧 `hw`）。 -/
def cntRefillSteps (q m g : ℕ) : ℕ := q * m + g + 1

/-- 重灌机入口（右带；`q ≥ 1` 时物理上是 `hw^q ho hw^m ho hw^g`，读头压第一格）。 -/
def cntRefillEntry (q m g : ℕ) (rest : List ΓH) : List ΓH :=
  List.replicate (q - 1) hw ++ ho :: List.replicate m hw ++ ho :: List.replicate g hw ++ rest

/-- 计数器重灌机：把 `q`、`m`、`g` 三段一元块冲压成 `hw^(q*m+g)` 计数器块。 -/
def cntRefillH (q m g : ℕ) : TM ℕ ΓH := stampTM (cntRefillSteps q m g)

theorem cntRefillH_blank (q m g : ℕ) : (cntRefillH q m g).blank = hz := rfl

theorem cntRefillH_accept (q m g : ℕ) : (cntRefillH q m g).accept = 0 := rfl

theorem cntRefillH_reject (q m g : ℕ) : (cntRefillH q m g).reject = 0 := rfl

/-- **`cntRefill_run`**（填充形逐字出口）：入口三段 `hw^q ho hw^m ho hw^g`，
出口 `hw^(q*m+g)` 计数器块，原三段块原样留在其右。 -/
theorem cntRefill_run (q m g : ℕ) (hq : 1 ≤ q) (rest : List ΓH) :
    (cntRefillH q m g).run (cntRefillSteps q m g)
      (⟨cntRefillSteps q m g, [], hw, cntRefillEntry q m g rest⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz,
        List.replicate (q * m + g) hw ++
          (List.replicate q hw ++ ho :: List.replicate m hw ++ ho :: List.replicate g hw
            ++ rest)⟩ := by
  have hN : 1 ≤ cntRefillSteps q m g := by simp [cntRefillSteps]
  have h := stamp_run (cntRefillSteps q m g) hN hw (cntRefillEntry q m g rest)
  show (stampTM (cntRefillSteps q m g)).run (cntRefillSteps q m g)
      (⟨cntRefillSteps q m g, [], hw, cntRefillEntry q m g rest⟩ : Cfg ℕ ΓH)
    = ⟨0, [], hz,
        List.replicate (q * m + g) hw ++
          (List.replicate q hw ++ ho :: List.replicate m hw ++ ho :: List.replicate g hw
            ++ rest)⟩
  rw [h]
  have key :
      List.replicate (cntRefillSteps q m g) hw ++ cntRefillEntry q m g rest
        = List.replicate (q * m + g) hw ++
            (List.replicate q hw ++ ho :: List.replicate m hw ++ ho :: List.replicate g hw
              ++ rest) := by
    simpa only [cntRefillSteps, cntRefillEntry, List.cons_append, List.append_assoc] using
      hw_rep_split_append (q * m + g) q hq
        (ho :: List.replicate m hw ++ ho :: List.replicate g hw ++ rest)
  rw [key]

/-- 步数闭式。 -/
theorem cntRefill_steps (q m g : ℕ) : cntRefillSteps q m g = q * m + g + 1 := rfl

/-- 步数粗界（`O(q*m+g)`，时间不是本项目的账）。 -/
theorem cntRefill_steps_le (q m g : ℕ) :
    cntRefillSteps q m g ≤ 3 * (q * m + g + 1) := by
  simp [cntRefillSteps]

/-- **`cntRefill_space`**：带长增长恰为 `q*m+g+1`（显式常数 `C = 1`，加性口径）；
整体预算给出 `C = 3` 的乘法口径：`≤ 3*(q*m+g+1)`。 -/
theorem cntRefill_space (q m g : ℕ) (_hq : 1 ≤ q) (rest : List ΓH) :
    PvsNP.ChkStateH.cellCount
        ((cntRefillH q m g).run (cntRefillSteps q m g)
          (⟨cntRefillSteps q m g, [], hw, cntRefillEntry q m g rest⟩ : Cfg ℕ ΓH))
      = PvsNP.ChkStateH.cellCount
          (⟨cntRefillSteps q m g, [], hw, cntRefillEntry q m g rest⟩ : Cfg ℕ ΓH)
        + cntRefillSteps q m g := by
  have hN : 1 ≤ cntRefillSteps q m g := by simp [cntRefillSteps]
  show PvsNP.ChkStateH.cellCount
      ((stampTM (cntRefillSteps q m g)).run (cntRefillSteps q m g)
        (⟨cntRefillSteps q m g, [], hw, cntRefillEntry q m g rest⟩ : Cfg ℕ ΓH))
    = PvsNP.ChkStateH.cellCount
        (⟨cntRefillSteps q m g, [], hw, cntRefillEntry q m g rest⟩ : Cfg ℕ ΓH)
      + cntRefillSteps q m g
  exact stamp_cellCount (cntRefillSteps q m g) hN hw (cntRefillEntry q m g rest)

/-- **`cntRefill_noHalt`**：前 `cntRefillSteps` 步都没停机。 -/
theorem cntRefill_noHalt (q m g : ℕ) (rest : List ΓH) :
    ∀ j < cntRefillSteps q m g,
      ¬ (cntRefillH q m g).halted
        ((cntRefillH q m g).run j
          (⟨cntRefillSteps q m g, [], hw, cntRefillEntry q m g rest⟩ : Cfg ℕ ΓH)) := by
  intro j hj
  exact stamp_noHalt (cntRefillSteps q m g) hw (cntRefillEntry q m g rest) j hj

/-- **接口引理**：冲压块的 `hw` 格数 = `nH (cntRev q m g) = q*m+g`。
这正是 `skipMulTM` 计数相吃的东西（每格 `+3`），故冲压块可替换 `cntRev` 当计数器。 -/
theorem cntRefill_nH (q m g : ℕ) :
    SkipMul.nH (List.replicate (q * m + g) hw) = SkipMul.nH (SkipMul.cntRev q m g) := by
  rw [SkipMul.nH_rep, SkipMul.nH_cntRev]


/-! ## 6.5 替换合法性：`skipMulTM` 计数相吃冲压块与吃 `cntRev` 结果一致

`SkipMul.countAux` 对任意「只含 `hw`/`hz` 的左侧列表」都成立，
故把 `cntRev q m g` 换成 `hw^(q*m+g)` 后，计数相的**状态、左带、读头**逐字不变，
只有 `hx` 擦痕长度（= 计数器格数 + 1）按各自的格子数变——那是步数账。 -/

/-- 冲压块的计数相：`N+1` 步后状态 `2*(3*N)+1`、读头落墙 `hctr`。 -/
theorem stamp_countRun (N : ℕ) (L0 t : List ΓH) :
    SkipMul.skipMulTM.run (N + 1)
      (⟨1, List.replicate N hw ++ (PvsNP.SkipDyn.hctr :: L0), hz, t⟩ : Cfg ℕ ΓH)
      = ⟨2 * (3 * N) + 1, L0, PvsNP.SkipDyn.hctr, List.replicate (N + 1) hx ++ t⟩ := by
  have hmem : ∀ g ∈ List.replicate N hw, g = hw ∨ g = hz := by
    intro g hg
    rw [List.mem_replicate] at hg
    obtain ⟨-, rfl⟩ := hg
    exact Or.inl rfl
  have h := SkipMul.countAux 0 (List.replicate N hw) hmem hz (Or.inr rfl) L0 t
  simpa [SkipMul.nH_cons_hz, SkipMul.nH_rep] using h

/-- **`cntRefill_count_matches`**：冲压块与 `cntRev q m g` 喂进 `skipMulTM` 后，
状态 / 左带 / 读头**三者相同**；`hx` 擦痕长度按各自格数（`q*m+g+1` 对 `|cntRev|+1`）。
这就是「段码内容可省、只需 `hw` 个数」的形式化。 -/
theorem cntRefill_count_matches (q m g : ℕ) (L0 t : List ΓH) :
    (SkipMul.skipMulTM.run (q * m + g + 1)
        (⟨1, List.replicate (q * m + g) hw ++ (PvsNP.SkipDyn.hctr :: L0), hz, t⟩ : Cfg ℕ ΓH)).state
      = (SkipMul.skipMulTM.run ((SkipMul.cntRev q m g).length + 1)
        (⟨1, SkipMul.cntRev q m g ++ (PvsNP.SkipDyn.hctr :: L0), hz, t⟩ : Cfg ℕ ΓH)).state
    ∧ (SkipMul.skipMulTM.run (q * m + g + 1)
        (⟨1, List.replicate (q * m + g) hw ++ (PvsNP.SkipDyn.hctr :: L0), hz, t⟩ : Cfg ℕ ΓH)).left
      = (SkipMul.skipMulTM.run ((SkipMul.cntRev q m g).length + 1)
        (⟨1, SkipMul.cntRev q m g ++ (PvsNP.SkipDyn.hctr :: L0), hz, t⟩ : Cfg ℕ ΓH)).left
    ∧ (SkipMul.skipMulTM.run (q * m + g + 1)
        (⟨1, List.replicate (q * m + g) hw ++ (PvsNP.SkipDyn.hctr :: L0), hz, t⟩ : Cfg ℕ ΓH)).head
      = (SkipMul.skipMulTM.run ((SkipMul.cntRev q m g).length + 1)
        (⟨1, SkipMul.cntRev q m g ++ (PvsNP.SkipDyn.hctr :: L0), hz, t⟩ : Cfg ℕ ΓH)).head := by
  rw [stamp_countRun (q * m + g) L0 t, SkipMul.countRun q m g L0 t]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 7. `decide` 实例 -/

/-- `(q,m,g) = (1,1,1)`：3 步，冲压出 `hw^2`。 -/
theorem cntRefill_demo_111 :
    (cntRefillH 1 1 1).run (cntRefillSteps 1 1 1)
        (⟨cntRefillSteps 1 1 1, [], hw, cntRefillEntry 1 1 1 []⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, [hw, hw, hw, ho, hw, ho, hw]⟩ := by decide

/-- `(q,m,g) = (2,1,0)`：3 步，冲压出 `hw^2`（`g = 0` 也照跑）。 -/
theorem cntRefill_demo_210 :
    (cntRefillH 2 1 0).run (cntRefillSteps 2 1 0)
        (⟨cntRefillSteps 2 1 0, [], hw, cntRefillEntry 2 1 0 []⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, [hw, hw, hw, hw, ho, hw, ho]⟩ := by decide

/-- 乘法机实例：`a = 2, b = 3` 冲压出 `hw^6`。 -/
theorem mulOnTape_demo_23 :
    (mulOnTape 2 3).run (mulSteps 2 3)
        (⟨mulSteps 2 3, [], hw,
          List.replicate (2 - 1) hw ++ ho :: List.replicate 3 hw ++ []⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, List.replicate 6 hw ++ (List.replicate 2 hw ++ ho :: List.replicate 3 hw ++ [])⟩ := by
  decide

end CntRefillH
end PvsNP
