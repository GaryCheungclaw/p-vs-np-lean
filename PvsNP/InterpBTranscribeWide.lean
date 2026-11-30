import PvsNP.InterpBTranscribeRun
import PvsNP.InterpBTranscribeFeasibility

/-!
# L212 · 宽状态转写机（方案 A）：状态 = `Q × Γ × 块内相位`

**不改任何已存在的 `.lean`。** 详见 `NOTES_L212_WIDESTATE.md`。

## 动机（L211，`689f057`）

L206/L202 的转写机把状态钉在 `Q k P ki ctrl`（`Fin (stateCount …)`，**与字母表无关**），
于是带不了符号 ⇒ 1→4 展开搬不动（`carrier_requires_card`：`|Γ| ≤ |Q|` 才能搬运）。
L211 判定：接口不钉死状态数（`escape_wide_state`/`pspace_state_free`），扩状态不破接口、不占带格。
本文件据此把状态换成 **`WState Q Γ`（携带一个符号 `a : Γ` + 块内相位 `ph`）**，
`blockSim` 的 `BState` 即此形。符号搬运从此可做。

## 分相

`wideTM base qacc qrej : TM (WState Q Γ) Γ`——字母表不换，只换状态：

1. **扫描相** `WPh.scan`：非空白 ⇒ 原样写回、右移；空白 ⇒ 转 `WPh.rw0`、原地。
2. **回扫起点** `WPh.rw0`：无条件左移。
3. **回扫相** `WPh.rw`：空白 ⇒ 转 `WPh.exp`、原地；否则左移。
4. **展开相** `WPh.exp`：占位（本文件只定义）。
5. **停机壳** `WPh.fin`：`accept` / `reject`。

## 本阶段（L212a）交什么

| 名字 | 内容 |
|---|---|
| `WPh` / `WState` | 宽状态：携带符号 + 相位 |
| `wideTM` | 宽状态转写机（四相 δ，符号写入不受状态数限制） |
| `wide_not_halted` | 非 `fin` 相位恒不停机 |
| `wide_init_cons` / `wide_init_nil` | `init` 逐字展开 |
| `wide_step_scan_*` / `wide_scan_run` | 扫描相单步 + `run` 闭式（状态不变） |
| `wide_step_rw0_*` / `wide_step_rw_*` / `wide_rewind_run` / `wide_rewind_run₀` | 回扫相 `run` 闭式 |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeWide

open PvsNP.TM

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## §1 宽状态与转写机 -/

/-- 块内相位。`fin` 只作停机壳，模拟中进入 `accept`/`reject` 即停。 -/
inductive WPh
  | scan | rw0 | rw | exp | fin
  deriving DecidableEq, Repr

/-- **宽状态**：`q` 基线状态、`a` 随身携带的符号（这个字段就是绕开 `|Γ| ≤ |Q|` 的关键）、
`ph` 块内相位。形同 `BlockSim.BState`。 -/
structure WState (Q Γ : Type) where
  q : Q
  a : Γ
  ph : WPh
  deriving DecidableEq

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- **宽状态转写机**：字母表仍是 `Γ`（`base` 的同款），状态换成 `WState Q Γ`。

δ 分相：扫描 / 回扫起点 / 回扫 / 展开（占位）/ 停机壳。
扫描、回扫两相写回的是**当前头格 `g`**（原样写回、保带不变），状态里的 `a` 保持不变
（`a` 只在展开相真正承担搬运）。 -/
def wideTM (base : TM Q Γ) (qacc qrej : Q) : TM (WState Q Γ) Γ where
  start := ⟨base.start, base.blank, WPh.scan⟩
  accept := ⟨qacc, base.blank, WPh.fin⟩
  reject := ⟨qrej, base.blank, WPh.fin⟩
  blank := base.blank
  inp := base.inp
  δ := fun st g =>
    match st.ph with
    | WPh.scan =>
        if g = base.blank then (⟨st.q, st.a, WPh.rw0⟩, g, Dir.stay)
        else (⟨st.q, st.a, WPh.scan⟩, g, Dir.right)
    | WPh.rw0 => (⟨st.q, st.a, WPh.rw⟩, g, Dir.left)
    | WPh.rw =>
        if g = base.blank then (⟨st.q, st.a, WPh.exp⟩, g, Dir.stay)
        else (⟨st.q, st.a, WPh.rw⟩, g, Dir.left)
    | WPh.exp => (⟨st.q, st.a, WPh.exp⟩, g, Dir.right)
    | WPh.fin => (st, g, Dir.stay)

/-- **非 `fin` 相位恒不停机**（`accept`/`reject` 都带 `WPh.fin`）。 -/
theorem wide_not_halted (base : TM Q Γ) (qacc qrej : Q) (q : Q) (a : Γ) (ph : WPh)
    (hph : ph ≠ WPh.fin) (L : List Γ) (g : Γ) (R : List Γ) :
    ¬ (wideTM base qacc qrej).halted ⟨⟨q, a, ph⟩, L, g, R⟩ := by
  rintro (h | h)
  · have h' : ph = WPh.fin := by
      have := congrArg WState.ph h; simpa [wideTM] using this
    exact hph h'
  · have h' : ph = WPh.fin := by
      have := congrArg WState.ph h; simpa [wideTM] using this
    exact hph h'

/-! ## §2 `init` 逐字展开 -/

theorem wide_init_cons (base : TM Q Γ) (qacc qrej : Q) (b : Bool) (bs : List Bool) :
    (wideTM base qacc qrej).init (b :: bs)
      = ⟨⟨base.start, base.blank, WPh.scan⟩, [], base.inp b, bs.map base.inp⟩ := by
  simp [TM.init, wideTM]

theorem wide_init_nil (base : TM Q Γ) (qacc qrej : Q) :
    (wideTM base qacc qrej).init []
      = ⟨⟨base.start, base.blank, WPh.scan⟩, [],
          base.blank, []⟩ := by
  simp [TM.init, wideTM]

/-- `run 1 = step`（定义级）。 -/
theorem wide_run_one (T : TM (WState Q Γ) Γ) (c : Cfg (WState Q Γ) Γ) :
    T.run 1 c = T.step c := rfl

/-! ## §3 扫描相：单步 + `run` 闭式（状态恒定不变） -/

variable {base : TM Q Γ} {qacc qrej : Q} {q : Q} {a0 : Γ}

/-- 扫描相单步（右带有格）：原样写回、右移，状态不变（`a` 字段保持 `a0`）。 -/
theorem wide_step_scan_cons (L : List Γ) (g b : Γ) (r : List Γ) (ha : g ≠ base.blank) :
    (wideTM base qacc qrej).step ⟨⟨q, a0, WPh.scan⟩, L, g, b :: r⟩
      = ⟨⟨q, a0, WPh.scan⟩, g :: L, b, r⟩ := by
  have hnh := wide_not_halted base qacc qrej q a0 WPh.scan (by simp) L g (b :: r)
  rw [TM.step, if_neg hnh]
  have hδ : (wideTM base qacc qrej).δ ⟨q, a0, WPh.scan⟩ g
      = (⟨q, a0, WPh.scan⟩, g, Dir.right) := by
    simp [wideTM, ha]
  rw [hδ]; rfl

/-- 扫描相单步（右带空）：右移后头落空白。 -/
theorem wide_step_scan_nil (L : List Γ) (g : Γ) (ha : g ≠ base.blank) :
    (wideTM base qacc qrej).step ⟨⟨q, a0, WPh.scan⟩, L, g, []⟩
      = ⟨⟨q, a0, WPh.scan⟩, g :: L, base.blank, []⟩ := by
  have hnh := wide_not_halted base qacc qrej q a0 WPh.scan (by simp) L g []
  rw [TM.step, if_neg hnh]
  have hδ : (wideTM base qacc qrej).δ ⟨q, a0, WPh.scan⟩ g
      = (⟨q, a0, WPh.scan⟩, g, Dir.right) := by
    simp [wideTM, ha]
  rw [hδ]; rfl

/-- 扫描相终点单步：站在空白上 ⇒ 转回扫起点 `rw0`、原地。 -/
theorem wide_step_scan_blank (L : List Γ) (r : List Γ) :
    (wideTM base qacc qrej).step ⟨⟨q, a0, WPh.scan⟩, L, base.blank, r⟩
      = ⟨⟨q, a0, WPh.rw0⟩, L, base.blank, r⟩ := by
  have hnh := wide_not_halted base qacc qrej q a0 WPh.scan (by simp) L base.blank r
  rw [TM.step, if_neg hnh]
  have hδ : (wideTM base qacc qrej).δ ⟨q, a0, WPh.scan⟩ base.blank
      = (⟨q, a0, WPh.rw0⟩, base.blank, Dir.stay) := by
    simp [wideTM]
  rw [hδ]; rfl

/-- **扫描相 `run` 等式**：`|R|+1` 步把右带整段扛到左栈、头落空白，状态不变。 -/
theorem wide_scan_run (L : List Γ) (g : Γ) (R : List Γ)
    (hw : ∀ x ∈ g :: R, x ≠ base.blank) :
    (wideTM base qacc qrej).run (R.length + 1) ⟨⟨q, a0, WPh.scan⟩, L, g, R⟩
      = ⟨⟨q, a0, WPh.scan⟩, (g :: R).reverse ++ L, base.blank, []⟩ := by
  induction R generalizing L g with
  | nil =>
      rw [show ([] : List Γ).length + 1 = 1 from rfl]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [wide_step_scan_nil (base := base) (qacc := qacc) (qrej := qrej)
            (q := q) (a0 := a0) L g (hw g (by simp))]
      rfl
  | cons b r ih =>
      rw [show (b :: r).length + 1 = (r.length + 1) + 1 from rfl, TM.run]
      rw [wide_step_scan_cons (base := base) (qacc := qacc) (qrej := qrej)
            (q := q) (a0 := a0) L g b r (hw g (by simp))]
      rw [ih (L := g :: L) (g := b) (fun x hx => hw x (List.mem_cons_of_mem g hx))]
      simp

/-! ## §4 回扫相：单步 + `run` 闭式

从 `⟨rw0, R, blank, []⟩` 起左移跨过符号区，到位置 0 的空白上停（转 `exp`）。
步数 `|R| + 2`，结果左栈空、右带 = 符号正序 ++ 空白。 -/

section Rewind

variable {base : TM Q Γ} {qacc qrej : Q} {q : Q} {a0 : Γ}

/-- 回扫起点单步（左栈空）：左移一格（头落位置 0 的空白，旧头进右带）。 -/
theorem wide_step_rw0_nil (g : Γ) (r : List Γ) :
    (wideTM base qacc qrej).step ⟨⟨q, a0, WPh.rw0⟩, [], g, r⟩
      = ⟨⟨q, a0, WPh.rw⟩, [], base.blank, g :: r⟩ := by
  have hnh := wide_not_halted base qacc qrej q a0 WPh.rw0 (by simp) [] g r
  rw [TM.step, if_neg hnh]
  have hδ : (wideTM base qacc qrej).δ ⟨q, a0, WPh.rw0⟩ g
      = (⟨q, a0, WPh.rw⟩, g, Dir.left) := by
    simp [wideTM]
  rw [hδ]; rfl

/-- 回扫起点单步（左栈非空）：左移一格。 -/
theorem wide_step_rw0_cons (l : Γ) (L' : List Γ) (g : Γ) (r : List Γ) :
    (wideTM base qacc qrej).step ⟨⟨q, a0, WPh.rw0⟩, l :: L', g, r⟩
      = ⟨⟨q, a0, WPh.rw⟩, L', l, g :: r⟩ := by
  have hnh := wide_not_halted base qacc qrej q a0 WPh.rw0 (by simp) (l :: L') g r
  rw [TM.step, if_neg hnh]
  have hδ : (wideTM base qacc qrej).δ ⟨q, a0, WPh.rw0⟩ g
      = (⟨q, a0, WPh.rw⟩, g, Dir.left) := by
    simp [wideTM]
  rw [hδ]; rfl

/-- 回扫相单步（非空白格、左栈空）：左移一格。 -/
theorem wide_step_rw_nil (g : Γ) (r : List Γ) (hg : g ≠ base.blank) :
    (wideTM base qacc qrej).step ⟨⟨q, a0, WPh.rw⟩, [], g, r⟩
      = ⟨⟨q, a0, WPh.rw⟩, [], base.blank, g :: r⟩ := by
  have hnh := wide_not_halted base qacc qrej q a0 WPh.rw (by simp) [] g r
  rw [TM.step, if_neg hnh]
  have hδ : (wideTM base qacc qrej).δ ⟨q, a0, WPh.rw⟩ g
      = (⟨q, a0, WPh.rw⟩, g, Dir.left) := by
    simp [wideTM, hg]
  rw [hδ]; rfl

/-- 回扫相单步（非空白格、左栈非空）：左移一格。 -/
theorem wide_step_rw_cons (l : Γ) (L' : List Γ) (g : Γ) (r : List Γ) (hg : g ≠ base.blank) :
    (wideTM base qacc qrej).step ⟨⟨q, a0, WPh.rw⟩, l :: L', g, r⟩
      = ⟨⟨q, a0, WPh.rw⟩, L', l, g :: r⟩ := by
  have hnh := wide_not_halted base qacc qrej q a0 WPh.rw (by simp) (l :: L') g r
  rw [TM.step, if_neg hnh]
  have hδ : (wideTM base qacc qrej).δ ⟨q, a0, WPh.rw⟩ g
      = (⟨q, a0, WPh.rw⟩, g, Dir.left) := by
    simp [wideTM, hg]
  rw [hδ]; rfl

/-- 回扫相停在空白格：转 `exp`、原地。 -/
theorem wide_step_rw_stop (L : List Γ) (r : List Γ) :
    (wideTM base qacc qrej).step ⟨⟨q, a0, WPh.rw⟩, L, base.blank, r⟩
      = ⟨⟨q, a0, WPh.exp⟩, L, base.blank, r⟩ := by
  have hnh := wide_not_halted base qacc qrej q a0 WPh.rw (by simp) L base.blank r
  rw [TM.step, if_neg hnh]
  have hδ : (wideTM base qacc qrej).δ ⟨q, a0, WPh.rw⟩ base.blank
      = (⟨q, a0, WPh.exp⟩, base.blank, Dir.stay) := by
    simp [wideTM]
  rw [hδ]; rfl

/-- **回扫相 `run` 闭式**：从 `⟨rw, L, g, r⟩`（`L`/`g` 逐格非空白）走 `|L|+2` 步，
到 `⟨exp, [], blank, L.reverse ++ g :: r⟩`。 -/
theorem wide_rewind_run (L : List Γ) (g : Γ) (r : List Γ)
    (hL : ∀ x ∈ L, x ≠ base.blank) (hg : g ≠ base.blank) :
    (wideTM base qacc qrej).run (L.length + 2) ⟨⟨q, a0, WPh.rw⟩, L, g, r⟩
      = ⟨⟨q, a0, WPh.exp⟩, [], base.blank, L.reverse ++ g :: r⟩ := by
  induction L generalizing g r with
  | nil =>
      rw [show ([] : List Γ).length + 2 = 1 + 1 from rfl, TM.run]
      rw [wide_step_rw_nil (base := base) (qacc := qacc) (qrej := qrej)
            (q := q) (a0 := a0) g r hg]
      rw [wide_run_one, wide_step_rw_stop (base := base) (qacc := qacc) (qrej := qrej)
            (q := q) (a0 := a0) [] (g :: r)]
      rfl
  | cons l ls ih =>
      rw [show (l :: ls).length + 2 = (ls.length + 2) + 1 from by rw [List.length_cons], TM.run]
      rw [wide_step_rw_cons (base := base) (qacc := qacc) (qrej := qrej)
            (q := q) (a0 := a0) l ls g r hg]
      rw [ih (g := l) (r := g :: r)
            (fun x hx => hL x (List.mem_cons_of_mem l hx))
            (hL l (by simp))]
      simp [List.reverse_cons, List.append_assoc]

/-- **回扫起点 `run` 闭式**：从 `⟨rw0, R, blank, []⟩` 走 `|R|+2` 步到
`⟨exp, [], blank, R.reverse ++ [blank]⟩`。 -/
theorem wide_rewind_run₀ (R : List Γ) (hR : ∀ x ∈ R, x ≠ base.blank) :
    (wideTM base qacc qrej).run (R.length + 2) ⟨⟨q, a0, WPh.rw0⟩, R, base.blank, []⟩
      = ⟨⟨q, a0, WPh.exp⟩, [], base.blank, R.reverse ++ [base.blank]⟩ := by
  cases R with
  | nil =>
      rw [show ([] : List Γ).length + 2 = 1 + 1 from rfl, TM.run]
      rw [wide_step_rw0_nil (base := base) (qacc := qacc) (qrej := qrej)
            (q := q) (a0 := a0) base.blank []]
      rw [wide_run_one, wide_step_rw_stop (base := base) (qacc := qacc) (qrej := qrej)
            (q := q) (a0 := a0) [] [base.blank]]
      rfl
  | cons g R' =>
      rw [show (g :: R').length + 2 = (R'.length + 2) + 1 from by rw [List.length_cons], TM.run]
      rw [wide_step_rw0_cons (base := base) (qacc := qacc) (qrej := qrej)
            (q := q) (a0 := a0) g R' base.blank []]
      rw [wide_rewind_run (base := base) (qacc := qacc) (qrej := qrej)
            (q := q) (a0 := a0) R' g [base.blank]
            (fun x hx => hR x (List.mem_cons_of_mem g hx))
            (hR g (by simp))]
      simp [List.reverse_cons, List.append_assoc]

end Rewind

/-! ## §5 判据 -/

#print axioms PvsNP.InterpBTranscribeWide.wide_not_halted
#print axioms PvsNP.InterpBTranscribeWide.wide_scan_run
#print axioms PvsNP.InterpBTranscribeWide.wide_rewind_run
#print axioms PvsNP.InterpBTranscribeWide.wide_rewind_run₀

end InterpBTranscribeWide
end PvsNP
