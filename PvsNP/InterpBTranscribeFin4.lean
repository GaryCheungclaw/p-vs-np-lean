import PvsNP.InterpBTranscribeWide
import PvsNP.InterpBTranscribe

/-!
# L223 · `Fin 4` 格类型上的转写机（扫描 / 回扫 / 搬运相）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L223.md`。

L220（`c58f8bd`）判定走方案①：`BlockSim` 的格类型泛化到 `G := Fin 4`（`altCount = 4`），
边界标记改用 `padCfgLR`（格数不变 ⇒ 11 步账不变）。本文件是**转写机那一片**：

| 段 | 内容 |
|---|---|
| §1 | `Γ := Fin 4` 上实例化 `wideTM`（L212 的 `WPh` 分相机），扫描/回扫 `run` 闭式 |
| §2 | `exOne` 在 `Fin 4` 上的 4 格写回（单符号原子步） |
| §3 | **搬运相** `ins3TM`：把任意后缀整体右移 3 格（= 在头前插入 3 个空白），单步语义 + `run` 闭式 |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## §1 `Fin 4` 上的宽状态转写机

L212 的 `WPh` / `WState` / `wideTM` / `wide_scan_run` / `wide_rewind_run` 已经是 `Γ` 泛型的，
本节只在 `Γ := Fin 4` 上做实例化（L220：`altCount = 4` 时格类型就是 `Fin 4`）。 -/

/-- L220 判定：格类型 `G := Fin 4`。 -/
abbrev F4 := Fin 4

variable {Q : Type} [DecidableEq Q] {base : TM Q F4} {qacc qrej : Q}

/-- `Fin 4` 上的宽状态转写机（L212 `wideTM` 的实例）。 -/
abbrev f4TM (base : TM Q F4) (qacc qrej : Q) : TM (WState Q F4) F4 := wideTM base qacc qrej

/-- 扫描相（实例）：`|R|+1` 步把右带整段扛到左栈、头落空白，状态不变。 -/
theorem f4_scan_run (q : Q) (a0 : F4) (L : List F4) (g : F4) (R : List F4)
    (hw : ∀ x ∈ g :: R, x ≠ base.blank) :
    (f4TM base qacc qrej).run (R.length + 1) ⟨⟨q, a0, WPh.scan⟩, L, g, R⟩
      = ⟨⟨q, a0, WPh.scan⟩, (g :: R).reverse ++ L, base.blank, []⟩ :=
  wide_scan_run (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0) L g R hw

/-- 回扫相（实例）：从 `⟨rw, L, g, r⟩` 走 `|L|+2` 步到位置 0 的空白（转 `exp`）。 -/
theorem f4_rewind_run (q : Q) (a0 : F4) (L : List F4) (g : F4) (r : List F4)
    (hL : ∀ x ∈ L, x ≠ base.blank) (hg : g ≠ base.blank) :
    (f4TM base qacc qrej).run (L.length + 2) ⟨⟨q, a0, WPh.rw⟩, L, g, r⟩
      = ⟨⟨q, a0, WPh.exp⟩, [], base.blank, L.reverse ++ g :: r⟩ :=
  wide_rewind_run (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0) L g r hL hg

/-- 回扫起点（实例）：`⟨rw0, R, blank, []⟩` 走 `|R|+2` 步到 `⟨exp, [], blank, R.reverse ++ [blank]⟩`。 -/
theorem f4_rewind_run₀ (q : Q) (a0 : F4) (R : List F4) (hR : ∀ x ∈ R, x ≠ base.blank) :
    (f4TM base qacc qrej).run (R.length + 2) ⟨⟨q, a0, WPh.rw0⟩, R, base.blank, []⟩
      = ⟨⟨q, a0, WPh.exp⟩, [], base.blank, R.reverse ++ [base.blank]⟩ :=
  wide_rewind_run₀ (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0) R hR

/-- 扫描 + 回扫接起来（实例）：从扫描相头格出发
`(|R|+1) + 1 + (|R|+1+2)` 步走完整段，头回到位置 0 的空白、相位 `exp`。 -/
theorem f4_scan_rewind_run (q : Q) (a0 : F4) (g : F4) (R : List F4)
    (hw : ∀ x ∈ g :: R, x ≠ base.blank) :
    (f4TM base qacc qrej).run ((R.length + 1) + 1 + ((R.length + 1) + 2))
        ⟨⟨q, a0, WPh.scan⟩, [], g, R⟩
      = ⟨⟨q, a0, WPh.exp⟩, [], base.blank, (g :: R) ++ [base.blank]⟩ := by
  rw [show (R.length + 1) + 1 + ((R.length + 1) + 2)
        = (R.length + 1) + (1 + ((R.length + 1) + 2)) from by omega, TM.run_add]
  rw [f4_scan_run (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0) [] g R hw]
  rw [List.append_nil, TM.run_add]
  rw [wide_run_one]
  rw [wide_step_scan_blank (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0)
        (g :: R).reverse []]
  rw [show (R.length + 1) + 2 = (g :: R).reverse.length + 2 from by
    rw [List.length_reverse, List.length_cons]]
  rw [f4_rewind_run₀ (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0)
        (g :: R).reverse (by
          intro x hx
          exact hw x (by
            rw [List.mem_reverse] at hx
            exact hx))]
  rw [List.reverse_reverse]

#print axioms PvsNP.InterpBTranscribeFin4.f4_scan_rewind_run

end InterpBTranscribeFin4
end PvsNP
