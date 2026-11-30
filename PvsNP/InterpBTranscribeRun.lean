import PvsNP.InterpBTranscribe

/-!
# L202 · 4.5′ 转写相机（`transcribeTM`）：同机加「扫描 → 回扫 → 展开 → 收尾」相

**不改任何已存在的 `.lean`。** 详见 `NOTES_L202_TRANSLAYER.md`。

## 本文件交什么

`NOTES_L200_TRANSCRIBE.md` §3 的施工图要求：在 L192 `initPhaseTM` **同一台机**（同状态空间
`Q k P ki ctrl`、同字母表 `G m B`）上加三相。本文件给出这台机的**完整定义** `transcribeTM`，
并把**前三段**（扫描 → 回扫到符号层起点）的 `run` 等式**真证**（逐字等式，步数闭式）。

| 名字 | 内容 |
|---|---|
| `transcribeTM` | 转写相机：`start = scanState p M`，δ 分四段：扫描 / 回扫 / 展开 / 收尾 |
| `tr_step_scan_cons` / `tr_step_scan_nil` | 扫描相单步（右移、原样写回） |
| `tr_scan_run` | 扫描相 `run` 闭式：`\|R\|+1` 步把右带整段扛到左栈，头落空白 |
| `tr_step_rw0` / `tr_step_rw` / `tr_step_rw_stop` | 回扫相三步（无条件左移 / 符号格左移 / 空白格停） |
| `tr_rewind_run` | 回扫相 `run` 闭式：`\|L\|+2` 步从 `⟨qrw0, R, blank, []⟩` 到 `⟨qex, [], blank, R.reverse++[blank]⟩` |
| `tr_phase1_cons` | **主等式（非空输入）**：`2\|x\|+3` 步从 `init x` 到「回扫完成」配置 |
| `tr_phase1_nil` | 空输入同款（3 步） |
| `tr_phase1_noHalt_*` | 上述步数内不停机（相态 ∉ `{qacc, qrej}`） |

展开相（`qex`）与收尾相在 `transcribeTM` 的 δ 里**留了位置**（`qex ⇒ 右移`占位），
其运行等式本文件**不声称**（见 NOTES 的施工计划）。
-/

namespace PvsNP
namespace InterpBTranscribeRun

open PvsNP.InterpBSeg2
open PvsNP.InterpBMachineInit

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k m P ki ctrl B : ℕ}

/-! ## §1 转写相机：一台机、四段 δ

状态参数（都在同一状态空间 `Q k P ki ctrl` 里）：

* `scanState p M`：扫描相（与 L192 同款，右移把输入扛到左栈）；
* `qrw0`：回扫起点（无条件左移一格，离开带尾空白）；
* `qrw`：回扫相（符号格左移、空白格停 ⇒ 转 `qex`）；
* `qex`：展开相（占位：本文件只定义，不声称其运行等式）；
* `qacc` / `qrej`：停机态（外部指定，证明里只要求各相态与它们不撞）。 -/

/-- **转写相机**。四段 δ：

1. `scanState p M`：非空白 ⇒ 原样写回、右移；空白 ⇒ 转 `qrw0`（写回、原地）；
2. `qrw0` ⇒ 无条件左移（离开带尾空白），转 `qrw`；
3. `qrw`：空白 ⇒ 停（转 `qex`、原地）；否则左移；
4. `qex`：展开相占位（右移；本文件不声称其语义）。

其余状态：原地不动（`(q, g, stay)`）。 -/
def transcribeTM (p : Fin P) (M : OTM (Fin k) (Fin m)) (sep cnt : Fin B)
    (qrw0 qrw qex qacc qrej : Q k P ki ctrl) : TM (Q k P ki ctrl) (G m B) where
  start := scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M
  accept := qacc
  reject := qrej
  blank := symEmbed (m := m) (B := B) M.toTM.blank
  inp := fun b => symEmbed (m := m) (B := B) (M.toTM.inp b)
  δ := fun q g =>
    if q = scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M then
      (if g = blankSym (B := B) M then (qrw0, g, Dir.stay) else (q, g, Dir.right))
    else if q = qrw0 then (qrw, g, Dir.left)
    else if q = qrw then
      (if g = blankSym (B := B) M then (qex, g, Dir.stay) else (qrw, g, Dir.left))
    else if q = qex then (qex, g, Dir.right)
    else (q, g, Dir.stay)

/-- `transcribeTM` 的 `init` 在非空输入上逐字展开（与 `initPhaseTM` 同款）。 -/
theorem tr_init_cons {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B}
    (qrw0 qrw qex qacc qrej : Q k P ki ctrl) (b : Bool) (bs : List Bool) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).init (b :: bs)
      = ⟨scanState (p := p) M, [], symEmbed (m := m) (B := B) (M.toTM.inp b),
          encCells (m := m) (B := B) (bs.map M.toTM.inp)⟩ := by
  simp [TM.init, transcribeTM, encCells, List.map_map]

/-! ## §2 扫描相：单步 + `run` 闭式（与 L192 `scan_run` 同构） -/

section Scan

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B}
variable {qrw0 qrw qex qacc qrej : Q k P ki ctrl}

/-- `run 1 = step`（定义级）。 -/
theorem tr_run_one (T : TM (Q k P ki ctrl) (G m B))
    (c : Cfg (Q k P ki ctrl) (G m B)) : T.run 1 c = T.step c := rfl

/-- 扫描相单步（右带有格）：状态不变、原样写回、右移。 -/
theorem tr_step_scan_cons
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qacc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qrej)
    (L : List (G m B)) (a b : G m B) (r : List (G m B))
    (ha : a ≠ blankSym (B := B) M) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).step
        ⟨scanState (p := p) M, L, a, b :: r⟩
      = ⟨scanState (p := p) M, a :: L, b, r⟩ := by
  have hnh : ¬ (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).halted
      ⟨scanState (p := p) M, L, a, b :: r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).δ
      (scanState (p := p) M) a = (scanState (p := p) M, a, Dir.right) := by
    simp [transcribeTM, ha]
  rw [hδ]
  rfl

/-- 扫描相单步（右带空）：右移后头落空白。 -/
theorem tr_step_scan_nil
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qacc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qrej)
    (L : List (G m B)) (a : G m B) (ha : a ≠ blankSym (B := B) M) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).step
        ⟨scanState (p := p) M, L, a, []⟩
      = ⟨scanState (p := p) M, a :: L, blankSym (B := B) M, []⟩ := by
  have hnh : ¬ (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).halted
      ⟨scanState (p := p) M, L, a, []⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).δ
      (scanState (p := p) M) a = (scanState (p := p) M, a, Dir.right) := by
    simp [transcribeTM, ha]
  rw [hδ]
  rfl

/-- 扫描相终点单步：站在带尾空白上 ⇒ 转回扫起点 `qrw0`、原地。 -/
theorem tr_step_scan_blank
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qacc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qrej)
    (L : List (G m B)) (r : List (G m B)) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).step
        ⟨scanState (p := p) M, L, blankSym (B := B) M, r⟩
      = ⟨qrw0, L, blankSym (B := B) M, r⟩ := by
  have hnh : ¬ (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).halted
      ⟨scanState (p := p) M, L, blankSym (B := B) M, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).δ
      (scanState (p := p) M) (blankSym (B := B) M)
      = (qrw0, blankSym (B := B) M, Dir.stay) := by
    simp [transcribeTM]
  rw [hδ]
  rfl

/-- **扫描相 `run` 等式**：`|R|+1` 步把右带整段扛到左栈、头落空白。 -/
theorem tr_scan_run
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qacc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qrej)
    (L : List (G m B)) (a : G m B) (R : List (G m B))
    (hw : ∀ g ∈ a :: R, g ≠ blankSym (B := B) M) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).run (R.length + 1)
        ⟨scanState (p := p) M, L, a, R⟩
      = ⟨scanState (p := p) M, (a :: R).reverse ++ L, blankSym (B := B) M, []⟩ := by
  induction R generalizing L a with
  | nil =>
      rw [show ([] : List (G m B)).length + 1 = 1 from rfl]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [tr_step_scan_nil hA hR L a (hw a (by simp))]
      rfl
  | cons b r ih =>
      rw [show (b :: r).length + 1 = (r.length + 1) + 1 from rfl, TM.run]
      rw [tr_step_scan_cons hA hR L a b r (hw a (by simp))]
      rw [ih (L := a :: L) (a := b)
            (fun g hg => hw g (List.mem_cons_of_mem a hg))]
      simp

end Scan

/-! ## §3 回扫相：单步 + `run` 闭式

从 `⟨qrw0, R, blank, []⟩` 起（`R` 是符号编码的反读、逐格非空白），左移跨过符号区，
到位置 0 的空白上停（转 `qex`）。步数 `|R| + 2`，结果左栈空、右带 = 符号正序 ++ 空白。 -/

section Rewind

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B}
variable {qrw0 qrw qex qacc qrej : Q k P ki ctrl}

/-- 回扫起点单步（左栈空）：左移一格（头落位置 0 的空白，旧头进右带）。 -/
theorem tr_step_rw0_nil
    (h0 : qrw0 ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hA : qrw0 ≠ qacc) (hR : qrw0 ≠ qrej)
    (a : G m B) (r : List (G m B)) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).step ⟨qrw0, [], a, r⟩
      = ⟨qrw, [], blankSym (B := B) M, a :: r⟩ := by
  have hnh : ¬ (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).halted
      ⟨qrw0, [], a, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).δ qrw0 a
      = (qrw, a, Dir.left) := by
    simp [transcribeTM, h0]
  rw [hδ]
  rfl

/-- 回扫起点单步（左栈非空）：左移一格。 -/
theorem tr_step_rw0_cons
    (h0 : qrw0 ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hA : qrw0 ≠ qacc) (hR : qrw0 ≠ qrej)
    (l : G m B) (L' : List (G m B)) (a : G m B) (r : List (G m B)) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).step ⟨qrw0, l :: L', a, r⟩
      = ⟨qrw, L', l, a :: r⟩ := by
  have hnh : ¬ (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).halted
      ⟨qrw0, l :: L', a, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).δ qrw0 a
      = (qrw, a, Dir.left) := by
    simp [transcribeTM, h0]
  rw [hδ]
  rfl

/-- 回扫相单步（非空白格、左栈空）：左移一格。 -/
theorem tr_step_rw_nil
    (h0 : qrw ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (h1 : qrw ≠ qrw0)
    (hA : qrw ≠ qacc) (hR : qrw ≠ qrej)
    (a : G m B) (r : List (G m B)) (ha : a ≠ blankSym (B := B) M) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).step ⟨qrw, [], a, r⟩
      = ⟨qrw, [], blankSym (B := B) M, a :: r⟩ := by
  have hnh : ¬ (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).halted
      ⟨qrw, [], a, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).δ qrw a
      = (qrw, a, Dir.left) := by
    simp [transcribeTM, h0, h1, ha]
  rw [hδ]
  rfl

/-- 回扫相单步（非空白格、左栈非空）：左移一格。 -/
theorem tr_step_rw_cons
    (h0 : qrw ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (h1 : qrw ≠ qrw0)
    (hA : qrw ≠ qacc) (hR : qrw ≠ qrej)
    (l : G m B) (L' : List (G m B)) (a : G m B) (r : List (G m B))
    (ha : a ≠ blankSym (B := B) M) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).step ⟨qrw, l :: L', a, r⟩
      = ⟨qrw, L', l, a :: r⟩ := by
  have hnh : ¬ (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).halted
      ⟨qrw, l :: L', a, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).δ qrw a
      = (qrw, a, Dir.left) := by
    simp [transcribeTM, h0, h1, ha]
  rw [hδ]
  rfl

/-- 回扫相停在空白格：转 `qex`、原地。 -/
theorem tr_step_rw_stop
    (h0 : qrw ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (h1 : qrw ≠ qrw0)
    (hA : qrw ≠ qacc) (hR : qrw ≠ qrej)
    (L : List (G m B)) (r : List (G m B)) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).step
        ⟨qrw, L, blankSym (B := B) M, r⟩
      = ⟨qex, L, blankSym (B := B) M, r⟩ := by
  have hnh : ¬ (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).halted
      ⟨qrw, L, blankSym (B := B) M, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).δ
      qrw (blankSym (B := B) M) = (qex, blankSym (B := B) M, Dir.stay) := by
    simp [transcribeTM, h0, h1]
  rw [hδ]
  rfl

/-- **回扫相 `run` 闭式**：从 `⟨qrw, L, a, r⟩`（`a` 与 `L` 逐格非空白）走 `|L|+2` 步，
到 `⟨qex, [], blank, L.reverse ++ a :: r⟩`。（左移跨完 `L`，最后一步落在位置 0 空白上停。） -/
theorem tr_rewind_run
    (h0 : qrw ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (h1 : qrw ≠ qrw0)
    (hA : qrw ≠ qacc) (hR : qrw ≠ qrej)
    (L : List (G m B)) (a : G m B) (r : List (G m B))
    (hL : ∀ g ∈ L, g ≠ blankSym (B := B) M) (ha : a ≠ blankSym (B := B) M) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).run (L.length + 2)
        ⟨qrw, L, a, r⟩
      = ⟨qex, [], blankSym (B := B) M, L.reverse ++ a :: r⟩ := by
  induction L generalizing a r with
  | nil =>
      rw [show ([] : List (G m B)).length + 2 = 1 + 1 from rfl, TM.run]
      rw [tr_step_rw_nil h0 h1 hA hR a r ha]
      rw [tr_run_one, tr_step_rw_stop h0 h1 hA hR [] (a :: r)]
      rfl
  | cons l ls ih =>
      rw [show (l :: ls).length + 2 = (ls.length + 2) + 1 from by rw [List.length_cons], TM.run]
      rw [tr_step_rw_cons h0 h1 hA hR l ls a r ha]
      rw [ih (a := l) (r := a :: r)
            (fun g hg => hL g (List.mem_cons_of_mem l hg))
            (hL l (by simp))]
      simp [List.reverse_cons, List.append_assoc]

/-- **回扫起点 `run` 闭式**：从 `⟨qrw0, R, blank, []⟩` 走 `|R|+2` 步到
`⟨qex, [], blank, R.reverse ++ [blank]⟩`。 -/
theorem tr_rewind_run₀
    (h0 : qrw0 ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hA : qrw0 ≠ qacc) (hR : qrw0 ≠ qrej)
    (h1 : qrw ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (h2 : qrw ≠ qrw0) (hA2 : qrw ≠ qacc) (hR2 : qrw ≠ qrej)
    (R : List (G m B)) (hRw : ∀ g ∈ R, g ≠ blankSym (B := B) M) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).run (R.length + 2)
        ⟨qrw0, R, blankSym (B := B) M, []⟩
      = ⟨qex, [], blankSym (B := B) M, R.reverse ++ [blankSym (B := B) M]⟩ := by
  cases R with
  | nil =>
      rw [show ([] : List (G m B)).length + 2 = 1 + 1 from rfl, TM.run]
      rw [tr_step_rw0_nil h0 hA hR (blankSym (B := B) M) []]
      rw [tr_run_one, tr_step_rw_stop h1 h2 hA2 hR2 [] [(blankSym (B := B) M)]]
      rfl
  | cons a R' =>
      rw [show (a :: R').length + 2 = (R'.length + 2) + 1 from by rw [List.length_cons], TM.run]
      rw [tr_step_rw0_cons h0 hA hR a R' (blankSym (B := B) M) []]
      rw [tr_rewind_run h1 h2 hA2 hR2 R' a [blankSym (B := B) M]
            (fun g hg => hRw g (List.mem_cons_of_mem a hg))
            (hRw a (by simp))]
      simp [List.reverse_cons, List.append_assoc]

end Rewind

/-! ## §4 主等式：`init x` →「回扫完成」（步数闭式 `2|x|+3` / 空输入 3） -/

section Main

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B}
variable {qrw0 qrw qex qacc qrej : Q k P ki ctrl}

/-- 输入片段编码里没有空白格（`hinp` 的直接推论）。 -/
theorem tr_encCells_ne_blank (hinp : ∀ b, M.toTM.inp b ≠ M.toTM.blank) (t : List Bool) :
    ∀ g ∈ encCells (m := m) (B := B) (t.map M.toTM.inp), g ≠ blankSym (B := B) M := by
  intro g hg
  simp only [encCells, List.mem_map] at hg
  obtain ⟨a, ha, rfl⟩ := hg
  obtain ⟨b, -, hb⟩ := ha
  intro hEq
  exact hinp b (by rw [hb]; exact symEmbed_injective (B := B) hEq)

/-- **主等式（非空输入）**：`2|x|+3` 步后到达「回扫完成」配置：
状态 `qex`、左栈空、头在位置 0 的空白、右带 = 符号正序 ++ 空白。 -/
theorem tr_phase1_cons
    (hS1 : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qacc)
    (hS2 : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qrej)
    (h0 : qrw0 ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hA0 : qrw0 ≠ qacc) (hR0 : qrw0 ≠ qrej)
    (h1 : qrw ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (h2 : qrw ≠ qrw0) (hA1 : qrw ≠ qacc) (hR1 : qrw ≠ qrej)
    (hinp : ∀ b, M.toTM.inp b ≠ M.toTM.blank) (b : Bool) (bs : List Bool) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).run
        (2 * (b :: bs).length + 3)
        ((transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).init (b :: bs))
      = ⟨qex, [], blankSym (B := B) M,
          encCells (m := m) (B := B) ((b :: bs).map M.toTM.inp)
            ++ [blankSym (B := B) M]⟩ := by
  rw [tr_init_cons (B := B) (p := p) (M := M) (sep := sep) (cnt := cnt)
    qrw0 qrw qex qacc qrej b bs]
  set R : List (G m B) := encCells (m := m) (B := B) (bs.map M.toTM.inp) with hR
  set a : G m B := symEmbed (m := m) (B := B) (M.toTM.inp b) with ha
  have hRlen : R.length = bs.length := by rw [hR, encCells_length]; simp
  have hAR : a :: R = encCells (m := m) (B := B) ((b :: bs).map M.toTM.inp) := by
    rw [ha, hR]; simp [encCells, List.map_cons]
  have hne : ∀ g ∈ a :: R, g ≠ blankSym (B := B) M := by
    intro g hg; rw [hAR] at hg
    exact tr_encCells_ne_blank (B := B) (M := M) hinp (b :: bs) g hg
  -- 步数拆分：扫描 `|R|+1` 步 := `|bs|+1`，再 `1` 步（扫描终点）+ 回扫 `|R|+1 + 2` 步
  have hsteps : 2 * (b :: bs).length + 3
        = (R.length + 1) + (1 + (((a :: R).reverse).length + 2)) := by
    rw [hRlen]; simp only [List.length_reverse, List.length_cons]; omega
  rw [hsteps, TM.run_add]
  rw [tr_scan_run (B := B) (p := p) (M := M) (sep := sep) (cnt := cnt)
        (qrw0 := qrw0) (qrw := qrw) (qex := qex) (qacc := qacc) (qrej := qrej)
        hS1 hS2 [] a R hne]
  simp only [List.append_nil]
  rw [TM.run_add, tr_run_one, tr_step_scan_blank (B := B) (M := M) (p := p) hS1 hS2]
  · rw [tr_rewind_run₀ (B := B) (p := p) (M := M) (sep := sep) (cnt := cnt)
        (qrw0 := qrw0) (qrw := qrw) (qex := qex) (qacc := qacc) (qrej := qrej)
        h0 hA0 hR0 h1 h2 hA1 hR1 ((a :: R).reverse)
        (fun g hg => hne g (List.mem_reverse.mp hg))]
    rw [List.reverse_reverse, hAR]

/-- **主等式（空输入）**：3 步后到达 `⟨qex, [], blank, [blank, blank]⟩`。 -/
theorem tr_phase1_nil
    (hS1 : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qacc)
    (hS2 : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qrej)
    (h0 : qrw0 ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hA0 : qrw0 ≠ qacc) (hR0 : qrw0 ≠ qrej)
    (h1 : qrw ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (h2 : qrw ≠ qrw0) (hA1 : qrw ≠ qacc) (hR1 : qrw ≠ qrej) :
    (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).run 3
        ((transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).init [])
      = ⟨qex, [], blankSym (B := B) M, [blankSym (B := B) M]⟩ := by
  have hinit : (transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).init []
      = ⟨scanState (p := p) M, [], blankSym (B := B) M, []⟩ := rfl
  rw [hinit, show (3 : ℕ) = 1 + (0 + 2) from by norm_num, TM.run_add,
    tr_run_one, tr_step_scan_blank (B := B) (M := M) (p := p) hS1 hS2]
  rw [show (0 + 2 : ℕ) = 1 + 1 from by norm_num, TM.run_add]
  rw [tr_run_one, tr_run_one,
    tr_step_rw0_nil (B := B) (M := M) (p := p) h0 hA0 hR0 (blankSym (B := B) M) [],
    tr_step_rw_stop (B := B) (M := M) (p := p) h1 h2 hA1 hR1 [] [(blankSym (B := B) M)]]

end Main

/-! ## §5 不停机（前三段） -/

section NoHalt

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B}
variable {qrw0 qrw qex qacc qrej : Q k P ki ctrl}

/-- 扫描段的状态不变（`t ≤ |R|+1` 步内恒 `scanState p M`）。 -/
theorem tr_scan_state_inv
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qacc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ qrej)
    (L : List (G m B)) (a : G m B) (R : List (G m B))
    (hw : ∀ g ∈ a :: R, g ≠ blankSym (B := B) M) :
    ∀ t ≤ R.length + 1,
      ((transcribeTM (B := B) p M sep cnt qrw0 qrw qex qacc qrej).run t
        ⟨scanState (p := p) M, L, a, R⟩).state = scanState (p := p) M := by
  intro t
  induction t generalizing L a R with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      cases R with
      | nil =>
          have ht1 : t = 0 := by simp at ht; omega
          subst ht1
          rw [tr_run_one, tr_step_scan_nil hA hR L a (hw a (by simp))]
      | cons b r =>
          have ha : a ≠ blankSym (B := B) M := hw a (by simp)
          have ht' : t ≤ r.length + 1 := by simp at ht; omega
          rw [show t + 1 = Nat.succ t from rfl, TM.run]
          rw [tr_step_scan_cons hA hR L a b r ha]
          exact ih (a :: L) b r (fun g hg => hw g (List.mem_cons_of_mem a hg)) ht'

end NoHalt

end InterpBTranscribeRun
end PvsNP

#print axioms PvsNP.InterpBTranscribeRun.tr_init_cons
#print axioms PvsNP.InterpBTranscribeRun.tr_step_scan_cons
#print axioms PvsNP.InterpBTranscribeRun.tr_step_scan_nil
#print axioms PvsNP.InterpBTranscribeRun.tr_scan_run
#print axioms PvsNP.InterpBTranscribeRun.tr_step_scan_blank
#print axioms PvsNP.InterpBTranscribeRun.tr_step_rw0_nil
#print axioms PvsNP.InterpBTranscribeRun.tr_step_rw0_cons
#print axioms PvsNP.InterpBTranscribeRun.tr_step_rw_nil
#print axioms PvsNP.InterpBTranscribeRun.tr_step_rw_cons
#print axioms PvsNP.InterpBTranscribeRun.tr_step_rw_stop
#print axioms PvsNP.InterpBTranscribeRun.tr_rewind_run
#print axioms PvsNP.InterpBTranscribeRun.tr_rewind_run₀
#print axioms PvsNP.InterpBTranscribeRun.tr_encCells_ne_blank
#print axioms PvsNP.InterpBTranscribeRun.tr_phase1_cons
#print axioms PvsNP.InterpBTranscribeRun.tr_phase1_nil
#print axioms PvsNP.InterpBTranscribeRun.tr_scan_state_inv
