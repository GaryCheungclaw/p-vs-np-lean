import PvsNP.InterpBTranscribeRun

/-!
# L204 · 转写机第三相：展开相（`qex`）—— 入口右扫到右端哨兵 + 收尾相单步

**不改任何已存在的 `.lean`。** 详见 `NOTES_L204_EXPAND.md`。

## 本文件交什么

L202（`InterpBTranscribeRun.lean`）把转写相机的**扫描 / 回扫**两段真证，展开相（`qex`）与
收尾相只是占位（`qex ⇒ right`，其余 `stay`）。本文件在**同一台机**（同状态空间 `Q k P ki ctrl`、
同字母表 `G m B`）上加展开相与收尾相的真 δ，并证掉展开相的**第一半**——入口右扫到右端哨兵，
以及收尾相的单步契约（为下一卡接）。

| 名字 | 内容 |
|---|---|
| `expandTM` | 转写相机（L202 扩展版）：前两段与 `transcribeTM` **逐字相同**；`qex ⇒ qseek`、`qseek` 右扫、遇空白转 `qback`；`qfin` 转 `ctrlState qc` |
| `exp_step_qex` | 展开相入口单步：`⟨qex, [], blank, c::rest⟩ → ⟨qseek, [blank], c, rest⟩` |
| `exp_step_seek_cons` / `_nil` | `qseek` 右扫单步（右移、原样写回） |
| `exp_step_seek_end` | `qseek` 站在右端空白上 ⇒ 转 `qback`、原地 |
| `exp_seek_run` | `qseek` 右扫闭式：`|Raux|+1` 步把非空白段扛到左栈、头落右端空白 |
| `exp_seek_state_inv` | 右扫段状态恒 `qseek`（不停机所需） |
| `tr_expand_seek` | **展开相第一半主等式**：`|hs|+2` 步从 `⟨qex,[],blank,hs++[blank]⟩` 到 `⟨qback, hs.reverse++[blank], blank, []⟩`（头到右端哨兵） |
| `tr_expand_seek_noHalt` | 右扫段不停机（`qex`/`qseek` ∉ `{qacc,qrej}`） |
| `tr_fin_step` | **收尾相单步**：`⟨qfin,L,a,r⟩ → ⟨ctrlState qc, L, a, r⟩` |

**诚实边界**：逐符号「就地右移 3 格」的**完整** 1→4 展开（`qback` 起的移位相）本卡**只留位置**
（`qback` 落在 `else ⇒ stay`，未证其语义），见 NOTES §4 的卡点与施工建议。
-/

namespace PvsNP
namespace InterpBTranscribeExpand

open PvsNP.InterpBSeg2
open PvsNP.InterpBMachineInit
open PvsNP.InterpBTranscribeRun

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k m P ki ctrl B : ℕ}

/-! ## §1 转写相机（L202 扩展）：四段 δ + 展开/收尾的真 δ

状态参数（都在同一状态空间 `Q k P ki ctrl`）：

* `scanState p M` / `qrw0` / `qrw` / `qex`：与 L202 相同的扫描 / 回扫 / 展开入口；
* `qseek`：展开相右扫（把非空白符号段扛到左栈，找右端哨兵）；
* `qback`：展开相移位回填起点（本卡占位：落入 `else ⇒ stay`）；
* `qfin`：收尾相（转 `ctrlState qc`）；
* `qacc` / `qrej`：停机态（外部指定）。 -/

/-- **转写相机（扩展版）**。前两段与 `transcribeTM` 逐字相同；扩展段：

5. `qex`：展开相入口 ⇒ 右移（离开位置 0 空白）；
6. `qseek`：非空白 ⇒ 右移（右扫）；空白 ⇒ 转 `qback`（落右端哨兵、原地）；
7. `qfin`：收尾 ⇒ 转 `ctrlState qc`、原地。

其余状态：原地不动（`(q, g, stay)`）。`qback` 暂落入此分支（占位）。 -/
def expandTM (p : Fin P) (M : OTM (Fin k) (Fin m)) (sep cnt : Fin B) (qc : Fin ctrl)
    (qrw0 qrw qex qseek qback qfin qacc qrej : Q k P ki ctrl) :
    TM (Q k P ki ctrl) (G m B) where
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
    else if q = qex then (qseek, g, Dir.right)
    else if q = qseek then
      (if g = blankSym (B := B) M then (qback, g, Dir.stay) else (qseek, g, Dir.right))
    else if q = qfin then
      (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) qc, g, Dir.stay)
    else (q, g, Dir.stay)

/-! ## §2 展开相入口单步 -/

section Entry

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B} {qc : Fin ctrl}
variable {qrw0 qrw qex qseek qback qfin qacc qrej : Q k P ki ctrl}

/-- 展开相入口单步：头在位置 0 的空白上、右带有首符号 ⇒ 右移进符号区转 `qseek`。 -/
theorem exp_step_qex
    (hq : qex ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qex ≠ qrw0) (hr : qex ≠ qrw)
    (hA : qex ≠ qacc) (hR : qex ≠ qrej)
    (c : G m B) (rest : List (G m B)) :
    (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).step
        ⟨qex, [], blankSym (B := B) M, c :: rest⟩
      = ⟨qseek, [blankSym (B := B) M], c, rest⟩ := by
  have hnh : ¬ (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).halted
      ⟨qex, [], blankSym (B := B) M, c :: rest⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).δ
      qex (blankSym (B := B) M) = (qseek, blankSym (B := B) M, Dir.right) := by
    simp [expandTM, hq, hq0, hr]
  rw [hδ]
  rfl

end Entry

/-! ## §3 右扫段（`qseek`）：单步 + `run` 闭式 + 状态不变量 -/

section Seek

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B} {qc : Fin ctrl}
variable {qrw0 qrw qex qseek qback qfin qacc qrej : Q k P ki ctrl}

/-- `run 1 = step`（定义级）。 -/
theorem exp_run_one (T : TM (Q k P ki ctrl) (G m B))
    (c : Cfg (Q k P ki ctrl) (G m B)) : T.run 1 c = T.step c := rfl

/-- 右扫单步（右带有格）：状态不变、原样写回、右移。 -/
theorem exp_step_seek_cons
    (hq : qseek ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qseek ≠ qrw0) (hr : qseek ≠ qrw) (hqe : qseek ≠ qex)
    (hA : qseek ≠ qacc) (hR : qseek ≠ qrej)
    (L : List (G m B)) (a b : G m B) (r : List (G m B))
    (ha : a ≠ blankSym (B := B) M) :
    (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).step
        ⟨qseek, L, a, b :: r⟩
      = ⟨qseek, a :: L, b, r⟩ := by
  have hnh : ¬ (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).halted
      ⟨qseek, L, a, b :: r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).δ
      qseek a = (qseek, a, Dir.right) := by
    simp [expandTM, hq, hq0, hr, hqe, ha]
  rw [hδ]
  rfl

/-- 右扫单步（右带空）：右移后头落空白。 -/
theorem exp_step_seek_nil
    (hq : qseek ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qseek ≠ qrw0) (hr : qseek ≠ qrw) (hqe : qseek ≠ qex)
    (hA : qseek ≠ qacc) (hR : qseek ≠ qrej)
    (L : List (G m B)) (a : G m B)
    (ha : a ≠ blankSym (B := B) M) :
    (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).step
        ⟨qseek, L, a, []⟩
      = ⟨qseek, a :: L, blankSym (B := B) M, []⟩ := by
  have hnh : ¬ (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).halted
      ⟨qseek, L, a, []⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).δ
      qseek a = (qseek, a, Dir.right) := by
    simp [expandTM, hq, hq0, hr, hqe, ha]
  rw [hδ]
  rfl

/-- 右扫终点：站在右端空白上 ⇒ 转 `qback`、原地。 -/
theorem exp_step_seek_end
    (hq : qseek ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qseek ≠ qrw0) (hr : qseek ≠ qrw) (hqe : qseek ≠ qex)
    (hA : qseek ≠ qacc) (hR : qseek ≠ qrej)
    (L : List (G m B)) (r : List (G m B)) :
    (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).step
        ⟨qseek, L, blankSym (B := B) M, r⟩
      = ⟨qback, L, blankSym (B := B) M, r⟩ := by
  have hnh : ¬ (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).halted
      ⟨qseek, L, blankSym (B := B) M, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).δ
      qseek (blankSym (B := B) M) = (qback, blankSym (B := B) M, Dir.stay) := by
    simp [expandTM, hq, hq0, hr, hqe]
  rw [hδ]
  rfl

/-- **右扫 `run` 闭式**：`|Raux|+1` 步把非空白段 `a :: Raux` 整段扛到左栈、头落右端空白。 -/
theorem exp_seek_run
    (hq : qseek ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qseek ≠ qrw0) (hr : qseek ≠ qrw) (hqe : qseek ≠ qex)
    (hA : qseek ≠ qacc) (hR : qseek ≠ qrej)
    (L : List (G m B)) (a : G m B) (Raux : List (G m B))
    (ha : a ≠ blankSym (B := B) M)
    (hw : ∀ g ∈ Raux, g ≠ blankSym (B := B) M) :
    (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).run
        (Raux.length + 1)
        ⟨qseek, L, a, Raux ++ [blankSym (B := B) M]⟩
      = ⟨qseek, (a :: Raux).reverse ++ L, blankSym (B := B) M, []⟩ := by
  induction Raux generalizing L a with
  | nil =>
      rw [show ([] : List (G m B)).length + 1 = 1 from rfl]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [List.nil_append]
      rw [exp_step_seek_cons (sep := sep) (cnt := cnt) (qc := qc) (qback := qback) (qfin := qfin)
        hq hq0 hr hqe hA hR L a (blankSym (B := B) M) [] ha]
      rfl
  | cons b r ih =>
      rw [show (b :: r).length + 1 = (r.length + 1) + 1 from rfl, TM.run]
      rw [List.cons_append]
      rw [exp_step_seek_cons (sep := sep) (cnt := cnt) (qc := qc) (qback := qback) (qfin := qfin)
        hq hq0 hr hqe hA hR L a b (r ++ [blankSym (B := B) M]) ha]
      rw [ih (L := a :: L) (a := b) (hw b (by simp))
            (fun g hg => hw g (List.mem_cons_of_mem b hg))]
      simp

/-- 右扫段状态恒 `qseek`（`t ≤ |Raux|+1` 内）。 -/
theorem exp_seek_state_inv
    (hq : qseek ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qseek ≠ qrw0) (hr : qseek ≠ qrw) (hqe : qseek ≠ qex)
    (hA : qseek ≠ qacc) (hR : qseek ≠ qrej)
    (L : List (G m B)) (a : G m B) (Raux : List (G m B))
    (hw : ∀ g ∈ a :: Raux, g ≠ blankSym (B := B) M) :
    ∀ t ≤ Raux.length + 1,
      ((expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).run t
        ⟨qseek, L, a, Raux ++ [blankSym (B := B) M]⟩).state = qseek := by
  intro t
  induction t generalizing L a Raux with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      cases Raux with
      | nil =>
          have ht1 : t = 0 := by simp at ht; omega
          subst ht1
          rw [exp_run_one, List.nil_append,
            exp_step_seek_cons (sep := sep) (cnt := cnt) (qc := qc) (qback := qback) (qfin := qfin)
              hq hq0 hr hqe hA hR L a (blankSym (B := B) M) [] (hw a (by simp))]
      | cons b r =>
          have ha : a ≠ blankSym (B := B) M := hw a (by simp)
          have ht' : t ≤ r.length + 1 := by simp at ht; omega
          rw [show t + 1 = Nat.succ t from rfl, TM.run]
          rw [List.cons_append]
          rw [exp_step_seek_cons (sep := sep) (cnt := cnt) (qc := qc) (qback := qback) (qfin := qfin)
            hq hq0 hr hqe hA hR L a b (r ++ [blankSym (B := B) M]) ha]
          exact ih (a :: L) b r (fun g hg => hw g (List.mem_cons_of_mem a hg)) ht'

end Seek

/-! ## §4 展开相第一半：入口 + 右扫到右端哨兵

从 L202 `tr_phase1_cons` 的终点 `⟨qex, [], blank, hs ++ [blank]⟩`（`hs` = 符号编码、逐格非空白）出发，
先右移一步进符号区（`qex → qseek`），再右扫整段到右端空白，转 `qback`。共 `|hs|+2` 步。 -/

section ExpandMain

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B} {qc : Fin ctrl}
variable {qrw0 qrw qex qseek qback qfin qacc qrej : Q k P ki ctrl}

/-- **展开相第一半主等式**：`|hs|+2` 步从展开入口到右端哨兵（头在右端空白、左栈 = 反读）。 -/
theorem tr_expand_seek
    (hq : qseek ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qseek ≠ qrw0) (hr : qseek ≠ qrw) (hqe : qseek ≠ qex)
    (hA : qseek ≠ qacc) (hR : qseek ≠ qrej)
    (he : qex ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (he0 : qex ≠ qrw0) (her : qex ≠ qrw)
    (hAe : qex ≠ qacc) (hRe : qex ≠ qrej)
    (c : G m B) (cs : List (G m B))
    (hc : c ≠ blankSym (B := B) M)
    (hcs : ∀ g ∈ cs, g ≠ blankSym (B := B) M) :
    (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).run
        ((c :: cs).length + 2)
        ⟨qex, [], blankSym (B := B) M, (c :: cs) ++ [blankSym (B := B) M]⟩
      = ⟨qback, (c :: cs).reverse ++ [blankSym (B := B) M],
          blankSym (B := B) M, []⟩ := by
  rw [show (c :: cs).length + 2 = 1 + ((cs.length + 1) + 1) from by
        simp only [List.length_cons]; omega, TM.run_add]
  rw [List.cons_append]
  rw [exp_run_one,
    exp_step_qex (sep := sep) (cnt := cnt) (qc := qc) (qseek := qseek) (qback := qback) (qfin := qfin)
      he he0 her hAe hRe c (cs ++ [blankSym (B := B) M])]
  rw [TM.run_add]
  rw [exp_seek_run (sep := sep) (cnt := cnt) (qc := qc) (qback := qback) (qfin := qfin)
    hq hq0 hr hqe hA hR [blankSym (B := B) M] c cs hc hcs]
  rw [exp_run_one,
    exp_step_seek_end (sep := sep) (cnt := cnt) (qc := qc) (qback := qback) (qfin := qfin)
      hq hq0 hr hqe hA hR ((c :: cs).reverse ++ [blankSym (B := B) M]) []]

end ExpandMain

/-! ## §5 不停机（展开相右扫段） + 收尾相单步 -/

section NoHaltFin

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B} {qc : Fin ctrl}
variable {qrw0 qrw qex qseek qback qfin qacc qrej : Q k P ki ctrl}

/-- 展开相右扫段不停机（`qseek` 段恒在 `qseek`，且 `qseek ∉ {qacc,qrej}`）。 -/
theorem tr_expand_seek_noHalt
    (hq : qseek ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hq0 : qseek ≠ qrw0) (hr : qseek ≠ qrw) (hqe : qseek ≠ qex)
    (hA : qseek ≠ qacc) (hR : qseek ≠ qrej)
    (L : List (G m B)) (a : G m B) (Raux : List (G m B))
    (hw : ∀ g ∈ a :: Raux, g ≠ blankSym (B := B) M) :
    ∀ t ≤ Raux.length + 1,
      ¬ (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).halted
          ((expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).run t
            ⟨qseek, L, a, Raux ++ [blankSym (B := B) M]⟩) := by
  intro t ht hh
  have hs := exp_seek_state_inv (sep := sep) (cnt := cnt) (qc := qc) (qback := qback) (qfin := qfin)
    hq hq0 hr hqe hA hR L a Raux hw t ht
  rcases hh with h | h
  · rw [hs] at h; exact hA h
  · rw [hs] at h; exact hR h

/-- **收尾相单步**：`qfin` 站在任意格上 ⇒ 转 `ctrlState qc`、原地（0–1 步收尾契约）。 -/
theorem tr_fin_step
    (hf : qfin ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hf0 : qfin ≠ qrw0) (hfr : qfin ≠ qrw) (hfe : qfin ≠ qex) (hfs : qfin ≠ qseek)
    (hA : qfin ≠ qacc) (hR : qfin ≠ qrej)
    (L : List (G m B)) (a : G m B) (r : List (G m B)) :
    (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).step
        ⟨qfin, L, a, r⟩
      = ⟨ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) qc, L, a, r⟩ := by
  have hnh : ¬ (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).halted
      ⟨qfin, L, a, r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (expandTM (B := B) p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej).δ
      qfin a = (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) qc, a, Dir.stay) := by
    simp [expandTM, hf, hf0, hfr, hfe, hfs]
  rw [hδ]
  rfl

end NoHaltFin

end InterpBTranscribeExpand
end PvsNP

#print axioms PvsNP.InterpBTranscribeExpand.exp_step_qex
#print axioms PvsNP.InterpBTranscribeExpand.exp_step_seek_cons
#print axioms PvsNP.InterpBTranscribeExpand.exp_step_seek_nil
#print axioms PvsNP.InterpBTranscribeExpand.exp_step_seek_end
#print axioms PvsNP.InterpBTranscribeExpand.exp_seek_run
#print axioms PvsNP.InterpBTranscribeExpand.exp_seek_state_inv
#print axioms PvsNP.InterpBTranscribeExpand.tr_expand_seek
#print axioms PvsNP.InterpBTranscribeExpand.tr_expand_seek_noHalt
#print axioms PvsNP.InterpBTranscribeExpand.tr_fin_step
