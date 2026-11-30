/-
# L135 · `step6` 右支**接线**：移位段 × 重编码段 × 回锚段（三段 `Sum` 抬升 + 步数）

新文件，**不改任何已存在 `.lean`**。零 sorry / 零假定理。

## 本轮做了什么（只做「状态类型桥 + 段间拼装」，不碰帧引理）

三段机的**状态类型互不相同**，`TM.run` 只在单台机器里跑 ⇒ 直接拼不起来：

| 段 | 机 | 状态类型 |
|---|---|---|
| 1 移位 | `shiftRightSameFrame`（L113） | `Fin 10` |
| 2 重编码 | `symRecode w`（L109） | `ℕ × ℕ` |
| 3 回锚 | `wAnchor`（L115 §7） | `Fin 2` |

本文件照 L127 的 `ea6` 范式（`Sum` 抬升 + 旧接受态上 `stay` 一步切相），
用 `TM.seq`（= 同样的 `Sum` 抬升，见 `PvsNP/Seq.lean`）把三段串成一台
`(Fin 10 ⊕ (ℕ × ℕ)) ⊕ Fin 2` 的机：

* `wire M w := (M.seq (symRecode w)).seq wAnchor`
* `rw6 w := wire shiftRightSameFrame w`

拼装顺序铁律（移位 → 重编码 → 回锚）在本文件是**语法事实**（`seq` 的嵌套顺序）。

## 交付

* `shiftRF_blank` / `symRecode_blank_z0` / `wAnchor_blank_z0`：三段空白都 `= z0`
  （`seq` 接线的唯一必需前提）。
* `wAnchor_run_one`：回锚一步 `⟨start,l,a,r⟩ ↦ ⟨accept,l,mkA,r⟩`。
* `seq_no_halt_phases`：复合段「沿途不停机」可从两段各自不停机**推出**（不是新假设）。
* **`wire_run`（主定理，状态类型桥）**：只要三段各自的 `run` + 不早停，复合机
  `k+1+m+1+1` 步的落点 = **第 3 段接受态 + 头格换成 `mkA` + 第 2 段落点的 `left/right` 原样**。
* **`rw6_run`**：把第 1 段换成 `shiftRightSameFrame` 的**精确**落点（`2|bs|+4` 步、
  `⟨8⟩` 接受态），落点写成 S8/S10 能接的显式形状。
* `rw6_run_tape`：摊平带子 `= c2.left.reverse ++ mkA :: c2.right`（锚补回、其余原样）。
* `K6b_shift10`：移位段占 **10** 个状态，`K6b`（L68 口径）给它留的是 `8` ⇒ 差 2；
  按 10 记则上界 `11d + 25`。

## 诚实缺口（**唯一一条**，见 NOTES_L135_RIGHTWIRE.md）

`shiftRightSameFrame` 的落点是「移位后块**末**格 + 右尾 `mkB :: p0`」，而 `symRecode`
要的起点是「目标块**首**格 + 右尾 = 5w 字段 ++ 邻格」。两者之间缺一条**走位桥**
（`K6b` 里的 `(d+1)` 导航项正是给它留的）。本文件把它写成 `hrec` 的起点形状**显式接收**，
不自造走位段、也不假称它成立。
-/

import PvsNP.UniversalShiftSameFrame
import PvsNP.UniversalStep6Final
import PvsNP.SeqLift

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivStep6RightWire

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym
open PvsNP.UnivShiftRight
open PvsNP.UnivShiftSameFrame
open PvsNP.UnivSymRecode
open PvsNP.UnivStep6
open PvsNP.UnivStep6Final
open PvsNP.TM

/-! ## §1 三段空白都对齐到 `z0`（`seq` 接线的唯一必要前提） -/

/-- 移位段的空白 = `z0`（`mapTM σ σ`：`blank = σ asymShiftR.blank = σ z0 = z0`）。 -/
theorem shiftRF_blank : (shiftRightSameFrame).blank = z0 := by
  show σ asymShiftR.blank = z0
  rw [show asymShiftR.blank = z0 from rfl, σ_z0]

/-- 重编码段的空白 = `z0`（`blankS = f6 none`，L112 `blankS_eq_z0`）。 -/
theorem symRecode_blank_z0 (w : ℕ) : (symRecode w).blank = z0 :=
  blankS_eq_z0

/-- 回锚段的空白 = `z0`（`wAnchor.blank = f6 none = blankS`）。 -/
theorem wAnchor_blank_z0 : wAnchor.blank = z0 := by
  show blankS = z0
  exact blankS_eq_z0

/-! ## §2 复合机（`Sum` 抬升两遍） -/

/-- **三段串联机**：移位（`Fin 10`）→ 重编码（`ℕ × ℕ`）→ 回锚（`Fin 2`）。 -/
def wire (M : TM (Fin 10) Sym6) (w : ℕ) : TM ((Fin 10 ⊕ (ℕ × ℕ)) ⊕ Fin 2) Sym6 :=
  (M.seq (symRecode w)).seq wAnchor

/-- **`step6` 右支的复合机**：移位段取 `shiftRightSameFrame`。 -/
def rw6 (w : ℕ) : TM ((Fin 10 ⊕ (ℕ × ℕ)) ⊕ Fin 2) Sym6 :=
  wire shiftRightSameFrame w

/-! ## §3 回锚段的单步（3 段的最后一拍） -/

/-- 回锚一步：`⟨start, l, a, r⟩ ↦ ⟨accept, l, mkA, r⟩`。 -/
theorem wAnchor_run_one (l : List Sym6) (a : Sym6) (r : List Sym6) :
    wAnchor.run 1 ⟨wAnchor.start, l, a, r⟩ = ⟨wAnchor.accept, l, mkA, r⟩ := by
  show wAnchor.step ⟨wAnchor.start, l, a, r⟩ = ⟨wAnchor.accept, l, mkA, r⟩
  exact wAnchor_step l a r

/-! ## §4 「复合段沿途不停机」是**推出来**的，不是新假设 -/

/-- **相位不停机的推导**：`M` 前 `k` 步不停、第 `k` 步落接受态，`N` 自己前 `m` 步不停
⇒ 复合机 `M.seq N` 前 `k+1+m` 步都不停。 -/
theorem seq_no_halt_phases (M : TM (Fin 10) Sym6) (N : TM (ℕ × ℕ) Sym6)
    (hbl : M.blank = N.blank) (c0 : Cfg (Fin 10) Sym6) (k m : ℕ)
    (h1 : ∀ j, j < k → ¬ M.halted (M.run j c0))
    (hacc : (M.run k c0).state = M.accept)
    (h2 : ∀ i, i < m → ¬ N.halted
      (N.run i ⟨N.start, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩)) :
    ∀ j, j < k + 1 + m →
      ¬ (M.seq N).halted ((M.seq N).run j ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩) := by
  intro j hj
  by_cases hjk : j ≤ k
  · -- `j ≤ k`：还在 `M` 那半边，停机态全在 `inr` 半边
    rw [seq_run_inl_cfg M N c0 j (fun i hi => h1 i (by omega))]
    exact seq_not_halted_inl M N _ _ _ _
  · -- `k < j < k+1+m`：`j = k+1+i`，`i < m`，停机性等价于 `N` 跑 `i` 步的停机性
    have hj' : k + 1 ≤ j := by omega
    set i : ℕ := j - (k + 1) with hi_def
    have hji : j = k + 1 + i := by omega
    have him : i < m := by omega
    rw [hji, seq_run_append_cfg_free M N hbl c0 k i h1 hacc]
    rintro (hh | hh)
    · exact h2 i him (Or.inl (Sum.inr.inj hh))
    · exact h2 i him (Or.inr (Sum.inr.inj hh))

/-! ## §5 主定理：状态类型桥（三段各自 `run` ⇒ 复合机 `run`） -/

/-- **★ 三段接线主定理**。给三段各自的 `run`（+ 各自不早停），复合机
`wire M w = (M.seq (symRecode w)).seq wAnchor` 跑 `k+1+m+1+1` 步后的落点：

* 状态 = **第 3 段接受态**（`Sum.inr 1`）；
* 头格 = 第 2 段落点的头格**换成 `mkA`**（回锚）；
* `left` / `right` = 第 2 段落点原样（移位/重编码的成果一字不动）。

段间顺序在语法上就是「移位 → 重编码 → 回锚」。 -/
theorem wire_run (M : TM (Fin 10) Sym6) (w : ℕ) {k m : ℕ}
    {c0 c1 : Cfg (Fin 10) Sym6} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hblM : M.blank = z0)
    (hshift : M.run k c0 = c1)
    (hnh1 : ∀ j, j < k → ¬ M.halted (M.run j c0))
    (hacc1 : c1.state = M.accept)
    (hrec : (symRecode w).run m ⟨(symRecode w).start, c1.left, c1.head, c1.right⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted
      ((symRecode w).run i ⟨(symRecode w).start, c1.left, c1.head, c1.right⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    (wire M w).run (k + 1 + m + 1 + 1)
        ⟨Sum.inl (Sum.inl c0.state), c0.left, c0.head, c0.right⟩
      = ⟨Sum.inr (1 : Fin 2), c2.left, mkA, c2.right⟩ := by
  have hbl1 : M.blank = (symRecode w).blank := by rw [hblM, symRecode_blank_z0]
  have hacc1' : (M.run k c0).state = M.accept := by rw [hshift]; exact hacc1
  have hbl2 : (M.seq (symRecode w)).blank = wAnchor.blank := by
    show M.blank = wAnchor.blank
    rw [hblM, wAnchor_blank_z0]
  -- 第 1+2 段：`M` 跑 `k` 步交带，`symRecode` 再跑 `m` 步
  have h1st : (M.seq (symRecode w)).run (k + 1 + m)
      ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩
      = ⟨Sum.inr c2.state, c2.left, c2.head, c2.right⟩ := by
    have h := seq_run_append_cfg_free M (symRecode w) hbl1 c0 k m hnh1 hacc1'
    rw [hshift] at h
    rw [hrec] at h
    exact h
  -- 第 2 段的落点 = 第 1+2 段复合机的接受态
  have hacc' : ((M.seq (symRecode w)).run (k + 1 + m)
      ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩).state
      = (M.seq (symRecode w)).accept := by
    rw [h1st]
    show (Sum.inr c2.state : Fin 10 ⊕ (ℕ × ℕ)) = Sum.inr (symRecode w).accept
    rw [hacc2]
  -- 复合段沿途不停机（推导，不是假设）
  have hnh' : ∀ j, j < k + 1 + m → ¬ (M.seq (symRecode w)).halted
      ((M.seq (symRecode w)).run j ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩) := by
    have h2' : ∀ i, i < m → ¬ (symRecode w).halted
        ((symRecode w).run i ⟨(symRecode w).start,
          (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩) := by
      intro i hi
      rw [hshift]
      exact hnh2 i hi
    exact seq_no_halt_phases M (symRecode w) hbl1 c0 k m hnh1 hacc1' h2'
  -- 第 3 段：交接 1 拍 + 回锚 1 步
  have hmain := seq_run_append_cfg_free (M.seq (symRecode w)) wAnchor hbl2
    ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩ (k + 1 + m) 1 hnh' hacc'
  rw [h1st] at hmain
  rw [wAnchor_run_one] at hmain
  exact hmain

/-! ## §6 第 1 段换成移位机的**精确**落点 -/

/-- `shiftRightSameFrame` 的接受态 = `⟨8⟩`（`mapTM` 不动状态类型）。 -/
theorem shiftRF_accept : (shiftRightSameFrame).accept = ⟨8, by omega⟩ := rfl

/-- 移位段的**精确** `k` 步落点：`2|bs|+4` 步、接受态 `⟨8⟩`、同框右移。 -/
theorem rw6_shift_landing (b : Sym6) (bs rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    (shiftRightSameFrame).run (2 * bs.length + 4)
        ⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩
      = ⟨⟨8, by omega⟩, (bs ++ [z0]).tailD [] ++ (mkA :: rest),
          (bs ++ [z0]).headD z0, mkB :: p0⟩ :=
  shiftRightSameFrame_run b bs rest p0 hbB hbA hbsB hbsA

/-! ## §7 `step6` 右支主定理：移位精确落点 + 重编码 + 回锚 -/

/-- **★ 右支接线主定理**。移位段按 `shiftRightSameFrame` 的**精确**落点算
（`2|bs|+4` 步、接受态），此后重编码跑 `m` 步（起点形状显式接收）、回锚 1 步。
总步数 `2|bs| + m + 7`，落点 = **接受态 + `mkA` 补回头格 + 重编码后的 `left/right` 原样**。 -/
theorem rw6_run (w : ℕ) (b : Sym6) (bs rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    (hnh1 : ∀ j, j < 2 * bs.length + 4 → ¬ (shiftRightSameFrame).halted
      ((shiftRightSameFrame).run j ⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩))
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    (rw6 w).run ((2 * bs.length + 4) + 1 + m + 1 + 1)
        ⟨Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)),
          bs ++ (mkA :: rest), b, mkB :: p0⟩
      = ⟨Sum.inr (1 : Fin 2), c2.left, mkA, c2.right⟩ :=
  wire_run shiftRightSameFrame w shiftRF_blank
    (rw6_shift_landing b bs rest p0 hbB hbA hbsB hbsA) hnh1
    (by rw [shiftRF_accept]) hrec hnh2 hacc2

/-- **落点带子形**：`c2.left.reverse ++ mkA :: c2.right`（锚补回、其余一字不动）。 -/
theorem rw6_run_tape (w : ℕ) (b : Sym6) (bs rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    (hnh1 : ∀ j, j < 2 * bs.length + 4 → ¬ (shiftRightSameFrame).halted
      ((shiftRightSameFrame).run j ⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩))
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    PvsNP.UnivFinS4.tapeOf ((rw6 w).run ((2 * bs.length + 4) + 1 + m + 1 + 1)
        ⟨Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)),
          bs ++ (mkA :: rest), b, mkB :: p0⟩)
      = c2.left.reverse ++ mkA :: c2.right := by
  rw [rw6_run w b bs rest p0 hbB hbA hbsB hbsA hnh1 hrec hnh2 hacc2]
  rfl

/-- **步数账**：`(2L+4) + 1 + m + 1 + 1 = 2L + m + 7`。 -/
theorem rw6_steps (L m : ℕ) : (2 * L + 4) + 1 + m + 1 + 1 = 2 * L + m + 7 := by omega

/-! ## §8 `K6b` 里移位那部分的账 -/
/-- 移位段占 **10** 个状态（`Fin 10`）。`K6b`（L68 口径）给移位留的是 `8`
⇒ 少记 2；按 10 记则上界 `11d + 25`。 -/
theorem K6b_shift10 (k w d : ℕ) (hk : k ≤ d) (hw : w ≤ d) :
    K6b k w d - 8 + 10 ≤ 11 * d + 25 := by
  unfold K6b
  omega

/-! ## §9 缺口的**机检**证据：移位落点的右尾以 `mkB` 开头，重编码起点以 `phi` 像开头

两者**永远匹配不上**（`mkB` 不是 `f6` 的像），所以「移位 → 重编码」之间必须有一条
走位段把 `(left, head, right)` 搬成重编码的起点形状。本文件不自造它（见 NOTES §3）。 -/

/-- `mkB` 不是 `phi true`（`f6` 的像只有 `0/1/2` 号符号，`mkB = 5`）。 -/
theorem mkB_ne_phi_true : (mkB : Sym6) ≠ phi true := by decide

/-- `mkB` 也不是 `phi false` / 空白格 `f6 none`。 -/
theorem mkB_ne_phi_false : (mkB : Sym6) ≠ phi false := by decide

theorem mkB_ne_f6none : (mkB : Sym6) ≠ f6 (none : Option Bool) := by decide

end UnivStep6RightWire
end PvsNP

#print axioms PvsNP.UnivStep6RightWire.shiftRF_blank
#print axioms PvsNP.UnivStep6RightWire.seq_no_halt_phases
#print axioms PvsNP.UnivStep6RightWire.wire_run
#print axioms PvsNP.UnivStep6RightWire.rw6_run
#print axioms PvsNP.UnivStep6RightWire.rw6_run_tape
#print axioms PvsNP.UnivStep6RightWire.K6b_shift10
