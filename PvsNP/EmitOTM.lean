import PvsNP.PadTM
import PvsNP.DupTM2

/-!
# pad 输出机（brick 8a）：把带子上的一元块写进查询缓冲

`padChainTM` 干完活，带子上是一段**连续非空白块**（长度 ≥ `n^d`）。这一块就是
pad 本身 —— 问题是它还在带子上，而 oracle 只读**查询缓冲**。

这台机器解决「带子 → 缓冲」的那一步：从左端一路走到右端，**每格写一个 `true`**，
到空白后补一个 `false` 当分隔符，然后进询问态。

- 状态：`0` 扫块（右移、逐格发 `true`）、`1` 分隔符、`2` 询问、`3` 接受、`4` 拒绝
- `wr`：只有 `0` 扫到非空白格、`1` 补分隔符时才产出位，其余一律 `none`
  → 缓冲长度**正好等于块长度**，不会因为机器跑了多少步而爆掉

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- pad 输出机：`1^m` 块 → 缓冲 `true^m ++ [false]`。 -/
def emitOTM : OTM (Fin 5) Γ₅ where
  start := ⟨0, by decide⟩
  accept := ⟨3, by decide⟩
  reject := ⟨4, by decide⟩
  ask := ⟨2, by decide⟩
  yes := ⟨3, by decide⟩
  no := ⟨4, by decide⟩
  blank := 0
  inp := fun b => if b then c1 else 0
  wr := fun q g =>
    if q.val = 0 then (if g = (0 : Γ₅) then none else some true)
    else if q.val = 1 then some false
    else none
  δ := fun q g =>
    if q.val = 0 then
      if g = (0 : Γ₅) then (⟨1, by decide⟩, g, Dir.stay) else (⟨0, by decide⟩, g, Dir.right)
    else if q.val = 1 then (⟨2, by decide⟩, g, Dir.stay)
    else (q, g, Dir.stay)

namespace EmitProof

/-- 状态 `0` 不停机。 -/
theorem not_halted_0 (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    ¬ emitOTM.toTM.halted ⟨⟨0, by decide⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  simp only [emitOTM] at h
  rcases h with h' | h'
  · exact absurd (congrArg Fin.val h') (by simp)
  · exact absurd (congrArg Fin.val h') (by simp)

/-- 状态 `1` 不停机。 -/
theorem not_halted_1 (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    ¬ emitOTM.toTM.halted ⟨⟨1, by decide⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  simp only [emitOTM] at h
  rcases h with h' | h'
  · exact absurd (congrArg Fin.val h') (by simp)
  · exact absurd (congrArg Fin.val h') (by simp)

/-- 状态 `0`、`1` 都不是询问态。 -/
theorem not_ask_0 : (⟨0, by decide⟩ : Fin 5) ≠ emitOTM.ask := by
  intro h; exact absurd (congrArg Fin.val h) (by simp [emitOTM])

theorem not_ask_1 : (⟨1, by decide⟩ : Fin 5) ≠ emitOTM.ask := by
  intro h; exact absurd (congrArg Fin.val h) (by simp [emitOTM])

/-- 扫块的**单步**：非空格 → 发一个 `true`、右移。 -/
theorem ostep_scan {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅) (buf : List Bool) :
    emitOTM.ostep (fun _ => false) ⟨⟨⟨0, by decide⟩, l, g, r⟩, buf⟩ =
      ⟨⟨⟨0, by decide⟩, g :: l, r.headD 0, r.tail⟩, buf ++ [true]⟩ := by
  have hnh := not_halted_0 l g r
  have hne := not_ask_0
  rw [OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.plain, emitOTM, TM.step, TM.halted, TM.move, hg]
  cases r <;> rfl

/-- 扫完块后的**单步**：见空白 → 进分隔符态。 -/
theorem ostep_blank (l : List Γ₅) (buf : List Bool) :
    emitOTM.ostep (fun _ => false) ⟨⟨⟨0, by decide⟩, l, 0, []⟩, buf⟩ =
      ⟨⟨⟨1, by decide⟩, l, 0, []⟩, buf⟩ := by
  have hnh := not_halted_0 l 0 []
  have hne := not_ask_0
  rw [OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.plain, emitOTM, TM.step, TM.halted, TM.move]

/-- 分隔符**单步**：补一个 `false`，进询问态。 -/
theorem ostep_sep (l : List Γ₅) (buf : List Bool) :
    emitOTM.ostep (fun _ => false) ⟨⟨⟨1, by decide⟩, l, 0, []⟩, buf⟩ =
      ⟨⟨⟨2, by decide⟩, l, 0, []⟩, buf ++ [false]⟩ := by
  have hnh := not_halted_1 l 0 []
  have hne := not_ask_1
  rw [OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.plain, emitOTM, TM.step, TM.halted, TM.move]

/-- **扫块轨迹**：从块头出发，走 `|ys|` 步，块全部读完，左边整块反转，
缓冲追加 `|ys|` 个 `true`。 -/
theorem emitRun_tail (ys : List Γ₅) (hnz : ∀ g ∈ ys, g ≠ 0) :
    ∀ (l : List Γ₅) (pre : List Bool),
      emitOTM.orun (fun _ => false) ys.length ⟨⟨⟨0, by decide⟩, l, ys.headD 0, ys.tail⟩, pre⟩ =
        ⟨⟨⟨0, by decide⟩, ys.reverse ++ l, 0, []⟩, pre ++ List.replicate ys.length true⟩ := by
  induction ys with
  | nil =>
    intro l pre
    simp [OTM.orun]
  | cons g t ih =>
    intro l pre
    simp only [List.headD_cons, List.tail_cons]
    have hg : g ≠ (0 : Γ₅) := hnz g (by simp)
    have htnz : ∀ h ∈ t, h ≠ 0 := fun h hh => hnz h (by simp [hh])
    have hone : emitOTM.orun (fun _ => false) 1 ⟨⟨⟨0, by decide⟩, l, g, t⟩, pre⟩ =
        ⟨⟨⟨0, by decide⟩, g :: l, t.headD 0, t.tail⟩, pre ++ [true]⟩ := by
      rw [show emitOTM.orun (fun _ => false) 1 ⟨⟨⟨0, by decide⟩, l, g, t⟩, pre⟩
          = emitOTM.ostep (fun _ => false) ⟨⟨⟨0, by decide⟩, l, g, t⟩, pre⟩ from rfl]
      exact ostep_scan hg l t pre
    have hlen : (g :: t).length = 1 + t.length := by
      rw [List.length_cons]; omega
    rw [hlen, OTM.orun_add, hone, ih htnz (g :: l) (pre ++ [true])]
    congr 1
    · rw [List.reverse_cons, List.append_assoc]; rfl
    · rw [List.append_assoc, show 1 + t.length = t.length + 1 from by omega,
        List.replicate_succ]; rfl

/-- **主结论**：块 `ys` 在带上（读头在块头、左边空白）→ 缓冲 `true^{|ys|} ++ [false]`，
进询问态。 -/
theorem emit_run (ys : List Γ₅) (hnz : ∀ g ∈ ys, g ≠ 0) (pre : List Bool) :
    emitOTM.orun (fun _ => false) (ys.length + 2)
        ⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ =
      ⟨⟨⟨2, by decide⟩, ys.reverse, 0, []⟩,
        pre ++ List.replicate ys.length true ++ [false]⟩ := by
  rw [OTM.orun_add, emitRun_tail ys hnz [] pre]
  simp only [List.append_nil]
  show emitOTM.ostep (fun _ => false)
      (emitOTM.ostep (fun _ => false)
        ⟨⟨⟨0, by decide⟩, ys.reverse, 0, []⟩, pre ++ List.replicate ys.length true⟩) = _
  rw [ostep_blank, ostep_sep, List.append_assoc]

/-- 询问态的**单步**：把缓冲交给 oracle。 -/
theorem ostep_ask (A : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (r : List Γ₅)
    (buf : List Bool) :
    emitOTM.ostep A ⟨⟨⟨2, by decide⟩, l, g, r⟩, buf⟩ =
      emitOTM.answer ⟨⟨⟨2, by decide⟩, l, g, r⟩, buf⟩ (A buf) := by
  have hnh : ¬ emitOTM.toTM.halted ⟨⟨2, by decide⟩, l, g, r⟩ := by
    intro h
    unfold TM.halted at h
    simp only [emitOTM] at h
    rcases h with h' | h'
    · exact absurd (congrArg Fin.val h') (by simp)
    · exact absurd (congrArg Fin.val h') (by simp)
  have hask : (⟨2, by decide⟩ : Fin 5) = emitOTM.ask := rfl
  rw [OTM.ostep, if_neg (by simpa using hnh), if_pos hask]

end EmitProof

end PvsNP
