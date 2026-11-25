import PvsNP.EmitOTM

/-!
# pad 查询缓冲机（brick 8b）：带上一元块 → 完整查询缓冲

`padChainTM` 跑完，读头**停在块里的某个地方**（不一定在块头）。oracle 只看缓冲，
所以得先把读头摆到块头，再逐格发位。

一台机器两个阶段（`Fin 7`）：

1. 状态 `0` **一路左走**（不产位），撞到空白 → 状态 `1`；状态 `1` 右移一格停在块头
2. 状态 `2` **逐格右走发 `true`**，撞空白 → 状态 `3` 补一个 `false` 分隔符 → 状态 `4` 询问

缓冲长度 = 块长（与步数无关）——这是 pad 保持 poly 的命门。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 带子块 → 查询缓冲（回卷 + 逐格发射 + 分隔符 + 询问）。 -/
def padQueryOTM : OTM (Fin 7) Γ₅ where
  start := ⟨0, by decide⟩
  accept := ⟨5, by decide⟩
  reject := ⟨6, by decide⟩
  ask := ⟨4, by decide⟩
  yes := ⟨5, by decide⟩
  no := ⟨6, by decide⟩
  blank := 0
  inp := fun b => if b then c1 else 0
  wr := fun q g =>
    if q.val = 2 then (if g = (0 : Γ₅) then none else some true)
    else if q.val = 3 then some false
    else none
  δ := fun q g =>
    if q.val = 0 then
      if g = (0 : Γ₅) then (⟨1, by decide⟩, g, Dir.stay) else (⟨0, by decide⟩, g, Dir.left)
    else if q.val = 1 then (⟨2, by decide⟩, g, Dir.right)
    else if q.val = 2 then
      if g = (0 : Γ₅) then (⟨3, by decide⟩, g, Dir.stay) else (⟨2, by decide⟩, g, Dir.right)
    else if q.val = 3 then (⟨4, by decide⟩, g, Dir.stay)
    else (q, g, Dir.stay)

namespace PadQueryProof

variable (A : List Bool → Bool)

theorem not_halted (k : ℕ) (hk : k < 5) (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    ¬ padQueryOTM.toTM.halted ⟨⟨k, by omega⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  simp only [padQueryOTM] at h
  rcases h with h' | h'
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega

theorem not_ask (k : ℕ) (hk : k < 4) : (⟨k, by omega⟩ : Fin 7) ≠ padQueryOTM.ask := by
  intro h
  have := congrArg Fin.val h
  simp only [padQueryOTM] at this
  omega

/-- 左走一步（左边还有格子）。 -/
theorem ostep_left_cons (b : Γ₅) (l' : List Γ₅) {g : Γ₅} (hg : g ≠ 0)
    (r : List Γ₅) (buf : List Bool) :
    padQueryOTM.orun A 1 ⟨⟨⟨0, by decide⟩, b :: l', g, r⟩, buf⟩ =
      ⟨⟨⟨0, by decide⟩, l', b, g :: r⟩, buf⟩ := by
  have hnh := not_halted 0 (by decide) (b :: l') g r
  have hne := not_ask 0 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, padQueryOTM, TM.step, TM.halted, TM.move, hg]

/-- 左走一步（左边空了：走出一格空白，符号留在右边）。 -/
theorem ostep_left_nil {g : Γ₅} (hg : g ≠ 0) (r : List Γ₅) (buf : List Bool) :
    padQueryOTM.orun A 1 ⟨⟨⟨0, by decide⟩, [], g, r⟩, buf⟩ =
      ⟨⟨⟨0, by decide⟩, [], 0, g :: r⟩, buf⟩ := by
  have hnh := not_halted 0 (by decide) [] g r
  have hne := not_ask 0 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, padQueryOTM, TM.step, TM.halted, TM.move, hg]

/-- 左走到空白后的停步。 -/
theorem ostep_stop (l : List Γ₅) (r : List Γ₅) (buf : List Bool) :
    padQueryOTM.orun A 1 ⟨⟨⟨0, by decide⟩, l, 0, r⟩, buf⟩ =
      ⟨⟨⟨1, by decide⟩, l, 0, r⟩, buf⟩ := by
  have hnh := not_halted 0 (by decide) l 0 r
  have hne := not_ask 0 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, padQueryOTM, TM.step, TM.halted, TM.move]

/-- 回卷段：从块内任意位置走到块头（读头在块头、左边空白、状态 `2`）。 -/
theorem rw_run (l : List Γ₅) (hnz : ∀ h ∈ l, h ≠ 0) {g : Γ₅} (hg : g ≠ 0)
    (r : List Γ₅) (buf : List Bool) :
    padQueryOTM.orun A (l.length + 2) ⟨⟨⟨0, by decide⟩, l, g, r⟩, buf⟩ =
      ⟨⟨⟨1, by decide⟩, [], 0, l.reverse ++ g :: r⟩, buf⟩ := by
  induction l generalizing g r with
  | nil =>
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from rfl, OTM.orun_add,
      ostep_left_nil A hg r buf, ostep_stop A [] (g :: r) buf]
    simp
  | cons b l' ih =>
    have hbnz : b ≠ 0 := hnz b (by simp)
    have htnz : ∀ h ∈ l', h ≠ 0 := fun h hh => hnz h (by simp [hh])
    rw [show (b :: l').length + 2 = 1 + (l'.length + 2) from by
        rw [List.length_cons]; omega,
      OTM.orun_add, ostep_left_cons A b l' hg r buf, ih htnz (g := b) hbnz (g :: r)]
    congr 1
    simp [List.reverse_cons, List.append_assoc]

/-- 起始步：右移一格停在块头（左边多出一格空白）。 -/
theorem ostep_begin (ys : List Γ₅) (buf : List Bool) :
    padQueryOTM.orun A 1 ⟨⟨⟨1, by decide⟩, [], 0, ys⟩, buf⟩ =
      ⟨⟨⟨2, by decide⟩, [0], ys.headD 0, ys.tail⟩, buf⟩ := by
  have hnh := not_halted 1 (by decide) [] 0 ys
  have hne := not_ask 1 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, padQueryOTM, TM.step, TM.halted, TM.move]
  cases ys <;> rfl

/-- 发射段单步：非空格 → 发 `true`、右移。 -/
theorem ostep_scan {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅) (buf : List Bool) :
    padQueryOTM.orun A 1 ⟨⟨⟨2, by decide⟩, l, g, r⟩, buf⟩ =
      ⟨⟨⟨2, by decide⟩, g :: l, r.headD 0, r.tail⟩, buf ++ [true]⟩ := by
  have hnh := not_halted 2 (by decide) l g r
  have hne := not_ask 2 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, padQueryOTM, TM.step, TM.halted, TM.move, hg]
  cases r <;> rfl

/-- 发射段：`ys` 全读完，缓冲追加 `|ys|` 个 `true`。 -/
theorem scan_run (ys : List Γ₅) (hnz : ∀ g ∈ ys, g ≠ 0) :
    ∀ (l : List Γ₅) (pre : List Bool),
      padQueryOTM.orun A ys.length ⟨⟨⟨2, by decide⟩, l, ys.headD 0, ys.tail⟩, pre⟩ =
        ⟨⟨⟨2, by decide⟩, ys.reverse ++ l, 0, []⟩,
          pre ++ List.replicate ys.length true⟩ := by
  induction ys with
  | nil => intro l pre; simp [OTM.orun]
  | cons g t ih =>
    intro l pre
    simp only [List.headD_cons, List.tail_cons]
    have hg : g ≠ (0 : Γ₅) := hnz g (by simp)
    have htnz : ∀ h ∈ t, h ≠ 0 := fun h hh => hnz h (by simp [hh])
    rw [show (g :: t).length = 1 + t.length from by rw [List.length_cons]; omega,
      OTM.orun_add, ostep_scan A hg l t pre, ih htnz (g :: l) (pre ++ [true])]
    congr 1
    · rw [List.reverse_cons, List.append_assoc]; rfl
    · rw [List.append_assoc, show 1 + t.length = t.length + 1 from by omega,
        List.replicate_succ]; rfl

/-- 扫完块：见空白 → 进分隔符态。 -/
theorem ostep_scan_blank (l : List Γ₅) (buf : List Bool) :
    padQueryOTM.orun A 1 ⟨⟨⟨2, by decide⟩, l, 0, []⟩, buf⟩ =
      ⟨⟨⟨3, by decide⟩, l, 0, []⟩, buf⟩ := by
  have hnh := not_halted 2 (by decide) l 0 []
  have hne := not_ask 2 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, padQueryOTM, TM.step, TM.halted, TM.move]

/-- 分隔符：补 `false`，进询问态。 -/
theorem ostep_sep (l : List Γ₅) (buf : List Bool) :
    padQueryOTM.orun A 1 ⟨⟨⟨3, by decide⟩, l, 0, []⟩, buf⟩ =
      ⟨⟨⟨4, by decide⟩, l, 0, []⟩, buf ++ [false]⟩ := by
  have hnh := not_halted 3 (by decide) l 0 []
  have hne := not_ask 3 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, padQueryOTM, TM.step, TM.halted, TM.move]

/-- **主结论**：带上一段连续非空白块（读头在其中任意位置）→ 缓冲
`true^{块长} ++ [false]`，状态 = 询问。 -/
theorem padQuery_run (l : List Γ₅) (hnzl : ∀ h ∈ l, h ≠ 0) {g : Γ₅} (hg : g ≠ 0)
    (r : List Γ₅) (hnzr : ∀ h ∈ r, h ≠ 0) (pre : List Bool) :
    padQueryOTM.orun A
        ((l.length + 2) + (1 + ((l.reverse ++ g :: r).length + (1 + 1))))
        ⟨⟨⟨0, by decide⟩, l, g, r⟩, pre⟩ =
      ⟨⟨⟨4, by decide⟩, (l.reverse ++ g :: r).reverse ++ [0], 0, []⟩,
        pre ++ List.replicate (l.length + 1 + r.length) true ++ [false]⟩ := by
  have hblock : ∀ h ∈ l.reverse ++ g :: r, h ≠ 0 := by
    intro h hh
    simp only [List.reverse_append, List.mem_append, List.mem_reverse, List.mem_cons,
      List.not_mem_nil, or_false] at hh
    rcases hh with hh | rfl | hh
    · exact hnzl h hh
    · exact hg
    · exact hnzr h hh
  have h1 := rw_run A l hnzl hg r pre
  have h2 := ostep_begin A (l.reverse ++ g :: r) pre
  have h3 := scan_run A (l.reverse ++ g :: r) hblock [0] pre
  have h4 := ostep_scan_blank A ((l.reverse ++ g :: r).reverse ++ [0])
    (pre ++ List.replicate (l.reverse ++ g :: r).length true)
  have h5 := ostep_sep A ((l.reverse ++ g :: r).reverse ++ [0])
    (pre ++ List.replicate (l.reverse ++ g :: r).length true)
  rw [OTM.orun_add, h1, OTM.orun_add, h2, OTM.orun_add, h3, OTM.orun_add, h4, h5]
  rw [show (l.reverse ++ g :: r).length = l.length + 1 + r.length from by
    rw [List.length_append, List.length_reverse, List.length_cons]; omega]

end PadQueryProof

end PvsNP
