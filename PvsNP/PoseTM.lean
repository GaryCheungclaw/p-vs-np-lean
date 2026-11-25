import PvsNP.OCat

/-!
# 接缝适配器：把六块砖的「落位姿势」对上

砖与砖之间不是直接能接的：每块砖跑完，读头停在的格子不同。缺口一共三处（另两处已自然吻合）：

| 接缝 | 前一块的落点 | 后一块要的起点 | 适配 |
|---|---|---|---|
| emit → bitsEmit | 读头在块右边那一格**空白**上 | 读头必须在**块内非空格**上 | `stepLOTM`：左移一格就交接 |
| bitsEmit → prep | 同上（读头在块右空白） | 读头在块的**最左格**、左边空 | `rwToStartOTM`：回卷到块头，再右移一格停在块首 |
| prep → pad | `1^n # _`（读头在 `#` 右边的空白） | 一模一样 | 直接接 |
| pad → padQuery | 已补（见 `PvsNP/Chain3.lean` 的 `pad_run_shape`：左空、读头空白、右边一整块非空白） | 读头在块内非空格 | `padQuery_run_blank`：从块左那格空白进去 |
| padQuery → tagEmit | 块右空白 | 不动带子 | 直接接 |

另有一个细节：`rwToStartOTM` 右移上块首时会把脚下那格空白推到**左表**，所以交给 `prep`
时是 `left = [0]` 而不是 `[]`。`prep_run_one_blank` 就是给这种落位用的（`prep` 自己
第一步本来就要左移一格写 `cH`，多一格空白完全无害）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-! ## 一格左移适配器 -/

/-- 左移一格就交接：`0` 左移进 `1`（= 询问态 = 交接点），`1` 停机。 -/
def stepLOTM : OTM (Fin 2) Γ₅ where
  start := ⟨0, by decide⟩
  accept := ⟨1, by decide⟩
  reject := ⟨1, by decide⟩
  ask := ⟨1, by decide⟩
  yes := ⟨1, by decide⟩
  no := ⟨1, by decide⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  wr := fun _ _ => none
  δ := fun q g => if q.val = 0 then (⟨1, by decide⟩, g, Dir.left) else (q, g, Dir.stay)

/-! ## 回卷到块首的适配器 -/

/-- 回卷到块首：`0` 一路左走，撞空白后 `1` 右移一格停在块首、进 `2`（= 询问态 = 交接点）。 -/
def rwToStartOTM : OTM (Fin 3) Γ₅ where
  start := ⟨0, by decide⟩
  accept := ⟨2, by decide⟩
  reject := ⟨2, by decide⟩
  ask := ⟨2, by decide⟩
  yes := ⟨2, by decide⟩
  no := ⟨2, by decide⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  wr := fun _ _ => none
  δ := fun q g =>
    if q.val = 0 then
      if g = (0 : Γ₅) then (⟨1, by decide⟩, g, Dir.stay) else (⟨0, by decide⟩, g, Dir.left)
    else if q.val = 1 then (⟨2, by decide⟩, g, Dir.right)
    else (q, g, Dir.stay)

namespace PoseProof

variable (A : List Bool → Bool)

/-! ### `stepLOTM` -/

theorem stepL_not_halted (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    ¬ stepLOTM.toTM.halted ⟨⟨0, by decide⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  simp only [stepLOTM] at h
  rcases h with h' | h' <;> exact absurd (congrArg Fin.val h') (by simp)

theorem stepL_not_ask : (⟨0, by decide⟩ : Fin 2) ≠ stepLOTM.ask := by
  intro h; exact absurd (congrArg Fin.val h) (by simp [stepLOTM])

/-- **左移一步**：读头左移一格、状态进交接态，缓冲不动。 -/
theorem stepL_run (l : List Γ₅) (a : Γ₅) (r : List Γ₅) (buf : List Bool) :
    stepLOTM.orun A 1 ⟨⟨⟨0, by decide⟩, l, a, r⟩, buf⟩ =
      ⟨⟨⟨1, by decide⟩, l.tail, l.headD 0, a :: r⟩, buf⟩ := by
  have hnh := stepL_not_halted l a r
  have hne := stepL_not_ask
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp only [OTM.plain]
  cases l <;> simp [OTM.orun, stepLOTM, TM.step, TM.halted, TM.move]

/-! ### `rwToStartOTM` -/

theorem rw_not_halted (k : ℕ) (hk : k < 2) (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    ¬ rwToStartOTM.toTM.halted ⟨⟨k, by omega⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  simp only [rwToStartOTM] at h
  rcases h with h' | h'
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega

theorem rw_not_ask (k : ℕ) (hk : k < 2) : (⟨k, by omega⟩ : Fin 3) ≠ rwToStartOTM.ask := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_mk] at hv
  simp [rwToStartOTM] at hv
  omega

/-- 左走一步（左边还有格子）。 -/
theorem rw_left_cons (b : Γ₅) (l' : List Γ₅) {g : Γ₅} (hg : g ≠ 0)
    (r : List Γ₅) (buf : List Bool) :
    rwToStartOTM.orun A 1 ⟨⟨⟨0, by decide⟩, b :: l', g, r⟩, buf⟩ =
      ⟨⟨⟨0, by decide⟩, l', b, g :: r⟩, buf⟩ := by
  have hnh := rw_not_halted 0 (by decide) (b :: l') g r
  have hne := rw_not_ask 0 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, rwToStartOTM, TM.step, TM.halted, TM.move, hg]

/-- 左走一步（左边空了）。 -/
theorem rw_left_nil {g : Γ₅} (hg : g ≠ 0) (r : List Γ₅) (buf : List Bool) :
    rwToStartOTM.orun A 1 ⟨⟨⟨0, by decide⟩, [], g, r⟩, buf⟩ =
      ⟨⟨⟨0, by decide⟩, [], 0, g :: r⟩, buf⟩ := by
  have hnh := rw_not_halted 0 (by decide) [] g r
  have hne := rw_not_ask 0 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, rwToStartOTM, TM.step, TM.halted, TM.move, hg]

/-- 撞到空白：停步，进「右移」态。 -/
theorem rw_stop (l r : List Γ₅) (buf : List Bool) :
    rwToStartOTM.orun A 1 ⟨⟨⟨0, by decide⟩, l, 0, r⟩, buf⟩ =
      ⟨⟨⟨1, by decide⟩, l, 0, r⟩, buf⟩ := by
  have hnh := rw_not_halted 0 (by decide) l 0 r
  have hne := rw_not_ask 0 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, rwToStartOTM, TM.step, TM.halted, TM.move]

/-- **回卷段**：从块内任意位置回到块左空白（状态 `1`）。 -/
theorem rw_back (l : List Γ₅) (hnz : ∀ h ∈ l, h ≠ 0) {g : Γ₅} (hg : g ≠ 0)
    (r : List Γ₅) (buf : List Bool) :
    rwToStartOTM.orun A (l.length + 2) ⟨⟨⟨0, by decide⟩, l, g, r⟩, buf⟩ =
      ⟨⟨⟨1, by decide⟩, [], 0, l.reverse ++ g :: r⟩, buf⟩ := by
  induction l generalizing g r with
  | nil =>
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from rfl, OTM.orun_add,
      rw_left_nil A hg r buf, rw_stop A [] (g :: r) buf]
    simp
  | cons b l' ih =>
    have hbnz : b ≠ 0 := hnz b (by simp)
    have htnz : ∀ h ∈ l', h ≠ 0 := fun h hh => hnz h (by simp [hh])
    rw [show (b :: l').length + 2 = 1 + (l'.length + 2) from by
        rw [List.length_cons]; omega,
      OTM.orun_add, rw_left_cons A b l' hg r buf, ih htnz (g := b) hbnz (g :: r)]
    congr 1
    simp [List.reverse_cons, List.append_assoc]

/-- 右移一格按到块首。 -/
theorem rw_begin (ys : List Γ₅) (buf : List Bool) :
    rwToStartOTM.orun A 1 ⟨⟨⟨1, by decide⟩, [], 0, ys⟩, buf⟩ =
      ⟨⟨⟨2, by decide⟩, [0], ys.headD 0, ys.tail⟩, buf⟩ := by
  have hnh := rw_not_halted 1 (by decide) [] 0 ys
  have hne := rw_not_ask 1 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, rwToStartOTM, TM.step, TM.halted, TM.move]
  cases ys <;> rfl

/-- **主结论**：读头在块内非空格上 → 走 `(l.length + 3)` 步，读头停在块首、状态 = 交接态。
左表会多一格空白（右移时推过去的），`prep` 用 `prep_run_one_blank` 接。 -/
theorem rwToStart_run (l : List Γ₅) (hnz : ∀ h ∈ l, h ≠ 0) {g : Γ₅} (hg : g ≠ 0)
    (r : List Γ₅) (hnzr : ∀ h ∈ r, h ≠ 0) (buf : List Bool) :
    rwToStartOTM.orun A ((l.length + 2) + 1) ⟨⟨⟨0, by decide⟩, l, g, r⟩, buf⟩ =
      ⟨⟨⟨2, by decide⟩, [0], (l.reverse ++ g :: r).headD 0, (l.reverse ++ g :: r).tail⟩,
        buf⟩ := by
  rw [OTM.orun_add, rw_back A l hnz hg r buf, rw_begin A (l.reverse ++ g :: r) buf]

end PoseProof

/-! ## `prep` 的「左表多一格空白」变体 -/

namespace PrepProof

/-- 左移让位（左表多一格空白也算）：落点与 `step_left` 完全一样。 -/
theorem step_left_blank {g : Γ₅} (hg : g ≠ 0) (r : List Γ₅) :
    prepTM.run 1 ⟨⟨0, by decide⟩, [0], g, r⟩ = ⟨⟨1, by decide⟩, [], 0, g :: r⟩ := by
  have hnh := not_halted 0 (by decide) [0] g r
  simp [TM.run, TM.step, TM.halted, prepTM, TM.move, hnh, hg]

/-- 出块前的两步（左表多一格空白版）。 -/
theorem step_prep_blank {g : Γ₅} (hg : g ≠ 0) (r : List Γ₅) :
    prepTM.run 2 ⟨⟨0, by decide⟩, [0], g, r⟩ = ⟨⟨2, by decide⟩, [cH], g, r⟩ := by
  have h := TM.run_add (M := prepTM) 1 1 ⟨⟨0, by decide⟩, [0], g, r⟩
  rw [show (1 : ℕ) + 1 = 2 from rfl] at h
  rw [h, step_left_blank hg r]
  exact step_ch (g :: r)

/-- **主结论**：位块 `x`、左表多一格空白 → 一样得到 `# 1^{|x|} _`。 -/
theorem prep_run_one_blank (ys : List Γ₅) (hne : ys ≠ []) (hn : ∀ g ∈ ys, g ≠ 0) :
    ∃ k : ℕ, prepTM.run k ⟨⟨0, by decide⟩, [0], ys.headD 0, ys.tail⟩ =
      ⟨⟨3, by decide⟩, List.replicate ys.length c1 ++ [cH], 0, []⟩ := by
  cases ys with
  | nil => exact absurd rfl hne
  | cons g t =>
    have hg : g ≠ (0 : Γ₅) := hn g (by simp)
    have htnz : ∀ h ∈ t, h ≠ 0 := fun h hh => hn h (by simp [hh])
    simp only [List.headD_cons, List.tail_cons]
    refine ⟨(2 + (t.length + 1)) + 1, ?_⟩
    rw [TM.run_add (M := prepTM) (2 + (t.length + 1)) 1 _]
    have hmid : prepTM.run (2 + (t.length + 1)) ⟨⟨0, by decide⟩, [0], g, t⟩
        = ⟨⟨2, by decide⟩, List.replicate (t.length + 1) c1 ++ [cH], 0, []⟩ := by
      rw [TM.run_add (M := prepTM) 2 (t.length + 1) _, step_prep_blank hg t,
        show prepTM.run (t.length + 1) ⟨⟨2, by decide⟩, [cH], g, t⟩
            = ⟨⟨2, by decide⟩, List.replicate (t.length + 1) c1 ++ [cH], 0, []⟩
          from scan_run (g :: t) hn [cH]]
    rw [hmid, step_done]
    simp [List.length_cons]

end PrepProof

end PvsNP

#print axioms PvsNP.PoseProof.stepL_run
#print axioms PvsNP.PoseProof.rwToStart_run
#print axioms PvsNP.PrepProof.prep_run_one_blank
