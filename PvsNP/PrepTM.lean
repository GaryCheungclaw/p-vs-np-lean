import PvsNP.DupTM2

/-!
# 预处理机（A 路线砖 3）：把位块 x 摆成 pad 的输入

`padChainTM d`（`PvsNP/PadTM.lean`）的输入约定是：

    left = 1^n ++ [cH]    head = 0    right = []

即带子从左到右是 `# 1^n _`（`cH` 在最左，读头在块右的空白）。它把块长从 `n` 涨到 `≥ n^d`。

本文件的机器干前置整理，输入是 `x` 的位块（`c1`=true、`cX`=false，读头在块头、左边空白）：

1. 状态 `0`：左移一格（把 `cH` 的位置让出来）
2. 状态 `1`：在空白上写 `cH`，右移一格回到块头
3. 状态 `2`：逐格右扫，把每格**改写成 `c1`**（x 的原位就变成了 `1^n`，替身已经发进缓冲了）
4. 撞到空白 → 状态 `3`（停机态）

结论 `prep_run`：`x` 变成 `# 1^n _`，正好是 `padChainTM` 要的样子。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 预处理机：`x` → `# 1^n _`。 -/
def prepTM : TM (Fin 4) Γ₅ where
  start := ⟨0, by decide⟩
  accept := ⟨3, by decide⟩
  reject := ⟨3, by decide⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  δ := fun q g =>
    if q.val = 0 then
      if g = (0 : Γ₅) then (⟨3, by decide⟩, cH, Dir.right)
      else (⟨1, by decide⟩, g, Dir.left)
    else if q.val = 1 then (⟨2, by decide⟩, cH, Dir.right)
    else if q.val = 2 then
      if g = (0 : Γ₅) then (⟨3, by decide⟩, g, Dir.stay)
      else (⟨2, by decide⟩, c1, Dir.right)
    else (q, g, Dir.stay)

namespace PrepProof

theorem not_halted (k : ℕ) (hk : k < 3) (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    ¬ prepTM.halted ⟨⟨k, by omega⟩, l, g, r⟩ := by
  intro h
  unfold TM.halted at h
  simp only [prepTM] at h
  rcases h with h' | h'
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega

/-- 步骤 A：左移一格让位。 -/
theorem step_left {g : Γ₅} (hg : g ≠ 0) (r : List Γ₅) :
    prepTM.run 1 ⟨⟨0, by decide⟩, [], g, r⟩ = ⟨⟨1, by decide⟩, [], 0, g :: r⟩ := by
  have hnh := not_halted 0 (by decide) [] g r
  simp [TM.run, TM.step, TM.halted, prepTM, TM.move, hnh, hg]

/-- 步骤 B：空白上写 `cH` 并右移回块头。 -/
theorem step_ch (r : List Γ₅) :
    prepTM.run 1 ⟨⟨1, by decide⟩, [], 0, r⟩ =
      ⟨⟨2, by decide⟩, [cH], r.headD 0, r.tail⟩ := by
  have hnh := not_halted 1 (by decide) [] 0 r
  simp [TM.run, TM.step, TM.halted, prepTM, TM.move, hnh]
  cases r <;> rfl

/-- 出块前的两步合成：左移让位 + 写 `cH`。 -/
theorem step_prep {g : Γ₅} (hg : g ≠ 0) (r : List Γ₅) :
    prepTM.run 2 ⟨⟨0, by decide⟩, [], g, r⟩ = ⟨⟨2, by decide⟩, [cH], g, r⟩ := by
  have h := TM.run_add (M := prepTM) 1 1 ⟨⟨0, by decide⟩, [], g, r⟩
  rw [show (1 : ℕ) + 1 = 2 from rfl] at h
  rw [h, step_left hg r]
  exact step_ch (g :: r)

/-- 扫描段一步：非空格改写成 `c1` 并右移。 -/
theorem step_scan {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅) :
    prepTM.run 1 ⟨⟨2, by decide⟩, l, g, r⟩ =
      ⟨⟨2, by decide⟩, c1 :: l, r.headD 0, r.tail⟩ := by
  have hnh := not_halted 2 (by decide) l g r
  simp [TM.run, TM.step, TM.halted, prepTM, TM.move, hnh, hg]
  cases r <;> rfl

/-- 收尾一步：状态 `2` 见空白 → 停机。 -/
theorem step_done (l : List Γ₅) :
    prepTM.run 1 ⟨⟨2, by decide⟩, l, 0, []⟩ = ⟨⟨3, by decide⟩, l, 0, []⟩ := by
  have hnh := not_halted 2 (by decide) l 0 []
  simp [TM.run, TM.step, TM.halted, prepTM, TM.move, hnh]

/-- 空输入：直接写 `cH` 停机。 -/
theorem step_empty :
    prepTM.run 1 ⟨⟨0, by decide⟩, [], 0, []⟩ = ⟨⟨3, by decide⟩, [cH], 0, []⟩ := by
  have hnh := not_halted 0 (by decide) [] 0 []
  simp [TM.run, TM.step, TM.halted, prepTM, TM.move, hnh]

/-- 重复元组拼接的换序：`a^n ++ (a :: acc) = a^{n+1} ++ acc`。 -/
theorem replicate_cons_append (n : ℕ) (a : Γ₅) (acc : List Γ₅) :
    List.replicate n a ++ (a :: acc) = List.replicate (n + 1) a ++ acc := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- 扫描段：`ys` 全非空白 → 全改写成 `c1`。 -/
theorem scan_run (ys : List Γ₅) (hn : ∀ g ∈ ys, g ≠ 0) :
    ∀ (acc : List Γ₅),
      prepTM.run ys.length ⟨⟨2, by decide⟩, acc, ys.headD 0, ys.tail⟩ =
        ⟨⟨2, by decide⟩, List.replicate ys.length c1 ++ acc, 0, []⟩ := by
  induction ys with
  | nil => intro acc; simp [TM.run]
  | cons g t ih =>
    intro acc
    have hg : g ≠ (0 : Γ₅) := hn g (by simp)
    have htnz : ∀ h ∈ t, h ≠ 0 := fun h hh => hn h (by simp [hh])
    simp only [List.headD_cons, List.tail_cons]
    rw [show (g :: t).length = 1 + t.length from by rw [List.length_cons]; omega,
      TM.run_add, step_scan hg acc t,
      show prepTM.run t.length ⟨⟨2, by decide⟩, c1 :: acc, t.headD 0, t.tail⟩
          = ⟨⟨2, by decide⟩, List.replicate t.length c1 ++ (c1 :: acc), 0, []⟩
        from ih htnz (c1 :: acc)]
    rw [replicate_cons_append]
    simp [List.length_cons]
    omega

/-- 单元素的重复块末尾补一格 = 长度加一的重复块。 -/
theorem replicate_append_single (n : ℕ) :
    List.replicate n c1 ++ [c1] = List.replicate (n + 1) c1 := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- **主结论**：位块 `x` → `# 1^{|x|} _`（pad 的输入约定）。 -/
theorem prep_run (ys : List Γ₅) (hn : ∀ g ∈ ys, g ≠ 0) :
    ∃ k : ℕ, prepTM.run k ⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩ =
      ⟨⟨3, by decide⟩, List.replicate ys.length c1 ++ [cH], 0, []⟩ := by
  cases ys with
  | nil => exact ⟨1, step_empty⟩
  | cons g t =>
    have hg : g ≠ (0 : Γ₅) := hn g (by simp)
    have htnz : ∀ h ∈ t, h ≠ 0 := fun h hh => hn h (by simp [hh])
    simp only [List.headD_cons, List.tail_cons]
    refine ⟨(2 + (t.length + 1)) + 1, ?_⟩
    rw [TM.run_add (M := prepTM) (2 + (t.length + 1)) 1 _]
    have hmid : prepTM.run (2 + (t.length + 1)) ⟨⟨0, by decide⟩, [], g, t⟩
        = ⟨⟨2, by decide⟩, List.replicate (t.length + 1) c1 ++ [cH], 0, []⟩ := by
      rw [TM.run_add (M := prepTM) 2 (t.length + 1) _, step_prep hg t,
        show prepTM.run (t.length + 1) ⟨⟨2, by decide⟩, [cH], g, t⟩
            = ⟨⟨2, by decide⟩, List.replicate (t.length + 1) c1 ++ [cH], 0, []⟩
          from scan_run (g :: t) hn [cH]]
    rw [hmid, step_done]
    simp [List.length_cons]

end PrepProof

end PvsNP
