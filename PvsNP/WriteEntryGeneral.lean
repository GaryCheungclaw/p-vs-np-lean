import PvsNP.WriteEntryFull

/-!
# L7cl · 通用 k 第五刀：写表项整段 `run`（`WriteEntryFull`）

交接卡：`CARD_L7cl_写入口通用.md`。审计对象 `WriteEntryFull.lean`
（`f899b4c` / `033b331` / `f6c6b71`，327 行）。只新增本文件，不改旧文件。

## 审计结论（先回答：`N` 自不自由）

**自由**，而且从来没有被钉成 `5(k+1)`。

- `writeEntryV3_run_gen` 的签名是
  `(k j v : ℕ) (hk : 1 ≤ k) (W : List Γ) (hw : W.length = j*(k+1)) …`，
  步数 `j*(k+1) + k + 1 + 1 + (k+1)`。`j` 与 `k` 都是自由参数；只有
  `j = 5` 时才出现 `5(k+1)+k`，且仍带 `+k`，不是 `5(k+1)`。
- 表项版 `writeEntryV3_run` 只是把 `j` 特化成 `fs₁.length`：
  `N = fs₁.length*(k+1) + k`，同样不是 `5(k+1)`。
- 证明内部没有把 `k = 1` 代进去（无 `norm_num` / `decide`），只有
  `hk : 1 ≤ k` 的定义域下限：`k = 0` 时 `blkΓ k v = []`，写位机无位可写。

### `N` 的形状为什么必须带几何约束

`N` 不是任意自然数，而是 `N = |W| + k` 且 `|W| ≡ 0 (mod k+1)`：
跳段机先吃掉 `j` 个整格（每格 `k+1` 个符号），再走 `k` 步穿过第 `j` 格的
`k` 个位，正好停在格尾 `sep` 上；随后写位机从 `sep` 左移 `k` 位写回低位。
若 `|W|` 不是整格数，读头会停在格中间，写 `k` 位就覆错位。
所以 `N` 的形状是**语义必需**（带面几何），不是可以随便放开的证明约束；
能自由的是 `j`（任意多项）与 `k`（任意 `≥ 1`）。

## 本文件内容

- §1 步数函数 `skipCount` / `writeSteps` 及闭式 `(j+2)(k+1)+1`；
- §2 `writeEntryV3_run_general`：步数显式写成 `N + 1 + 1 + (k+1)`，
  附 `hN : N = skipCount k j`（零重证，直接引用 `_gen`）；
- §3 `setAt` 与 `fieldTape_setAt_general`：三段式 `前段 ++ 新格 ++ 后段`
  的通用 `k` 形态（`setAt` 是任意位置替换，不受 `k` 影响）；
- §4 `W ++ blkΓ k o` 形态：任意整格长度 `j*(k+1)` 的前缀 `W` 都行；
- §5 数字回归（`k = 1/2/3` 的步数 + `decide` 小例）。

判据：零 `sorry` / `admit` / 新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteEntryGeneral

open PvsNP.TapeV3 PvsNP.SeqTM PvsNP.WriteEntryV3TM

abbrev Γ : Type := Option V3Sym

/-! ## 1. 步数函数与闭式 -/

/-- 跳段步数：`j` 个整格（每格 `k+1`）+ 第 `j` 格的 `k` 个位。 -/
abbrev skipCount (k j : ℕ) : ℕ := j * (k + 1) + k

/-- 整段写项步数：跳 `skipCount`+1（收尾）+ 交接 1 + 写 `k` 位（`k+1`）。 -/
abbrev writeSteps (k j : ℕ) : ℕ := skipCount k j + 1 + 1 + (k + 1)

/-- 闭式：`(j+2)(k+1)+1`，系数只依赖格数与格宽。 -/
theorem writeSteps_closed (k j : ℕ) : writeSteps k j = (j + 2) * (k + 1) + 1 := by
  show j * (k + 1) + k + 1 + 1 + (k + 1) = (j + 2) * (k + 1) + 1
  ring

/-- 步数不随 `k` 钉死：`k` 出现在 `skipCount` 与末段两侧。 -/
theorem writeSteps_eq (k j : ℕ) :
    writeSteps k j = j * (k + 1) + k + 1 + 1 + (k + 1) := rfl

/-! ## 2. 整段 run，`N` 显式 -/

/-- **通用整段 run 定理**：`N = j*(k+1)+k` 时恰好 `N+1+1+(k+1)` 步。
零重证，直接引用 `WriteEntryFull.writeEntryV3_run_gen`；
`W` 只需长度 `j*(k+1)`、符号都好，不必是具体的 `fieldTape`。 -/
theorem writeEntryV3_run_general (k j v N : ℕ) (hk : 1 ≤ k)
    (hN : N = skipCount k j) (W : List Γ) (hw : W.length = j * (k + 1))
    (o : ℕ) (L₀ R : List Γ)
    (hgoodW : ∀ x ∈ W ++ WriteEntryRun.blkΓ k o,
      x ≠ none ∧ x ≠ some V3Sym.endSt) :
    (writeEntryV3TM k j v).run (N + 1 + 1 + (k + 1))
      ⟨Sum.inl (SkipN.skipTM (skipCount k j)).start, L₀,
        (W ++ WriteEntryRun.blkΓ k o).headD none,
        (W ++ WriteEntryRun.blkΓ k o).tail ++ some V3Sym.sep :: R⟩
    = ⟨Sum.inr (accS k),
        W.reverse ++ L₀,
        some (V3Sym.b (v % 2)),
        (WriteEntryRun.blkΓ k v).tail ++ some V3Sym.sep :: R⟩ := by
  subst hN
  exact WriteEntryFull.writeEntryV3_run_gen k j v hk W hw o L₀ R hgoodW

/-! ## 3. 任意位置替换与三段式通用形态 -/

/-- 列表第 `j` 项改成 `v`（越界时在头/尾安全退化）。 -/
def setAt : List ℕ → ℕ → ℕ → List ℕ
  | [], _, v => [v]
  | _ :: t, 0, v => v :: t
  | a :: t, j + 1, v => a :: setAt t j v

/-- 三段式的「第 `j` 项」引理：
`setAt (fs₁ ++ x :: fs₂) fs₁.length v = fs₁ ++ v :: fs₂`。 -/
theorem setAt_append (fs₁ fs₂ : List ℕ) (x v : ℕ) :
    setAt (fs₁ ++ x :: fs₂) fs₁.length v = fs₁ ++ v :: fs₂ := by
  induction fs₁ with
  | nil => rfl
  | cons a t ih => simp [setAt, ih]

/-- 替换只动一个位置：长度不变。 -/
theorem setAt_length (fs : List ℕ) (j v : ℕ) (hj : j < fs.length) :
    (setAt fs j v).length = fs.length := by
  induction fs generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => rfl
    | succ j =>
      show (setAt t j v).length + 1 = t.length + 1
      rw [ih j (by simpa using hj)]

/-- **带面形态（通用 `k`）**：跑完后整条带子 = 前段不变 ++ 新第 `j` 格 ++ 后段不变，
其中新第 `j` 格由 `setAt` 给出，`fs₂` 与尾段 `R` 原样保留。 -/
theorem fieldTape_setAt_general (k v o : ℕ) (hk : 1 ≤ k)
    (fs₁ fs₂ : List ℕ) (L₀ R : List Γ) :
    let c := (writeEntryV3TM k fs₁.length v).run
        (skipCount k fs₁.length + 1 + 1 + (k + 1))
      ⟨Sum.inl (SkipN.skipTM (skipCount k fs₁.length)).start, L₀,
        (List.map some (fieldTape k fs₁) ++ WriteEntryRun.blkΓ k o).headD none,
        (List.map some (fieldTape k fs₁) ++ WriteEntryRun.blkΓ k o).tail ++
          some V3Sym.sep :: (List.map some (fieldTape k fs₂) ++ R)⟩
    c.left.reverse ++ c.head :: c.right
      = L₀.reverse ++
        List.map some (fieldTape k (setAt (fs₁ ++ o :: fs₂) fs₁.length v)) ++ R := by
  intro c
  have h := WriteEntryFull.writeEntryV3_tape k v hk fs₁ fs₂ o L₀ R
  simpa only [setAt_append fs₁ fs₂ o v] using h

/-! ## 4. `W ++ blkΓ k o` 形态的通用性 -/

/-- 任何 `fieldTape k fs` 的 `some` 提升长度都是 `|fs|*(k+1)`：
整格前缀 `W` 可以取任意多项。 -/
theorem W_of_fieldTape (k : ℕ) (fs : List ℕ) :
    (List.map some (fieldTape k fs)).length = fs.length * (k + 1) := by
  simp [WriteEntryFull.fieldTape_length]

/-- 整格前缀 `W` 的符号条件由 `good_fieldTape` / `good_blkΓ` 拼装给出，
对任意 `k`（无需 `k ≥ 1`）。 -/
theorem goodW_fieldTape (k : ℕ) (fs : List ℕ) (o : ℕ) :
    ∀ x ∈ List.map some (fieldTape k fs) ++ WriteEntryRun.blkΓ k o,
      x ≠ none ∧ x ≠ some V3Sym.endSt :=
  WriteEntryFull.good_append (WriteEntryFull.good_fieldTape k fs)
    (WriteEntryFull.good_blkΓ k o)

/-- 表项版整段定理（`j = fs₁.length`），步数仍显式含 `k`。 -/
theorem writeEntryV3_field_general (k v : ℕ) (hk : 1 ≤ k)
    (fs₁ fs₂ : List ℕ) (o : ℕ) (L₀ R : List Γ) :
    (writeEntryV3TM k fs₁.length v).run
        (skipCount k fs₁.length + 1 + 1 + (k + 1))
      ⟨Sum.inl (SkipN.skipTM (skipCount k fs₁.length)).start, L₀,
        (List.map some (fieldTape k fs₁) ++ WriteEntryRun.blkΓ k o).headD none,
        (List.map some (fieldTape k fs₁) ++ WriteEntryRun.blkΓ k o).tail ++
          some V3Sym.sep :: (List.map some (fieldTape k fs₂) ++ R)⟩
    = ⟨Sum.inr (accS k),
        (List.map some (fieldTape k fs₁)).reverse ++ L₀,
        some (V3Sym.b (v % 2)),
        (WriteEntryRun.blkΓ k v).tail ++ some V3Sym.sep ::
          (List.map some (fieldTape k fs₂) ++ R)⟩ := by
  exact WriteEntryFull.writeEntryV3_run k v hk fs₁ fs₂ o L₀ R

/-! ## 5. 数字回归 -/

/-- `k = 1, j = 1`：`j(k+1)+k+1+1+(k+1) = 2+1+1+1+2 = 7`，闭式 `3*2+1 = 7`。 -/
example : writeSteps 1 1 = 7 := by decide

/-- `k = 2, j = 2`：`2*3+2+1+1+3 = 13`，与旧 `decide` 小例一致。 -/
example : writeSteps 2 2 = 13 := by decide

/-- `k = 3, j = 2`：`2*4+3+1+1+4 = 17`。 -/
example : writeSteps 3 2 = 17 := by decide

/-- `j = 5` 也不是 `5(k+1)`，而是 `5(k+1)+k`。 -/
example : skipCount 3 5 = 5 * (3 + 1) + 3 := by decide

/-- `k = 3` 的写入小例：13 步后带面恰为改过的字段面（`[0,7] → [0,5]`）。 -/
example :
    let c := (writeEntryV3TM 3 1 5).run 13
      (PvsNP.WriteEntryV3TM.mk _ (writeEntryV3TM 3 1 5).start
        (List.map some (fieldTape 3 [0, 7])))
    c.left.reverse ++ c.head :: c.right = List.map some (fieldTape 3 [0, 5]) := by
  decide

end WriteEntryGeneral
end PvsNP

#print axioms PvsNP.WriteEntryGeneral.writeSteps_closed
#print axioms PvsNP.WriteEntryGeneral.writeEntryV3_run_general
#print axioms PvsNP.WriteEntryGeneral.setAt_append
#print axioms PvsNP.WriteEntryGeneral.setAt_length
#print axioms PvsNP.WriteEntryGeneral.fieldTape_setAt_general
#print axioms PvsNP.WriteEntryGeneral.writeEntryV3_field_general
