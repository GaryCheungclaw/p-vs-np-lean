import PvsNP.EatBlank

/-!
# L7bs · 分层模拟契约落成代码（`Seg` / 接缝 / 链）

依据 `CONTRACT_LAYERED_SIM.md` §4 选 ②：T 段归纳（定理层分层链）。
只做结构，不造机器。微段 `Leg` 仍归 `StepTMV2Run`（以子机 accept 收尾，配 48 步）；
本文件定义宏段 `Seg`（`M.run n c = c'` 等式，配 57 / 71 这类不以 accept 收尾的段）。

接缝两种，**方向不同**：
* 逐字（`exit = entry`）→ 可继续往右拼，可传递（`trans_same` / `chain`）；
* 带等价 `TapeBlankEq`（`EatBlank.lean`）→ **单向**：结论只能是 `TapeBlankEq`，
  不能还原成等式再喂下游腿（`trans_blank`）。
-/

set_option autoImplicit false

namespace PvsNP
namespace LayeredSim

open PvsNP (TM Cfg)

variable {Q : Type} [DecidableEq Q] {Γ : Type} [DecidableEq Γ]

/-! ## 1. 宏段 `Seg` -/

/-- 一段：机器 `M` 从 `entry` 跑 `n` 步恰落到 `exit`（宏段，不要求 accept 收尾）。 -/
structure Seg (M : TM Q Γ) where
  n : ℕ
  entry : Cfg Q Γ
  exit : Cfg Q Γ
  run_eq : M.run n entry = exit

/-! ## 2. 接缝之逐字：等式 -/

/-- 逐字接缝的传递：`A.exit = B.entry` 时拼成一段，步数相加。 -/
def Seg.trans_same (M : TM Q Γ) (A B : Seg M) (h : A.exit = B.entry) : Seg M where
  n := A.n + B.n
  entry := A.entry
  exit := B.exit
  run_eq := by rw [TM.run_add, A.run_eq, h, B.run_eq]

/-! ## 3. 接缝之带等价：`TapeBlankEq`（单向） -/

section Blank

open PvsNP.RoundFull (TapeBlankEq tapeBlankEq_refl tapeBlankEq_trans)

/-- 「机器不看远端空白」：单步保持带等价（接缝过闸 2 的机器层前提）。 -/
def StepRespects (M : TM Q PvsNP.RoundFull.RG) : Prop :=
  ∀ c c' : Cfg Q PvsNP.RoundFull.RG, TapeBlankEq c c' →
    TapeBlankEq (M.step c) (M.step c')

/-- 单步保持 ⇒ 任意步保持（对 `n` 归纳）。 -/
theorem run_respects (M : TM Q PvsNP.RoundFull.RG) (hM : StepRespects M) :
    ∀ (n : ℕ) (c c' : Cfg Q PvsNP.RoundFull.RG),
      TapeBlankEq c c' → TapeBlankEq (M.run n c) (M.run n c')
  | 0, _c, _c', h => h
  | n + 1, _c, _c', h => run_respects M hM n _ _ (hM _ _ h)

/-- 带等价接缝的传递。⚠️ **单向**：结论只是 `TapeBlankEq`，不可还原为等式。 -/
theorem Seg.trans_blank (M : TM Q PvsNP.RoundFull.RG) (hM : StepRespects M)
    (A B : Seg M) (h : TapeBlankEq A.exit B.entry) :
    TapeBlankEq (M.run (A.n + B.n) A.entry) B.exit := by
  have h1 : TapeBlankEq (M.run (A.n + B.n) A.entry) (M.run B.n A.exit) := by
    rw [TM.run_add, A.run_eq]; exact tapeBlankEq_refl _
  have h2 : TapeBlankEq (M.run B.n A.exit) (M.run B.n B.entry) :=
    run_respects M hM B.n _ _ h
  have h3 : TapeBlankEq (M.run B.n B.entry) B.exit := by
    rw [B.run_eq]; exact tapeBlankEq_refl _
  exact tapeBlankEq_trans h1 (tapeBlankEq_trans h2 h3)

end Blank

/-! ## 4. 链：`[s₁, s₂, …]` 逐字折叠（断缝返回 `none`） -/

/-- 折链：逐段检查接缝；接缝断则 `none`。空表无段，也是 `none`。 -/
def Seg.chain (M : TM Q Γ) : List (Seg M) → Option (Seg M)
  | [] => none
  | [s] => some s
  | s :: t :: rest =>
    (Seg.chain M (t :: rest)).bind fun u =>
      if h : s.exit = u.entry then some (Seg.trans_same M s u h) else none

/-- 两段链上的折叠等式（`chain` 的定义性展开）。 -/
theorem Seg.chain_two (M : TM Q Γ) (s t : Seg M) (h : s.exit = t.entry) :
    Seg.chain M [s, t] = some (Seg.trans_same M s t h) := by
  simp [Seg.chain, h]

/-! ## 5. 小测：71 = 57 + 14 两腿可表达 -/

/-- 两腿实例（机器/构型任意）：折出的段步数 = 57 + 14，即契约能表达 71 那条链。 -/
example (M : TM Q Γ) (c : Cfg Q Γ) :
    (Seg.chain M
      [⟨57, c, M.run 57 c, rfl⟩, ⟨14, M.run 57 c, M.run 14 (M.run 57 c), rfl⟩]).map (·.n)
      = some (57 + 14) := by
  simp [Seg.chain, Seg.trans_same]

end LayeredSim
end PvsNP
