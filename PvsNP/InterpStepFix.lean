import PvsNP.InterpStep

/-!
# S2-N89 · 修 `InterpStep`：真·单步反例 + 读相位下界（下界半边）

对应 `CARD_S2-N89_修InterpStep.md` 与 `AUDIT6_InterpStep.md`。① `layout_grow_one_step`：
真的**单步**反例（`simStep` 一步让 `layout` 长度 `3 → 6`，破 `+2`）；② `scanL_state` +
`interpStep_read_no_early`（以及 `scanR` 同构版）：读/往返相位的**下界**。
③④ 在主文件 `InterpStep.lean` 内完成。
-/

namespace PvsNP
namespace InterpStep

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## ① 真的单步反例（审计 §B）

`SimCfg.state` 是**一元**块 `tick^state`（布局长度 `= state + 3 + |left| + |right|`），
`cEx` 让状态 `0` 一步跳到 `3`（`k=4`，规则 `(0,0) ↦ (3,0,stay)`），`layout` 长度 `3 → 6`。 -/

/-- 编码：`k=4`，唯一规则 `(0,0) ↦ (3,0,stay)`；`accept=1, reject=2` 使状态 `0` 非停机。 -/
def cEx : MachineCode where
  k := 4
  m := 2
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp0 := 0
  inp1 := 1
  rules := [⟨0, 0, 3, 0, 2⟩]

/-- **真·单步反例**：存在编码 `c` 与配置 `cfg`，`simStep` 走**一步**后 `layout` 长度
就超过 `|layout cfg| + 2`。（`decide` 机检：长度 `3 → 6`。） -/
theorem layout_grow_one_step :
    ∃ (c : MachineCode) (cfg : SimCfg),
      (TapeLayout.layout (c.simStep cfg)).length > (TapeLayout.layout cfg).length + 2 := by
  refine ⟨cEx, ⟨0, [], 0, []⟩, ?_⟩
  decide

/-! ## ② 读相位下界：`|left|+3` 步之前到不了 `turn`

`scanL` 给了上界等式；下界：走到一半时状态还停在 `.toLeft`（必须**读到** `sep` 才能切）。 -/

/-- **左扫中间态**：没走满 `bs.length + 1` 步，状态仍是 `.toLeft`
（`sep` 还没到，`δ` 的 `.toLeft` 分支切不到 `.turn`）。 -/
theorem scanL_state (bs : List Sym) (b : Sym) (tail r : List Sym)
    (hb : b ≠ Sym.sep) (hbs : ∀ x ∈ bs, x ≠ Sym.sep) (t : ℕ)
    (ht : t ≤ bs.length + 1) :
    (interpBase.run t ⟨Ctrl.toLeft, bs ++ Sym.sep :: tail, b, r⟩).state = Ctrl.toLeft := by
  induction bs generalizing b r t with
  | nil =>
      have ht1 : t ≤ 1 := by simpa using ht
      interval_cases t
      · rfl
      · simp [TM.run, toLeft_step_cons tail b Sym.sep r hb]
  | cons b' bs' ih =>
      cases t with
      | zero => rfl
      | succ t =>
          have hb' : b' ≠ Sym.sep := hbs b' (by simp)
          have hbs' : ∀ x ∈ bs', x ≠ Sym.sep := fun x hx => hbs x (by simp [hx])
          have ht' : t ≤ bs'.length + 1 := by
            have hlen : (b' :: bs').length = bs'.length + 1 := rfl
            omega
          rw [run_succ]
          rw [show interpBase.step ⟨Ctrl.toLeft, (b' :: bs') ++ Sym.sep :: tail, b, r⟩
                = ⟨Ctrl.toLeft, bs' ++ Sym.sep :: tail, b', b :: r⟩ from
              toLeft_step_cons (bs' ++ Sym.sep :: tail) b b' r hb]
          exact ih b' (b :: r) hb' hbs' t ht'

/-- **读相位下界**：`|left|+2` 步之内到不了 `.turn`（配 `interpStep_read_exact`，「恰好」名副其实）。 -/
theorem interpStep_read_no_early (c : MachineCode) (cfg : SimCfg) (t : ℕ)
    (ht : t ≤ cfg.left.length + 2) :
    (interpBase.run t (startCfg cfg)).state ≠ Ctrl.turn := by
  have hb : Sym.data cfg.head ≠ Sym.sep := data_ne_sep cfg.head
  have hbs : ∀ x ∈ Sym.mark :: (cfg.left.map Sym.data).reverse, x ≠ Sym.sep := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mark_ne_sep
    · exact map_data_ne_sep cfg.left x (List.mem_reverse.mp hx)
  have hst := scanL_state (Sym.mark :: (cfg.left.map Sym.data).reverse) (Sym.data cfg.head)
      (List.replicate cfg.state Sym.tick) (cfg.right.map Sym.data) hb hbs t
      (by simp; omega)
  have hstart : startCfg cfg = ⟨Ctrl.toLeft,
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
      Sym.data cfg.head, cfg.right.map Sym.data⟩ := rfl
  rw [hstart, hst]
  intro hc
  cases hc

/-! ### 右扫/往返的下界（同构于左扫） -/

/-- **右扫中间态**：没走满 `bs.length + 1` 步，状态仍是 `.toMark`（还没踩到 `mark`）。 -/
theorem scanR_state (l : List Sym) (b : Sym) (bs : List Sym) (tail : List Sym)
    (hb : b ≠ Sym.mark) (hbs : ∀ x ∈ bs, x ≠ Sym.mark) (t : ℕ)
    (ht : t ≤ bs.length + 1) :
    (interpBase.run t ⟨Ctrl.toMark, l, b, bs ++ Sym.mark :: tail⟩).state = Ctrl.toMark := by
  induction bs generalizing l b t with
  | nil =>
      have ht1 : t ≤ 1 := by simpa using ht
      interval_cases t
      · rfl
      · simp [TM.run, toMark_step_cons l b Sym.mark tail hb]
  | cons b' bs' ih =>
      cases t with
      | zero => rfl
      | succ t =>
          have hb' : b' ≠ Sym.mark := hbs b' (by simp)
          have hbs' : ∀ x ∈ bs', x ≠ Sym.mark := fun x hx => hbs x (by simp [hx])
          have ht' : t ≤ bs'.length + 1 := by
            have hlen : (b' :: bs').length = bs'.length + 1 := rfl
            omega
          rw [run_succ]
          rw [show interpBase.step ⟨Ctrl.toMark, l, b, (b' :: bs') ++ Sym.mark :: tail⟩
                = ⟨Ctrl.toMark, b :: l, b', bs' ++ Sym.mark :: tail⟩ from
              toMark_step_cons l b b' (bs' ++ Sym.mark :: tail) hb]
          exact ih (b :: l) b' hb' hbs' t ht'

/-- **从 `.turn` 出发的右扫**：`bs.length + 1` 步内状态不是 `.ready`
（`turn` 一步变 `toMark`，再扫 `bs` 还没到 `mark`）。 -/
theorem turnScan_no_ready (l : List Sym) (bs : List Sym) (tail : List Sym)
    (hbs : ∀ x ∈ bs, x ≠ Sym.mark) (t : ℕ) (ht : t ≤ bs.length + 1) :
    (interpBase.run t ⟨Ctrl.turn, l, Sym.sep, bs ++ Sym.mark :: tail⟩).state ≠ Ctrl.ready := by
  cases t with
  | zero => simp [TM.run]
  | succ t =>
      have ht' : t ≤ bs.length + 1 := by omega
      rw [run_succ]
      cases bs with
      | nil =>
          rw [show interpBase.step ⟨Ctrl.turn, l, Sym.sep, [] ++ Sym.mark :: tail⟩
                = ⟨Ctrl.toMark, Sym.sep :: l, Sym.mark, tail⟩ from
              turn_step_cons l Sym.sep Sym.mark tail]
          have ht0 : t = 0 := by
            simp only [List.length_nil] at ht
            omega
          subst ht0
          simp [TM.run]
      | cons b' bs' =>
          have hb : b' ≠ Sym.mark := hbs b' (by simp)
          have hbs' : ∀ x ∈ bs', x ≠ Sym.mark := fun x hx => hbs x (by simp [hx])
          rw [show interpBase.step ⟨Ctrl.turn, l, Sym.sep, (b' :: bs') ++ Sym.mark :: tail⟩
                = ⟨Ctrl.toMark, Sym.sep :: l, b', bs' ++ Sym.mark :: tail⟩ from
              turn_step_cons l Sym.sep b' (bs' ++ Sym.mark :: tail)]
          have ht'' : t ≤ bs'.length + 1 := by
            have hlen : (b' :: bs').length = bs'.length + 1 := rfl
            omega
          have hst := scanR_state (Sym.sep :: l) b' bs' tail hb hbs' t ht''
          rw [hst]; intro hc; cases hc

/-- **往返下界**：`2|left|+4` 步之内到不了 `.ready`。配上 `interpStep_roundtrip`
（`2|left|+5` 步正好到 `ready`），往返的「恰好」也名副其实。 -/
theorem interpStep_roundtrip_no_early (c : MachineCode) (cfg : SimCfg) (t : ℕ)
    (ht : t ≤ 2 * cfg.left.length + 4) :
    (interpBase.run t (startCfg cfg)).state ≠ Ctrl.ready := by
  have hb : Sym.data cfg.head ≠ Sym.sep := data_ne_sep cfg.head
  have hbsL : ∀ x ∈ Sym.mark :: (cfg.left.map Sym.data).reverse, x ≠ Sym.sep := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mark_ne_sep
    · exact map_data_ne_sep cfg.left x (List.mem_reverse.mp hx)
  have hstart : startCfg cfg = ⟨Ctrl.toLeft,
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
      Sym.data cfg.head, cfg.right.map Sym.data⟩ := rfl
  by_cases h1 : t ≤ cfg.left.length + 2
  · have hst := scanL_state (Sym.mark :: (cfg.left.map Sym.data).reverse) (Sym.data cfg.head)
        (List.replicate cfg.state Sym.tick) (cfg.right.map Sym.data) hb hbsL t
        (by simp; omega)
    rw [hstart, hst]; intro hc; cases hc
  · push_neg at h1
    obtain ⟨k, hk⟩ : ∃ k, t = (cfg.left.length + 3) + k := ⟨t - (cfg.left.length + 3), by omega⟩
    have hkle : k ≤ cfg.left.length + 1 := by omega
    have hbsR : ∀ x ∈ cfg.left.map Sym.data, x ≠ Sym.mark := map_data_ne_mark cfg.left
    rw [hk, TM.run_add, interpStep_read_exact c cfg]
    have hshape : (cfg.left.map Sym.data ++ [Sym.mark, Sym.data cfg.head]) ++ cfg.right.map Sym.data
        = cfg.left.map Sym.data ++ Sym.mark :: (Sym.data cfg.head :: cfg.right.map Sym.data) := by
      simp
    rw [hshape]
    exact turnScan_no_ready (List.replicate cfg.state Sym.tick) (cfg.left.map Sym.data)
      (Sym.data cfg.head :: cfg.right.map Sym.data) hbsR k (by simpa using hkle)

/-! ## 公理自检 -/

#print axioms layout_grow_one_step
#print axioms scanL_state
#print axioms interpStep_read_no_early
#print axioms scanR_state
#print axioms turnScan_no_ready
#print axioms interpStep_roundtrip_no_early

end InterpStep
end PvsNP
