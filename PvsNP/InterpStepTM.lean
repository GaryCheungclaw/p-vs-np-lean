import PvsNP.WalkTM
import PvsNP.InterpComposite
import PvsNP.Seq

/-!
# S2-N100 · 五段一条链：`interpAll ▸ rewindM ▸ setStateM ▸ walkToMarkM ▸ moveM`

`entryCfg width cfg` 的带子逐字是 `layoutFixed width cfg`（`entryCfg_tape`），跑
`T = 4|left| + 2·width + 20` 步（`chain5_steps`；`|left|=3, width=2` ⇒ 36）后带子逐字是
`layoutFixed width ⟨k', 新 left/head/right⟩`（右移 = `moveRightCons`，左移 = `moveLeftCons`），
中途不停机（`chain5_noHalt_right`），格数不涨（`zLen` 两端相等）。§9 是到 `c.simStep` 的桥：
`stay` 用四段前缀 `chain4` 逐字对上（无需额外前提）；`right`/`left` 的精确条件已由
`SimStepBridge.simStep_right_bridge_iff` / `simStep_left_bridge_iff` 给出：充要条件是
左带每一格都等于写入符号（不是「左带为空/单元」这种更弱的说法，反例见该文件）。
零 `sorry`/`admit`/新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace InterpStepTM

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.InterpStep
open PvsNP.FixedStateBlock
open PvsNP.InterpComposite
open PvsNP.WalkTM
open PvsNP.StateMoveTM

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000


/-- 链的入口格局：头在被模拟机器的读头那格；左手边依次 `mark`、左带反序、`sep`、
状态块反序（`Cfg.left` 是近→远存的）。 -/
def entryCfg (width : ℕ) (cfg : SimCfg) : Cfg (Ctrl ⊕ CarryCtrl) Sym :=
  ⟨Sum.inl Ctrl.toLeft, Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse,
    Sym.data cfg.head, cfg.right.map Sym.data⟩

/-- **入口吃的就是 `layoutFixed`**：摊平后逐字相等。 -/
theorem entryCfg_tape (width : ℕ) (cfg : SimCfg) : tapeOf (entryCfg width cfg) = layoutFixed width cfg := by
  simp [entryCfg, tapeOf, layoutFixed, TapeLayout.tapeFwd, List.reverse_append, List.append_assoc]

/-- 摊平长度 = 格数。 -/
theorem tapeOf_length {Q Γ : Type} (c : Cfg Q Γ) : (tapeOf c).length = zLen c := by
  simp [tapeOf, zLen]
  omega


/-- `interpAll` 的入口写死了 `tick^state`；读相位不看状态块，换成任意前缀 `BS` 结论逐字不变。 -/
theorem interpAll_roundtrip_gen (c : MachineCode) (cfg : SimCfg) (a' : Sym) (BS : List Sym) : (interpAll a').run (2 * cfg.left.length + 5) ⟨Sum.inl Ctrl.toLeft,
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, Sym.data cfg.head, cfg.right.map Sym.data⟩ = ⟨Sum.inl Ctrl.ready,
  (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, Sym.mark, Sym.data cfg.head :: cfg.right.map Sym.data⟩ := by
  have hbs : ∀ x ∈ Sym.mark :: (cfg.left.map Sym.data).reverse, x ≠ Sym.sep := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mark_ne_sep
    · exact map_data_ne_sep cfg.left x (List.mem_reverse.mp hx)
  have h1 := comp_scanL a' (Sym.mark :: (cfg.left.map Sym.data).reverse) (Sym.data cfg.head)
      BS (cfg.right.map Sym.data) (data_ne_sep cfg.head) hbs
  rw [show (Sym.mark :: (cfg.left.map Sym.data).reverse).length + 2 = cfg.left.length + 3 from by simp] at h1
  have h2 := comp_scanR_turn a' BS (cfg.left.map Sym.data)
      (Sym.data cfg.head :: cfg.right.map Sym.data) (map_data_ne_mark cfg.left)
  rw [show (cfg.left.map Sym.data).length + 2 = cfg.left.length + 2 from by simp] at h2
  have hrev : (Sym.mark :: (cfg.left.map Sym.data).reverse).reverse
      = cfg.left.map Sym.data ++ [Sym.mark] := by simp
  rw [show 2 * cfg.left.length + 5 = (cfg.left.length + 3) + (cfg.left.length + 2) from by omega, TM.run_add (M := interpAll a') (m := cfg.left.length + 3) (n := cfg.left.length + 2),
    h1, hrev, List.append_assoc, List.singleton_append, h2]

/-- **§2 承重（任意前缀）**：`2|left| + 8` 步，那一格变成 `a'`，前缀 `BS` 原样保留。 -/
theorem interpAll_run_gen (c : MachineCode) (cfg : SimCfg) (a' : Sym) (BS : List Sym) : (interpAll a').run (2 * cfg.left.length + 8) ⟨Sum.inl Ctrl.toLeft,
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, Sym.data cfg.head, cfg.right.map Sym.data⟩ = ⟨Sum.inr CarryCtrl.done,
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, a', cfg.right.map Sym.data⟩ := by
  have h3 := comp_carry a' ((cfg.left.map Sym.data).reverse ++ Sym.sep :: BS)
      (Sym.data cfg.head) (cfg.right.map Sym.data)
  rw [show 2 * cfg.left.length + 8 = (2 * cfg.left.length + 5) + 3 from by omega, TM.run_add (M := interpAll a') (m := 2 * cfg.left.length + 5) (n := 3),
    interpAll_roundtrip_gen c cfg a' BS, show (interpAll a').run 3 ⟨Sum.inl Ctrl.ready, _, Sym.mark, _⟩ = (interpAll a').run 2 ((interpAll a').step ⟨Sum.inl Ctrl.ready,
    _, Sym.mark, _⟩) from rfl, comp_handover]
  exact h3

/-- 读相位 `2|left| + 5` 步内状态都不是 `ready`（`accept = reject = ready`）。 -/
theorem interpBase_noReady_gen (c : MachineCode) (cfg : SimCfg) (BS : List Sym) : ∀ j, j < 2 * cfg.left.length + 5 → (interpBase.run j ⟨Ctrl.toLeft,
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, Sym.data cfg.head, cfg.right.map Sym.data⟩).state ≠ Ctrl.ready := by
  have hbs1 : ∀ x ∈ Sym.mark :: (cfg.left.map Sym.data).reverse, x ≠ Sym.sep := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mark_ne_sep
    · exact map_data_ne_sep cfg.left x (List.mem_reverse.mp hx)
  have hread : interpBase.run (cfg.left.length + 3) ⟨Ctrl.toLeft, Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS,
    Sym.data cfg.head, cfg.right.map Sym.data⟩
      = ⟨Ctrl.turn, BS, Sym.sep, cfg.left.map Sym.data ++ [Sym.mark, Sym.data cfg.head] ++ cfg.right.map Sym.data⟩ := by
    have h := scanL (Sym.mark :: (cfg.left.map Sym.data).reverse) (Sym.data cfg.head) BS
      (cfg.right.map Sym.data) (data_ne_sep cfg.head) hbs1
    rw [show (Sym.mark :: (cfg.left.map Sym.data).reverse).length + 2 = cfg.left.length + 3 from by simp] at h
    simpa [List.reverse_cons, List.append_assoc] using h
  intro j hj
  by_cases hj1 : j ≤ cfg.left.length + 1
  · rw [toLeft_state _ _ _ _ (data_ne_sep cfg.head) hbs1 j (by simpa using hj1)]
    exact fun h => by cases h
  · by_cases hj2 : j = cfg.left.length + 2
    · have h := toLeft_at_sep (Sym.mark :: (cfg.left.map Sym.data).reverse) (Sym.data cfg.head)
        BS (cfg.right.map Sym.data) (data_ne_sep cfg.head) hbs1
      rw [show (Sym.mark :: (cfg.left.map Sym.data).reverse).length + 1 = cfg.left.length + 2 from by simp] at h
      rw [hj2, h]
      exact fun h => by cases h
    · obtain ⟨s, hs⟩ : ∃ s, j = (cfg.left.length + 3) + s := ⟨j - (cfg.left.length + 3), by omega⟩
      have hs' : s ≤ cfg.left.length + 1 := by omega
      rw [hs, TM.run_add, hread]
      have h := turn_scan_not_ready (cfg.left.map Sym.data) BS
        (Sym.data cfg.head :: cfg.right.map Sym.data) (map_data_ne_mark cfg.left) s
        (by simpa using hs')
      simpa [List.append_assoc] using h

/-- **§2 承重（不停机，任意前缀）**：`2|left| + 8` 步之前不误判。 -/
theorem interpAll_gen_noHalt (c : MachineCode) (cfg : SimCfg) (a' : Sym) (BS : List Sym) : ∀ i, i < 2 * cfg.left.length + 8 → ¬ (interpAll a').halted ((interpAll a').run i ⟨Sum.inl Ctrl.toLeft,
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, Sym.data cfg.head, cfg.right.map Sym.data⟩) := by
  intro i hi
  have hrt := interpAll_roundtrip_gen c cfg a' BS
  set c0 : Cfg Ctrl Sym := ⟨Ctrl.toLeft, Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, Sym.data cfg.head,
    cfg.right.map Sym.data⟩ with hc0
  have hc0' : (⟨Sum.inl Ctrl.toLeft, Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, Sym.data cfg.head,
    cfg.right.map Sym.data⟩ : Cfg (Ctrl ⊕ CarryCtrl) Sym)
      = ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩ := rfl
  rcases Nat.lt_or_ge i (2 * cfg.left.length + 5) with hi1 | hi1
  · rw [hc0', show interpAll a' = interpBase.seq (carryAt a') from rfl, TM.seq_run_inl_from interpBase (carryAt a') c0 i (fun k hk => ⟨interpBase_noReady_gen c cfg BS k (by omega),
    interpBase_noReady_gen c cfg BS k (by omega)⟩)]
    rintro (h | h) <;> exact Sum.inr_ne_inl h.symm
  · rcases Nat.lt_or_ge i (2 * cfg.left.length + 5 + 1) with hi2 | hi2
    · have hie : i = 2 * cfg.left.length + 5 := by omega
      rw [hie, hrt]
      rintro (h | h) <;> exact Sum.inr_ne_inl h.symm
    · have hun : (interpAll a').run (2 * cfg.left.length + 5 + 1)
          ⟨Sum.inl Ctrl.toLeft, Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, Sym.data cfg.head, cfg.right.map Sym.data⟩
          = ⟨Sum.inr (CarryCtrl.scan a'), (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS, Sym.mark, Sym.data cfg.head :: cfg.right.map Sym.data⟩ := by
        rw [TM.run_add (M := interpAll a') (m := 2 * cfg.left.length + 5) (n := 1), hrt, show (interpAll a').run 1 _ = (interpAll a').step _ from rfl,
          comp_handover]
      by_cases hii : i = 2 * cfg.left.length + 5 + 1
      · rw [hii, hun]
        rintro (h | h) <;> exact (fun hh => by cases hh) h
      · have hie : i = 2 * cfg.left.length + 5 + 2 := by omega
        rw [hie, show 2 * cfg.left.length + 5 + 2 = (2 * cfg.left.length + 5 + 1) + 1 from rfl, TM.run_add (M := interpAll a') (m := 2 * cfg.left.length + 5 + 1) (n := 1),
          hun, show (interpAll a').run 1 _ = (interpAll a').step _ from rfl, comp_step_scan_mark]
        rintro (h | h) <;> exact (fun hh => by cases hh) h


/-- `M` 恰 `t` 步到接受态 `cM`（其间不停机），`N` 再从 `cM` 的带子跑 `s` 步到 `cN`
（其间不停机）⇒ 复合机恰 `t + 1 + s` 步到 `cN`（状态包 `inr`）。 -/
theorem seq_run_after {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] (M : TM Q₁ Sym) (N : TM Q₂ Sym) (hbl : M.blank = N.blank) (c : Cfg Q₁ Sym) (t : ℕ) (cM : Cfg Q₁ Sym) (hM : ∀ i < t,
  ¬ M.halted (M.run i c)) (hrun : M.run t c = cM) (hacc : cM.state = M.accept) (s : ℕ) (cN : Cfg Q₂ Sym) (hN : ∀ i < s,
  ¬ N.halted (N.run i ⟨N.start, cM.left, cM.head, cM.right⟩)) (hNrun : N.run s ⟨N.start, cM.left, cM.head, cM.right⟩ = cN) : (M.seq N).run (t + 1 + s) ⟨Sum.inl c.state,
  c.left, c.head, c.right⟩ = ⟨Sum.inr cN.state, cN.left, cN.head, cN.right⟩ := by
  have hpair : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject :=
    fun i hi => ⟨fun h => hM i hi (Or.inl h), fun h => hM i hi (Or.inr h)⟩
  have h1 : (M.seq N).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr N.start, cM.left, cM.head, cM.right⟩ := by
    rw [TM.run_succ (M := M.seq N) t, TM.seq_run_inl_from M N c t hpair, hrun, hacc, TM.seq_step_accept]
  rw [show t + 1 + s = (t + 1) + s from by omega, TM.run_add (M := M.seq N) (m := t + 1) (n := s), h1, TM.seq_run_inr M N hbl cM.left cM.head cM.right s (fun i hi => ⟨fun h => hN i hi (Or.inl h),
    fun h => hN i hi (Or.inr h)⟩), hNrun]

/-- 同上的「不停机」版：`t + 1 + s` 步内复合机不误判。 -/
theorem seq_noHalt_after {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] (M : TM Q₁ Sym) (N : TM Q₂ Sym) (hbl : M.blank = N.blank) (c : Cfg Q₁ Sym) (t : ℕ) (cM : Cfg Q₁ Sym) (hM : ∀ i < t,
  ¬ M.halted (M.run i c)) (hrun : M.run t c = cM) (hacc : cM.state = M.accept) (s : ℕ) (hN : ∀ i < s, ¬ N.halted (N.run i ⟨N.start,
  cM.left, cM.head, cM.right⟩)) : ∀ i < t + 1 + s, ¬ (M.seq N).halted ((M.seq N).run i ⟨Sum.inl c.state, c.left,
  c.head, c.right⟩) := by
  have hpair : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject :=
    fun i hi => ⟨fun h => hM i hi (Or.inl h), fun h => hM i hi (Or.inr h)⟩
  intro i hi
  rcases Nat.lt_or_ge i t with h1 | h1
  · rw [TM.seq_run_inl_from M N c i (fun k _ => hpair k (by omega))]
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  · rcases Nat.lt_or_ge i (t + 1) with h2 | h2
    · have hie : i = t := by omega
      rw [hie, TM.seq_run_inl_from M N c t hpair]
      rintro (h | h) <;> exact Sum.inl_ne_inr h
    · obtain ⟨r, hr⟩ : ∃ r, i = t + 1 + r := ⟨i - (t + 1), by omega⟩
      have hrlt : r < s := by omega
      rw [hr, TM.run_add (M := M.seq N) (m := t + 1) (n := r), TM.run_succ (M := M.seq N) t, TM.seq_run_inl_from M N c t hpair,
        hrun, hacc, TM.seq_step_accept, TM.seq_run_inr M N hbl cM.left cM.head cM.right r (fun k hk => ⟨fun h => hN k (by omega) (Or.inl h),
        fun h => hN k (by omega) (Or.inr h)⟩)]
      rintro (h | h)
      · exact hN r hrlt (Or.inl (by simpa [TM.seq] using h))
      · exact hN r hrlt (Or.inr (by simpa [TM.seq] using h))


/-- 四段：`interpAll ▸ rewindM ▸ setStateM ▸ walkToMarkM`（状态 = 嵌套 `Sum`）。 -/
def chain4 (a' : Sym) (n : ℕ) (width k' : ℕ) : TM ((((Ctrl ⊕ CarryCtrl) ⊕ Qrw n) ⊕ Qst width) ⊕ Qwk) Sym :=
  (((interpAll a').seq (rewindM n)).seq (setStateM width k')).seq walkToMarkM

/-- 五段：四段再跟一台 `moveM d`。 -/
def chain5 (a' : Sym) (n : ℕ) (width k' : ℕ) (d : Dir) : TM (((((Ctrl ⊕ CarryCtrl) ⊕ Qrw n) ⊕ Qst width) ⊕ Qwk) ⊕ Qmv) Sym :=
  (chain4 a' n width k').seq (moveM d)


/-- `rewindM` 入口的左带分解（状态块 = `w :: BS'` 时）。 -/
theorem AB_left_eq (cfg : SimCfg) (width : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') : Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse = (Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS'.reverse) ++ [w] := by
  rw [hBS]; simp

/-- 上面那个分解的左段长度 + 1 = `|left| + width + 2`（`rewindM n` 的 `n`）。 -/
theorem AB_P_len (cfg : SimCfg) (width : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') : (Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS'.reverse).length + 1 = cfg.left.length + width + 2 := by
  have h := congrArg List.length hBS
  simp [stateBlock_length] at h
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map, List.length_nil]
  omega
theorem AB_run (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') : ((interpAll a').seq (rewindM (cfg.left.length + width + 2))).run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2)) ⟨Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩ = ⟨Sum.inr (⟨cfg.left.length + width + 2, by omega⟩ : Qrw (cfg.left.length + width + 2)),
  [], w, BS' ++ Sym.sep :: (cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data⟩ := by
  refine seq_run_after (interpAll a') (rewindM (cfg.left.length + width + 2)) rfl
    (entryCfg width cfg) (2 * cfg.left.length + 8)
    (⟨Sum.inr CarryCtrl.done, Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse,
      a', cfg.right.map Sym.data⟩ : Cfg (Ctrl ⊕ CarryCtrl) Sym)
    ?_ ?_ rfl
    (cfg.left.length + width + 2)
    (⟨⟨cfg.left.length + width + 2, by omega⟩, [], w, BS' ++ Sym.sep :: (cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data⟩ : Cfg (Qrw (cfg.left.length + width + 2)) Sym) ?_ ?_
  · exact interpAll_gen_noHalt c cfg a' (stateBlock width cfg.state).reverse
  · exact interpAll_run_gen c cfg a' (stateBlock width cfg.state).reverse
  · intro i hi
    rw [AB_left_eq cfg width w BS' hBS]
    exact rewindM_noHalt _ (Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS'.reverse)
      w a' (cfg.right.map Sym.data) (AB_P_len cfg width w BS' hBS) i hi
  · rw [AB_left_eq cfg width w BS' hBS]
    refine (rewindM_run _ (Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS'.reverse) w a' (cfg.right.map Sym.data) (AB_P_len cfg width w BS' hBS)).trans ?_
    simp [List.reverse_append, List.append_assoc]
theorem AB_noHalt (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') : ∀ i < 2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2), ¬ ((interpAll a').seq (rewindM (cfg.left.length + width + 2))).halted (((interpAll a').seq (rewindM (cfg.left.length + width + 2))).run i (⟨Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩)) := by
  refine seq_noHalt_after (interpAll a') (rewindM (cfg.left.length + width + 2)) rfl
    (entryCfg width cfg) (2 * cfg.left.length + 8)
    (⟨Sum.inr CarryCtrl.done, Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse,
      a', cfg.right.map Sym.data⟩ : Cfg (Ctrl ⊕ CarryCtrl) Sym)
    ?_ ?_ rfl (cfg.left.length + width + 2) ?_
  · exact interpAll_gen_noHalt c cfg a' (stateBlock width cfg.state).reverse
  · exact interpAll_run_gen c cfg a' (stateBlock width cfg.state).reverse
  · intro i hi
    rw [AB_left_eq cfg width w BS' hBS]
    exact rewindM_noHalt _ (Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: BS'.reverse)
      w a' (cfg.right.map Sym.data) (AB_P_len cfg width w BS' hBS) i hi

theorem ABC_run (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') : (((interpAll a').seq (rewindM (cfg.left.length + width + 2))).seq (setStateM width k')).run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width) ⟨Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩ = ⟨Sum.inr (⟨width, by omega⟩ : Qst width), (stateBlock width k').reverse, Sym.sep, (cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data⟩ := by
  have hAB := AB_run c cfg a' width w BS' hBS
  have hABh := AB_noHalt c cfg a' width w BS' hBS
  refine seq_run_after ((interpAll a').seq (rewindM (cfg.left.length + width + 2)))
    (setStateM width k') rfl
    (⟨Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl), Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse,
      Sym.data cfg.head, cfg.right.map Sym.data⟩ : Cfg ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) Sym)
    (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2))
    (⟨Sum.inr (⟨cfg.left.length + width + 2, by omega⟩ : Qrw (cfg.left.length + width + 2)), [], w, BS' ++ Sym.sep :: (cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data⟩ : Cfg ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) Sym)
    hABh hAB rfl width
    (⟨⟨width, by omega⟩, (stateBlock width k').reverse, Sym.sep, (cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data⟩ : Cfg (Qst width) Sym) ?_ ?_
  · intro i hi
    exact setStateM_noHalt width cfg.state k'
      ((cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data) w _ (by rw [hBS]; simp)
      i hi
  · exact setStateM_run width cfg.state k'
      ((cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data) w _ (by rw [hBS]; simp)
theorem ABC_noHalt (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') : ∀ i < 2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width, ¬ (((interpAll a').seq (rewindM (cfg.left.length + width + 2))).seq (setStateM width k')).halted ((((interpAll a').seq (rewindM (cfg.left.length + width + 2))).seq (setStateM width k')).run i (⟨Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩)) := by
  have hAB := AB_run c cfg a' width w BS' hBS
  refine seq_noHalt_after ((interpAll a').seq (rewindM (cfg.left.length + width + 2)))
    (setStateM width k') rfl
    (⟨Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl), Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse,
      Sym.data cfg.head, cfg.right.map Sym.data⟩ : Cfg ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) Sym)
    (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2))
    (⟨Sum.inr (⟨cfg.left.length + width + 2, by omega⟩ : Qrw (cfg.left.length + width + 2)), [], w, BS' ++ Sym.sep :: (cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data⟩ : Cfg ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) Sym)
    (AB_noHalt c cfg a' width w BS' hBS) hAB rfl width ?_
  intro i hi
  exact setStateM_noHalt width cfg.state k'
    ((cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data) w _ (by rw [hBS]; simp) i hi
theorem chain4_run (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') : (chain4 a' (cfg.left.length + width + 2) width k').run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2)) ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩ = ⟨Sum.inr Qwk.done, (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width k').reverse,
  Sym.mark, a' :: cfg.right.map Sym.data⟩ := by
  have hABC := ABC_run c cfg a' width k' w BS' hBS
  have hABCh := ABC_noHalt c cfg a' width k' w BS' hBS
  refine seq_run_after (((interpAll a').seq (rewindM (cfg.left.length + width + 2))).seq (setStateM width k')) walkToMarkM rfl
    (⟨Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)),
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
      cfg.right.map Sym.data⟩ : Cfg (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) Sym)
    _
    (⟨Sum.inr (⟨width, by omega⟩ : Qst width), (stateBlock width k').reverse, Sym.sep, (cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data⟩ : Cfg (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) Sym)
    hABCh hABC rfl (cfg.left.length + 2)
    (⟨Qwk.done, (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width k').reverse, Sym.mark, a' :: cfg.right.map Sym.data⟩ : Cfg Qwk Sym) ?_ ?_
  · intro i hi
    exact walkToMarkM_noHalt _ Sym.sep (cfg.left.map Sym.data) (a' :: cfg.right.map Sym.data)
      (fun h => by cases h) (map_data_ne_mark cfg.left) i (by simpa using hi)
  · rw [show walkToMarkM.start = Qwk.go from rfl]
    simpa only [List.length_map] using walkToMarkM_run _ Sym.sep (cfg.left.map Sym.data)
      (a' :: cfg.right.map Sym.data) (fun h => by cases h) (map_data_ne_mark cfg.left)
theorem chain4_noHalt (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') : ∀ i < 2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2), ¬ (chain4 a' (cfg.left.length + width + 2) width k').halted ((chain4 a' (cfg.left.length + width + 2) width k').run i (⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩)) := by
  have hABC := ABC_run c cfg a' width k' w BS' hBS
  refine seq_noHalt_after (((interpAll a').seq (rewindM (cfg.left.length + width + 2))).seq (setStateM width k')) walkToMarkM rfl
    (⟨Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)),
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
      cfg.right.map Sym.data⟩ : Cfg (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) Sym)
    _
    (⟨Sum.inr (⟨width, by omega⟩ : Qst width), (stateBlock width k').reverse, Sym.sep, (cfg.left.map Sym.data) ++ Sym.mark :: a' :: cfg.right.map Sym.data⟩ : Cfg (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) Sym)
    (ABC_noHalt c cfg a' width k' w BS' hBS) hABC rfl (cfg.left.length + 2) ?_
  intro i hi
  exact walkToMarkM_noHalt _ Sym.sep (cfg.left.map Sym.data) (a' :: cfg.right.map Sym.data)
    (fun h => by cases h) (map_data_ne_mark cfg.left) i (by simpa using hi)

theorem chain5_run_right (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) : (chain5 a' (cfg.left.length + width + 2) width k' Dir.right).run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2) + 1 + 4) ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩ = ⟨Sum.inr Qmv.fin, a' :: (stateBlock width k' ++ Sym.sep :: (cfg.left.map Sym.data)).reverse,
  Sym.mark, cfg.right.map Sym.data⟩ := by
  have h4 := chain4_run c cfg a' width k' w BS' hBS
  have h4h := chain4_noHalt c cfg a' width k' w BS' hBS
  refine seq_run_after (chain4 a' (cfg.left.length + width + 2) width k') (moveM Dir.right) rfl
    _ _ _ h4h h4 rfl 4
    (⟨Qmv.fin, a' :: (stateBlock width k' ++ Sym.sep :: (cfg.left.map Sym.data)).reverse, Sym.mark, cfg.right.map Sym.data⟩ : Cfg Qmv Sym) ?_ ?_
  · intro i hi
    rw [show (moveM Dir.right).start = Qmv.idle from rfl]
    simpa using moveM_right_noHalt (stateBlock width k' ++ Sym.sep :: (cfg.left.map Sym.data))
      (cfg.right.map Sym.data) a' i hi
  · rw [show (moveM Dir.right).start = Qmv.idle from rfl]
    simpa using moveM_right_run (stateBlock width k' ++ Sym.sep :: (cfg.left.map Sym.data))
      (cfg.right.map Sym.data) a'

theorem chain5_run_left (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') (pre : List ℕ) (d : ℕ) (hl : cfg.left = pre ++ [d]) : (chain5 a' (cfg.left.length + width + 2) width k' Dir.left).run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2) + 1 + 4) ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩ = ⟨Sum.inr Qmv.fin, (pre.map Sym.data).reverse ++ Sym.sep :: (stateBlock width k').reverse,
  Sym.mark, Sym.data d :: a' :: cfg.right.map Sym.data⟩ := by
  have h4 := chain4_run c cfg a' width k' w BS' hBS
  have h4h := chain4_noHalt c cfg a' width k' w BS' hBS
  have hLD : cfg.left.map Sym.data = pre.map Sym.data ++ [Sym.data d] := by rw [hl]; simp
  have h4' : (chain4 a' (cfg.left.length + width + 2) width k').run
      (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2))
      ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft))), Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse,
        Sym.data cfg.head, cfg.right.map Sym.data⟩ =
      ⟨Sum.inr Qwk.done, Sym.data d :: ((pre.map Sym.data).reverse ++ Sym.sep :: (stateBlock width k').reverse),
        Sym.mark, a' :: cfg.right.map Sym.data⟩ := by
    simpa [hLD, List.reverse_append, List.append_assoc] using h4
  refine seq_run_after (chain4 a' (cfg.left.length + width + 2) width k') (moveM Dir.left) rfl
    _ _ _ h4h h4' rfl 4
    (⟨Qmv.fin, (pre.map Sym.data).reverse ++ Sym.sep :: (stateBlock width k').reverse, Sym.mark, Sym.data d :: a' :: cfg.right.map Sym.data⟩ : Cfg Qmv Sym) ?_ ?_
  · intro i hi
    rw [show (moveM Dir.left).start = Qmv.idle from rfl]
    simpa using moveM_left_noHalt
      (stateBlock width k' ++ Sym.sep :: (pre.map Sym.data))
      (a' :: cfg.right.map Sym.data) (Sym.data d) i hi
  · rw [show (moveM Dir.left).start = Qmv.idle from rfl]
    simpa using moveM_left_run
      (stateBlock width k' ++ Sym.sep :: (pre.map Sym.data))
      (a' :: cfg.right.map Sym.data) (Sym.data d)

theorem chain5_noHalt_right (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') : ∀ i < 2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2) + 1 + 4, ¬ (chain5 a' (cfg.left.length + width + 2) width k' Dir.right).halted ((chain5 a' (cfg.left.length + width + 2) width k' Dir.right).run i (⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩)) := by
  have h4 := chain4_run c cfg a' width k' w BS' hBS
  refine seq_noHalt_after (chain4 a' (cfg.left.length + width + 2) width k') (moveM Dir.right) rfl
    _ _ _ (chain4_noHalt c cfg a' width k' w BS' hBS) h4 rfl 4 ?_
  intro i hi
  rw [show (moveM Dir.right).start = Qmv.idle from rfl]
  simpa using moveM_right_noHalt (stateBlock width k' ++ Sym.sep :: (cfg.left.map Sym.data))
    (cfg.right.map Sym.data) a' i hi

theorem chain5_noHalt_left (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') (pre : List ℕ) (d : ℕ) (hl : cfg.left = pre ++ [d]) : ∀ i < 2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2) + 1 + 4, ¬ (chain5 a' (cfg.left.length + width + 2) width k' Dir.left).halted ((chain5 a' (cfg.left.length + width + 2) width k' Dir.left).run i (⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk), Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head, cfg.right.map Sym.data⟩)) := by
  have h4 := chain4_run c cfg a' width k' w BS' hBS
  have hLD : cfg.left.map Sym.data = pre.map Sym.data ++ [Sym.data d] := by rw [hl]; simp
  have h4' : (chain4 a' (cfg.left.length + width + 2) width k').run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2)) (⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft))), Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head, cfg.right.map Sym.data⟩ : Cfg _ Sym) = ⟨Sum.inr Qwk.done, Sym.data d :: ((pre.map Sym.data).reverse ++ Sym.sep :: (stateBlock width k').reverse), Sym.mark, a' :: cfg.right.map Sym.data⟩ := by simpa [hLD, List.reverse_append, List.append_assoc] using h4
  refine seq_noHalt_after (chain4 a' (cfg.left.length + width + 2) width k') (moveM Dir.left) rfl _ _ _ (chain4_noHalt c cfg a' width k' w BS' hBS) h4' rfl 4 ?_
  intro i hi
  rw [show (moveM Dir.left).start = Qmv.idle from rfl]
  simpa using moveM_left_noHalt (stateBlock width k' ++ Sym.sep :: (pre.map Sym.data)) (a' :: cfg.right.map Sym.data) (Sym.data d) i hi


/-- **右移出口带子** = `layoutFixed width (moveRightCons ⟨k', cfg.left, aNum, cfg.right⟩ r1 rs)`。 -/
theorem chain5_tape_right (c : MachineCode) (cfg : SimCfg) (a' : Sym) (aNum : ℕ) (ha' : a' = Sym.data aNum) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) : tapeOf ((chain5 a' (cfg.left.length + width + 2) width k' Dir.right).run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2) + 1 + 4) ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩) = layoutFixed width (moveRightCons ⟨k', cfg.left, aNum, cfg.right⟩ r1 rs) := by
  rw [chain5_run_right c cfg a' width k' w BS' hBS r1 rs hr]
  simp [tapeOf, layoutFixed, TapeLayout.tapeFwd, moveRightCons, ha', hr, List.reverse_append, List.append_assoc]

/-- **左移出口带子** = `layoutFixed width ⟨k', pre, d, aNum :: cfg.right⟩`。 -/
theorem chain5_tape_left (c : MachineCode) (cfg : SimCfg) (a' : Sym) (aNum : ℕ) (ha' : a' = Sym.data aNum) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') (pre : List ℕ) (d : ℕ) (hl : cfg.left = pre ++ [d]) : tapeOf ((chain5 a' (cfg.left.length + width + 2) width k' Dir.left).run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2) + 1 + 4) ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩) = layoutFixed width ⟨k', pre, d, aNum :: cfg.right⟩ := by
  rw [chain5_run_left c cfg a' width k' w BS' hBS pre d hl]
  simp [tapeOf, layoutFixed, TapeLayout.tapeFwd, ha', hl, List.reverse_append, List.append_assoc, List.reverse_reverse]

/-- **步数闭式**：`T = 4|left| + 2·width + 20`（`|left| = 3, width = 2` ⇒ `36`）。 -/
theorem chain5_steps (L width : ℕ) : 2 * L + 8 + 1 + (L + width + 2) + 1 + width + 1 + (L + 2) + 1 + 4 = 4 * L + 2 * width + 20 := by omega


/-- **空间不涨（右移）**：`zLen` 两端相等（不是 `≤`）。 -/
theorem chain5_space_right (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) : zLen ((chain5 a' (cfg.left.length + width + 2) width k' Dir.right).run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2) + 1 + 4) ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩) = zLen (⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩ : Cfg (((((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk) ⊕ Qmv) Sym) := by
  rw [chain5_run_right c cfg a' width k' w BS' hBS r1 rs hr]
  simp only [zLen, List.length_append, List.length_reverse, List.length_cons, List.length_nil, List.length_map,
    stateBlock_length, hr, List.length_cons]
  omega


/-- `simStep` 非停机 + 方向右 + 右带非空 ⇒ `stepCore` 右支（左带按 `Cfg` 约定 `a' :: left`）。 -/
theorem simStep_right (c : MachineCode) (cfg : SimCfg) (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k)) (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.right) (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) : c.simStep cfg = ⟨(c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k,
  (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m :: cfg.left, r1, rs⟩ := by
  rw [c.simStep_of_not_halted cfg hnh]
  simp only [MachineCode.stepCore, MachineCode.normalize, hr, hdir]

/-- `stay` 支：不动左/右带、只把当前格改成 `a'`。 -/
theorem simStep_stay (c : MachineCode) (cfg : SimCfg) (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k)) (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.stay) : c.simStep cfg = ⟨(c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k,
  cfg.left, (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m, cfg.right⟩ := by
  rw [c.simStep_of_not_halted cfg hnh]
  simp only [MachineCode.stepCore, MachineCode.normalize, hdir]

/-- **`stay` 对得上**：四段前缀的出口带子 = `layoutFixed width (c.simStep cfg)`，无需额外前提。 -/
theorem chain4_tape_stay (c : MachineCode) (cfg : SimCfg) (a' : Sym) (aNum : ℕ) (ha' : a' = Sym.data aNum) (width k' : ℕ) (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k)) (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.stay) (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k) (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m) : tapeOf ((chain4 a' (cfg.left.length + width + 2) width k').run (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1 + (cfg.left.length + 2)) ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width),
  Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
  cfg.right.map Sym.data⟩) = layoutFixed width (c.simStep cfg) := by
  rw [chain4_run c cfg a' width k' w BS' hBS, simStep_stay c cfg hnh hdir, hk', ← haN, ha']
  simp [tapeOf, layoutFixed, TapeLayout.tapeFwd, ha', List.reverse_append, List.append_assoc]

/-- **右移对得上（`cfg.left = []` 时）**：`simStep` 的 `a' :: left` 与 `left ++ [a']` 重合。 -/
theorem simStep_right_matches_of_left_nil (c : MachineCode) (cfg : SimCfg) (width k' aNum : ℕ) (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k) (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m) (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k)) (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.right) (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) (hleft : cfg.left = []) : layoutFixed width (c.simStep cfg) = layoutFixed width (moveRightCons ⟨k',
  cfg.left, aNum, cfg.right⟩ r1 rs) := by
  rw [simStep_right c cfg hnh hdir r1 rs hr, hk', haN]
  simp [layoutFixed, TapeLayout.tapeFwd, moveRightCons, hleft, hr]

/-- §9c 左带顺序的两套约定**不等**：`a' :: left` 与 `left ++ [a']` 在 `|left| ≥ 2` 时不同。 -/
example : ((Sym.data 9 :: [Sym.data 1, Sym.data 2] : List Sym) ≠ ([Sym.data 1, Sym.data 2] ++ [Sym.data 9])) := by decide

/-- §9c `moveM Dir.stay` 不是恒等：它把 `mark` 写进当前格（所以 `stay` 必须停在四段前缀）。 -/
example : (moveM Dir.stay).run 4 ⟨Qmv.idle, [], Sym.data 5, []⟩
    = ⟨Qmv.fin, [], Sym.mark, []⟩ := by
  simp [TM.run, TM.step, TM.halted, moveM, TM.move, dflip]


-- 公理自检
#print axioms entryCfg_tape
#print axioms chain4_run
#print axioms chain5_run_right
#print axioms chain5_run_left
#print axioms chain5_noHalt_right
#print axioms chain5_noHalt_left
#print axioms chain5_tape_right
#print axioms chain5_space_right
#print axioms chain4_tape_stay

end InterpStepTM
end PvsNP
