import PvsNP.InterpStepTM

/-!
# S2-N102 · 五段链出口 ↔ `c.simStep`（补左移、左带空两支）

前置 `PvsNP/InterpStepTM.lean`（`dc8da78`）。卡：`CARD_S2-N102_桥补完整.md`。
## 结论（先给答案）

1. **`hleft : cfg.left = []` 去不掉，但有精确替代**：直接形式两边相等的**充要条件**是
   「左带每一格都等于写符号 `aNum`」（`simStep_right_bridge_iff`）。`cfg.left = []` 只是特例
   （`cfg.left = [aNum, aNum]` 也行）；反例 `cfg.left = [1], aNum = 0` 见 §6，`decide` 机检。
2. **原因**：`layoutFixed` 把 `cfg.left` 渲染成「远→近」（`tapeFwd` 是 `left.map data ++ mark :: …`，
   `moveRightCons` 往**末尾**追加 = 贴近头标），而 `Cfg`/`SimCfg` 的 `left` 是「近→远」
   （`TM.move` 右移是 `a :: left`）。两者只在左带全同（或空）时重合。
3. **精确桥**：两边各共轭一次 `revLeftCfg`（左带反转）后逐字成立、不需要任何 `hleft`
   （`simStep_mirror_right` / `_left` / `_left_blank`）；五段链出口带子恰是
   `layoutFixed width (revLeftCfg (c.simStep (revLeftCfg cfg)))`（`chain5_tape_right_mirror` /
   `chain5_tape_left_mirror`）。语义上链实现的是「镜像机器」的一步，共轭把镜像扭回来。
## 自检（`/tmp` 逐条 `example` 过）

- `layoutFixed` 左带是 `cfg.left.map data`（**原序**，不是卡里猜的 `.reverse.map`）。
- 卡里那条直接等号是假的；故交付「充要条件 + 镜像精确桥」，不硬凑前提。
零 `sorry` / `admit` / 新 `axiom`；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/
namespace PvsNP
namespace SimStepBridge
open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.InterpStep
open PvsNP.FixedStateBlock
open PvsNP.InterpStepTM
open PvsNP.WalkTM
open PvsNP.StateMoveTM
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-! ## §1 两个左带约定：`SimCfg.left`（近→远）与 `layoutFixed` 的（远→近） -/
/-- 左带反转的配置。`layoutFixed` 把 `left` 当「远→近」写在带上；`Cfg` 的 `left` 是「近→远」，
两者差一次 `reverse`。 -/
def revLeftCfg (cfg : SimCfg) : SimCfg := ⟨cfg.state, cfg.left.reverse, cfg.head, cfg.right⟩
/-- 反转两次回到原处。 -/
theorem revLeftCfg_invol (cfg : SimCfg) : revLeftCfg (revLeftCfg cfg) = cfg := by
  obtain ⟨s, l, h, r⟩ := cfg
  simp [revLeftCfg]

/-! ## §2 列表代数：`a :: l = l ++ [a]` 的精确条件 -/
/-- **充要条件**：`a :: l` 与 `l ++ [a]` 相等 ⟺ `l` 的每一格都等于 `a`。 -/
theorem cons_eq_append_singleton_iff (a : ℕ) (l : List ℕ) :
    (a :: l = l ++ [a]) ↔ (∀ x ∈ l, x = a) := by
  induction l with
  | nil => simp
  | cons b t ih =>
      simp only [List.cons_append, List.cons.injEq, List.mem_cons]
      constructor
      · rintro ⟨hba, hbt⟩
        subst hba
        intro x hx
        rcases hx with rfl | hx
        · rfl
        · exact ih.mp hbt x hx
      · intro h
        have hb : b = a := h b (by simp)
        subst hb
        refine ⟨rfl, ?_⟩
        exact ih.mpr (fun x hx => h x (by simp [hx]))

/-! ## §3 `layoutFixed` 在「同状态」下是左带单射
`layoutFixed width cfg = stateBlock width state ++ sep :: (left.map data ++ mark :: data head :: right.map data)`。
状态块里没有 `sep`、磁带区里没有 `sep`（只有 `data`/`mark`），左带里有没 `mark`。
故状态相同 ⇒ 从布局等号能逐段拆回 `left / head / right`。 -/
theorem sym_not_mem_stateBlock (width s : ℕ) : Sym.sep ∉ stateBlock width s := by
  induction width generalizing s with
  | zero => simp [stateBlock]
  | succ n ih =>
      show Sym.sep ∉ Sym.data (s % 2) :: stateBlock n (s / 2)
      simp only [List.mem_cons, not_or]
      exact ⟨by simp, ih (s / 2)⟩
theorem mark_not_mem_map_data (l : List ℕ) : Sym.mark ∉ l.map Sym.data := by
  intro h
  obtain ⟨x, _, hx⟩ := List.mem_map.mp h
  exact (by simp : Sym.data x ≠ Sym.mark) hx
/-- 在「前段无 `p`」的前提下，按第一个 `p` 切开是唯一的。 -/
theorem cut_at {p : Sym} {A A' B B' : List Sym}
    (hA : p ∉ A) (hA' : p ∉ A')
    (h : A ++ p :: B = A' ++ p :: B') : A = A' ∧ B = B' := by
  induction A generalizing A' with
  | nil =>
      cases A' with
      | nil => simp_all
      | cons y t =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact absurd h.1.symm (fun hy => hA' (hy ▸ List.mem_cons_self))
  | cons x t ih =>
      cases A' with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact absurd h.1 (fun hx => hA (hx ▸ List.mem_cons_self))
      | cons y t' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨hxy, hrest⟩ := h
          subst hxy
          have h1 : p ∉ t := fun hz => hA (List.mem_cons_of_mem x hz)
          have h2 : p ∉ t' := fun hz => hA' (List.mem_cons_of_mem x hz)
          obtain ⟨ht, hb⟩ := ih h1 h2 hrest
          exact ⟨by rw [ht], hb⟩
/-- **同状态单射**：状态块相同 ⇒ 布局等号拆回左带、头符、右带。 -/
theorem layoutFixed_left_inj (width s : ℕ) (l l' : List ℕ) (h h' : ℕ) (r r' : List ℕ)
    (hl : layoutFixed width ⟨s, l, h, r⟩ = layoutFixed width ⟨s, l', h', r'⟩) :
    l = l' ∧ h = h' ∧ r = r' := by
  simp only [layoutFixed, TapeLayout.tapeFwd, List.cons_append, List.singleton_append,
    List.nil_append, List.append_assoc] at hl
  have hcut := List.append_cancel_left hl
  simp only [List.cons.injEq] at hcut
  obtain ⟨_, hrest⟩ := hcut
  obtain ⟨hlm, hrest2⟩ := cut_at (mark_not_mem_map_data l) (mark_not_mem_map_data l') hrest
  simp only [List.cons.injEq] at hrest2
  obtain ⟨hh, hr⟩ := hrest2
  refine ⟨?_, ?_, ?_⟩
  · exact (List.map_inj_right (fun a b hab => Sym.data.inj hab)).mp hlm
  · exact Sym.data.inj hh
  · exact (List.map_inj_right (fun a b hab => Sym.data.inj hab)).mp hr

/-! ## §4 `simStep` 的左移两支（`InterpStepTM` 已有右移/不动，这里补左移） -/
/-- 左移 + 左带非空：吃掉最近的 `b`，写符号压进右带。 -/
theorem simStep_left_cons (c : MachineCode) (cfg : SimCfg)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.left)
    (b : ℕ) (l' : List ℕ) (hl : cfg.left = b :: l') :
    c.simStep cfg = ⟨(c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k,
      l', b, (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m :: cfg.right⟩ := by
  rw [c.simStep_of_not_halted cfg hnh]
  simp only [MachineCode.stepCore, MachineCode.normalize, hl, hdir]
/-- 左移 + 左带空：走进一格空白（`c.blank % c.m`）。 -/
theorem simStep_left_nil (c : MachineCode) (cfg : SimCfg)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.left)
    (hleft : cfg.left = []) :
    c.simStep cfg = ⟨(c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k,
      [], c.blank % c.m, (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m :: cfg.right⟩ := by
  rw [c.simStep_of_not_halted cfg hnh]
  simp only [MachineCode.stepCore, MachineCode.normalize, hleft, hdir]

/-! ## §5 精确桥：两边同乘 `revLeftCfg`（左带反转），没有 `hleft` -/
/-- **右移精确桥（镜像共轭）**：`simStep` 作用在反转左带的配置上 =
链出口配置的反转。 -/
theorem simStep_mirror_right (c : MachineCode) (cfg : SimCfg) (k' aNum : ℕ)
    (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k)
    (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.right)
    (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) :
    c.simStep (revLeftCfg cfg) = revLeftCfg (moveRightCons ⟨k', cfg.left, aNum, cfg.right⟩ r1 rs) := by
  have hnh' : ¬ ((revLeftCfg cfg).state % c.k = c.accept % c.k ∨ (revLeftCfg cfg).state % c.k = c.reject % c.k) := by
    simpa [revLeftCfg] using hnh
  have hdir' : MachineCode.dirOf (c.lookupRule ((revLeftCfg cfg).state % c.k) ((revLeftCfg cfg).head % c.m)).dir = Dir.right := by
    simpa [revLeftCfg] using hdir
  have hr' : (revLeftCfg cfg).right = r1 :: rs := by simpa [revLeftCfg] using hr
  rw [simStep_right c (revLeftCfg cfg) hnh' hdir' r1 rs hr']
  simp [revLeftCfg, moveRightCons, hk', haN, List.reverse_append]
/-- **左移精确桥（镜像共轭）**：前提只有 `cfg.left = pre ++ [d]` + 方向/状态判据。 -/
theorem simStep_mirror_left (c : MachineCode) (cfg : SimCfg) (k' aNum : ℕ)
    (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k)
    (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.left)
    (pre : List ℕ) (d : ℕ) (hl : cfg.left = pre ++ [d]) :
    c.simStep (revLeftCfg cfg) = revLeftCfg ⟨k', pre, d, aNum :: cfg.right⟩ := by
  have hnh' : ¬ ((revLeftCfg cfg).state % c.k = c.accept % c.k ∨ (revLeftCfg cfg).state % c.k = c.reject % c.k) := by
    simpa [revLeftCfg] using hnh
  have hdir' : MachineCode.dirOf (c.lookupRule ((revLeftCfg cfg).state % c.k) ((revLeftCfg cfg).head % c.m)).dir = Dir.left := by
    simpa [revLeftCfg] using hdir
  have hl' : (revLeftCfg cfg).left = d :: pre.reverse := by simp [revLeftCfg, hl]
  rw [simStep_left_cons c (revLeftCfg cfg) hnh' hdir' d pre.reverse hl']
  simp [revLeftCfg, hk', haN]
/-- **左带空精确桥（镜像共轭）**：空白符取 `c.blank % c.m` 时逐字对上 `moveLeftBlank`。 -/
theorem simStep_mirror_left_blank (c : MachineCode) (cfg : SimCfg) (k' aNum : ℕ)
    (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k)
    (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.left)
    (hleft : cfg.left = []) :
    c.simStep (revLeftCfg cfg) =
      revLeftCfg (moveLeftBlank ⟨k', cfg.left, cfg.head, cfg.right⟩ (c.blank % c.m) aNum) := by
  have hnh' : ¬ ((revLeftCfg cfg).state % c.k = c.accept % c.k ∨ (revLeftCfg cfg).state % c.k = c.reject % c.k) := by
    simpa [revLeftCfg] using hnh
  have hdir' : MachineCode.dirOf (c.lookupRule ((revLeftCfg cfg).state % c.k) ((revLeftCfg cfg).head % c.m)).dir = Dir.left := by
    simpa [revLeftCfg] using hdir
  have hl' : (revLeftCfg cfg).left = [] := by simpa [revLeftCfg] using hleft
  rw [simStep_left_nil c (revLeftCfg cfg) hnh' hdir' hl']
  simp [revLeftCfg, moveLeftBlank, hk', haN]

/-! ## §6 不经镜像的直接形式：`hleft` 的精确替代 -/
/-- **右移直接桥的充要条件**：两边等 ⟺ 左带每一格都等于写符号 `aNum`。
（`cfg.left = []` 只是充分条件之一；`cfg.left = [aNum, aNum]` 也行。反例见文末 `example`。） -/
theorem simStep_right_bridge_iff (c : MachineCode) (cfg : SimCfg) (width k' aNum : ℕ)
    (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k)
    (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.right)
    (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) :
    (layoutFixed width (c.simStep cfg)
        = layoutFixed width (moveRightCons ⟨k', cfg.left, aNum, cfg.right⟩ r1 rs))
      ↔ ∀ x ∈ cfg.left, x = aNum := by
  have hs : c.simStep cfg = ⟨k', aNum :: cfg.left, r1, rs⟩ := by
    rw [simStep_right c cfg hnh hdir r1 rs hr, ← hk', ← haN]
  rw [hs]
  constructor
  · intro h
    have hinj := layoutFixed_left_inj width k' (aNum :: cfg.left) (cfg.left ++ [aNum]) r1 r1 rs rs
      (by simpa [moveRightCons] using h)
    exact (cons_eq_append_singleton_iff aNum cfg.left).mp hinj.1
  · intro h
    rw [show aNum :: cfg.left = cfg.left ++ [aNum] from
      (cons_eq_append_singleton_iff aNum cfg.left).mpr h]
    simp [moveRightCons]
/-- **左移直接桥的充要条件**（`cfg.left = pre ++ [d]`）：两边等 ⟺ 左带每一格都等于 `d`。 -/
theorem simStep_left_bridge_iff (c : MachineCode) (cfg : SimCfg) (width k' aNum : ℕ)
    (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k)
    (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.left)
    (pre : List ℕ) (d : ℕ) (hl : cfg.left = pre ++ [d]) :
    (layoutFixed width (c.simStep cfg) = layoutFixed width ⟨k', pre, d, aNum :: cfg.right⟩)
      ↔ ∀ x ∈ cfg.left, x = d := by
  cases pre with
  | nil =>
      have hl' : cfg.left = d :: ([] : List ℕ) := by rw [hl]; rfl
      have hs : c.simStep cfg = ⟨k', [], d, aNum :: cfg.right⟩ := by
        rw [simStep_left_cons c cfg hnh hdir d [] hl', ← hk', ← haN]
      rw [hs]
      constructor
      · intro _ x hx
        rw [hl] at hx
        simpa using hx
      · intro _; rfl
  | cons e t =>
      have hl' : cfg.left = e :: (t ++ [d]) := by rw [hl]; rfl
      have hs : c.simStep cfg = ⟨k', t ++ [d], e, aNum :: cfg.right⟩ := by
        rw [simStep_left_cons c cfg hnh hdir e (t ++ [d]) hl', ← hk', ← haN]
      rw [hs]
      constructor
      · intro heq
        obtain ⟨htail, hhead, _⟩ := layoutFixed_left_inj width k' (t ++ [d]) (e :: t) e d
          (aNum :: cfg.right) (aNum :: cfg.right) heq
        have ht : ∀ x ∈ t, x = d := by
          rw [hhead] at htail
          exact (cons_eq_append_singleton_iff d t).mp htail.symm
        intro x hx
        rw [hl'] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hhead
        · rcases List.mem_append.mp hx with hx | hx
          · exact ht x hx
          · simpa using hx
      · intro hall
        have he : e = d := hall e (by rw [hl']; simp)
        have ht : ∀ x ∈ t, x = d := fun x hx => hall x (by rw [hl']; simp [hx])
        rw [show t ++ [d] = d :: t from ((cons_eq_append_singleton_iff d t).mpr ht).symm, he]
/-- **左带空直接桥**：两边左带都是空，`hleft` 是这一支的前提本身（不含额外的顺序假设），故精确成立。 -/
theorem simStep_left_blank_bridge (c : MachineCode) (cfg : SimCfg) (width k' aNum : ℕ)
    (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k)
    (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.left)
    (hleft : cfg.left = []) :
    layoutFixed width (c.simStep cfg)
      = layoutFixed width (moveLeftBlank ⟨k', cfg.left, cfg.head, cfg.right⟩ (c.blank % c.m) aNum) := by
  have hs : c.simStep cfg = ⟨k', [], c.blank % c.m, aNum :: cfg.right⟩ := by
    rw [simStep_left_nil c cfg hnh hdir hleft, ← hk', ← haN]
  rw [hs]
  simp [moveLeftBlank]

/-! ### §6b 反例（机检）：`hleft` 去掉后的直接等号是假的
`k = m = 2`、唯一规则 `(0,0) ↦ (0,0,右)`、`accept = reject = 1`；
`cfg = ⟨0, [1], 0, [0]⟩`。右移后 `simStep` 左带是 `[0,1]`，链出口是 `[1,0]`，两者布局不等。 -/
/-- 反例机器：`(0,0) ↦ (0,0,→)`。 -/
def cexC : MachineCode :=
  { k := 2, m := 2, start := 0, accept := 1, reject := 1, blank := 0, inp0 := 0, inp1 := 1,
    rules := [⟨0, 0, 0, 0, 1⟩] }
/-- 反例配置：左带 `[1]`、头下 `0`、右带 `[0]`。 -/
def cexCfg : SimCfg := ⟨0, [1], 0, [0]⟩
example : layoutFixed 1 (cexC.simStep cexCfg)
    ≠ layoutFixed 1 (moveRightCons ⟨0, cexCfg.left, 0, cexCfg.right⟩ 0 []) := by
  decide
/-- 同一台机器上左带 `[0]`（全等于写符号 `0`）时直接桥**成立**：`cfg.left = []` 不是必要的。 -/
example : layoutFixed 1 (cexC.simStep ⟨0, [0], 0, [0]⟩)
    = layoutFixed 1 (moveRightCons ⟨0, [0], 0, [0]⟩ 0 []) := by
  decide

/-! ## §7 五段链出口的零前提桥 -/
/-- 五段链的入口格局（与 `chain5_tape_right` / `chain5_tape_left` 的入口逐字相同）。 -/
abbrev chainEntry (width : ℕ) (cfg : SimCfg) :
    Cfg (((((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk) ⊕ Qmv) Sym :=
  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft)))),
    Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse,
    Sym.data cfg.head, cfg.right.map Sym.data⟩
/-- 五段链的总步数（与 `chain5_steps` 同形）。 -/
abbrev chainSteps (L width : ℕ) : ℕ := 2 * L + 8 + 1 + (L + width + 2) + 1 + width + 1 + (L + 2) + 1 + 4
/-- **右移：链出口带子 = `layoutFixed (revLeftCfg (simStep (revLeftCfg cfg)))`，无 `hleft`。** -/
theorem chain5_tape_right_mirror (c : MachineCode) (cfg : SimCfg) (a' : Sym) (aNum : ℕ)
    (ha' : a' = Sym.data aNum) (width k' : ℕ) (w : Sym) (BS' : List Sym)
    (hBS : stateBlock width cfg.state = w :: BS')
    (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k)
    (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.right)
    (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) :
    tapeOf ((chain5 a' (cfg.left.length + width + 2) width k' Dir.right).run
        (chainSteps cfg.left.length width) (chainEntry width cfg))
      = layoutFixed width (revLeftCfg (c.simStep (revLeftCfg cfg))) := by
  rw [chain5_tape_right c cfg a' aNum ha' width k' w BS' hBS r1 rs hr,
    simStep_mirror_right c cfg k' aNum hk' haN hnh hdir r1 rs hr, revLeftCfg_invol]
/-- **左移：链出口带子 = `layoutFixed (revLeftCfg (simStep (revLeftCfg cfg)))`，前提只有
`cfg.left = pre ++ [d]`。** -/
theorem chain5_tape_left_mirror (c : MachineCode) (cfg : SimCfg) (a' : Sym) (aNum : ℕ)
    (ha' : a' = Sym.data aNum) (width k' : ℕ) (w : Sym) (BS' : List Sym)
    (hBS : stateBlock width cfg.state = w :: BS')
    (hk' : k' = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).s' % c.k)
    (haN : aNum = (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).a' % c.m)
    (hnh : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k))
    (hdir : MachineCode.dirOf (c.lookupRule (cfg.state % c.k) (cfg.head % c.m)).dir = Dir.left)
    (pre : List ℕ) (d : ℕ) (hl : cfg.left = pre ++ [d]) :
    tapeOf ((chain5 a' (cfg.left.length + width + 2) width k' Dir.left).run
        (chainSteps cfg.left.length width) (chainEntry width cfg))
      = layoutFixed width (revLeftCfg (c.simStep (revLeftCfg cfg))) := by
  rw [chain5_tape_left c cfg a' aNum ha' width k' w BS' hBS pre d hl,
    simStep_mirror_left c cfg k' aNum hk' haN hnh hdir pre d hl, revLeftCfg_invol]

/-! ## 公理自检 -/
#print axioms layoutFixed_left_inj
#print axioms simStep_left_cons
#print axioms simStep_mirror_right
#print axioms simStep_mirror_left
#print axioms simStep_mirror_left_blank
#print axioms simStep_right_bridge_iff
#print axioms simStep_left_bridge_iff
#print axioms simStep_left_blank_bridge
#print axioms chain5_tape_right_mirror
#print axioms chain5_tape_left_mirror
end SimStepBridge
end PvsNP