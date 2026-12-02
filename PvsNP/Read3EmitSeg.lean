import PvsNP.Read3EmitRun
import PvsNP.LayeredSim

/-!
# L7bx · 发带四段尝试串成 `Seg` 链（契约的第一次真实使用）

结论先说：**串不成**。`Seg` 要的是 `M.run n entry = exit`（真跑机）。逐段核对后：

* 段 1 / 段 4 是**左走**，在 `phDone` 上 δ 恒左 ⇒ 真是 `run`，能落成 `Seg`。
* 段 2 是**右走**，但 `phDone` 上 δ 恒左，机器根本不会右走 ⇒ **不是 `run`**
  （`seg2_not_run`，一条否定证据）。
* 段 3 是纯带面追加（0 步，`c2 ≠ c3`）⇒ 不是 `run`。
* 即使只拼两段真跑（段 1 + 段 4），接缝也不等
  （`seg1.exit.left = []`，`c3.left = sep :: segLeft`）⇒ `Seg.chain = none`。

前提（摆明）：
* `hne : readerExit.state ≠ (E k).accept` —— **accept 的相位就是 `phDone`**，
  当 `nq' % 2^k = na' = nd = 0` 时读机出口态等于 accept、机器立刻停机、走带不发生；
* `run = walkLeft` 的桥只对 `phDone` 相位成立（δ 恒左）。

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace Read3Emit

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (pref cellm)
open PvsNP.LayeredSim (Seg)

/-! ## 1. 桥：`phDone` 上 `run = walkLeft` -/

/-- 左走带不改状态。 -/
theorem walkLeft_state {Q' Ω : Type} [DecidableEq Q'] (M : TM Q' Ω) :
    ∀ (n : ℕ) (c : Cfg Q' Ω), (M.walkLeft n c).state = c.state
  | 0, _ => rfl
  | n + 1, c => by
      rw [TM.walkLeft_succ, walkLeft_state M n (M.move c.state c.left c.head c.right Dir.left)]
      cases c with
      | mk s l g r => cases l <;> simp [TM.move]

/-- 若 `q` 上 δ 恒左且 `q` 不停机，则单步 = `walkLeft 1`。 -/
theorem step_eq_walkLeft_of {Q' Ω : Type} [DecidableEq Q']
    (M : TM Q' Ω) (q : Q') (hδ : ∀ a, M.δ q a = (q, a, Dir.left))
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject) (c : Cfg Q' Ω) (hq : c.state = q) :
    M.step c = M.walkLeft 1 c := by
  subst hq
  have hnot : ¬ M.halted c := by
    intro h
    rcases h with h | h
    · exact hacc h
    · exact hrej h
  simp [TM.step, TM.walkLeft, hnot, hδ]

/-- 桥：`n` 步 = `walkLeft n`（状态恒在 `q`，`q` 不停机）。 -/
theorem run_eq_walkLeft_of {Q' Ω : Type} [DecidableEq Q']
    (M : TM Q' Ω) (n : ℕ) (q : Q') (hδ : ∀ a, M.δ q a = (q, a, Dir.left))
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject) :
    ∀ (c : Cfg Q' Ω), c.state = q → M.run n c = M.walkLeft n c := by
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hq
    have hst : (M.step c).state = q := by
      rw [step_eq_walkLeft_of M q hδ hacc hrej c hq, walkLeft_state M 1 c, hq]
    show M.run n (M.step c) = M.walkLeft (n + 1) c
    rw [ih (M.step c) hst, step_eq_walkLeft_of M q hδ hacc hrej c hq, TM.walkLeft_succ]
    rfl

/-! ## 2. `readerExit` 一族的 δ / 非停机事实 -/

/-- 出口状态的 δ 恒左（唯一改动的那一步：`phDone` 回扫）。 -/
theorem c0_delta (k nq na nq' na' nd : ℕ) :
    ∀ g : Γ, (E k).δ ((c0 k nq na nq' na' nd).state) g
      = ((c0 k nq na nq' na' nd).state, g, Dir.left) := by
  intro g
  simp [E, read3EmitTM, r3eδ, c0, readerExit, PvsNP.Read3Fixed.phDone]

/-- 同一状态下 δ 不是右移（右走段（段 2）因此不是真跑）。 -/
theorem c0_delta_ne_right (k nq na nq' na' nd : ℕ) :
    (E k).δ ((c0 k nq na nq' na' nd).state) (some V3Sym.sep)
      ≠ ((c0 k nq na nq' na' nd).state, some V3Sym.sep, Dir.right) := by
  rw [c0_delta k nq na nq' na' nd]
  intro h
  exact (fun hh => by cases hh) (Prod.mk.inj h).2

/-- 出口状态不是 reject（相位 `phDone ≠ phBad`）。 -/
theorem c0_ne_rej (k nq na nq' na' nd : ℕ) :
    (c0 k nq na nq' na' nd).state ≠ (E k).reject := by
  intro h
  have hp : PvsNP.Read3Fixed.phDone = PvsNP.Read3Fixed.phBad := by
    simpa [c0, readerExit, E, read3EmitTM, PvsNP.Read3Fixed.rejQf]
      using congrArg (fun s => s.2.2.2.1) h
  exact (fun hh => by cases hh) hp

/-! ## 3. 真跑的段落成 `Seg` -/

/-- 段 1：`c0` 左走整段左带。 -/
def seg1Seg (k nq na nq' na' nd : ℕ)
    (hne : (c0 k nq na nq' na' nd).state ≠ (E k).accept) : Seg (E k) where
  n := (c0 k nq na nq' na' nd).left.length
  entry := c0 k nq na nq' na' nd
  exit := ⟨(c0 k nq na nq' na' nd).state, [], some V3Sym.sep,
    cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd⟩
  run_eq := (run_eq_walkLeft_of (E k) _ _ (c0_delta k nq na nq' na' nd) hne
    (c0_ne_rej k nq na nq' na' nd) (c0 k nq na nq' na' nd) rfl).trans
      (seg1_walk k nq na nq' na' nd)

/-- 段 4：`c3` 左走整段左带，落到 `c4`。 -/
def seg4Seg (k nq na nq' na' nd s : ℕ)
    (hne : (c0 k nq na nq' na' nd).state ≠ (E k).accept) : Seg (E k) where
  n := (c3 k nq na nq' na' nd s).left.length
  entry := c3 k nq na nq' na' nd s
  exit := c4 k nq na nq' na' nd s
  run_eq := (run_eq_walkLeft_of (E k) _ _ (c0_delta k nq na nq' na' nd) hne
    (c0_ne_rej k nq na nq' na' nd) (c3 k nq na nq' na' nd s) rfl).trans
      (seg4_walk k nq na nq' na' nd s)

/-- **只看真跑的段**：链里只有段 1 与段 4（段 2 右走、段 3 补带都不是 `run`）。 -/
def emitSeg (k nq na nq' na' nd s : ℕ)
    (hne : (c0 k nq na nq' na' nd).state ≠ (E k).accept) : List (Seg (E k)) :=
  [seg1Seg k nq na nq' na' nd hne, seg4Seg k nq na nq' na' nd s hne]

/-- 四段步数（写实不化简；段 2 的右走与段 3 的补带都按 `L7br` 口径计数）。 -/
theorem read3EmitSeg_steps (k nq na nq' na' nd s : ℕ)
    (hne : (c0 k nq na nq' na' nd).state ≠ (E k).accept) :
    (seg1Seg k nq na nq' na' nd hne).n + 3 * (k + 1) + 0
        + (seg4Seg k nq na nq' na' nd s hne).n
      = (c0 k nq na nq' na' nd).left.length + 3 * (k + 1) + 0
        + (c3 k nq na nq' na' nd s).left.length := by
  simp [seg1Seg, seg4Seg]

/-! ## 4. 段 2 不是 `run`（否定证据） -/

/-- 段 2 的右走不是 `E` 的一步：左走与右走之后左带长度不同。 -/
theorem seg2_not_run (k nq na nq' na' nd : ℕ)
    (hne : (c0 k nq na nq' na' nd).state ≠ (E k).accept) :
    (E k).step (c1 k nq na nq' na' nd)
      ≠ (E k).walkRight 1 (c1 k nq na nq' na' nd) := by
  have hstep : (E k).step (c1 k nq na nq' na' nd)
      = (E k).walkLeft 1 (c1 k nq na nq' na' nd) :=
    step_eq_walkLeft_of (E k) ((c0 k nq na nq' na' nd).state)
      (c0_delta k nq na nq' na' nd) hne (c0_ne_rej k nq na nq' na' nd) _ rfl
  rw [hstep]
  intro heq
  have hl := congrArg (fun c => c.left.length) heq
  simp [TM.walkLeft, TM.walkRight, TM.move, c1] at hl
  split at hl <;> simp at hl

/-! ## 5. 接缝断 ⇒ `chain = none` -/

/-- 段 1 出口与段 4 入口不等：左带长度 `0` vs `1 + |segLeft|`。 -/
theorem seg1_exit_ne_c3 (k nq na nq' na' nd s : ℕ)
    (hne : (c0 k nq na nq' na' nd).state ≠ (E k).accept) :
    (seg1Seg k nq na nq' na' nd hne).exit ≠ c3 k nq na nq' na' nd s := by
  intro h
  have hl := congrArg (fun c => c.left.length) h
  simp [seg1Seg, c3] at hl

/-- 两段接缝断 ⇒ `chain` 为 `none`。 -/
theorem Seg.chain_pair_none {Q' Ω : Type} [DecidableEq Q'] [DecidableEq Ω]
    (M : TM Q' Ω) (A B : Seg M) (h : A.exit ≠ B.entry) :
    Seg.chain M [A, B] = none := by
  show (if h' : A.exit = B.entry then
      some (Seg.trans_same M A B h') else none) = none
  split
  · next h' => exact absurd h' h
  · rfl

/-- **本行结论**：`emitSeg` 串不成链（接缝真断）。 -/
theorem emitSeg_chain_none (k nq na nq' na' nd s : ℕ)
    (hne : (c0 k nq na nq' na' nd).state ≠ (E k).accept) :
    Seg.chain (E k) (emitSeg k nq na nq' na' nd s hne) = none := by
  show Seg.chain (E k) [seg1Seg k nq na nq' na' nd hne,
      seg4Seg k nq na nq' na' nd s hne] = none
  exact Seg.chain_pair_none (E k) _ _
    (seg1_exit_ne_c3 k nq na nq' na' nd s hne)

/-! ## 6. 末步状态置位：1 步 `run` 不可能 -/

/-- `phDone` 上单步不改状态（δ 恒左）。 -/
theorem phDone_step_state (k nq na nq' na' nd s : ℕ)
    (hne : (c4 k nq na nq' na' nd s).state ≠ (E k).accept)
    (hrej : (c4 k nq na nq' na' nd s).state ≠ (E k).reject) :
    ((E k).step (c4 k nq na nq' na' nd s)).state
      = (c4 k nq na nq' na' nd s).state := by
  have hstep : (E k).step (c4 k nq na nq' na' nd s)
      = (E k).walkLeft 1 (c4 k nq na nq' na' nd s) :=
    step_eq_walkLeft_of (E k) ((c0 k nq na nq' na' nd).state)
      (c0_delta k nq na nq' na' nd) hne hrej _ rfl
  rw [hstep, walkLeft_state]

/-- **末步置位的否定证据**：`c4` 跑 1 步到不了 `emitFrame`（状态不变，`accQf ≠ c4.state`）。 -/
theorem no_one_step_to_acc (k nq na nq' na' nd s : ℕ)
    (hne : (c4 k nq na nq' na' nd s).state ≠ (E k).accept) :
    (E k).run 1 (c4 k nq na nq' na' nd s)
      ≠ emitFrame k [na', nq', na] nd [] s [] := by
  have hrej : (c4 k nq na nq' na' nd s).state ≠ (E k).reject := by
    have h := c0_ne_rej k nq na nq' na' nd
    simpa [c4, c3] using h
  intro h
  have hs := congrArg (fun c => c.state) h
  rw [show (E k).run 1 (c4 k nq na nq' na' nd s)
        = (E k).step (c4 k nq na nq' na' nd s) from rfl,
      phDone_step_state k nq na nq' na' nd s hne hrej] at hs
  simp [emitFrame] at hs
  exact hne hs

#print axioms walkLeft_state
#print axioms run_eq_walkLeft_of
#print axioms c0_delta
#print axioms c0_delta_ne_right
#print axioms c0_ne_rej
#print axioms seg1Seg
#print axioms seg4Seg
#print axioms read3EmitSeg_steps
#print axioms seg2_not_run
#print axioms seg1_exit_ne_c3
#print axioms emitSeg_chain_none
#print axioms no_one_step_to_acc

end Read3Emit
end PvsNP
