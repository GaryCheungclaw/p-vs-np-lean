import PvsNP.MulVarBlankNorm
import PvsNP.SliceFamilyFront

/-!
# L152 · `In` 桥 + 编码带机器的 `Station` 契约模板

L129 §5 的提醒：`TM.inp : Bool → Γ` 只映射**单符号**，所以块编码带机器**不能**用
`TM.init` 表述正确性；正确性必须在 `Cfg`/`Triple` 层写，并且前提是「带子 = `encList w`」。
本文件把这个前提做成**机器级的接口**，并给出把块带机器接成 `Station` 的模板。

## 交付

1. `entryCfg`：`List Γ` 输入 → 配置（读头停在第一个符号，左空右余）。
2. **`In` 桥**（`ofTap_bz` / `bz_entry_content`）：
   * `Station` 的入口格局 `ofTap (blockSim …).start (tap (bz …))` **逐字就是** `bz …`；
   * 不加补白时，`bz` 起点的「头 + 右文」**恰好等于** `encList w`（L129 §5 要的形状）。
3. `station_of_inv`：`Station` 模板（不变量版）——只要有一条「排除停机态、对 `step` 封闭」
   的不变量，`Station.safe` 白送，剩下的只有 `exit`。
4. `blockSim_run_safe`：块模拟机的不变量 `state.ph ≠ Ph.halt` 对所有步数封闭
   ⇒ **`blockSim` 段机器的 `safe` 零前提**。
5. `station_of_blockSim`：编码带机器的 `Station` 模板（入口 = `bz (padCfg … N N)`）。
6. **诚实结论** `blockSim_never_accept` / `blockSim_exit_impossible`：
   `blockSim` 的 `δ` 永不产出 `Ph.halt`，所以**纯 `blockSim` 机器永远到不了 `accept`**，
   `Station.exit`（要求落到 `M.accept`）对它是**不可满足**的。缺的那一件写在
   `NOTES_L152_INBRIDGE.md`：一个可停机的 `blockSim` 变体（落地 gadget），
   或者一条不要求 `accept` 的段契约。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarInBridge

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlankNorm
open PvsNP.BlankNorm.Enc10
open PvsNP.HeadTM3 (ΓH hz)
open PvsNP.MulVarBits (encList enc10)
open PvsNP.EnumChainFull (Triple tap ofTap ofTap_tap PaddedTape)
open PvsNP.SliceFamilyFront (Station)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-! ## 1. 入口配置：`List Γ` 输入 → 配置 -/

/-- 入口配置：读头停在 `w` 的第一个符号，左带空、右带余下 `w`。
`w = []` 时退到默认符号 `dflt`（与 `TM.init []` 用 `M.blank` 同款约定）。 -/
def entryCfg (q : Q) (dflt : Γ) : List Γ → Cfg Q Γ
  | [] => ⟨q, [], dflt, []⟩
  | g :: gs => ⟨q, [], g, gs⟩

@[simp] theorem entryCfg_state (q : Q) (dflt : Γ) (w : List Γ) :
    (entryCfg q dflt w).state = q := by
  cases w <;> rfl

@[simp] theorem entryCfg_left (q : Q) (dflt : Γ) (w : List Γ) :
    (entryCfg q dflt w).left = [] := by
  cases w <;> rfl

/-! ## 2. `In` 桥：`Station` 的入口格局 = `bz` -/

/-- `bz` 的状态分量就是 `blockSim` 的 `start`（只要被模拟机在 `M.start`）。
这是「`In` 桥」的第一半：`Station` 只能从 `M.start` 起跑，而 `bz` 的状态必须与它一致。 -/
theorem bz_state_eq_start (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (c : Cfg Q Γ) (hc : c.state = M.start) :
    (bz M e c).state = (blockSim M e dec).start := by
  show (⟨c.state, Ph.r0, M.blank, Dir.stay, none, none, none⟩ : BState Q Γ) = _
  rw [hc]
  rfl

/-- **`In` 桥（状态面）**：`ofTap (blockSim …).start (tap (bz …)) = bz …`。
即 `Station` 的入口格局就是 `bz` 编码格局本身。 -/
theorem ofTap_bz (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (c : Cfg Q Γ) (hc : c.state = M.start) :
    ofTap (blockSim M e dec).start (tap (bz M e c)) = bz M e c := by
  rw [← bz_state_eq_start M e dec c hc, ofTap_tap]

/-! ## 3. `In` 桥（内容面）：带子 = `encList w` -/

/-- `enc10` 逐字就是 `encBlk` 的 4 格（块编码一字未改，`encBlk` 只是重新组包）。 -/
theorem enc10_eq_blkList (g : ΓH) :
    enc10 g = [(encBlk g).c0, (encBlk g).c1, (encBlk g).c2, (encBlk g).c3] := by
  revert g; decide

/-- `encList4 encBlk` 与 `MulVarBits.encList` **逐字一致**（同一份整带编码）。 -/
theorem encList4_encBlk (w : List ΓH) : encList4 encBlk w = encList w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
      show (encBlk g).c0 :: (encBlk g).c1 :: (encBlk g).c2 :: (encBlk g).c3 ::
          encList4 encBlk gs = enc10 g ++ encList gs
      rw [enc10_eq_blkList g, ih]
      rfl

/-- 非空输入时 `bz` 起点左带为空（读头在整段编码的第一个格）。 -/
theorem bz_entry_left (M : TM Q ΓH) (g : ΓH) (gs : List ΓH) :
    (bz M encBlk (entryCfg M.start hz (g :: gs))).left = [] := rfl

/-- **`In` 桥（内容面，核心）**：不加补白的 `bz` 起点，其「头 + 右文」**恰好是 `encList w`**。
这就是 L129 §5 要求的机器级前提「带子 = `encList w`」——正确性定理可以直接吃它。 -/
theorem bz_entry_content (M : TM Q ΓH) (g : ΓH) (gs : List ΓH) :
    (bz M encBlk (entryCfg M.start hz (g :: gs))).head ::
        (bz M encBlk (entryCfg M.start hz (g :: gs))).right = encList (g :: gs) := by
  show (encBlk g).c0 :: ((encBlk g).c1 :: (encBlk g).c2 :: (encBlk g).c3 ::
        encList4 encBlk gs) = encList (g :: gs)
  rw [encList4_encBlk]
  show (encBlk g).c0 :: ((encBlk g).c1 :: (encBlk g).c2 :: (encBlk g).c3 ::
        encList gs) = enc10 g ++ encList gs
  rw [enc10_eq_blkList g]
  rfl

/-! ## 4. `Station` 模板（不变量版）：`safe` 白送 -/

/-- 一条对 `step` 封闭的不变量 ⇒ 对 `run` 封闭。 -/
theorem inv_run {Q' α : Type} [DecidableEq Q'] (M : TM Q' α) (inv : Cfg Q' α → Prop)
    (hstep : ∀ c, inv c → inv (M.step c)) :
    ∀ (c : Cfg Q' α) (k : ℕ), inv c → inv (M.run k c) := by
  intro c k
  induction k generalizing c with
  | zero => intro h; exact h
  | succ k ih => intro h; exact ih (M.step c) (hstep c h)

/-- **`Station` 模板（不变量版）**：机器若有「排除停机态 + 对 `step` 封闭」的不变量，
则 `Station.safe` **零前提**成立；只剩 `exit` 要单独证。 -/
theorem station_of_inv (M : TM Q (Option Bool)) (In Out : ℕ → Triple) (p : ℕ → ℕ)
    (hblank : M.blank = none)
    (hexit : ∀ n, ∃ L a R,
      M.run (p n) (ofTap M.start (In n)) = ⟨M.accept, L, a, R⟩ ∧
        PaddedTape (Out n) ⟨L, a, R⟩)
    (inv : Cfg Q (Option Bool) → Prop)
    (hinit : ∀ n, inv (ofTap M.start (In n)))
    (hstep : ∀ c, inv c → inv (M.step c))
    (hexcl : ∀ c, inv c → c.state ≠ M.accept ∧ c.state ≠ M.reject) :
    Station M In Out p where
  blank_none := hblank
  exit := hexit
  safe := by
    intro n j _
    exact hexcl _ (inv_run M inv hstep _ j (hinit n))

/-! ## 5. 块模拟机的 `safe` 零前提：相位 `≠ halt` 对 `step` 封闭 -/

/-- `move` 不改状态。 -/
theorem move_state (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M.move s l a r d).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- `blockSim` 一步之后的状态 = `δ` 给出的新状态。 -/
theorem blockSim_step_state (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (c : Cfg (BState Q Γ) (Option Bool)) (h : c.state.ph ≠ Ph.halt) :
    ((blockSim M e dec).step c).state = ((blockSim M e dec).δ c.state c.head).1 := by
  obtain ⟨q, l, a, r⟩ := c
  have hnh : ¬ (blockSim M e dec).halted ⟨q, l, a, r⟩ := by
    rintro (h1 | h1)
    · exact h (congrArg (fun s : BState Q Γ => s.ph) h1)
    · exact h (congrArg (fun s : BState Q Γ => s.ph) h1)
  have hstep := PvsNP.BlankNorm.step_eq_move (M := blockSim M e dec)
    (q := q) (l := l) (a := a) (r := r)
    (q' := ((blockSim M e dec).δ q a).1) (a' := ((blockSim M e dec).δ q a).2.1)
    (d := ((blockSim M e dec).δ q a).2.2) rfl hnh
  rw [hstep]
  exact move_state (blockSim M e dec) _ _ _ _ _

/-- `blockSim` 的 `δ` 永不产出 `Ph.halt` ⇒ 相位 `≠ halt` 对一步封闭。 -/
theorem blockSim_step_ph_ne (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (c : Cfg (BState Q Γ) (Option Bool)) (h : c.state.ph ≠ Ph.halt) :
    ((blockSim M e dec).step c).state.ph ≠ Ph.halt := by
  rw [blockSim_step_state M e dec c h]
  obtain ⟨st, l, a, r⟩ := c
  obtain ⟨q, ph, a0, d0, c0, c1, c2⟩ := st
  have h' : ph ≠ Ph.halt := h
  cases ph with
  | halt => simp only [blockSim]; exact h'
  | r0 | r1 | r2 | rw | w2 | w1 | w0 | m0 | m1 | m2 | m3 =>
      simp only [blockSim]; decide

/-- 相位 `≠ halt` 对所有步数封闭。 -/
theorem blockSim_run_ph_ne (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (j : ℕ) (c : Cfg (BState Q Γ) (Option Bool)) (h : c.state.ph ≠ Ph.halt) :
    ((blockSim M e dec).run j c).state.ph ≠ Ph.halt := by
  induction j generalizing c with
  | zero => exact h
  | succ j ih =>
      exact ih ((blockSim M e dec).step c) (blockSim_step_ph_ne M e dec c h)

/-- **块模拟机的 `safe` 零前提**：`accept`/`reject` 的相位都是 `halt`，
而模拟器从相位 `r0` 起永不进 `halt` ⇒ 任意步数都不撞停机态。 -/
theorem blockSim_run_safe (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (j : ℕ) (c : Cfg (BState Q Γ) (Option Bool)) (h : c.state.ph ≠ Ph.halt) :
    ((blockSim M e dec).run j c).state ≠ (blockSim M e dec).accept ∧
      ((blockSim M e dec).run j c).state ≠ (blockSim M e dec).reject := by
  have hp := blockSim_run_ph_ne M e dec j c h
  refine ⟨?_, ?_⟩
  · intro heq; exact hp (congrArg (fun s : BState Q Γ => s.ph) heq)
  · intro heq; exact hp (congrArg (fun s : BState Q Γ => s.ph) heq)

/-! ## 6. 编码带机器的 `Station` 模板（具体：`blockSim`） -/

/-- **编码带机器的 `Station` 契约模板**。

* 入口：`In n = tap (bz (padCfg (entryCfg M.start dflt (w n)) N N))`（编码带 + 两侧 `N` 格补白，
  与 `mulU_onBlocks_run'` / `addU_onBlocks_run'` 的起点形状**逐字一致**）；
* 出口：`Out n`，只要能在 `11 * N n` 块步后落到 `blockSim` 的 `accept` 且带子是 `Out n` 的空白加宽版；
* `safe` **不需要假设**（`blockSim_run_safe` 白送）。

⇒ 一台块带机器要当 `Station`，唯一要干的事就是证明 `hexit`。 -/
theorem station_of_blockSim (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (cIn : ℕ → Cfg Q Γ) (N : ℕ → ℕ) (Out : ℕ → Triple)
    (hstart : ∀ n, (cIn n).state = M.start)
    (hexit : ∀ n, ∃ L a R,
      (blockSim M e dec).run (11 * N n) (bz M e (padCfg M (cIn n) (N n) (N n)))
        = ⟨(blockSim M e dec).accept, L, a, R⟩ ∧ PaddedTape (Out n) ⟨L, a, R⟩) :
    Station (blockSim M e dec)
      (fun n => tap (bz M e (padCfg M (cIn n) (N n) (N n)))) Out (fun n => 11 * N n) where
  blank_none := rfl
  exit := by
    intro n
    obtain ⟨L, a, R, hrun, hpad⟩ := hexit n
    refine ⟨L, a, R, ?_, hpad⟩
    have hc : (padCfg M (cIn n) (N n) (N n)).state = M.start := by
      rw [padCfg_state, hstart n]
    rw [show ofTap (blockSim M e dec).start
          (tap (bz M e (padCfg M (cIn n) (N n) (N n))))
        = bz M e (padCfg M (cIn n) (N n) (N n)) from ofTap_bz M e dec _ hc, hrun]
  safe := by
    intro n j _
    have hc : (padCfg M (cIn n) (N n) (N n)).state = M.start := by
      rw [padCfg_state, hstart n]
    have hph : (bz M e (padCfg M (cIn n) (N n) (N n))).state.ph ≠ Ph.halt := by
      rw [bz_state_eq_start M e dec _ hc]
      show Ph.r0 ≠ Ph.halt
      decide
    rw [show ofTap (blockSim M e dec).start
          (tap (bz M e (padCfg M (cIn n) (N n) (N n))))
        = bz M e (padCfg M (cIn n) (N n) (N n)) from ofTap_bz M e dec _ hc]
    exact blockSim_run_safe M e dec j _ hph

/-! ## 7. 诚实结论：纯 `blockSim` 的 `exit` 不可满足 -/

/-- **`blockSim` 从 `bz` 出发永不到 `accept`**：`δ` 无 `Ph.halt` 分支，而 `accept` 的相位是 `halt`。 -/
theorem blockSim_never_accept (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (c : Cfg Q Γ) (j : ℕ) :
    ((blockSim M e dec).run j (bz M e c)).state ≠ (blockSim M e dec).accept := by
  have h : (bz M e c).state.ph ≠ Ph.halt := by
    show Ph.r0 ≠ Ph.halt
    decide
  exact (blockSim_run_safe M e dec j (bz M e c) h).1

/-- 因此 `station_of_blockSim` 的 `hexit` 前提对**纯** `blockSim` **不可满足**
（任何 `L a R` 都不行）。这是 S5 必须补「落地 gadget」的机器级理由。 -/
theorem blockSim_exit_impossible (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (cIn : ℕ → Cfg Q Γ) (N : ℕ → ℕ) (n : ℕ) :
    ¬ ∃ L a R,
      (blockSim M e dec).run (11 * N n) (bz M e (padCfg M (cIn n) (N n) (N n)))
        = ⟨(blockSim M e dec).accept, L, a, R⟩ := by
  rintro ⟨L, a, R, h⟩
  exact blockSim_never_accept M e dec _ (11 * N n) (by rw [h])

end MulVarInBridge
end PvsNP
