import PvsNP.BlockEncode

/-!
# N33 把 `blkStep` 装成真 TM 的「一趟」：可证部分 + 显式精化缺口

`BlockEncode.lean`（N32）把一般情形压成结构 `BlockLapGap`，最后剩五条机器账：
`hlap`（一趟 = 一步）、`hfit`（计数停机预算）、`hhalt`（末刻停机）、`hacc`（接受对齐）、
`hover`（溢出拒绝）。

本文件做三件事：

1. **把块编码真正落到有限字母表**：块字母 `Blk (Fin k) (Fin m) = Option (Fin k) × Fin m`
   通过任意一个符号映射 `σ` 送进 `Fin M'`；补齐/截断到定宽 `W`。
   由此**无条件**证明：编码的格数 `≤ W`（`encOf_space`）、宽度多形式（`W = n^d' + d'`）。
2. **接受对齐 `hacc` 与溢出拒绝 `hover` 由构造直接给出**（不再是对 `N` 的假设）：
   编码把「模拟格局是不是 accept」塞进外状态 `stateTag`，于是
   `(enc.state = N.accept ↔ 模拟状态 = 接受态)` 逐字成立，溢出分支同理
   （只需把 `hover` 从 `N` 的语言降到 `s.M` 的语言：`hoverM`）。
3. **剩余四条（`hinit / hlap / hspaceLap / hhalt`）与 `hfit` 作为显式精化假设**装进
   `LapTMData`，并证明 `LapTMData s → BlockLapGap s`（`blockLapGap_of_lapTMData`），
   从而 `(∀ s, Nonempty (LapTMData s)) → PSPACE ⊆ DSPACEStrict`。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件，不改其它文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

noncomputable section

/-! ## §1 定宽补齐 / 截断（对任意符号类型都成立） -/

/-- 把符号串补齐/截断到**恰好** `W` 宽：不足补 `fallback`，超出截尾。 -/
def padTrunc {κ : Type} (fallback : κ) (W : ℕ) (l : List κ) : List κ :=
  (l ++ List.replicate (W - l.length) fallback).take W

/-- 补齐截断后宽度**恰好** `W`（无条件，对 `W = 0` 也对）。 -/
theorem padTrunc_length {κ : Type} (fallback : κ) (W : ℕ) (l : List κ) :
    (padTrunc fallback W l).length = W := by
  unfold padTrunc
  rw [List.length_take]
  by_cases h : l.length ≤ W
  · rw [List.length_append, List.length_replicate]
    have hsum : l.length + (W - l.length) = W := by omega
    rw [hsum]; simp
  · rw [show W - l.length = 0 from by omega, List.replicate_zero, List.append_nil]
    simp; omega

/-- `n^d' + d'` 在 `1 ≤ d'` 时至少是 `1`。 -/
theorem one_le_pow_add (n d' : ℕ) (hd1 : 1 ≤ d') : 1 ≤ n ^ d' + d' :=
  le_trans hd1 (Nat.le_add_left d' (n ^ d'))

/-- 编码宽度：取 `max 1 |x|`。这不是随便挑的——`N.init x` 的格数**恰好**是
`max 1 |x|`（空串是 1 格，非空是 `|x|` 格），而 `hinit` 要求两边格数相等，
所以宽度被 `hinit` **逼成** `max 1 |x|`；同时它仍满足 `≤ |x|^d' + d'`。 -/
def lapWidth (x : List Bool) : ℕ := max 1 x.length

theorem lapWidth_pos (x : List Bool) : 1 ≤ lapWidth x := le_max_left _ _

/-- 宽度仍是 `|x|` 的多项式界（`W x ≤ |x|^d' + d'`）。 -/
theorem lapWidth_le_poly (x : List Bool) (d' : ℕ) (hd1 : 1 ≤ d') :
    lapWidth x ≤ x.length ^ d' + d' := by
  unfold lapWidth
  rcases Nat.eq_zero_or_pos x.length with h0 | hp
  · rw [h0]
    have hz : 0 ^ d' = 0 := Nat.zero_pow (by omega)
    simp [hz]; exact hd1
  · have hn : 1 ≤ x.length := hp
    have hle : x.length ^ 1 ≤ x.length ^ d' := Nat.pow_le_pow_right hn hd1
    have hnl : x.length ≤ x.length ^ d' := by simpa using hle
    rw [max_eq_right hn]
    exact le_trans hnl (Nat.le_add_right _ _)

/-! ## §2 状态标签：把「是否 accept」编进外状态

`stateTag qa A R q`：当 `q = qa`（模拟机处于接受态）时给 `A`（=`N.accept`），
否则给 `R`（=`N.reject`）。只要 `R ≠ A`，就有「标签 = A ↔ 模拟状态 = 接受态」。
-/

/-- 外状态标签。 -/
def stateTag {k K : ℕ} (qa : Fin k) (A R : Fin K) (q : Fin k) : Fin K :=
  if q = qa then A else R

/-- 标签 = `A` 当且仅当模拟状态是接受态（`R ≠ A`）。 -/
theorem stateTag_eq_accept_iff {k K : ℕ} (qa : Fin k) (A R : Fin K)
    (hne : R ≠ A) (q : Fin k) : stateTag qa A R q = A ↔ q = qa := by
  unfold stateTag
  by_cases h : q = qa
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]
    constructor
    · intro hh; exact absurd hh hne
    · intro hh; exact absurd hh h

/-- 标签不是 `A` 当且仅当模拟状态不是接受态（`R ≠ A`）。 -/
theorem stateTag_ne_accept_iff {k K : ℕ} (qa : Fin k) (A R : Fin K)
    (hne : R ≠ A) (q : Fin k) : stateTag qa A R q ≠ A ↔ q ≠ qa := by
  rw [ne_eq, ne_eq]
  constructor
  · intro h hq; exact h ((stateTag_eq_accept_iff qa A R hne q).2 hq)
  · intro h hA; exact h ((stateTag_eq_accept_iff qa A R hne q).1 hA)

/-! ## §3 编码器：块串 → 定宽符号带

把 `markOf c`（块串）经 `σ` 送进 `Fin M'`，补齐/截断到 `W x`，
外状态用 `stateTag`，其余整串放在「头 + 右带」上：
`⟨stateTag … , [], 首符号, 尾符号⟩`。这样格数恰好是 `W x`（当 `W x ≥ 1`）。
-/

/-- 把格局编码成模拟机字母表上的定宽格局。 -/
def encOf {k m K M' : ℕ} (qa : Fin k) (N : TM (Fin K) (Fin M'))
    (σ : Blk (Fin k) (Fin m) → Fin M') (W : ℕ) (c : Cfg (Fin k) (Fin m)) :
    Cfg (Fin K) (Fin M') :=
  let l := padTrunc N.blank W ((markOf c).map σ)
  ⟨stateTag qa N.accept N.reject c.state, [], l.headD N.blank, l.tail⟩

/-- 编码后的外状态**就是** `stateTag`（逐字）。 -/
theorem encOf_state {k m K M' : ℕ} (qa : Fin k) (N : TM (Fin K) (Fin M'))
    (σ : Blk (Fin k) (Fin m) → Fin M') (W : ℕ) (c : Cfg (Fin k) (Fin m)) :
    (encOf qa N σ W c).state = stateTag qa N.accept N.reject c.state := rfl

/-- **编码格数 `≤ W`（无条件）**：`W ≥ 1` 时格数恰好 `W`。 -/
theorem encOf_space {k m K M' : ℕ} (qa : Fin k) (N : TM (Fin K) (Fin M'))
    (σ : Blk (Fin k) (Fin m) → Fin M') {W : ℕ} (hW : 1 ≤ W)
    (c : Cfg (Fin k) (Fin m)) : (encOf qa N σ W c).space ≤ W := by
  have hl : (padTrunc N.blank W ((markOf c).map σ)).length = W := padTrunc_length _ _ _
  show ([] : List (Fin M')).length + 1 + (padTrunc N.blank W ((markOf c).map σ)).tail.length ≤ W
  rw [List.length_tail, hl]
  simp; omega

/-! ## §4 精化缺口 `LapTMData`

它把 `BlockLapGap` 里**真正关于机器 `N` 的行为**的字段留下来作显式假设：
`hinit / hlap / hspaceLap / hhalt / hfit`，外加上 `hover` 的「机器无关」版本 `hoverM`。
接受对齐 `hacc` 与溢出拒绝 `hover` 由 §2/§3 无条件给出，不再进假设。
-/

/-- `BlockLapGap` 的显式精化：只把 `N` 的行为与预算作假设。 -/
structure LapTMData (s : SpaceDecider) where
  /-- 模拟机状态数 -/
  K : ℕ
  /-- 模拟机字母表大小 -/
  M' : ℕ
  /-- 模拟机本体 -/
  N : TM (Fin K) (Fin M')
  /-- 接受态与拒绝态互异（`hacc`/`hover` 由构造给出只需这一条） -/
  hne : N.reject ≠ N.accept
  /-- 块字母送进 `Fin M'` 的符号映射 -/
  σ : Blk (Fin s.k) (Fin s.m) → Fin M'
  /-- 空间指数（不放小） -/
  d' : ℕ
  hd : s.d ≤ d'
  /-- 至少 `1`（保证定宽 `W = n^d' + d' ≥ 1`） -/
  hd1 : 1 ≤ d'
  /-- 一步 `s.M` 用几步 `N` -/
  L : List Bool → ℕ
  hL : ∀ x : List Bool, 0 < L x
  /-- 计数停机预算 -/
  hfit : ∀ x : List Bool, Tbudget s x * L x ≤ configCount K M' (x.length ^ d' + d')
  /-- 初始对齐 -/
  hinit : ∀ x : List Bool,
    N.init x = encOf s.M.accept N σ (lapWidth x) (s.M.init x)
  /-- **一趟 = 一步** -/
  hlap : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
    N.run (L x) (encOf s.M.accept N σ (lapWidth x) (s.M.run t (s.M.init x)))
      = encOf s.M.accept N σ (lapWidth x)
          (s.M.step (s.M.run t (s.M.init x)))
  /-- 趟内不超定宽 -/
  hspaceLap : ∀ (x : List Bool) (t i : ℕ), t ≤ Tbudget s x → i ≤ L x →
    (N.run i (encOf s.M.accept N σ (lapWidth x) (s.M.run t (s.M.init x)))).space
      ≤ lapWidth x
  /-- 末刻停机 -/
  hhalt : ∀ x : List Bool,
    N.halted (encOf s.M.accept N σ (lapWidth x)
      (s.M.run (Tbudget s x) (s.M.init x)))
  /-- 溢出 ⇒ 模拟机末态不是接受态（把 `hover` 降到 `s.M` 的语言，与 `N` 无关） -/
  hoverM : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (s.M.run (Tbudget s x) (s.M.init x)).state ≠ s.M.accept

/-! ## §5 精化 + 已证 ⇒ `BlockLapGap` -/

/-- 由 `LapTMData` 装出 `BlockLapGap`：`hacc` / `hover` 用构造证明，其余照搬。 -/
def toBlockLapGap {s : SpaceDecider} (D : LapTMData s) : BlockLapGap s where
  K := D.K
  M' := D.M'
  N := D.N
  d' := D.d'
  hd := D.hd
  W := lapWidth
  hWpoly := fun x => lapWidth_le_poly x D.d' D.hd1
  enc := fun x c => encOf s.M.accept D.N D.σ (lapWidth x) c
  hencSpace := fun x c =>
    encOf_space s.M.accept D.N D.σ (lapWidth_pos x) c
  L := D.L
  hL := D.hL
  hfit := D.hfit
  hinit := D.hinit
  hlap := D.hlap
  hspaceLap := D.hspaceLap
  hhalt := D.hhalt
  hacc := fun x t _ => by
    rw [encOf_state]
    exact stateTag_eq_accept_iff s.M.accept D.N.accept D.N.reject D.hne _
  hover := fun x hov => by
    rw [encOf_state]
    have hq : (s.M.run (Tbudget s x) (s.M.init x)).state ≠ s.M.accept := D.hoverM x hov
    exact (stateTag_ne_accept_iff s.M.accept D.N.accept D.N.reject D.hne _).2 hq

/-- **精化缺口 ⇒ `BlockLapGap`**。 -/
def blockLapGap_of_lapTMData {s : SpaceDecider} (D : LapTMData s) :
    BlockLapGap s := toBlockLapGap D

/-- **端到端**：每个判定器都有 `LapTMData` ⇒ `PSPACE ⊆ DSPACEStrict`。 -/
theorem pspace_subset_dspaceStrict_of_lapTMData
    (h : ∀ s : SpaceDecider, Nonempty (LapTMData s)) : PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_blockLapGap
    (fun s => (h s).elim fun D => ⟨blockLapGap_of_lapTMData D⟩)

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.padTrunc_length
#print axioms PvsNP.stateTag_eq_accept_iff
#print axioms PvsNP.encOf_space
#print axioms PvsNP.blockLapGap_of_lapTMData
#print axioms PvsNP.pspace_subset_dspaceStrict_of_lapTMData

namespace PvsNP

/-! ## §6 非空性：`LapTMData exDec` 真可满足（精化缺口不是空缺口）

具体取 `exDec`（`k=m=1`、立刻停机恒接受的 `trivialTM`）：
模拟机 `trivN4 : TM (Fin 2) (Fin 4)`（`start = accept = 0`、`reject = 1`、全 `stay`），
符号映射取常 `0`，`L ≡ 1`。此时 `N` 一步不动，而 `exDec.M` 也一步不动，
`hlap` 等逐条成立。注意：宽度必须取 `lapWidth x = max 1 |x|`——
因为 `N.init x` 的格数恰好是它，`hinit` 才可能成立。
-/

/-- 恒停、恒接受（接受态 `0`、拒绝态 `1`）的 4 符号模拟机。 -/
def trivN4 : TM (Fin 2) (Fin 4) where
  start := 0
  accept := 0
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

theorem trivN4_halted (c : Cfg (Fin 2) (Fin 4)) : trivN4.halted c := by
  unfold TM.halted trivN4
  generalize hq : c.state = q
  fin_cases q <;> simp

theorem trivN4_run (n : ℕ) (c : Cfg (Fin 2) (Fin 4)) : trivN4.run n c = c :=
  TM.run_of_halted trivN4 (trivN4_halted c) n

/-- 常符号串补齐截断后仍是常符号串。 -/
theorem padTrunc_const {κ : Type} (a : κ) (W L : ℕ) :
    padTrunc a W (List.replicate L a) = List.replicate W a := by
  unfold padTrunc
  rw [List.length_replicate]
  by_cases h : L ≤ W
  · have hsum : L + (W - L) = W := by omega
    rw [← List.replicate_add, hsum, List.take_replicate]
    simp
  · have hlt : W < L := by omega
    rw [show W - L = 0 from by omega, List.replicate_zero, List.append_nil,
        List.take_replicate, min_eq_left (le_of_lt hlt)]

/-- 经常映射后的块串是常符号串。 -/
theorem map_const_blk (l : List (Blk (Fin 1) (Fin 1))) :
    l.map (fun _ => (0 : Fin 4)) = List.replicate l.length 0 := by
  simpa using (List.map_const (α := Blk (Fin 1) (Fin 1)) (b := (0 : Fin 4)) (l := l))

/-- 在 `trivN4` + 常映射下，编码格局有一副固定长相。 -/
theorem encOf_triv {W : ℕ} (c : Cfg (Fin 1) (Fin 1)) :
    encOf (0 : Fin 1) trivN4 (fun _ => (0 : Fin 4)) W c
      = ⟨0, [], 0, List.replicate (W - 1) 0⟩ := by
  have hst : stateTag (0 : Fin 1) trivN4.accept trivN4.reject c.state = (0 : Fin 2) := by
    have hc : c.state = (0 : Fin 1) := Subsingleton.elim _ _
    simp [stateTag, trivN4, hc]
  have hl : padTrunc (0 : Fin 4) W ((markOf c).map (fun _ => (0 : Fin 4)))
      = List.replicate W 0 := by
    rw [map_const_blk, padTrunc_const]
  have hb : trivN4.blank = (0 : Fin 4) := rfl
  simp only [encOf, hb]
  rw [hl, hst]
  cases W with
  | zero => rfl
  | succ W' => rw [List.replicate_succ]; simp [List.headD, List.tail_replicate]

theorem encOf_triv_space {W : ℕ} (hW : 1 ≤ W) (c : Cfg (Fin 1) (Fin 1)) :
    (encOf (0 : Fin 1) trivN4 (fun _ => (0 : Fin 4)) W c).space = W := by
  rw [encOf_triv]
  show ([] : List (Fin 4)).length + 1 + (List.replicate (W - 1) 0).length = W
  simp; omega

/-- **`LapTMData exDec` 可满足**（细化假设不是空假设）。 -/
theorem exDec_lapTMData : Nonempty (LapTMData exDec) := by
  refine ⟨{
    K := 2
    M' := 4
    N := trivN4
    hne := by decide
    σ := fun _ => 0
    d' := 1
    hd := le_rfl
    hd1 := le_rfl
    L := fun _ => 1
    hL := fun _ => by omega
    hfit := ?_
    hinit := ?_
    hlap := ?_
    hspaceLap := ?_
    hhalt := ?_
    hoverM := ?_ }⟩
  · intro x
    show configCount 1 1 (x.length ^ 1 + 1) * 1 ≤ configCount 2 4 (x.length ^ 1 + 1)
    rw [Nat.mul_one]
    unfold configCount
    have hp : (2 : ℕ) ^ (x.length + 1) ≤ (5 : ℕ) ^ (x.length + 1) :=
      Nat.pow_le_pow_left (by decide) _
    have h2 : (2 : ℕ) ^ (x.length + 1) ≤ 2 * 5 ^ (x.length + 1) :=
      le_trans hp (Nat.le_mul_of_pos_left _ (by decide))
    have hm : (x.length + 2) * 2 ^ (x.length + 1) ≤ (x.length + 2) * (2 * 5 ^ (x.length + 1)) :=
      Nat.mul_le_mul_left _ h2
    norm_num
    nlinarith [hm]
  · intro x
    show trivN4.init x = encOf (0 : Fin 1) trivN4 (fun _ => (0 : Fin 4)) (lapWidth x) (trivialTM.init x)
    cases x with
    | nil => rfl
    | cons b bs =>
        rw [encOf_triv]
        show (⟨0, [], (0 : Fin 4), bs.map (fun _ => (0 : Fin 4))⟩ : Cfg (Fin 2) (Fin 4))
          = ⟨0, [], 0, List.replicate (lapWidth (b :: bs) - 1) 0⟩
        rw [show lapWidth (b :: bs) = bs.length + 1 from by simp [lapWidth]]
        rw [show bs.length + 1 - 1 = bs.length from by omega]
        rw [show List.map (fun _ => (0 : Fin 4)) bs = List.replicate bs.length 0 from by
          simpa using (List.map_const (α := Bool) (b := (0 : Fin 4)) (l := bs))]
  · intro x t ht
    rw [trivN4_run]
    have hstep : exDec.M.step (exDec.M.run t (exDec.M.init x))
        = exDec.M.run t (exDec.M.init x) :=
      TM.step_of_halted exDec.M (trivial_halted _)
    rw [hstep]
  · intro x t i ht hi
    rw [trivN4_run]
    exact le_of_eq (encOf_triv_space (lapWidth_pos x) _)
  · intro x
    exact trivN4_halted _
  · intro x hov
    exfalso
    apply hov
    intro i hi
    have hr : exDec.M.run i (exDec.M.init x) = exDec.M.init x :=
      TM.run_of_halted exDec.M (trivial_halted (exDec.M.init x)) i
    rw [hr]
    have hMb : Mbudget exDec x = x.length + 1 := by
      show x.length ^ 1 + 1 = x.length + 1
      simp
    rw [hMb]
    change (trivialTM.init x).space ≤ x.length + 1
    exact trivial_init_space_le x

end PvsNP

#print axioms PvsNP.exDec_lapTMData
