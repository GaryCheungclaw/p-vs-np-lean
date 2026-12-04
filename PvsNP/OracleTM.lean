import PvsNP.TimeHierarchyGeneral

/-!
# 带 oracle 的图灵机，与「时间层级定理相对化」的最小内核

## 这份文件做了什么

「相对化屏障」（Baker–Gill–Solovay）的技术内核是：
**一条只用「模拟 + 计数/对角化」的分离证明，对任意 oracle 照样成立。**
本文件把这句话压到最小可检验形式：

* `OracleTM Q Γ`：在普通单带机上加一个查询接口
  `δO : Q → List Bool → Option (Γ × Dir × Q)`。
  `δO q w = some (a, d, q')` 的意思是「在状态 `q`、带子读出来的字是 `w` 时，
  这台机器选择**查询一步**：问 oracle `O w`，回答为真则写 `a`、否则写空白，
  然后按 `d` 移头、进入 `q'`」；`δO q w = none` 则走普通转移 `δ`。
* `OracleTM.runO O n c`：以 oracle `O : List Bool → Bool` 参数化的 `n` 步运行。
* `DecidesInTimeO M O L T` / `DTIMEO O T`：oracle 版判定与 oracle 版 `DTIME`。
* `runO_of_no_query`：**从不查询的机器，加任何 oracle 后行为逐位不变**
  （`runO O n c = toTM.run n c`）；`ofTM`/`ofTM_runO`/`ofTM_decidesInTimeO`
  是它的打包版（把普通 `TM` 提升成不查询的 `OracleTM`）。
* `dtime_zero_ssubset_dtime_lin_oracle`：**对任意 oracle `O`**，
  `DTIMEO O (fun _ => 0) ⊊ DTIMEO O (fun n => n + 1)`。
  用的还是 `TimeHierarchyGeneral.scanTM` 那台 4 状态扫描机 —— 它根本不查询，
  于是同一份「读满输入再接受」的证明原封不动地穿过 oracle 层。
  这就是「技术相对化」：分离的**证明**不依赖 `O`。

## 诚实边界

* 这里只证了**最小档**（`0` vs `n+1`）的相对化；BGS 那种
  「存在 `A` 使 `P^A = NP^A`、存在 `B` 使 `P^B ≠ NP^B`」的完整屏障陈述**不在本文件**。
* `δO` 的语义是「回答位决定写 `a` 还是写空白」。这是一个**可观测**、
  但对本文件定理足够的最小语义（真正的分支式语义要 `Bool → Γ × Dir × Q`，
  会改动任务书给的字段签名，故按签名实现并在 §1 注明）。

判据：零 `sorry` / 零 `admit` / 零新增 `axiom`（文末 `#print axioms`）。
-/

namespace PvsNP

open TM

/-! ## §1 结构：带 oracle 的单带机 -/

/-- 带 oracle 的单带图灵机。

* `δ`：普通转移（与 `TM.δ` 同型）。
* `δO`：查询转移。`δO q w = some (a, d, q')` 表示在状态 `q`、当前带面读出的字为 `w`
  时执行**查询步**：问 `O w`，真则写 `a`、假则写 `blank`，按 `d` 移头并进入 `q'`；
  `none` 表示该状态走普通转移。
* `out : Γ → Bool`：把带符号译回一位，用来把整条带子读成查询字。 -/
structure OracleTM (Q Γ : Type) where
  start : Q
  accept : Q
  reject : Q
  blank : Γ
  inp : Bool → Γ
  out : Γ → Bool
  δ : Q → Γ → Q × Γ × Dir
  δO : Q → List Bool → Option (Γ × Dir × Q)

namespace OracleTM

variable {Q Γ : Type}

/-- 忘掉 oracle 层：得到 `δ` 不变的普通 `TM`（`start/accept/reject/blank/inp` 照搬）。 -/
def toTM (M : OracleTM Q Γ) : TM Q Γ where
  start := M.start
  accept := M.accept
  reject := M.reject
  blank := M.blank
  inp := M.inp
  δ := M.δ

variable (M : OracleTM Q Γ)

/-- 读带：把带子从左到右读成位串（`left` 反转后接「头格 + 右段」）。 -/
def word (c : Cfg Q Γ) : List Bool :=
  (c.left.reverse ++ c.head :: c.right).map M.out

/-- 初始格局：与普通 `TM.init` 相同。 -/
def init (x : List Bool) : Cfg Q Γ := M.toTM.init x

variable [DecidableEq Q]

/-- 一步带 oracle 的计算。停机格局是不动点；否则若 `δO` 在当前（状态, 读出的字）上
给出转移就执行查询步（写的符号由 `O` 的回答决定），否则执行普通转移。 -/
def ostep (O : List Bool → Bool) (c : Cfg Q Γ) : Cfg Q Γ :=
  if M.toTM.halted c then c
  else
    match M.δO c.state (M.word c) with
    | some (a, d, q') => M.toTM.move q' c.left (if O (M.word c) then a else M.blank) c.right d
    | none =>
      let (q', a, d) := M.δ c.state c.head
      M.toTM.move q' c.left a c.right d

/-- 以 oracle `O` 参数化的 `n` 步运行。 -/
def runO (O : List Bool → Bool) : ℕ → Cfg Q Γ → Cfg Q Γ
  | 0, c => c
  | n + 1, c => runO O n (M.ostep O c)

/-- 在 `t` 步内停机（oracle 版）。 -/
def haltsWithinO (O : List Bool → Bool) (x : List Bool) (t : ℕ) : Prop :=
  M.toTM.halted (M.runO O t (M.init x))

/-- `t` 步后处于接受态（oracle 版）。 -/
def acceptsAtO (O : List Bool → Bool) (x : List Bool) (t : ℕ) : Prop :=
  (M.runO O t (M.init x)).state = M.accept

/-! ## §2 运行的加法与停机吸收 -/

theorem runO_add (O : List Bool → Bool) (m n : ℕ) (c : Cfg Q Γ) :
    M.runO O (m + n) c = M.runO O n (M.runO O m c) := by
  induction m generalizing c with
  | zero => simp [runO]
  | succ m ih => rw [Nat.succ_add]; simp [runO, ih]

theorem ostep_of_halted (O : List Bool → Bool) {c : Cfg Q Γ} (h : M.toTM.halted c) :
    M.ostep O c = c := by
  unfold ostep
  simp only [h, ite_true]

theorem runO_of_halted (O : List Bool → Bool) {c : Cfg Q Γ} (h : M.toTM.halted c) (n : ℕ) :
    M.runO O n c = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runO, ostep_of_halted M O h, ih]

/-- 停机后 oracle 运行不变。 -/
theorem runO_stable (O : List Bool → Bool) {x : List Bool} {t t' : ℕ}
    (ht : M.haltsWithinO O x t) (h : t ≤ t') :
    M.runO O t' (M.init x) = M.runO O t (M.init x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [runO_add]
  exact runO_of_halted M O ht k

/-! ## §3 不查询的机器：加 oracle 行为不变 -/

/-- 当前若 `δO` 不查询，则一步 oracle 计算就是普通一步。 -/
theorem ostep_of_no_query (O : List Bool → Bool) {c : Cfg Q Γ}
    (h : M.δO c.state (M.word c) = none) : M.ostep O c = M.toTM.step c := by
  by_cases hh : M.toTM.halted c
  · rw [ostep_of_halted M O hh]
    exact (TM.step_of_halted M.toTM hh).symm
  · have hL : M.ostep O c
        = M.toTM.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
            (M.δ c.state c.head).2.2 := by
      unfold ostep
      simp only [hh, ite_false, h]
    have hR : M.toTM.step c
        = M.toTM.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
            (M.δ c.state c.head).2.2 := by
      have hd : M.toTM.δ c.state c.head = M.δ c.state c.head := rfl
      unfold TM.step
      simp only [hh, ite_false, hd]
    rw [hL, hR]

/-- **不依赖 oracle 的机器加 oracle 后行为不变**（逐位相等，对所有 `O`）。 -/
theorem runO_of_no_query (O : List Bool → Bool)
    (hq : ∀ q w, M.δO q w = none) (n : ℕ) (c : Cfg Q Γ) :
    M.runO O n c = M.toTM.run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hstep : M.ostep O c = M.toTM.step c := ostep_of_no_query M O (hq c.state (M.word c))
    simp [runO, TM.run, hstep, ih]

variable {M}

/-- 把普通 `TM` 提升成「从不查询」的 `OracleTM`。 -/
def ofTM (M₀ : TM Q Γ) (out : Γ → Bool) : OracleTM Q Γ where
  start := M₀.start
  accept := M₀.accept
  reject := M₀.reject
  blank := M₀.blank
  inp := M₀.inp
  out := out
  δ := M₀.δ
  δO := fun _ _ => none

/-- `ofTM` 的 oracle 运行与原机运行逐位相等。 -/
theorem ofTM_runO (M₀ : TM Q Γ) (out : Γ → Bool) (O : List Bool → Bool) (n : ℕ)
    (c : Cfg Q Γ) : (ofTM M₀ out).runO O n c = M₀.run n c :=
  runO_of_no_query (ofTM M₀ out) O (fun _ _ => rfl) n c

end OracleTM

/-! ## §4 oracle 版判定类与 `DTIME` -/

/-- oracle 版「在 `T |x|` 步内全停机并判定 `L`」。 -/
def DecidesInTimeO {Q Γ : Type} [DecidableEq Q] (M : OracleTM Q Γ) (O : List Bool → Bool)
    (L : Language) (T : ℕ → ℕ) : Prop :=
  ∀ x : List Bool,
    M.haltsWithinO O x (T x.length) ∧ (M.acceptsAtO O x (T x.length) ↔ x ∈ L)

/-- oracle 版 `DTIME`：存在有限状态、有限字母表的 oracle 机。 -/
def DTIMEO (O : List Bool → Bool) (T : ℕ → ℕ) : Set Language :=
  {L | ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (M : OracleTM Q Γ),
        DecidesInTimeO M O L T}

/-- 步钟单调（oracle 版）。 -/
theorem haltsWithinO_mono {Q Γ : Type} [DecidableEq Q] (M : OracleTM Q Γ)
    (O : List Bool → Bool) {x : List Bool} {t t' : ℕ} (h : t ≤ t')
    (hh : M.haltsWithinO O x t) : M.haltsWithinO O x t' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold OracleTM.haltsWithinO at *
  rw [OracleTM.runO_add, OracleTM.runO_of_halted M O hh]
  exact hh

/-- 预算放大不改变判定（oracle 版）。 -/
theorem decidesInTimeO_mono {Q Γ : Type} [DecidableEq Q] (M : OracleTM Q Γ)
    (O : List Bool → Bool) {L : Language} {T T' : ℕ → ℕ} (hTT : ∀ n, T n ≤ T' n)
    (h : DecidesInTimeO M O L T) : DecidesInTimeO M O L T' := by
  intro x
  obtain ⟨hh, hacc⟩ := h x
  have hle : T x.length ≤ T' x.length := hTT x.length
  have hrun : M.runO O (T' x.length) (M.init x) = M.runO O (T x.length) (M.init x) :=
    OracleTM.runO_stable M O hh hle
  refine ⟨haltsWithinO_mono M O hle hh, ?_⟩
  have hacc' : M.acceptsAtO O x (T' x.length) = M.acceptsAtO O x (T x.length) := by
    simp [OracleTM.acceptsAtO, hrun]
  rw [hacc']
  exact hacc

/-- `DTIMEO` 对预算单调。 -/
theorem DTIMEO_mono {O : List Bool → Bool} {T T' : ℕ → ℕ} (h : ∀ n, T n ≤ T' n) :
    DTIMEO O T ⊆ DTIMEO O T' := by
  rintro L ⟨Q, Γ, hQ, hQe, hΓ, M, hM⟩
  exact ⟨Q, Γ, hQ, hQe, hΓ, M, decidesInTimeO_mono M O h hM⟩

/-! ## §5 零预算档：`DTIMEO O 0` 只有 `∅` 与全集（与 `O` 无关） -/

/-- 0 步接受 ⟺ 起始状态就是接受态。 -/
theorem acceptsAtO_zero_iff {Q Γ : Type} [DecidableEq Q] (M : OracleTM Q Γ)
    (O : List Bool → Bool) (x : List Bool) :
    M.acceptsAtO O x 0 ↔ M.start = M.accept := by
  cases x <;>
    simp [OracleTM.acceptsAtO, OracleTM.init, OracleTM.runO, OracleTM.toTM, TM.init]

/-- **`DTIMEO O 0` 只有 `∅` 与全集**（对任意 oracle）。 -/
theorem dtimeO_zero_eq_empty_or_univ (O : List Bool → Bool) {L : Language}
    (h : L ∈ DTIMEO O (fun _ => 0)) : L = Set.univ ∨ L = ∅ := by
  obtain ⟨Q, Γ, hQ, hQe, hΓ, M, hM⟩ := h
  by_cases hac : M.start = M.accept
  · left
    refine Set.eq_univ_of_forall (fun x => ?_)
    exact (hM x).2.1 ((acceptsAtO_zero_iff M O x).2 hac)
  · right
    refine Set.eq_empty_iff_forall_notMem.2 (fun x hx => ?_)
    have : ¬ M.acceptsAtO O x 0 := fun hc => hac ((acceptsAtO_zero_iff M O x).1 hc)
    exact this ((hM x).2.2 hx)

/-! ## §6 把 `scanTM` 提升到 oracle 世界 -/

/-- 读带约定：`Fin 3` 里 `2` 读作「真」，其余读作假。 -/
def scanTMOut : Fin 3 → Bool := fun a => a = 2

/-- `scanTM` 的 oracle 化：`δO ≡ none`，从不查询。 -/
def scanTMO : OracleTM (Fin 4) (Fin 3) := OracleTM.ofTM scanTM scanTMOut

/-- 普通判定器提升后仍是 oracle 判定器（预算、语言都不变）。 -/
theorem ofTM_decidesInTimeO {Q Γ : Type} [DecidableEq Q] (M₀ : TM Q Γ) (out : Γ → Bool)
    (O : List Bool → Bool) {L : Language} {T : ℕ → ℕ} (h : DecidesInTime M₀ L T) :
    DecidesInTimeO (OracleTM.ofTM M₀ out) O L T := by
  intro x
  obtain ⟨hh, hacc⟩ := h x
  have hrun : (OracleTM.ofTM M₀ out).runO O (T x.length) ((OracleTM.ofTM M₀ out).init x)
      = M₀.run (T x.length) (M₀.init x) :=
    OracleTM.ofTM_runO M₀ out O (T x.length) (M₀.init x)
  constructor
  · rw [OracleTM.haltsWithinO, hrun]
    exact hh
  · rw [OracleTM.acceptsAtO, hrun]
    exact hacc

/-- **对任意 oracle，`scanTM` 照样在 `n+1` 步内判定非空串。** -/
theorem scanTMO_decides (O : List Bool → Bool) :
    DecidesInTimeO scanTMO O Lnonempty (fun n => n + 1) :=
  ofTM_decidesInTimeO scanTM scanTMOut O scanTM_decides

/-- 非空串语言对任意 oracle 都不在 `DTIMEO O 0` 里。 -/
theorem Lnonempty_not_mem_dtimeO_zero (O : List Bool → Bool) :
    Lnonempty ∉ DTIMEO O (fun _ => 0) := by
  intro h
  rcases dtimeO_zero_eq_empty_or_univ O h with h | h
  · have hmem : ([] : List Bool) ∈ Lnonempty := by
      rw [h]; exact Set.mem_univ _
    simp [Lnonempty] at hmem
  · have hmem : ([true] : List Bool) ∈ Lnonempty := by
      simp [Lnonempty]
    rw [h] at hmem
    simp at hmem

/-! ## §7 主定理：时间层级的第一档**相对化** -/

/-- **对任意 oracle `O`：`DTIMEO O (0) ⊊ DTIMEO O (n+1)`**（无条件）。

分离用的机器（`scanTMO`）从不查询，所以整条证明对 `O` 一字不改 —— 这就是
「时间层级定理相对化」的最小内核。 -/
theorem dtime_zero_ssubset_dtime_lin_oracle (O : List Bool → Bool) :
    DTIMEO O (fun _ => 0) ⊂ DTIMEO O (fun n => n + 1) := by
  have hsub : DTIMEO O (fun _ => 0) ⊆ DTIMEO O (fun n => n + 1) :=
    DTIMEO_mono (fun n => Nat.zero_le (n + 1))
  exact (Set.ssubset_iff_of_subset hsub).2
    ⟨Lnonempty,
      ⟨Fin 4, Fin 3, inferInstance, inferInstance, inferInstance, scanTMO, scanTMO_decides O⟩,
      Lnonempty_not_mem_dtimeO_zero O⟩

/-- 任务书的逐字形状：存在一个语言，对**所有** oracle 都是
「`n+1` 可判定、`0` 不可判定」。 -/
theorem exists_decidesO_not_decidesO_zero (O : List Bool → Bool) :
    ∃ L : Language,
      DecidesInTimeO scanTMO O L (fun n => n + 1) ∧ L ∉ DTIMEO O (fun _ => 0) :=
  ⟨Lnonempty, scanTMO_decides O, Lnonempty_not_mem_dtimeO_zero O⟩

/-- 任意 oracle 下分离都成立（逐字版，量词顺序与任务书一致）。 -/
theorem sep_unconditional_all_oracle :
    ∀ O : List Bool → Bool,
      ∃ L : Language,
        DecidesInTimeO scanTMO O L (fun n => n + 1) ∧ L ∉ DTIMEO O (fun _ => 0) :=
  fun O => exists_decidesO_not_decidesO_zero O

/-! ## §8 实例：两种 oracle 下同一台机的可观测差异 -/

/-- 演示查询机：状态 `0` 查询、`1` 接受、`2` 拒绝；
回答真写 `2`、假写空白 `0`，然后进入接受态。 -/
def qDemoTM : OracleTM (Fin 3) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 2 else 1
  out := fun a => a = 2
  δ := fun _ a => (2, a, .stay)
  δO := fun q _ => if q = 0 then some (2, .stay, 1) else none

-- 空输入：带面读出 `[out 空白] = [false]`（非空串）→ `isEmpty` 为假 → 写空白 `0`
#eval (qDemoTM.runO (fun _ => true) 1 (qDemoTM.init ([] : List Bool))).head
-- 同一输入、恒真 oracle → 写 `2`
-- 空输入 + `isEmpty` oracle → 写 `0`（与上一行之对比即「oracle 起作用」）
#eval (qDemoTM.runO (fun l => l.isEmpty) 1 (qDemoTM.init ([] : List Bool))).head
-- 「首串是否为 [false]」型 oracle 在空输入上也是真 → 写 `2`
#eval (qDemoTM.runO (fun l => l = [false]) 1 (qDemoTM.init ([] : List Bool))).head

-- 不查询的 `scanTM`：恒真 oracle 与 `isEmpty` oracle 下，4 步后状态都应是接受态 `1`
#eval (scanTMO.runO (fun _ => true) 4 (scanTM.init [true, false, true])).state
#eval (scanTMO.runO (fun l => l.isEmpty) 4 (scanTM.init [true, false, true])).state
-- 空输入：1 步后状态都是拒绝态 `2`（两种 oracle 一致）
#eval (scanTMO.runO (fun _ => true) 1 (scanTM.init ([] : List Bool))).state
#eval (scanTMO.runO (fun l => l.isEmpty) 1 (scanTM.init ([] : List Bool))).state

/-! ## §9 公理检查 -/

#print axioms dtime_zero_ssubset_dtime_lin_oracle
#print axioms OracleTM.runO_of_no_query
#print axioms ofTM_decidesInTimeO
#print axioms dtimeO_zero_eq_empty_or_univ
#print axioms scanTMO_decides

end PvsNP
