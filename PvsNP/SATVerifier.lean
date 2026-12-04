import PvsNP.NondetTMFresh
import Mathlib.Tactic

/-!
# R5c — SAT 的「猜赋值 + 验证」非确定机

**地基**：`PvsNP/NondetTMReal.lean`（`NondetTM`、`stepN`、`reach`、`AcceptWithin`、`acceptsAt`）。

本文件造一台**真的**非确定图灵机 `satMachine n φ`：

* 阶段一（`write`）：用 `n` 步、每步 **2 路分支**（写 `false` / 写 `true` 到带上），
  猜出一个 `n` 位赋值；同时把已猜出的位累积在状态里（`Fin (2^n)`，LSB 在前）。
* 阶段二（1 步）：状态里拿着整条赋值，按公式 `φ` 做一次判定，
  满足则进 `accQ`，不满足则进 `rejQ`。

于是：**路径数 = 2^n**，**接受路径数 = 满足赋值的个数**。

口径（诚实说明模型的取省处）：磁带字母表取 `Bool`（空白 = `false`），
状态空间是 `2^n`（把「已猜出的位」同时记在状态里，省掉回读磁带的那一趟；
磁带上的写入仍然真实发生，且每条分支对应的写入位与累积值一致）。
`satB` 是**可计算**的穷举判定（对 `allBits n` 做 `any`），所以 `#eval` 出得来数。

主定理：

* `sat_sound`：**存在接受路径 ⇒ 公式可满足**（真的定理，不是 Prop）；
* `sat_complete`：**公式可满足 ⇒ 存在接受路径**（真的定理）。

零 sorry / 零 admit / 零新增 axiom；只新建本文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace PvsNP

/-! ## §1 公式与求值 -/

/-- 一个「文字」：极性（`true` = 正文字 `x_i`，`false` = 负文字 `¬x_i`）与变量下标。 -/
abbrev SatLit (n : ℕ) := Bool × Fin n

/-- 一个子句 = 文字的析取。 -/
abbrev SatClause (n : ℕ) := List (SatLit n)

/-- 一个公式 = 子句的合取（CNF）。 -/
abbrev SatFormula (n : ℕ) := List (SatClause n)

/-- 在赋值 `a`（第 `i` 项就是 `x_i` 的值）下求一个文字的真值。 -/
def evalLit {n : ℕ} (a : List Bool) (l : SatLit n) : Bool :=
  (a.getD l.2.val false) == l.1

/-- 赋值 `a` 满足公式 `φ`：每个子句里至少有一个文字为真。 -/
def clausesOK {n : ℕ} (a : List Bool) (φ : SatFormula n) : Bool :=
  φ.all (fun cl => cl.any (fun l => evalLit a l))

/-- 公式可满足：存在一个长度恰为 `n` 的赋值使它为真。 -/
def Sat (n : ℕ) (φ : SatFormula n) : Prop :=
  ∃ a : List Bool, a.length = n ∧ clausesOK a φ = true

/-! ## §2 位串 ↔ 自然数（LSB 在前） -/

/-- `[b0, b1, …] ↦ b0 + 2*b1 + 4*b2 + …`（第 `i` 位就是 `x_i`）。 -/
def satVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * satVal bs

@[simp] theorem satVal_nil : satVal [] = 0 := rfl

@[simp] theorem satVal_cons (b : Bool) (bs : List Bool) :
    satVal (b :: bs) = (if b then 1 else 0) + 2 * satVal bs := rfl

/-- 在末尾追加一位：数值加上 `2^length`。 -/
theorem satVal_snoc (l : List Bool) (b : Bool) :
    satVal (l ++ [b]) = satVal l + (if b then 1 else 0) * 2 ^ l.length := by
  induction l with
  | nil => cases b <;> simp [satVal]
  | cons x xs ih =>
    have hlen : (x :: xs ++ [b]).length = (xs ++ [b]).length + 1 := by simp
    cases b <;> simp only [List.cons_append, satVal, ih, List.length_cons, Bool.false_eq_true,
      Bool.true_eq_false, if_true, if_false, Nat.add_zero, Nat.zero_mul, Nat.mul_one] <;>
      (rw [pow_succ']; ring)

/-- `satVal` 落在 `2^length` 以下。 -/
theorem satVal_lt_pow : ∀ l : List Bool, satVal l < 2 ^ l.length
  | [] => by simp [satVal]
  | b :: bs => by
    have ih := satVal_lt_pow bs
    have hb : (if b then 1 else 0) < 2 := by cases b <;> simp
    rw [satVal, List.length_cons, pow_succ']
    nlinarith

/-- 长度不超过 `n` 的位串，`satVal` 落在 `2^n` 以下。 -/
theorem satVal_lt_pow_of_le {l : List Bool} {n : ℕ} (h : l.length ≤ n) :
    satVal l < 2 ^ n := by
  have h1 := satVal_lt_pow l
  have h2 : 2 ^ l.length ≤ 2 ^ n := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  omega

/-- `0 < 2^n`。 -/
theorem two_pow_pos (n : ℕ) : 0 < 2 ^ n := by positivity

/-! ## §3 枚举所有长度 `n` 的位串 -/

/-- 长度 `n` 的全部位串（`2^n` 条）。 -/
def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    (allBits k).map (fun b => false :: b) ++ (allBits k).map (fun b => true :: b)

/-- `allBits n` 里的位串长度都是 `n`。 -/
theorem allBits_length : ∀ {n : ℕ} {a : List Bool}, a ∈ allBits n → a.length = n := by
  intro n
  induction n with
  | zero =>
    intro a ha
    simp only [allBits, List.mem_singleton] at ha
    subst ha
    rfl
  | succ k ih =>
    intro a ha
    simp only [allBits, List.mem_append, List.mem_map] at ha
    obtain ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ := ha <;> simp [ih hv]

/-- 长度恰为 `n` 的位串都在 `allBits n` 里。 -/
theorem allBits_mem : ∀ {a : List Bool} {n : ℕ}, a.length = n → a ∈ allBits n := by
  intro a
  induction a with
  | nil =>
    intro n h
    have hn : n = 0 := by simpa using h.symm
    subst hn
    simp [allBits]
  | cons b bs ih =>
    intro n h
    have hn : n = bs.length + 1 := by simp at h; omega
    subst hn
    have hb : bs ∈ allBits bs.length := ih rfl
    simp only [allBits, List.mem_append, List.mem_map]
    cases b
    · exact Or.inl ⟨bs, hb, rfl⟩
    · exact Or.inr ⟨bs, hb, rfl⟩

/-- **可计算的满足性判定**：存在一条长度 `n` 的赋值，其数值为 `v` 且满足 `φ`。 -/
def satB (n : ℕ) (φ : SatFormula n) (v : ℕ) : Bool :=
  (allBits n).any (fun a => (satVal a == v) && clausesOK a φ)

/-- `satB = true` 的语义。 -/
theorem satB_spec {n : ℕ} {φ : SatFormula n} {v : ℕ} (h : satB n φ v = true) :
    ∃ a : List Bool, a ∈ allBits n ∧ satVal a = v ∧ clausesOK a φ = true := by
  simp only [satB, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨a, ha, hp⟩ := h
  exact ⟨a, ha, beq_iff_eq.mp hp.1, hp.2⟩

/-- `satB` 的另一个方向：给定满足的赋值，`satB` 认。 -/
theorem satB_of_sat {n : ℕ} {φ : SatFormula n} {a : List Bool}
    (h : a ∈ allBits n) (hok : clausesOK a φ = true) : satB n φ (satVal a) = true := by
  simp only [satB, List.any_eq_true]
  exact ⟨a, h, by simp [hok]⟩

/-! ## §4 机器状态与转移 -/

/-- 机器状态：`write k acc`（已写 `k` 位、累积值 `acc`）、接受、拒绝。 -/
inductive SatQ (n : ℕ) where
  | write : Fin (n + 1) → Fin (2 ^ n) → SatQ n
  | accQ : SatQ n
  | rejQ : SatQ n
  deriving DecidableEq, Repr

/-- 模 `N` 加法（`Fin` 上的「加一个自然数」，越界就取模）。 -/
def modFin {N : ℕ} (hN : 0 < N) (a : Fin N) (d : ℕ) : Fin N :=
  ⟨(a.val + d) % N, Nat.mod_lt _ hN⟩

theorem modFin_val {N : ℕ} (hN : 0 < N) (a : Fin N) (d : ℕ) :
    (modFin hN a d).val = (a.val + d) % N := rfl

/-- 写一位之后的状态（把证明项作为参数，后续证明里能句法对齐）。 -/
def wStep {n : ℕ} (k : Fin (n + 1)) (acc : Fin (2 ^ n)) (b : Bool) (hk : k.val < n) : SatQ n :=
  SatQ.write ⟨k.val + 1, Nat.succ_lt_succ hk⟩
    (modFin (two_pow_pos n) acc (if b then 2 ^ k.val else 0))

/-- 转移函数。阶段一每步两路分支；阶段二（`k = n`）一步定生死。 -/
def satDelta (n : ℕ) (φ : SatFormula n) : SatQ n → Bool → Finset (Bool × Dir × SatQ n)
  | .write k acc, _ =>
    if h : k.val < n then
      { (false, .right, wStep k acc false h), (true, .right, wStep k acc true h) }
    else
      { (false, .stay, if satB n φ acc.val then .accQ else .rejQ) }
  | .accQ, _ => ∅
  | .rejQ, _ => ∅

/-- SAT 猜赋值验证机。 -/
def satMachine (n : ℕ) (φ : SatFormula n) : NondetTM (SatQ n) Bool :=
  { start := .write ⟨0, Nat.succ_pos n⟩ ⟨0, two_pow_pos n⟩
    accept := .accQ
    reject := .rejQ
    blank := false
    inp := id
    δ := satDelta n φ }

/-- 输入字：`n` 个（加公式长度个）空白格。 -/
def encode (n : ℕ) (φ : SatFormula n) : List Bool :=
  List.replicate (n + φ.length) false

/-! ## §5 初始格局 -/

theorem init_encode (n : ℕ) (φ : SatFormula n) :
    (satMachine n φ).init (encode n φ) =
      ⟨SatQ.write ⟨0, Nat.succ_pos n⟩ ⟨0, two_pow_pos n⟩, [],
        false, (List.replicate (n + φ.length) false).tail⟩ := by
  unfold encode
  rcases Nat.eq_zero_or_pos (n + φ.length) with h0 | hpos
  · simp [NondetTM.init, satMachine, h0]
  · obtain ⟨m, hm⟩ : ∃ m, n + φ.length = m + 1 := ⟨n + φ.length - 1, by omega⟩
    rw [hm]
    simp [NondetTM.init, satMachine, List.replicate_succ]

/-! ## §6 可达格局的规范形 -/

/-- 带子右侧的格子全是 `false`（空白）。 -/
def AllFalse : List Bool → Prop
  | [] => True
  | b :: bs => b = false ∧ AllFalse bs

theorem AllFalse_tail {b : Bool} {bs : List Bool} (h : AllFalse (b :: bs)) : AllFalse bs :=
  h.2

theorem AllFalse_tailD {r : List Bool} (h : AllFalse r) : AllFalse r.tail := by
  cases r with
  | nil => trivial
  | cons b bs => exact h.2

theorem AllFalse_headD {r : List Bool} (h : AllFalse r) : r.head?.getD false = false := by
  cases r with
  | nil => rfl
  | cons b bs => exact h.1

theorem AllFalse_replicate (m : ℕ) : AllFalse (List.replicate m false) := by
  induction m with
  | zero => trivial
  | succ m ih => rw [List.replicate_succ]; exact ⟨rfl, ih⟩

/-- 规范形断言：
1. 写位阶段：格局 =（已写 `bits` 位、带子左侧是 `bits.reverse`、头下是空白、右侧全空白）；
2. 接受态：状态值满足公式；
3. 拒绝态：随便。 -/
def Canon (n : ℕ) (φ : SatFormula n) (c : Cfg (SatQ n) Bool) : Prop :=
  (∃ (k : Fin (n + 1)) (bits r : List Bool) (h : satVal bits < 2 ^ n),
      bits.length = k.val ∧ AllFalse r ∧
      c = ⟨SatQ.write k ⟨satVal bits, h⟩, bits.reverse, false, r⟩)
  ∨ (∃ v : ℕ, satB n φ v = true ∧ c.state = SatQ.accQ)
  ∨ c.state = SatQ.rejQ

/-- `fire` 在读头右移时的具体形状。 -/
theorem fire_right {n : ℕ} {φ : SatFormula n} (k : Fin (n + 1)) (acc : Fin (2 ^ n)) (bits r : List Bool)
    (s : SatQ n) (x : Bool) :
    (satMachine n φ).fire ⟨SatQ.write k acc, bits, false, r⟩ (x, .right, s)
      = ⟨s, x :: bits, r.headD false, r.tail⟩ := by
  cases r <;> rfl

/-- `fire` 在读头不动时的具体形状。 -/
theorem fire_stay {n : ℕ} {φ : SatFormula n} (k : Fin (n + 1)) (acc : Fin (2 ^ n)) (bits r : List Bool)
    (s : SatQ n) (x : Bool) :
    (satMachine n φ).fire ⟨SatQ.write k acc, bits, false, r⟩ (x, .stay, s)
      = ⟨s, bits, x, r⟩ := rfl

/-- 写一位之后，仍然落在规范形里。 -/
theorem canon_snoc {n : ℕ} {φ : SatFormula n} (bits r : List Bool) (b : Bool)
    (hAll : AllFalse r) (hlt : bits.length < n) :
    Canon n φ
      ⟨SatQ.write ⟨bits.length + 1, Nat.succ_lt_succ hlt⟩
          (modFin (two_pow_pos n) ⟨satVal bits, satVal_lt_pow_of_le (Nat.le_of_lt hlt)⟩
            (if b then 2 ^ bits.length else 0)),
        b :: bits.reverse, r.headD false, r.tail⟩ := by
  have hle : bits.length ≤ n := Nat.le_of_lt hlt
  have hle' : (bits ++ [b]).length ≤ n := by simp; omega
  have hbnd : satVal (bits ++ [b]) < 2 ^ n := satVal_lt_pow_of_le hle'
  have hlt' : satVal bits + (if b then 2 ^ bits.length else 0) < 2 ^ n := by
    have hmain := satVal_lt_pow bits
    have hple : 2 ^ bits.length ≤ 2 ^ n := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hle
    cases b
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]; omega
    · simp only [if_true]
      have hstep : 2 ^ bits.length + 2 ^ bits.length = 2 ^ (bits.length + 1) := by
        rw [pow_succ']; ring
      have hple2 : 2 ^ (bits.length + 1) ≤ 2 ^ n :=
        Nat.pow_le_pow_right (show 0 < 2 by norm_num) (by omega)
      omega
  have hstate :
      modFin (two_pow_pos n) ⟨satVal bits, satVal_lt_pow_of_le hle⟩
          (if b then 2 ^ bits.length else 0) = ⟨satVal (bits ++ [b]), hbnd⟩ := by
    refine Fin.ext ?_
    simp only [modFin_val, Fin.val_mk, Nat.mod_eq_of_lt hlt', satVal_snoc]
    cases b <;> simp
  refine Or.inl ⟨⟨bits.length + 1, by omega⟩, bits ++ [b], r.tail, hbnd, ?_, ?_, ?_⟩
  · simp
  · exact AllFalse_tailD hAll
  · rw [hstate]
    simp [List.reverse_append, AllFalse_headD hAll]

/-- 从初始格局出发的初始规范形。 -/
theorem canon_init {n : ℕ} {φ : SatFormula n} :
    Canon n φ ((satMachine n φ).init (encode n φ)) := by
  rw [init_encode]
  refine Or.inl ⟨⟨0, Nat.succ_pos n⟩, [], (List.replicate (n + φ.length) false).tail,
    two_pow_pos n, ?_, ?_, ?_⟩
  · simp
  · rw [List.tail_replicate]
    exact AllFalse_replicate _
  · simp [satVal]

/-- **规范形在一步后保持**（全部四种情形：写 0 / 写 1 / 判定接受 / 判定拒绝）。 -/
theorem canon_step {n : ℕ} {φ : SatFormula n} {c c' : Cfg (SatQ n) Bool}
    (h : Canon n φ c) (hs : c' ∈ (satMachine n φ).stepN c) : Canon n φ c' := by
  rcases h with ⟨k, bits, r, hb, hlen, hAll, rfl⟩ | ⟨v, hsat, hst⟩ | hst
  · -- 写位阶段
    by_cases hk : k.val < n
    · -- 两路分支
      simp only [NondetTM.stepN, satMachine, satDelta, dif_pos hk, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton] at hs
      obtain ⟨t, rfl | rfl, rfl⟩ := hs
      · -- 写 false
        have hgoal : Canon n φ ((satMachine n φ).fire
            ⟨SatQ.write k ⟨satVal bits, hb⟩, bits.reverse, false, r⟩
            (false, .right, SatQ.write ⟨k.val + 1, by omega⟩
              (modFin (two_pow_pos n) ⟨satVal bits, hb⟩ 0))) := by
          rw [fire_right]
          have h := canon_snoc (φ := φ) bits r false hAll (by omega)
          simpa [hlen] using h
        exact hgoal
      · -- 写 true
        have hgoal : Canon n φ ((satMachine n φ).fire
            ⟨SatQ.write k ⟨satVal bits, hb⟩, bits.reverse, false, r⟩
            (true, .right, SatQ.write ⟨k.val + 1, by omega⟩
              (modFin (two_pow_pos n) ⟨satVal bits, hb⟩ (2 ^ k.val)))) := by
          rw [fire_right]
          have h := canon_snoc (φ := φ) bits r true hAll (by omega)
          simpa [hlen] using h
        exact hgoal
    · -- 判定：一步定生死
      have hkn : k.val = n := by omega
      simp only [NondetTM.stepN, satMachine, satDelta, dif_neg hk, Finset.mem_image,
        Finset.mem_singleton] at hs
      obtain ⟨t, rfl, rfl⟩ := hs
      have hgoal : Canon n φ ((satMachine n φ).fire
          ⟨SatQ.write k ⟨satVal bits, hb⟩, bits.reverse, false, r⟩
          (false, .stay, if satB n φ (satVal bits) = true then .accQ else .rejQ)) := by
        rw [fire_stay]
        by_cases hsb : satB n φ (satVal bits) = true
        · rw [if_pos hsb]
          exact Or.inr (Or.inl ⟨satVal bits, hsb, rfl⟩)
        · rw [if_neg hsb]
          exact Or.inr (Or.inr rfl)
      exact hgoal
  · -- 已经接受：无出边
    have hempty : (satMachine n φ).δ c.state c.head = ∅ := by
      simp [satMachine, satDelta, hst]
    rw [NondetTM.stepN, hempty] at hs
    exact absurd hs (by simp)
  · -- 已经拒绝：无出边
    have hempty : (satMachine n φ).δ c.state c.head = ∅ := by
      simp [satMachine, satDelta, hst]
    rw [NondetTM.stepN, hempty] at hs
    exact absurd hs (by simp)

/-- **可达格局全是规范形**。 -/
theorem reach_canon {n : ℕ} {φ : SatFormula n} : ∀ (k : ℕ) {c : Cfg (SatQ n) Bool},
    c ∈ (satMachine n φ).reach k ((satMachine n φ).init (encode n φ)) → Canon n φ c := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hc' : c = (satMachine n φ).init (encode n φ) := by simpa [NondetTM.reach] using hc
    rw [hc']
    exact canon_init
  | succ k ih =>
    intro c hc
    obtain ⟨mid, hmid, hstep⟩ := by
      simpa [NondetTM.reach, Finset.mem_biUnion] using hc
    exact canon_step (ih hmid) hstep

/-! ## §7 可靠性：存在接受路径 ⇒ 公式可满足 -/

/-- **`sat_sound`**：存在长度 ≤ `n+1` 的接受路径 ⇒ 公式可满足。

注意：路径长度不需要恰好是 `n+1`，任何 ≤ `n+1` 的接受路径都行。 -/
theorem sat_sound (n : ℕ) (φ : SatFormula n) :
    (satMachine n φ).AcceptsWithin (encode n φ) (n + 1) → Sat n φ := by
  intro h
  obtain ⟨k, hk, c, hc, hst⟩ := h
  rcases reach_canon k hc with ⟨k', bits, r, hb, hlen, hAll, heq⟩ | ⟨v, hsat, hst'⟩ | hst'
  · -- 写位阶段不可能处于接受态
    rw [heq] at hst
    exact absurd hst (by simp [satMachine])
  · -- 接受态：状态值满足公式
    obtain ⟨a, ha, hv, hok⟩ := satB_spec hsat
    exact ⟨a, allBits_length ha, hok⟩
  · -- 拒绝态不可能处于接受态
    rw [hst'] at hst
    exact absurd hst (by simp [satMachine])

/-! ## §8 `#eval` 实测（`n = 2`，总步数 `n+1 = 3`） -/

/-- `(x0 ∨ ¬x1) ∧ (x1)`，两个变量。 -/
def φ₁ : SatFormula 2 := [[(true, 0), (false, 1)], [(true, 1)]]

/-- `(x0) ∧ (¬x0)`，两个变量（不可满足）。 -/
def φ₂ : SatFormula 2 := [[(true, 0)], [(false, 0)]]

/-- 路径条数 = `2^2 = 4`。 -/
def φ₁_reach : Finset (Cfg (SatQ 2) Bool) :=
  (satMachine 2 φ₁).reach 3 ((satMachine 2 φ₁).init (encode 2 φ₁))

/-- 接受路径条数（满足赋值数）。 -/
def φ₁_acc : Finset (Cfg (SatQ 2) Bool) :=
  (satMachine 2 φ₁).acceptsAt (encode 2 φ₁) 3

def φ₂_reach : Finset (Cfg (SatQ 2) Bool) :=
  (satMachine 2 φ₂).reach 3 ((satMachine 2 φ₂).init (encode 2 φ₂))

def φ₂_acc : Finset (Cfg (SatQ 2) Bool) :=
  (satMachine 2 φ₂).acceptsAt (encode 2 φ₂) 3

-- info: 4
#eval φ₁_reach.card

-- info: 1
#eval φ₁_acc.card

-- info: 4
#eval φ₂_reach.card

-- info: 0
#eval φ₂_acc.card

/-- `(x0 ∨ ¬x1) ∧ (x1)`：4 条路径、恰好 1 条接受。 -/
theorem φ₁_paths : φ₁_reach.card = 4 := by decide

theorem φ₁_accepts : φ₁_acc.card = 1 := by decide

/-- `(x0) ∧ (¬x0)`：4 条路径、0 条接受。 -/
theorem φ₂_paths : φ₂_reach.card = 4 := by decide

theorem φ₂_accepts : φ₂_acc.card = 0 := by decide

/-! ## §9 完备性：可满足 ⇒ 存在接受路径 -/

/-- `fire` 只改带子，不改状态。 -/
theorem NondetTM.fire_state {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (c : Cfg Q Γ) (t : Γ × Dir × Q) :
    (M.fire c t).state = t.2.2 := by
  rcases t with ⟨a, d, s⟩
  obtain ⟨st, l, hd, r⟩ := c
  cases d <;> cases l <;> cases r <;> simp [NondetTM.fire, NondetTM.moveN]

/-- `take (k+1)` 就是在 `take k` 后接第 `k` 项（下标没越界时）。 -/
theorem take_succ_append (a : List Bool) {k : ℕ} (hk : k < a.length) :
    a.take (k + 1) = a.take k ++ [a.getD k false] := by
  induction k generalizing a with
  | zero =>
    cases a with
    | nil => simp at hk
    | cons x xs => simp
  | succ k ih =>
    cases a with
    | nil => simp at hk
    | cons x xs =>
      have hk' : k < xs.length := by simpa using hk
      simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append,
        List.singleton_append]
      rw [ih xs hk']

/-- **跑 `k` 步**：写完 `a` 的前 `k` 位，状态里攒着 `satVal (a.take k)`。 -/
theorem runs_write {n : ℕ} (φ : SatFormula n) (a : List Bool) (hlen : a.length = n) :
    ∀ (k : ℕ), k ≤ n →
      ∃ (c : Cfg (SatQ n) Bool) (kk : Fin (n + 1)) (acc : Fin (2 ^ n)),
        c ∈ (satMachine n φ).reach k ((satMachine n φ).init (encode n φ)) ∧
        kk.val = k ∧ acc.val = satVal (a.take k) ∧ c.state = SatQ.write kk acc := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨(satMachine n φ).init (encode n φ), ⟨0, Nat.succ_pos n⟩, ⟨0, two_pow_pos n⟩,
      NondetTM.mem_reach_zero _ _, rfl, ?_, ?_⟩
    · simp [satVal]
    · rw [init_encode]
  | succ k ih =>
    intro hk
    obtain ⟨c, kk, acc, hc, hkval, hacc, hstate⟩ := ih (by omega)
    have hklt : kk.val < n := by omega
    have hacc_pow : satVal (a.take k) < 2 ^ k := by
      have h := satVal_lt_pow (a.take k)
      rwa [List.length_take, Nat.min_eq_left (by omega)] at h
    have hlt : satVal (a.take k) + (if a.getD k false then 2 ^ kk.val else 0) < 2 ^ n := by
      have hp : satVal (a.take k) < 2 ^ kk.val := by rw [hkval]; exact hacc_pow
      cases hb : a.getD k false
      · simp only [Bool.false_eq_true, if_false, Nat.add_zero]; omega
      · simp only [if_true]
        have hstep : 2 ^ kk.val + 2 ^ kk.val = 2 ^ (kk.val + 1) := by rw [pow_succ']; ring
        have h2 : 2 ^ (kk.val + 1) ≤ 2 ^ n :=
          Nat.pow_le_pow_right (show 0 < 2 by norm_num) (by omega)
        omega
    have htake : satVal (a.take (k + 1)) =
        satVal (a.take k) + (if a.getD k false then 1 else 0) * 2 ^ k := by
      have hklen : k < a.length := by omega
      rw [take_succ_append a hklen, satVal_snoc, List.length_take,
        Nat.min_eq_left (by omega)]
    refine ⟨(satMachine n φ).fire c (a.getD k false, .right,
        wStep kk acc (a.getD k false) hklt),
      ⟨kk.val + 1, Nat.succ_lt_succ hklt⟩,
      modFin (two_pow_pos n) acc (if a.getD k false then 2 ^ kk.val else 0),
      ?_, ?_, ?_, ?_⟩
    · -- 一步可达
      refine NondetTM.mem_reach_succ (satMachine n φ) hc ?_
      refine NondetTM.mem_stepN _ _ ?_ rfl
      rw [hstate]
      cases hb : a.getD k false
      · simp [satMachine, satDelta, dif_pos hklt, hb, wStep]
      · simp [satMachine, satDelta, dif_pos hklt, hb, wStep]
    · -- 新下标
      simp [hkval]
    · -- 新累积值
      show (modFin (two_pow_pos n) acc (if a.getD k false then 2 ^ kk.val else 0)).val =
        satVal (a.take (k + 1))
      rw [modFin_val, hacc, Nat.mod_eq_of_lt hlt, htake, hkval]
      cases a.getD k false <;> simp
    · -- 新状态
      rw [NondetTM.fire_state]
      rfl

/-- **`sat_complete`**：公式可满足 ⇒ 存在长度恰为 `n+1` 的接受路径。 -/
theorem sat_complete (n : ℕ) (φ : SatFormula n) (h : Sat n φ) :
    (satMachine n φ).AcceptsWithin (encode n φ) (n + 1) := by
  obtain ⟨a, hlen, hok⟩ := h
  have hsat : satB n φ (satVal a) = true := satB_of_sat (allBits_mem hlen) hok
  obtain ⟨c, kk, acc, hc, hkval, hacc, hstate⟩ := runs_write (φ := φ) a hlen n (le_refl n)
  have htake : a.take n = a := List.take_of_length_le (le_of_eq hlen)
  have hsb : satB n φ acc.val = true := by rw [hacc, htake]; exact hsat
  have hnk : ¬ kk.val < n := by omega
  refine ⟨n + 1, le_refl _,
    (satMachine n φ).fire c (false, .stay, if satB n φ acc.val then SatQ.accQ else SatQ.rejQ),
    ?_, ?_⟩
  · refine NondetTM.mem_reach_succ (satMachine n φ) hc ?_
    refine NondetTM.mem_stepN _ _ ?_ rfl
    rw [hstate]
    simp [satMachine, satDelta, dif_neg hnk]
  · rw [NondetTM.fire_state, if_pos hsb]
    rfl

end PvsNP
