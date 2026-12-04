import PvsNP.TuringMachine
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# U1 · 机器编码 + 通用模拟（最小闭环）

两条对角线线（时间层级定理、`hTier`）都卡在同一块地基上：**一台固定的机器模拟
任意「被编码的」机器**。本文件把这块地基里**能证的部分**全部证掉，并把不能证的
部分钉成一个具名 `Prop`（不是 `axiom`，也不留 `sorry`）。

## 这一轮交什么

1. **一元自定长码** `unary` / `parseNat`：`parseNat (unary n ++ r) = (n, r)`（§1）。
2. **机器编码** `encodeTM` / `decodeTM`（§2–§4）：
   格式 = 六个一元字段（start/accept/reject/blank/inp true/inp false）
   ++ 转移表逐项 `unary q' ++ unary a' ++ unary dir`，按行主序（`Fin (m*k)` 展平）。
3. **往返定理** `decodeTM_encodeTM : decodeTM (encodeTM M) = some M`（§5），
   于是 `encodeTM` 单射（编码互不相同 ⇒ 可以按码枚举机器）。
4. **语义内核** `MData` / `stepData` / `runData` 与真机器逐步一致（§6）：
   这是「解释器」的语义层，已经证死。
5. **带子增长界** `zLen_run_le`：`t` 步后带子格数 ≤ `|x| + 1 + t`（§7）——
   真的代价下界，模拟器每模拟一步至少要搬头，这个界是硬账。
6. **缺口具名化**：`UniversalSimulation`（§8）——「存在固定有限控制、读
   `encodeTM M ++ x`、在 `c*(t+1)^2` 步内把带子推进到 `M.run t` 的编码」。
   **本文件不证它**（这就是图灵 1936 的通用机，仓库里还差的那台机器）；
   只证它蕴含「只追上状态」的弱形式（任务书允许的降级口径），并给出拆包接口。

## 口径

零 `sorry` / 零 `admit` / 零新增 `axiom`；只新建本文件；不改任何已有文件。

## 为什么第 6 条不是 `axiom`

`UniversalSimulation` 是可满足的（真通用机存在，这是数学事实，不是假设），
但它是**这台机器要被造出来**的陈述。写成 `axiom` 会把「缺机器」伪装成「有机器」；
写成 `Prop` + 拆包定理，下游可以显式依赖它，审计时一眼看见缺口在哪。
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace UnivTM

open TM

/-! ## §1 一元自定长码：`unary` / `parseNat` -/

/-- `n` 的一元码：`n` 个 `true` 再接一个 `false`（自定长）。 -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- 总解析：数一元码，返回（数值，剩余串）。空串按 `0` 处理（调用方负责合法性）。 -/
def parseNat : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: r => (0, r)
  | true :: r => ((parseNat r).1 + 1, (parseNat r).2)

/-- **一元码往返**：在任何剩余串前解析，恰好拿回原数值与剩余串。 -/
theorem parseNat_unary (n : ℕ) (r : List Bool) : parseNat (unary n ++ r) = (n, r) := by
  induction n generalizing r with
  | zero => simp [unary, parseNat]
  | succ n ih =>
    have h : unary (n + 1) ++ r = true :: (unary n ++ r) := by
      simp [unary, List.replicate_succ]
    rw [h]
    simp [parseNat, ih]

/-- 一元码长度。 -/
theorem length_unary (n : ℕ) : (unary n).length = n + 1 := by
  simp [unary]

/-! ## §2 方向与转移项 -/

/-- 方向的三元码。 -/
def encDir : Dir → ℕ
  | .left => 0
  | .right => 1
  | .stay => 2

/-- 方向解码（只认 `0/1/2`）。 -/
def decDir : ℕ → Option Dir
  | 0 => some .left
  | 1 => some .right
  | 2 => some .stay
  | _ => none

theorem decDir_encDir (d : Dir) : decDir (encDir d) = some d := by
  cases d <;> rfl

/-- 一条转移项：`(目标状态, 写入符号, 方向)`。 -/
abbrev Entry (k m : ℕ) := Fin k × Fin m × Dir

/-- 转移项编码：三个一元字段。 -/
def encEntry {k m : ℕ} (e : Entry k m) : List Bool :=
  unary e.1.val ++ unary e.2.1.val ++ unary (encDir e.2.2)

/-- 转移项解码（带界检查）。 -/
def parseEntry (k m : ℕ) (L : List Bool) : Option (Entry k m × List Bool) :=
  let p := parseNat L
  let p2 := parseNat p.2
  let p3 := parseNat p2.2
  match decDir p3.1 with
  | none => none
  | some d =>
    if h : p.1 < k ∧ p2.1 < m then some ((⟨p.1, h.1⟩, ⟨p2.1, h.2⟩, d), p3.2) else none

/-- **转移项往返**。 -/
theorem parseEntry_enc {k m : ℕ} (e : Entry k m) (r : List Bool) :
    parseEntry k m (encEntry e ++ r) = some (e, r) := by
  obtain ⟨q, a, d⟩ := e
  simp [encEntry, parseEntry, parseNat_unary, decDir_encDir, q.isLt, a.isLt]

/-! ## §3 转移表：行主序展平成 `Fin (m*k)` -/

/-- 第 `i` 个表项（行主序）：`i = m * q + a`。 -/
def tableFun {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) (i : Fin (m * k)) :
    Entry k m :=
  M.δ ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨i.val % m, Nat.mod_lt _ hkm⟩

/-- 转移表编码（第 `i` 项的码依次拼）。 -/
def encTable {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) : List Bool :=
  (List.ofFn (fun i : Fin (m * k) => encEntry (tableFun hkm M i))).flatten

/-- 连续解析 `n` 个转移项。 -/
def parseEntries (k m : ℕ) : ℕ → List Bool → Option (List (Entry k m) × List Bool)
  | 0, L => some ([], L)
  | n + 1, L =>
    match parseEntry k m L with
    | none => none
    | some (e, L1) => (parseEntries k m n L1).map (fun p => (e :: p.1, p.2))

/-- **表往返**：解析 `n` 项的编码，拿回整张表。 -/
theorem parseEntries_flat (k m : ℕ) (l : List (Entry k m)) (r : List Bool) :
    parseEntries k m l.length ((l.map encEntry).flatten ++ r) = some (l, r) := by
  induction l with
  | nil => simp [parseEntries]
  | cons e l ih =>
    have hstep : parseEntries k m (e :: l).length (((e :: l).map encEntry).flatten ++ r)
        = (parseEntries k m l.length ((l.map encEntry).flatten ++ r)).map
            (fun p => (e :: p.1, p.2)) := by
      simp [parseEntries, List.map_cons, List.flatten_cons, parseEntry_enc]
    rw [hstep, ih]
    rfl

/-- 表编码走 `List.ofFn` 形态的往返（供解码用）。 -/
theorem parseEntries_ofFn {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) (r : List Bool) :
    parseEntries k m (m * k)
        ((List.ofFn (fun i : Fin (m * k) => encEntry (tableFun hkm M i))).flatten ++ r)
      = some (List.ofFn (tableFun hkm M), r) := by
  have hmap : (List.ofFn (fun i : Fin (m * k) => encEntry (tableFun hkm M i)))
      = (List.ofFn (tableFun hkm M)).map encEntry := by
    rw [List.map_ofFn]
    rfl
  rw [hmap]
  simpa [List.length_ofFn] using parseEntries_flat k m (List.ofFn (tableFun hkm M)) r

/-! ## §4 整机编码与解码 -/

/-- 显式 `Option` 绑定（`simp` 友好的链式组合）。 -/
def ob {α β : Type} : Option α → (α → Option β) → Option β
  | none, _ => none
  | some a, f => f a

@[simp] theorem ob_some {α β : Type} (a : α) (f : α → Option β) : ob (some a) f = f a := rfl

@[simp] theorem ob_none {α β : Type} (f : α → Option β) : ob (none : Option α) f = none := rfl

/-- 表编码的往返（无剩余串版本，解码时用）。 -/
theorem parseEntries_ofFn_nil {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) :
    parseEntries k m (m * k)
        (List.ofFn (fun i : Fin (m * k) => encEntry (tableFun hkm M i))).flatten
      = some (List.ofFn (tableFun hkm M), []) := by
  simpa using parseEntries_ofFn hkm M []

/-- 按上界解析一元码（`v < n` 才接受）。 -/
def parseFin (n : ℕ) (L : List Bool) : Option (Fin n × List Bool) :=
  let p := parseNat L
  if h : p.1 < n then some (⟨p.1, h⟩, p.2) else none

/-- **带界一元码往返**。 -/
theorem parseFin_unary {n : ℕ} (i : Fin n) (r : List Bool) :
    parseFin n (unary i.val ++ r) = some (i, r) := by
  simp [parseFin, parseNat_unary, i.isLt]

/-- 机器编码：六个一元字段 ++ 表。 -/
def encodeTM {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) : List Bool :=
  unary M.start.val ++ (unary M.accept.val ++ (unary M.reject.val ++ (unary M.blank.val
    ++ (unary (M.inp true).val ++ (unary (M.inp false).val ++ encTable hkm M)))))

/-- 机器解码：读六个字段 + 整张表，任何一项不合法就 `none`。 -/
def decodeTM {k m : ℕ} (hkm : 0 < m) (L : List Bool) : Option (TM (Fin k) (Fin m)) :=
  ob (parseFin k L) fun p1 =>
  ob (parseFin k p1.2) fun p2 =>
  ob (parseFin k p2.2) fun p3 =>
  ob (parseFin m p3.2) fun p4 =>
  ob (parseFin m p4.2) fun p5 =>
  ob (parseFin m p5.2) fun p6 =>
  ob (parseEntries k m (m * k) p6.2) fun tb =>
    if hlen : tb.1.length = m * k then
      if tb.2 = [] then
        some
          { start := p1.1
            accept := p2.1
            reject := p3.1
            blank := p4.1
            inp := fun b => if b then p5.1 else p6.1
            δ := fun q a =>
              tb.1.get ⟨m * q.val + a.val, by
                rw [hlen]
                calc m * q.val + a.val
                    < m * q.val + m := by omega
                  _ = m * (q.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
                  _ ≤ m * k := Nat.mul_le_mul_left m (by omega)⟩ }
      else none
    else none

/-- `List.ofFn` 的取值引理（把 `Fin.cast` 的证明项擦掉）。 -/
theorem get_ofFn_apply {n : ℕ} {α : Type} (f : Fin n → α) (j : ℕ) (hj : j < n) :
    (List.ofFn f).get ⟨j, by simpa [List.length_ofFn] using hj⟩ = f ⟨j, hj⟩ := by
  rw [List.get_ofFn]
  congr 1

/-! ## §5 往返主定理 -/

/-- **`decodeTM (encodeTM M) = some M`**：编码无损。 -/
theorem decodeTM_encodeTM {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) :
    decodeTM hkm (encodeTM hkm M) = some M := by
  cases M with
  | mk st ac rj bl inp dl =>
    unfold decodeTM encodeTM encTable
    simp only [ob_some, parseFin_unary, parseEntries_ofFn_nil hkm]
    rw [dite_eq_left (List.length_ofFn (f := tableFun hkm ⟨st, ac, rj, bl, inp, dl⟩))]
    simp only [ite_eq_left trivial]
    congr 1
    rw [TM.mk.injEq]
    refine ⟨Fin.ext rfl, Fin.ext rfl, Fin.ext rfl, Fin.ext rfl, ?_, ?_⟩
    · funext b
      cases b <;> exact Fin.ext rfl
    · funext q a
      simp only [List.get_ofFn, tableFun]
      congr 1
      · exact Fin.ext (by simp [Nat.mul_add_div hkm, Nat.div_eq_of_lt a.isLt])
      · exact Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])

/-- **`encodeTM` 单射**：不同机器的码不同（对角线论证按码枚举时要用）。 -/
theorem encodeTM_injective {k m : ℕ} (hkm : 0 < m) :
    Function.Injective (encodeTM (k := k) (m := m) hkm) := by
  intro M₁ M₂ h
  have h' := congrArg (decodeTM (k := k) (m := m) hkm) h
  rw [decodeTM_encodeTM hkm, decodeTM_encodeTM hkm] at h'
  exact Option.some.inj h'

/-! ## §6 语义内核：表驱动单步 = 真机器单步 -/

/-- 机器的纯数据版（编码只依赖这些字段）。 -/
structure MData (k m : ℕ) where
  start : Fin k
  accept : Fin k
  reject : Fin k
  blank : Fin m
  inp : Bool → Fin m
  δ : Fin k → Fin m → Fin k × Fin m × Dir

/-- 真机器 → 数据。 -/
def MData.ofTM {k m : ℕ} (M : TM (Fin k) (Fin m)) : MData k m :=
  ⟨M.start, M.accept, M.reject, M.blank, M.inp, M.δ⟩

/-- 数据 → 真机器。 -/
def MData.toTM {k m : ℕ} (d : MData k m) : TM (Fin k) (Fin m) :=
  ⟨d.start, d.accept, d.reject, d.blank, d.inp, d.δ⟩

@[simp] theorem MData.toTM_ofTM {k m : ℕ} (M : TM (Fin k) (Fin m)) :
    (MData.ofTM M).toTM = M := rfl

/-- **表驱动单步**：查表得到 `(q', a', d)`，写 `a'`、搬头、进 `q'`；
停机格局是不动点。 -/
def stepData {k m : ℕ} (d : MData k m) (c : Cfg (Fin k) (Fin m)) : Cfg (Fin k) (Fin m) :=
  if c.state = d.accept ∨ c.state = d.reject then c
  else
    let q' := (d.δ c.state c.head).1
    let a' := (d.δ c.state c.head).2.1
    match (d.δ c.state c.head).2.2 with
    | .stay => ⟨q', c.left, a', c.right⟩
    | .left =>
      match c.left with
      | [] => ⟨q', [], d.blank, a' :: c.right⟩
      | b :: l' => ⟨q', l', b, a' :: c.right⟩
    | .right =>
      match c.right with
      | [] => ⟨q', a' :: c.left, d.blank, []⟩
      | b :: r' => ⟨q', a' :: c.left, b, r'⟩

/-- **单步一致**：数据版单步就是真机器单步。 -/
theorem stepData_ofTM {k m : ℕ} (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    stepData (MData.ofTM M) c = M.step c := by
  obtain ⟨s, l, h, r⟩ := c
  unfold stepData TM.step TM.halted MData.ofTM
  by_cases hh : s = M.accept ∨ s = M.reject
  · simp [hh]
  · obtain ⟨q, a, d, hd⟩ :
        ∃ (q : Fin k) (a : Fin m) (d : Dir), M.δ s h = (q, a, d) := ⟨_, _, _, rfl⟩
    simp only [hh, ite_false, hd]
    cases d <;> cases l <;> cases r <;> simp [TM.move]

/-- 数据版跑 `n` 步。 -/
def runData {k m : ℕ} (d : MData k m) : ℕ → Cfg (Fin k) (Fin m) → Cfg (Fin k) (Fin m)
  | 0, c => c
  | n + 1, c => runData d n (stepData d c)

/-- **多步一致**：数据版跑 `n` 步 = 真机器跑 `n` 步。 -/
theorem runData_ofTM {k m : ℕ} (M : TM (Fin k) (Fin m)) (n : ℕ) (c : Cfg (Fin k) (Fin m)) :
    runData (MData.ofTM M) n c = M.run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [runData, TM.run, stepData_ofTM, ih]

/-! ## §7 代价硬账：带子格数 ≤ 输入长度 + 1 + 步数 -/

/-- 带子格数（左带 + 头下 + 右带）。 -/
def zLen {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length

/-- 初始格局的带子格数 ≤ `|x| + 1`。 -/
theorem init_zLen_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) :
    zLen (M.init x) ≤ x.length + 1 := by
  cases x with
  | nil => simp [zLen, TM.init]
  | cons b bs => simp [zLen, TM.init, List.length_map]; omega

/-- **一步最多长一格**。 -/
theorem zLen_step_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    zLen (M.step c) ≤ zLen c + 1 := by
  obtain ⟨s, l, h, r⟩ := c
  obtain ⟨q, a, d, hd⟩ :
      ∃ (q : Q) (a : Γ) (d : Dir), M.δ s h = (q, a, d) := ⟨_, _, _, rfl⟩
  by_cases hh : M.halted ⟨s, l, h, r⟩
  · simp [TM.step, hh, zLen]
  · simp only [TM.step, hh, ite_false, hd, zLen]
    cases d <;> cases l <;> cases r <;> simp [TM.move] <;> omega

/-- **`t` 步后带子格数 ≤ `|x| + 1 + t`**（每步最多新增一格，真的代价下界）。 -/
theorem zLen_run_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    zLen (M.run t (M.init x)) ≤ x.length + 1 + t := by
  induction t with
  | zero => simpa [TM.run] using init_zLen_le M x
  | succ t ih =>
    have hstep : M.run (t + 1) (M.init x) = M.step (M.run t (M.init x)) := by
      rw [M.run_add t 1 (M.init x)]
      rfl
    rw [hstep]
    have := zLen_step_le M (M.run t (M.init x))
    omega

/-! ## §8 缺口具名化：一台固定的通用模拟机 -/

/-- 带子从左到右的「读出来」：每格符号的码依次拼接（字母表按 `Fin` 编号）。 -/
def tapeOf {KU mU : ℕ} (c : Cfg (Fin KU) (Fin mU)) : List Bool :=
  (c.left.reverse.map (fun s => unary s.val)).flatten
    ++ unary c.head.val
    ++ (c.right.map (fun s => unary s.val)).flatten

/-- **带子上出现 `w`**（作为连续的码块）。 -/
def TapeContains {KU mU : ℕ} (c : Cfg (Fin KU) (Fin mU)) (w : List Bool) : Prop :=
  ∃ l r : List Bool, tapeOf c = l ++ w ++ r

/-! ## §7.1 模拟代价下界：带子码长 ≤ 输入长度 + 1 + 步数 -/

/-- 一串符号的码长 ≤ 格数 × 字母表大小（每格至多 `mU` 位，因为 `s.val < mU`）。 -/
theorem length_flatten_le {mU : ℕ} : ∀ (l : List (Fin mU)),
    ((l.map (fun s => unary s.val)).flatten).length ≤ mU * l.length
  | [] => by simp
  | s :: l => by
    rw [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have ih := length_flatten_le l
    have hs : (unary s.val).length ≤ mU := by rw [length_unary]; omega
    omega

/-- 带子上读出的位数 ≤ 字母表大小 × 带子格数。 -/
theorem tapeOf_length_le {KU mU : ℕ} (h : 0 < mU) (c : Cfg (Fin KU) (Fin mU)) :
    (tapeOf c).length ≤ mU * zLen c := by
  have hleft := length_flatten_le c.left.reverse (mU := mU)
  rw [List.length_reverse] at hleft
  have hright := length_flatten_le c.right (mU := mU)
  have hhead : (unary c.head.val).length ≤ mU := by rw [length_unary]; omega
  have hlen : (tapeOf c).length
      = (c.left.reverse.map (fun s => unary s.val)).flatten.length + (unary c.head.val).length
        + (c.right.map (fun s => unary s.val)).flatten.length := by
    simp [tapeOf, List.length_append, Nat.add_assoc]
  rw [hlen, show zLen c = c.left.length + 1 + c.right.length from rfl]
  calc (c.left.reverse.map (fun s => unary s.val)).flatten.length + (unary c.head.val).length
        + (c.right.map (fun s => unary s.val)).flatten.length
      ≤ mU * c.left.length + mU + mU * c.right.length :=
        Nat.add_le_add (Nat.add_le_add hleft hhead) hright
    _ = mU * (c.left.length + 1 + c.right.length) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]

/-- 带子上出现 `w` ⇒ `|w|` 不超过带子位数。 -/
theorem tapeContains_length_le {KU mU : ℕ} {c : Cfg (Fin KU) (Fin mU)} {w : List Bool}
    (h : TapeContains c w) : w.length ≤ (tapeOf c).length := by
  obtain ⟨l, r, hr⟩ := h
  rw [hr]
  simp only [List.length_append]
  omega

/-- **通用代价下界**：字母表 `mU` 的机器跑 `t` 步，带子上出现的码块长度 ≤ `mU*(|x|+1+t)`。
即「想在带上摆出 `|w|` 位的码，至少得跑 `|w|/mU - 1 - |x|` 步」——
任何候选通用机都要付这笔账。 -/
theorem steps_lower_bound {KU mU : ℕ} (hU : 0 < mU) (U : TM (Fin KU) (Fin mU))
    (x : List Bool) (t : ℕ) {w : List Bool}
    (h : TapeContains (U.run t (U.init x)) w) :
    w.length ≤ mU * (x.length + 1 + t) := by
  have h1 := tapeContains_length_le h
  have h2 := tapeOf_length_le hU (U.run t (U.init x))
  have h3 := zLen_run_le U x t
  have h4 : mU * zLen (U.run t (U.init x)) ≤ mU * (x.length + 1 + t) :=
    Nat.mul_le_mul_left mU h3
  omega

/-- 格局编码：状态 ++ 左带（远→近）++ 头下 ++ 右带（近→远）。 -/
def encodeCfg {k m : ℕ} (c : Cfg (Fin k) (Fin m)) : List Bool :=
  unary c.state.val ++ (c.left.reverse.map (fun s => unary s.val)).flatten
    ++ unary c.head.val ++ (c.right.map (fun s => unary s.val)).flatten

/-- **【缺口】通用模拟机**：存在**固定的**（状态数与字母表不随输入/被模拟机器变化）
图灵机 `U`，输入 `encodeTM M ++ x`，在 `c*(t+1)^2` 步内把带子推进到
`M` 跑 `t` 步后的**完整格局编码**。

这是图灵 1936 的通用机。仓库里还没有这台**物理机器**（`δ` 是有限硬连线、
表在带上、逐格扫），所以这里只把它作为具名 `Prop` 留出接口——下游（时间层级 /
`hTier`）可以显式依赖它，审计时一眼看到缺口；**它可满足**（数学事实），
但本文件不证。 -/
def UniversalSimulation : Prop :=
  ∃ (KU mU : ℕ) (_ : 0 < mU) (U : TM (Fin KU) (Fin mU)) (cst : ℕ),
    ∀ (k m : ℕ) (hkm : 0 < m) (M : TM (Fin k) (Fin m)) (x : List Bool) (t : ℕ),
      TapeContains (U.run (cst * (t + 1) * (t + 1)) (U.init (encodeTM hkm M ++ x)))
        (encodeCfg (M.run t (M.init x)))

/-- 拆包接口（下游拿常数和机器）。 -/
theorem universalSimulation_spec (h : UniversalSimulation) :
    ∃ (KU mU : ℕ) (_ : 0 < mU) (U : TM (Fin KU) (Fin mU)) (cst : ℕ),
      ∀ (k m : ℕ) (hkm : 0 < m) (M : TM (Fin k) (Fin m)) (x : List Bool) (t : ℕ),
        TapeContains (U.run (cst * (t + 1) * (t + 1)) (U.init (encodeTM hkm M ++ x)))
          (encodeCfg (M.run t (M.init x))) := h

/-- **`UniversalSimulation` 的必要条件**（数值硬账）：模拟 `t` 步后带上的码位不超过
`mU * (|encodeTM M| + |x| + 1 + c*(t+1)^2)`。这是任何候选通用机都必须满足的不等式。 -/
theorem universalSimulation_necessary (h : UniversalSimulation) :
    ∃ (KU mU : ℕ) (_ : 0 < mU) (U : TM (Fin KU) (Fin mU)) (cst : ℕ),
      ∀ (k m : ℕ) (hkm : 0 < m) (M : TM (Fin k) (Fin m)) (x : List Bool) (t : ℕ),
        (encodeCfg (M.run t (M.init x))).length
          ≤ mU * ((encodeTM hkm M).length + x.length + 1 + cst * (t + 1) * (t + 1)) := by
  obtain ⟨KU, mU, hm, U, cst, H⟩ := h
  refine ⟨KU, mU, hm, U, cst, ?_⟩
  intro k m hkm M x t
  have h1 := steps_lower_bound hm U (encodeTM hkm M ++ x) (cst * (t + 1) * (t + 1))
    (H k m hkm M x t)
  have h2 : (encodeTM hkm M ++ x).length + 1 + cst * (t + 1) * (t + 1)
      = (encodeTM hkm M).length + x.length + 1 + cst * (t + 1) * (t + 1) := by
    simp [List.length_append]
  rw [h2] at h1
  exact h1

/-- **【任务书允许的降级口径】只追上状态**：带子上出现 `M` 当前状态的编码。
比 `UniversalSimulation` 弱（不要求带子内容逐字一致）。 -/
def UniversalSimulationStateOnly : Prop :=
  ∃ (KU mU : ℕ) (_ : 0 < mU) (U : TM (Fin KU) (Fin mU)) (cst : ℕ),
    ∀ (k m : ℕ) (hkm : 0 < m) (M : TM (Fin k) (Fin m)) (x : List Bool) (t : ℕ),
      TapeContains (U.run (cst * (t + 1) * (t + 1)) (U.init (encodeTM hkm M ++ x)))
        (unary (M.run t (M.init x)).state.val)

/-- 子串右扩展：带子里有 `w ++ w'` ⇒ 有 `w`。 -/
theorem tapeContains_of_append {KU mU : ℕ} {c : Cfg (Fin KU) (Fin mU)} {w w' : List Bool}
    (h : TapeContains c (w ++ w')) : TapeContains c w := by
  obtain ⟨l, r, hr⟩ := h
  exact ⟨l, w' ++ r, by rw [hr]; simp [List.append_assoc]⟩

/-- **强 ⇒ 弱**：完整格局一致 ⇒ 状态码出现（任务书的降级口径是主口径的推论）。 -/
theorem universalSimulation_implies_stateOnly (h : UniversalSimulation) :
    UniversalSimulationStateOnly := by
  obtain ⟨KU, mU, hm, U, cst, H⟩ := h
  refine ⟨KU, mU, hm, U, cst, ?_⟩
  intro k m hkm M x t
  have hfull := H k m hkm M x t
  have hsplit : encodeCfg (M.run t (M.init x))
      = unary (M.run t (M.init x)).state.val
        ++ ((M.run t (M.init x)).left.reverse.map (fun s => unary s.val)).flatten
          ++ unary (M.run t (M.init x)).head.val
          ++ ((M.run t (M.init x)).right.map (fun s => unary s.val)).flatten := rfl
  rw [hsplit] at hfull
  obtain ⟨l, r, hr⟩ := hfull
  refine ⟨l, ((M.run t (M.init x)).left.reverse.map (fun s => unary s.val)).flatten
      ++ unary (M.run t (M.init x)).head.val
      ++ ((M.run t (M.init x)).right.map (fun s => unary s.val)).flatten ++ r, ?_⟩
  rw [hr]; simp [List.append_assoc]

/-! ## §9 `#eval` 实测 -/

/-- 4 状态 / 3 符号扫描机（与 `TimeHierarchyGeneral.scanTM` 同形，本文件自足）。 -/
def scan4 : TM (Fin 4) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 2 else 1
  δ := fun q a =>
    if q = 0 then
      (if a = 0 then (2, 0, .stay) else (3, a, .right))
    else if q = 3 then
      (if a = 0 then (1, 0, .stay) else (3, a, .right))
    else (q, a, .stay)

-- 编码长度（`4*3` 个表项，每项三字段）
#eval (encodeTM (k := 4) (m := 3) (by decide : 0 < 3) scan4).length

-- 往返：解码成功
#eval (decodeTM (k := 4) (m := 3) (by decide : 0 < 3)
        (encodeTM (k := 4) (m := 3) (by decide : 0 < 3) scan4)).isSome

-- 往返逐字：解码后再编码，码字与原码完全相同
#eval ((decodeTM (k := 4) (m := 3) (by decide : 0 < 3)
          (encodeTM (k := 4) (m := 3) (by decide : 0 < 3) scan4)).map
        (fun M => encodeTM (k := 4) (m := 3) (by decide : 0 < 3) M)
        == some (encodeTM (k := 4) (m := 3) (by decide : 0 < 3) scan4))

-- 语义内核：数据版单步 = 真单步（输入 `[true]`）
#eval decide (stepData (MData.ofTM scan4) (scan4.init [true]) = scan4.step (scan4.init [true]))

-- 语义内核：跑 5 步逐字一致
#eval decide (runData (MData.ofTM scan4) 5 (scan4.init [true, false, true])
        = scan4.run 5 (scan4.init [true, false, true]))

-- 5 步后停在接受态 `1`（与直接跑一致）
#eval (scan4.run 5 (scan4.init [true, false, true])).state

-- 代价账实例：5 步后带子码位数 ≤ 3 × 格数（`tapeOf_length_le` 的具体数值）
#eval ((tapeOf (scan4.run 5 (scan4.init [true, false, true]))).length)
#eval (zLen (scan4.run 5 (scan4.init [true, false, true])))

-- 步数下界实例：码位数 ≤ 3 * (|x| + 1 + 5)
#eval ((tapeOf (scan4.run 5 (scan4.init [true, false, true]))).length ≤ 3 * (3 + 1 + 5))

/-! ## §10 公理检查 -/

#print axioms parseNat_unary
#print axioms parseEntry_enc
#print axioms parseEntries_flat
#print axioms parseEntries_ofFn
#print axioms decodeTM_encodeTM
#print axioms encodeTM_injective
#print axioms stepData_ofTM
#print axioms runData_ofTM
#print axioms zLen_run_le
#print axioms tapeOf_length_le
#print axioms steps_lower_bound
#print axioms universalSimulation_necessary
#print axioms universalSimulation_implies_stateOnly

end UnivTM
end PvsNP
