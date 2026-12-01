import PvsNP.CollapseInlineDecode
import PvsNP.TapeDecoder

/-!
# S2-N116 · 内联编译器（`A = codeOracle2`）· 第 1 段：**解码段闭环到 `SpaceDecider`**

交接卡：`CARD_S2-N116_内联编译器实例.md`。整卡目标是交一台 `TM (Fin k) (Fin m)`
满足 `InlineSimSpec`（`CollapseCodeQuerySim.lean:122`）。**本文件只做第 1 段（解码）的
规格层闭环**；第 2 段（有限仿真机）与第 3 段（接线）**未做**，缺口逐条写在 §6。

已有前置：
* `decodeQuery`（`CollapseInlineDecode.lean`）：`codeQuery` 三段可变字段的精确解码；
* `readNat / readNats`（`TapeDecoder.lean`）：一元段的 `↔` 刻画，且 `readNat` 由**固定**
  `TM (Fin 3) (Fin 4)` 完成（`readNat_by_fixed_machine`）。

本文件补的一环：**从 `codeTail s` 里把机器本身读出来**（`k,m,d,start,accept,reject,blank,inp,表`），
且「解出的证书 ↔ 原串恰是某个 `codeTail`」是**双向精确**的。

| 定理 | 内容 |
|---|---|
| `Cert` / `encodeCert` | 证书（9 个一元头 + 平铺表）及其编码（逐字 = `codeTail`） |
| `WF` | 良构性：`0<k,0<m`、六格在界内、表长 `= 3(k·m)`、表项逐项在界内 |
| `decodeCert` | 可计算解码；要求恰好吃完且良构 |
| **`decodeCert_encodeCert`** | 良构 ⇒ `decodeCert (encodeCert c) = some c` |
| **`decodeCert_sound`** | 解码成功 ⇒ `encodeCert c = t ∧ WF c` |
| `decodeCert_eq_some_iff` | 像的精确刻画 |
| `certOf` / `encodeCert_certOf` / `certOf_WF` | `SpaceDecider → Cert`，编码 = `codeTail` |
| `toTM` / `toDecider` / **`toDecider_certOf`** | 证书 → `TM (Fin k) (Fin m)` → `SpaceDecider` |
| `decodeQueryCert` / **`decodeQueryCert_codeQuery`** / **`decodeQueryCert_eq_some_iff`** | 合成解码（`codeQuery` 三段 + 证书），像精确刻画 |
| **`decodeQueryCert_certOf_some_iff`** | 主接口：`decodeQueryCert w = some (certOf s, z, S) ↔ w = codeQuery s z S` |

零 `sorry` / 零 `admit` / 零新 `axiom`；公理 ⊆ `{propext, Quot.sound}`（文末逐条 `#print axioms`）。不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace InlineCertCompiler

open PvsNP.TapeDecoder

set_option autoImplicit false
set_option linter.deprecated false

/-! ## 1. 机器证书：`codeTail` 的九个一元头 + 平铺转移表 -/

/-- **证书**：一段 `codeTail` 承载的全部数据。
`flat` 是转移表的平铺形式（每项三个自然数：目标状态、目标符号、方向码）。 -/
structure Cert where
  /-- 状态数。 -/ k : ℕ
  /-- 字母表大小。 -/ m : ℕ
  /-- 空间指数。 -/ d : ℕ
  /-- 起始状态。 -/ st : ℕ
  /-- 接受状态。 -/ ac : ℕ
  /-- 拒绝状态。 -/ rj : ℕ
  /-- 空白符号。 -/ bl : ℕ
  /-- `inp false`。 -/ if0 : ℕ
  /-- `inp true`。 -/ if1 : ℕ
  /-- 平铺转移表。 -/ flat : List ℕ
  deriving DecidableEq, Repr

/-- 表项逐项在界内（`Bool` 版，供可计算解码使用）。 -/
def tabOK (k m : ℕ) (flat : List ℕ) : Bool :=
  (chunk3 flat).all (fun p => decide (p.1 < k) && decide (p.2.1 < m) && decide (p.2.2 < 3))

/-- **良构**：九个头的界 + 表长 + 表项界。 -/
def WF (c : Cert) : Prop :=
  0 < c.k ∧ 0 < c.m ∧ c.st < c.k ∧ c.ac < c.k ∧ c.rj < c.k ∧
  c.bl < c.m ∧ c.if0 < c.m ∧ c.if1 < c.m ∧
  c.flat.length = 3 * (c.k * c.m) ∧ tabOK c.k c.m c.flat = true

instance (c : Cert) : Decidable (WF c) := by
  unfold WF tabOK
  infer_instance

/-- 编码：与 `codeTail` 逐字同形（九个 `CodeBits.unary` + `encNats` 表）。 -/
def encodeCert (c : Cert) : List Bool :=
  CodeBits.unary c.k ++ CodeBits.unary c.m ++ CodeBits.unary c.d ++
  CodeBits.unary c.st ++ CodeBits.unary c.ac ++ CodeBits.unary c.rj ++
  CodeBits.unary c.bl ++ CodeBits.unary c.if0 ++ CodeBits.unary c.if1 ++
  CodeBits.encNats c.flat

/-! ## 2. 可计算解码：九段一元 + `3(k·m)` 个表项 -/

/-- **解码**：读九段一元与 `3(k·m)` 个表项；**必须恰好吃完**且良构，否则 `none`。 -/
def decodeCert (t : List Bool) : Option Cert :=
  match readNat t with
  | none => none
  | some (k, r1) =>
  match readNat r1 with
  | none => none
  | some (m, r2) =>
  match readNat r2 with
  | none => none
  | some (dd, r3) =>
  match readNat r3 with
  | none => none
  | some (st, r4) =>
  match readNat r4 with
  | none => none
  | some (ac, r5) =>
  match readNat r5 with
  | none => none
  | some (rj, r6) =>
  match readNat r6 with
  | none => none
  | some (bl, r7) =>
  match readNat r7 with
  | none => none
  | some (i0, r8) =>
  match readNat r8 with
  | none => none
  | some (i1, r9) =>
  match readNats (3 * (k * m)) r9 with
  | none => none
  | some (flat, r10) =>
    let c : Cert := ⟨k, m, dd, st, ac, rj, bl, i0, i1, flat⟩
    if r10 = [] ∧ WF c then some c else none

/-- `readNat` 在 `CodeBits.unary` 上的往返（不展开 `unary` 到 `replicate`）。 -/
theorem readNat_unary (n : ℕ) (r : List Bool) :
    readNat (CodeBits.unary n ++ r) = some (n, r) := by
  induction n with
  | zero => simp [CodeBits.unary, readNat]
  | succ n ih =>
    rw [show CodeBits.unary (n + 1) ++ r = true :: (CodeBits.unary n ++ r) from by
      simp [CodeBits.unary, List.replicate_succ]]
    simp only [readNat, ih, Option.map_some]

/-- `readNats` 在 `CodeBits.encNats` 上（恰好 `|ns|` 段，无尾）。 -/
theorem readNats_unary_nats : ∀ (ns : List ℕ),
    readNats ns.length (CodeBits.encNats ns) = some (ns, [])
  | [] => by simp [readNats, CodeBits.encNats]
  | x :: xs => by
    rw [show CodeBits.encNats (x :: xs) = CodeBits.unary x ++ CodeBits.encNats xs from rfl,
      List.length_cons, readNats, readNat_unary]
    simp only [Option.bind_some]
    rw [readNats_unary_nats xs]
    rfl

/-! ### 2.1 往返（良构 ⇒ 解码还原） -/

theorem decodeCert_encodeCert (c : Cert) (h : WF c) :
    decodeCert (encodeCert c) = some c := by
  obtain ⟨hk, hm, hst, hac, hrj, hbl, hi0, hi1, hlen, hok⟩ := h
  have h3 : 3 * (c.k * c.m) = c.flat.length := hlen.symm
  unfold decodeCert encodeCert
  simp only [List.append_assoc, h3, readNat_unary, readNats_unary_nats]
  simp only [true_and]
  have hc : WF (⟨c.k, c.m, c.d, c.st, c.ac, c.rj, c.bl, c.if0, c.if1, c.flat⟩ : Cert) :=
    ⟨hk, hm, hst, hac, hrj, hbl, hi0, hi1, hlen, hok⟩
  simp [hc]

/-- `CodeBits.encNats` 与 `TapeDecoder.encNats` 是同一个函数。 -/
theorem CodeBits_encNats_eq (l : List ℕ) : CodeBits.encNats l = encNats l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [CodeBits.encNats, encNats, CodeBits.unary, TapeDecoder.encNat, ih]

/-! ### 2.2 无损（解码成功 ⇒ 原串恰是编码 ∧ 良构） -/

theorem decodeCert_sound {t : List Bool} {c : Cert}
    (h : decodeCert t = some c) : encodeCert c = t ∧ WF c := by
  unfold decodeCert at h
  rcases h1 : readNat t with _ | ⟨k, r1⟩
  · simp only [h1] at h; exact absurd h (by simp)
  simp only [h1] at h
  rcases h2 : readNat r1 with _ | ⟨m, r2⟩
  · simp only [h2] at h; exact absurd h (by simp)
  simp only [h2] at h
  rcases h3 : readNat r2 with _ | ⟨dd, r3⟩
  · simp only [h3] at h; exact absurd h (by simp)
  simp only [h3] at h
  rcases h4 : readNat r3 with _ | ⟨st, r4⟩
  · simp only [h4] at h; exact absurd h (by simp)
  simp only [h4] at h
  rcases h5 : readNat r4 with _ | ⟨ac, r5⟩
  · simp only [h5] at h; exact absurd h (by simp)
  simp only [h5] at h
  rcases h6 : readNat r5 with _ | ⟨rj, r6⟩
  · simp only [h6] at h; exact absurd h (by simp)
  simp only [h6] at h
  rcases h7 : readNat r6 with _ | ⟨bl, r7⟩
  · simp only [h7] at h; exact absurd h (by simp)
  simp only [h7] at h
  rcases h8 : readNat r7 with _ | ⟨i0, r8⟩
  · simp only [h8] at h; exact absurd h (by simp)
  simp only [h8] at h
  rcases h9 : readNat r8 with _ | ⟨i1, r9⟩
  · simp only [h9] at h; exact absurd h (by simp)
  simp only [h9] at h
  rcases h10 : readNats (3 * (k * m)) r9 with _ | ⟨flat, r10⟩
  · simp only [h10] at h; exact absurd h (by simp)
  simp only [h10] at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hr, hwf⟩ := hcond
    have e1 := (readNat_eq_some_iff t k r1).mp h1
    have e2 := (readNat_eq_some_iff r1 m r2).mp h2
    have e3 := (readNat_eq_some_iff r2 dd r3).mp h3
    have e4 := (readNat_eq_some_iff r3 st r4).mp h4
    have e5 := (readNat_eq_some_iff r4 ac r5).mp h5
    have e6 := (readNat_eq_some_iff r5 rj r6).mp h6
    have e7 := (readNat_eq_some_iff r6 bl r7).mp h7
    have e8 := (readNat_eq_some_iff r7 i0 r8).mp h8
    have e9 := (readNat_eq_some_iff r8 i1 r9).mp h9
    have e10 := (readNats_eq_some_iff (3 * (k * m)) r9 flat r10).mp h10
    refine ⟨?_, hwf⟩
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10.2, hr]
    simp [encodeCert, CodeBits.unary, TapeDecoder.encNat, CodeBits_encNats_eq, List.append_assoc]
  · simp at h

/-- **像的精确刻画**（解码 ↔ 恰是某张良构证书的编码）。 -/
theorem decodeCert_eq_some_iff (t : List Bool) (c : Cert) :
    decodeCert t = some c ↔ encodeCert c = t ∧ WF c :=
  ⟨decodeCert_sound, fun h => by rw [← h.1]; exact decodeCert_encodeCert c h.2⟩

/-! ## 3. 从 `SpaceDecider` 到证书 -/

/-- **证书化**：`SpaceDecider` 的九个字段 + `tableFlat`。 -/
def certOf (s : SpaceDecider) : Cert :=
  ⟨s.k, s.m, s.d, s.M.start.val, s.M.accept.val, s.M.reject.val,
   s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val, tableFlat s⟩

/-- 证书化后编码**逐字**是 `codeTail`。 -/
theorem encodeCert_certOf (s : SpaceDecider) : encodeCert (certOf s) = codeTail s := by
  simp [encodeCert, certOf, codeTail, List.append_assoc]

/-- 方向码总 `< 3`。 -/
theorem dirCode_lt_three (D : Dir) : dirCode D < 3 := by cases D <;> decide

/-- 表项（行主序）逐项在界内。 -/
theorem tableFn_bounds (s : SpaceDecider) (i : Fin (s.k * s.m)) :
    (tableFn s i).1 < s.k ∧ (tableFn s i).2.1 < s.m ∧ (tableFn s i).2.2 < 3 := by
  have hk : 0 < s.k := by have := s.M.start.isLt; omega
  have hm : 0 < s.m := by have := s.M.blank.isLt; omega
  by_cases h : i.val / s.m < s.k ∧ i.val % s.m < s.m
  · simp only [tableFn, δNat, dif_pos h]
    exact ⟨(s.M.δ ⟨_, h.1⟩ ⟨_, h.2⟩).1.isLt, (s.M.δ ⟨_, h.1⟩ ⟨_, h.2⟩).2.1.isLt,
      dirCode_lt_three _⟩
  · simp only [tableFn, δNat, dif_neg h]
    exact ⟨hk, hm, by decide⟩

/-- 表里每一项都在界内。 -/
theorem tableList_bounds (s : SpaceDecider) :
    ∀ p ∈ tableList s, p.1 < s.k ∧ p.2.1 < s.m ∧ p.2.2 < 3 := by
  intro p hp
  rw [tableList, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  exact tableFn_bounds s i

/-- `tableFlat` 通过良构检查。 -/
theorem tabOK_self (s : SpaceDecider) : tabOK s.k s.m (tableFlat s) = true := by
  rw [tabOK, chunk3_tableFlat, List.all_eq_true]
  intro p hp
  obtain ⟨h1, h2, h3⟩ := tableList_bounds s p hp
  simp [h1, h2, h3]

/-- 任何 `SpaceDecider` 的证书良构。 -/
theorem certOf_WF (s : SpaceDecider) : WF (certOf s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) s.M.start.isLt
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) s.M.blank.isLt
  · exact s.M.start.isLt
  · exact s.M.accept.isLt
  · exact s.M.reject.isLt
  · exact s.M.blank.isLt
  · exact (s.M.inp false).isLt
  · exact (s.M.inp true).isLt
  · exact tableFlat_length s
  · exact tabOK_self s

/-- **在像上解码**：`codeTail s` 解出 `certOf s`。 -/
theorem decodeCert_codeTail (s : SpaceDecider) :
    decodeCert (codeTail s) = some (certOf s) := by
  rw [← encodeCert_certOf s]
  exact decodeCert_encodeCert (certOf s) (certOf_WF s)

/-! ## 4. 证书 → `TM (Fin k) (Fin m)` -/

/-- 方向码的解码。 -/
def natDir (n : ℕ) : Dir := if n = 0 then Dir.left else if n = 1 then Dir.right else Dir.stay

theorem natDir_dirCode (D : Dir) : natDir (dirCode D) = D := by
  cases D <;> simp [natDir, dirCode]

/-- 平铺表按三元组取项（越界给零项）。 -/
def tabAt (flat : List ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  ((chunk3 flat)[i]?).getD (0, 0, 0)

/-- **证书 → 真机**：`Fin c.k` 状态、`Fin c.m` 符号。 -/
def toTM (c : Cert) (hk : 0 < c.k) (hm : 0 < c.m) : TM (Fin c.k) (Fin c.m) where
  start := ⟨c.st % c.k, Nat.mod_lt _ hk⟩
  accept := ⟨c.ac % c.k, Nat.mod_lt _ hk⟩
  reject := ⟨c.rj % c.k, Nat.mod_lt _ hk⟩
  blank := ⟨c.bl % c.m, Nat.mod_lt _ hm⟩
  inp := fun b => ⟨(if b then c.if1 else c.if0) % c.m, Nat.mod_lt _ hm⟩
  δ := fun q g =>
    let p := tabAt c.flat (q.val * c.m + g.val)
    (⟨p.1 % c.k, Nat.mod_lt _ hk⟩, ⟨p.2.1 % c.m, Nat.mod_lt _ hm⟩, natDir p.2.2)

/-- **证书 → `SpaceDecider`**（良构才给）。 -/
def toDecider (c : Cert) : Option SpaceDecider :=
  if h : WF c then some ⟨c.k, c.m, toTM c h.1 h.2.1, c.d⟩ else none

/-- `tableFlat` 上取第 `q·m+g` 项 = `δ q g` 的三元编码。 -/
theorem tabAt_tableFlat (s : SpaceDecider) (q : Fin s.k) (g : Fin s.m) :
    tabAt (tableFlat s) (q.val * s.m + g.val) =
      ((s.M.δ q g).1.val, (s.M.δ q g).2.1.val, dirCode (s.M.δ q g).2.2) := by
  unfold tabAt
  have hlt : q.val * s.m + g.val < s.k * s.m := CodeBits.idx_lt q.isLt g.isLt
  rw [chunk3_tableFlat, tableList_getElem s q g hlt]
  rfl

/-- **在真机上往返**：由 `s` 造的证书，`toTM` 还原出同一台 `s.M`。 -/
theorem toTM_certOf (s : SpaceDecider) (hk : 0 < s.k) (hm : 0 < s.m) :
    toTM (certOf s) hk hm = s.M := by
  obtain ⟨k, m, M, d⟩ := s
  obtain ⟨start, accept, reject, blank, inp, δ⟩ := M
  show toTM (certOf ⟨k, m, ⟨start, accept, reject, blank, inp, δ⟩, d⟩) hk hm
      = ⟨start, accept, reject, blank, inp, δ⟩
  unfold toTM certOf
  rw [TM.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.ext (Nat.mod_eq_of_lt start.isLt)
  · exact Fin.ext (Nat.mod_eq_of_lt accept.isLt)
  · exact Fin.ext (Nat.mod_eq_of_lt reject.isLt)
  · exact Fin.ext (Nat.mod_eq_of_lt blank.isLt)
  · funext b
    cases b
    · exact Fin.ext (Nat.mod_eq_of_lt (inp false).isLt)
    · exact Fin.ext (Nat.mod_eq_of_lt (inp true).isLt)
  · funext q g
    have hq := tabAt_tableFlat ⟨k, m, ⟨start, accept, reject, blank, inp, δ⟩, d⟩ q g
    simp only [hq]
    refine Prod.ext (Fin.ext (Nat.mod_eq_of_lt (δ q g).1.isLt))
      (Prod.ext (Fin.ext (Nat.mod_eq_of_lt (δ q g).2.1.isLt)) ?_)
    exact natDir_dirCode (δ q g).2.2

/-- **证书 → 判定器的往返**：`certOf` 后 `toDecider` 回到原机。 -/
theorem toDecider_certOf (s : SpaceDecider) : toDecider (certOf s) = some s := by
  unfold toDecider
  rw [dif_pos (certOf_WF s)]
  simp only [Option.some.injEq]
  have h := toTM_certOf s (certOf_WF s).1 (certOf_WF s).2.1
  simp only [h]
  rfl

/-- **规范形解码**：任何「长度前缀 + z + 预算 + 尾」的串都解回 `(z,S,t)`。 -/
theorem decodeQuery_shape (z : List Bool) (S : ℕ) (t : List Bool) :
    decodeQuery (CodeBits.unary z.length ++ z ++ CodeBits.unary S ++ t) = some (z, S, t) := by
  unfold decodeQuery
  simp only [List.append_assoc]
  rw [CodeBits.parseUnary_unary]
  simp only [Option.bind_some]
  rw [List.drop_left, List.take_left, CodeBits.parseUnary_unary]
  rfl

/-! ## 5. 合成：`codeQuery` 的解码（含机器重建） -/

/-- **证书级解码**：`codeQuery` 的三段可变字段 + 机器证书。 -/
def decodeQueryCert (w : List Bool) : Option (Cert × List Bool × ℕ) :=
  match decodeQuery w with
  | none => none
  | some p =>
    match decodeCert p.2.2 with
    | none => none
    | some c => some (c, p.1, p.2.1)

/-- **在像上**：`codeQuery s z S` 解出 `(certOf s, z, S)`。 -/
theorem decodeQueryCert_codeQuery (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    decodeQueryCert (codeQuery s z S) = some (certOf s, z, S) := by
  unfold decodeQueryCert
  simp only [decodeQuery_codeQuery]
  rw [decodeCert_codeTail]

/-- **像的精确刻画**（整条 `codeQuery`）：解出 `(c,z,S)` 当且仅当原串是
`unary |z| ++ z ++ unary S ++ encodeCert c` 且 `c` 良构。 -/
theorem decodeQueryCert_eq_some_iff (w : List Bool) (c : Cert) (z : List Bool) (S : ℕ) :
    decodeQueryCert w = some (c, z, S) ↔
      w = CodeBits.unary z.length ++ z ++ CodeBits.unary S ++ encodeCert c ∧ WF c := by
  constructor
  · intro h
    unfold decodeQueryCert at h
    rcases hq : decodeQuery w with _ | ⟨z', S', t⟩
    · simp only [hq] at h; exact absurd h (by simp)
    simp only [hq] at h
    rcases hc : decodeCert t with _ | c'
    · simp only [hc] at h; exact absurd h (by simp)
    simp only [hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hw := decodeQuery_split hq
    obtain ⟨henc, hwf⟩ := decodeCert_sound hc
    exact ⟨by rw [hw, ← henc], hwf⟩
  · rintro ⟨hw, hwf⟩
    unfold decodeQueryCert
    rw [hw, decodeQuery_shape]
    simp only [decodeCert_encodeCert c hwf]

/-- **主接口（像 = `codeQuery` 的像）**：解出的证书是某个真判定器的证书时，
原串就是那条 `codeQuery`；反之亦然。这是「非像串必须被判出来」那条义务的解码侧依据。 -/
theorem decodeQueryCert_certOf_some_iff (w : List Bool) (s : SpaceDecider)
    (z : List Bool) (S : ℕ) :
    decodeQueryCert w = some (certOf s, z, S) ↔ w = codeQuery s z S := by
  rw [decodeQueryCert_eq_some_iff]
  constructor
  · rintro ⟨hw, -⟩
    rw [hw, encodeCert_certOf]
    rfl
  · intro hw
    refine ⟨?_, certOf_WF s⟩
    rw [hw]
    rfl

/-! ## 6. 未完成（诚实清单，**不冒充** `InlineSimSpec`）

1. **机器级解码未做**：本文件给的是解码函数的**规格层**闭环（`decodeQueryCert`，含精确像刻画），
   加上「证书 → 具体 `TM (Fin k) (Fin m)`」（`toTM`，`toTM_certOf` 在真机上往返）。
   把九段一元 + 表段串成**一台** `TM (Fin k) (Fin m)` 的机器尚未落地：现有机器侧零件是
   `DecodeTM.unaryScanTM : TM (Fin 3) (Fin 4)`（一段，`n+1` 步精确）与
   `HeadTM4/TabTM`（`TM ℕ ΓH`，状态含无界计数，不是 `Fin k`）。单带 `{1ⁿ0z}` 匹配的
   `Ω(n²/log n)` 下界已在 `CollapseInlineDecodeTM.lean` 头注记录，故卡里设想的
   「解码 ≤ c·|w|+c 步」**不能写**，只能写二次步界或改编码。
2. **有限仿真机未做**：卡 §3.2 的「按 `tableFlat` 跑 `S` 步、`Fin k`/`Fin m` 收口、`|w|^d+d` 账」
   未做。缺口与 `NOTES_G7_INLINE.md` §1.3/§4-4 一致：需要**一致版 stepHTM**
   （现有 `InterpStepTM` / `SimStepBridge` 建在 `TM Q Sym` 上，`Sym` 无限、无 `Fintype`，
   不能直接 `reindex` 到 `Fin m`），再叠 `exists_fin_form` 的 `reindex`/`mapSym`。
3. **接线未做**：`inlineSimSpec_codeOracle2`（`∃ k m U d, InlineSimSpec k m U d`）**未证**，
   因此 `codeQuerySim_codeOracle2 : CodeQuerySim` 也**未证**。本文件不提供任何 `InlineSimSpec`
   实例，也不留占位/`sorry` 定理。
4. 本文件对第 1 段的贡献是**真结论**：`codeQuery` 的像 ↔ `decodeQueryCert` 的像
   （`decodeQueryCert_certOf_some_iff`），且解出的是一台**具体的** `SpaceDecider`
   （`toDecider_certOf`）。下一棒可直接拿 `decodeQueryCert` 当编译器的前端规格，
   把「串 → 机器」那一步改成「串 → 状态块铺到带上」（`HeadTM4`/`TabTM` 已有铺带机，
   待解决的问题是状态数无界）。

-/

end InlineCertCompiler
end PvsNP

#print axioms PvsNP.InlineCertCompiler.decodeCert_encodeCert
#print axioms PvsNP.InlineCertCompiler.decodeCert_sound
#print axioms PvsNP.InlineCertCompiler.decodeCert_eq_some_iff
#print axioms PvsNP.InlineCertCompiler.certOf_WF
#print axioms PvsNP.InlineCertCompiler.toTM_certOf
#print axioms PvsNP.InlineCertCompiler.toDecider_certOf
#print axioms PvsNP.InlineCertCompiler.decodeQueryCert_codeQuery
#print axioms PvsNP.InlineCertCompiler.decodeQueryCert_eq_some_iff
#print axioms PvsNP.InlineCertCompiler.decodeQueryCert_certOf_some_iff
