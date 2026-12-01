/-
# S2-N74 · 内联应答机：给一个候选证书 `w`，**验证它**

详见 `CARD_S2-N74_内联应答机.md`。本文件**只做** `InlineCertSearch` 缺的三件里的 ③：

> 给一个候选查询串 `w`（应当形如 `codeQuery s z S`），把它的**机器代码 + 输入 + 一元预算**
> 解出来，跑被解码的机器，看是否接受。**不枚举证书、不求 `q.eval`、不判定具体语言。**

## 路线（照卡片的硬要求）

`w --decodeQuery--> (z,S,代码尾) --decodeTail--> TailCode --toCode--> MachineCode
--mkTM--> TM (Fin k) (Fin m) --acceptsInSpace z S--> Bool`

* **解码不重造**：代码尾用 `UniversalSpaceSim.decodeNats`（「读恰好 `n` 段一元」的原语）解九个头；
  表是 `3*(k*m)` 段一元，同样一次读完。机器对象直接用 `MachineCode` + `mkTM`，不碰 `simStep` 内部。
* **编码格式看清楚**：`codeTail s` 字段序是 `k, m, d, start, accept, reject, blank, inp0, inp1,
  encNats (tableFlat s)`（`CodeOracleRoute.codeTail`），**不是** `codeBits` 的「预算在前」序 ⇒
  `decodeTail` 按实际字段序解，不复用 `decodeMachine`（后者是 `encodeMachine` 的 9 头 + 5×规则）。

## 交付

| # | 定理 | 内容 |
|---|---|---|
| 1 | `decodeTail` + `decodeTail_codeTail` | 代码尾解码（可计算）/ 像上正确（零 `Classical.choice`） |
| 2 | `lookup_toCode` | 行主序表 ⇒ `lookupRule` 命中第 `q*m+g` 条（唯一性用 `find?_ofFn_eq_some_of_injective`） |
| 3 | `mkTM_tailOf` | 解码再 `mkTM` = 原机器 `s.M`（含 `δ` 逐点相等） |
| 4 | `codeTail_machine_self` | 重建机器的 `codeTail` 逐字等于原尾（反方向闭环） |
| 5 | **`certVerify`** + **`certVerify_spec`** | 判定程序 + 与 `codeQuery` 语义**精确一致**（`↔`） |
| 6 | **`certVerify_cost`** | 显式界，接 `certPeak` 的 `(u+1)` 与 `8(W+1)²` 两项 |

判据：零 `sorry` / 零 `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
本文件不改任何已存在 `.lean`。
-/

import PvsNP.CollapseInlineDecode
import PvsNP.UniversalSpaceSim
import PvsNP.SliceGapCert

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP
namespace CertVerifyTM

open PvsNP.UniversalSpaceSim

/-! ## §1 代码尾的解码与编码 -/

/-- 代码尾解码后的形状：九个一元字段（`codeTail` 前九段）+ 转移表三元组（`d` 不参与模拟）。 -/
structure TailCode where
  k : ℕ
  m : ℕ
  d : ℕ
  start : ℕ
  accept : ℕ
  reject : ℕ
  blank : ℕ
  inp0 : ℕ
  inp1 : ℕ
  tbl : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- **代码尾解码**（可计算）：读九个一元字段，再读 `3*(k*m)` 段一元当表（段数由头部 `k,m` 定，
故不用「读到尾」式解析；多余符号一律 `none`）。 -/
def decodeTail (t : List Bool) : Option TailCode :=
  match decodeNats 9 t with
  | none => none
  | some (h, rest) =>
      match h with
      | [k, m, d, st, ac, rj, bl, i0, i1] =>
          match decodeNats (3 * (k * m)) rest with
          | none => none
          | some (ns, rest2) =>
              if rest2 = [] then
                some ⟨k, m, d, st, ac, rj, bl, i0, i1, chunk3 ns⟩
              else none
      | _ => none

/-- 机器 `s` 的代码尾解出来的形状。 -/
def tailOf (s : SpaceDecider) : TailCode :=
  ⟨s.k, s.m, s.d, s.M.start.val, s.M.accept.val, s.M.reject.val, s.M.blank.val,
    (s.M.inp false).val, (s.M.inp true).val, tableList s⟩

/-- `CodeBits.encNats` 就是 `encodeNats`（同一份一元编码，只是归纳定义 vs `flatMap`）。 -/
theorem encNats_eq_encodeNats (l : List ℕ) : CodeBits.encNats l = encodeNats l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [CodeBits.encNats, encodeNats, CodeBits.unary, encodeNat, ih]

/-- `codeTail` 就是「九个一元字段 + 转移表」的拼接（字段序照 `CodeOracleRoute.codeTail`）。 -/
theorem codeTail_eq_encodeNats (s : SpaceDecider) :
    codeTail s =
      encodeNats [s.k, s.m, s.d, s.M.start.val, s.M.accept.val, s.M.reject.val,
          s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val]
        ++ encodeNats (tableFlat s) := by
  simp only [codeTail, encodeNats, encodeNat, CodeBits.unary, encNats_eq_encodeNats,
    List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]

/-- **像上解码正确**：`decodeTail (codeTail s) = some (tailOf s)`。 -/
theorem decodeTail_codeTail (s : SpaceDecider) :
    decodeTail (codeTail s) = some (tailOf s) := by
  have hlen : (tableFlat s).length = 3 * (s.k * s.m) := tableFlat_length s
  have hfield : ([s.k, s.m, s.d, s.M.start.val, s.M.accept.val, s.M.reject.val,
      s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val] : List ℕ).length = 9 := by
    simp
  have step1 : decodeNats 9 (encodeNats [s.k, s.m, s.d, s.M.start.val, s.M.accept.val,
        s.M.reject.val, s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val]
      ++ encodeNats (tableFlat s))
      = some ([s.k, s.m, s.d, s.M.start.val, s.M.accept.val, s.M.reject.val,
          s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val], encodeNats (tableFlat s)) := by
    simpa only [← hfield] using
      (decodeNats_encode_append [s.k, s.m, s.d, s.M.start.val, s.M.accept.val, s.M.reject.val,
        s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val] (encodeNats (tableFlat s)))
  have step2 : decodeNats (3 * (s.k * s.m)) (encodeNats (tableFlat s))
      = some (tableFlat s, []) := by
    simpa only [← hlen, List.append_nil] using
      (decodeNats_encode_append (tableFlat s) [])
  unfold decodeTail
  rw [codeTail_eq_encodeNats, step1]
  show (match ([s.k, s.m, s.d, s.M.start.val, s.M.accept.val, s.M.reject.val,
        s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val] : List ℕ) with
      | [k, m, d, st, ac, rj, bl, i0, i1] =>
          (match decodeNats (3 * (k * m)) (encodeNats (tableFlat s)) with
           | none => none
           | some (ns, rest2) =>
              if rest2 = [] then
                some ⟨k, m, d, st, ac, rj, bl, i0, i1, chunk3 ns⟩
              else none)
      | _ => none) = some (tailOf s)
  simp only [step2, ↓reduceIte, chunk3_tableFlat, tailOf]


/-! ## §2 代码尾 → `MachineCode` → `mkTM`

`codeTail` 的表是**行主序** `k*m` 个三元组（第 `q*m+g` 项是 `(q,g)`）；`rowRule` 照此造
`Rule` 列表，`mkTM` 得机器。「命中正确规则」用 `find?_ofFn_eq_some_of_injective`（要 `m > 0`）。 -/

/-- 第 `i` 条规则（行主序）：状态 `i / m`、读符号 `i % m`，后三段抄表。 -/
def rowRule (c : TailCode) (i : Fin c.tbl.length) : Rule :=
  ⟨i.val / c.m, i.val % c.m, (c.tbl.get i).1, (c.tbl.get i).2.1, (c.tbl.get i).2.2⟩

/-- 由代码尾造出 `MachineCode`（行主序规则表）。 -/
def toCode (c : TailCode) : MachineCode where
  k := c.k
  m := c.m
  start := c.start
  accept := c.accept
  reject := c.reject
  blank := c.blank
  inp0 := c.inp0
  inp1 := c.inp1
  rules := List.ofFn (rowRule c)

theorem toCode_rules (c : TailCode) : (toCode c).rules = List.ofFn (rowRule c) := rfl

/-- 行主序规则表是**单射**：`(i/m, i%m)` 在 `m > 0` 时确定 `i`。 -/
theorem rowRule_injective (c : TailCode) (hm : 0 < c.m) : Function.Injective (rowRule c) := by
  intro i j h
  have h1 : i.val / c.m = j.val / c.m := congrArg Rule.s h
  have h2 : i.val % c.m = j.val % c.m := congrArg Rule.a h
  apply Fin.ext
  calc i.val = c.m * (i.val / c.m) + i.val % c.m := (Nat.div_add_mod i.val c.m).symm
    _ = c.m * (j.val / c.m) + j.val % c.m := by rw [h1, h2]
    _ = j.val := Nat.div_add_mod j.val c.m

/-- **行主序查表命中正确规则**：`lookupRule q g` 就是第 `q*m+g` 条。 -/
theorem lookup_toCode (c : TailCode) (hm : 0 < c.m) (hlen : c.tbl.length = c.k * c.m)
    {q g : ℕ} (hq : q < c.k) (hg : g < c.m) (hlt : q * c.m + g < c.tbl.length) :
    (toCode c).lookupRule q g = rowRule c ⟨q * c.m + g, hlt⟩ := by
  have hdiv : (q * c.m + g) / c.m = q := by
    rw [Nat.add_comm (q * c.m) g, Nat.add_mul_div_right g q hm,
      Nat.div_eq_of_lt hg, Nat.zero_add]
  have hmod : (q * c.m + g) % c.m = g := by
    rw [Nat.add_comm (q * c.m) g, Nat.add_mul_mod_self_right g q c.m,
      Nat.mod_eq_of_lt hg]
  unfold MachineCode.lookupRule
  rw [toCode_rules]
  rw [(List.find?_ofFn_eq_some_of_injective (f := rowRule c)
      (p := fun r => r.s = q ∧ r.a = g) (i := ⟨q * c.m + g, hlt⟩)
      (rowRule_injective c hm)).mpr ⟨?_, ?_⟩]
  · rfl
  · simp [rowRule, hdiv, hmod]
  · intro j hj hp
    have hpd : decide ((rowRule c j).s = q ∧ (rowRule c j).a = g) = true := hp
    obtain ⟨hp1, hp2⟩ := of_decide_eq_true hpd
    simp only [rowRule] at hp1 hp2
    have hj' : j.val < q * c.m + g := hj
    have : j.val = q * c.m + g := by
      calc j.val = c.m * (j.val / c.m) + j.val % c.m := (Nat.div_add_mod j.val c.m).symm
        _ = c.m * q + g := by rw [hp1, hp2]
        _ = q * c.m + g := by rw [Nat.mul_comm c.m q]
    omega

/-- 行主序索引落在表内：`q < k`、`g < m` ⇒ `q*m + g < k*m`。 -/
theorem idx_lt {k m q g : ℕ} (hq : q < k) (hg : g < m) : q * m + g < k * m := by
  have h1 : q + 1 ≤ k := hq
  have h2 : (q + 1) * m ≤ k * m := Nat.mul_le_mul_right m h1
  have h3 : (q + 1) * m = q * m + m := Nat.succ_mul q m
  omega

/-- **`mkTM` 的转移（查表已定）**：`lookupRule` 命中 `r` ⇒ `δ` 就是 `r` 的三段。 -/
theorem mkTM_delta_of_lookup {c : MachineCode} (hk : 0 < c.k) (hm : 0 < c.m)
    (s : Fin c.k) (a : Fin c.m) (r : Rule) (hlk : c.lookupRule s.val a.val = r)
    (h1 : r.s' < c.k) (h2 : r.a' < c.m) :
    (c.mkTM hk hm).δ s a = (⟨r.s', h1⟩, ⟨r.a', h2⟩, MachineCode.dirOf r.dir) := by
  have hv1 : ((c.mkTM hk hm).δ s a).1.val = r.s' := by
    simp only [MachineCode.mkTM, hlk, Nat.mod_eq_of_lt h1]
  have hv2 : ((c.mkTM hk hm).δ s a).2.1.val = r.a' := by
    simp only [MachineCode.mkTM, hlk, Nat.mod_eq_of_lt h2]
  have hv3 : ((c.mkTM hk hm).δ s a).2.2 = MachineCode.dirOf r.dir := by
    simp only [MachineCode.mkTM, hlk]
  exact Prod.ext (Fin.ext hv1) (Prod.ext (Fin.ext hv2) hv3)

/-- `mkTM` 在行主序代码上的转移（`mkTM_delta_of_lookup` + `lookup_toCode` 接线）。 -/
theorem mkTM_delta (c : TailCode) (hk : 0 < c.k) (hm : 0 < c.m)
    (hlen : c.tbl.length = c.k * c.m) {q g : ℕ} (hq : q < c.k) (hg : g < c.m)
    (hlt : q * c.m + g < c.tbl.length)
    (h1 : (c.tbl.get ⟨q * c.m + g, hlt⟩).1 < c.k)
    (h2 : (c.tbl.get ⟨q * c.m + g, hlt⟩).2.1 < c.m) :
    ((toCode c).mkTM hk hm).δ ⟨q, hq⟩ ⟨g, hg⟩
      = (⟨(c.tbl.get ⟨q * c.m + g, hlt⟩).1, h1⟩,
         ⟨(c.tbl.get ⟨q * c.m + g, hlt⟩).2.1, h2⟩,
         MachineCode.dirOf (c.tbl.get ⟨q * c.m + g, hlt⟩).2.2) := by
  refine mkTM_delta_of_lookup hk hm ⟨q, hq⟩ ⟨g, hg⟩
    (rowRule c ⟨q * c.m + g, hlt⟩) (lookup_toCode c hm hlen hq hg hlt) h1 h2

/-! ## §3 解码再 `mkTM` = 原机器（正向闭环）

`tailOf s` 的表 = `tableList s`，`mkTM` 的 `δ` 按 `lookupRule` 查同一条表，而
`tableList_getElem` 给出第 `q*m+g` 项正是 `(δ q g)` 三段 ⇒ 两台机器逐字段相等。 -/

/-- 行主序取表（`get` 形式，直接给值）。 -/
theorem tableList_get_val (s : SpaceDecider) (q : Fin s.k) (g : Fin s.m) :
    (tableList s).get ⟨q.val * s.m + g.val, by
        rw [tableList_length]; exact idx_lt q.isLt g.isLt⟩ =
      ((s.M.δ q g).1.val, (s.M.δ q g).2.1.val, dirCode (s.M.δ q g).2.2) := by
  have hlt := idx_lt q.isLt g.isLt
  have h := tableList_getElem (s := s) q g hlt
  rw [List.getElem?_eq_getElem (l := tableList s) (by rw [tableList_length]; exact hlt)] at h
  exact Option.some.inj h

/-- 方向码往返：`dirOf (dirCode d) = d`。 -/
theorem dirOf_dirCode (d : Dir) : MachineCode.dirOf (dirCode d) = d := by
  cases d <;> rfl

/-- **解码再 `mkTM` = 原机器**。 -/
theorem mkTM_tailOf (s : SpaceDecider) (hk : 0 < s.k) (hm : 0 < s.m) :
    (toCode (tailOf s)).mkTM hk hm = s.M := by
  have hlen : (tailOf s).tbl.length = (tailOf s).k * (tailOf s).m := by
    simp only [tailOf, tableList_length]
  refine (TM.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    simp only [toCode, tailOf, Nat.mod_eq_of_lt s.M.start.isLt]
  · apply Fin.ext
    simp only [toCode, tailOf, Nat.mod_eq_of_lt s.M.accept.isLt]
  · apply Fin.ext
    simp only [toCode, tailOf, Nat.mod_eq_of_lt s.M.reject.isLt]
  · apply Fin.ext
    simp only [toCode, tailOf, Nat.mod_eq_of_lt s.M.blank.isLt]
  · funext b
    cases b
    · apply Fin.ext
      simp [toCode, tailOf, Nat.mod_eq_of_lt (s.M.inp false).isLt]
    · apply Fin.ext
      simp [toCode, tailOf, Nat.mod_eq_of_lt (s.M.inp true).isLt]
  · funext q g
    have hltm : q.val * (tailOf s).m + g.val < (tailOf s).tbl.length := by
      rw [hlen]; exact idx_lt q.isLt g.isLt
    have ht : (tailOf s).tbl.get ⟨q.val * (tailOf s).m + g.val, hltm⟩
        = ((s.M.δ q g).1.val, (s.M.δ q g).2.1.val, dirCode (s.M.δ q g).2.2) := by
      simpa only [tailOf] using tableList_get_val s q g
    have h1 : ((tailOf s).tbl.get ⟨q.val * (tailOf s).m + g.val, hltm⟩).1 < (tailOf s).k := by
      rw [ht]; exact (s.M.δ q g).1.isLt
    have h2 : ((tailOf s).tbl.get ⟨q.val * (tailOf s).m + g.val, hltm⟩).2.1 < (tailOf s).m := by
      rw [ht]; exact (s.M.δ q g).2.1.isLt
    change ((toCode (tailOf s)).mkTM hk hm).δ q g = s.M.δ q g
    rw [mkTM_delta (tailOf s) hk hm hlen q.isLt g.isLt hltm h1 h2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Fin.ext
      simp only [ht]
    · apply Fin.ext
      simp only [ht]
    · show MachineCode.dirOf ((tailOf s).tbl.get ⟨q.val * (tailOf s).m + g.val, hltm⟩).2.2
        = (s.M.δ q g).2.2
      rw [ht]
      exact dirOf_dirCode _

/-! ## §4 验证机 `certVerify`

解码查询得 `(z,S,尾)`，解码尾得 `TailCode c`，`toCode`+`mkTM` 造机器，再**核对**
`codeTail (重建的机器) = 尾`（取证「串确是某个 `codeQuery`」；比 `codeTail` 而非写
`encodeTail` 的逆，语义相同却省一整套证明——`codeTail` 可计算）。`decodeQuery_split`
保证三元组无损，故核对一过串就是 `codeQuery s z S`。 -/

/-- **内联应答机**：解码代码+输入+预算，重建机器，核验串形，跑机器看接受；非像串一律 `false`。 -/
def certVerify (w : List Bool) : Bool :=
  match decodeQuery w with
  | none => false
  | some (z, S, t) =>
      match decodeTail t with
      | none => false
      | some c =>
          if h : 0 < c.k ∧ 0 < c.m then
            if codeTail ⟨c.k, c.m, (toCode c).mkTM h.1 h.2, c.d⟩ = t then
              acceptsInSpace ((toCode c).mkTM h.1 h.2) z S
            else false
          else false

/-- 核对项在像上为真：重建机器的 `codeTail` 就是原尾。 -/
theorem codeTail_machine_self (s : SpaceDecider) (hk : 0 < s.k) (hm : 0 < s.m) :
    codeTail (⟨(tailOf s).k, (tailOf s).m, (toCode (tailOf s)).mkTM hk hm, (tailOf s).d⟩
      : SpaceDecider) = codeTail s := by
  have hmach : (toCode (tailOf s)).mkTM hk hm = s.M := mkTM_tailOf s hk hm
  have hSD : (⟨(tailOf s).k, (tailOf s).m, (toCode (tailOf s)).mkTM hk hm, (tailOf s).d⟩
      : SpaceDecider) = s :=
    (SpaceDecider.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, heq_of_eq hmach, rfl⟩
  rw [hSD]

/-- **`certVerify` 的规格**：与 `codeQuery` 的语义**精确一致**。 -/
theorem certVerify_spec (w : List Bool) :
    certVerify w = true ↔ ∃ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      w = codeQuery s z S ∧ acceptsInSpace s.M z S = true := by
  constructor
  · intro h
    unfold certVerify at h
    split at h
    · exact absurd h Bool.false_ne_true
    rename_i z S t hdec
    split at h
    · exact absurd h Bool.false_ne_true
    rename_i c hdecTail
    split at h
    · rename_i hkm
      split at h
      · rename_i htail
        refine ⟨⟨c.k, c.m, (toCode c).mkTM hkm.1 hkm.2, c.d⟩, z, S, ?_, h⟩
        rw [decodeQuery_split hdec]
        rw [show codeQuery (⟨c.k, c.m, (toCode c).mkTM hkm.1 hkm.2, c.d⟩ : SpaceDecider) z S
            = CodeBits.unary z.length ++ z ++ CodeBits.unary S ++ t from by
          rw [codeQuery, htail]]
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true
  · rintro ⟨s, z, S, rfl, hacc⟩
    have hq1 : 0 < s.k := Nat.lt_of_le_of_lt (Nat.zero_le _) s.M.start.isLt
    have hq2 : 0 < s.m := Nat.lt_of_le_of_lt (Nat.zero_le _) s.M.blank.isLt
    simp only [certVerify, decodeQuery_codeQuery s z S, decodeTail_codeTail s]
    split
    · rename_i hkm
      have hmach : (toCode (tailOf s)).mkTM hkm.1 hkm.2 = s.M := mkTM_tailOf s hkm.1 hkm.2
      split
      · rw [hmach]
        exact hacc
      · rename_i hne
        exact absurd (codeTail_machine_self s hkm.1 hkm.2) hne
    · rename_i hkm
      exact absurd (show 0 < (tailOf s).k ∧ 0 < (tailOf s).m from ⟨hq1, hq2⟩) hkm

/-! ## §5 代价：显式界，接 `certPeak`

`certPeak q K n = (b+1) + (u+1) + W + 8(W+1)²` 里两项：
`8(W+1)²` = 内联应答工作区，只要 `|codeQuery s z S| ≤ W`，**这一项真能直接塞进 `certPeak`**。

⚠️ **但第一项不能**（第四轮审计 `AUDIT4_最后五个文件.md` §名不副实 点名）：
`(S+1) + (k*(S+1)*(m+1)^S + 1)` 是把「空间 ≤ 入口 + 步数」的步数代成 `configCount`，
而 `configCount` 关于 `S` 是**指数**的（`S = 100` 时远超 `u+1`）。它**不是** `certPeak` 的 `(u+1)` 槽。
要拿到 `(u+1)` 级，还需要逐相空间上界（仓库现在没有，见 `PhaseSpace.lean` / `NOTES_L258`）。 -/

/-- 验证阶段的**运行级**空间：跑 `configCount k m S` 步，带子 ≤ 入口 + 步数（显式）。 -/
theorem certVerify_run_cost (s : SpaceDecider) (S : ℕ) (cfg : SimCfg)
    (hk : 0 < s.k) (hm : 0 < s.m) (hcfg : SimCfg.cellsUsed cfg ≤ S + 1) :
    SimCfg.cellsUsed ((toCode (tailOf s)).run (configCount s.k s.m S) cfg)
      ≤ (S + 1) + (s.k * (S + 1) * (s.m + 1) ^ S + 1) := by
  refine MachineCode.simCells_bound_of_configCount (c := toCode (tailOf s)) S
    (configCount s.k s.m S) cfg hcfg ?_
  show configCount s.k s.m S
      ≤ (toCode (tailOf s)).k * (S + 1) * ((toCode (tailOf s)).m + 1) ^ S + 1
  rfl

/-- **`certVerify` 的代价账（两项显式）**：验证机带子 `≤ (S+1) + configCount`，
内联应答工作区 `≤ 8(W+1)²`（`|codeQuery s z S| ≤ W`）。 -/
theorem certVerify_cost (s : SpaceDecider) (z : List Bool) (S W : ℕ)
    (hW : (codeQuery s z S).length ≤ W) (cfg : SimCfg)
    (hk : 0 < s.k) (hm : 0 < s.m) (hcfg : SimCfg.cellsUsed cfg ≤ S + 1) :
    SimCfg.cellsUsed ((toCode (tailOf s)).run (configCount s.k s.m S) cfg)
        ≤ (S + 1) + (s.k * (S + 1) * (s.m + 1) ^ S + 1)
      ∧ simCells s.k s.m S ≤ 8 * (W + 1) ^ 2 :=
  ⟨certVerify_run_cost s S cfg hk hm hcfg, codeQuery_answer_cells_le_of_le hW⟩

/-! ## 判据：公理不越界 -/

#print axioms decodeTail_codeTail
#print axioms lookup_toCode
#print axioms mkTM_tailOf
#print axioms codeTail_machine_self
#print axioms certVerify_spec
#print axioms certVerify_run_cost
#print axioms certVerify_cost

end CertVerifyTM
end PvsNP
