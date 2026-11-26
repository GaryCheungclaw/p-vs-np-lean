import PvsNP.CodeCodec
import PvsNP.TqbfRoute
import PvsNP.Chain6

/-!
# `codeOracle` 路线：`PSPACE ⊆ P^A` 的打印机器

`NOTES_TQBF.md` §4 的推荐：走仓库已有的 `codeOracle`（查询自带**机器代码 + 输入 + 一元空间预算**），
而不是 TQBF。本文件把这批活干完，**不改 `Collapse.lean`**。

## 为什么另起一个查询格式

`CodeCodec.codeBits s z S` 的字段顺序是

    codeBits s z S = unary S ++ unary |z| ++ z ++ <常数尾>

**预算在最前**。可预算是用带子上的一元块造出来的（`padChainTM`），而那块 pad 是拿输入 `x`
的 `1^{|x|}` 造出来的、造的过程会把带子左侧吃干净 —— 所以「预算先发」这条路在机器层走不通
（`TableQuery2.lean` 已经为 `tableQuery` 踩过同一个坑，v1 → v2 就是同一个改法）。

于是本文件用**同一份代码、同一个常数尾**，只把字段顺序改成「长度前缀 + x + 预算 + 代码尾」：

    codeQuery s z S = unary |z| ++ z ++ unary S ++ codeTail s
    codeTail s      = unary k ++ unary m ++ unary d ++ unary start ++ unary accept
                      ++ unary reject ++ unary blank ++ unary inp false ++ unary inp true
                      ++ encNats (tableFlat s)

`codeQuery` 与 `codeBits` 的**内容一模一样**（`codeBits_eq`：`codeBits s z S` 就是
`unary S ++ unary |z| ++ z ++ codeTail s`），只是三段可变字段的次序换了。注入性直接由
`codeBits_inj` 掉下来（`codeQuery_inj`）。

## 交付

1. `codeTail` / `codeBits_eq` / `codeQuery` / `codeQuery_inj`（编码层）
2. `codeOracle2` + **点值等式** `codeOracle2_codeQuery`
3. **接缝**：`codeQuery_budget_lt_length`（预算字段 < 查询长度）
4. `CodeOracleObligations` + **装配**：两条义务 ⇒ BGS 坍缩（对任意 `A` 的装配定理
   `bgs_collapse_of_pspace_and_slice` 直接套）

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

/-! ## 1. 编码层：同一份代码，只换字段顺序 -/

/-- 常数尾：机器代码里**与输入、预算无关**的那部分（`k m d` + 六个固定字段 + 转移表）。 -/
def codeTail (s : SpaceDecider) : List Bool :=
  CodeBits.unary s.k ++ CodeBits.unary s.m ++ CodeBits.unary s.d
    ++ CodeBits.unary s.M.start.val ++ CodeBits.unary s.M.accept.val
    ++ CodeBits.unary s.M.reject.val
    ++ CodeBits.unary s.M.blank.val ++ CodeBits.unary (s.M.inp false).val
    ++ CodeBits.unary (s.M.inp true).val
    ++ CodeBits.encNats (tableFlat s)

/-- **同一份代码**：`codeBits` 就是「预算、长度、输入、常数尾」四段的拼接。 -/
theorem codeBits_eq (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    codeBits s z S = CodeBits.unary S ++ CodeBits.unary z.length ++ z ++ codeTail s := by
  -- 只差括号（`++` 的结合性），内容逐字相同
  simp only [codeBits, codeTail, List.append_assoc]

/-- 查询串（v2 顺序）：长度前缀 + 输入 + 一元预算 + **机器代码尾**。 -/
def codeQuery (s : SpaceDecider) (z : List Bool) (S : ℕ) : List Bool :=
  CodeBits.unary z.length ++ z ++ CodeBits.unary S ++ codeTail s

theorem codeQuery_length (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    (codeQuery s z S).length =
      (z.length + 1) + z.length + (S + 1) + (codeTail s).length := by
  simp only [codeQuery, CodeBits.unary_length, List.length_append]

/-- **接缝（本批第 2 件）**：预算字段**总小于**查询长度。

这是 `upspaceOracle` 缺的那条（那边 `d_i` 无界，`OracleAsk.query_space_unbounded`），
也是「`codeOracle` 不撑爆多项式」的原因：回答一个查询只需 `poly(|查询|)` 空间，
而预算被查询长度卡死。原始格式的同一条在 `TqbfRoute.codeBits_budget_lt_length`。 -/
theorem codeQuery_budget_lt_length (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    S < (codeQuery s z S).length := by
  rw [codeQuery_length]
  omega

/-- **注入性**：同一串不会被解成两台不同的机器（也不需要「猜编号」）。 -/
theorem codeQuery_inj {s s' : SpaceDecider} {z z' : List Bool} {S S' : ℕ}
    (h : codeQuery s z S = codeQuery s' z' S') : s = s' ∧ z = z' ∧ S = S' := by
  have h' : CodeBits.unary z.length ++ (z ++ (CodeBits.unary S ++ codeTail s))
      = CodeBits.unary z'.length ++ (z' ++ (CodeBits.unary S' ++ codeTail s')) := by
    simpa only [codeQuery, List.append_assoc] using h
  obtain ⟨hlen, hrest⟩ := CodeBits.unary_inj_cons h'
  obtain ⟨hz, hrest2⟩ := peel_list hlen hrest
  obtain ⟨hS, htail⟩ := CodeBits.unary_inj_cons hrest2
  -- 常数尾相同 ⇒ 机器相同：把 `codeBits` 的注入性用在 `z = []`、`S = 0` 上
  have hbits : codeBits s [] 0 = codeBits s' [] 0 := by
    rw [codeBits_eq, codeBits_eq]
    simp only [List.length_nil, List.append_nil]
    rw [htail]
  obtain ⟨hss, -, -⟩ := codeBits_inj hbits
  exact ⟨hss, hz, hS⟩

/-- **`codeOracle`（v2 顺序）**：串里自带代码 + 输入 + 一元预算。 -/
noncomputable def codeOracle2 (w : List Bool) : Bool :=
  @decide (∃ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      w = codeQuery s z S ∧ acceptsInSpace s.M z S = true) (Classical.propDecidable _)

theorem codeOracle2_iff (w : List Bool) :
    codeOracle2 w = true ↔ ∃ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      w = codeQuery s z S ∧ acceptsInSpace s.M z S = true := by
  classical
  exact decide_eq_true_iff

/-- **点值等式**：在编码串上，oracle 就等于「那台机器在那个预算下接受」。 -/
theorem codeOracle2_codeQuery (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    codeOracle2 (codeQuery s z S) = true ↔ acceptsInSpace s.M z S = true := by
  constructor
  · intro h
    obtain ⟨s', z', S', heq, hacc⟩ := codeOracle2_iff _ |>.1 h
    obtain ⟨rfl, rfl, rfl⟩ := codeQuery_inj heq
    exact hacc
  · intro h
    exact codeOracle2_iff _ |>.2 ⟨s, z, S, rfl, h⟩

/-! ## 2. 义务与装配（本批第 3 件） -/

/-- `109` 在这条路上的**剩余全部内容**：两条 `Prop`。 -/
def CodeOracleObligations : Prop :=
  PSPACE ⊆ OracleP codeOracle2 ∧ SliceGapFor codeOracle2

/-- **装配**：两条义务 ⇒ BGS 坍缩。用上一轮已证的 `bgs_collapse_of_pspace_and_slice`
（对**任意** `A`），这里只是把 `A = codeOracle2` 接上去 —— 零新机器。 -/
theorem codeOracle_route_of_obligations (h : CodeOracleObligations) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  bgs_collapse_of_pspace_and_slice codeOracle2 h.1 h.2

/-- 分工更细的版本：只差**切片义务**时也能说清「还缺什么」。 -/
theorem codeOracle_route_of_slice (hPS : PSPACE ⊆ OracleP codeOracle2)
    (hSlice : SliceGapFor codeOracle2) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  codeOracle_route_of_obligations ⟨hPS, hSlice⟩

end PvsNP

#print axioms PvsNP.codeQuery_budget_lt_length
#print axioms PvsNP.codeQuery_inj
#print axioms PvsNP.codeOracle2_codeQuery
#print axioms PvsNP.codeOracle_route_of_obligations
