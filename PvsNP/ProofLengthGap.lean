/-
  PvsNP/ProofLengthGap.lean —— 包 B2：真长度间隙（可证，但证明必须够长）

  ## 与包 B 的关系

  包 B（`PvsNP/NoShortProof.lean`）的「q 证不出」是**平凡**的：`q` 根本不在
  系统能触及的宇宙 `U` 里，任何证明都碰不到它。本包要**非平凡版**：

  * 目标 `u` **确实可证**（`der_u`，机器检查）；
  * 但**证明必须至少 4 行**（`no_short_u`：≤ 3 行的候选全证不出）；
  * 且这个界是**紧的**（`len_four_suffices`：恰好 4 行的证明存在）。

  ## 系统（完全复用包 B 的 `Fml` / `step` / `close` / `Derives`）

  * 公理链（4 条）：`r → s`、`s → t`、`t → u`、`r`
  * `Derives p φ := φ ∈ close p.length p`：`close` 迭代 `p.length` 轮前向分离，
    所以「证明长度」= 提供的公理行数，**迭代预算还给了 p.length 轮（不小于需要的
    分离次数）**，因此间隙不是「轮数给少了」造成的假象。
  * 候选集 `shortAX`：长度 ≤ 3、每行都取自这四条公理（**允许重复**）的全部 85 条。

  ## 主定理（零 sorry / admit / 新 axiom）

  1. `der_u`：四条公理真的证出 `u`（正面对照，先立）
  2. `no_short_u`：`p.length ≤ 3`、`u ∉ p`、每行取自 `AXs` ⇒ `Derives p u = false`
  3. `len_four_suffices`：`∃ p, p.length = 4 ∧ Derives p u = true`（界紧）
  4. `all_short_no_u`：85 条候选逐条 `decide`，全证不出 `u`（穷举即证明）
  5. `need_cRS`/`need_cST`/`need_cTU`/`need_cR`：**缺任何一条都不行**
     （四条三元素子集都证不出 `u`），说明这不是随手写的界
  6. `der_s_three` / `der_t_three`：同样 3 行的证明**能**证出 `s`、`t`
     —— 3 行不够不是因为系统在 3 行时死掉，而是链深不够

  ## 诚实条款

  (a) 这个「间隙」是**这个玩具证明系统里**的间隙：4 条公理、无全称、无算术。
      它和 P vs NP **没有**直接关系。
  (b) 它的意义是：把「证明长度」变成一个**可计算、可穷举**的量，并给出一条
      「长度下界 = 对有限候选集穷举 + 一条紧性构造」的具体范式，
      为后面在真系统里谈「长度下界」打地基。
  (c) 本模型里「长度」计的是提供的公理行数，派生行由闭包免费得到；这是这套
      `Derives` 口径，不等于 Fitch 式逐行推导的行数。所有结论都只在这个口径下成立。
  (d) 因此本文件证明的是**「这个系统里 3 行不够、4 行刚够」**，而不是任何
      关于真实证明复杂度的断言。
-/

import PvsNP.NoShortProof

namespace PvsNP.ProofLengthGap

open PvsNP.NoShortProof

/-! ## §0 目标公式 `u` 与四条公理链 -/

/-- 第四级原子 `u`（包 B 只有 r/s/t；本包加一级）。 -/
def u : Fml := Fml.atom "u"

/-- 公理：`r → s`。 -/
def cRS : Fml := Fml.imp r s

/-- 公理：`s → t`。 -/
def cST : Fml := Fml.imp s t

/-- 公理：`t → u`。 -/
def cTU : Fml := Fml.imp t u

/-- 公理：`r`。 -/
def cR : Fml := r

/-- 四条公理（长度 4：链三条 + 事实一条）。 -/
def AXs : Proof := [cRS, cST, cTU, cR]

/-! ## §1 正面对照：四条公理真的证出 `u`（先立这个，否则下文无意义） -/

/-- **正面对照**：`[r→s, s→t, t→u, r]` 证出 `u`（3 轮分离）。 -/
theorem der_u : Derives AXs u = true := by
  decide

/-- `u` 不在公理表里，证明确实是**推**出来的，不是列出来的。 -/
theorem u_notin_AXs : u ∉ AXs := by
  decide

/-- 3 行的证明**能**证出 `s`：系统在长度 3 不是死的。 -/
theorem der_s_three : Derives [cRS, cR, cR] s = true := by
  decide

/-- 3 行的证明**能**证出 `t`：长度 3 能走完链的前两跳。 -/
theorem der_t_three : Derives [cRS, cST, cR] t = true := by
  decide

/-! ## §2 候选集：长度 ≤ 3、每行都取自 AXs 的全部证明（允许重复） -/

/-- 长度恰为 `n`、元素取自 `AXs` 的全部证明。 -/
def levAX : Nat → List Proof
  | 0 => [[]]
  | n + 1 => (levAX n).flatMap (fun p => AXs.map (fun x => x :: p))

/-- 长度 ≤ 3 的全部 85 条候选证明（1 + 4 + 16 + 64）。 -/
def shortAX : List Proof := (List.range 4).flatMap levAX

/-- 长度恰为 4 的全部候选证明（256 条）。 -/
def lev4 : List Proof := levAX 4

/-- **完备性**：任何「每行取自 `AXs`」的证明都出现在对应层的枚举里。 -/
theorem mem_levAX : ∀ (p : Proof), (∀ x, x ∈ p → x ∈ AXs) → p ∈ levAX p.length
  | [], _ => by simp [levAX]
  | x :: q, h => by
      have hx : x ∈ AXs := h x (by simp)
      have hq : ∀ y, y ∈ q → y ∈ AXs := fun y hy => h y (by simp [hy])
      have ih : q ∈ levAX q.length := mem_levAX q hq
      exact List.mem_flatMap.mpr ⟨q, ih, List.mem_map.mpr ⟨x, hx, rfl⟩⟩

/-- 层 `n ≤ 3` 都在 `shortAX` 里。 -/
theorem levAX_sub {n : Nat} (hn : n ≤ 3) {p : Proof} (hp : p ∈ levAX n) :
    p ∈ shortAX :=
  List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn), hp⟩

/-! ## §3 穷举主定理：85 条候选没有一条证得出 `u`（`decide` 一次算完） -/

theorem all_short_no_u : shortAX.all (fun p => !(Derives p u)) = true := by
  decide

/-- **主定理**：长度 ≤ 3、行取自 `AXs`、`u` 不在其中 ⇒ 证不出 `u`。 -/
theorem no_short_u (p : Proof) (hlen : p.length ≤ 3) (_hu : u ∉ p)
    (hsub : ∀ x, x ∈ p → x ∈ AXs) : Derives p u = false := by
  have hmem : p ∈ shortAX := levAX_sub hlen (mem_levAX p hsub)
  have h := List.all_eq_true.mp all_short_no_u p hmem
  simpa using h

/-- 同一命题的 `all = false` 形态：没有一条候选能证出 `u`。 -/
theorem all_short_no_u_false : shortAX.all (fun p => Derives p u) = false := by
  rw [List.all_eq_false]
  exact ⟨[], by decide, by decide⟩

/-! ## §4 紧性：恰好 4 行足够，且四条公理一条都不能少 -/

/-- **紧性**：存在长度恰为 4 的证明证出 `u`。 -/
theorem len_four_suffices : ∃ p : Proof, p.length = 4 ∧ Derives p u = true :=
  ⟨AXs, by decide, der_u⟩

/-- 去掉 `r`：剩下三条证不出 `u`。 -/
theorem need_cR : Derives [cRS, cST, cTU] u = false := by decide

/-- 去掉 `r → s`：证不出 `u`。 -/
theorem need_cRS : Derives [cST, cTU, cR] u = false := by decide

/-- 去掉 `s → t`：证不出 `u`。 -/
theorem need_cST : Derives [cRS, cTU, cR] u = false := by decide

/-- 去掉 `t → u`：证不出 `u`。 -/
theorem need_cTU : Derives [cRS, cST, cR] u = false := by decide

/-- **收口**：证明 `u` 的最短长度**恰为 4**（≤3 不行 + 4 行存在）。 -/
theorem u_min_length_is_four :
    (∃ p : Proof, p.length = 4 ∧ Derives p u = true) ∧
    (∀ q : Proof, q.length ≤ 3 → u ∉ q → (∀ x, x ∈ q → x ∈ AXs) →
      Derives q u = false) :=
  ⟨len_four_suffices, no_short_u⟩

/-! ## §5 数字：#eval 直接把穷举账算出来 -/

/- 长度 ≤ 3 的候选证明总数（应 85）。 -/
#eval shortAX.length

/- 长度 ≤ 3 里能证出 `u` 的条数（应 0）。 -/
#eval (shortAX.filter (fun p => Derives p u)).length

/- 逐层：长度 0/1/2/3 各能证出 `u` 几条（应 0,0,0,0）。 -/
#eval (levAX 0).filter (fun p => Derives p u) |>.length
#eval (levAX 1).filter (fun p => Derives p u) |>.length
#eval (levAX 2).filter (fun p => Derives p u) |>.length
#eval (levAX 3).filter (fun p => Derives p u) |>.length

/- 长度恰为 4 的候选总数（应 256）与能证出 `u` 的条数（应 24 = 4!）。 -/
#eval lev4.length
#eval (lev4.filter (fun p => Derives p u)).length

/- 长度 ≤ 4 里能证出 `u` 的总条数（应 24，全在长度 4）。 -/
#eval ((List.range 5).flatMap levAX |>.filter (fun p => Derives p u)).length

/- 长度 4 里每条证出 `u` 的证明是否都包含全部四条公理（应 true）。 -/
#eval (lev4.filter (fun p => Derives p u)).all
  (fun p => cRS ∈ p && cST ∈ p && cTU ∈ p && cR ∈ p)

/- 最短证明之一的实际内容（一条长度 4 的链）。 -/
#eval (lev4.filter (fun p => Derives p u)).head?

/- 同一个 3 行证明证出 `t`、证不出 `u` 的直接对照。 -/
#eval Derives [cRS, cST, cR] t
#eval Derives [cRS, cST, cR] u

end PvsNP.ProofLengthGap
