/-
# E14 · `2W` 处的索引对齐（整趟最后一条几何）

`Whole2Run.lean` 的 `whole2_run` 留了两条接缝前提：

* `hsplit : hdrRight W v h t = Lg ++ b :: R`，`hLg : Lg.length = 2 * W`
* `hrest : reemitStr W mb ++ (b :: R) = brInRight W mb kb a A J y R6s`

本文件把这两条算清楚：

1. **`hsplit` 是编码结构的推论**（`hdrRight_split_twoW`，正面结论，无需任何假设）。
2. **`2W` 落在第二格的 tail 中间**：`drop (2W) (hdrRight)` = 第二格（`t` 的第二个元素）的
   `tail ++ 其余格子`（`hdrRight_drop_twoW`）。所以 `2W` 跟 `brInRight` 要的「整格开头」
   差**正好一个符号**（`hdrRight` 头段长 `W-1`，总偏移 ≡ `-1 (mod W)`）。
3. 于是 `hrest` **不是**编码的推论，是**数据条件**（垫片算术，跟 `hJ` 同性质）：
   给出证死 —— `t` 的第二个格子值是 `0` 且非头格时，`2W` 之后那一侧的头符号是 `z`，
   而桥入口那一侧永远是 `o`，`hrest` 必假（`hrest_false_q0`）。
4. **改入口（口径说明，不是回避）**：`relayR` 对前 `2W` 个符号是**无条件覆写**
   （`fillW` 逐格写），所以整趟行为只依赖 `(b, R)` 与 `|Lg|`，跟 `Lg` 的内容无关
   （`relayR_entry_irrel` 逐字证明两者跑出同一个格局）。因此把「右文已按 `2W` 切开」
   作为入口形状是**等价**的口径，而不是漏掉一步。
5. `whole2_run_data`：把 `hsplit` **消去**，剩下的唯一条前提是**在具体对齐下的** `hrest`。

判据：零 sorry、零 admit；公理只 `propext` / `Quot.sound` / `Classical.choice`。
没改任何已存在的 `.lean`。
-/
import PvsNP.Whole2Run

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 20000
set_option linter.unusedVariables false

namespace PvsNP
namespace Whole2

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.BridgeFull (encCellW_tail_cons encHeadW_tail_cons brInRight tSeg drop_app_append_self)
open PvsNP.SixWrite (reemitStr reemitStr_length)
open PvsNP.StepBridge (encCellW_tail_length)

/-! ## 1. 格子长度小引理 -/

/-- `if` 形式的格子长 = `W`。 -/
theorem cellW_len (W v : ℕ) (b : Bool) (hv : v + 2 ≤ W) :
    (if b then encHeadW W v else encCellW W v).length = W := by
  cases b with
  | false => simpa using Lookup.CfgCodec.encCellW_length W v hv
  | true => simpa using Lookup.CfgCodec.encHeadW_length W v hv

/-- `if` 形式的格子 tail 长 = `W - 1`。 -/
theorem cellW_tail_len (W v : ℕ) (b : Bool) (hv : v + 2 ≤ W) :
    (if b then (encHeadW W v).tail else (encCellW W v).tail).length + 1 = W := by
  have hb : (if b then encHeadW W v else encCellW W v).length = W := cellW_len W v b hv
  have hc : (if b then (encHeadW W v).tail else (encCellW W v).tail)
      = (if b then encHeadW W v else encCellW W v).tail := by
    cases b <;> simp
  rw [hc]
  cases hcell : (if b then encHeadW W v else encCellW W v) with
  | nil => rw [hcell] at hb; simp at hb; omega
  | cons c cs => rw [hcell] at hb; simp at hb ⊢; omega

/-- `hdrRight` 的头段（被 `readHdr` 吃掉一格首符后的残段）长 `W - 1`。 -/
theorem hdrLeft_tail_length (W v : ℕ) (h : Bool) (hv : v + 2 ≤ W) :
    (if h then (encHeadW W v).tail else (encCellW W v).tail).length = W - 1 := by
  have h1 := cellW_tail_len W v h hv
  omega

/-- `if` 形式的格子总是 `o :: tail`。 -/
theorem cellW_cons (W v : ℕ) (b : Bool) :
    (if b then encHeadW W v else encCellW W v)
      = o :: (if b then (encHeadW W v).tail else (encCellW W v).tail) := by
  cases b with
  | false => simpa using encCellW_tail_cons W v
  | true => simpa using encHeadW_tail_cons W v

/-- `encCellsW` 开头两格展开。 -/
theorem encCellsW_two (W : ℕ) (p q : ℕ × Bool) (t2 : List (ℕ × Bool)) :
    encCellsW W (p :: q :: t2)
      = (if p.2 then encHeadW W p.1 else encCellW W p.1)
        ++ ((if q.2 then encHeadW W q.1 else encCellW W q.1) ++ encCellsW W t2) := by
  obtain ⟨pv, pb⟩ := p
  obtain ⟨qv, qb⟩ := q
  cases pb <;> cases qb <;> rfl

/-! ## 2. `2W` 处到底落在哪儿 -/

/-- **`2W` 对齐**：`drop (2*W) (hdrRight …)` = **第二格（`q`）的 tail** ++ 其余格子区。

算术：`hdrRight = (W-1) + W·|t|`，`2W = (W-1) + W + 1`，所以 `2W` 处比「第二格开头」
多一个符号 —— 落在第二格 tail 的第一个符号上。 -/
theorem hdrRight_drop_twoW (W v : ℕ) (h : Bool) (p q : ℕ × Bool) (t2 : List (ℕ × Bool))
    (hv : v + 2 ≤ W) (hp : p.1 + 2 ≤ W) (hq : q.1 + 2 ≤ W) (hW : 2 ≤ W) :
    (hdrRight W v h (p :: q :: t2)).drop (2 * W)
      = (if q.2 then (encHeadW W q.1).tail else (encCellW W q.1).tail) ++ encCellsW W t2 := by
  have hH : (if h then (encHeadW W v).tail else (encCellW W v).tail).length = W - 1 :=
    hdrLeft_tail_length W v h hv
  have hP : (if p.2 then encHeadW W p.1 else encCellW W p.1).length = W :=
    cellW_len W p.1 p.2 hp
  have hdec : hdrRight W v h (p :: q :: t2)
      = (if h then (encHeadW W v).tail else (encCellW W v).tail)
        ++ ((if p.2 then encHeadW W p.1 else encCellW W p.1)
            ++ ((if q.2 then encHeadW W q.1 else encCellW W q.1) ++ encCellsW W t2)) := by
    simp only [hdrRight, encCellsW_two W p q t2]
  have hQ := cellW_cons W q.1 q.2
  rw [hdec, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hH,
    show 2 * W - (W - 1) = W + 1 from by omega,
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hP,
    show W + 1 - W = 1 from by omega, hQ, List.cons_append]
  rfl

/-- **`hsplit`（E13 那一条）是编码的推论**：`hdrRight` 在 `2W` 处切开，
`Lg` 长 `2W`，剩下的 `b :: R` 恰好是「第二格 tail ++ 其余」。 -/
theorem hdrRight_split_twoW (W v : ℕ) (h : Bool) (p q : ℕ × Bool) (t2 : List (ℕ × Bool))
    (hv : v + 2 ≤ W) (hp : p.1 + 2 ≤ W) (hq : q.1 + 2 ≤ W) (hW : 2 ≤ W) :
    ∃ (Lg : List ΓL) (b : ΓL) (R : List ΓL),
      hdrRight W v h (p :: q :: t2) = Lg ++ b :: R ∧ Lg.length = 2 * W ∧
      b :: R = (if q.2 then (encHeadW W q.1).tail else (encCellW W q.1).tail)
        ++ encCellsW W t2 := by
  have hH : (if h then (encHeadW W v).tail else (encCellW W v).tail).length = W - 1 :=
    hdrLeft_tail_length W v h hv
  have hP : (if p.2 then encHeadW W p.1 else encCellW W p.1).length = W :=
    cellW_len W p.1 p.2 hp
  have hq2 : 1 ≤ (if q.2 then (encHeadW W q.1).tail else (encCellW W q.1).tail).length := by
    have := cellW_tail_len W q.1 q.2 hq
    omega
  -- 第二格 tail 非空 ⇒ `tailQ ++ encCellsW W t2 = b :: R`
  obtain ⟨b, R, hbR⟩ :
      ∃ b R, (if q.2 then (encHeadW W q.1).tail else (encCellW W q.1).tail)
        ++ encCellsW W t2 = b :: R := by
    generalize hT : (if q.2 then (encHeadW W q.1).tail else (encCellW W q.1).tail) = T at hq2 ⊢
    cases T with
    | nil => simp at hq2
    | cons c cs => exact ⟨c, cs ++ encCellsW W t2, rfl⟩
  refine ⟨(if h then (encHeadW W v).tail else (encCellW W v).tail)
      ++ ((if p.2 then encHeadW W p.1 else encCellW W p.1) ++ [o]), b, R, ?_, ?_, hbR.symm⟩
  · -- 拼起来
    rw [hdrRight, encCellsW_two W p q t2, cellW_cons W q.1 q.2, List.cons_append, hbR,
      ← List.singleton_append]
    simp only [List.append_assoc]
  · rw [List.length_append, List.length_append, List.length_cons, List.length_nil, hH, hP]
    omega

/-! ## 3. `W = 4` 对账（`decide`） -/

/-- 手算：`hdrRight 4 1 false [(2,false),(0,false)] = o z w | o o o z | o z w w`。 -/
example : hdrRight 4 1 false [(2, false), (0, false)] = [o, z, w, o, o, o, z, o, z, w, w] := by
  decide

/-- `take 8` = 头段 3 + 第二格前 4 + 第三格首符 1（`2W` 恰好切在这一格的第二个符号前）。 -/
example : (hdrRight 4 1 false [(2, false), (0, false)]).take 8
    = [o, z, w, o, o, o, z, o] := by
  decide

/-- `drop 8` = 第三格 tail `z w w`（**头是 `z`，不是整格开头的 `o`**）。 -/
example : (hdrRight 4 1 false [(2, false), (0, false)]).drop 8 = [z, w, w] := by
  decide

/-- 跟 `hdrRight_drop_twoW` 对上：`W = 4`、`q = (0,false)` 时 `drop 8 = (encCellW 4 0).tail`。 -/
example : (hdrRight 4 1 false [(2, false), (0, false)]).drop 8 = (encCellW 4 0).tail := by
  decide

/-! ## 4. 证死：`hrest` 不是编码的推论 -/

/-- 值 `0` 的普通格：`o z w^(W-2)`，tail 从 `z` 起。 -/
theorem encCellW_zero_tail (W : ℕ) :
    (encCellW W 0).tail = z :: List.replicate (W - 2) w := by
  simp [encCellW, List.replicate_succ]

/-- 桥入口那一侧（`2W` 之后）的头符号永远是 `o`（每格首符都是 `o`）。 -/
theorem encCellsW_cell_headD (W : ℕ) (A : List (ℕ × Bool)) (a : ℕ) (r : List ΓL) :
    (encCellsW W A ++ (encCellW W a ++ r)).headD s = o := by
  cases A with
  | nil =>
    rw [show encCellsW W ([] : List (ℕ × Bool)) = [] from rfl, List.nil_append,
      encCellW_tail_cons W a, List.cons_append]
    rfl
  | cons pp A' =>
    obtain ⟨pv, pb⟩ := pp
    cases pb with
    | false =>
      rw [show encCellsW W ((pv, false) :: A') = encCellW W pv ++ encCellsW W A' from rfl,
        List.append_assoc, encCellW_tail_cons W pv, List.cons_append]
      rfl
    | true =>
      rw [show encCellsW W ((pv, true) :: A') = encHeadW W pv ++ encCellsW W A' from rfl,
        List.append_assoc, encHeadW_tail_cons W pv, List.cons_append]
      rfl

/-- `brInRight` 拆成 `reemitStr ++ 格子区 ++ …`（前 `2W` 个符号就是 `reemitStr`）。 -/
theorem brInRight_eq (W mb kb a : ℕ) (A : List (ℕ × Bool)) (J : List ΓL) (y : ΓL)
    (R6s : List ΓL) :
    brInRight W mb kb a A J y R6s
      = reemitStr W mb ++ (encCellsW W A ++ (encCellW W a ++
          (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s)))))) := by
  simp only [brInRight, reemitStr, List.append_assoc, List.cons_append, List.nil_append]

/-- **证死**：`t` 的第二个格子是 `(0,false)` 时，`2W` 之后数据侧的符号是 `z`、
桥入口侧是 `o`，所以 E13 的 `hrest` 在这类数据上**必假**。
它不是编码结构的推论，是布局的垫片条件（与 `hJ` 同性质）。 -/
theorem hrest_false_q0 (W mb kb a : ℕ) (hmb : mb + 2 ≤ W) (A : List (ℕ × Bool))
    (J : List ΓL) (y : ΓL) (R6s : List ΓL) (t2 : List (ℕ × Bool)) :
    reemitStr W mb ++ ((encCellW W 0).tail ++ encCellsW W t2)
      ≠ brInRight W mb kb a A J y R6s := by
  intro hcon
  rw [brInRight_eq] at hcon
  have hdw : (reemitStr W mb ++ ((encCellW W 0).tail ++ encCellsW W t2)).drop (2 * W)
      = z :: (List.replicate (W - 2) w ++ encCellsW W t2) := by
    rw [← reemitStr_length W mb hmb, drop_app_append_self, encCellW_zero_tail,
      List.cons_append]
  have hdw' : (reemitStr W mb ++ (encCellsW W A ++ (encCellW W a ++
      (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))))).drop (2 * W)
      = encCellsW W A ++ (encCellW W a ++
          (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))) := by
    rw [← reemitStr_length W mb hmb, drop_app_append_self]
  have h1 : ((encCellW W 0).tail ++ encCellsW W t2).headD s = z := by
    rw [encCellW_zero_tail, List.cons_append]; rfl
  have h2 : (encCellsW W A ++ (encCellW W a ++
      (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s)))))).headD s = o :=
    encCellsW_cell_headD W A a _
  have := congrArg (fun l : List ΓL => l.drop (2 * W)) hcon
  rw [hdw, hdw'] at this
  have hh := congrArg (fun l : List ΓL => l.headD s) this
  have hz : (z :: (List.replicate (W - 2) w ++ encCellsW W t2)).headD s = z := rfl
  rw [hz, h2] at hh
  exact absurd hh (by decide)

/-! ## 5. 入口口径：整趟只依赖 `(b, R)` 与 `|Lg|` -/

/-- **前 `2W` 个符号的内容无关**：`relayR` 无条件覆写这一段，所以两个长度同为 `2W`
的入口跑出**同一个**格局。（这就是「把 `hsplit` 提进入口」是等价口径的理由。） -/
theorem relayR_entry_irrel (W mb : ℕ) (hmb : mb + 2 ≤ W) (Lg Lg' : List ΓL)
    (h1 : Lg.length = 2 * W) (h2 : Lg'.length = 2 * W) (X : List ΓL) (b : ΓL) (R : List ΓL) :
    (relayR W mb).run (4 * W + 3) ⟨Sum.inl (0 : Fin (2 * W + 1 + 2)), X, o, Lg ++ b :: R⟩
      = (relayR W mb).run (4 * W + 3) ⟨Sum.inl (0 : Fin (2 * W + 1 + 2)), X, o, Lg' ++ b :: R⟩ := by
  rw [relayR_run W mb hmb Lg h1 X b R, relayR_run W mb hmb Lg' h2 X b R]

/-! ## 6. `whole2_run` 的具体数据版：`hsplit` 消去 -/

/-- **整趟（具体数据入口）**：`t = p :: q :: t2` 时，
`hsplit` 由 `hdrRight_split_twoW` 自动给出（无需前提），只剩**在具体对齐下**的 `hrest`。
（`b :: R` 的内容被算出来 = 第二格 tail ++ 其余格子区。） -/
theorem whole2_run_data (W mb mn kb kn nA a q v : ℕ) (h : Bool)
    (p qc : ℕ × Bool) (t2 : List (ℕ × Bool)) (L : List ΓL)
    (hq : q + 2 ≤ W) (hW : 1 ≤ W) (hW2 : 2 ≤ W) (hmb : mb + 2 ≤ W)
    (hmb3 : mb + 3 ≤ W) (hmn : mn + 2 ≤ W) (hkb : kb + 2 ≤ W) (hkn : kn + 2 ≤ W)
    (ha : a + 2 ≤ W) (A : List (ℕ × Bool)) (hA : ∀ x ∈ A, x.1 + 2 ≤ W)
    (hAn : A.length = nA) (J : List ΓL) (y : ΓL) (R6s : List ΓL)
    (hJ : J.length + kb = W + kn) (hv : v + 2 ≤ W) (hp : p.1 + 2 ≤ W) (hqc : qc.1 + 2 ≤ W)
    (hrest : reemitStr W mb ++ ((if qc.2 then (encHeadW W qc.1).tail
        else (encCellW W qc.1).tail) ++ encCellsW W t2) = brInRight W mb kb a A J y R6s) :
    (whole2 W mb mn kb kn nA a).run (whole2Steps W mb nA kn)
        ⟨Sum.inl (0 : Fin 3), s :: L, o,
          (encCellW W q).tail ++ s :: encCellsW W ((v, h) :: p :: qc :: t2)⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (2 : Fin 4))))),
          List.replicate (mb + 1) o ++ (s :: L), z,
          List.replicate (W - mb - 2) w ++ List.replicate (mb + 3) z ++
            (List.replicate (W - mb - 2) w ++ ([s] ++ encCellW W mn ++ (encCellsW W A ++
              encCellW W a ++ encHeadW W kb ++ encCellW W kn ++ tSeg kn ++ (y :: R6s))))⟩ := by
  obtain ⟨Lg, b, R, hsplit, hLg, hbR⟩ :=
    hdrRight_split_twoW W v h p qc t2 hv hp hqc hW2
  refine whole2_run W mb mn kb kn nA a q v h (p :: qc :: t2) L hq hW hmb hmb3 hmn hkb hkn
    ha A hA hAn J y R6s hJ Lg b R hsplit hLg ?_
  rw [hbR]
  exact hrest

#print axioms PvsNP.Whole2.hdrRight_drop_twoW
#print axioms PvsNP.Whole2.hdrRight_split_twoW
#print axioms PvsNP.Whole2.hrest_false_q0
#print axioms PvsNP.Whole2.relayR_entry_irrel
#print axioms PvsNP.Whole2.whole2_run_data

end Whole2
end PvsNP
