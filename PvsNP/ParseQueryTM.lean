import PvsNP.ParseSeg
import PvsNP.SpaceQuery2

/-!
# G5 切片二：读两段一元编码（`pqTM`，`parseQuery` 的机器版）

`TableOracle.parseQuery` 把查询串 `unaryBits i ++ unaryBits S ++ x` 读成 `(i, S, x)`：
先读一段一元（编号 `i`），再读一段（预算 `S`），剩下是输入 `x`。

本文件把切片一的 `ParseSeg.segTM`（读**一段**一元）串成三状态机：

* `scan1`：扫第一段（`o → x`），撞到段终止符 `z` 时切到 `scan2` 并右移一格；
* `scan2`：扫第二段（`o → x`），撞到 `z` 即停机；
* `done`：接受/拒绝态。

## 交付

* `pq_spec`：`run (i+S+2)` 把 `o^i z o^S z rest` 变成带子
  `x^S ++ z :: x^i ++ z :: rest`（最近读头的是**第二段**的计数器）、
  状态 `done`、读头停在第二个 `z` 上。
* `pq_init` / `pq_spec_on_input`：机器输入就是 `tableQuery i S x`。
* `decode2_spec` / `pq_decodes`：把带子读回来与 `parseQuery (tableQuery i S x)` 对齐
  （两个计数器各一次 `decX`；因为 `unaryBits n = true^n ++ [false]` 里恰有 `n` 个
  `true`，这里不需要减哨兵 —— 哨兵那套是 `Lookup.encU` 的 `n+1` 形态才需要的）。

判据：零 sorry、零新公理（只有 `propext`/`Classical.choice`/`Quot.sound`）。
-/

namespace PvsNP
namespace ParseQueryTM

open PvsNP.ParseSeg

abbrev ΓQ := ΓS

/-- 输入编码：`true ↦ o`、`false ↦ z`（与 `ParseSeg.segTM` 完全一致）。 -/
def mkInp (b : Bool) : ΓQ := if b then o else z

/-! ## 1. 机器 -/

inductive PQ
  | scan1
  | scan2
  | done
  deriving DecidableEq

/-- 两段一元读取机。 -/
def pqTM : TM PQ ΓQ where
  start := PQ.scan1
  accept := PQ.done
  reject := PQ.done
  blank := z
  inp := mkInp
  δ := fun q g =>
    match q with
    | PQ.scan1 => if g = o then (PQ.scan1, x, Dir.right) else (PQ.scan2, z, Dir.right)
    | PQ.scan2 => if g = o then (PQ.scan2, x, Dir.right) else (PQ.done, g, Dir.stay)
    | PQ.done => (PQ.done, g, Dir.stay)

/-- 配置构造器：`t` 是「读头之后（含读头）的带子」；空表当读空白 `z`。
    这样段尾落在纸上/落在带上空处两种情形可以统一处理。 -/
def cf (q : PQ) (L t : List ΓQ) : Cfg PQ ΓQ :=
  match t with
  | [] => ⟨q, L, z, []⟩
  | a :: r => ⟨q, L, a, r⟩

theorem cf_cons (q : PQ) (L : List ΓQ) (a : ΓQ) (r : List ΓQ) :
    cf q L (a :: r) = ⟨q, L, a, r⟩ := rfl

/-! ## 2. 单步 -/

theorem step_run (st : PQ) (hst : st ≠ PQ.done) (l : List ΓQ) (a : ΓQ) (r : List ΓQ)
    (q' : PQ) (a' : ΓQ) (dd : Dir) (h : pqTM.δ st a = (q', a', dd)) :
    pqTM.run 1 ⟨st, l, a, r⟩ = pqTM.move q' l a' r dd := by
  have hh : ¬ pqTM.halted ⟨st, l, a, r⟩ := by
    show ¬(st = PQ.done ∨ st = PQ.done)
    simp [hst]
  have hstep : pqTM.step ⟨st, l, a, r⟩ = pqTM.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show pqTM.run 1 ⟨st, l, a, r⟩ = pqTM.step ⟨st, l, a, r⟩ from rfl, hstep]

/-- `scan1` 撞 `o`：涂 `x`、右行。 -/
theorem st_o1 (L : List ΓQ) (t : List ΓQ) :
    pqTM.run 1 ⟨PQ.scan1, L, o, t⟩ = cf PQ.scan1 (x :: L) t := by
  have hδ : pqTM.δ PQ.scan1 o = (PQ.scan1, x, Dir.right) := by simp [pqTM]
  cases t with
  | nil =>
    rw [step_run PQ.scan1 (by decide) L o [] PQ.scan1 x Dir.right hδ]
    simp [TM.move, cf, pqTM]
  | cons a r =>
    rw [step_run PQ.scan1 (by decide) L o (a :: r) PQ.scan1 x Dir.right hδ]
    simp [TM.move, cf, pqTM]

/-- `scan2` 撞 `o`：涂 `x`、右行。 -/
theorem st_o2 (L : List ΓQ) (t : List ΓQ) :
    pqTM.run 1 ⟨PQ.scan2, L, o, t⟩ = cf PQ.scan2 (x :: L) t := by
  have hδ : pqTM.δ PQ.scan2 o = (PQ.scan2, x, Dir.right) := by simp [pqTM]
  cases t with
  | nil =>
    rw [step_run PQ.scan2 (by decide) L o [] PQ.scan2 x Dir.right hδ]
    simp [TM.move, cf, pqTM]
  | cons a r =>
    rw [step_run PQ.scan2 (by decide) L o (a :: r) PQ.scan2 x Dir.right hδ]
    simp [TM.move, cf, pqTM]

theorem st_o (q : PQ) (hq : q = PQ.scan1 ∨ q = PQ.scan2) (L : List ΓQ) (t : List ΓQ) :
    pqTM.run 1 ⟨q, L, o, t⟩ = cf q (x :: L) t := by
  rcases hq with rfl | rfl
  · exact st_o1 L t
  · exact st_o2 L t

/-- 段末：`scan1` 撞 `z`，把 `z` 留在带上并右移（跨过分隔符）。 -/
theorem st_skip1 (L : List ΓQ) (t : List ΓQ) :
    pqTM.run 1 ⟨PQ.scan1, L, z, t⟩ = cf PQ.scan2 (z :: L) t := by
  have hδ : pqTM.δ PQ.scan1 z = (PQ.scan2, z, Dir.right) := by simp [pqTM, z_ne_o]
  cases t with
  | nil =>
    rw [step_run PQ.scan1 (by decide) L z [] PQ.scan2 z Dir.right hδ]
    simp [TM.move, cf, pqTM]
  | cons a r =>
    rw [step_run PQ.scan1 (by decide) L z (a :: r) PQ.scan2 z Dir.right hδ]
    simp [TM.move, cf, pqTM]

/-- 整串结束：`scan2` 撞 `z` 即停机（读头不动）。 -/
theorem st_done (L : List ΓQ) (t : List ΓQ) :
    pqTM.run 1 ⟨PQ.scan2, L, z, t⟩ = cf PQ.done L (z :: t) := by
  have hδ : pqTM.δ PQ.scan2 z = (PQ.done, z, Dir.stay) := by simp [pqTM, z_ne_o]
  rw [step_run PQ.scan2 (by decide) L z t PQ.done z Dir.stay hδ]
  simp [TM.move, cf, pqTM]

/-! ## 3. 走带主引理（泛化到 `scan1`/`scan2`） -/

theorem allO : ∀ (m : ℕ) (c : ΓQ), c ∈ List.replicate m o → c = o
  | 0, c, hc => by simp at hc
  | m + 1, c, hc => by
    rw [List.replicate_succ] at hc
    rcases List.mem_cons.mp hc with rfl | h
    · rfl
    · exact allO m c h

theorem rep_append (n : ℕ) (L : List ΓQ) :
    List.replicate (n + 1) x ++ x :: L = List.replicate (n + 2) x ++ L := by
  rw [show List.replicate (n + 2) x = List.replicate (n + 1) x ++ [x] from by
        rw [show n + 2 = n + 1 + 1 from rfl, List.replicate_succ'],
      List.append_assoc]
  rfl

/-- 走完一段：`run (l.length+1)` 把读头从 `o`（后接 `l ++ t`）走到段尾，
    左带长 `x^(l.length+1)`，读头之后的带子回到 `t`。 -/
theorem seg_run (q : PQ) (hq : q = PQ.scan1 ∨ q = PQ.scan2) :
    ∀ (l : List ΓQ), (∀ c ∈ l, c = o) → ∀ (L t : List ΓQ),
      pqTM.run (l.length + 1) ⟨q, L, o, l ++ t⟩
        = cf q (List.replicate (l.length + 1) x ++ L) t
  | [], _, L, t => by
    show pqTM.run 1 ⟨q, L, o, t⟩ = cf q (List.replicate 1 x ++ L) t
    rw [st_o q hq L t]
    rfl
  | c :: l', hall, L, t => by
    have hc : c = o := hall c List.mem_cons_self
    subst hc
    rw [List.cons_append,
        show (o :: l').length + 1 = 1 + (l'.length + 1) from by
          simp only [List.length_cons]; omega,
        pqTM.run_add 1 (l'.length + 1),
        st_o q hq L (o :: (l' ++ t)),
        cf_cons,
        seg_run q hq l' (fun d hd => hall d (List.mem_cons.mpr (Or.inr hd))) (x :: L) t,
        rep_append l'.length L,
        show l'.length + 1 + 1 = 1 + (l'.length + 1) from by omega]

/-! ## 4. 主规格：两段串接 -/

/-- **总规格**：输入带子 `o^i z o^S z rest`，跑 `i+S+2` 步后
    带子 = `x^S ++ z :: x^i ++ z :: rest`（最近的计数器是第二段），停机、读头在 `z`。 -/
theorem pq_spec (i S : ℕ) (rest : List ΓQ) :
    pqTM.run (i + S + 2)
        (cf PQ.scan1 [] (List.replicate i o ++ z :: List.replicate S o ++ z :: rest))
      = cf PQ.done (List.replicate S x ++ z :: List.replicate i x) (z :: rest) := by
  cases i with
  | zero =>
    cases S with
    | zero =>
      rw [show cf PQ.scan1 ([] : List ΓQ)
            (List.replicate 0 o ++ z :: List.replicate 0 o ++ z :: rest)
          = ⟨PQ.scan1, [], z, z :: rest⟩ from by simp [cf]]
      rw [show (0 + 0 + 2) = 1 + 1 from rfl, pqTM.run_add 1 1]
      rw [st_skip1 [] (z :: rest)]
      rw [show cf PQ.scan2 ([z] : List ΓQ) (z :: rest) = ⟨PQ.scan2, [z], z, rest⟩ from by
        simp [cf]]
      rw [st_done [z] rest]
      simp [cf]
    | succ S' =>
      rw [show cf PQ.scan1 ([] : List ΓQ)
            (List.replicate 0 o ++ z :: List.replicate (S' + 1) o ++ z :: rest)
          = ⟨PQ.scan1, [], z, List.replicate (S' + 1) o ++ z :: rest⟩ from by simp [cf]]
      rw [show (0 + (S' + 1) + 2) = 1 + ((S' + 1) + 1) from by omega,
          pqTM.run_add 1 ((S' + 1) + 1),
          st_skip1 [] (List.replicate (S' + 1) o ++ z :: rest)]
      rw [show cf PQ.scan2 ([z] : List ΓQ) (List.replicate (S' + 1) o ++ z :: rest)
          = ⟨PQ.scan2, [z], o, List.replicate S' o ++ z :: rest⟩ from by
        simp [cf, List.replicate_succ]]
      rw [show pqTM.run ((S' + 1) + 1) ⟨PQ.scan2, [z], o, List.replicate S' o ++ z :: rest⟩
          = pqTM.run 1 (pqTM.run (S' + 1) ⟨PQ.scan2, [z], o, List.replicate S' o ++ z :: rest⟩)
        from by rw [pqTM.run_add]]
      rw [show pqTM.run (S' + 1) ⟨PQ.scan2, [z], o, List.replicate S' o ++ z :: rest⟩
          = ⟨PQ.scan2, List.replicate (S' + 1) x ++ [z], z, rest⟩ from by
        simpa [cf, List.append_nil] using
          (seg_run PQ.scan2 (Or.inr rfl) (List.replicate S' o) (allO S') [z] (z :: rest))]
      rw [st_done (List.replicate (S' + 1) x ++ [z]) rest]
      simp [cf]
  | succ i' =>
    cases S with
    | zero =>
      rw [show cf PQ.scan1 ([] : List ΓQ)
            (List.replicate (i' + 1) o ++ z :: List.replicate 0 o ++ z :: rest)
          = ⟨PQ.scan1, [], o, List.replicate i' o ++ z :: z :: rest⟩ from by
        simp [cf, List.replicate_succ]]
      rw [show ((i' + 1) + 0 + 2) = (i' + 1) + (1 + 1) from by omega,
          pqTM.run_add (i' + 1) (1 + 1),
          pqTM.run_add 1 1]
      rw [show pqTM.run (i' + 1) ⟨PQ.scan1, [], o, List.replicate i' o ++ z :: z :: rest⟩
          = ⟨PQ.scan1, List.replicate (i' + 1) x, z, z :: rest⟩ from by
        simpa [cf, List.append_nil] using
          (seg_run PQ.scan1 (Or.inl rfl) (List.replicate i' o) (allO i') [] (z :: z :: rest))]
      rw [st_skip1 (List.replicate (i' + 1) x) (z :: rest)]
      rw [show cf PQ.scan2 (z :: List.replicate (i' + 1) x) (z :: rest)
          = ⟨PQ.scan2, z :: List.replicate (i' + 1) x, z, rest⟩ from by simp [cf]]
      rw [st_done (z :: List.replicate (i' + 1) x) rest]
      simp [cf]
    | succ S' =>
      rw [show cf PQ.scan1 ([] : List ΓQ)
            (List.replicate (i' + 1) o ++ z :: List.replicate (S' + 1) o ++ z :: rest)
          = ⟨PQ.scan1, [], o, List.replicate i' o ++ z :: List.replicate (S' + 1) o ++ z :: rest⟩
        from by simp [cf, List.replicate_succ]]
      rw [show ((i' + 1) + (S' + 1) + 2) = (i' + 1) + (1 + ((S' + 1) + 1)) from by omega,
          pqTM.run_add (i' + 1) (1 + ((S' + 1) + 1)),
          pqTM.run_add 1 ((S' + 1) + 1),
          pqTM.run_add (S' + 1) 1]
      rw [show pqTM.run (i' + 1)
            ⟨PQ.scan1, [], o, List.replicate i' o ++ z :: List.replicate (S' + 1) o ++ z :: rest⟩
          = ⟨PQ.scan1, List.replicate (i' + 1) x, z,
              List.replicate (S' + 1) o ++ z :: rest⟩ from by
        simpa [cf, List.append_nil] using
          (seg_run PQ.scan1 (Or.inl rfl) (List.replicate i' o) (allO i') []
            (z :: List.replicate (S' + 1) o ++ z :: rest))]
      rw [st_skip1 (List.replicate (i' + 1) x) (List.replicate (S' + 1) o ++ z :: rest)]
      rw [show cf PQ.scan2 (z :: List.replicate (i' + 1) x)
            (List.replicate (S' + 1) o ++ z :: rest)
          = ⟨PQ.scan2, z :: List.replicate (i' + 1) x, o,
              List.replicate S' o ++ z :: rest⟩ from by
        simp [cf, List.replicate_succ]]
      rw [show pqTM.run (S' + 1) ⟨PQ.scan2, z :: List.replicate (i' + 1) x, o,
            List.replicate S' o ++ z :: rest⟩
          = ⟨PQ.scan2, List.replicate (S' + 1) x ++ z :: List.replicate (i' + 1) x, z, rest⟩
        from by
        simpa [cf, List.append_nil] using
          (seg_run PQ.scan2 (Or.inr rfl) (List.replicate S' o) (allO S')
            (z :: List.replicate (i' + 1) x) (z :: rest))]
      rw [st_done (List.replicate (S' + 1) x ++ z :: List.replicate (i' + 1) x) rest]

/-! ## 5. 与输入层对齐：机器输入就是 `tableQuery i S x` -/

theorem pq_init (i S : ℕ) (w : List Bool) :
    pqTM.init (unaryBits i ++ unaryBits S ++ w)
      = cf PQ.scan1 []
          (List.replicate i o ++ z :: List.replicate S o ++ z :: w.map mkInp) := by
  cases i with
  | zero =>
    simp [TM.init, pqTM, mkInp, unaryBits, cf, List.replicate_succ, List.map_replicate]
  | succ i' =>
    simp [TM.init, pqTM, mkInp, unaryBits, cf, List.replicate_succ, List.map_replicate]

/-- 机器在真实查询串上的整段运行。 -/
theorem pq_spec_on_input (i S : ℕ) (w : List Bool) :
    pqTM.run (i + S + 2) (pqTM.init (tableQuery i S w))
      = cf PQ.done (List.replicate S x ++ z :: List.replicate i x) (z :: w.map mkInp) := by
  rw [show tableQuery i S w = unaryBits i ++ unaryBits S ++ w from rfl, pq_init i S w]
  exact pq_spec i S (w.map mkInp)

/-- 跑完后的带子（读头 + 右带拼上去）。 -/
theorem pq_tape (i S : ℕ) (w : List Bool) :
    (pqTM.run (i + S + 2) (pqTM.init (tableQuery i S w))).left
        ++ (pqTM.run (i + S + 2) (pqTM.init (tableQuery i S w))).head
        :: (pqTM.run (i + S + 2) (pqTM.init (tableQuery i S w))).right
      = List.replicate S x ++ z :: (List.replicate i x ++ z :: w.map mkInp) := by
  rw [pq_spec_on_input, cf_cons]
  show (List.replicate S x ++ z :: List.replicate i x) ++ z :: List.map mkInp w
      = List.replicate S x ++ z :: (List.replicate i x ++ z :: List.map mkInp w)
  rw [List.append_assoc, List.cons_append]

/-! ## 6. 解码：两次 `decX` 与 `parseQuery` 对齐 -/

/-- 读两段：先读最近的一段（这里是 `S`），再读远的一段（`i`），剩下是 `x`。 -/
def decode2 (l : List ΓQ) : Option (ℕ × ℕ × List ΓQ) :=
  (decX l).bind (fun p => (decX p.2).map (fun q => (q.1, p.1, q.2)))

theorem decode2_spec (i S : ℕ) (rest : List ΓQ) :
    decode2 (List.replicate S x ++ z :: (List.replicate i x ++ z :: rest))
      = some (i, S, rest) := by
  unfold decode2
  rw [decX_replicate S (List.replicate i x ++ z :: rest)]
  simp only [Option.bind_some]
  rw [decX_replicate i rest]
  simp

/-- **与纯函数层一致**：带子解码 = `parseQuery (tableQuery i S x)`（计数与剩余输入）。 -/
theorem pq_decodes (i S : ℕ) (w : List Bool) :
    decode2 (List.replicate S x ++ z :: (List.replicate i x ++ z :: w.map mkInp))
      = (parseQuery (tableQuery i S w)).map (fun p => (p.1, p.2.1, p.2.2.map mkInp)) := by
  rw [decode2_spec, parseQuery_tableQuery]
  rfl

/-- **总纲**：机器实际跑完的带子，解码后 = `parseQuery` 读出的 `(i, S, ·)`。 -/
theorem pq_decodes_tape (i S : ℕ) (w : List Bool) :
    decode2 ((pqTM.run (i + S + 2) (pqTM.init (tableQuery i S w))).left
        ++ (pqTM.run (i + S + 2) (pqTM.init (tableQuery i S w))).head
        :: (pqTM.run (i + S + 2) (pqTM.init (tableQuery i S w))).right)
      = (parseQuery (tableQuery i S w)).map (fun p => (p.1, p.2.1, p.2.2.map mkInp)) := by
  rw [pq_tape, pq_decodes]

end ParseQueryTM
end PvsNP

#print axioms PvsNP.ParseQueryTM.pq_spec
#print axioms PvsNP.ParseQueryTM.decode2_spec
#print axioms PvsNP.ParseQueryTM.pq_decodes_tape
