import PvsNP.LookupTM
import PvsNP.TableOracle

/-!
# G5 切片一：读一段一元编码（`segTM`）

`TableOracle.parseUnary` / `Lookup.decUC` 都是纯函数层的「读一元段」。
本文件给出它的**机器版** `segTM`：带上从头部读一段一元编码
`o^(n+1) z`（即 `Lookup.encU n`，输入层的 `true^(n+1) false`），
把它翻译成**工作格形态** `x^(n+1) z` —— 计数器就摆在带上，读头停在终止符 `z` 上。

## 交付定理

* `segTM_spec`：跑 `n+2` 步后带子 = `x^(n+1) z`，状态停机、读头在 `z`。
* `segTM_decX`：工作格形态被计数器解码器 `decX` 读回 `n+1`。
* `segTM_decU`：**与纯函数层一致** —— `decX` 读回值减哨兵，恰好等于
  `Lookup.decU (Lookup.encU n ++ rest)`。
* `segTM_decodes`：Bool 层收口 —— 输入 `true^(n+1) false`，工作格计数
  = `TableOracle.parseUnary` 的计数。

判据：零 sorry、零新公理（只有 `propext`/`Classical.choice`/`Quot.sound`）。
-/

namespace PvsNP
namespace ParseSeg

/-! ## 1. 字母表：复用 `Lookup.ΓL`（Fin 7） -/

abbrev ΓS := Lookup.ΓL

def z : ΓS := Lookup.z
def o : ΓS := Lookup.o
def x : ΓS := Lookup.x

/-! ## 2. 机器：扫过一元段，`o → x`，停在 `z` -/

inductive SQ
  | scan
  | done
  deriving DecidableEq

/-- 读一段一元：`o ↦ x` 右行；撞到非 `o`（即段终止符 `z`）即停机。 -/
def segTM : TM SQ ΓS where
  start := .scan
  accept := .done
  reject := .done
  blank := z
  inp := fun b => if b then o else z
  δ := fun q g =>
    match q with
    | .scan => if g = o then (.scan, x, .right) else (.done, g, .stay)
    | .done => (.done, g, .stay)

/-- 单步（非停机状态）。 -/
theorem step_run (st : SQ) (hst : st ≠ .done) (l : List ΓS) (a : ΓS) (r : List ΓS)
    (q' : SQ) (a' : ΓS) (dd : Dir) (h : segTM.δ st a = (q', a', dd)) :
    segTM.run 1 ⟨st, l, a, r⟩ = segTM.move q' l a' r dd := by
  have hh : ¬ segTM.halted ⟨st, l, a, r⟩ := by
    show ¬(st = SQ.done ∨ st = SQ.done)
    simp [hst]
  have hstep : segTM.step ⟨st, l, a, r⟩ = segTM.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show segTM.run 1 ⟨st, l, a, r⟩ = segTM.step ⟨st, l, a, r⟩ from rfl, hstep]

/-- 撞 `o`：涂 `x`、右行。 -/
theorem st_scan_o (L : List ΓS) (b : ΓS) (R : List ΓS) :
    segTM.run 1 ⟨.scan, L, o, b :: R⟩ = ⟨.scan, x :: L, b, R⟩ := by
  rw [step_run .scan (by decide) L o (b :: R) .scan x Dir.right (by simp [segTM, o, x])]
  simp [TM.move]

/-- 撞非 `o`：停机，不动。 -/
theorem st_scan_ns (L : List ΓS) (a : ΓS) (R : List ΓS) (ha : a ≠ o) :
    segTM.run 1 ⟨.scan, L, a, R⟩ = ⟨.done, L, a, R⟩ := by
  rw [step_run .scan (by decide) L a R .done a Dir.stay (by simp [segTM, ha])]
  simp [TM.move]

theorem z_ne_o : z ≠ o := by unfold z o Lookup.z Lookup.o; decide

theorem z_ne_x : z ≠ x := by unfold z x Lookup.z Lookup.x; decide

/-! ## 3. 走带：走完整段一元，停在 `z` -/

/-- 走带主引理：右带是一串 `o`（外加尾），左带每步长一个 `x`。 -/
theorem scan_run_list : ∀ (l : List ΓS) (L : List ΓS) (rest : List ΓS),
    (∀ c ∈ l, c = o) →
    segTM.run (l.length + 1) ⟨.scan, L, o, l ++ z :: rest⟩
      = ⟨.scan, List.replicate (l.length + 1) x ++ L, z, rest⟩
  | [], L, rest, _ => by
      show segTM.run 1 ⟨.scan, L, o, z :: rest⟩ = _
      rw [st_scan_o]
      simp
  | c :: l', L, rest, hall => by
      have hc : c = o := hall c List.mem_cons_self
      subst hc
      have hstep : segTM.step ⟨.scan, L, o, (o :: l') ++ z :: rest⟩
          = ⟨.scan, x :: L, o, l' ++ z :: rest⟩ := by
        rw [List.cons_append]
        exact st_scan_o L o (l' ++ z :: rest)
      show segTM.run (l'.length + 1) (segTM.step ⟨.scan, L, o, (o :: l') ++ z :: rest⟩) = _
      rw [hstep]
      have ih := scan_run_list l' (x :: L) rest
        (fun c hc' => hall c (List.mem_cons.mpr (Or.inr hc')))
      rw [ih]
      simp [List.replicate_succ', List.append_assoc]

/-- 从头部走完 `m+1` 个 `o`，左带变 `x^(m+1)`，读头停在终止符 `z`。 -/
theorem scan_z_run (m : ℕ) (L : List ΓS) (rest : List ΓS) :
    segTM.run (m + 1) ⟨.scan, L, o, List.replicate m o ++ z :: rest⟩
      = ⟨.scan, List.replicate (m + 1) x ++ L, z, rest⟩ := by
  have h := scan_run_list (List.replicate m o) L rest (fun c hc => by
    simp only [List.mem_replicate] at hc
    exact hc.2)
  simpa [List.length_replicate] using h

/-! ## 4. 主规格：输入 `o^(n+1) z`，输出工作格形态 `x^(n+1) z` -/

theorem segTM_spec (n : ℕ) (rest : List ΓS) :
    segTM.run (n + 2) ⟨.scan, [], o, List.replicate n o ++ z :: rest⟩
      = ⟨.done, List.replicate (n + 1) x, z, rest⟩ := by
  rw [show n + 2 = (n + 1) + 1 from rfl, segTM.run_add (n + 1) 1, scan_z_run n [] rest]
  simpa using st_scan_ns (List.replicate (n + 1) x) z rest z_ne_o

/-- 停机：`done` 是接受态。 -/
theorem segTM_halted (n : ℕ) :
    segTM.halted (segTM.run (n + 2) ⟨.scan, [], o, List.replicate n o ++ z :: []⟩) := by
  rw [segTM_spec n []]
  exact Or.inl rfl

/-! ## 5. 工作格的解码器 `decX`（与 `decUC` 同构，只是认 `x` 而不是 `o`） -/

def decX : List ΓS → Option (ℕ × List ΓS)
  | [] => none
  | c :: r =>
    if c = x then (decX r).map (fun p => (p.1 + 1, p.2))
    else if c = z then some (0, r) else none

theorem decX_replicate : ∀ (m : ℕ) (rest : List ΓS),
    decX (List.replicate m x ++ z :: rest) = some (m, rest)
  | 0, rest => by
      show decX (z :: rest) = some (0, rest)
      simp [decX, z_ne_x]
  | m + 1, rest => by
      rw [List.replicate_succ]
      show (decX (List.replicate m x ++ z :: rest)).map (fun p => (p.1 + 1, p.2)) = some (m + 1, rest)
      rw [decX_replicate m rest]
      simp

/-- 工作格形态读回 `n+1`。 -/
theorem segTM_decX (n : ℕ) (rest : List ΓS) :
    decX (List.replicate (n + 1) x ++ z :: rest) = some (n + 1, rest) :=
  decX_replicate (n + 1) rest

/-- **与纯函数层一致**：工作格减哨兵 = `Lookup.decU (Lookup.encU n ++ rest)`。 -/
theorem segTM_decU (n : ℕ) (rest : List ΓS) :
    (decX (List.replicate (n + 1) x ++ z :: rest)).map (fun p => (p.1 - 1, p.2))
      = Lookup.decU (Lookup.encU n ++ rest) := by
  rw [segTM_decX, Lookup.decU_encU]
  simp

/-! ## 6. Bool 层收口：机器输入就是 `true^(n+1) false` -/

theorem segTM_init (n : ℕ) :
    segTM.init (List.replicate (n + 1) true ++ [false])
      = ⟨.scan, [], o, List.replicate n o ++ z :: []⟩ := by
  have h : List.replicate (n + 1) true ++ [false] = true :: (List.replicate n true ++ [false]) := by
    rw [List.replicate_succ]
    simp
  rw [h]
  simp [TM.init, segTM, o, z, List.map_replicate]

/-- 机器在真实输入上的整段运行。 -/
theorem segTM_spec_on_input (n : ℕ) :
    segTM.run (n + 2) (segTM.init (List.replicate (n + 1) true ++ [false]))
      = ⟨.done, List.replicate (n + 1) x, z, []⟩ := by
  rw [segTM_init, segTM_spec n []]

/-- **总纲**：机器跑完后工作格里的计数 = Bool 层 `parseUnary` 读出的计数。 -/
theorem segTM_decodes (n : ℕ) :
    (decX (List.replicate (n + 1) x ++ z :: [])).map (fun p => p.1)
      = (parseUnary (List.replicate (n + 1) true ++ [false])).map (fun p => p.1) := by
  rw [segTM_decX]
  have hp : parseUnary (List.replicate (n + 1) true ++ [false]) = some (n + 1, []) :=
    by simpa [unaryBits] using parseUnary_unary (n + 1) []
  rw [hp]
  simp

end ParseSeg
end PvsNP

#print axioms PvsNP.ParseSeg.segTM_spec
#print axioms PvsNP.ParseSeg.segTM_decU
#print axioms PvsNP.ParseSeg.segTM_init
