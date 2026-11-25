import PvsNP.CfgCodec

/-!
# 扫带子：向右扫到某个符号为止

T3 的每个阶段都要「沿带子往右走，直到看见某个记号」。这里做成一台**参数化**机器：
`scanTM a` 读到 `a` 就停住接受，其它一律右移（不改写任何格子）。

主引理 `scanTM_run`：右边前缀 `pre` 里没有 `a`、当前头不是 `a` 时，
走 `|pre| + 2` 步正好停在 `a` 上；左边原样保留（只是多了走过的格子），右边原样。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace Scan

open PvsNP Lookup

/-- 向右扫到 `a` 为止（3 个状态：`0` 扫、`1` 找到、`2` 备用拒绝）。 -/
def scanTM (a : ΓL) : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      if g = a then (1, g, Dir.stay) else (0, g, Dir.right)
    else (q, g, Dir.stay)

/-- 一步右移（头是不等于 `a` 的 `b`）。 -/
theorem step_right (a b g : ΓL) (L R : List ΓL) (hb : b ≠ a) :
    (scanTM a).run 1 ⟨0, L, b, g :: R⟩ = ⟨0, b :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, scanTM, TM.move, hb]

/-- 一步停住（头就是 `a`）。 -/
theorem step_stop (a : ΓL) (L R : List ΓL) :
    (scanTM a).run 1 ⟨0, L, a, R⟩ = ⟨1, L, a, R⟩ := by
  simp [TM.run, TM.step, TM.halted, scanTM, TM.move]

/-- **扫带主引理**。 -/
theorem scanTM_run (a : ΓL) :
    ∀ (pre : List ΓL) (L : List ΓL) (g : ΓL) (rest : List ΓL),
      g ≠ a → a ∉ pre →
      (scanTM a).run (pre.length + 2) ⟨0, L, g, pre ++ a :: rest⟩
        = ⟨1, pre.reverse ++ g :: L, a, rest⟩
  | [], L, g, rest, hg, _ => by
    have hstep : (scanTM a).run 1 ⟨0, L, g, [] ++ a :: rest⟩ = ⟨0, g :: L, a, rest⟩ :=
      step_right a g a L rest hg
    rw [show ([] : List ΓL).length + 2 = 1 + 1 by simp, TM.run_add, hstep]
    exact step_stop a (g :: L) rest
  | b :: bs, L, g, rest, hg, h => by
    have hb : b ≠ a := fun hb => h (by simp [hb])
    have hbs : a ∉ bs := fun hbs => h (by simp [hbs])
    have hstep : (scanTM a).run 1 ⟨0, L, g, (b :: bs) ++ a :: rest⟩
        = ⟨0, g :: L, b, bs ++ a :: rest⟩ := by
      exact step_right a g b L (bs ++ a :: rest) hg
    rw [show (b :: bs).length + 2 = 1 + (bs.length + 2) by simp; omega,
      TM.run_add, hstep, scanTM_run a bs (g :: L) b rest hb hbs]
    simp [List.reverse_cons, List.append_assoc, List.singleton_append]

#print axioms PvsNP.Scan.scanTM_run

end Scan
end PvsNP
