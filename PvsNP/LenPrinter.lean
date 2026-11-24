import PvsNP.TableOracle
import PvsNP.OracleVerifiers

/-!
# 长度打印机（brick）：把 `|x|` 个 `true` 写进查询缓冲

方案一要造「查询带一元预算」的机器，预算是 `|x|^d + d`。这里先落最小的那块砖：
**扫一遍输入，每读一个符号往缓冲写一个 `true`**，也就是缓冲变成 `true^{|x|}`。

这是 `n^d` 的基础件：`d` 次「按当前长度再写一遍」就乘一次方。
状态 4 个：`0` 扫描、`1` 询问、`2` 接受、`3` 拒绝。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 扫一遍输入，每读一格往缓冲写一个 `true`，读到空白就去问 oracle。 -/
def lenPrinter : OTM (Fin 4) Γ₃ where
  start := 0
  accept := 2
  reject := 3
  blank := 0
  inp := encBit
  ask := 1
  yes := 2
  no := 3
  wr := fun q g => if q.val = 0 ∧ g ≠ 0 then some true else none
  δ := fun q g =>
    if q.val = 0 then
      if g = 0 then (⟨1, by decide⟩, g, Dir.stay) else (⟨0, by decide⟩, g, Dir.right)
    else (q, g, Dir.stay)

/-- 在状态 0 且符号非空时的单步：写 `true`、右移一格。 -/
theorem lenPrinter_ostep_scan {g : Γ₃} (hg : g ≠ 0) (l r : List Γ₃) (buf : List Bool) :
    lenPrinter.ostep (fun _ => false) ⟨⟨⟨0, by decide⟩, l, g, r⟩, buf⟩ =
      ⟨⟨⟨0, by decide⟩, g :: l, r.headD 0, r.tail⟩, buf ++ [true]⟩ := by
  have hnh : ¬ lenPrinter.toTM.halted ⟨⟨0, by decide⟩, l, g, r⟩ := by
    intro h
    unfold TM.halted at h
    simp only [lenPrinter] at h
    rcases h with h' | h'
    · exact absurd (congrArg Fin.val h') (by simp)
    · exact absurd (congrArg Fin.val h') (by simp)
  have hne : ((⟨0, by decide⟩ : Fin 4)) ≠ lenPrinter.ask := by
    intro h; exact absurd (congrArg Fin.val h) (by simp [lenPrinter])
  rw [OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.plain, lenPrinter, TM.step, TM.halted, TM.move, hg]
  cases r <;> rfl

/-- 读头走到空白后的一步：进询问态。 -/
theorem lenPrinter_ostep_blank (l : List Γ₃) (buf : List Bool) :
    lenPrinter.ostep (fun _ => false) ⟨⟨⟨0, by decide⟩, l, 0, []⟩, buf⟩ =
      ⟨⟨⟨1, by decide⟩, l, 0, []⟩, buf⟩ := by
  have hnh : ¬ lenPrinter.toTM.halted ⟨⟨0, by decide⟩, l, 0, []⟩ := by
    intro h
    unfold TM.halted at h
    simp only [lenPrinter] at h
    rcases h with h' | h'
    · exact absurd (congrArg Fin.val h') (by simp)
    · exact absurd (congrArg Fin.val h') (by simp)
  have hne : ((⟨0, by decide⟩ : Fin 4)) ≠ lenPrinter.ask := by
    intro h; exact absurd (congrArg Fin.val h) (by simp [lenPrinter])
  rw [OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.plain, lenPrinter, TM.step, TM.halted, TM.move]

/-- **扫描轨迹**：从「左边 `l`、读 `ys` 的头」出发，走 `|ys|` 步后 `ys` 全部读完，
左边变成 `ys.reverse ++ l`，缓冲追加 `|ys|` 个 `true`。 -/
theorem lenPrinter_run_tail (ys : List Γ₃) (hnz : ∀ g ∈ ys, g ≠ 0) :
    ∀ (l : List Γ₃) (pre : List Bool),
      lenPrinter.orun (fun _ => false) ys.length ⟨⟨⟨0, by decide⟩, l, ys.headD 0, ys.tail⟩, pre⟩ =
        ⟨⟨⟨0, by decide⟩, ys.reverse ++ l, 0, []⟩, pre ++ List.replicate ys.length true⟩ := by
  induction ys with
  | nil =>
    intro l pre
    simp [OTM.orun]
  | cons g t ih =>
    intro l pre
    simp only [List.headD_cons, List.tail_cons]
    have hg : g ≠ (0 : Γ₃) := hnz g (by simp)
    have htnz : ∀ h ∈ t, h ≠ 0 := fun h hh => hnz h (by simp [hh])
    have hone : lenPrinter.orun (fun _ => false) 1
        ⟨⟨⟨0, by decide⟩, l, g, t⟩, pre⟩ =
        ⟨⟨⟨0, by decide⟩, g :: l, t.headD 0, t.tail⟩, pre ++ [true]⟩ := by
      rw [show lenPrinter.orun (fun _ => false) 1 ⟨⟨⟨0, by decide⟩, l, g, t⟩, pre⟩
          = lenPrinter.ostep (fun _ => false) ⟨⟨⟨0, by decide⟩, l, g, t⟩, pre⟩ from rfl]
      exact lenPrinter_ostep_scan hg l t pre
    have hlen : (g :: t).length = 1 + t.length := by
      rw [List.length_cons]
      omega
    rw [hlen,
      OTM.orun_add, hone, ih htnz (g :: l) (pre ++ [true])]
    congr 1
    · rw [List.reverse_cons, List.append_assoc]
      rfl
    · rw [List.append_assoc, show 1 + t.length = t.length + 1 from by omega,
        List.replicate_succ]
      rfl

/-- 输入 `x` 扫完之后：状态 `0`、读头在空白、缓冲 `true^{|x|}`。 -/
theorem lenPrinter_scan_input (x : List Bool) :
    lenPrinter.orun (fun _ => false) x.length
        (⟨⟨⟨0, by decide⟩, [], (x.map encBit).headD 0, (x.map encBit).tail⟩, []⟩) =
      ⟨⟨⟨0, by decide⟩, (x.map encBit).reverse, 0, []⟩, List.replicate x.length true⟩ := by
  have hnz : ∀ g ∈ x.map encBit, g ≠ 0 := by
    intro g hg
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hg
    exact encBit_ne_blank b
  simpa using lenPrinter_run_tail (x.map encBit) hnz [] []

end PvsNP

#print axioms PvsNP.lenPrinter_ostep_scan
#print axioms PvsNP.lenPrinter_ostep_blank
#print axioms PvsNP.lenPrinter_run_tail
#print axioms PvsNP.lenPrinter_scan_input
