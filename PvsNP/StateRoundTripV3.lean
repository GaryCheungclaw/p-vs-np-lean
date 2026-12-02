import PvsNP.WriteStateV3TM
import PvsNP.ReadStateV3TM

/-!
# L7h · V3 写读往返 `writeStateV3_align_read`

交接卡：`CARD_L7h_状态往返V3.md`。只接两台现成机器，不重证。

* `WriteStateV3TM.writeStateV3_run`（`79f3530`）：扫描 `pre`、进入 `endCfg` 右侧、
  等宽覆盖 `k` 位、检查 `sep`，`pre.length + k + 2` 步后 accept；
* `ReadStateV3TM.readStateV3_run`（`ae19be4`）：从 `initCfg` 的整条带面右扫到
  `endSt` 再左走 Horner，`T + 1 + (k+1)` 步值 = `s`，再一步 accept。

## 带面对接

写机起点：`pre3 k L h R = start · cells(L.rev) · hd · cell h · cells R`，
其后放 `endCfg · bits k s · sep · endSt · tail`。写机跑完 `pre.length + k + 2` 步，
带面逐字变成 `encodeV3 k ⟨L,h,R,s⟩ · tail`（`writeStateV3_tape_eq`），
恰好就是读机 `initCfg k L h R s tail` 的初始带面。读机从该带面读回 `s`，
再一步 accept。

判据：零 `sorry` / `admit` / 新 `axiom` / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace StateRoundTripV3

open PvsNP.TapeV3

/-- 写机起点：整条带面里 `endCfg` 之前的部分（含最左 `start`）。 -/
def pre3 (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) : List V3Sym :=
  V3Sym.start :: (cells k L.reverse ++ (V3Sym.hd :: (cell k h ++ cells k R)))

/-- 单格符号都过得了写机的扫描相（`b _` / `sep`）。 -/
theorem cell_pass (k n : ℕ) : ∀ x ∈ cell k n, WriteStateV3TM.ScanPass x := by
  intro x hx
  simp only [cell, blk, List.mem_append, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨b, _, rfl⟩ | rfl
  · exact Or.inr (Or.inl ⟨b, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- 任意格串都过得了写机的扫描相。 -/
theorem cells_pass_w (k : ℕ) (vs : List ℕ) : ∀ x ∈ cells k vs, WriteStateV3TM.ScanPass x := by
  intro x hx
  simp only [cells, List.mem_flatMap, cell, blk, List.mem_append, List.mem_map,
    List.mem_singleton] at hx
  rcases hx with ⟨v, _, ⟨b, _, rfl⟩ | rfl⟩
  · exact Or.inr (Or.inl ⟨b, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem pre3_pass (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) :
    ∀ x ∈ pre3 k L h R, WriteStateV3TM.ScanPass x := by
  intro x hx
  simp only [pre3, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | rfl | hx | hx
  · exact Or.inl rfl
  · exact cells_pass_w k L.reverse x hx
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact cell_pass k h x hx
  · exact cells_pass_w k R x hx

/-- **写→读的桥**：写机跑完 `pre.length + k + 2` 步，带面逐字等于
`encodeV3 k ⟨L,h,R,s⟩ · tail`——也就是读机 `initCfg` 的初始带面。 -/
theorem writeStateV3_tape_eq (k s : ℕ)
    (L : List ℕ) (h : ℕ) (R : List ℕ) (tail : List (Option V3Sym)) :
    (let c := (WriteStateV3TM.writeStateV3TM k s).run ((pre3 k L h R).length + k + 2)
        (WriteStateV3TM.initCfg k (pre3 k L h R) (bits k s)
          (some V3Sym.endSt :: tail))
     c.left.reverse ++ c.head :: c.right)
      = (encodeV3 k ⟨L, h, R, s⟩).map some ++ tail := by
  rw [WriteStateV3TM.writeStateV3_cells_eq k s (pre3 k L h R) (bits k s)
    (some V3Sym.endSt :: tail) (pre3_pass k L h R) (bits_length k s)]
  simp only [pre3, encodeV3_mk, cell_eq, List.map_append, List.map_cons,
    List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- 读机从 `initCfg` 读回 `s` 并 accept（`readStateV3_run` 的直接实例）。 -/
theorem readStateV3_readback (k s : ℕ) (hs : s < 2 ^ k)
    (L : List ℕ) (h : ℕ) (R : List ℕ) (tail : List (Option V3Sym)) :
    ((ReadStateV3TM.readStateV3TM k).run
        ((ReadStateV3TM.preVal k L h R s).length + 1 + (cell k s).length)
        (ReadStateV3TM.initCfg k L h R s tail)).state.val = s ∧
    ((ReadStateV3TM.readStateV3TM k).run
        ((ReadStateV3TM.preVal k L h R s).length + 1 + (cell k s).length + 1)
        (ReadStateV3TM.initCfg k L h R s tail)).state = ReadStateV3TM.acceptS k :=
  ReadStateV3TM.readStateV3_run k L h R s tail hs

/-- **往返主定理**：写 `s`（`pre.length + k + 2` 步）留下的带面恰为读机初始带面；
读机再从该带面读回 `s`（`T + 1 + (k+1)` 步）并在再一步 accept。 -/
theorem writeStateV3_align_read (k s : ℕ) (hs : s < 2 ^ k)
    (L : List ℕ) (h : ℕ) (R : List ℕ) (tail : List (Option V3Sym)) :
    (let c := (WriteStateV3TM.writeStateV3TM k s).run ((pre3 k L h R).length + k + 2)
        (WriteStateV3TM.initCfg k (pre3 k L h R) (bits k s)
          (some V3Sym.endSt :: tail))
     c.left.reverse ++ c.head :: c.right)
      = (encodeV3 k ⟨L, h, R, s⟩).map some ++ tail
    ∧ ((ReadStateV3TM.readStateV3TM k).run
        ((ReadStateV3TM.preVal k L h R s).length + 1 + (cell k s).length)
        (ReadStateV3TM.initCfg k L h R s tail)).state.val = s
    ∧ ((ReadStateV3TM.readStateV3TM k).run
        ((ReadStateV3TM.preVal k L h R s).length + 1 + (cell k s).length + 1)
        (ReadStateV3TM.initCfg k L h R s tail)).state = ReadStateV3TM.acceptS k :=
  ⟨writeStateV3_tape_eq k s L h R tail,
    ReadStateV3TM.readStateV3_run k L h R s tail hs⟩

#print axioms PvsNP.StateRoundTripV3.writeStateV3_align_read

end StateRoundTripV3
end PvsNP
