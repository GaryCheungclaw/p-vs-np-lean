import PvsNP.Read3Fixed
import PvsNP.WriteRewindShift

/-!
# L7aw · 读机出口 → 写机入口 的转接桥

缺口原文（`23200c6`）：读机出口状态 `QF 1` + 原始 V3 zipper（头停 `sep`）；
写机入口 `Sum.inl` 三连起始态 + `initCfg`（头停最左 `start`）。类型与带面形态均不通。

本文件**不改任何机器**，只做两条可组合的桥：

1. **状态编码桥**：`handoffMap k` 把 `QF k` 整体送到写机起始态
   `Sum.inl (Sum.inl (scanS k))`；并证明读机出口三个分量（`q'`、`a'`、`d`）
   逐字可读（`exit_slotTriple`），以及写机起始态与这些值**无关**
   （`write_entry_state_value_free`）——即三连必须随带面走，不能留在状态里。
2. **带面桥**：给出两侧带面的显式展平式（`read_exit_flat` / `write_entry_flat`），
   并证明两侧读头符号必然不同（`handoff_heads_ne`、`no_tape_handoff`）。

**交接点停在带面**：读机出口是「`sep` 分隔的 `blk` 串」，写机入口是
「`start` 起头 + `cells` + `hd/endCfg/endSt` 尾」。两者差一台「封口机」
（把 `sep` 链改写成 V3 帧、并补尾标记），本卡不构造该机。
-/

namespace PvsNP
namespace ReadToWriteBridge

set_option maxHeartbeats 4000000

open PvsNP.TapeV3
open PvsNP.WriteHeadV3TM
open PvsNP.WriteRewindShift (writeRewindShift initCfg_eq)

/-! ## 1. 两侧配置的显式形态 -/

/-- 读三字段机的**出口**配置（照 `read3Fixed_full` 的末态）。 -/
def exitCfg (k _nq na nq' na' nd : ℕ) (La R : List Γ) : Cfg (Read3Fixed.QF k) Γ :=
  ⟨(Read3Fixed.mkVal k (nq' % 2 ^ k), Read3Fixed.mkVal k (na' % 2 ^ k),
      Read3Fixed.mkVal k (nd % 2 ^ k), Read3Fixed.phDone, Read3Fixed.mkCnt k 0),
    Read3Fixed.pref k na' (some V3Sym.sep)
      (Read3Fixed.pref k nq' (some V3Sym.sep)
        (Read3Fixed.pref k na (some V3Sym.sep) La)),
    some V3Sym.sep,
    Read3Fixed.cellm k nd ++ R⟩

/-- 读三字段机的**入口**配置。 -/
def entryCfg (k nq na : ℕ) (La R : List Γ) (na' : ℕ) : Cfg (Read3Fixed.QF k) Γ :=
  ⟨Read3Fixed.startQf k,
    Read3Fixed.pref k nq (some V3Sym.sep)
      (Read3Fixed.pref k na (some V3Sym.sep) La),
    some V3Sym.sep,
    Read3Fixed.cellm k na' ++ R⟩

/-- `blk` 提升进 `Γ`（不含尾 `sep`）。 -/
def blkm (k n : ℕ) : List Γ := (blk k n).map some

/-- `pref` 反序的闭式：左带反序后 `sep` 与 `blk` 的次序翻正。 -/
theorem pref_rev (k n : ℕ) (l0 : Γ) (L' : List Γ) :
    (Read3Fixed.pref k n l0 L').reverse = L'.reverse ++ [l0] ++ blkm k n := by
  have hA : ((blk k n).reverse.map some).reverse = blkm k n := by
    rw [List.map_reverse, List.reverse_reverse]
    rfl
  show ((blk k n).reverse.map some ++ (l0 :: L')).reverse
      = L'.reverse ++ [l0] ++ blkm k n
  rw [List.reverse_append, hA, List.reverse_cons]

/-- 出口形态与 `read3Fixed_full` 的末态一致（该定理见 `Read3Fixed.lean`）。 -/
theorem exitCfg_eq (k nq na nq' na' nd : ℕ) :
    exitCfg k nq na nq' na' nd
      = fun (La R : List Γ) =>
        ⟨(Read3Fixed.mkVal k (nq' % 2 ^ k), Read3Fixed.mkVal k (na' % 2 ^ k),
            Read3Fixed.mkVal k (nd % 2 ^ k), Read3Fixed.phDone, Read3Fixed.mkCnt k 0),
          Read3Fixed.pref k na' (some V3Sym.sep)
            (Read3Fixed.pref k nq' (some V3Sym.sep)
              (Read3Fixed.pref k na (some V3Sym.sep) La)),
          some V3Sym.sep,
          Read3Fixed.cellm k nd ++ R⟩ := rfl

/-! ## 2. 状态编码桥 -/

/-- 读机状态的三个值槽（`q'`、`a'`、`d`）。 -/
def slotTriple {k : ℕ} (q : Read3Fixed.QF k) : ℕ × ℕ × ℕ :=
  (q.1.val, q.2.1.val, q.2.2.1.val)

/-- **桥 1a**：出口状态的三槽逐字读到 `(q', a', d)`（已按 `2^k` 取模）。 -/
theorem exit_slotTriple (k nq na nq' na' nd : ℕ) (La R : List Γ) :
    slotTriple (exitCfg k nq na nq' na' nd La R).state
      = (nq' % 2 ^ k, na' % 2 ^ k, nd % 2 ^ k) := by
  have h1 : nq' % 2 ^ k < 2 ^ k := Nat.mod_lt _ (pow_pos (by norm_num) k)
  have h2 : na' % 2 ^ k < 2 ^ k := Nat.mod_lt _ (pow_pos (by norm_num) k)
  have h3 : nd % 2 ^ k < 2 ^ k := Nat.mod_lt _ (pow_pos (by norm_num) k)
  simp [slotTriple, exitCfg, Read3Fixed.mkVal_val, h1, h2, h3]

/-- 出口相位 = `phDone`；计数器 = 0。 -/
theorem exit_phase (k nq na nq' na' nd : ℕ) (La R : List Γ) :
    (exitCfg k nq na nq' na' nd La R).state.2.2.2.1 = Read3Fixed.phDone ∧
    (exitCfg k nq na nq' na' nd La R).state.2.2.2.2 = Read3Fixed.mkCnt k 0 :=
  ⟨rfl, rfl⟩

/-- **桥 1b**：状态注水映射：`QF k` 全体 → 写机起始态。 -/
def handoffMap (k : ℕ) :
    Read3Fixed.QF k → ((Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) :=
  fun _ => Sum.inl (Sum.inl (scanS k))

/-- **写机入口状态**（任意 `v`）：`Sum.inl (Sum.inl (scanS k))`。 -/
theorem write_entry_state (k v : ℕ) :
    (writeRewindShift k v).start = Sum.inl (Sum.inl (scanS k)) := rfl

/-- 写机起始态对**头值 `v` 无关**——三连必须随带面走。 -/
theorem write_entry_state_value_free (k v w : ℕ) :
    (writeRewindShift k v).start = (writeRewindShift k w).start := rfl

/-- **桥 1 合成**：读机出口状态注水后恰是写机入口状态，且三槽值可复读。 -/
theorem handoffMap_spec (k v nq na nq' na' nd : ℕ) (La R : List Γ) :
    handoffMap k (exitCfg k nq na nq' na' nd La R).state
        = (writeRewindShift k v).start ∧
    slotTriple (exitCfg k nq na nq' na' nd La R).state
        = (nq' % 2 ^ k, na' % 2 ^ k, nd % 2 ^ k) :=
  ⟨rfl, exit_slotTriple k nq na nq' na' nd La R⟩

/-! ## 3. 带面桥 -/

/-- 带面（左带反序 + 读头格 + 右带）。 -/
def flat {Q : Type} (c : Cfg Q Γ) : List Γ :=
  c.left.reverse ++ c.head :: c.right

/-- **出口带面**：`La` 之后是 `sep` 分隔的 `blk` 串（`q'`、`a'`、`d` 三段），
读头压在最后一格 `sep` 上，右带是 `d` 的 `cell` 尾巴。 -/
theorem read_exit_flat (k nq na nq' na' nd : ℕ) (La R : List Γ) :
    flat (exitCfg k nq na nq' na' nd La R)
      = La.reverse ++ [some V3Sym.sep] ++ blkm k na ++ [some V3Sym.sep] ++
        blkm k nq' ++ [some V3Sym.sep] ++ blkm k na' ++
        some V3Sym.sep :: (Read3Fixed.cellm k nd ++ R) := by
  simp only [flat, exitCfg]
  rw [pref_rev, pref_rev, pref_rev]

/-- **入口带面**：`start` 起头 + `cells` + `posthd` 尾。 -/
theorem write_entry_flat (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ) :
    flat (initCfg k L h R s tail)
      = some V3Sym.start ::
        ((cells k L.reverse).map some ++ ((posthd k h R s).map some ++ tail)) := by
  rw [initCfg_eq]
  simp [flat, PvsNP.WriteHeadV3TM.zc, PvsNP.WriteHeadV3TM.headOpt, prehd]

/-- 入口读头必在 `start` 上。 -/
theorem write_entry_head (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ) :
    (initCfg k L h R s tail).head = some V3Sym.start := by
  rw [initCfg_eq]
  rfl

/-- 出口读头停在 `sep` 上。 -/
theorem read_exit_head (k nq na nq' na' nd : ℕ) (La R : List Γ) :
    (exitCfg k nq na nq' na' nd La R).head = some V3Sym.sep := rfl

/-- **桥 2（否定式）**：两侧读头符号必然不同（`start` ≠ `sep`）。 -/
theorem handoff_heads_ne (k nq na nq' na' nd : ℕ) (La R : List Γ)
    (L : List ℕ) (hw : ℕ) (Rw : List ℕ) (sw : ℕ) (tail : List Γ) :
    (initCfg k L hw Rw sw tail).head ≠ (exitCfg k nq na nq' na' nd La R).head := by
  rw [write_entry_head, read_exit_head]
  intro hh
  cases hh

/-- **交接前提不成立**：`seqTM` 要求的带面三等式无法同时成立。 -/
theorem no_tape_handoff (k nq na nq' na' nd : ℕ) (La R : List Γ)
    (L : List ℕ) (hw : ℕ) (Rw : List ℕ) (sw : ℕ) (tail : List Γ) :
    ¬ ((exitCfg k nq na nq' na' nd La R).left = (initCfg k L hw Rw sw tail).left ∧
       (exitCfg k nq na nq' na' nd La R).head = (initCfg k L hw Rw sw tail).head ∧
       (exitCfg k nq na nq' na' nd La R).right = (initCfg k L hw Rw sw tail).right) := by
  rintro ⟨-, hhead, -⟩
  exact handoff_heads_ne k nq na nq' na' nd La R L hw Rw sw tail hhead.symm

/-! ## 4. 交接点（`Leg` 形结论）

`Leg` 前提拆成两半：
- **状态半**已闭合：`handoffMap`（桥 1）；
- **带面半**未闭合：需要一台「封口机」，做三件事：
  (a) 读头由 `sep` 挪到 `start`（`handoff_heads_ne` 说明现状不同）；
  (b) 前补 `start`、把 `sep` 链改写成 `cells`（`write_entry_flat` 给出目标式）；
  (c) 尾补 `hd · cell k s · endCfg · endSt`（`posthd`）。
  该机不在本卡弹药内，缺口如实记档。
-/

#print axioms pref_rev
#print axioms exit_slotTriple
#print axioms handoffMap_spec
#print axioms read_exit_flat
#print axioms write_entry_flat
#print axioms handoff_heads_ne
#print axioms no_tape_handoff

end ReadToWriteBridge
end PvsNP
