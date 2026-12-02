import PvsNP.WriteHeadV3TM
import PvsNP.ShiftRightV3TM
import PvsNP.RewindV3TM
import PvsNP.SeqTM

/-!
# L7r：`stepTM` 的 d=+1 半条腿 —— 「写头值 → 右挪头」能不能直接串？

本文件按 `CARD_L7r_写头再挪头.md` 核对：

```
writeThenShiftRight k v := seqTM (writeHeadTM k v) (shiftRightV3TM k)
```

**结论（先说）**：四条 `seqTM` 前提里三条成立，`inp` 那条不成立；更关键是
**读头位置对不上**：`writeHeadTM` 停机时读头压在头值格后的 `sep` 上，
而 `shiftRightV3TM` 的入口要求读头在带子最左的 `start` 上（`.go` 状态右扫找 `hd`）。
所以二连**不能硬串**——需要一台中间机（`rewindV3TM` 恰是现成的）把读头送回 `start`。

## 本文件内容

1. 二连定义 + 四条前提逐条核对（`blank` ✓ / `WF` ✓ / `accept≠reject` ✓ / `inp` ✗）；
2. `runW_zc`：`writeHeadTM` 停机配置的 zipper 显式形态（证出读头落在 `sep`）；
3. `decide` 反例：k=1、v=1 时二连交接后立刻进 `bad`（永不 accept）；
4. 中间机建议签名（`rewindV3TM`，已有）及其入口/出口形状。

零 `sorry`、零新 axiom、零 `native_decide`。
-/

namespace PvsNP
namespace WriteThenShift

open PvsNP.TapeV3
open PvsNP.WriteHeadV3TM

/-! ## 1. 二连定义 -/

/-- 卡片的二连：先写头值，再把头右挪一格（`seqTM` 组合）。 -/
def writeThenShiftRight (k v : ℕ) :
    TM (WriteHeadV3TM.Q k ⊕ ShiftRightV3TM.St) (Option V3Sym) :=
  SeqTM.seqTM (WriteHeadV3TM.writeHeadTM k v) (ShiftRightV3TM.shiftRightV3TM k)

/-! ## 2. 四条前提逐条核对 -/

/-- 前提 1（`blank` 一致）：两边空白都是 `none`。 -/
theorem premise_blank (k v : ℕ) :
    (WriteHeadV3TM.writeHeadTM k v).blank = (ShiftRightV3TM.shiftRightV3TM k).blank := rfl

/-- 前提 2（`WF M₂`）：右挪头机停机态是 `stay` 自环。 -/
theorem premise_wf (k : ℕ) : SeqTM.WF (ShiftRightV3TM.shiftRightV3TM k) :=
  ShiftRightV3TM.shiftRightV3TM_wf k

/-- 前提 3（`accept ≠ reject`）：`acceptS = k+1`、`rejectS = k+2`。 -/
theorem premise_hne (k v : ℕ) :
    (WriteHeadV3TM.writeHeadTM k v).accept ≠ (WriteHeadV3TM.writeHeadTM k v).reject := by
  intro h
  have hv : (WriteHeadV3TM.acceptS k).val = (WriteHeadV3TM.rejectS k).val :=
    congrArg Fin.val h
  simp [WriteHeadV3TM.acceptS, WriteHeadV3TM.rejectS] at hv

/-- 前提 4（`inp` 一致）：**不成立**。写头值机把 `b` 编码成 `some (b 1/0)`，
右挪头机对所有输入给 `none`。给一个显式见证：`true` 处两边不同。 -/
theorem premise_inp_fails (k v : ℕ) :
    (WriteHeadV3TM.writeHeadTM k v).inp ≠ (ShiftRightV3TM.shiftRightV3TM k).inp := by
  intro h
  have h1 := congrFun h true
  simp [WriteHeadV3TM.writeHeadTM, ShiftRightV3TM.shiftRightV3TM,
    ShiftRightV3TM.tm] at h1

/-! ## 3. 写头值机停机配置的显式 zipper 形态 -/

/-- **`writeHeadTM` 停机形态**：`d + 1 + k` 步后（`d = |prehd|`）状态 `acceptS k`，
左带是「已写好的 `bits k v`（反序）· `hd` · 左带格」，读头压在头值格后的 `sep` 上，
右带就是 `sep` 之后的残余。**读头不在 `hd` 上，也不在 `start` 上。** -/
theorem runW_zc (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ) :
    runW k v L h R s tail
      = ⟨acceptS k,
          (bits k v).reverse.map bitSym ++ (some V3Sym.hd :: (prehd k L).reverse.map some),
          some V3Sym.sep, restAfter k R s tail⟩ := by
  have hinit : initCfg k L h R s tail
      = zc k (scanS k) [] ((prehd k L).map some ++ ((posthd k h R s).map some ++ tail)) := by
    show zc k (scanS k) [] ((encodeV3 k ⟨L, h, R, s⟩).map some ++ tail) = _
    rw [encodeV3_eq k L h R s, List.map_append, List.append_assoc]
  have hscan := run_scan k v (scanS k) (by simp) (prehd k L) []
    (some V3Sym.hd :: ((bits k h).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail)))
    (prehd_scan k L)
  rw [List.append_nil] at hscan
  unfold runW
  rw [hinit, posthd_map k h R s tail]
  rw [show (prehd k L).length + 1 + (bits k v).length
      = (prehd k L).length + (1 + (bits k v).length) from by omega,
    TM.run_add (m := (prehd k L).length), hscan]
  have hstep1 : (writeHeadTM k v).run 1
      (zc k (scanS k) ((prehd k L).reverse.map some)
        (some V3Sym.hd :: ((bits k h).map bitSym ++
          (some V3Sym.sep :: restAfter k R s tail))))
      = zc k (writeS k 0 (Nat.zero_le k))
          (some V3Sym.hd :: (prehd k L).reverse.map some)
          ((bits k h).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail)) := by
    simp only [TM.run]
    rw [step_hd (v := v) hk (by simp) _ _]
  rw [TM.run_add (m := 1) (n := (bits k v).length), hstep1]
  have hbits : ∀ j, (hj : j < (bits k v).length) →
      (bits k v)[j]'hj = v / 2 ^ (0 + j) % 2 := by
    intro j hj
    rw [bits_getElem k v j (by simpa [bits_length] using hj)]
    simp
  have hrun := run_write k v 0 (bits k v) (bits k h)
      (some V3Sym.hd :: (prehd k L).reverse.map some)
      (some V3Sym.sep :: restAfter k R s tail) (by simp [bits_length])
      hbits (by simp [bits_length])
  rw [hrun]
  simp only [zc, headOpt, List.tail_cons]
  congr 1
  refine Fin.ext ?_
  rw [WriteHeadV3TM.acceptS]
  simp [bits_length]
  omega

/-- 推论：停机时读头压在 `sep` 上（不是 `hd`，也不是 `start`）。 -/
theorem writeEnd_head_sep (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (s : ℕ) (tail : List Γ) :
    (runW k v L h R s tail).head = some V3Sym.sep := by
  rw [runW_zc k v hk L h R s tail]

/-- 推论：停机时读头不在 `hd` 上。 -/
theorem writeEnd_head_not_hd (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (s : ℕ) (tail : List Γ) :
    (runW k v L h R s tail).head ≠ some V3Sym.hd := by
  rw [writeEnd_head_sep k v hk L h R s tail]
  intro hh
  cases hh

/-- 右挪头机的入口形状（`mkCfg .go`）：读头必须压在 `start` 上、左带为空。 -/
theorem shiftEntry_head (_k : ℕ) (l : List V3Sym) :
    (ShiftRightV3TM.mkCfg ShiftRightV3TM.St.go l).head = l.head?
      ∧ (ShiftRightV3TM.mkCfg ShiftRightV3TM.St.go l).left = [] := by
  cases l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t => exact ⟨rfl, rfl⟩

/-! ## 4. `decide` 反例：k = 1、v = 1 时二连交接即死 -/

/-- 写头值段走 3 步（`|prehd| = 1`、`k = 1`）后读头在 `sep` 上。 -/
example : (runW 1 1 [] 0 [] 0 []).head = some V3Sym.sep := by decide

/-- 二连第 4 步（交接 `stay`）后状态是右挪头机的 `go`，带面读头仍不在 `start`。 -/
example :
    ((writeThenShiftRight 1 1).run 4
        (SeqTM.mapState Sum.inl (initCfg 1 [] 0 [] 0 []))).state
      = Sum.inr ShiftRightV3TM.St.go := by decide

/-- 第 5 步：`go` 读到 `sep`（≠ `start`）⇒ 进 `bad`，二连从此冻在 reject 侧。 -/
example :
    ((writeThenShiftRight 1 1).run 5
        (SeqTM.mapState Sum.inl (initCfg 1 [] 0 [] 0 []))).state
      = Sum.inr ShiftRightV3TM.St.bad := by decide

/-- 再走 3 步还是 `bad`：二连永远到不了 `accept`。 -/
example :
    ((writeThenShiftRight 1 1).run 8
        (SeqTM.mapState Sum.inl (initCfg 1 [] 0 [] 0 []))).state
      = Sum.inr ShiftRightV3TM.St.bad := by decide

/-! ## 5. 建议的中间机（`rewindV3TM`，已在 `PvsNP/RewindV3TM.lean`）

`rewindV3TM : TM RewindV3TM.St (Option V3Sym)`，`start := .go`、`accept := .done`、
`reject := .bad`、`blank := none`。入口要求

```
⟨.go, xs ++ some .start :: M, a, R⟩,  xs 中无 start/none, a ≠ start, a ≠ none
```

恰好是本文件 `runW_zc` 的形态：取 `xs = (bits k v).reverse.map bitSym ++ some .hd ::
(prehd k L).reverse.map some`、`M = []`、`a = some .sep`、`R = restAfter … `。
出口 `⟨.done, [], some .start, xs.reverse ++ a :: R⟩` —— 正是 `shiftRightV3TM` 的
`mkCfg .go` 入口形状。所以 d=+1 分支应写成三连

```
seqTM (seqTM (writeHeadTM k v) rewindV3TM) (shiftRightV3TM k)
```

步数合计 `t₁ + 1 + (|xs| + 2) + 1 + (|L|(k+1) + 4k + 5)`。 -/

/-- 建议签名（供 `stepTM` 接线用）：三连机的类型。 -/
def writeRewindShift (k v : ℕ) :
    TM ((WriteHeadV3TM.Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) (Option V3Sym) :=
  SeqTM.seqTM (SeqTM.seqTM (WriteHeadV3TM.writeHeadTM k v) RewindV3TM.rewindV3TM)
    (ShiftRightV3TM.shiftRightV3TM k)

/-- 三连的前提也齐：`rewindV3TM` 的 `WF`、右侧 `blank` 一致。 -/
theorem writeRewindShift_premises (k v : ℕ) :
    SeqTM.WF RewindV3TM.rewindV3TM
      ∧ (WriteHeadV3TM.writeHeadTM k v).blank = RewindV3TM.rewindV3TM.blank
      ∧ RewindV3TM.rewindV3TM.blank = (ShiftRightV3TM.shiftRightV3TM k).blank :=
  ⟨RewindV3TM.rewindV3_wf, rfl, rfl⟩

/-! ## 6. 公理表 -/

#print axioms PvsNP.WriteThenShift.runW_zc
#print axioms PvsNP.WriteThenShift.writeEnd_head_sep
#print axioms PvsNP.WriteThenShift.premise_hne

end WriteThenShift
end PvsNP
