import PvsNP.Read3Fixed
import PvsNP.Read3Run
import PvsNP.ReadBlkOut
import PvsNP.ReadFieldFull

/-!
# L7cc · 读机组通用 k（审计 + 拼装）

交接卡：`CARD_L7cc_读机组通用.md`。基线 `c21a59e`。

## 审计（5 条，全部「已通用」，零重证）

沿用 `AUDIT_K_GENERAL.md` 第 7–11、34–36 行，逐条核对签名：

1. `Read3Fixed.read3Fixed_q`  —— `hk : 1 ≤ k`，结论 `(M k).run (k+1)`。✅ 通用。
2. `Read3Fixed.read3Fixed_qa` —— `hk : 1 ≤ k`，结论 `(M k).run (3*k+4)`。✅ 通用。
3. `Read3Fixed.read3Fixed_full` —— `hk : 1 ≤ k`，`(M k).run (7*k+10)`，
   三值 `(q',a',d)` 落槽、相位 `phDone`。✅ 通用。
4. `Read3Run.read3_q` —— 旧机 `M3 k`，`hk : 1 ≤ k`，`k+1` 步。✅ 通用。
5. `ReadFieldFull.readFieldV3_run` / `ReadBlkOut.readBlkOut_run` ——
   `hk : 1 ≤ k`，跳段 `N k j + 1`，读块 `k+1`。✅ 通用。

结论：**5/5 已通用，无「钉住」条目，无需重证**。本文件只做闭式记账 +
从入口到三值到位的统一拼装。

## 统一闭式（`∀ k`，`1 ≤ k`）

* 段 1（读 `q'`）   ：`k+1`
* 段 2（读 `a`）    ：`2k+3`（= `3k+4` − `k+1`）
* 段 3（读 `d`）    ：`4k+6`（= `7k+10` − `3k+4`）
* 三字段合计        ：`(k+1)+(2k+3)+(4k+6) = 7k+10`
* 读块 `readBlkOut` ：`k+1`
* 跳段 `skipN`      ：`N k j + 1`，`N k j = j*(k+1)+k`
* 跳段 + 读块       ：`N k j + k + 3`

## 缺口（记录，不硬啃）

`read3FixedTM` 的 `accept` 槽位是 `accQf`（三槽固定 0），而 `phDone` 末态带
真实三值，故**末态并不 `halted`**；「三值到位且停机」需要下游改写 accept
状态（值不可能塞进固定 0 的 `accQf`）。本文件只证「三值到位」并给出
`¬ halted` 判据。
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace ReadGroupGeneral

open PvsNP.TapeV3

/-! ## 1. 步数闭式（纯算术） -/

/-- 段 1：读 `q'`。 -/
def stepsReadQ (k : ℕ) : ℕ := k + 1

/-- 段 2：读 `a`（`3k+4` 减去段 1）。 -/
def stepsSeg2 (k : ℕ) : ℕ := 2 * k + 3

/-- 段 3：读 `d`（`7k+10` 减去前两段）。 -/
def stepsSeg3 (k : ℕ) : ℕ := 4 * k + 6

/-- 三字段总步数。 -/
def stepsReadAll (k : ℕ) : ℕ := 7 * k + 10

/-- 读一块的步数。 -/
def stepsReadBlk (k : ℕ) : ℕ := k + 1

/-- 跳段 `j` 块、每块 `k+1` 格后的步数。 -/
def stepsSkip (k j : ℕ) : ℕ := ReadFieldFull.N k j + 1

/-- 跳段 + 读块的合计步数。 -/
def stepsReadField (k j : ℕ) : ℕ := ReadFieldFull.N k j + k + 3

theorem stepsReadAll_decomp (k : ℕ) :
    stepsReadAll k = stepsReadQ k + stepsSeg2 k + stepsSeg3 k := by
  simp [stepsReadAll, stepsReadQ, stepsSeg2, stepsSeg3]
  ring

theorem stepsReadField_decomp (k j : ℕ) :
    stepsReadField k j = stepsSkip k j + 1 + stepsReadBlk k := by
  simp [stepsReadField, stepsSkip, stepsReadBlk, ReadFieldFull.N]
  ring

/-- 段和与两段闭式一致：`(k+1) + (2k+3) = 3k+4`。 -/
theorem seg12_eq (k : ℕ) : stepsReadQ k + stepsSeg2 k = 3 * k + 4 := by
  simp [stepsReadQ, stepsSeg2]; ring

/-- 两段与三段闭式一致：`(3k+4) + (4k+6) = 7k+10`。 -/
theorem seg123_eq (k : ℕ) : stepsReadQ k + stepsSeg2 k + stepsSeg3 k = 7 * k + 10 := by
  simp [stepsReadQ, stepsSeg2, stepsSeg3]; ring

/-! ## 2. 通用重述（`∀ k`，均直接引用，零重证） -/

/-- 读块：`k+1` 步，`∀ k`。 -/
theorem read_blk_general (k n : ℕ) (hk : 1 ≤ k) (l0 : ReadBlkOut.Γ)
    (L' R : List ReadBlkOut.Γ) :
    (ReadBlkOut.readBlkOutTM k).run (stepsReadBlk k)
        ⟨ReadBlkOut.startS k,
          (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = ⟨ReadBlkOut.mkQ k (n % 2 ^ k), L', l0,
          (blk k n).map some ++ (some V3Sym.sep :: R)⟩ := by
  simpa [stepsReadBlk] using ReadBlkOut.readBlkOut_run k n hk l0 L' R

/-- 三字段全通：`7k+10` 步，三值落槽、`phDone`，`∀ k`。 -/
theorem read_all_general (k na nq' na' nd : ℕ) (hk : 1 ≤ k)
    (La R : List Read3Fixed.Γ) :
    (Read3Fixed.M k).run (stepsReadAll k)
        ⟨Read3Fixed.startQf k,
          Read3Fixed.pref k nq' (some V3Sym.sep)
            (Read3Fixed.pref k na (some V3Sym.sep) La),
          some V3Sym.sep,
          Read3Fixed.cellm k na' ++ (Read3Fixed.cellm k nd ++ R)⟩
      = ⟨(Read3Fixed.mkVal k (nq' % 2 ^ k), Read3Fixed.mkVal k (na' % 2 ^ k),
            Read3Fixed.mkVal k (nd % 2 ^ k), Read3Fixed.phDone, Read3Fixed.mkCnt k 0),
          Read3Fixed.pref k na' (some V3Sym.sep) (Read3Fixed.pref k nq' (some V3Sym.sep)
            (Read3Fixed.pref k na (some V3Sym.sep) La)),
          some V3Sym.sep,
          Read3Fixed.cellm k nd ++ R⟩ := by
  simpa [stepsReadAll] using Read3Fixed.read3Fixed_full k 0 na nq' na' nd hk La R

/-- 入口态：`startQf`，三槽 0、`phReadQ`、计数 0。 -/
theorem read_all_entry (k : ℕ) :
    Read3Fixed.startQf k
      = (Read3Fixed.mkVal k 0, Read3Fixed.mkVal k 0, Read3Fixed.mkVal k 0,
          Read3Fixed.phReadQ, Read3Fixed.mkCnt k 0) := rfl

/-- 末态三值（投影）：`q'`、`a'`、`d` 全到位。 -/
theorem read_all_values (k na nq' na' nd : ℕ) (hk : 1 ≤ k)
    (La R : List Read3Fixed.Γ) :
    ((Read3Fixed.M k).run (stepsReadAll k)
        ⟨Read3Fixed.startQf k,
          Read3Fixed.pref k nq' (some V3Sym.sep)
            (Read3Fixed.pref k na (some V3Sym.sep) La),
          some V3Sym.sep,
          Read3Fixed.cellm k na' ++ (Read3Fixed.cellm k nd ++ R)⟩).state
      = (Read3Fixed.mkVal k (nq' % 2 ^ k), Read3Fixed.mkVal k (na' % 2 ^ k),
          Read3Fixed.mkVal k (nd % 2 ^ k), Read3Fixed.phDone, Read3Fixed.mkCnt k 0) := by
  rw [read_all_general k na nq' na' nd hk La R]

/-- 末态头停在 `a'` 格的 `sep`、左带是三段 `pref`：读三字段不改内容。 -/
theorem read_all_head (k na nq' na' nd : ℕ) (hk : 1 ≤ k)
    (La R : List Read3Fixed.Γ) :
    ((Read3Fixed.M k).run (stepsReadAll k)
        ⟨Read3Fixed.startQf k,
          Read3Fixed.pref k nq' (some V3Sym.sep)
            (Read3Fixed.pref k na (some V3Sym.sep) La),
          some V3Sym.sep,
          Read3Fixed.cellm k na' ++ (Read3Fixed.cellm k nd ++ R)⟩).head
      = some V3Sym.sep := by
  rw [read_all_general k na nq' na' nd hk La R]

/-! ## 3. 停机缺口：`phDone` 末态不带 `accept` -/

/-- 若 `q' % 2^k ≠ 0`，`phDone` 末态**不是** accept 态，故不停机。 -/
theorem read_all_not_halted (k na nq' na' nd : ℕ) (hk : 1 ≤ k)
    (hq : nq' % 2 ^ k ≠ 0) (La R : List Read3Fixed.Γ) :
    ¬ (Read3Fixed.M k).halted
        ((Read3Fixed.M k).run (stepsReadAll k)
          ⟨Read3Fixed.startQf k,
            Read3Fixed.pref k nq' (some V3Sym.sep)
              (Read3Fixed.pref k na (some V3Sym.sep) La),
            some V3Sym.sep,
            Read3Fixed.cellm k na' ++ (Read3Fixed.cellm k nd ++ R)⟩) := by
  intro h
  rw [read_all_general k na nq' na' nd hk La R] at h
  rcases h with h | h
  · have hv := congrArg (fun q : Read3Fixed.QF k => (q.1).val) h
    simp [Read3Fixed.M, Read3Fixed.read3FixedTM, Read3Fixed.accQf,
      Read3Fixed.mkVal, Read3Fields.mkVal] at hv
    exact hq hv
  · have hp := congrArg (fun q : Read3Fixed.QF k => (q.2.2.2.1).val) h
    simp [Read3Fixed.M, Read3Fixed.read3FixedTM, Read3Fixed.rejQf,
      Read3Fixed.phDone, Read3Fields.phDone,
      Read3Fixed.phBad, Read3Fields.phBad] at hp

end ReadGroupGeneral
end PvsNP
