import PvsNP.ScanLoopLegs
import PvsNP.ScanMatchV3
import PvsNP.MatchScanFull

/-!
# L7az · `roundFull` 的朝向桥（或反向回卷机规格）

交接卡：`CARD_L7az_朝向桥.md`。缺口（`131ef70`）：

> `roundTM` 落空收在项内（`sep` 在左），`rewindTM` 入口朝向相反，
> 需先证「reject 配置 ⇄ 回卷入口」桥接条。

## 本文件结论（先看这里）

1. **第一块不符（`q' ≠ q`）**：落空配置头部停在 `a` 块首格，`sep` 就在**左**邻
   （`left = (bitsHi k a).tail ++ l`）—— 与 `rewindToSep_run` 入口形状
   `left = p ++ (sep :: rest)` **逐字相同**（`p = (bitsHi k a).tail`, `rest = l`）。
   ⇒ **桥通**：`(bitsHi k a).tail.length + 2` 步回到该项首 `sep`。
2. **第二块不符（`a' ≠ a`）**：落空配置是 `⟨rejectS k, l, none, sep :: …⟩`
   —— 读头被 `Dir.left` 推出项外落在**空白**上，`sep` 在**右**侧。
   ⇒ 朝向**真的相反**，`rewindTM`（一路左走找 `sep`）**永远找不到**。
   需要的是一台**反向回卷机** `rewindRTM`（规格与本文件实装见 §3）：
   2 态、`2` 步、落点在项首 `sep` 上。
3. 因此 `roundFull = seqTM (seqTM roundTM rewindTM) …` **不能**无条件拼上：
   两种落空的落点朝向不同，而 `rejectS` 状态**不区分**是哪块不符（同一个 `rejectS k`），
   组合机无法在状态里分辨该走哪条回卷腿。要么加一台「首步看头」的归一机，
   要么把 `roundFull` 的定义扩成带分支的两台（本文件只交桥/规格，不改机器定义）。

判据：零 `sorry` / `admit` / 新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace RoundFullBridge

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.ScanLoopLegs

/-! ## 1. 落空配置（配置级，逐字）

`matchScan_reject_q` / `matchScan_reject_a` 只给了 `.state`；这里把同一串
`h1/h2/h3` 的等式重新拼成**整条配置**，供桥接使用。 -/

/-- **第一块不符的落空配置**：头在 `a` 块首格，左邻 `(bitsHi k a).tail`、`sep` 压在最左。 -/
theorem matchScan_reject_q_cfg {k q q' a : ℕ} (_hq : q < 2 ^ k) (hq' : q' < 2 ^ k)
    (ha : a < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : q' ≠ q) :
    (MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run (k + 2)
        (MatchScanTM.zc k (MatchScanTM.keyS k q a hkey) (MatchScanTM.entry k q' a) [])
      = MatchScanTM.zc k (MatchScanTM.rejectS k)
          (MatchScanTM.bitsHi k a ++ [some V3Sym.sep])
          (some V3Sym.sep :: ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep])) := by
  have h1 := MatchScanFull.matchScan_step_entry k q q' a a hkey
  have h2 : (MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run k
      (MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) 0)
        (MatchScanTM.bitsHi k q' ++ (some V3Sym.sep :: (MatchScanTM.bitsHi k a ++ [some V3Sym.sep])))
        [some V3Sym.sep])
    = MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) q')
        (some V3Sym.sep :: (MatchScanTM.bitsHi k a ++ [some V3Sym.sep]))
        ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep]) := by
    have h := MatchScanFull.matchScan_step_block (k := k) (n0 := MatchScanTM.keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 0 (by simp) q' hq'
      (some V3Sym.sep :: (MatchScanTM.bitsHi k a ++ [some V3Sym.sep])) [some V3Sym.sep]
    simp only [MatchScanFull.scanS_zero_add] at h
    exact h
  have h3 : (MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run 1
      (MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) q')
        (some V3Sym.sep :: (MatchScanTM.bitsHi k a ++ [some V3Sym.sep]))
        ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep]))
    = MatchScanTM.zc k (MatchScanTM.rejectS k) (MatchScanTM.bitsHi k a ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep])) := by
    rw [MatchScanFull.run_one]
    simpa using MatchScanFull.step_sep0_miss hkey hq'
      (by rw [MatchScanFull.key_div k q a ha]; exact fun h => hne h.symm)
      (MatchScanTM.bitsHi k a ++ [some V3Sym.sep])
      ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep])
  simp only [show k + 2 = 1 + (k + 1) from by ring, TM.run_add, h1, h2, h3]

/-- **第二块不符的落空配置**：头被推到项外**空白**，整项在右侧（`sep` 在右）。 -/
theorem matchScan_reject_a_cfg {k q a a' : ℕ} (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : a' ≠ a) :
    (MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run (2 * k + 3)
        (MatchScanTM.zc k (MatchScanTM.keyS k q a hkey) (MatchScanTM.entry k q a') [])
      = MatchScanTM.zc k (MatchScanTM.rejectS k) []
          (some V3Sym.sep :: ((bits k a').map MatchScanTM.bitSym
            ++ (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep])))) := by
  have h1 := MatchScanFull.matchScan_step_entry k q q a a' hkey
  have h2 : (MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run k
      (MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) 0)
        (MatchScanTM.bitsHi k q ++ (some V3Sym.sep :: (MatchScanTM.bitsHi k a' ++ [some V3Sym.sep])))
        [some V3Sym.sep])
    = MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) q)
        (some V3Sym.sep :: (MatchScanTM.bitsHi k a' ++ [some V3Sym.sep]))
        ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep]) := by
    have h := MatchScanFull.matchScan_step_block (k := k) (n0 := MatchScanTM.keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 0 (by simp) q hq
      (some V3Sym.sep :: (MatchScanTM.bitsHi k a' ++ [some V3Sym.sep])) [some V3Sym.sep]
    simp only [MatchScanFull.scanS_zero_add] at h
    exact h
  have h3 : (MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run 1
      (MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) q)
        (some V3Sym.sep :: (MatchScanTM.bitsHi k a' ++ [some V3Sym.sep]))
        ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep]))
    = MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) (2 ^ k))
        (MatchScanTM.bitsHi k a' ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep])) := by
    rw [MatchScanFull.run_one]
    simpa using MatchScanFull.step_sep0_hit hkey hq (MatchScanFull.key_div k q a ha)
      (MatchScanTM.bitsHi k a' ++ [some V3Sym.sep])
      ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep])
  have h4 : (MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run k
      (MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) (2 ^ k))
        (MatchScanTM.bitsHi k a' ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep])))
    = MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a'))
        [some V3Sym.sep]
        ((bits k a').map MatchScanTM.bitSym
          ++ (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep]))) := by
    have h := MatchScanFull.matchScan_step_block (k := k) (n0 := MatchScanTM.keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 1
      (by rw [one_mul, Nat.add_zero]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega))
      a' ha' [some V3Sym.sep]
      (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep]))
    simp only [MatchScanFull.scanS_one_zero] at h
    exact h
  have h5 : (MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run 1
      (MatchScanTM.zc k (MatchScanTM.scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a'))
        [some V3Sym.sep]
        ((bits k a').map MatchScanTM.bitSym
          ++ (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep]))))
    = MatchScanTM.zc k (MatchScanTM.rejectS k) []
        (some V3Sym.sep :: ((bits k a').map MatchScanTM.bitSym
          ++ (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep])))) := by
    have hst : MatchScanTM.scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a')
        = MatchScanTM.scanS k (q * 2 ^ k + a) (2 ^ k + a') := by
      apply MatchScanFull.scanS_inj hkey
      · have : 2 ^ k + a' < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have he : 1 * 2 ^ k + a' = 2 ^ k + a' := by ring
        rw [he]; exact this
      · have : 2 ^ k + a' < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        exact this
      · ring
    rw [hst, MatchScanFull.run_one]
    simpa using MatchScanFull.step_sep1_miss (k := k) (n0 := MatchScanTM.keyS k q a hkey) hkey ha'
      (by rw [MatchScanFull.key_mod k q a ha]; exact fun h => hne h.symm)
      [] ((bits k a').map MatchScanTM.bitSym
            ++ (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep])))
  simp only [show 2 * k + 3 = 1 + (2 * k + 2) from by ring, TM.run_add, h1,
    show 2 * k + 2 = k + (k + 2) from by ring, h2,
    show k + 2 = 1 + (k + 1) from by ring, h3, h4, h5]

/-! ## 2. 桥：块块符号都不是 `sep` ⇒ `rewindTM` 能停在项首 `sep` -/

/-- `bitsHi` 里全是位符号（≠ `sep`）。 -/
theorem bitsHi_ne_sep (k v : ℕ) : ∀ x ∈ MatchScanTM.bitsHi k v, x ≠ some V3Sym.sep := by
  intro x hx
  simp only [MatchScanTM.bitsHi, List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  simp [MatchScanTM.bitSym]

/-- `bitsHi` 的表头（若有）是位符号，绝不为 `sep`。 -/
theorem headOpt_bitsHi_ne_sep (k v : ℕ) :
    MatchScanTM.headOpt (MatchScanTM.bitsHi k v) ≠ some V3Sym.sep := by
  cases hb : MatchScanTM.bitsHi k v with
  | nil => simp [MatchScanTM.headOpt]
  | cons x xs =>
      have hx : x ∈ MatchScanTM.bitsHi k v := by rw [hb]; simp
      have h := bitsHi_ne_sep k v x hx
      simpa [MatchScanTM.headOpt] using h

/-- **朝向桥（第一块不符）**：从 `rejectS` 落空配置（头在 `a` 块首格、`sep` 在左端）
出发，`rewindTM` 走 `(bitsHi k a).tail.length + 2` 步（`k ≥ 1` 时 = `k+1`）
停在**该项首 `sep`** 上，整项交到右侧。 -/
theorem bridge_miss_q (k q' a : ℕ) (l : List ScanLoopLegs.Γ) :
    (ScanLoopLegs.rewindTM).run ((MatchScanTM.bitsHi k a).tail.length + 2)
        ⟨ScanLoopLegs.goS,
          (MatchScanTM.bitsHi k a).tail ++ (some V3Sym.sep :: l),
          MatchScanTM.headOpt (MatchScanTM.bitsHi k a),
          some V3Sym.sep :: ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep])⟩
      = ⟨ScanLoopLegs.stopS, l, some V3Sym.sep,
          (MatchScanTM.bitsHi k a).tail.reverse
            ++ (MatchScanTM.headOpt (MatchScanTM.bitsHi k a)
                :: (some V3Sym.sep :: ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep])))⟩ :=
  ScanLoopLegs.rewindToSep_run (MatchScanTM.bitsHi k a).tail l
    (MatchScanTM.headOpt (MatchScanTM.bitsHi k a)) _
    (headOpt_bitsHi_ne_sep k a)
    (fun x hx => bitsHi_ne_sep k a x (List.mem_of_mem_tail hx))

/-- 桥后的步数（`k ≥ 1`）：`(k-1)+2 = k+1`。 -/
theorem bridge_miss_q_steps {k : ℕ} (hk : 1 ≤ k) (_q' : ℕ) (a : ℕ) :
    (MatchScanTM.bitsHi k a).tail.length + 2 = k + 1 := by
  have hlen : (MatchScanTM.bitsHi k a).length = k := by
    simp [MatchScanTM.bitsHi, bits_length]
  cases hb : MatchScanTM.bitsHi k a with
  | nil => simp [hb] at hlen; omega
  | cons x xs => simp [hb] at hlen ⊢; omega

/-! ## 3. 反向回卷机：`rewindTM` 的镜像（第二块不符要用）

第二块不符落空在 `⟨rejectS k, l, none, sep :: …⟩`：`sep` 在**右**、左带是外层 `l`。
一路左走的 `rewindTM` 在这里永远找不到 `sep`。规格：

* 状态 2 个（`goS` 走 / `stopS` 停，`accept = reject = stopS`）；
* `δ goS none = (goS, none, right)`（空白上右移），`δ goS sep = (stopS, sep, stay)`；
* 从落空配置走 **2 步**，停在**项首 `sep`** 上，左带得 `none :: l`、右带得项尾。
-/

/-- 右走版单步表。 -/
def rwRδ (q : RSt) (a : ScanLoopLegs.Γ) : RSt × ScanLoopLegs.Γ × Dir :=
  if (q : ℕ) = 0 then
    (if a = some V3Sym.sep then (stopS, a, Dir.stay) else (goS, a, Dir.right))
  else (stopS, a, Dir.stay)

/-- **反向回卷机**：一路右走，踩到 `sep` 停住（`rewindTM` 的镜像）。 -/
def rewindRTM : TM RSt ScanLoopLegs.Γ where
  start := goS
  accept := stopS
  reject := stopS
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := rwRδ

theorem not_halted_goS_R (l : List ScanLoopLegs.Γ) (a : ScanLoopLegs.Γ) (r : List ScanLoopLegs.Γ) :
    ¬ (rewindRTM).halted ⟨goS, l, a, r⟩ := by
  rintro (h | h) <;> exact goS_ne_stopS h

/-- 空白上右移一格（`a ≠ sep`）。 -/
theorem step_R_move {a : ScanLoopLegs.Γ} (ha : a ≠ some V3Sym.sep) (l r : List ScanLoopLegs.Γ) :
    (rewindRTM).step ⟨goS, l, a, r⟩ = ⟨goS, a :: l, r.headD none, r.tail⟩ := by
  have hδ : (rewindRTM).δ goS a = (goS, a, Dir.right) := by
    simp [rewindRTM, rwRδ, goS, stopS, ha]
  rw [TM.step, ite_eq_right (not_halted_goS_R l a r), hδ]
  cases r <;> simp [TM.move, rewindRTM]

/-- 踩到 `sep`：停住。 -/
theorem step_R_on_sep (l r : List ScanLoopLegs.Γ) :
    (rewindRTM).step ⟨goS, l, some V3Sym.sep, r⟩
      = ⟨stopS, l, some V3Sym.sep, r⟩ := by
  have hδ : (rewindRTM).δ goS (some V3Sym.sep) = (stopS, some V3Sym.sep, Dir.stay) := by
    simp [rewindRTM, rwRδ, goS, stopS]
  rw [TM.step, ite_eq_right (not_halted_goS_R l _ r), hδ]
  rfl

/-- **反向回卷腿**：从 `⟨goS, l, none, sep :: rest⟩`（第二块不符的落空形状）走 2 步，
停在该 `sep` 上，整项留在右侧。 -/
theorem rewindR_run (l rest : List ScanLoopLegs.Γ) :
    (rewindRTM).run 2 ⟨goS, l, none, some V3Sym.sep :: rest⟩
      = ⟨stopS, none :: l, some V3Sym.sep, rest⟩ := by
  show (rewindRTM).run (1 + 1) ⟨goS, l, none, some V3Sym.sep :: rest⟩ = _
  rw [TM.run_add,
    show (rewindRTM).run 1 ⟨goS, l, none, some V3Sym.sep :: rest⟩
      = (rewindRTM).step ⟨goS, l, none, some V3Sym.sep :: rest⟩ from rfl]
  have h1 : (rewindRTM).step ⟨goS, l, none, some V3Sym.sep :: rest⟩
      = ⟨goS, none :: l, some V3Sym.sep, rest⟩ := by
    simpa using step_R_move (by simp) l (some V3Sym.sep :: rest)
  rw [h1,
    show (rewindRTM).run 1 ⟨goS, none :: l, some V3Sym.sep, rest⟩
      = (rewindRTM).step ⟨goS, none :: l, some V3Sym.sep, rest⟩ from rfl,
    step_R_on_sep]

/-- 同一形状在 `rewindTM`（左走）上**卡死**的写实：左带为空、头是空白时，
`rewindTM` 永远停在 `goS`、`sep` 永远在右边（取 1 步示范；任意步同形归纳）。 -/
theorem rewind_left_stuck_one (rest : List ScanLoopLegs.Γ) :
    (ScanLoopLegs.rewindTM).step ⟨ScanLoopLegs.goS, [], none, some V3Sym.sep :: rest⟩
      = ⟨ScanLoopLegs.goS, [], none, none :: (some V3Sym.sep :: rest)⟩ := by
  have hδ : (ScanLoopLegs.rewindTM).δ ScanLoopLegs.goS none
      = (ScanLoopLegs.goS, none, Dir.left) := by
    simp [ScanLoopLegs.rewindTM, ScanLoopLegs.rwδ, ScanLoopLegs.goS, ScanLoopLegs.stopS]
  rw [TM.step, ite_eq_right (ScanLoopLegs.not_halted_goS [] none _), hδ]
  rfl

end RoundFullBridge
end PvsNP

/-! ## 4. 公理体检 -/

#print axioms PvsNP.RoundFullBridge.matchScan_reject_q_cfg
#print axioms PvsNP.RoundFullBridge.matchScan_reject_a_cfg
#print axioms PvsNP.RoundFullBridge.bridge_miss_q
#print axioms PvsNP.RoundFullBridge.bridge_miss_q_steps
#print axioms PvsNP.RoundFullBridge.rewindR_run
#print axioms PvsNP.RoundFullBridge.rewind_left_stuck_one
