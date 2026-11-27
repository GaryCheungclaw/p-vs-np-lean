import PvsNP.HeadTM4

/-!
# G5k：表项三字段读取机 `read3TM`

表一项 = 三个计数块 `hw^a z hw^b z hw^c z`（`q'`、`g'`、`dir`）。本机器把这一项的
每一个 `hw` 改写成 `o`（`z` 原样），三个块读完（第三块段尾之后）立即停机：

```
输入：cfH 0 L (hw^a z hw^b z hw^c z ++ rest)
输出：cfH 3 (z o^c z o^b z o^a L) rest      -- 停机态 3（accept = reject = 3）
```

改写成 `o` 的理由：下游复制机 `StepWrite.copyRun` 只认 `o` 段。

## 状态（4 个）

`0/1/2` = 正在读第 1/2/3 块；`3` = 停机。块内 `hw` 停留原状态，段尾 `z` 原样右移进下一状态
（第三块尾 `2 → 3` 即停机）。段内符号只有 `hw` 和 `z`，没有歧义。

步数：`(a+1)+(b+1)+(c+1)`。

本文件零 sorry；公理只用 `propext` / `Quot.sound`（`Classical.choice` 未用）。
-/

namespace PvsNP
namespace Read3TM

open PvsNP.HeadTM3

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

/-- 转移：停机态 `3` 不动；`hw` 改写为 `o` 右移、在同块状态；`z` 原样右移、进下一块状态。 -/
def read3δ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 3 then (3, g, Dir.stay)
  else if g = hw then (q, ho, Dir.right)
  else (q + 1, g, Dir.right)

/-- 表项三字段读取机。 -/
def read3TM : TM ℕ ΓH where
  start := 0
  accept := 3
  reject := 3
  blank := hz
  inp := inpB
  δ := read3δ

theorem read3TM_blank : read3TM.blank = hz := rfl

/-! ## 2. 转移引理（逐状态） -/

theorem d0_hw : read3TM.δ 0 hw = (0, ho, Dir.right) := by
  have h : (0 : ℕ) ≠ 3 := by decide
  simp [read3TM, read3δ, h]

theorem d1_hw : read3TM.δ 1 hw = (1, ho, Dir.right) := by
  have h : (1 : ℕ) ≠ 3 := by decide
  simp [read3TM, read3δ, h]

theorem d2_hw : read3TM.δ 2 hw = (2, ho, Dir.right) := by
  have h : (2 : ℕ) ≠ 3 := by decide
  simp [read3TM, read3δ, h]

theorem d0_z : read3TM.δ 0 hz = (1, hz, Dir.right) := by
  have h₀ : (0 : ℕ) ≠ 3 := by decide
  have h₁ : hz ≠ hw := hz_ne_hw
  simp [read3TM, read3δ, h₀, h₁]

theorem d1_z : read3TM.δ 1 hz = (2, hz, Dir.right) := by
  have h₀ : (1 : ℕ) ≠ 3 := by decide
  have h₁ : hz ≠ hw := hz_ne_hw
  simp [read3TM, read3δ, h₀, h₁]

/-- 第三块段尾：写回 `z`、右移、进入停机态。 -/
theorem d1_stop : read3TM.δ 2 hz = (3, hz, Dir.right) := by
  have h₀ : (2 : ℕ) ≠ 3 := by decide
  have h₁ : hz ≠ hw := hz_ne_hw
  simp [read3TM, read3δ, h₀, h₁]

/-- 停机态固定点（任意符号）。 -/
theorem d_halt (g : ΓH) : read3TM.δ 3 g = (3, g, Dir.stay) := by
  simp [read3TM, read3δ]

/-! ## 3. 单步：`hw` 改写 + 段尾 -/

/-- 单步：读头在 `hw` 上，写 `o`、右移、状态不变（`cfH` 口径）。 -/
theorem stepHW (q : ℕ) (hA : q ≠ read3TM.accept) (hR : q ≠ read3TM.reject)
    (hδw : read3TM.δ q hw = (q, ho, Dir.right)) (L u : List ΓH) :
    read3TM.run 1 (cfH q L (hw :: u)) = cfH q (ho :: L) u := by
  rw [cfH_cons, stepGen read3TM q q hw ho Dir.right hA hR hδw L u]
  cases u with
  | nil => simp [TM.move, cfH, read3TM_blank]
  | cons b u' => simp [TM.move, cfH]

/-- 单步：读头在段尾 `z` 上，原样写回、右移、进下一块状态。 -/
theorem stepZ (q : ℕ) (hA : q ≠ read3TM.accept) (hR : q ≠ read3TM.reject)
    (hδz : read3TM.δ q hz = (q + 1, hz, Dir.right)) (L t : List ΓH) :
    read3TM.run 1 (cfH q L (hz :: t)) = cfH (q + 1) (hz :: L) t := by
  rw [cfH_cons]
  exact stepGen_stop read3TM q (q + 1) hz hA hR read3TM_blank hδz L t

/-! ## 4. 扫一个块：`hw^a z` → `o^a z`，步数 `a + 1` -/

/-- **块内扫描**（对 `a` 归纳）：从状态 `q`、左带 `L`、右带 `hw^a z :: t` 出发，
`a + 1` 步后停在下块首格（状态 `q + 1`），左带 `z o^a L`。 -/
theorem scanHW (q : ℕ) (hA : q ≠ read3TM.accept) (hR : q ≠ read3TM.reject)
    (hδw : read3TM.δ q hw = (q, ho, Dir.right))
    (hδz : read3TM.δ q hz = (q + 1, hz, Dir.right)) :
    ∀ (a : ℕ) (L t : List ΓH),
      read3TM.run (a + 1) (cfH q L (List.replicate a hw ++ hz :: t))
        = cfH (q + 1) (hz :: (List.replicate a ho ++ L)) t
  | 0, L, t => by
    show read3TM.run 1 (cfH q L (hz :: t)) = cfH (q + 1) (hz :: L) t
    exact stepZ q hA hR hδz L t
  | a + 1, L, t => by
    have hsplit : List.replicate (a + 1) hw ++ hz :: t
        = hw :: (List.replicate a hw ++ hz :: t) := by
      rw [List.replicate_succ]
      rfl
    rw [hsplit,
      show a + 1 + 1 = 1 + (a + 1) from by omega,
      TM.run_add (M := read3TM) 1 (a + 1),
      stepHW q hA hR hδw L (List.replicate a hw ++ hz :: t),
      scanHW q hA hR hδw hδz a (ho :: L) t,
      rep_cons_append]

/-- 单个块的主交付（起始状态 `0`、结束状态 `1`）。 -/
theorem blockRun (a : ℕ) (L t : List ΓH) :
    read3TM.run (a + 1) (cfH 0 L (List.replicate a hw ++ hz :: t))
      = cfH 1 (hz :: (List.replicate a ho ++ L)) t :=
  scanHW 0 (by decide) (by decide) d0_hw d0_z a L t

/-- 空块也成立（`a = 0`）：读头直接压在段尾上，一步进下一块。 -/
theorem blockRun_zero (L t : List ΓH) :
    read3TM.run 1 (cfH 0 L (hz :: t)) = cfH 1 (hz :: L) t :=
  blockRun 0 L t

/-! ## 5. 形态定义 -/

/-- 输入侧：一项三块 `hw^a z hw^b z hw^c z`。 -/
def hwEntry (a b c : ℕ) : List ΓH :=
  List.replicate a hw ++ hz :: (List.replicate b hw ++ hz :: (List.replicate c hw ++ [hz]))

/-- 输出侧：同一项，`hw` 全变 `o`。 -/
def entry (a b c : ℕ) : List ΓH :=
  List.replicate a ho ++ hz :: (List.replicate b ho ++ hz :: (List.replicate c ho ++ [hz]))

/-- 停机左带（读头往外）。 -/
def out3 (a b c : ℕ) (L : List ΓH) : List ΓH :=
  hz :: (List.replicate c ho ++ hz :: (List.replicate b ho ++ hz :: (List.replicate a ho ++ L)))

theorem hwEntry_append : ∀ (a b c : ℕ) (rest : List ΓH),
    hwEntry a b c ++ rest
      = List.replicate a hw ++ hz ::
          (List.replicate b hw ++ hz :: (List.replicate c hw ++ hz :: rest))
  | 0, b, c, rest => by simp [hwEntry]
  | a + 1, b, c, rest => by
    have hstep : hwEntry (a + 1) b c = hw :: hwEntry a b c := by
      simp [hwEntry, List.replicate_succ]
    rw [hstep, List.cons_append, hwEntry_append a b c rest, List.replicate_succ]
    rfl

/-! ## 6. 主规格 -/

/-- **主规格**：`(a+1)+(b+1)+(c+1)` 步后停机（状态 `3`），左带 `out3 a b c L`，
读头停在 `rest` 首格（`rest = []` 时落在空白格上）。 -/
theorem read3TM_spec (a b c : ℕ) (L rest : List ΓH) :
    read3TM.run ((a + 1) + (b + 1) + (c + 1)) (cfH 0 L (hwEntry a b c ++ rest))
      = cfH 3 (out3 a b c L) rest := by
  rw [hwEntry_append]
  have hAB : (0 : ℕ) ≠ 3 := by decide
  have h1 := scanHW 0 hAB hAB d0_hw d0_z a L
    (List.replicate b hw ++ hz :: (List.replicate c hw ++ hz :: rest))
  have h1' : (1 : ℕ) ≠ 3 := by decide
  have h2 := scanHW 1 h1' h1' d1_hw d1_z b (hz :: (List.replicate a ho ++ L))
    (List.replicate c hw ++ hz :: rest)
  have h2' : (2 : ℕ) ≠ 3 := by decide
  have h3 := scanHW 2 h2' h2' d2_hw d1_stop c
    (hz :: (List.replicate b ho ++ hz :: (List.replicate a ho ++ L))) rest
  rw [show (a + 1) + (b + 1) + (c + 1) = (a + 1) + ((b + 1) + (c + 1)) from by omega,
    TM.run_add (M := read3TM) (a + 1) ((b + 1) + (c + 1)), h1,
    show (0 : ℕ) + 1 = 1 from rfl,
    TM.run_add (M := read3TM) (b + 1) (c + 1), h2,
    show (1 : ℕ) + 1 = 2 from rfl, h3]
  rfl

/-- **整条带子（左→右）**：读头右侧还有内容时，带子 = `L.reverse ++ o^a z o^b z o^c z ++ x :: r`。 -/
theorem read3TM_tape (a b c : ℕ) (L : List ΓH) (x : ΓH) (r : List ΓH) :
    tapeBits (read3TM.run ((a + 1) + (b + 1) + (c + 1))
      (cfH 0 L (hwEntry a b c ++ x :: r))) = L.reverse ++ entry a b c ++ x :: r := by
  rw [read3TM_spec, tapeBits_cons]
  simp [out3, entry, List.reverse_cons, List.reverse_append, List.append_assoc]

/-- 空尾版：读头落在空白格上，带子末尾是 `[hz]`。 -/
theorem read3TM_tape_nil (a b c : ℕ) (L : List ΓH) :
    tapeBits (read3TM.run ((a + 1) + (b + 1) + (c + 1))
      (cfH 0 L (hwEntry a b c))) = L.reverse ++ entry a b c ++ [hz] := by
  rw [show hwEntry a b c = hwEntry a b c ++ ([] : List ΓH) from (List.append_nil _).symm,
    read3TM_spec, tapeBits_nil]
  simp [out3, entry, List.reverse_cons, List.reverse_append, rev_rep, List.append_assoc]

/-- 表项独立版：左带为空时，整条带子就是「输入那一项 `hw` 换 `o`」+ 尾巴。 -/
theorem read3TM_tape_entry (a b c : ℕ) (x : ΓH) (r : List ΓH) :
    tapeBits (read3TM.run ((a + 1) + (b + 1) + (c + 1))
      (cfH 0 [] (hwEntry a b c ++ x :: r))) = entry a b c ++ x :: r := by
  rw [read3TM_tape]
  rfl

/-! ## 7. 具体小例（`decide`） -/

/-- 实例 1：`a=1, b=0, c=1`，空左带、空尾。 -/
example : PvsNP.Read3TM.read3TM.run 5
    (cfH 0 [] [hw, hz, hz, hw, hz]) = cfH 3 [hz, ho, hz, hz, ho] [] := by
  decide

/-- 实例 2：`a=1, b=1, c=0`，左带一格、尾部一格。 -/
example : PvsNP.Read3TM.read3TM.run 5
    (cfH 0 [hz] (hw :: hz :: hw :: hz :: hz :: [hz])) =
      cfH 3 [hz, hz, ho, hz, ho, hz] [hz] := by
  decide

end Read3TM
end PvsNP

#print axioms PvsNP.Read3TM.d0_hw
#print axioms PvsNP.Read3TM.d1_z
#print axioms PvsNP.Read3TM.d1_stop
#print axioms PvsNP.Read3TM.d_halt
#print axioms PvsNP.Read3TM.stepHW
#print axioms PvsNP.Read3TM.scanHW
#print axioms PvsNP.Read3TM.blockRun
#print axioms PvsNP.Read3TM.read3TM_spec
#print axioms PvsNP.Read3TM.read3TM_tape
#print axioms PvsNP.Read3TM.read3TM_tape_nil
#print axioms PvsNP.Read3TM.read3TM_tape_entry
