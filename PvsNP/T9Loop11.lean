import PvsNP.T9Loop10

/-!
# T9 · 第十一批：收口机（`closeFixTM`）

## 起点

`T9Loop10` 的 `loopBackTM = loopTM ▸ backTM`，出口带子（右文，`backOut_right_form`）：

```
M.tail ++ [s] ++ K ++ BLK ++ (s :: (encU k ++ R6))
M = encCellW W m   K = encCellW W k   BLK = seamB W A a k = encCellsW W (A ++ [(a,false),(k,true)])
```

`oneStepIn W m m k a k A L R6` 的入口（`oneStepIn_right_form`）：

```
M.tail ++ [s] ++ M ++ encCellsW W (A ++ [(a,true),(k,false)]) ++ (s :: (encU k ++ R6))
```

逐位差异见 §1（`#eval`）：只有三处——镜像格内容、格块倒数第二格旗标、格块末格旗标。

## 结论

`closeFix_run`：从 `backOut` 的出口起，`closeFixTM` 跑

```
cfT W A a k = (W+1) + (W + (|BLK| + (W-k-1 + (1 + (W+k-a-1 + (1 + (|BLK|+a+1)))))))
             = cA1 + (cA2 + (cA3 + (cA4 + (1 + (cA6 + (1 + cA8))))))
```

步（八段直线：右走 `M++[s]` │ 右走用 `M` 覆写 `K` │ 右走格块 │ 左走末格尾巴+旗标 │ 翻 `x→z`
│ 左走倒数第二格尾巴+旗标 │ 翻 `z→x` │ 左走回位置 0），左文 / 头 / 右文**逐字**等于
`oneStepIn W m m k a k A L R6` 的入口（`cfR8_eq` 收右文，`cfL7_eqS8` 收左文，`P8` 收头）。
§2b 的三组 `#eval` 先把这条恒等式在具体参数上逐位对过。零 `sorry`。
-/

namespace PvsNP
namespace T9J

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.T9G (seamN seamB seamB_length)
open PvsNP.StepPhase (encCellsW_append encCellsW_length encHeadW_length)
open PvsNP.T9H (loopTM loopIn loopOut loopSteps)
open PvsNP.T9I (loopBackTM loopBackIn loopBackOut loopBackSteps backOut backOut_right_form)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-! ## 1. 差异表（`#eval` 逐位） -/

section Eval

-- 取 W=5, A=[], a=3, k=1, m=2, q=1, v=2, L=[], R6=[]
-- (a) 出口带子（`backOut`）与 `oneStepIn`（q'=2,m'=2,k'=1,a'=3,v'=2）逐位比
#eval ((backOut 5 1 2 1 3 2 [] [] []).right.zip
        (PvsNP.StepB.oneStepIn 5 2 2 1 3 2 [] [] []).right).map (fun p => p.1 == p.2)
#eval ((backOut 5 1 2 1 3 2 [] [] []).right.zip
        (PvsNP.StepB.oneStepIn 5 2 2 1 3 2 [] [] []).right).findIdx? (fun p => p.1 != p.2)
#eval ((backOut 5 1 2 1 3 2 [] [] []).right.length,
        (PvsNP.StepB.oneStepIn 5 2 2 1 3 2 [] [] []).right.length)
-- (b) 语义正确的入口参数：q'=m, m'=m, k'=k, A'=A, a'=a, v'=k
#eval ((backOut 5 1 2 1 3 2 [] [] []).right.zip
        (PvsNP.StepB.oneStepIn 5 2 2 1 3 1 [] [] []).right).map (fun p => p.1 == p.2)
#eval ((backOut 6 3 1 1 4 2 [(1,false)] [] []).right.zip
        (PvsNP.StepB.oneStepIn 6 1 1 1 4 1 [(1,false)] [] []).right).map (fun p => p.1 == p.2)

end Eval

/-! ## 2. 调度：8 段直线（状态 = 剩余步数） -/

/-- 格块 `BLK` 的长度（常数，机器可以硬编码）。 -/
def cfB (W : ℕ) (A : List (ℕ × Bool)) : ℕ := (A.length + 2) * W

/-- 段 1 长度：走过 `M ++ [s]`。 -/
def cA1 (W : ℕ) : ℕ := W + 1
/-- 段 2 长度：用 `M` 覆写 `K`。 -/
def cA2 (W : ℕ) : ℕ := W
/-- 段 3 长度：走过格块。 -/
def cA3 (W : ℕ) (A : List (ℕ × Bool)) : ℕ := cfB W A
/-- 段 4 长度：左走到末格旗标。 -/
def cA4 (W k : ℕ) : ℕ := W - (k + 1)
/-- 段 6 长度：左走到倒数第二格旗标。 -/
def cA6 (W a k : ℕ) : ℕ := W + k - a - 1
/-- 段 8 长度：左走回位置 0。 -/
def cA8 (W : ℕ) (A : List (ℕ × Bool)) (a : ℕ) : ℕ := cfB W A + a + 1

/-- 段 2 开始时还剩下的步数（= 段 2..8 之和）。 -/
def e1 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ :=
  cA2 W + (cA3 W A + (cA4 W k + (1 + (cA6 W a k + (1 + cA8 W A a)))))
/-- 段 3 开始时还剩下的步数。 -/
def e2 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ :=
  cA3 W A + (cA4 W k + (1 + (cA6 W a k + (1 + cA8 W A a))))
/-- 段 4 开始时还剩下的步数。 -/
def e3 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ :=
  cA4 W k + (1 + (cA6 W a k + (1 + cA8 W A a)))
/-- 段 5 开始时还剩下的步数。 -/
def e4 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ :=
  1 + (cA6 W a k + (1 + cA8 W A a))
/-- 段 6 开始时还剩下的步数。 -/
def e5 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ := cA6 W a k + (1 + cA8 W A a)
/-- 段 7 开始时还剩下的步数。 -/
def e6 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ := 1 + cA8 W A a
/-- 段 8 开始时还剩下的步数。 -/
def e7 (W : ℕ) (A : List (ℕ × Bool)) (a : ℕ) : ℕ := cA8 W A a

/-- 总步数。 -/
def cfT (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ := cA1 W + e1 W A a k

/-- 一步的动作：只按剩余步数分段。 -/
def cfδ (W : ℕ) (A : List (ℕ × Bool)) (a k m : ℕ) (c : ℕ) (g : ΓL) : ℕ × ΓL × Dir :=
  if e1 W A a k < c then (c - 1, g, Dir.right)
  else if e2 W A a k < c then (c - 1, (encCellW W m).getD (e1 W A a k - c) w, Dir.right)
  else if e3 W A a k < c then (c - 1, g, Dir.right)
  else if e4 W A a k < c then (c - 1, g, Dir.left)
  else if e5 W A a k < c then (c - 1, z, Dir.left)
  else if e6 W A a k < c then (c - 1, g, Dir.left)
  else if e7 W A a < c then (c - 1, x, Dir.left)
  else if 0 < c then (c - 1, g, Dir.left)
  else (0, g, Dir.stay)

/-- **收口机**：`accept = reject = 0`，状态就是剩余步数。 -/
def closeFixTM (W : ℕ) (A : List (ℕ × Bool)) (a k m : ℕ) : TM ℕ ΓL where
  start := cfT W A a k
  accept := 0
  reject := 0
  blank := z
  inp := fun _ => o
  δ := cfδ W A a k m

/-! ### 收口机 vs `oneStepIn`：两组参数逐字比对（`#eval`） -/

/-- 收口机从 `backOut` 的出口跑 `cfT` 步。 -/
def cfRun (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg ℕ ΓL :=
  (closeFixTM W A a k m).run (cfT W A a k)
    ⟨cfT W A a k, (backOut W q m k a v A L R6).left, (backOut W q m k a v A L R6).head,
      (backOut W q m k a v A L R6).right⟩

-- 第 1 组：W=5, A=[], a=3, k=1, m=2（q=1, v=2, L=[], R6=[]）
#eval ((cfRun 5 1 2 1 3 2 [] [] []).left
        == (PvsNP.StepB.oneStepIn 5 2 2 1 3 1 [] [] []).left,
      (cfRun 5 1 2 1 3 2 [] [] []).head
        == (PvsNP.StepB.oneStepIn 5 2 2 1 3 1 [] [] []).head,
      (cfRun 5 1 2 1 3 2 [] [] []).right
        == (PvsNP.StepB.oneStepIn 5 2 2 1 3 1 [] [] []).right)
-- 第 2 组：W=6, A=[(1,false)], a=4, k=1, m=3（q=1, v=2, L=[], R6=[]）
#eval ((cfRun 6 1 3 1 4 2 [(1,false)] [] []).left
        == (PvsNP.StepB.oneStepIn 6 3 3 1 4 1 [(1,false)] [] []).left,
      (cfRun 6 1 3 1 4 2 [(1,false)] [] []).head
        == (PvsNP.StepB.oneStepIn 6 3 3 1 4 1 [(1,false)] [] []).head,
      (cfRun 6 1 3 1 4 2 [(1,false)] [] []).right
        == (PvsNP.StepB.oneStepIn 6 3 3 1 4 1 [(1,false)] [] []).right)
-- 第 3 组：非空左右文 L=[o,z], R6=[w,s]
#eval ((cfRun 6 1 3 1 4 2 [(1,false)] [o, z] [w, s]).left
        == (PvsNP.StepB.oneStepIn 6 3 3 1 4 1 [(1,false)] [o, z] [w, s]).left,
      (cfRun 6 1 3 1 4 2 [(1,false)] [o, z] [w, s]).head
        == (PvsNP.StepB.oneStepIn 6 3 3 1 4 1 [(1,false)] [o, z] [w, s]).head,
      (cfRun 6 1 3 1 4 2 [(1,false)] [o, z] [w, s]).right
        == (PvsNP.StepB.oneStepIn 6 3 3 1 4 1 [(1,false)] [o, z] [w, s]).right)

/-! ## 3. 单步引理（每段一条） -/

/-! 段界分解（都是 `rfl`）：`e1 = cA2 + e2`、`e2 = cA3 + e3`…… -/

theorem e1_eq (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e1 W A a k = cA2 W + e2 W A a k := rfl
theorem e2_eq (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e2 W A a k = cA3 W A + e3 W A a k := rfl
theorem e3_eq (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e3 W A a k = cA4 W k + e4 W A a k := rfl
theorem e4_eq (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e4 W A a k = 1 + e5 W A a k := rfl
theorem e5_eq (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e5 W A a k = cA6 W a k + e6 W A a k := rfl
theorem e6_eq (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e6 W A a k = 1 + e7 W A a := rfl

/-! 段界单调（`e8 = 0 ≤ e7 ≤ e6 ≤ … ≤ e1`）。 -/

theorem e21 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e2 W A a k ≤ e1 W A a k := by
  rw [e1_eq]; omega
theorem e32 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e3 W A a k ≤ e2 W A a k := by
  rw [e2_eq]; omega
theorem e43 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e4 W A a k ≤ e3 W A a k := by
  rw [e3_eq]; omega
theorem e54 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e5 W A a k ≤ e4 W A a k := by
  rw [e4_eq]; omega
theorem e65 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e6 W A a k ≤ e5 W A a k := by
  rw [e5_eq]; omega
theorem e76 (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : e7 W A a ≤ e6 W A a k := by
  rw [e6_eq]; omega

/-! ## 3'. 单步引理（每段一条） -/

theorem cf_step1 (W : ℕ) (A : List (ℕ × Bool)) (a k m c : ℕ) (L : List ΓL) (g hd : ΓL)
    (tl : List ΓL) (h1 : e1 W A a k < c) :
    (closeFixTM W A a k m).step ⟨c, L, g, hd :: tl⟩ = ⟨c - 1, g :: L, hd, tl⟩ := by
  have hc : c ≠ 0 := by omega
  simp [TM.step, closeFixTM, TM.halted, hc, cfδ, h1, TM.move]

theorem cf_step2 (W : ℕ) (A : List (ℕ × Bool)) (a k m c : ℕ) (L : List ΓL) (g hd : ΓL)
    (tl : List ΓL) (h0 : c ≤ e1 W A a k) (h1 : e2 W A a k < c) :
    (closeFixTM W A a k m).step ⟨c, L, g, hd :: tl⟩
      = ⟨c - 1, (encCellW W m).getD (e1 W A a k - c) w :: L, hd, tl⟩ := by
  have hc : c ≠ 0 := by omega
  have h0' : ¬(e1 W A a k < c) := by omega
  simp [TM.step, closeFixTM, TM.halted, hc, cfδ, h0', h1, TM.move]

theorem cf_step3 (W : ℕ) (A : List (ℕ × Bool)) (a k m c : ℕ) (L : List ΓL) (g hd : ΓL)
    (tl : List ΓL) (h0 : c ≤ e2 W A a k) (h1 : e3 W A a k < c) :
    (closeFixTM W A a k m).step ⟨c, L, g, hd :: tl⟩ = ⟨c - 1, g :: L, hd, tl⟩ := by
  have hc : c ≠ 0 := by omega
  have h21 := e21 W A a k
  have h0' : ¬(e1 W A a k < c) := by omega
  have h1' : ¬(e2 W A a k < c) := by omega
  simp [TM.step, closeFixTM, TM.halted, hc, cfδ, h0', h1', h1, TM.move]

theorem cf_step4 (W : ℕ) (A : List (ℕ × Bool)) (a k m c : ℕ) (g a' : ΓL) (L : List ΓL)
    (R : List ΓL) (h0 : c ≤ e3 W A a k) (h1 : e4 W A a k < c) :
    (closeFixTM W A a k m).step ⟨c, a' :: L, g, R⟩ = ⟨c - 1, L, a', g :: R⟩ := by
  have hc : c ≠ 0 := by omega
  have h21 := e21 W A a k
  have h32 := e32 W A a k
  have h0' : ¬(e1 W A a k < c) := by omega
  have h1' : ¬(e2 W A a k < c) := by omega
  have h2' : ¬(e3 W A a k < c) := by omega
  simp [TM.step, closeFixTM, TM.halted, hc, cfδ, h0', h1', h2', h1, TM.move]

theorem cf_step5 (W : ℕ) (A : List (ℕ × Bool)) (a k m c : ℕ) (g a' : ΓL) (L : List ΓL)
    (R : List ΓL) (h0 : c ≤ e4 W A a k) (h1 : e5 W A a k < c) :
    (closeFixTM W A a k m).step ⟨c, a' :: L, g, R⟩ = ⟨c - 1, L, a', z :: R⟩ := by
  have hc : c ≠ 0 := by omega
  have h21 := e21 W A a k
  have h32 := e32 W A a k
  have h43 := e43 W A a k
  have h0' : ¬(e1 W A a k < c) := by omega
  have h1' : ¬(e2 W A a k < c) := by omega
  have h2' : ¬(e3 W A a k < c) := by omega
  have h3' : ¬(e4 W A a k < c) := by omega
  simp [TM.step, closeFixTM, TM.halted, hc, cfδ, h0', h1', h2', h3', h1, TM.move]

theorem cf_step6 (W : ℕ) (A : List (ℕ × Bool)) (a k m c : ℕ) (g a' : ΓL) (L : List ΓL)
    (R : List ΓL) (h0 : c ≤ e5 W A a k) (h1 : e6 W A a k < c) :
    (closeFixTM W A a k m).step ⟨c, a' :: L, g, R⟩ = ⟨c - 1, L, a', g :: R⟩ := by
  have hc : c ≠ 0 := by omega
  have h21 := e21 W A a k
  have h32 := e32 W A a k
  have h43 := e43 W A a k
  have h54 := e54 W A a k
  have h0' : ¬(e1 W A a k < c) := by omega
  have h1' : ¬(e2 W A a k < c) := by omega
  have h2' : ¬(e3 W A a k < c) := by omega
  have h3' : ¬(e4 W A a k < c) := by omega
  have h4' : ¬(e5 W A a k < c) := by omega
  simp [TM.step, closeFixTM, TM.halted, hc, cfδ, h0', h1', h2', h3', h4', h1, TM.move]

theorem cf_step7 (W : ℕ) (A : List (ℕ × Bool)) (a k m c : ℕ) (g a' : ΓL) (L : List ΓL)
    (R : List ΓL) (h0 : c ≤ e6 W A a k) (h1 : e7 W A a < c) :
    (closeFixTM W A a k m).step ⟨c, a' :: L, g, R⟩ = ⟨c - 1, L, a', x :: R⟩ := by
  have hc : c ≠ 0 := by omega
  have h21 := e21 W A a k
  have h32 := e32 W A a k
  have h43 := e43 W A a k
  have h54 := e54 W A a k
  have h65 := e65 W A a k
  have h0' : ¬(e1 W A a k < c) := by omega
  have h1' : ¬(e2 W A a k < c) := by omega
  have h2' : ¬(e3 W A a k < c) := by omega
  have h3' : ¬(e4 W A a k < c) := by omega
  have h4' : ¬(e5 W A a k < c) := by omega
  have h5' : ¬(e6 W A a k < c) := by omega
  simp [TM.step, closeFixTM, TM.halted, hc, cfδ, h0', h1', h2', h3', h4', h5', h1, TM.move]

theorem cf_step8 (W : ℕ) (A : List (ℕ × Bool)) (a k m c : ℕ) (g a' : ΓL) (L : List ΓL)
    (R : List ΓL) (h0 : c ≤ e7 W A a) (h1 : 0 < c) :
    (closeFixTM W A a k m).step ⟨c, a' :: L, g, R⟩ = ⟨c - 1, L, a', g :: R⟩ := by
  have hc : c ≠ 0 := by omega
  have h21 := e21 W A a k
  have h32 := e32 W A a k
  have h43 := e43 W A a k
  have h54 := e54 W A a k
  have h65 := e65 W A a k
  have h76 := e76 W A a k
  have h0' : ¬(e1 W A a k < c) := by omega
  have h1' : ¬(e2 W A a k < c) := by omega
  have h2' : ¬(e3 W A a k < c) := by omega
  have h3' : ¬(e4 W A a k < c) := by omega
  have h4' : ¬(e5 W A a k < c) := by omega
  have h5' : ¬(e6 W A a k < c) := by omega
  have h6' : ¬(e7 W A a < c) := by omega
  simp [TM.step, closeFixTM, TM.halted, hc, cfδ, h0', h1', h2', h3', h4', h5', h6', h1, TM.move]


/-! ## 4. 两个通用走带引理（右走 / 左走，每步写 `w[i]`） -/

/-- 通用右走一步（给定 `δ`）。 -/
theorem cf_stepR_of (W : ℕ) (A : List (ℕ × Bool)) (a k m c q : ℕ) (L₀ : List ΓL)
    (g w0 hd : ΓL) (tl : List ΓL)
    (hc : c ≠ 0) (hδ : cfδ W A a k m c g = (q, w0, Dir.right)) :
    (closeFixTM W A a k m).step ⟨c, L₀, g, hd :: tl⟩ = ⟨q, w0 :: L₀, hd, tl⟩ := by
  simp [TM.step, closeFixTM, TM.halted, hc, hδ, TM.move]

/-- 通用左走一步（给定 `δ`）。 -/
theorem cf_stepL_of (W : ℕ) (A : List (ℕ × Bool)) (a k m c q : ℕ) (p₀ : ΓL) (L₀ : List ΓL)
    (g w0 : ΓL) (R : List ΓL)
    (hc : c ≠ 0) (hδ : cfδ W A a k m c g = (q, w0, Dir.left)) :
    (closeFixTM W A a k m).step ⟨c, p₀ :: L₀, g, R⟩ = ⟨q, L₀, p₀, w0 :: R⟩ := by
  simp [TM.step, closeFixTM, TM.halted, hc, hδ, TM.move]

/-- **右走**：`|src|` 步，第 `i` 步写下 `w[i]`、右移一格。走完停在 `hd` 上。 -/
theorem cf_runR (W : ℕ) (A : List (ℕ × Bool)) (a k m : ℕ)
    (hd : ΓL) (rest L₀ : List ΓL) (c₀ : ℕ) :
    ∀ (src w : List ΓL), w.length = src.length → src.length ≤ c₀ →
      (∀ (i : ℕ) (hi : i < w.length) (g : ΓL) (t : List ΓL), src.drop i = g :: t →
        cfδ W A a k m (c₀ - i) g = (c₀ - i - 1, w[i], Dir.right)) →
      ∀ (x : ΓL) (xs : List ΓL), src = x :: xs →
      (closeFixTM W A a k m).run src.length ⟨c₀, L₀, x, xs ++ hd :: rest⟩
        = ⟨c₀ - src.length, w.reverse ++ L₀, hd, rest⟩
  | [], w, hw, hle, hδ, x, xs, heq => by simp at heq
  | x' :: xs', w, hw, hle, hδ, x, xs, heq => by
    simp only [List.cons.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    subst h1 h2
    cases xs' with
    | nil =>
      have hwl : w.length = 1 := by simpa using hw
      obtain ⟨w0, hw0⟩ : ∃ w0, w = [w0] := by
        cases w with
        | nil => simp at hwl
        | cons w0 t => cases t with
          | nil => exact ⟨w0, rfl⟩
          | cons _ _ => simp at hwl
      subst hw0
      have hstep : cfδ W A a k m c₀ x' = (c₀ - 1, w0, Dir.right) := by
        have h := hδ 0 (by simp) x' [] (by simp)
        rw [Nat.sub_zero] at h
        simpa using h
      have hne : c₀ ≠ 0 := by omega
      show (closeFixTM W A a k m).run 1 ⟨c₀, L₀, x', [] ++ hd :: rest⟩
        = ⟨c₀ - 1, ([w0] : List ΓL).reverse ++ L₀, hd, rest⟩
      rw [show (closeFixTM W A a k m).run 1 ⟨c₀, L₀, x', [] ++ hd :: rest⟩
        = (closeFixTM W A a k m).step ⟨c₀, L₀, x', [] ++ hd :: rest⟩ from rfl]
      rw [show ([] : List ΓL) ++ hd :: rest = hd :: rest from rfl]
      rw [cf_stepR_of W A a k m c₀ (c₀ - 1) L₀ x' w0 hd rest hne hstep]
      simp
    | cons y ys =>
      have hwl : w.length = (y :: ys).length + 1 := by simpa using hw
      obtain ⟨w0, wt, hw0⟩ : ∃ w0 wt, w = w0 :: wt := by
        cases w with
        | nil => simp at hwl
        | cons w0 wt => exact ⟨w0, wt, rfl⟩
      subst hw0
      have hwtl : wt.length = (y :: ys).length := by simpa using hwl
      have hle' : (y :: ys).length + 1 ≤ c₀ := by simpa using hle
      have hc0 : 1 ≤ c₀ := by omega
      obtain ⟨d, rfl⟩ : ∃ d, c₀ = d + 1 := ⟨c₀ - 1, by omega⟩
      have hle2 : (y :: ys).length ≤ d := by omega
      have hstep : cfδ W A a k m (d + 1) x' = (d + 1 - 1, w0, Dir.right) := by
        have h := hδ 0 (by simp) x' (y :: ys) (by simp)
        rw [Nat.sub_zero] at h
        simpa using h
      have hne : d + 1 ≠ 0 := by omega
      have key : (closeFixTM W A a k m).run ((x' :: y :: ys).length)
          ⟨d + 1, L₀, x', (y :: ys) ++ hd :: rest⟩
          = (closeFixTM W A a k m).run ((y :: ys).length)
              ⟨d, w0 :: L₀, y, ys ++ hd :: rest⟩ := by
        show (closeFixTM W A a k m).run ((y :: ys).length)
          ((closeFixTM W A a k m).step ⟨d + 1, L₀, x', (y :: ys) ++ hd :: rest⟩) = _
        rw [show (closeFixTM W A a k m).step ⟨d + 1, L₀, x', (y :: ys) ++ hd :: rest⟩
          = ⟨d + 1 - 1, w0 :: L₀, y, ys ++ hd :: rest⟩ from
          cf_stepR_of W A a k m (d + 1) (d + 1 - 1) L₀ x' w0 y (ys ++ hd :: rest) hne hstep]
        simp
      rw [key, cf_runR W A a k m hd rest (w0 :: L₀) d (y :: ys) wt hwtl hle2]
      · rw [show d + 1 - (x' :: y :: ys).length = d - (y :: ys).length from by
          show d + 1 - ((y :: ys).length + 1) = d - (y :: ys).length
          omega]
        simp [List.reverse_cons]
      · intro i hi g t hg
        have hlt : i + 1 < (w0 :: wt).length := by
          show i + 1 < wt.length + 1
          omega
        have hh := hδ (i + 1) hlt g t (by simpa using hg)
        have harith : d + 1 - (i + 1) = d - i := by omega
        rw [harith] at hh
        rw [hh]
        rw [List.getElem_cons_succ]
      · rfl

/-- `getLast` 剥头。 -/
theorem getLast_cons_eq {α : Type} (a : α) (l : List α) (h1 : (a :: l) ≠ []) (h2 : l ≠ []) :
    (a :: l).getLast h1 = l.getLast h2 := by
  cases l with
  | nil => exact absurd rfl h2
  | cons b t => rfl

/-- `(l ++ [a]).tail = l.tail ++ [a]`（`l` 非空）。 -/
theorem tail_append_singleton {α : Type} : ∀ (l : List α) (a : α), l ≠ [] →
    (l ++ [a]).tail = l.tail ++ [a]
  | [], a, h => absurd rfl h
  | b :: t, a, _ => rfl

/-- 反转尾巴的换头公式。 -/
theorem rev_tail_cons {α : Type} (x g : α) (l R : List α) (hne : l ≠ []) :
    (l.reverse).tail ++ x :: g :: R = ((x :: l).reverse).tail ++ g :: R := by
  have h1 : l.reverse ≠ [] := by simpa using hne
  rw [List.reverse_cons, tail_append_singleton _ _ h1]
  simp [List.append_assoc]

/-- **左走（保符号）**：`|src|` 步，每步原样左移一格（写下的是当时的头符号）。
`src` 是头左边紧邻的串（近者在前）。 -/
theorem cf_runL_keep (W : ℕ) (A : List (ℕ × Bool)) (a k m : ℕ)
    (g₀ p : ΓL) (L₀ R₀ : List ΓL) (c₀ : ℕ) :
    ∀ (src : List ΓL), (hne : src ≠ []) → src.length ≤ c₀ →
      (∀ (i : ℕ), i < src.length → ∀ h : ΓL,
        cfδ W A a k m (c₀ - i) h = (c₀ - i - 1, h, Dir.left)) →
      (closeFixTM W A a k m).run src.length ⟨c₀, src ++ p :: L₀, g₀, R₀⟩
        = ⟨c₀ - src.length, p :: L₀, src.getLast hne, (src.reverse).tail ++ g₀ :: R₀⟩
  | [], hne, hle, hδ => absurd rfl hne
  | x' :: xs', hne, hle, hδ => by
    cases xs' with
    | nil =>
      have hstep : cfδ W A a k m c₀ g₀ = (c₀ - 1, g₀, Dir.left) := hδ 0 (by simp) g₀
      have hne0 : c₀ ≠ 0 := by
        have h1 : ([x'] : List ΓL).length ≤ c₀ := hle
        simp at h1; omega
      show (closeFixTM W A a k m).run 1 ⟨c₀, [x'] ++ p :: L₀, g₀, R₀⟩ = _
      rw [show (closeFixTM W A a k m).run 1 ⟨c₀, [x'] ++ p :: L₀, g₀, R₀⟩
        = (closeFixTM W A a k m).step ⟨c₀, [x'] ++ p :: L₀, g₀, R₀⟩ from rfl]
      rw [show (closeFixTM W A a k m).step ⟨c₀, [x'] ++ p :: L₀, g₀, R₀⟩
        = ⟨c₀ - 1, p :: L₀, x', g₀ :: R₀⟩ from
        cf_stepL_of W A a k m c₀ (c₀ - 1) x' (p :: L₀) g₀ g₀ R₀ hne0 hstep]
      simp
    | cons y ys =>
      have hle' : (y :: ys).length + 1 ≤ c₀ := by simpa using hle
      have hc0 : 1 ≤ c₀ := by omega
      obtain ⟨d, rfl⟩ : ∃ d, c₀ = d + 1 := ⟨c₀ - 1, by omega⟩
      have hle2 : (y :: ys).length ≤ d := by omega
      have hstep : cfδ W A a k m (d + 1) g₀ = (d + 1 - 1, g₀, Dir.left) :=
        hδ 0 (by simp) g₀
      have hne0 : d + 1 ≠ 0 := by omega
      have key : (closeFixTM W A a k m).run ((x' :: y :: ys).length)
          ⟨d + 1, x' :: (y :: ys) ++ p :: L₀, g₀, R₀⟩
          = (closeFixTM W A a k m).run ((y :: ys).length)
              ⟨d, (y :: ys) ++ p :: L₀, x', g₀ :: R₀⟩ := by
        show (closeFixTM W A a k m).run ((y :: ys).length)
          ((closeFixTM W A a k m).step ⟨d + 1, x' :: (y :: ys) ++ p :: L₀, g₀, R₀⟩) = _
        rw [show (closeFixTM W A a k m).step ⟨d + 1, x' :: (y :: ys) ++ p :: L₀, g₀, R₀⟩
          = ⟨d + 1 - 1, (y :: ys) ++ p :: L₀, x', g₀ :: R₀⟩ from
          cf_stepL_of W A a k m (d + 1) (d + 1 - 1) x' ((y :: ys) ++ p :: L₀) g₀ g₀ R₀ hne0 hstep]
        simp
      rw [key, cf_runL_keep W A a k m x' p L₀ (g₀ :: R₀) d (y :: ys) (by simp) hle2]
      · rw [show d + 1 - (x' :: y :: ys).length = d - (y :: ys).length from by
          show d + 1 - ((y :: ys).length + 1) = d - (y :: ys).length
          omega]
        rw [rev_tail_cons x' g₀ (y :: ys) R₀ (by simp), getLast_cons_eq x' (y :: ys)]
      · intro i hi h
        have hlt : i + 1 < (x' :: y :: ys).length := by
          show i + 1 < (y :: ys).length + 1
          omega
        have hh := hδ (i + 1) hlt h
        have harith : d + 1 - (i + 1) = d - i := by omega
        rw [harith] at hh
        exact hh


/-! ## 5. 收口机整机：8 段按序跑完，出口 = `oneStepIn` 的入口三字段 -/

/-- 格块拆成「`A` 的格子 ++ `a` 格 ++ `k` 头格」。 -/
theorem seamB_eq (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) :
    seamB W A a k = encCellsW W A ++ (encCellW W a ++ encHeadW W k) := by
  rw [seamB, encCellsW_append]
  simp [encCellsW]

/-- 非空的格子串打头是 `o`。 -/
theorem encCellsW_eq_cons (W : ℕ) (l : List (ℕ × Bool)) (h : l ≠ []) :
    encCellsW W l = o :: (encCellsW W l).tail := by
  cases l with
  | nil => exact absurd rfl h
  | cons p t => cases p with
    | mk v b => cases b <;> rfl

/-- 格块非空、打头是 `o`。 -/
theorem seamB_eq_cons (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) :
    seamB W A a k = o :: (seamB W A a k).tail := by
  rw [seamB_eq]
  cases A with
  | nil => rfl
  | cons p t =>
    rw [encCellsW_eq_cons W (p :: t) (by simp)]
    rfl

/-- `replicate` 的一步。 -/
theorem replicate_succ_eq (n : ℕ) (c : ΓL) : List.replicate (n + 1) c = c :: List.replicate n c := rfl

/-- `getD` 在界内就是 `getElem`。 -/
theorem getD_eq (l : List ΓL) (i : ℕ) (hi : i < l.length) (d : ΓL) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- `(src.drop i)` 里的头就是 `src[i]`。 -/
theorem getElem_of_drop_eq {l : List ΓL} {i : ℕ} (hi : i < l.length) {g : ΓL} {t : List ΓL}
    (h : l.drop i = g :: t) : l[i] = g := by
  have h2 : (l.drop i)[0]? = some g := by rw [h]; rfl
  rw [List.getElem?_drop] at h2
  have h3 : l[i]? = some g := by simpa using h2
  rw [List.getElem?_eq_getElem hi] at h3
  exact Option.some.inj h3


/-! ## 5.2 各段的源 / 左文 / 右文（`abbrev`，可按可约透明性展开） -/

/-- 段 8 之后剩余步数为零：`e7 = cA8`。 -/
theorem e7_eq (W : ℕ) (A : List (ℕ × Bool)) (a : ℕ) : e7 W A a = cA8 W A a := rfl

/-- 段 4 的源：末格尾巴 `w^(W-k-2)` 与旗标 `x`。 -/
abbrev cfS4 (W k : ℕ) : List ΓL := List.replicate (W - (k + 2)) w ++ [x]

/-- 段 6 的源：末格剩下的 `o^k`、`a` 格尾巴与旗标 `z`。 -/
abbrev cfS6 (W a k : ℕ) : List ΓL :=
  (List.replicate k o ++ List.replicate (W - (a + 2)) w) ++ [z]

/-- 段 8 的源：其余全部（`a` 格剩下的 `o^a`、`A` 的格、镜像格两段、分隔符、镜像格）。 -/
abbrev cfS8 (W : ℕ) (A : List (ℕ × Bool)) (a m : ℕ) : List ΓL :=
  List.replicate a o ++ ((encCellsW W A).reverse
      ++ ((encCellW W m).reverse ++ ([s] ++ (encCellW W m).reverse)))

abbrev cfL7 (W : ℕ) (A : List (ℕ × Bool)) (a m : ℕ) (L : List ΓL) : List ΓL :=
  List.replicate a o ++ ((encCellsW W A).reverse
      ++ ((encCellW W m).reverse ++ ([s] ++ ((encCellW W m).reverse ++ ([s] ++ L)))))

/-- 段 7 出口左文 = 段 8 的源 ++ `s :: L`。 -/
theorem cfL7_eqS8 (W : ℕ) (A : List (ℕ × Bool)) (a m : ℕ) (L : List ΓL) :
    cfL7 W A a m L = cfS8 W A a m ++ (s :: L) := by
  simp only [cfL7, cfS8, List.append_assoc, List.singleton_append, List.cons_append,
    List.nil_append]
abbrev cfL6 (W : ℕ) (A : List (ℕ × Bool)) (a m : ℕ) (L : List ΓL) : List ΓL :=
  o :: cfL7 W A a m L
abbrev cfL5 (W : ℕ) (A : List (ℕ × Bool)) (a k m : ℕ) (L : List ΓL) : List ΓL :=
  cfS6 W a k ++ cfL6 W A a m L
abbrev cfL4 (W : ℕ) (A : List (ℕ × Bool)) (a k m : ℕ) (L : List ΓL) : List ΓL :=
  o :: cfL5 W A a k m L
abbrev cfL3 (W : ℕ) (A : List (ℕ × Bool)) (a k m : ℕ) (L : List ΓL) : List ΓL :=
  cfS4 W k ++ cfL4 W A a k m L

abbrev cfR3 (k : ℕ) (R6 : List ΓL) : List ΓL := Lookup.encU k ++ R6
abbrev cfR4 (W k : ℕ) (R6 : List ΓL) : List ΓL :=
  List.replicate (W - (k + 2)) w ++ (s :: cfR3 k R6)
abbrev cfR5 (W k : ℕ) (R6 : List ΓL) : List ΓL := z :: cfR4 W k R6
abbrev cfR6 (W a k : ℕ) (R6 : List ΓL) : List ΓL :=
  (List.replicate (W - (a + 2)) w ++ List.replicate k o) ++ (o :: cfR5 W k R6)
abbrev cfR7 (W a k : ℕ) (R6 : List ΓL) : List ΓL := x :: cfR6 W a k R6
abbrev cfR8 (W : ℕ) (A : List (ℕ × Bool)) (a k m : ℕ) (R6 : List ΓL) : List ΓL :=
  (encCellW W m).tail ++ (s :: ((encCellW W m)
    ++ ((encCellsW W A) ++ (List.replicate a o ++ (o :: cfR7 W a k R6)))))

/-- `getLast` 与证明无关。 -/
theorem getLast_proof_irrel {α : Type} (l : List α) (h1 h2 : l ≠ []) :
    l.getLast h1 = l.getLast h2 :=
  Subsingleton.elim h1 h2 ▸ rfl

/-- `(l ++ [a]).getLast = a`。 -/
theorem getLast_append_single {α : Type} (l : List α) (a : α) (h : l ++ [a] ≠ []) :
    (l ++ [a]).getLast h = a := by
  rw [getLast_proof_irrel (l ++ [a]) h
    (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil a []))]
  exact List.getLast_append_singleton l

/-- `getLast` 跨 `++`（自带正确性的证明项，免去逐层调整证明无关性）。 -/
theorem getLast_append_ne {α : Type} (l₁ l₂ : List α) (h : l₂ ≠ [])
    (hne : (l₁ ++ l₂) ≠ []) :
    (l₁ ++ l₂).getLast hne = l₂.getLast h := by
  rw [getLast_proof_irrel _ hne (List.append_ne_nil_of_right_ne_nil l₁ h)]
  exact List.getLast_append_of_right_ne_nil l₁ l₂ h

/-- 空格块是空串。 -/
theorem encCellsW_nil (W : ℕ) : encCellsW W [] = [] := rfl

/-- `((X ++ [a]).reverse).tail = X.reverse`。 -/
theorem tail_rev_concat {α : Type} (X : List α) (a : α) :
    ((X ++ [a]).reverse).tail = X.reverse := by
  simp

/-- 末尾补一个同样的符号可以并进 `replicate`。 -/
theorem replicate_cons_append (n : ℕ) (c : ΓL) (X : List ΓL) :
    List.replicate n c ++ (c :: X) = c :: (List.replicate n c ++ X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n + 1) c = c :: List.replicate n c from rfl]
    rw [List.cons_append, ih]
    rfl


/-! ## 6. 整机跑完：出口三字段逐字等于 `oneStepIn` 的入口 -/

/-- `encCellW` 打头是 `o`（`++` 版本，`rfl`）。 -/
theorem encCellW_append_tail (W v : ℕ) (X : List ΓL) :
    encCellW W v ++ X = o :: ((encCellW W v).tail ++ X) := rfl

/-- 拆一个格子：`o^(v+1) z w^(W-v-2)`。 -/
theorem encCellW_eq_cons (W v : ℕ) :
    encCellW W v = o :: (List.replicate v o ++ (z :: List.replicate (W - (v + 2)) w)) := rfl

theorem encHeadW_eq_cons (W v : ℕ) :
    encHeadW W v = o :: (List.replicate v o ++ (x :: List.replicate (W - (v + 2)) w)) := rfl

theorem encCellW_rev (W v : ℕ) :
    (encCellW W v).reverse = List.replicate (W - (v + 2)) w ++ (z :: List.replicate (v + 1) o) := by
  rw [encCellW, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.reverse_replicate]
  simp [List.append_assoc]

theorem encHeadW_rev (W v : ℕ) :
    (encHeadW W v).reverse = List.replicate (W - (v + 2)) w ++ (x :: List.replicate (v + 1) o) := by
  rw [encHeadW, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.reverse_replicate]
  simp [List.append_assoc]

/-- `c :: (c^n ++ X) = c^{n+1} ++ X`（cons 并进 replicate）。 -/
theorem cons_replicate_shift (n : ℕ) (c : ΓL) (X : List ΓL) :
    c :: (List.replicate n c ++ X) = List.replicate (n + 1) c ++ X := rfl

/-- `c^n ++ [c] = c^{n+1}`。 -/
theorem replicate_concat (n : ℕ) (c : ΓL) :
    List.replicate n c ++ [c] = List.replicate (n + 1) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replicate_succ_eq n c, List.cons_append, ih]
    rfl

/-- `c^n ++ (c :: X) = c^{n+1} ++ X`。 -/
theorem replicate_cons_shift (n : ℕ) (c : ΓL) (X : List ΓL) :
    List.replicate n c ++ (c :: X) = List.replicate (n + 1) c ++ X := by
  rw [show c :: X = [c] ++ X from rfl, ← List.append_assoc, replicate_concat]

/-- **`cfR8` 就是 `oneStepIn` 入口的右文**（纯列表恒等式，`A` 块是正向）。 -/
theorem cfR8_eq (W m a k : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    cfR8 W A a k m R6
      = (PvsNP.StepB.oneStepIn W m m k a k A L R6).right := by
  show cfR8 W A a k m R6
      = (encCfgW W m (((m, false) :: A) ++ (a, true) :: (k, false) :: [])).tail
          ++ (s :: List.replicate (k + 1) o ++ z :: R6)
  have htail : (encCfgW W m (((m, false) :: A) ++ (a, true) :: (k, false) :: [])).tail
      = (encCellW W m).tail ++ (s :: ((encCellW W m) ++ ((encCellsW W A)
          ++ (encHeadW W a ++ (encCellW W k ++ []))))) := by
    have hcell : ∀ (v : ℕ) (t : List (ℕ × Bool)),
        encCellsW W ((v, false) :: t) = encCellW W v ++ encCellsW W t := fun v t => rfl
    have hhead : ∀ (v : ℕ) (t : List (ℕ × Bool)),
        encCellsW W ((v, true) :: t) = encHeadW W v ++ encCellsW W t := fun v t => rfl
    simp only [encCfgW, PvsNP.StepPhase.encCellsW_append, hcell, hhead, encCellsW_nil,
      List.nil_append, List.append_nil, List.cons_append, List.append_assoc]
    rw [List.tail_append_of_ne_nil (xs := encCellW W m) (by simp [encCellW])]
  rw [htail]
  simp only [cfR8, cfR7, cfR6, cfR5, cfR4, cfR3, encHeadW, encCellW, Lookup.encU,
    replicate_cons_append, List.append_assoc, List.append_nil, List.cons_append,
    List.singleton_append]
  rfl

/-- **收口机整机**：从 `backOut` 的出口跑 `cfT` 步，左/头/右三字段逐字等于
`oneStepIn W m m k a k A L R6` 的入口。 -/
theorem closeFix_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    (closeFixTM W A a k m).run (cfT W A a k)
        ⟨cfT W A a k, (backOut W q m k a v A L R6).left, (backOut W q m k a v A L R6).head,
          (backOut W q m k a v A L R6).right⟩
      = ⟨0, (PvsNP.StepB.oneStepIn W m m k a k A L R6).left,
          (PvsNP.StepB.oneStepIn W m m k a k A L R6).head,
          (PvsNP.StepB.oneStepIn W m m k a k A L R6).right⟩ := by
  have hAW : ∀ p ∈ A, p.1 + 2 ≤ W := fun p hp => (hA p hp).2
  have hW2 : 2 ≤ W := by omega
  have hW3 : 3 ≤ W := by omega
  have hBl : (seamB W A a k).length = (A.length + 2) * W := by
    rw [seamB_length W A a k hAW (by omega) (by omega), Nat.mul_comm]
  have hCa : (encCellW W a).length = W := encCellW_length W a (by omega)
  have hHa : (encHeadW W a).length = W := PvsNP.StepPhase.encHeadW_length W a (by omega)
  have hCk : (encCellW W k).length = W := encCellW_length W k (by omega)
  have hCm : (encCellW W m).length = W := encCellW_length W m (by omega)
  have hBlK : seamB W A a k = encCellsW W A ++ (encCellW W a ++ encHeadW W k) := seamB_eq W A a k
  -- 起手：左 = `s :: L`、头 = `o`（`backOut` 直接引用 `loopOut` 的左/头）
  have hlft : (backOut W q m k a v A L R6).left = s :: L := rfl
  have hhd : (backOut W q m k a v A L R6).head = o := rfl
  -- 起手右文规范化（把格块拆成 `o :: tail`）
  have hrt : (backOut W q m k a v A L R6).right
      = ((encCellW W m).tail ++ [s]) ++ (o :: ((encCellW W k).tail
          ++ (o :: ((seamB W A a k).tail
            ++ (s :: (Lookup.encU k ++ R6)))))) := by
    rw [backOut_right_form, seamB_eq_cons W A a k]
    rw [show PvsNP.T9C.roundMid W m = (encCellW W m).tail ++ [s] from rfl]
    simp only [List.append_assoc, List.singleton_append, List.tail_cons]
    rw [← encCellW_append_tail W k]
    rfl
  -- 左文就地规范化用：清单
  have hMcons : encCellW W m ++ [s] = o :: ((encCellW W m).tail ++ [s]) := rfl
  rw [hlft, hhd, hrt]
  -- 起手：`(M ++ [s]).tail ++ o :: rest1`，其中 `rest1` 见下
  -- ============ P1: 右走 W+1（走过 M 与分隔符 s） ============
  have P1 : (closeFixTM W A a k m).run (cA1 W)
      ⟨cfT W A a k, s :: L, o,
        ((encCellW W m).tail ++ [s]) ++ (o :: ((encCellW W k).tail
          ++ (o :: ((seamB W A a k).tail ++ (s :: (Lookup.encU k ++ R6))))))⟩
      = ⟨e1 W A a k, (encCellW W m ++ [s]).reverse ++ (s :: L), o,
          (encCellW W k).tail ++ (o :: ((seamB W A a k).tail
            ++ (s :: (Lookup.encU k ++ R6))))⟩ := by
    have hlen : (encCellW W m ++ [s]).length = cA1 W := by
      rw [List.length_append, hCm]; simp [cA1]
    have hst : cfT W A a k - cA1 W = e1 W A a k := by
      rw [show cfT W A a k = cA1 W + e1 W A a k from rfl]
      omega
    have hmain := cf_runR W A a k m o
      ((encCellW W k).tail ++ (o :: ((seamB W A a k).tail ++ (s :: (Lookup.encU k ++ R6)))))
      (s :: L) (cfT W A a k) (encCellW W m ++ [s]) (encCellW W m ++ [s]) rfl
      (by
        rw [hlen]
        show cA1 W ≤ cfT W A a k
        rw [show cfT W A a k = cA1 W + e1 W A a k from rfl]
        omega)
      (by
        intro i hi g t hg
        have hi' : i < cA1 W := by rw [← hlen]; exact hi
        have hlt : e1 W A a k < cfT W A a k - i := by
          rw [show cfT W A a k = cA1 W + e1 W A a k from rfl]
          rw [show cA1 W = W + 1 from rfl] at hi'
          omega
        simp only [cfδ]
        rw [if_pos hlt, getElem_of_drop_eq hi hg])
      o ((encCellW W m).tail ++ [s])
      (rfl : encCellW W m ++ [s] = o :: ((encCellW W m).tail ++ [s]))
    rw [hlen, hst] at hmain
    exact hmain
  -- ============ P2: 右走 W，用 M 覆写 K ============
  have P2 : (closeFixTM W A a k m).run (cA2 W)
      ⟨e1 W A a k, (encCellW W m ++ [s]).reverse ++ (s :: L), o,
        (encCellW W k).tail ++ (o :: ((seamB W A a k).tail
          ++ (s :: (Lookup.encU k ++ R6))))⟩
      = ⟨e2 W A a k, (encCellW W m).reverse
            ++ ((encCellW W m ++ [s]).reverse ++ (s :: L)), o,
          (seamB W A a k).tail ++ (s :: (Lookup.encU k ++ R6))⟩ := by
    have hlen : (encCellW W k).length = cA2 W := by rw [hCk]; rfl
    have hst : e1 W A a k - cA2 W = e2 W A a k := by
      rw [show e1 W A a k = cA2 W + e2 W A a k from rfl]; omega
    have hmain := cf_runR W A a k m o
      ((seamB W A a k).tail ++ (s :: (Lookup.encU k ++ R6)))
      ((encCellW W m ++ [s]).reverse ++ (s :: L)) (e1 W A a k)
      (encCellW W k) (encCellW W m) (by rw [hCk, hCm])
      (by
        rw [hlen]
        show cA2 W ≤ e1 W A a k
        rw [show e1 W A a k = cA2 W + e2 W A a k from rfl]; omega)
      (by
        intro i hi g t hg
        have hwk : (encCellW W m).length = cA2 W := by rw [hCm]; rfl
        have hi' : i < cA2 W := by rw [← hwk]; exact hi
        have hlt : e2 W A a k < e1 W A a k - i := by
          rw [show e1 W A a k = cA2 W + e2 W A a k from rfl]
          rw [show cA2 W = W from rfl] at hi'
          omega
        have h0 : ¬(e1 W A a k < e1 W A a k - i) := by omega
        simp only [cfδ]
        rw [if_neg h0, if_pos hlt]
        have hidx : e1 W A a k - (e1 W A a k - i) = i := by omega
        rw [hidx, getD_eq (encCellW W m) i hi w])
      o ((encCellW W k).tail) (rfl : encCellW W k = o :: (encCellW W k).tail)
    rw [hlen, hst] at hmain
    exact hmain
  -- ============ P3: 右走 |BLK|（走过格块，落在块尾 s） ============
  have P3 : (closeFixTM W A a k m).run (cA3 W A)
      ⟨e2 W A a k, (encCellW W m).reverse
            ++ ((encCellW W m ++ [s]).reverse ++ (s :: L)), o,
        (seamB W A a k).tail ++ (s :: (Lookup.encU k ++ R6))⟩
      = ⟨e3 W A a k, cfL3 W A a k m L, s, cfR3 k R6⟩ := by
    have hlenB : (o :: (seamB W A a k).tail).length = (A.length + 2) * W := by
      rw [show (o :: (seamB W A a k).tail).length = (seamB W A a k).length from by
            rw [← seamB_eq_cons W A a k],
        hBl, Nat.mul_comm]
    have hlen : (o :: (seamB W A a k).tail).length = cA3 W A := by rw [hlenB]; rfl
    have hst : e2 W A a k - cA3 W A = e3 W A a k := by
      rw [show e2 W A a k = cA3 W A + e3 W A a k from rfl]; omega
    have hmain := cf_runR W A a k m s (Lookup.encU k ++ R6)
      ((encCellW W m).reverse ++ ((encCellW W m ++ [s]).reverse ++ (s :: L)))
      (e2 W A a k) (o :: (seamB W A a k).tail) (o :: (seamB W A a k).tail) rfl
      (by
        rw [hlen]
        show cA3 W A ≤ e2 W A a k
        rw [show e2 W A a k = cA3 W A + e3 W A a k from rfl]
        omega)
      (by
        intro i hi g t hg
        have hi' : i < (A.length + 2) * W := by rw [← hlenB]; exact hi
        have hlt : e3 W A a k < e2 W A a k - i := by
          rw [show e2 W A a k = cA3 W A + e3 W A a k from rfl]
          rw [show cA3 W A = (A.length + 2) * W from rfl]
          omega
        have h1 : ¬(e1 W A a k < e2 W A a k - i) := by have := e21 W A a k; omega
        have h2 : ¬(e2 W A a k < e2 W A a k - i) := by omega
        simp only [cfδ]
        rw [if_neg h1, if_neg h2, if_pos hlt, getElem_of_drop_eq hi hg])
      o (seamB W A a k).tail rfl
    rw [hlen, hst] at hmain
    rw [hmain, ← seamB_eq_cons W A a k]
    rw [seamB_eq, List.reverse_append, List.reverse_append, encHeadW_rev, encCellW_rev]
    simp only [cfL3, cfL4, cfL5, cfL6, cfL7, cfS4, cfS6, cfS8, cfR3,
      List.append_assoc, List.singleton_append, List.reverse_append, List.reverse_cons,
      List.reverse_replicate, List.reverse_nil, List.nil_append, List.append_nil,
      List.cons_append]
    rfl

  -- ============ P4: 左走 W-k-1（走过末格尾巴 w 与旗标 x，停在 x 上） ============
  have P4 : (closeFixTM W A a k m).run (cA4 W k)
      ⟨e3 W A a k, cfL3 W A a k m L, s, cfR3 k R6⟩
      = ⟨e4 W A a k, cfL4 W A a k m L, x, cfR4 W k R6⟩ := by
    have hlen : (cfS4 W k).length = cA4 W k := by
      simp only [cfS4, cA4, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      omega
    have hne : cfS4 W k ≠ [] := by simp [cfS4]
    have hmain := cf_runL_keep W A a k m s o (cfL5 W A a k m L) (cfR3 k R6) (e3 W A a k)
      (cfS4 W k) hne
      (by rw [hlen, show e3 W A a k = cA4 W k + e4 W A a k from e3_eq W A a k]; omega)
      (by
        intro i hi h
        have hi' : i < cA4 W k := by rw [← hlen]; exact hi
        have hlt : e4 W A a k < e3 W A a k - i := by
          rw [show e3 W A a k = cA4 W k + e4 W A a k from e3_eq W A a k]; omega
        have n1 : ¬(e1 W A a k < e3 W A a k - i) := by
          have := e21 W A a k; have := e32 W A a k; omega
        have n2 : ¬(e2 W A a k < e3 W A a k - i) := by have := e32 W A a k; omega
        have n3 : ¬(e3 W A a k < e3 W A a k - i) := by omega
        simp only [cfδ]
        rw [if_neg n1, if_neg n2, if_neg n3, if_pos hlt])
    rw [hlen] at hmain
    rw [hmain]
    rw [show e3 W A a k - cA4 W k = e4 W A a k from by
      rw [show e3 W A a k = cA4 W k + e4 W A a k from e3_eq W A a k]; omega]
    rw [getLast_append_single (List.replicate (W - (k + 2)) w) x hne]
    rw [tail_rev_concat]
    simp only [cfR4, cfR3, List.reverse_replicate]

  -- ============ P5: 末格旗标 x → z ============
  have P5 : (closeFixTM W A a k m).run 1
      ⟨e4 W A a k, cfL4 W A a k m L, x, cfR4 W k R6⟩
      = ⟨e5 W A a k, cfL5 W A a k m L, o, cfR5 W k R6⟩ := by
    rw [show (closeFixTM W A a k m).run 1
        ⟨e4 W A a k, cfL4 W A a k m L, x, cfR4 W k R6⟩
        = (closeFixTM W A a k m).step
            ⟨e4 W A a k, o :: cfL5 W A a k m L, x, cfR4 W k R6⟩ from rfl]
    rw [cf_step5 W A a k m (e4 W A a k) x o (cfL5 W A a k m L) (cfR4 W k R6)
      (le_refl _) (by rw [show e4 W A a k = 1 + e5 W A a k from e4_eq W A a k]; omega)]
    rw [show e4 W A a k - 1 = e5 W A a k from by
      rw [show e4 W A a k = 1 + e5 W A a k from e4_eq W A a k]; omega]

  -- ============ P6: 左走 W+k-a-1（停在 `a` 格旗标 z 上） ============
  have P6 : (closeFixTM W A a k m).run (cA6 W a k)
      ⟨e5 W A a k, cfL5 W A a k m L, o, cfR5 W k R6⟩
      = ⟨e6 W A a k, cfL6 W A a m L, z, cfR6 W a k R6⟩ := by
    have hlen : (cfS6 W a k).length = cA6 W a k := by
      simp only [cfS6, cA6, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      omega
    have hne : cfS6 W a k ≠ [] := by simp [cfS6]
    have hrev6 : ((cfS6 W a k).reverse).tail
        = List.replicate (W - (a + 2)) w ++ List.replicate k o := by
      simp [cfS6, List.append_assoc]
    have hmain := cf_runL_keep W A a k m o o (cfL7 W A a m L) (cfR5 W k R6) (e5 W A a k)
      (cfS6 W a k) hne
      (by rw [hlen, show e5 W A a k = cA6 W a k + e6 W A a k from e5_eq W A a k]; omega)
      (by
        intro i hi h
        have hi' : i < cA6 W a k := by rw [← hlen]; exact hi
        have hlt : e6 W A a k < e5 W A a k - i := by
          rw [show e5 W A a k = cA6 W a k + e6 W A a k from e5_eq W A a k]; omega
        have n1 : ¬(e1 W A a k < e5 W A a k - i) := by
          have := e21 W A a k; have := e32 W A a k; have := e43 W A a k
          have := e54 W A a k; omega
        have n2 : ¬(e2 W A a k < e5 W A a k - i) := by
          have := e32 W A a k; have := e43 W A a k; have := e54 W A a k; omega
        have n3 : ¬(e3 W A a k < e5 W A a k - i) := by
          have := e43 W A a k; have := e54 W A a k; omega
        have n4 : ¬(e4 W A a k < e5 W A a k - i) := by
          rw [show e4 W A a k = 1 + e5 W A a k from e4_eq W A a k]; omega
        have n5 : ¬(e5 W A a k < e5 W A a k - i) := by omega
        simp only [cfδ]
        rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_pos hlt])
    rw [hlen] at hmain
    rw [hmain]
    rw [show e5 W A a k - cA6 W a k = e6 W A a k from by
      rw [show e5 W A a k = cA6 W a k + e6 W A a k from e5_eq W A a k]; omega]
    rw [show (cfS6 W a k).getLast hne = z from getLast_append_single (List.replicate k o ++ List.replicate (W - (a + 2)) w) z hne]
    rw [hrev6]

  -- ============ P7: 倒数第二格旗标 z → x ============
  have P7 : (closeFixTM W A a k m).run 1
      ⟨e6 W A a k, cfL6 W A a m L, z, cfR6 W a k R6⟩
      = ⟨e7 W A a, cfL7 W A a m L, o, cfR7 W a k R6⟩ := by
    rw [show (closeFixTM W A a k m).run 1
        ⟨e6 W A a k, cfL6 W A a m L, z, cfR6 W a k R6⟩
        = (closeFixTM W A a k m).step
            ⟨e6 W A a k, o :: cfL7 W A a m L, z, cfR6 W a k R6⟩ from rfl]
    rw [cf_step7 W A a k m (e6 W A a k) z o (cfL7 W A a m L) (cfR6 W a k R6)
      (le_refl _) (by rw [show e6 W A a k = 1 + e7 W A a from e6_eq W A a k]; omega)]
    rw [show e6 W A a k - 1 = e7 W A a from by
      rw [show e6 W A a k = 1 + e7 W A a from e6_eq W A a k]; omega]

  -- ============ P8: 左走 |A|W+2W+a+1（回到位 0） ============
  have P8 : (closeFixTM W A a k m).run (cA8 W A a)
      ⟨e7 W A a, cfL7 W A a m L, o, cfR7 W a k R6⟩
      = ⟨0, s :: L, o, cfR8 W A a k m R6⟩ := by
    have hAr : ((encCellsW W A).reverse).length = A.length * W := by
      rw [List.length_reverse, PvsNP.StepPhase.encCellsW_length W A hAW]
    have hMr : ((encCellW W m).reverse).length = W := by
      rw [List.length_reverse, hCm]
    have hlen : (cfS8 W A a m).length = cA8 W A a := by
      simp only [cfS8, cA8, cfB, List.length_append, List.length_replicate, hAr, hMr,
        List.length_cons, List.length_nil]
      rw [Nat.add_mul]
      omega
    have hne : cfS8 W A a m ≠ [] := by simp [cfS8, encCellW]
    have hMne : encCellW W m ≠ [] := by simp [encCellW]
    -- 头部 = 镜像格首符号 `o`（逐层剥 `++`，最后一格用 `getLast_reverse`）
    have hgl : (cfS8 W A a m).getLast hne = o := by
      have hMr : (encCellW W m).reverse ≠ [] := by simp [encCellW]
      have hp6 : ([s] ++ (encCellW W m).reverse) ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ hMr
      have hp5 : ((encCellW W m).reverse ++ ([s] ++ (encCellW W m).reverse)) ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ hp6
      have hp2 : ((encCellsW W A).reverse ++ ((encCellW W m).reverse
          ++ ([s] ++ (encCellW W m).reverse))) ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ hp5
      show (List.replicate a o ++ ((encCellsW W A).reverse
          ++ ((encCellW W m).reverse ++ ([s] ++ (encCellW W m).reverse)))).getLast hne = o
      rw [getLast_append_ne _ _ hp2]
      rw [getLast_append_ne _ _ hp5]
      rw [getLast_append_ne _ _ hp6]
      rw [getLast_append_ne _ _ hMr]
      rw [List.getLast_reverse]
      rfl
    have hrt8 : ((cfS8 W A a m).reverse).tail
        = (encCellW W m).tail ++ (s :: ((encCellW W m)
            ++ ((encCellsW W A) ++ List.replicate a o))) := by
      change (((List.replicate a o ++ ((encCellsW W A).reverse
        ++ ((encCellW W m).reverse ++ ([s] ++ (encCellW W m).reverse)))).reverse).tail)
        = (encCellW W m).tail ++ (s :: ((encCellW W m)
            ++ ((encCellsW W A) ++ List.replicate a o)))
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.append_nil, List.reverse_reverse, List.reverse_replicate, List.singleton_append,
        List.append_assoc]
      rw [List.tail_append_of_ne_nil (xs := encCellW W m) hMne]
      rfl
    have hmain := cf_runL_keep W A a k m o s L (cfR7 W a k R6) (e7 W A a)
      (cfS8 W A a m) hne
      (by rw [hlen]; exact le_refl _)
      (by
        intro i hi h
        have hi' : i < cA8 W A a := by rw [← hlen]; exact hi
        have hpos : 0 < e7 W A a - i := by
          rw [show e7 W A a = cA8 W A a from e7_eq W A a]; omega
        have n1 : ¬(e1 W A a k < e7 W A a - i) := by
          have := e21 W A a k; have := e32 W A a k; have := e43 W A a k
          have := e54 W A a k; have := e65 W A a k; have := e76 W A a k; omega
        have n2 : ¬(e2 W A a k < e7 W A a - i) := by
          have := e32 W A a k; have := e43 W A a k
          have := e54 W A a k; have := e65 W A a k; have := e76 W A a k; omega
        have n3 : ¬(e3 W A a k < e7 W A a - i) := by
          have := e43 W A a k; have := e54 W A a k
          have := e65 W A a k; have := e76 W A a k; omega
        have n4 : ¬(e4 W A a k < e7 W A a - i) := by
          have := e54 W A a k; have := e65 W A a k; have := e76 W A a k; omega
        have n5 : ¬(e5 W A a k < e7 W A a - i) := by
          have := e65 W A a k; have := e76 W A a k; omega
        have n6 : ¬(e6 W A a k < e7 W A a - i) := by have := e76 W A a k; omega
        have n7 : ¬(e7 W A a < e7 W A a - i) := by omega
        simp only [cfδ]
        rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7,
          if_pos hpos])
    rw [hlen] at hmain
    rw [cfL7_eqS8]
    rw [hmain]
    rw [show e7 W A a - cA8 W A a = 0 from by
      rw [show e7 W A a = cA8 W A a from e7_eq W A a]; omega]
    rw [hgl, hrt8]
    simp only [cfR8, List.append_assoc, List.singleton_append, List.cons_append]

  -- ============ 总装：八段串起来 ============
  have hall : (closeFixTM W A a k m).run
      (cA1 W + (cA2 W + (cA3 W A + (cA4 W k + (1 + (cA6 W a k + (1 + cA8 W A a)))))))
      ⟨cfT W A a k, s :: L, o,
        ((encCellW W m).tail ++ [s]) ++ (o :: ((encCellW W k).tail
          ++ (o :: ((seamB W A a k).tail ++ (s :: (Lookup.encU k ++ R6))))))⟩
      = ⟨0, s :: L, o, cfR8 W A a k m R6⟩ := by
    rw [TM.run_add, P1, TM.run_add, P2, TM.run_add, P3, TM.run_add, P4,
      TM.run_add, P5, TM.run_add, P6, TM.run_add, P7]
    exact P8
  refine hall.trans ?_
  rw [cfR8_eq]
  rfl

/-- **接缝（两机串联版）**：`loopBackTM` 跑完的出口三字段，接着 `closeFixTM` 跑 `cfT` 步，
逐字落在 `oneStepIn W m m k a k A L R6` 的入口（左文 / 头 / 右文）。 -/
theorem loopBack_closeFix_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    (closeFixTM W A a k m).run (cfT W A a k)
        ⟨cfT W A a k,
          ((loopBackTM W (seamN W A a k) (seamB W A a k).length A a k).run
            (loopBackSteps W q m k a v A) (loopBackIn W q m k a v A L R6)).left,
          ((loopBackTM W (seamN W A a k) (seamB W A a k).length A a k).run
            (loopBackSteps W q m k a v A) (loopBackIn W q m k a v A L R6)).head,
          ((loopBackTM W (seamN W A a k) (seamB W A a k).length A a k).run
            (loopBackSteps W q m k a v A) (loopBackIn W q m k a v A L R6)).right⟩
      = ⟨0, (PvsNP.StepB.oneStepIn W m m k a k A L R6).left,
          (PvsNP.StepB.oneStepIn W m m k a k A L R6).head,
          (PvsNP.StepB.oneStepIn W m m k a k A L R6).right⟩ := by
  have h := (PvsNP.T9I.loopBack_run W q m k a v A L R6 hq haW hv hk hm hA).1
  rw [h]
  exact closeFix_run W q m k a v A L R6 hq haW hv hk hm hA


end T9J
end PvsNP
