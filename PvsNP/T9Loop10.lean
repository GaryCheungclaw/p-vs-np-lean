import PvsNP.T9Loop9

/-!
# T9 · 第十批：搬段**逆**（收口批）

## 要接的最后一刀

第九批的整轮出口（`loopOut`，`roundOutC` 的带子）：

```
roundMid W m │ 镜像格(k) │ s │ encU k │ B │ R6        （B = seamB W A a k）
```

`oneStepIn` 入口要的是：

```
状态格尾 │ s │ 镜像格(m) │ 格块(A ++ [(a,true),(v,false)]) │ s │ encU k │ R6
```

差别一：格块 `B` 跑到了源段**右边**，要搬回「镜像格与源段之间」。
本文件用现成的 `segSwap`（区 `n = |B| + k + 3` 格）**左旋 `k+3` 次**——正好把
`srcSeg k`（长 `k+3`）转到 `B` 后面：`srcSeg k ++ B ↦ B ++ srcSeg k`。

差别二（**格块末格**）：机器检查见 §3，`#eval` 见 §5。

判据：零 sorry、零 `admit`、零新公理。
-/

namespace PvsNP
namespace T9I

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.T9G (QSW NoY segSwap segSwap_core segSwap_blank segSwap_accept segSwap_reject
  seamB seamN seamSteps seamB_length noY_append noY_encCellsW noY_srcSeg)
open PvsNP.T9H (QSegC QLoop loopTM loopIn loopOut loopSteps loop_run
  loopOut_right_form loopOut_srcSeg oneStepIn_right_form encU_len)
open PvsNP.T9 (srcSeg srcSeg_length)
open PvsNP.T9C (roundMid)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-! ## 1. 搬段逆：区左旋 `k+3` 次 -/

/-- **搬段逆机**：区 `seamN W A a k = |B| + k + 3` 格，左旋 `k+3` 次。 -/
def backTM (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : TM QSegC ΓL :=
  segSwap W (seamN W A a k) (k + 3)

/-- 搬段逆的步数：`4W + 6 + (k+3)·(2n-1)`。 -/
def backSteps (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ :=
  4 * W + 6 + (k + 3) * (2 * seamN W A a k - 1)

theorem backTM_blank (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : (backTM W A a k).blank = z := rfl

theorem backTM_accept (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) :
    (backTM W A a k).accept = Sum.inr (Sum.inr (1 : Fin 2)) := rfl

theorem backTM_reject (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) :
    (backTM W A a k).reject = Sum.inr (Sum.inr (0 : Fin 2)) := rfl

/-- 搬段逆的入口 = 整轮出口（`loopOut`）抬进 `segSwap` 的状态类型。 -/
def backIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QSegC ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), (loopOut W q m k a v A L R6).left,
    (loopOut W q m k a v A L R6).head, (loopOut W q m k a v A L R6).right⟩

/-- 搬段逆的出口：格块 `B` 回到「镜像格与源段之间」。 -/
def backOut (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QSegC ΓL :=
  ⟨Sum.inr (Sum.inr (1 : Fin 2)), (loopOut W q m k a v A L R6).left, o,
    (roundMid W m ++ encCellW W k) ++ ((seamB W A a k ++ srcSeg k) ++ R6)⟩

/-! ## 2. 搬段逆真的跑得动（run + 全程不停机） -/

theorem loopOut_left_oh (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (loopOut W q m k a v A L R6).left = s :: L
      ∧ (loopOut W q m k a v A L R6).head = o := ⟨rfl, rfl⟩

/-- **搬段逆跑完**：从整轮出口（`loopOut`）跑 `backSteps` 步，格块回到源段左边。 -/
theorem back_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    (backTM W A a k).run (backSteps W A a k) (backIn W q m k a v A L R6)
      = backOut W q m k a v A L R6
    ∧ ∀ i < backSteps W A a k,
        ((backTM W A a k).run i (backIn W q m k a v A L R6)).state
          ≠ (backTM W A a k).accept
        ∧ ((backTM W A a k).run i (backIn W q m k a v A L R6)).state
          ≠ (backTM W A a k).reject := by
  have hA' : ∀ p ∈ A, p.1 + 2 ≤ W := fun p hp => (hA p hp).2
  have ha : a + 2 ≤ W := by omega
  have hk2 : k + 2 ≤ W := by omega
  have hmW : m + 2 ≤ W := by omega
  have hW : 1 ≤ W := by omega
  have hBl : (seamB W A a k).length = W * (A.length + 2) :=
    seamB_length W A a k hA' ha hk2
  have hnl : seamN W A a k = W * (A.length + 2) + k + 3 := by
    rw [seamN, hBl]
  have hge : 4 ≤ seamN W A a k := by
    have h2 : 2 * W ≤ W * (A.length + 2) := by
      calc 2 * W = W * 2 := Nat.mul_comm 2 W
        _ ≤ W * (A.length + 2) := Nat.mul_le_mul_left W (by omega)
    rw [hnl]; omega
  have hpre : (roundMid W m ++ encCellW W k).length = 2 * W := by
    rw [List.length_append, T9F.roundMid_length W m hmW, encCellW_length W k hk2]
    omega
  have hzl : (Lookup.encU k ++ seamB W A a k).length + 1 = seamN W A a k := by
    rw [List.length_append, encU_len, hnl]; omega
  have hzy : NoY (srcSeg k ++ seamB W A a k) :=
    noY_append (noY_srcSeg k) (noY_encCellsW W _)
  obtain ⟨hcore, hsafe⟩ := segSwap_core W (seamN W A a k) (k + 3) hge (by omega)
    s L o (roundMid W m ++ encCellW W k) hpre
    s (Lookup.encU k ++ seamB W A a k) hzl hzy R6
  have hentry : backIn W q m k a v A L R6
      = ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s :: L, o,
          (roundMid W m ++ encCellW W k) ++ (s :: ((Lookup.encU k
            ++ seamB W A a k) ++ R6))⟩ := by
    rw [backIn, loopOut_srcSeg, T9.srcSeg]
    simp only [List.append_assoc, List.cons_append]
    rfl
  have hrot : (s :: (Lookup.encU k ++ seamB W A a k)).rotate (k + 3)
      = seamB W A a k ++ srcSeg k := by
    have h1 : s :: (Lookup.encU k ++ seamB W A a k) = srcSeg k ++ seamB W A a k := rfl
    rw [h1, ← srcSeg_length k]
    exact List.rotate_append_length_eq _ _
  constructor
  · show (segSwap W (seamN W A a k) (k + 3)).run
        (4 * W + 6 + (k + 3) * (2 * seamN W A a k - 1)) (backIn W q m k a v A L R6)
      = (⟨Sum.inr (Sum.inr (1 : Fin 2)), (loopOut W q m k a v A L R6).left, o,
          (roundMid W m ++ encCellW W k) ++ ((seamB W A a k ++ srcSeg k) ++ R6)⟩
            : Cfg QSegC ΓL)
    rw [hrot] at hcore
    rw [← hentry] at hcore
    exact hcore
  · intro i hi
    have h := hsafe i hi
    rw [← hentry] at h
    exact h

/-! ## 5. `#eval`：步数、格块解码、与 `oneStepIn` 逐字比对（先量再写定理） -/

section Eval

-- 搬段逆步数（两组）：`4W + 6 + (k+3)·(2n-1)`
#eval (backSteps 5 [] 3 1, seamN 5 [] 3 1, (seamB 5 [] 3 1).length)
#eval (backSteps 6 [(1, false)] 4 1, seamN 6 [(1, false)] 4 1,
  (seamB 6 [(1, false)] 4 1).length)

-- 出口格块 `B = seamB` 解出来的格子（几格？末格？）
#eval decCellsAuxW 2 (seamB 5 [] 3 1)
#eval decCellsAuxW 3 (seamB 6 [(1, false)] 4 1)
-- 入口格块 `encCellsW W (A ++ [(a,true),(v,false)])` 解出来的格子
#eval decCellsAuxW 2 (encCellsW 5 ([] ++ [(3, true), (2, false)]))
#eval decCellsAuxW 3 (encCellsW 6 ([(1, false)] ++ [(4, true), (2, false)]))
-- 两块的长度（格数 × W）
#eval ((seamB 5 [] 3 1).length, (encCellsW 5 ([] ++ [(3, true), (2, false)])).length)

-- 真跑一次搬段逆，看出口带子
#eval ((backTM 5 [] 3 1).run (backSteps 5 [] 3 1) (backIn 5 1 2 1 3 2 [] [] [])).right
-- 与 `oneStepIn`（自然参数 q'=2, m'=2, k'=1, a'=3, v'=2）逐字比
#eval (((backTM 5 [] 3 1).run (backSteps 5 [] 3 1) (backIn 5 1 2 1 3 2 [] [] [])).right
  == (PvsNP.StepB.oneStepIn 5 2 2 1 3 2 [] [] []).right)
-- 第一个不同的位
#eval (((backTM 5 [] 3 1).run (backSteps 5 [] 3 1) (backIn 5 1 2 1 3 2 [] [] [])).right.zip
  (PvsNP.StepB.oneStepIn 5 2 2 1 3 2 [] [] []).right).findIdx? (fun p => p.1 != p.2)

end Eval

end T9I
end PvsNP
