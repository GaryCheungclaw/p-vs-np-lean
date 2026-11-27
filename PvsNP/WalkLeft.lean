import PvsNP.HeadTM4

/-!
# G5i-b：两条行走引理（`walkLeftGen` / `walkRightGen`），步数精确

本文件**不碰** `headTM3` / `headTM4`，另起一台最小机器 `walkTM`：

* 状态 `0`：左行，读到 `hw` 就写 `hx` 并继续左移（把 `hw` 段就地擦成 `hx`）；
  读到非 `hw`（即 `hx` 段 / 哨兵 `hz`）就写回、右移、转状态 `1`；
* 状态 `1`：右行，读到 `hx` 原样右移（穿过 `hx` 段）；读到非 `hx` 就停（状态 `2`）；
* `2 = accept = reject`，空白 = `hz`。

字母表沿用 `PvsNP.HeadTM` 的 `ΓH = Fin 10`，`hx / hw / hz` 都是那里的符号。

## 几何（物理带子，从左到右）

`walkLeftGen` 的输入是

```
hz  L0^rev  hx^(k+1)  hw^j   [读头]
```

即**左带**（`cfH` 的最近优先序）为 `hw^j ++ hx^(k+1) ++ hz :: L0`；
接需求里的写法（左→右）就是 `hx^(k+1) ++ hw^j ++ hz :: L0`。
`j + 1` 步之后：

* `hw^j` 全部擦成 `hx` —— 读头每步吃掉一格，擦出来的 `hx` 落在右带上，
  所以右带变成 `hx^(j+1) ++ t`；
* 读头正好停在 `hx` 段的最右一格上（`hx :: …`），形态
  `hx^(k+1)`（左带）+ 读头 `hx` 拼起来读过去就是 `hx^(k+2) ++ hz :: L0`。

`walkRightGen` 是回程：状态 `1` 从 `hx` 段最左的 `hx` 起，右行穿过整段
`k+1` 个 `hx`，恰好 `k + 1` 步后停在段尾的非 `hx` 符号 `a`（取 `a = hz` 就回到原位）。

`walkRoundGen` 是两条的合成：去 + 回，步数 `(j+1) + 1 + (j+1)`，全部精确，无 big-O。

判据：零 `sorry`，无新公理。
-/

namespace PvsNP
namespace WalkLeft

open PvsNP.HeadTM3

/-- 最小行走机：`0` = 左行擦 `hw → hx`，`1` = 右行穿 `hx`，`2` = 停机。 -/
def walkTM : TM ℕ ΓH where
  start := 0
  accept := 2
  reject := 2
  blank := hz
  inp := inpB
  δ := fun q g =>
    match q with
    | 0 => if g = hw then (0, hx, Dir.left) else (1, g, Dir.right)
    | 1 => if g = hx then (1, hx, Dir.right) else (2, g, Dir.stay)
    | _ => (2, g, Dir.stay)

theorem walkTM_blank : walkTM.blank = hz := rfl

/-! ## 1. 转移表 -/

theorem d0_hw : walkTM.δ 0 hw = (0, hx, Dir.left) := by simp [walkTM]

theorem d0_other (g : ΓH) (h : g ≠ hw) : walkTM.δ 0 g = (1, g, Dir.right) := by
  simp [walkTM, h]

theorem d1_hx : walkTM.δ 1 hx = (1, hx, Dir.right) := by simp [walkTM]

theorem d1_other (g : ΓH) (h : g ≠ hx) : walkTM.δ 1 g = (2, g, Dir.stay) := by
  simp [walkTM, h]

/-! ## 2. 单步 -/

/-- 状态 `0` 读 `hw`：写 `hx` 左移（左带非空，头落到左边的格上）。 -/
theorem st0_hw (a : ΓH) (L : List ΓH) (t : List ΓH) :
    walkTM.run 1 ⟨0, a :: L, hw, t⟩ = ⟨0, L, a, hx :: t⟩ := by
  rw [stepGen walkTM 0 0 hw hx Dir.left (by decide) (by decide) d0_hw (a :: L) t]
  simp [TM.move]

/-- 状态 `0` 读 `hx`（非 `hw`）：写回、右移、转状态 `1`。 -/
theorem st0_hx (L : List ΓH) (a : ΓH) (t : List ΓH) :
    walkTM.run 1 ⟨0, L, hx, a :: t⟩ = ⟨1, hx :: L, a, t⟩ := by
  rw [stepGen walkTM 0 1 hx hx Dir.right (by decide) (by decide)
    (d0_other hx hw_ne_hx.symm) L (a :: t)]
  simp [TM.move]

/-- 状态 `1` 读 `hx`：原样右移。 -/
theorem st1_hx (L : List ΓH) (a : ΓH) (t : List ΓH) :
    walkTM.run 1 ⟨1, L, hx, a :: t⟩ = ⟨1, hx :: L, a, t⟩ := by
  rw [stepGen walkTM 1 1 hx hx Dir.right (by decide) (by decide) d1_hx L (a :: t)]
  simp [TM.move]

/-- 状态 `1` 读非 `hx`：停下（`2 = accept = reject`）。 -/
theorem st1_stop (L : List ΓH) (a : ΓH) (t : List ΓH) (ha : a ≠ hx) :
    walkTM.run 1 ⟨1, L, a, t⟩ = ⟨2, L, a, t⟩ := by
  rw [stepGen walkTM 1 2 a a Dir.stay (by decide) (by decide) (d1_other a ha) L t]
  simp [TM.move]

/-! ## 3. 左行：`hw^j` 全擦成 `hx`，`j + 1` 步 -/

/-- **左行核心**：从 `hw`（左边还有 `j` 个 `hw`、再往左是 `hx`）出发，`j + 1` 步把所有
`hw` 擦成 `hx`（擦出来的落到右带），读头停在 `hx` 段最右一格。

`⟨0, hw^j ++ (hx :: L), hw, t⟩`  --`j+1` 步-->  `⟨0, L, hx, hx^(j+1) ++ t⟩`。 -/
theorem walkLeftCore (j : ℕ) (L : List ΓH) (t : List ΓH) :
    walkTM.run (j + 1) ⟨0, List.replicate j hw ++ (hx :: L), hw, t⟩
      = ⟨0, L, hx, List.replicate (j + 1) hx ++ t⟩ := by
  induction j generalizing L t with
  | zero =>
    show walkTM.run 1 ⟨0, hx :: L, hw, t⟩ = ⟨0, L, hx, List.replicate 1 hx ++ t⟩
    rw [st0_hw hx L t]
    rfl
  | succ k ih =>
    show walkTM.run (k + 1 + 1) ⟨0, List.replicate (k + 1) hw ++ (hx :: L), hw, t⟩
      = ⟨0, L, hx, List.replicate (k + 1 + 1) hx ++ t⟩
    have hstep : walkTM.run 1 ⟨0, List.replicate (k + 1) hw ++ (hx :: L), hw, t⟩
        = ⟨0, List.replicate k hw ++ (hx :: L), hw, hx :: t⟩ := by
      rw [List.replicate_succ]
      exact st0_hw hw (List.replicate k hw ++ (hx :: L)) t
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add (M := walkTM), hstep,
      ih L (hx :: t), rep_cons_append (k + 1) hx t,
      show (1 : ℕ) + (k + 1) = k + 1 + 1 from by omega]

/-- **`walkLeftGen`（需求第 1 条，精确步数 `j + 1`）**：

左带 `hw^j ++ hx^(k+1) ++ hz :: L0`（物理左→右即 `hx^(k+1) ++ hw^j ++ hz :: L0`）、
读头在 `hw` 段最右一格，`j + 1` 步后：`hw` 段整段擦成 `hx`（落到右带 `hx^(j+1) ++ t`），
读头停在 `hx` 段最右一格，左带原样恢复成 `hx^k ++ hz :: L0`（加读头一格 = `hx^(k+1)`）。 -/
theorem walkLeftGen (j k : ℕ) (L0 : List ΓH) (t : List ΓH) :
    walkTM.run (j + 1)
      ⟨0, List.replicate j hw ++ (List.replicate (k + 1) hx ++ hz :: L0), hw, t⟩
      = ⟨0, List.replicate k hx ++ hz :: L0, hx, List.replicate (j + 1) hx ++ t⟩ := by
  have h := walkLeftCore j (List.replicate k hx ++ hz :: L0) t
  simpa [List.replicate_succ] using h

/-! ## 4. 右行：越过 `hx` 段，`k + 1` 步 -/

/-- **`walkRightGen`（需求第 2 条，精确步数 `k + 1`）**：`hx` 段共 `k+1` 格
（读头所在 + 右边 `k` 个），状态 `1` 从段首起右行，`k + 1` 步正好越过整段、停在段尾的
`a` 上，越过的 `hx` 全落到左带。

无需任何假设 —— `a = hx` 时只是「段更长」，等式照样成立；
要「回到原位」取 `a = hz`（见 `walkRightGen_halt`）。 -/
theorem walkRightGen (k : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    walkTM.run (k + 1) ⟨1, L, hx, List.replicate k hx ++ a :: t⟩
      = ⟨1, List.replicate (k + 1) hx ++ L, a, t⟩ := by
  induction k generalizing L with
  | zero => exact st1_hx L a t
  | succ m ih =>
    have hstep : walkTM.run 1 ⟨1, L, hx, List.replicate (m + 1) hx ++ a :: t⟩
        = ⟨1, hx :: L, hx, List.replicate m hx ++ a :: t⟩ := by
      rw [List.replicate_succ]
      exact st1_hx L hx (List.replicate m hx ++ a :: t)
    rw [show m + 1 + 1 = 1 + (m + 1) from by omega, TM.run_add (M := walkTM), hstep,
      ih (hx :: L), rep_cons_append (m + 1) hx L,
      show (1 : ℕ) + (m + 1) = m + 1 + 1 from by omega]

/-- 越过 `hx` 段后再 1 步停机（`a ≠ hx`）。 -/
theorem walkRightGen_halt (k : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) (ha : a ≠ hx) :
    walkTM.run (k + 1 + 1) ⟨1, L, hx, List.replicate k hx ++ a :: t⟩
      = ⟨2, List.replicate (k + 1) hx ++ L, a, t⟩ := by
  rw [TM.run_add (M := walkTM) (k + 1) 1, walkRightGen k L a t]
  exact st1_stop _ a t ha

/-- 原位版：段尾就是哨兵 `hz`（`a = hz`）。 -/
theorem walkRightGen_hz (k : ℕ) (L : List ΓH) (L0 : List ΓH) :
    walkTM.run (k + 1 + 1) ⟨1, L, hx, List.replicate k hx ++ hz :: L0⟩
      = ⟨2, List.replicate (k + 1) hx ++ L, hz, L0⟩ :=
  walkRightGen_halt k L hz L0 (by decide)

/-! ## 5. 合成：左行 + 转身 + 右行 + 停机，步数精确 `(j+1) + 1 + (j+1) + 1` -/

/-- **一去一回**：左带 `hw^j ++ hx^(k+1) ++ hz :: L0`，`j + 1` 步左行擦完，1 步转身，
`j + 1` 步右行越过擦出来的 `hx^(j+1)` 段，再 1 步停机 —— 共 `(j+1) + 1 + (j+1) + 1` 步，
读头回到原位（`a :: t` 的首格），擦出来的 `hx^(j+1)` 全落在左带最前面。 -/
theorem walkRoundGen (j k : ℕ) (L0 : List ΓH) (a : ΓH) (t : List ΓH) (ha : a ≠ hx) :
    walkTM.run ((j + 1) + 1 + (j + 1) + 1)
      ⟨0, List.replicate j hw ++ (List.replicate (k + 1) hx ++ hz :: L0), hw, a :: t⟩
      = ⟨2, List.replicate (j + 1) hx ++
          (List.replicate (k + 1) hx ++ hz :: L0), a, t⟩ := by
  rw [show (j + 1) + 1 + (j + 1) + 1 = (j + 1) + (1 + ((j + 1) + 1)) from by omega,
    TM.run_add (M := walkTM) (j + 1) (1 + ((j + 1) + 1)),
    walkLeftGen j k L0 (a :: t),
    show List.replicate (j + 1) hx ++ a :: t = hx :: (List.replicate j hx ++ a :: t) from by
      simp [List.replicate_succ],
    TM.run_add (M := walkTM) 1 ((j + 1) + 1),
    st0_hx (List.replicate k hx ++ hz :: L0) hx (List.replicate j hx ++ a :: t),
    TM.run_add (M := walkTM) (j + 1) 1,
    walkRightGen j (hx :: (List.replicate k hx ++ hz :: L0)) a t,
    show hx :: (List.replicate k hx ++ hz :: L0) = List.replicate (k + 1) hx ++ hz :: L0 from by
      simp [List.replicate_succ]]
  exact st1_stop _ a t ha

end WalkLeft
end PvsNP

#print axioms PvsNP.WalkLeft.walkLeftCore
#print axioms PvsNP.WalkLeft.walkLeftGen
#print axioms PvsNP.WalkLeft.walkRightGen
#print axioms PvsNP.WalkLeft.walkRightGen_halt
#print axioms PvsNP.WalkLeft.walkRightGen_hz
#print axioms PvsNP.WalkLeft.walkRoundGen
