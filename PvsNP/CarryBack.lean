import PvsNP.HeadTM3

/-!
# S3 回程机 `cbTM`（方案 A：去程留痕、回程沿痕左行）

S2 的 `skipDynTM` / `read3TM` 跑完后读头停在**表段**，需要回到左边配置段。
本文件造一台最小回程机：**左行，撞到计数器左墙 `hm`（= `SkipDyn.hctr`）就跨过去**，
再左行撞到配置段右墙 `hs` 就停。

## 为什么不需要新字形（方案 A 的判据）

任务卡原设想「去程留痕、回程沿痕左行」，并以为要给跳项相加一个字形。实测几何上
**不用**：

* 计数器块 `hw^q` 在计数相被擦成 `hx^q`，这本身就是去程留痕（`SkipDyn.countRun`）；
* 表项区里只有 `o`（项体）和 `z`（段尾），两侧唯一出现的 `hm` 就是计数器左墙
  `hctr`。所以「一直左行、读到 `hm` 就跨过去」已经是沿痕回程，读头必然落回配置段。
* 结论：`cbTM` **不动 `skipDynTM` / `read3TM` / `skipMulTM` 的任何 δ**，也不加字形。

## 状态（`2 = accept = reject = 停机`）

| 状态 | 含义 | 行为 |
|---|---|---|
| `0` | 左行（start） | 读 `hm` → 写回、左移、转 `1`（跨过计数器墙）；否则 → 写回、左移、留 `0` |
| `1` | 跨墙后左行 | 读 `hs` → 写回、不动、转 `2`（停在配置段右墙）；否则 → 写回、左移、留 `1` |
| `2` | 停机 | 固定点 |

所有写回都是「符号原样」，带子只在读头位置上移动 —— 墙 `hm / hs` 与擦痕 `hx^q` 全部保留，
下一阶段（S4/S6）可以原样复用。

## 本文件的主规格（步数精确，无 big-O）

中间站 —— 读头从表段左行，落在计数器墙 `hm` 上：

```
⟨0, A ++ hm :: L0, a, t⟩  ──|A| + 1──▶  ⟨0, L0, hm, A.reverse ++ (a :: t)⟩
```

条件：`hm ∉ A`（A = 表段项体 `o` + 段尾 `z` + 擦痕 `hx^q`）、`a ≠ hm`。
步数 `|A| + 1 = O(|tbl|)`，对固定机器是常数。

全程版（跨墙后继续左行，停在配置段右墙 `hs`，`|A| + |C| + 4` 步）见
`PvsNP/CarryBackCfg.lean`；与 `read3TM` 的串接见 `PvsNP/CarryBackRead3.lean`。

判据：零 `sorry`、零 `admit`，公理只用 `propext` / `Quot.sound`。
-/

set_option autoImplicit false

namespace PvsNP
namespace CarryBack

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

/-- 转移表：`0` 左行撞 `hm` 跨过去；`1` 左行撞 `hs` 停；其余停机。 -/
def cbδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  match q with
  | 0 => if g = hm then (1, hm, Dir.left) else (0, g, Dir.left)
  | 1 => if g = hs then (2, hs, Dir.stay) else (1, g, Dir.left)
  | _ => (2, g, Dir.stay)

/-- 回程机。 -/
def cbTM : TM ℕ ΓH where
  start := 0
  accept := 2
  reject := 2
  blank := hz
  inp := inpB
  δ := cbδ

theorem cbTM_blank : cbTM.blank = hz := rfl

theorem cbTM_accept : cbTM.accept = 2 := rfl

/-! ## 2. 转移表 -/

theorem d0_wall : cbTM.δ 0 hm = (1, hm, Dir.left) := by simp [cbTM, cbδ]

theorem d0_other (g : ΓH) (h : g ≠ hm) : cbTM.δ 0 g = (0, g, Dir.left) := by
  simp [cbTM, cbδ, h]

theorem d1_wall : cbTM.δ 1 hs = (2, hs, Dir.stay) := by simp [cbTM, cbδ]

theorem d1_other (g : ΓH) (h : g ≠ hs) : cbTM.δ 1 g = (1, g, Dir.left) := by
  simp [cbTM, cbδ, h]

/-! ## 3. 单步 -/

/-- 状态 `0` 读非墙 `a`（左边还有一格 `b`）：写回、左移。 -/
theorem st0_left (a b : ΓH) (ha : a ≠ hm) (L t : List ΓH) :
    cbTM.run 1 ⟨0, b :: L, a, t⟩ = ⟨0, L, b, a :: t⟩ := by
  rw [stepGen cbTM 0 0 a a Dir.left (by decide) (by decide) (d0_other a ha) (b :: L) t]
  simp [TM.move]

/-- 状态 `0` 读墙 `hm`（左边一格 `c0`）：写回、左移、转 `1`（跨墙）。 -/
theorem st0_wall (c0 : ΓH) (L t : List ΓH) :
    cbTM.run 1 ⟨0, c0 :: L, hm, t⟩ = ⟨1, L, c0, hm :: t⟩ := by
  rw [stepGen cbTM 0 1 hm hm Dir.left (by decide) (by decide) d0_wall (c0 :: L) t]
  simp [TM.move]

/-- 状态 `1` 读非墙 `a`（左边还有一格 `b`）：写回、左移。 -/
theorem st1_left (a b : ΓH) (ha : a ≠ hs) (L t : List ΓH) :
    cbTM.run 1 ⟨1, b :: L, a, t⟩ = ⟨1, L, b, a :: t⟩ := by
  rw [stepGen cbTM 1 1 a a Dir.left (by decide) (by decide) (d1_other a ha) (b :: L) t]
  simp [TM.move]

/-- 状态 `1` 读墙 `hs`：写回、不动，转停机 `2`。 -/
theorem st1_wall (L1 t : List ΓH) :
    cbTM.run 1 ⟨1, L1, hs, t⟩ = ⟨2, L1, hs, t⟩ := by
  rw [stepGen cbTM 1 2 hs hs Dir.stay (by decide) (by decide) d1_wall L1 t]
  simp [TM.move]

/-! ## 4. 左行核心

两条结构完全一样的行走引理，用同一个「撞墙即停」归纳。 -/

/-- **左行到 `hm`**：左带 `A ++ hm :: L0`、读头 `a`（`a ≠ hm`、`hm ∉ A`），
`|A| + 1` 步后读头落在墙 `hm` 上（状态 `0`，尚未跨墙），左带只剩 `L0`。 -/
theorem walkGen (A : List ΓH) (hA : hm ∉ A) (a : ΓH) (ha : a ≠ hm)
    (L0 t : List ΓH) :
    cbTM.run (A.length + 1) ⟨0, A ++ (hm :: L0), a, t⟩
      = ⟨0, L0, hm, A.reverse ++ (a :: t)⟩ := by
  induction A generalizing a t with
  | nil =>
    show cbTM.run 1 ⟨0, hm :: L0, a, t⟩ = ⟨0, L0, hm, a :: t⟩
    exact st0_left a hm ha L0 t
  | cons b A' ih =>
    have hb : b ≠ hm := fun h => hA (by simp [h])
    have hA' : hm ∉ A' := fun h => hA (by simp [h])
    have hstep : cbTM.run 1 ⟨0, (b :: A') ++ (hm :: L0), a, t⟩
        = ⟨0, A' ++ (hm :: L0), b, a :: t⟩ :=
      st0_left a b ha (A' ++ (hm :: L0)) t
    rw [show (b :: A').length + 1 = 1 + (A'.length + 1) from by
        simp only [List.length_cons]; omega,
      TM.run_add (M := cbTM) 1 (A'.length + 1), hstep,
      ih hA' b hb (a :: t), List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- 到墙那一步的带子（左→右）：`L0^rev ++ hm ++ (A^rev ++ a :: t)`。 -/
theorem walkGen_tape (A : List ΓH) (hA : hm ∉ A) (a : ΓH) (ha : a ≠ hm)
    (L0 t : List ΓH) :
    tapeBits (cbTM.run (A.length + 1) ⟨0, A ++ (hm :: L0), a, t⟩)
      = L0.reverse ++ hm :: (A.reverse ++ a :: t) := by
  rw [walkGen A hA a ha L0 t]
  rfl

end CarryBack
end PvsNP

#print axioms PvsNP.CarryBack.st0_left
#print axioms PvsNP.CarryBack.st0_wall
#print axioms PvsNP.CarryBack.walkGen
#print axioms PvsNP.CarryBack.walkGen_tape
