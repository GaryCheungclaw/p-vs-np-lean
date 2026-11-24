import PvsNP.SpaceSim

/-!
# 查询解码（`tagEncode` 的逆）与长度账

`upspaceOracle w` 的真值取决于「`w` 是不是某个 `tagEncode i x`，且 `x` 被第 `i` 台机器接受」。
任何**不带 oracle** 的模拟机要回答查询，第一步都是从 `w` 里把 `(i, x)` 解出来：

* `tagEncode i x = replicate i true ++ [false, true] ++ x`（一元编号 + 分隔符 + 数据）
* `tagDecode`：数 `true` 到第一个 `false`，再要求紧跟一个 `true`，剩下就是 `x`

关键长度账（空间预算要用）：`i + 2 + x.length = w.length`，
特别地 `x.length ≤ w.length`，**内层输入不比查询串长**。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 解码辅助：已数到 `k` 个 `true`。 -/
def tagDecodeAux : List Bool → ℕ → Option (ℕ × List Bool)
  | [], _ => none
  | true :: t, k => tagDecodeAux t (k + 1)
  | [false], _ => none
  | false :: true :: t, k => some (k, t)
  | false :: false :: _, _ => none

/-- 解码：从串首解析出机器编号与内层输入。 -/
def tagDecode (w : List Bool) : Option (ℕ × List Bool) := tagDecodeAux w 0

/-- 吃一个 `true`：计数加一（定义展开，供 `rw` 用）。 -/
theorem tagDecodeAux_cons_true (t : List Bool) (k : ℕ) :
    tagDecodeAux (true :: t) k = tagDecodeAux t (k + 1) := rfl

/-- 一元编号的 `true` 全部吃掉：从计数 `k` 起，吃 `n` 个 `true`，得 `n + k`。 -/
theorem tagDecodeAux_replicate (n k : ℕ) (x : List Bool) :
    tagDecodeAux (List.replicate n true ++ false :: true :: x) k = some (n + k, x) := by
  induction n generalizing k with
  | zero => simp [tagDecodeAux]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [List.cons_append]
    rw [tagDecodeAux_cons_true, ih]
    refine congrArg some ?_
    rw [Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    omega

/-- **往返**：`tagEncode i x` 解回 `(i, x)`。 -/
theorem tagDecode_tagEncode (i : ℕ) (x : List Bool) :
    tagDecode (tagEncode i x) = some (i, x) := by
  simpa [tagDecode, tagEncode] using tagDecodeAux_replicate i 0 x

/-- 长度账（辅助形式）：`w` 里 `true` 的个数 = `i - k`。 -/
theorem tagDecodeAux_length {w : List Bool} {k i : ℕ} {x : List Bool}
    (h : tagDecodeAux w k = some (i, x)) :
    k ≤ i ∧ i - k + 2 + x.length = w.length := by
  induction w generalizing k with
  | nil => simp [tagDecodeAux] at h
  | cons b t ih =>
    cases b with
    | true =>
      have h' : tagDecodeAux t (k + 1) = some (i, x) := h
      obtain ⟨hle, hlen⟩ := ih h'
      simp only [List.length_cons]
      omega
    | false =>
      cases t with
      | nil => simp [tagDecodeAux] at h
      | cons b' t' =>
        cases b' with
        | true =>
          simp only [tagDecodeAux, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [List.length_cons]
          omega
        | false => simp [tagDecodeAux] at h

/-- **长度账**：`tagDecode w = some (i, x) ⇒ i + 2 + |x| = |w|`。 -/
theorem tagDecode_length {w : List Bool} {i : ℕ} {x : List Bool}
    (h : tagDecode w = some (i, x)) : i + 2 + x.length = w.length := by
  obtain ⟨_, hlen⟩ := tagDecodeAux_length (k := 0) h
  omega

/-- **解出来的内层输入不长于查询串**（空间预算的关键一支）。 -/
theorem tagDecode_inner_le {w : List Bool} {i : ℕ} {x : List Bool}
    (h : tagDecode w = some (i, x)) : x.length ≤ w.length := by
  have := tagDecode_length h
  omega

/-- 反向完整性：能解出来的串必然**就是**某个 `tagEncode`。 -/
theorem tagDecodeAux_sound {w : List Bool} {k i : ℕ} {x : List Bool}
    (h : tagDecodeAux w k = some (i, x)) :
    w = List.replicate (i - k) true ++ false :: true :: x := by
  induction w generalizing k with
  | nil => simp [tagDecodeAux] at h
  | cons b t ih =>
    cases b with
    | true =>
      have h' : tagDecodeAux t (k + 1) = some (i, x) := h
      obtain ⟨hle, _⟩ := tagDecodeAux_length h'
      have hle' : k + 1 ≤ i := hle
      have hrec := ih h'
      rw [hrec]
      have hk : i - k = (i - (k + 1)) + 1 := by omega
      rw [hk, List.replicate_succ, List.cons_append]
    | false =>
      cases t with
      | nil => simp [tagDecodeAux] at h
      | cons b' t' =>
        cases b' with
        | true =>
          simp only [tagDecodeAux, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp
        | false => simp [tagDecodeAux] at h

/-- 具体形式：`tagDecode w = some (i, x) ⇒ w = tagEncode i x`。 -/
theorem tagDecode_sound {w : List Bool} {i : ℕ} {x : List Bool}
    (h : tagDecode w = some (i, x)) : w = tagEncode i x := by
  have := tagDecodeAux_sound (k := 0) h
  simpa [tagEncode] using this

end PvsNP

#print axioms PvsNP.tagDecode_tagEncode
#print axioms PvsNP.tagDecode_length
#print axioms PvsNP.tagDecode_inner_le
#print axioms PvsNP.tagDecode_sound
