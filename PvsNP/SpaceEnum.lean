import PvsNP.SpaceDataCodec

/-!
# 可计算的枚举与可计算的 space oracle（`SpaceEnum`）

`SpaceSim.lean` 里 `enumSpaceDecider` 是 `Classical.choose (exists_surjective_nat …)`，
**不可计算**：没有任何「编号 ↦ 机器表」的算法。要让不带 oracle 的机器能回答
`upspaceOracle` 的查询（从查询串里解出 `i` 并在带子上跑第 `i` 台机器），
必须先有一条**算得出来**的枚举。

本文件给三层：

* `spaceDeciderAt K M d c`：给定状态数 `K`、字母表 `M`，用代码 `c` 直接造出机器
  （`K = 0` 或 `M = 0` 时退化成固定默认机，保证全函数且可计算）。
  无 cast 的命中性 `spaceDeciderAt_encode`：`c := encodeData (TM.toData N)` 恰好还原 `N`。
* `spaceDeciderCode` / `spaceDeciderOf`：把 `SpaceDecider` 压成一个自然数再解回来。
  编码存 `k+1`，解码用 `Nat.pred` —— 因为 `Nat.pred (k+1)` 与 `k` 是**可定义相等**（`rfl`），
  所以往返证明不需要任何依赖类型 cast。
* `spaceDeciderOf_surjective`：`Surjective spaceDeciderOf`。
* `upspaceOracleC`：`tagDecode` 后在「带子上」直接跑的 oracle，
  并证明与 `upspaceOracle` 的 `∃` 形式逻辑等价（`upspaceOracleC_iff`）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial Function

/-! ## 1. 固定 `K`、`M` 的可计算枚举 -/

/-- `K = 0` 或 `M = 0` 时的兜底机器（`Fin 0` 上没有机器，所以必须另外给一台）。 -/
def spaceDeciderDefault : SpaceDecider :=
  { k := 1, m := 1, d := 0
    M := TM.ofData (decodeData 1 1 (by decide) (by decide) 0) }

/-- 用代码 `c` 造一台 `Fin K` 状态、`Fin M` 字母表的空间判定机。
`K = 0 ∨ M = 0` 时返回兜底机（这些编号本来就不对应任何真机器）。 -/
def spaceDeciderAt (K M d c : ℕ) : SpaceDecider :=
  if hK : K = 0 then spaceDeciderDefault
  else if hM : M = 0 then spaceDeciderDefault
  else
    { k := K, m := M, d := d
      M := TM.ofData (decodeData K M (Nat.pos_of_ne_zero hK) (Nat.pos_of_ne_zero hM) c) }

/-- **命中**：`c := encodeData (TM.toData N)` 造出来的就是 `(K, M, N, d)`（无 cast）。 -/
theorem spaceDeciderAt_encode (K M d : ℕ) (hK : 0 < K) (hM : 0 < M)
    (N : TM (Fin K) (Fin M)) :
    spaceDeciderAt K M d (encodeData (TM.toData N)) = ⟨K, M, N, d⟩ := by
  have hK0 : K ≠ 0 := by omega
  have hM0 : M ≠ 0 := by omega
  simp only [spaceDeciderAt, hK0, hM0, dif_neg, not_false_eq_true,
    decodeData_encodeData K M hK hM (TM.toData N)]
  rfl

/-- 存在形式（枚举命中）。 -/
theorem spaceDeciderAt_hits (K M d : ℕ) (hK : 0 < K) (hM : 0 < M)
    (N : TM (Fin K) (Fin M)) :
    ∃ c : ℕ, spaceDeciderAt K M d c = ⟨K, M, N, d⟩ :=
  ⟨encodeData (TM.toData N), spaceDeciderAt_encode K M d hK hM N⟩

/-! ## 2. 全 ℕ 编号 -/

/-- `SpaceDecider` → 编号：存 `(k+1, m+1, d, 机器代码)`。
存 `k+1` 是为了解码能用 `Nat.pred`，而 `Nat.pred (k+1) = k` 是 `rfl`。 -/
def spaceDeciderCode (s : SpaceDecider) : ℕ :=
  Nat.pair (s.k + 1) (Nat.pair (s.m + 1) (Nat.pair s.d (encodeData (TM.toData s.M))))

/-- 编号 → `SpaceDecider`（可计算：只用 `Nat.unpair` / `Nat.pred` / `decodeData`）。 -/
def spaceDeciderOf (N : ℕ) : SpaceDecider :=
  spaceDeciderAt (Nat.pred N.unpair.1) (Nat.pred N.unpair.2.unpair.1)
    N.unpair.2.unpair.2.unpair.1 N.unpair.2.unpair.2.unpair.2

/-- 编号四个分量的拆包引理（都是纯 ℕ 等式，`simp` 可证）。 -/
theorem spaceDeciderCode_fst (s : SpaceDecider) :
    (spaceDeciderCode s).unpair.1 = s.k + 1 := by
  simp [spaceDeciderCode]

theorem spaceDeciderCode_snd_fst (s : SpaceDecider) :
    (spaceDeciderCode s).unpair.2.unpair.1 = s.m + 1 := by
  simp [spaceDeciderCode]

theorem spaceDeciderCode_d (s : SpaceDecider) :
    (spaceDeciderCode s).unpair.2.unpair.2.unpair.1 = s.d := by
  simp [spaceDeciderCode]

theorem spaceDeciderCode_c (s : SpaceDecider) :
    (spaceDeciderCode s).unpair.2.unpair.2.unpair.2 = encodeData (TM.toData s.M) := by
  simp [spaceDeciderCode]

/-- **往返**：编号解回来就是原机器。 -/
theorem spaceDeciderOf_code (s : SpaceDecider) : spaceDeciderOf (spaceDeciderCode s) = s := by
  obtain ⟨k, m, M, d⟩ := s
  have hk : 0 < k := Nat.zero_lt_of_lt M.start.isLt
  have hm : 0 < m := Nat.zero_lt_of_lt M.blank.isLt
  have e1 : Nat.pred (spaceDeciderCode ⟨k, m, M, d⟩).unpair.1 = k := by
    rw [spaceDeciderCode_fst]; rfl
  have e2 : Nat.pred (spaceDeciderCode ⟨k, m, M, d⟩).unpair.2.unpair.1 = m := by
    rw [spaceDeciderCode_snd_fst]; rfl
  have e3 : (spaceDeciderCode ⟨k, m, M, d⟩).unpair.2.unpair.2.unpair.1 = d :=
    spaceDeciderCode_d _
  have e4 : (spaceDeciderCode ⟨k, m, M, d⟩).unpair.2.unpair.2.unpair.2
      = encodeData (TM.toData M) := spaceDeciderCode_c _
  simp only [spaceDeciderOf, e1, e2, e3, e4]
  exact spaceDeciderAt_encode k m d hk hm M

/-- **满射**：每个 `SpaceDecider` 都出现在枚举里。 -/
theorem spaceDeciderOf_surjective : Surjective spaceDeciderOf :=
  fun s => ⟨spaceDeciderCode s, spaceDeciderOf_code s⟩

/-- **空间界无界**：枚举里 `d` 没有统一上界（`upspaceOracle` 的空间账真正的麻烦所在）。 -/
theorem spaceDeciderOf_d_unbounded (D : ℕ) : ∃ i : ℕ, D < (spaceDeciderOf i).d := by
  refine ⟨spaceDeciderCode ⟨1, 1, spaceDeciderDefault.M, D + 1⟩, ?_⟩
  rw [spaceDeciderOf_code]
  simp

/-! ## 3. 可计算的 space oracle -/

/-- 可计算的 space oracle：解 `tagEncode`，然后在带子上跑那台机器。 -/
def upspaceOracleC (w : List Bool) : Bool :=
  match tagDecode w with
  | none => false
  | some (i, x) =>
      acceptsInSpace (spaceDeciderOf i).M x
        (x.length ^ (spaceDeciderOf i).d + (spaceDeciderOf i).d)

/-- **等价性**：`upspaceOracleC` 就是 `upspaceOracle` 那个 `∃` 判定（可计算版本）。 -/
theorem upspaceOracleC_iff (w : List Bool) :
    upspaceOracleC w = true ↔
      ∃ i : ℕ, ∃ x : List Bool,
        w = tagEncode i x ∧
          acceptsInSpace (spaceDeciderOf i).M x
            (x.length ^ (spaceDeciderOf i).d + (spaceDeciderOf i).d) = true := by
  constructor
  · intro h
    rcases hw : tagDecode w with _ | ⟨i, x⟩
    · simp [upspaceOracleC, hw] at h
    · have h' : acceptsInSpace (spaceDeciderOf i).M x
          (x.length ^ (spaceDeciderOf i).d + (spaceDeciderOf i).d) = true := by
        simpa [upspaceOracleC, hw] using h
      exact ⟨i, x, tagDecode_sound hw, h'⟩
  · rintro ⟨i, x, rfl, hacc⟩
    simp [upspaceOracleC, tagDecode_tagEncode, hacc]

/-- `tagEncode` 上的干净形式。 -/
theorem upspaceOracleC_tag_iff (i : ℕ) (x : List Bool) :
    upspaceOracleC (tagEncode i x) = true ↔
      acceptsInSpace (spaceDeciderOf i).M x
        (x.length ^ (spaceDeciderOf i).d + (spaceDeciderOf i).d) = true := by
  constructor
  · intro h
    have hw : tagDecode (tagEncode i x) = some (i, x) := tagDecode_tagEncode i x
    simpa [upspaceOracleC, hw] using h
  · intro h
    simp [upspaceOracleC, tagDecode_tagEncode, h]

/-- 可计算的 space 语言切片。 -/
def spaceLangC (i : ℕ) : Language :=
  {x | acceptsInSpace (spaceDeciderOf i).M x
    (x.length ^ (spaceDeciderOf i).d + (spaceDeciderOf i).d) = true}

theorem spaceLangC_iff_oracle (i : ℕ) (x : List Bool) :
    x ∈ spaceLangC i ↔ upspaceOracleC (tagEncode i x) = true := by
  simp [spaceLangC, upspaceOracleC_tag_iff]

end PvsNP

#print axioms PvsNP.spaceDeciderAt_encode
#print axioms PvsNP.spaceDeciderOf_code
#print axioms PvsNP.spaceDeciderOf_surjective
#print axioms PvsNP.spaceDeciderOf_d_unbounded
#print axioms PvsNP.upspaceOracleC_iff
#print axioms PvsNP.upspaceOracleC_tag_iff
