import PvsNP.TagDecode

/-!
# 可计算的 `TMData` 数字编码（`SpaceDataCodec`）

`SpaceSim.lean` 里 `enumSpaceDecider` 走的是 `Classical.choose (exists_surjective_nat …)`，
**不可计算**：没有任何「编号 ↦ 机器表」的算法。要让不带 oracle 的机器能回答
`upspaceOracle` 的查询（从查询串里解出 `i` 并在带子上跑第 `i` 台机器），
必须先有一条**算得出来**的满射 `ℕ → SpaceDecider`。

本文件是它的地基：把一台机器（`TM (Fin k) (Fin m)`）的全部有限数据
（起始 / 接受 / 拒绝状态、空白符、输入映射、转移表）压成一个自然数，并证明往返。

编码规则（全部只用 `%`、`/`、`*`、`+` 和结构递归，不用 `Fintype.equivFin`）：

* `encDir`：`left ↦ 0`、`right ↦ 1`、`stay ↦ 2`（三位数字）；
* `encCell k m (a, b, d) = a + k * (b + m * d)`，值域 `< k * (m * 3)`（混合进制）；
* `encVec b n f`：长度 `n`、每位 `< b` 的数字向量，Horner 展开 `f 0 + b * 余下`；
* `encodeData`：五层 `Nat.pair` 打包 `(起始, 接受, 拒绝, 空白, (输入映射, 转移表))`。

反方向 `decodeData` 用 `%`/`/` 逐位取出。`decodeData_encodeData` 是往返主定理，
`encodeData_injective` 是它的直接推论。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-! ## 1. `Dir` 的三位数字 -/

/-- 方向压成 `0/1/2`。 -/
def encDir : Dir → ℕ
  | .left => 0
  | .right => 1
  | .stay => 2

/-- 数字取回方向（越界一律当 `stay`，只为让函数全）。 -/
def decDir : ℕ → Dir
  | 0 => .left
  | 1 => .right
  | _ => .stay

theorem decDir_encDir (d : Dir) : decDir (encDir d) = d := by
  cases d <;> rfl

theorem encDir_lt_three (d : Dir) : encDir d < 3 := by
  cases d <;> decide

theorem encDir_decDir {n : ℕ} (h : n < 3) : encDir (decDir n) = n := by
  interval_cases n <;> rfl

/-! ## 2. 定长数字向量：Horner 编码 -/

/-- 长度 `n`、每位 `< b` 的数字向量 → 自然数。 -/
def encVec (b : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + b * encVec b n (fun i => f i.succ)

/-- 反方向：逐位取 `% b`、`/ b`。 -/
def decVec (b : ℕ) : (n : ℕ) → ℕ → Option (Fin n → ℕ)
  | 0, _ => some (fun i => Fin.elim0 i)
  | n + 1, N => (decVec b n (N / b)).map (fun g i => Fin.cases (N % b) (fun j => g j) i)

/-- **往返**：所有分量都 `< b` 时，编码能原样解回。 -/
theorem decVec_encVec (b : ℕ) (hb : 0 < b) :
    ∀ (n : ℕ) (f : Fin n → ℕ), (∀ i, f i < b) →
      decVec b n (encVec b n f) = some f := by
  intro n
  induction n with
  | zero =>
    intro f _
    simp only [decVec, Option.some.injEq]
    funext i
    exact i.elim0
  | succ n ih =>
    intro f hf
    have hmod : (f 0 + b * encVec b n (fun i => f i.succ)) % b = f 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    have hdiv : (f 0 + b * encVec b n (fun i => f i.succ)) / b
        = encVec b n (fun i => f i.succ) := by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), Nat.zero_add]
    rw [encVec, decVec, hmod, hdiv, ih (fun i => f i.succ) (fun i => hf i.succ)]
    simp only [Option.map_some]
    congr 1
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- **值域（加一形式）**：有界向量的编码 `+ 1` 不超过 `b ^ n`。 -/
theorem encVec_succ_le (b : ℕ) (hb : 0 < b) :
    ∀ (n : ℕ) (f : Fin n → ℕ), (∀ i, f i < b) → encVec b n f + 1 ≤ b ^ n := by
  intro n
  induction n with
  | zero =>
    intro f _
    simp [encVec]
  | succ n ih =>
    intro f hf
    have hrec : encVec b n (fun i => f i.succ) + 1 ≤ b ^ n :=
      ih (fun i => f i.succ) (fun i => hf i.succ)
    rw [encVec]
    calc f 0 + b * encVec b n (fun i => f i.succ) + 1
        = (f 0 + 1) + b * encVec b n (fun i => f i.succ) := by ring
      _ ≤ b + b * encVec b n (fun i => f i.succ) := Nat.add_le_add_right (hf 0) _
      _ = b * (encVec b n (fun i => f i.succ) + 1) := by ring
      _ ≤ b * b ^ n := Nat.mul_le_mul_left b hrec
      _ = b ^ (n + 1) := by rw [Nat.pow_succ']

/-- **值域**：有界向量的编码小于 `b ^ n`。 -/
theorem encVec_lt (b : ℕ) (hb : 0 < b) (n : ℕ) (f : Fin n → ℕ)
    (hf : ∀ i, f i < b) : encVec b n f < b ^ n :=
  Nat.succ_le_iff.mp (encVec_succ_le b hb n f hf)

/-- 编码在有界向量上是单射。 -/
theorem encVec_inj (b : ℕ) (hb : 0 < b) {n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b) (h : encVec b n f = encVec b n g) :
    f = g := by
  have h1 : some f = some g := by
    rw [← decVec_encVec b hb n f hf, h, decVec_encVec b hb n g hg]
  exact Option.some.inj h1

/-! ## 3. 转移表的一格：`(状态, 符号) ↦ (状态, 符号, 方向)` -/

/-- 一格转移压成混合进制数字：状态 + `k` *（读到的符号 + `m` * 方向）。 -/
def encCell (k m : ℕ) (c : Fin k × Fin m × Dir) : ℕ :=
  c.1.val + k * (c.2.1.val + m * encDir c.2.2)

theorem encCell_lt (hk : 0 < k) (hm : 0 < m) (c : Fin k × Fin m × Dir) :
    encCell k m c < k * (m * 3) := by
  obtain ⟨a, b, d⟩ := c
  have ha : a.val < k := a.isLt
  have hb : b.val < m := b.isLt
  have hd2 : encDir d ≤ 2 := by have := encDir_lt_three d; omega
  have ht : b.val + m * encDir d < m * 3 := by
    have h1 : b.val + m * encDir d < m + m * 2 :=
      Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_left m hd2)
    have h2 : m + m * 2 = m * 3 := by ring
    rwa [h2] at h1
  have h1 : a.val + k * (b.val + m * encDir d) < k + k * (b.val + m * encDir d) :=
    Nat.add_lt_add_right ha _
  have h2 : k + k * (b.val + m * encDir d) = k * (b.val + m * encDir d + 1) := by ring
  have h3 : k * (b.val + m * encDir d + 1) ≤ k * (m * 3) :=
    Nat.mul_le_mul_left k (by omega)
  exact lt_of_lt_of_le (by rw [← h2]; exact h1) h3

/-- 一格的 `%` 取回状态。 -/
theorem encCell_mod (k m : ℕ) (c : Fin k × Fin m × Dir) :
    encCell k m c % k = c.1.val := by
  rw [encCell, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.1.isLt]

/-- 一格的 `/` 剥掉状态。 -/
theorem encCell_div (k m : ℕ) (hk : 0 < k) (c : Fin k × Fin m × Dir) :
    encCell k m c / k = c.2.1.val + m * encDir c.2.2 := by
  rw [encCell, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt c.1.isLt, Nat.zero_add]

/-! ## 4. `Bool → Fin m` 的编码（`Fin 2 → Fin m`） -/

/-- `Bool` 对应的 `Fin 2` 下标。 -/
def fin2idx : Bool → Fin 2
  | false => ⟨0, by decide⟩
  | true => ⟨1, by decide⟩

/-- `Fin 2` 下标取回 `Bool`。 -/
def fin2ToBool (i : Fin 2) : Bool := decide (i.val = 1)

theorem fin2ToBool_fin2idx (b : Bool) : fin2ToBool (fin2idx b) = b := by
  cases b <;> rfl

theorem fin2idx_fin2ToBool (i : Fin 2) : fin2idx (fin2ToBool i) = i := by
  obtain ⟨v, hv⟩ := i
  interval_cases v <;> rfl

/-! ## 5. 整台机器的编码 -/

/-- 一格的解码：先 `% k` 取状态，再 `/ k`、`% m` 取符号，`/ m` 取方向。 -/
def decCell (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (N : ℕ) : Fin k × Fin m × Dir :=
  (⟨N % k, Nat.mod_lt _ hk⟩, ⟨(N / k) % m, Nat.mod_lt _ hm⟩, decDir ((N / k) / m))

theorem decCell_encCell (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (c : Fin k × Fin m × Dir) :
    decCell k m hk hm (encCell k m c) = c := by
  obtain ⟨a, b, d⟩ := c
  show (⟨encCell k m (a, b, d) % k, _⟩, ⟨(encCell k m (a, b, d) / k) % m, _⟩,
      decDir ((encCell k m (a, b, d) / k) / m)) = (a, b, d)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Fin.ext (encCell_mod k m _)
  · refine Fin.ext ?_
    show (encCell k m (a, b, d) / k) % m = b.val
    rw [encCell_div k m hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  · show decDir ((encCell k m (a, b, d) / k) / m) = d
    have hd : encDir d = (encCell k m (a, b, d) / k) / m := by
      rw [encCell_div k m hk, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt b.isLt,
        Nat.zero_add]
    rw [← hd]
    exact decDir_encDir _

/-- 转移表 `(Fin k → Fin m → …)` 压成「行长 `m` 的行，外层行长 `k`」；
两层的 Base 相同（`k * (m * 3)`，即一格的取值范围），外层 Base 取它的 `m` 次幂。 -/
def encTable (k m : ℕ) (δ : Fin k → Fin m → Fin k × Fin m × Dir) : ℕ :=
  let B := k * (m * 3)
  encVec (B ^ m) k (fun i => encVec B m (fun j => encCell k m (δ i j)))

/-- 机器数据 → 自然数（五层 `Nat.pair`）。 -/
def encodeData {k m : ℕ} (d : TMData k m) : ℕ :=
  Nat.pair d.1.val <| Nat.pair d.2.1.val <| Nat.pair d.2.2.1.val <|
    Nat.pair d.2.2.2.1.val <|
      Nat.pair
        (encVec m 2 (fun i => (d.2.2.2.2.1 (fin2ToBool i)).val))
        (encTable k m d.2.2.2.2.2)

/-- 自然数 → 机器数据（`k`, `m` 由调用方给出并要求非零）。 -/
def decodeData (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (N : ℕ) : TMData k m :=
  let B := k * (m * 3)
  let u1 := Nat.unpair N
  let u2 := Nat.unpair u1.2
  let u3 := Nat.unpair u2.2
  let u4 := Nat.unpair u3.2
  let u5 := Nat.unpair u4.2
  let inpVec : Fin 2 → ℕ := (decVec m 2 u5.1).getD (fun _ => 0)
  let rows : Fin k → ℕ := (decVec (B ^ m) k u5.2).getD (fun _ => 0)
  let cellOf : Fin k → Fin m → Fin k × Fin m × Dir := fun i j =>
    decCell k m hk hm ((decVec B m (rows i)).getD (fun _ => 0) j)
  (⟨u1.1 % k, Nat.mod_lt _ hk⟩,
   ⟨u2.1 % k, Nat.mod_lt _ hk⟩,
   ⟨u3.1 % k, Nat.mod_lt _ hk⟩,
   ⟨u4.1 % m, Nat.mod_lt _ hm⟩,
   fun b => ⟨inpVec (fin2idx b) % m, Nat.mod_lt _ hm⟩,
   cellOf)

/-! ## 6. 往返主定理 -/

theorem decodeData_encodeData (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (d : TMData k m) :
    decodeData k m hk hm (encodeData d) = d := by
  obtain ⟨s, a, r, bl, inp, δ⟩ := d
  simp only [encodeData, decodeData, Nat.unpair_pair]
  have hB : 0 < k * (m * 3) := Nat.mul_pos hk (by omega)
  -- 三支通用的向量解码（把 `f` 留成变量，避免 `rw` 在 lambda 上匹配失败）
  have decInp : ∀ g : Fin 2 → ℕ, (∀ i, g i < m) → decVec m 2 (encVec m 2 g) = some g :=
    fun g hg => decVec_encVec m hm 2 g hg
  have decRow : ∀ g : Fin m → ℕ, (∀ j, g j < k * (m * 3)) →
      decVec (k * (m * 3)) m (encVec (k * (m * 3)) m g) = some g :=
    fun g hg => decVec_encVec (k * (m * 3)) hB m g hg
  have decRows : ∀ g : Fin k → ℕ, (∀ i, g i < (k * (m * 3)) ^ m) →
      decVec ((k * (m * 3)) ^ m) k (encVec ((k * (m * 3)) ^ m) k g) = some g :=
    fun g hg => decVec_encVec ((k * (m * 3)) ^ m) (Nat.pow_pos hB) k g hg
  simp only [encTable,
    decInp (fun i : Fin 2 => (inp (fin2ToBool i)).val) (fun i => (inp (fin2ToBool i)).isLt),
    decRows (fun i => encVec (k * (m * 3)) m (fun j => encCell k m (δ i j)))
      (fun i => encVec_lt (k * (m * 3)) hB m _ (fun j => encCell_lt hk hm _)),
    Option.getD_some]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · exact Fin.ext (Nat.mod_eq_of_lt s.isLt)
  · exact Fin.ext (Nat.mod_eq_of_lt a.isLt)
  · exact Fin.ext (Nat.mod_eq_of_lt r.isLt)
  · exact Fin.ext (Nat.mod_eq_of_lt bl.isLt)
  · funext b
    refine Fin.ext ?_
    simp only [fin2ToBool_fin2idx]
    exact Nat.mod_eq_of_lt (inp b).isLt
  · funext i j
    simp only [decRow (fun j => encCell k m (δ i j)) (fun j => encCell_lt hk hm _),
      Option.getD_some]
    exact decCell_encCell k m hk hm (δ i j)

/-- 编码单射。 -/
theorem encodeData_injective (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    Function.Injective (encodeData : TMData k m → ℕ) := by
  intro d e h
  have h1 : decodeData k m hk hm (encodeData d) = decodeData k m hk hm (encodeData e) := by
    rw [h]
  rwa [decodeData_encodeData, decodeData_encodeData] at h1

end PvsNP

#print axioms PvsNP.decVec_encVec
#print axioms PvsNP.encVec_lt
#print axioms PvsNP.encVec_inj
#print axioms PvsNP.encCell_lt
#print axioms PvsNP.decodeData_encodeData
#print axioms PvsNP.encodeData_injective
