import PvsNP.NaturalTruthTable
import PvsNP.NaturalDensity
import PvsNP.NaturalHybrid

/-!
# 步骤二 · L1↔L2 桥：真值表视角 ↔ 块族视角（S2-N6-bridge）

本文件把两个视角接起来，供后面的组装层同时使用：

* **真值表视角**（`NaturalTruthTable` / `NaturalProofs`）：`BoolFn m`、`truthTable`、`concatFnSplit`。
* **块族视角**（`NaturalHybrid`）：`Blocks k n := Fin (2 ^ k) → BoolFn n`、`PrUnif`、`PrGen`、
  `PrUnifBlk`、`PrGenBlk`，以及 `NaturalDensity` 的 `PrU` / `PrG`。

不修改任何既有 `.lean`。

## 交付

1. `blocksOf` + `concatFnSplit_blocksOf` / `blocksOf_concatFnSplit`：
   `BoolFn (k + n) ≃ Blocks k n` 的显式双射（与 `concatFnSplit` 互逆）。
2. `PrUnif_eq_PrU`：`Blocks k n` 上的均匀比例 = `BoolFn (k+n)` 上「原像」的均匀比例。
3. `PrGenBlk_eq_PrG`：单块生成器比例 = `PrG`（`k ≡ t`）在同一层的比例。
4. 文件末尾：L4 组装备忘（注释）。

## ⚠️ 任务卡两处陈述类型不成立，已做最小修正（数学内容未放宽）

**第 2 条**原文

```lean
theorem PrUnif_eq_PrU (k n : ℕ) (T : Set (Blocks k n)) :
    PrUnif T = PrU (fun _ => {f : BoolFn (k + n) | blocksOf f ∈ T}) n
```

两处类型错误：

1. `Property := (n : ℕ) → Set (BoolFn n)`，故 `fun _ => {f : BoolFn (k + n) | …}` 的类型是
   `ℕ → Set (BoolFn (k + n))`，**不是** `Property`（第 `m` 个分量必须是 `Set (BoolFn m)`）。
2. 末位下标写 `n`：但 `PrUnif` 的分母是 `|Blocks k n| = 2 ^ (2 ^ (k + n))`，而 `PrU C n` 的分母是
   `2 ^ (2 ^ n)`。任务卡自带的提示也写明「`PrU` 分母是 `2^(2^(k+n))`」，可见本意是**在下标 `k + n` 处**取值。
   （`|Blocks k n| = (2 ^ (2 ^ n)) ^ (2 ^ k) = 2 ^ (2 ^ n * 2 ^ k) = 2 ^ (2 ^ (k + n))`，见 `card_blocks`。）

修正方式（不改数学内容）：引入 `unifLift T : Property`，在第 `k + n` 层就是
`{f : BoolFn (k + n) | blocksOf f ∈ T}`（用 `hm ▸ ·` 沿类型等式搬运整集合，`m = k+n` 时退化为原集合），
其余层填 `∅`。于是

```lean
PrUnif T = PrU (unifLift T) (k + n)
```

**第 3 条**原文

```lean
theorem PrGenBlk_eq_PrG (t n : ℕ) (h : Fin (2 ^ t) → BoolFn n) (S : Set (BoolFn n)) :
    PrGenBlk h S = PrG (fun _ => t) (fun _ => h) (fun _ => S) n
```

同样两处类型错误：`PrG` 要求 `G : ∀ m, Fin (2 ^ (k m)) → BoolFn m` 与 `C : Property`，
而 `fun _ => h` 的类型是 `ℕ → (Fin (2^t) → BoolFn n)`、`fun _ => S : ℕ → Set (BoolFn n)`，
都不是随下标变化的族。修正：`blkLiftGen h`、`blkLiftProp S` 在第 `n` 层退化为 `h`、`S`，其余层填退化值，于是

```lean
PrGenBlk h S = PrG (fun _ => t) (blkLiftGen h) (blkLiftProp S) n
```

（本条本质是 `rfl`/`simp` 级：两侧在 `n` 层逐字相同。）
-/

namespace PvsNP.Natural

open Classical

attribute [local instance] Classical.propDecidable

/-! ## 1. 位拼接 `mix` 与块分解 `blocksOf` -/

section Blocks

variable {k n : ℕ}

/-- 把「块号（高 `k` 位）+ 块内向量（低 `n` 位）」拼成 `k + n` 位输入。
低 `n` 位取自 `v`，高 `k` 位取自块号 `j` 的二进制（LSB-first），与 `blockOf`/`offsetOf` 同约定。 -/
noncomputable def mix (j : Fin (2 ^ k)) (v : Fin n → Bool) : Fin (k + n) → Bool :=
  fun i => if h : (i : ℕ) < n then v ⟨i.val, h⟩ else Nat.testBit j.val ((i : ℕ) - n)

/-- `mix` 的逐点公式（低 `n` 位）。 -/
theorem mix_apply_low (j : Fin (2 ^ k)) (v : Fin n → Bool) (i : Fin (k + n))
    (h : (i : ℕ) < n) : mix j v i = v ⟨i.val, h⟩ := by
  unfold mix
  rw [dite_eq_left h]

/-- `mix` 的逐点公式（高 `k` 位）。 -/
theorem mix_apply_high (j : Fin (2 ^ k)) (v : Fin n → Bool) (i : Fin (k + n))
    (h : ¬ (i : ℕ) < n) : mix j v i = Nat.testBit j.val ((i : ℕ) - n) := by
  unfold mix
  rw [dite_eq_right h]

/-- 低 `n` 位：`mix` 在块内下标处取出 `v`。 -/
theorem mix_low (j : Fin (2 ^ k)) (v : Fin n → Bool) (i : Fin n) :
    mix j v ⟨i.val, by omega⟩ = v i := by
  rw [mix_apply_low j v ⟨i.val, by omega⟩ i.isLt]

/-- 高 `k` 位：`mix` 在块号位处取出 `j` 的二进制。 -/
theorem mix_high (j : Fin (2 ^ k)) (v : Fin n → Bool) (i : Fin k) :
    mix j v ⟨n + i.val, by omega⟩ = Nat.testBit j.val i.val := by
  rw [mix_apply_high j v ⟨n + i.val, by omega⟩ (by dsimp only; omega)]
  dsimp only
  congr 1
  omega

/-- `offsetOf` 的第 `i` 位还原输入的第 `i` 位（低 `n` 位）。 -/
theorem offsetOf_apply (x : Fin (k + n) → Bool) (i : Fin n) :
    Nat.testBit (offsetOf (k := k) (n := n) x).val i.val = x ⟨i.val, by omega⟩ := by
  show Nat.testBit (Nat.ofBits (fun j : Fin n => x ⟨j.val, by omega⟩)) i.val = _
  rw [Nat.testBit_ofBits_lt _ _ i.isLt]

/-- `blockOf` 的第 `i` 位还原输入的第 `n + i` 位（高 `k` 位）。 -/
theorem blockOf_apply (x : Fin (k + n) → Bool) (i : Fin k) :
    Nat.testBit (blockOf (k := k) (n := n) x).val i.val = x ⟨n + i.val, by omega⟩ := by
  show Nat.testBit (Nat.ofBits (fun j : Fin k => x ⟨n + j.val, by omega⟩)) i.val = _
  rw [Nat.testBit_ofBits_lt _ _ i.isLt]

/-- **块分解**：把 `BoolFn (k + n)` 拆成 `2 ^ k` 个块，每块 `BoolFn n`。
第 `j` 块的输入向量取法就是 `mix`（与 `concatFnSplit` 完全互逆）。 -/
noncomputable def blocksOf {k n : ℕ} (f : BoolFn (k + n)) : Blocks k n :=
  fun j v => f (mix j v)

/-- `blockOf (mix j v) = j`。 -/
theorem blockOf_mix (j : Fin (2 ^ k)) (v : Fin n → Bool) :
    blockOf (k := k) (n := n) (mix j v) = j := by
  apply Fin.ext
  show Nat.ofBits (fun i : Fin k => mix j v ⟨n + i.val, by omega⟩) = j.val
  rw [show (fun i : Fin k => mix j v ⟨n + i.val, by omega⟩)
        = (fun i : Fin k => Nat.testBit j.val i.val) from funext fun i => mix_high j v i]
  rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt j.isLt]

/-- 块内偏移向量的还原：`offsetOf (mix j v)` 逐位等于 `v`。 -/
theorem offsetVec_mix (j : Fin (2 ^ k)) (v : Fin n → Bool) :
    (fun i : Fin n => Nat.testBit (offsetOf (k := k) (n := n) (mix j v)).val i.val) = v := by
  funext i
  rw [offsetOf_apply]
  exact mix_low j v i

/-- `mix` 与 `blockOf`/`offsetOf` 互逆（拆了再拼回 `x`）。 -/
theorem mix_blockOf_offsetOf (x : Fin (k + n) → Bool) :
    mix (blockOf (k := k) (n := n) x)
        (fun i : Fin n => Nat.testBit (offsetOf (k := k) (n := n) x).val i.val) = x := by
  funext i
  by_cases h : (i : ℕ) < n
  · rw [mix, dite_eq_left h]
    exact offsetOf_apply x ⟨i.val, h⟩
  · rw [mix, dite_eq_right h]
    have hi : i.val - n < k := by omega
    rw [blockOf_apply x ⟨i.val - n, hi⟩]
    congr 1
    exact Fin.ext (by simp; omega)

/-- **`concatFnSplit` 左逆**：先拆块再拼回，得到原函数。 -/
theorem concatFnSplit_blocksOf {k n : ℕ} (f : BoolFn (k + n)) :
    concatFnSplit (blocksOf f) = f := by
  funext x
  show f (mix (blockOf x) (fun i : Fin n => Nat.testBit (offsetOf x).val i.val)) = f x
  rw [mix_blockOf_offsetOf]

/-- **`concatFnSplit` 右逆**：先拼再拆块，得到原块族。 -/
theorem blocksOf_concatFnSplit {k n : ℕ} (b : Blocks k n) :
    blocksOf (concatFnSplit b) = b := by
  funext j v
  show concatFn b (blockOf (mix j v), offsetOf (mix j v)) = b j v
  rw [concatFn, blockOf_mix, offsetVec_mix]

/-- `|Blocks k n| = 2 ^ (2 ^ (k + n))`。 -/
theorem card_blocks (k n : ℕ) : Fintype.card (Blocks k n) = 2 ^ (2 ^ (k + n)) := by
  show Fintype.card (Fin (2 ^ k) → BoolFn n) = 2 ^ (2 ^ (k + n))
  rw [Fintype.card_fun, Fintype.card_fin, fintype_card_boolFn, ← pow_mul]
  congr 1
  rw [Nat.mul_comm, ← Nat.pow_add]

/-- **原像计数**：`BoolFn (k+n)` 中「拆块后落在 `T`」的函数数 = `T` 的块数
（靠 `blocksOf` 双射）。 -/
theorem card_preimage {k n : ℕ} (T : Set (Blocks k n)) :
    (Finset.univ.filter (fun f : BoolFn (k + n) => blocksOf (k := k) (n := n) f ∈ T)).card
      = (Finset.univ.filter (fun b : Blocks k n => b ∈ T)).card := by
  have h1 : (Finset.univ.filter (fun f : BoolFn (k + n) => blocksOf f ∈ T)).card
      = Fintype.card {f : BoolFn (k + n) // blocksOf f ∈ T} :=
    (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter (fun b : Blocks k n => b ∈ T)).card
      = Fintype.card {b : Blocks k n // b ∈ T} :=
    (Fintype.card_subtype _).symm
  rw [h1, h2]
  apply Fintype.card_congr
  refine
    { toFun := fun f => ⟨blocksOf f.1, f.2⟩
      invFun := fun b => ⟨concatFnSplit b.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [blocksOf_concatFnSplit]
    exact b.2
  · intro f
    exact Subtype.ext (concatFnSplit_blocksOf f.1)
  · intro b
    exact Subtype.ext (blocksOf_concatFnSplit b.1)

end Blocks

/-! ## 2. 均匀性对齐：`PrUnif` ↔ `PrU` -/

/-- 把块族上的 `T` 抬成全 `BoolFn` 上的 `Property`：第 `k + n` 层恰是原像，其余层填 `∅`。 -/
noncomputable def unifLift {k n : ℕ} (T : Set (Blocks k n)) : Property :=
  fun m => if hm : m = k + n then hm.symm ▸ {f : BoolFn (k + n) | blocksOf (k := k) (n := n) f ∈ T}
    else ∅

theorem unifLift_apply {k n : ℕ} (T : Set (Blocks k n)) :
    unifLift T (k + n) = {f : BoolFn (k + n) | blocksOf (k := k) (n := n) f ∈ T} := by
  simp [unifLift]

/-- **均匀性对齐**：`Blocks k n` 上均匀采样的接受比例，等于 `BoolFn (k+n)` 上均匀采样
「拆块后落入 `T`」的比例（两者分母都 = `2 ^ (2 ^ (k+n))`）。 -/
theorem PrUnif_eq_PrU (k n : ℕ) (T : Set (Blocks k n)) :
    PrUnif T = PrU (unifLift T) (k + n) := by
  have hden : (Fintype.card (Blocks k n) : ℚ) = (2 : ℚ) ^ (2 ^ (k + n)) := by
    rw [card_blocks, Nat.cast_pow, Nat.cast_ofNat]
  have hnum := card_preimage (k := k) (n := n) T
  unfold PrUnif PrU
  rw [unifLift_apply, hden]
  simp only [Set.mem_ofPred_eq]
  rw [hnum]

/-! ## 3. 单块生成分布对齐：`PrGenBlk` ↔ `PrG` -/

/-- 把单块生成器 `h : Fin (2^t) → BoolFn n` 抬成 `∀ m, Fin (2^t) → BoolFn m`：
第 `n` 层是 `h`，其余层是常 `false`。 -/
noncomputable def blkLiftGen {t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) :
    ∀ m, Fin (2 ^ t) → BoolFn m :=
  fun m => if hm : m = n then (fun s => hm.symm ▸ h s) else fun _ _ => false

/-- 把单块测试 `S : Set (BoolFn n)` 抬成 `Property`：第 `n` 层是 `S`，其余层填 `∅`。 -/
noncomputable def blkLiftProp {n : ℕ} (S : Set (BoolFn n)) : Property :=
  fun m => if hm : m = n then hm.symm ▸ S else ∅

theorem blkLiftGen_apply {t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) :
    (fun s : Fin (2 ^ t) => blkLiftGen h n s) = h := by
  funext s
  simp [blkLiftGen]

theorem blkLiftProp_apply {n : ℕ} (S : Set (BoolFn n)) : blkLiftProp S n = S := by
  simp [blkLiftProp]

/-- **单块生成分布对齐**：单块取自 `h` 时 `S` 的接受比例 = `PrG`（`k ≡ t`）在第 `n` 层的比例。 -/
theorem PrGenBlk_eq_PrG (t n : ℕ) (h : Fin (2 ^ t) → BoolFn n) (S : Set (BoolFn n)) :
    PrGenBlk h S = PrG (fun _ => t) (blkLiftGen h) (blkLiftProp S) n := by
  unfold PrGenBlk PrG
  have hG : ∀ s : Fin (2 ^ t), blkLiftGen h n s = h s := fun s => congrFun (blkLiftGen_apply h) s
  have hS : blkLiftProp S n = S := blkLiftProp_apply S
  simp only [hS, hG]

/-! ## 4. L4 组装备忘（注释，不是定理）

组装层要用到的三条引理及其前提对得上否：

1. `PrUnif_eq_PrU`（本文件）——`PrUnif : Set (Blocks k n) → ℚ` 换成 `PrU (unifLift T) (k + n)`。
   前提：无（任意 `k n T` 都成立）。**注意下标是 `k + n`**，不是 `n`；
   若组装侧用的是 `PrU C n`（`C` 是原 `Property`），需先把 `C` 与 `unifLift T` 在 `k+n` 层对齐。
2. `PrGenBlk_eq_PrG`（本文件）——单块比例 `PrGenBlk h S` 换成 `PrG (fun _ => t) (blkLiftGen h) (blkLiftProp S) n`。
   前提：无。**注意** `PrG` 的 `k` 参数取常函数 `fun _ => t`（每层同 seed 长度），
   `G`/`C` 必须用 `blkLiftGen`/`blkLiftProp`（在 `n` 层退化为原对象，其余层是退化值）。
3. `hybrid_exists_two`（`NaturalHybrid`）——`δ ≤ |PrUnif T - PrGen h T| ⇒ ∃ j S, δ/2 ≤ |PrUnifBlk S - PrGenBlk h S|`。
   前提：`T : Set (Blocks 1 n)`（**只对 `k = 1` 成立**；一般 `k` 的 Stage 2 在 `NaturalHybrid` 里未完成）。
   组装时若用 `k ≥ 2`，需先补 `hybrid_exists`（一般 `k`），否则只能走 `k = 1` 的两块情形。

链条：`PrUnif T = PrU (unifLift T) (1 + n)`（`k=1`）→ `hybrid_exists_two` 给单块优势
→ `PrGenBlk_eq_PrG` 把 `PrGenBlk h S` 换成 `PrG (fun _ => t) (blkLiftGen h) (blkLiftProp S) n`
→ 与 `PrU` 的 `Large`/`PrG` 语言对接。
-/

end PvsNP.Natural

/-! ## 公理检查（应当只有 `propext` / `Classical.choice` / `Quot.sound`） -/
#print axioms PvsNP.Natural.concatFnSplit_blocksOf
#print axioms PvsNP.Natural.blocksOf_concatFnSplit
#print axioms PvsNP.Natural.card_blocks
#print axioms PvsNP.Natural.card_preimage
#print axioms PvsNP.Natural.PrUnif_eq_PrU
#print axioms PvsNP.Natural.PrGenBlk_eq_PrG
