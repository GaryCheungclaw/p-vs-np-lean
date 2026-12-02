/-
# L8c · 公式编码：把 ∀∃ 前缀的公式写成带面

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 交付

机器此前只会读「赋值带面」，没有「公式」这一层。这里补上：**带量词前缀的公式**，
以及它在同一条单带上的**逐格编码**。

公式 `QF n`（`n` = 变量个数 = 下标空间 `{0,…,n}`）：

* `frames : List (QFrame n)` —— 量词前缀，每个框 `(τ, lo, hi)`：
  量词类型 `τ ∈ {∀,∃}` + 区间 `[lo, hi)`（端点 `Fin (n+1)`，即落在变量范围内）；
* `atom : Fin (n+1)` —— 原子的位置码（前缀固定后，原子由 `n+1` 个码之一指明）。

编码（`encodeQF`，宽度参数 `W n = log₂ n + 2`，沿用 `encVal` 二进制低位在前）：

```
md :: τ :: encVal(W,lo) ++ encVal(W,hi)          -- 每个量词框
...
md :: md :: encVal(W,atom)                        -- 双 md 终止符 + 原子位置
```

即「量词标记 + 区间 + 原子位置」，每个数字段 `W n` 格，**全用已有 4 个带符号
(`bl/md/z0/z1`)，不新增字母表**。

## 为什么宽度 `W n` 够（无歧义的关键）

端点 `lo,hi,atom : Fin (n+1)` 满足 `< n+1`，而 `n < 2^(W n)`（`lt_two_pow_W`），
故每个值都 `< 2^(W n)`，`W n` 位二进制编码**单射**——`decode_encode` 因而是
**无条件往返恒等**（不是「大致能解回来」，见 §4 的 `decode_encode`）。

## 长度闭式

`|encodeQF n φ| = k·(2 + 2·W n) + 2 + W n`，`k = φ.frames.length`
（`k` 个量词框 + 终止符 2 格 + 原子 `W n` 格）。见 `encodeQF_length` / `qf_size`。

诚实标注：本编码是**公式的结构编码**（只依赖 `frames` 的结构与区间/原子码），
不读带面上的活跃内容、不依赖任何求值结果；把这段带面喂进 `realTM7` 的解释器
（`SavitchRealTQBF2`）是下一步，本卡只做「编码器 + 解码器 + 往返」。
-/

import PvsNP.SavitchStackTM
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchFormulaEnc

open SavitchStackTM

/-! ## §1 量词与公式类型 -/

/-- 量词：全称 / 存在。 -/
inductive Quant
  | all | ex
  deriving DecidableEq, Repr

/-- 量词的带符号：`∀ ↦ z1`、`∃ ↦ z0`（与 `frameT` 的 `τ` 位同口径）。 -/
def Quant.sg : Quant → SG
  | .all => SG.z1
  | .ex => SG.z0

/-- 一个量词框：类型 + 区间 `[lo, hi)`（端点在 `{0,…,n}` 内）。 -/
structure QFrame (n : ℕ) where
  q : Quant
  lo : Fin (n + 1)
  hi : Fin (n + 1)
  deriving DecidableEq, Repr

/-- 带 ∀∃ 前缀的公式：量词框序列 + 原子位置码。 -/
structure QF (n : ℕ) where
  frames : List (QFrame n)
  atom : Fin (n + 1)
  deriving DecidableEq, Repr

/-- 宽度够用：`n < 2^(W n)`（`W n = log₂ n + 2`）。 -/
theorem lt_two_pow_W (n : ℕ) : n < 2 ^ W n := by
  have h : n < 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) n
  unfold W
  calc n < 2 ^ (Nat.log2 n + 1) := h
    _ ≤ 2 ^ (Nat.log2 n + 2) := by
        apply Nat.pow_le_pow_right (by norm_num) (by omega)

/-- 任何 `Fin (n+1)` 的值都落在 `W n` 位内。 -/
theorem fin_lt_pow_W (n : ℕ) (a : Fin (n + 1)) : a.val < 2 ^ W n := by
  have h1 : a.val < n + 1 := a.isLt
  have h2 : n < 2 ^ W n := lt_two_pow_W n
  omega

/-! ## §2 二进制字段解码器 `decVal` -/

/-- 读 `k` 格（低位在前）解出一个自然数，返回「值 + 剩余带面」。 -/
def decVal : ℕ → List SG → Option (ℕ × List SG)
  | 0, l => some (0, l)
  | _ + 1, [] => none
  | k + 1, SG.z0 :: t => Option.map (fun p => (2 * p.1, p.2)) (decVal k t)
  | k + 1, SG.z1 :: t => Option.map (fun p => (2 * p.1 + 1, p.2)) (decVal k t)
  | _ + 1, _ :: _ => none

/-- `encVal` 逐格展开：低位 + `(w+1)` 位编码的其余部分 = `w` 位编码的 `v/2`。 -/
theorem encVal_succ (w v : ℕ) :
    encVal (w + 1) v
      = (if v % 2 = 1 then SG.z1 else SG.z0) :: encVal w (v / 2) := by
  unfold encVal
  rw [List.range_succ_eq_map, List.map_cons]
  congr 1
  · simp
  · rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    have h : v / 2 ^ (i + 1) = v / 2 / 2 ^ i := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    simp only [h]

/-- **解码器是编码器的左逆**：`w` 位内（`v < 2^w`）往返恒等。 -/
theorem decVal_encVal : ∀ (w v : ℕ) (rest : List SG), v < 2 ^ w →
    decVal w (encVal w v ++ rest) = some (v, rest)
  | 0, v, rest, h => by
      simp only [pow_zero] at h
      have hv : v = 0 := by omega
      subst hv
      simp [encVal, decVal]
  | w + 1, v, rest, h => by
      rw [encVal_succ]
      simp only [List.cons_append]
      have h2 : v / 2 < 2 ^ w := by
        have : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; ring
        omega
      by_cases h1 : v % 2 = 1
      · simp only [h1, ↓reduceIte, decVal, Option.map_some]
        rw [decVal_encVal w (v / 2) rest h2]
        simp only [Option.map_some]
        have hv : 2 * (v / 2) + 1 = v := by omega
        rw [hv]
      · have h0 : v % 2 = 0 := by
          have := Nat.mod_lt v (by norm_num : 0 < 2)
          omega
        simp only [h1, ↓reduceIte, decVal, Option.map_some]
        rw [decVal_encVal w (v / 2) rest h2]
        simp only [Option.map_some]
        have hv : 2 * (v / 2) = v := by omega
        rw [hv]

/-! ## §3 编码器：`encFrame` / `encodeFrames` / `encodeQF` -/

/-- 一个量词框的带面：`md :: τ :: encVal lo ++ encVal hi`（`2 + 2W` 格）。 -/
def encFrame (n : ℕ) (f : QFrame n) : List SG :=
  SG.md :: Quant.sg f.q :: (encVal (W n) f.lo.val ++ encVal (W n) f.hi.val)

/-- 框长闭式：`2 + 2W n`。 -/
theorem encFrame_length (n : ℕ) (f : QFrame n) :
    (encFrame n f).length = 2 + 2 * W n := by
  simp [encFrame, encVal_length]
  ring

/-- 前缀的逐框拼接。 -/
def encodeFrames (n : ℕ) : List (QFrame n) → List SG
  | [] => []
  | f :: fs => encFrame n f ++ encodeFrames n fs

/-- 前段长度闭式：`k·(2 + 2W n)`。 -/
theorem encodeFrames_length (n : ℕ) (fs : List (QFrame n)) :
    (encodeFrames n fs).length = fs.length * (2 + 2 * W n) := by
  induction fs with
  | nil => simp [encodeFrames]
  | cons f fs ih =>
      simp only [encodeFrames, List.length_append, encFrame_length, List.length_cons, ih]
      ring

/-- **完整编码**：量词框序列 + 终止符 `md :: md` + 原子位置。 -/
def encodeQF (n : ℕ) (φ : QF n) : List SG :=
  encodeFrames n φ.frames ++ (SG.md :: SG.md :: encVal (W n) φ.atom.val)

/-- **长度闭式（验收 4）**：`k·(2+2W n) + 2 + W n`。 -/
theorem encodeQF_length (n : ℕ) (φ : QF n) :
    (encodeQF n φ).length = φ.frames.length * (2 + 2 * W n) + 2 + W n := by
  unfold encodeQF
  rw [List.length_append, encodeFrames_length]
  simp only [List.length_cons, encVal_length]
  ring

/-- 公式规模到编码长度的函数（同一闭式的可调用版本）。 -/
def qf_size (n : ℕ) (φ : QF n) : ℕ :=
  φ.frames.length * (2 + 2 * W n) + 2 + W n

theorem qf_size_eq (n : ℕ) (φ : QF n) : (encodeQF n φ).length = qf_size n φ :=
  encodeQF_length n φ

/-! ## §4 解码器：`decodeFrame` / `decodeQF` -/

/-- 读一个量词框（`τ` 已给定，带面从 `τ` 之后开始）。 -/
def decodeFrame (n : ℕ) (q : Quant) (t : List SG) : Option (QFrame n × List SG) :=
  match decVal (W n) t with
  | some (lo, t1) =>
      match decVal (W n) t1 with
      | some (hi, t2) =>
          some (⟨q, ⟨lo % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩,
                    ⟨hi % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩⟩, t2)
      | none => none
  | none => none

/-- 带燃料的公式解码：每读一个框燃料减一，故结构递归终止。 -/
def decodeQFGo (n : ℕ) : ℕ → List SG → Option (QF n)
  | 0, _ => none
  | _ + 1, SG.md :: SG.md :: t =>
      match decVal (W n) t with
      | some (a, []) =>
          some ⟨[], ⟨a % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩⟩
      | _ => none
  | k + 1, SG.md :: SG.z0 :: t =>
      (decodeFrame n .ex t).bind (fun p =>
        (decodeQFGo n k p.2).map (fun φ => ⟨p.1 :: φ.frames, φ.atom⟩))
  | k + 1, SG.md :: SG.z1 :: t =>
      (decodeFrame n .all t).bind (fun p =>
        (decodeQFGo n k p.2).map (fun φ => ⟨p.1 :: φ.frames, φ.atom⟩))
  | _ + 1, _ => none

/-- 公式解码：燃料给足（带面长度 + 1 一定够：每框至少吃 4 格）。 -/
def decodeQF (n : ℕ) (l : List SG) : Option (QF n) :=
  decodeQFGo n (l.length + 1) l

/-- 框解码器是框编码器的左逆（按字段直接陈述，避开投影） -/
theorem decodeFrame_encFrame (n : ℕ) (q : Quant)
    (lo hi : Fin (n + 1)) (rest : List SG) :
    decodeFrame n q (encVal (W n) lo.val ++ (encVal (W n) hi.val ++ rest))
      = some (⟨q, lo, hi⟩, rest) := by
  unfold decodeFrame
  rw [decVal_encVal (W n) lo.val (encVal (W n) hi.val ++ rest) (fin_lt_pow_W n lo)]
  dsimp only
  rw [decVal_encVal (W n) hi.val rest (fin_lt_pow_W n hi)]
  dsimp only
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  simp [Nat.mod_eq_of_lt lo.isLt, Nat.mod_eq_of_lt hi.isLt]

/-- **往返恒等（唯一验收）**：燃料足够时 `decodeQFGo ∘ encodeFrames = some`。 -/
theorem decodeQFGo_frames (n : ℕ) :
    ∀ (fs : List (QFrame n)) (a : Fin (n + 1)) (k : ℕ),
      (encodeFrames n fs ++ (SG.md :: SG.md :: encVal (W n) a.val)).length + 1 ≤ k →
      decodeQFGo n k (encodeFrames n fs ++ (SG.md :: SG.md :: encVal (W n) a.val))
        = some ⟨fs, a⟩
  | [], a, k, hk => by
      have hk1 : 1 ≤ k := by
        have : 0 < (encodeFrames n [] ++ (SG.md :: SG.md :: encVal (W n) a.val)).length := by
          simp [encodeFrames]
        omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [encodeFrames, List.nil_append, decodeQFGo]
      have hdec := decVal_encVal (W n) a.val [] (fin_lt_pow_W n a)
      simp only [List.append_nil] at hdec
      rw [hdec]
      dsimp only
      simp only [Option.some.injEq]
      simp [Nat.mod_eq_of_lt a.isLt]
  | f :: fs, a, k, hk => by
      obtain ⟨q, lo, hi⟩ := f
      have hk1 : 1 ≤ k := by
        have : 0 < (encodeFrames n (⟨q, lo, hi⟩ :: fs)
            ++ (SG.md :: SG.md :: encVal (W n) a.val)).length := by
          simp [encodeFrames]
        omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      cases q with
      | all =>
          have hlen : (encFrame n ⟨.all, lo, hi⟩).length = 2 + 2 * W n :=
            encFrame_length n _
          have hW : 2 ≤ W n := by unfold W; omega
          have hk' : (encodeFrames n fs
              ++ (SG.md :: SG.md :: encVal (W n) a.val)).length + 1 ≤ k' := by
            rw [List.length_append]
            simp only [encodeFrames, List.length_append, encFrame_length] at hk
            omega
          simp only [encodeFrames, Quant.sg, encFrame, List.cons_append, List.append_assoc,
            decodeQFGo]
          rw [decodeFrame_encFrame]
          simp only [Option.bind_some, Option.map_some]
          rw [decodeQFGo_frames n fs a k' hk']
          rfl
      | ex =>
          have hlen : (encFrame n ⟨.ex, lo, hi⟩).length = 2 + 2 * W n :=
            encFrame_length n _
          have hW : 2 ≤ W n := by unfold W; omega
          have hk' : (encodeFrames n fs
              ++ (SG.md :: SG.md :: encVal (W n) a.val)).length + 1 ≤ k' := by
            rw [List.length_append]
            simp only [encodeFrames, List.length_append, encFrame_length] at hk
            omega
          simp only [encodeFrames, Quant.sg, encFrame, List.cons_append, List.append_assoc,
            decodeQFGo]
          rw [decodeFrame_encFrame]
          simp only [Option.bind_some, Option.map_some]
          rw [decodeQFGo_frames n fs a k' hk']
          rfl

/-- 主验收：任意公式，编码后解码原样取回（无条件）。 -/
theorem decode_encode (n : ℕ) (φ : QF n) :
    decodeQF n (encodeQF n φ) = some φ := by
  unfold decodeQF encodeQF
  simpa using decodeQFGo_frames n φ.frames φ.atom _ (le_refl _)

/-! ## §5 具体例子：`∀x∃y (x∧y)` -/

/-- `∀x∈{0} ∃y∈{1} (x∧y)`：两框，原子码 1。 -/
def eg : QF 2 where
  frames :=
    [ ⟨.all, ⟨0, by decide⟩, ⟨1, by decide⟩⟩,
      ⟨.ex, ⟨1, by decide⟩, ⟨2, by decide⟩⟩ ]
  atom := ⟨1, by decide⟩

/-- 例子的编码长度：`2·(2+2·3) + 2 + 3 = 21`。 -/
theorem eg_length : (encodeQF 2 eg).length = 21 := by decide

/-- 例子的往返恒等（具体见证，不是抽象断言）。 -/
theorem eg_roundtrip : decodeQF 2 (encodeQF 2 eg) = some eg :=
  decode_encode 2 eg

-- 打印完整编码带面
#eval encodeQF 2 eg

-- 解回来应是原公式
#eval decodeQF 2 (encodeQF 2 eg)

#print axioms decode_encode
#print axioms encodeQF_length
#print axioms eg_roundtrip

end SavitchFormulaEnc
end PvsNP
