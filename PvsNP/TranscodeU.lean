import PvsNP.HeadTM3
import PvsNP.DupTM2

/-!
# D4-1：边界转码机 `encU` / `decU`（`Option Bool` 一元块 ↔ `ΓH` 一元块）

站 H 的 Horner 求值要在**算术塔**（`ΓH` 上的 `ArithTM.mulTM` / `DupTM2.dupTM2` /
`TabTM`）里算，而链前端给的是 `Option Bool` 带
`⟨accept, [], some false, 1^k ++ [none]⟩`。边界要做一次**纯重标号**：

* `encU`：`Option Bool` 的 `1^k`（`ΓH` 上的 `ho^k`）↦ `ΓH` 一元块 `hw^k`；
* `decU`：`ΓH` 一元块 `hw^k` ↦ `Option Bool` 的 `1^k`（`ΓH` 上的 `ho^k`）。

两台机都是 `trTM s t`（把 `s^k` 整块改成 `t^k`）。三段式：

1. **标首格**：把块首写成哨兵 `hs`（`k = 0` 则一步接受）；
2. **正向改写**：往右逐格把 `s` 写成 `t`，到空白停；
3. **反向复位**：往左走回哨兵 `hs`，把它改成 `t`（此时读头正在块首、左带空、状态 accept）。

于是**出口约定 = 入口约定**（读头在块首、左带空），下游 `ArithTM` 那一整套直接能接。
步数 `2k+1`（线性 O(n)），且 `decU ∘ encU = id` 在**带层面**（`tapeBits`）成立。

符号嵌入（`Option Bool` 三符号 → `ΓH = Fin 10`）：

| `Option Bool` | `c2h` |
|---|---|
| `none`       | `hz`  |
| `some true`  | `ho`  |
| `some false` | `hx`  |

判据：零 sorry、零 admit；公理只有 `propext` / `Quot.sound`（`Classical.choice` 未用）。
-/

namespace PvsNP
namespace TranscodeU

open PvsNP.HeadTM3

set_option maxHeartbeats 800000

/-! ## 1. 符号嵌入 `Option Bool → ΓH` -/

/-- `Option Bool` 三符号嵌进 `ΓH`：`none ↦ hz`、`some true ↦ ho`、`some false ↦ hx`。 -/
def c2h : Option Bool → ΓH
  | none => hz
  | some false => hx
  | some true => ho

/-- 反向（三符号上是左逆；其余符号落到 `none`，只是补全用）。 -/
def h2c : ΓH → Option Bool :=
  fun g => if g = hz then none
    else if g = ho then some true
    else if g = hw then some true
    else if g = hx then some false
    else none

@[simp] theorem c2h_none : c2h none = hz := rfl
@[simp] theorem c2h_true : c2h (some true) = ho := rfl
@[simp] theorem c2h_false : c2h (some false) = hx := rfl

@[simp] theorem h2c_hz : h2c hz = none := by decide
@[simp] theorem h2c_ho : h2c ho = some true := by decide
@[simp] theorem h2c_hw : h2c hw = some true := by decide
@[simp] theorem h2c_hx : h2c hx = some false := by decide

/-- `h2c` 是 `c2h` 的左逆。 -/
theorem h2c_c2h (o : Option Bool) : h2c (c2h o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- 带面往返：先 `c2h` 再 `h2c`，整条带子原样。 -/
theorem map_h2c_c2h (l : List (Option Bool)) : (l.map c2h).map h2c = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [h2c_c2h, ih]

/-! ## 2. 三段式转码机 `trTM s t`：`s^k` ↦ `t^k` -/

/-- 转码机：把块 `s^k` 整块改成 `t^k`，出口读头回到块首、左带空、状态 `4`（accept）。
状态：`0` 标首格 / `1` 正向改写 / `2` 反向复位 / `4` 接受 / `5` 拒绝。 -/
def trTM (s t : ΓH) : TM ℕ ΓH where
  start := 0
  accept := 4
  reject := 5
  blank := hz
  inp := fun b => c2h (some b)
  δ := fun q g =>
    if q = 0 then (if g = hz then (4, g, Dir.stay) else (1, hs, Dir.right))
    else if q = 1 then (if g = hz then (2, g, Dir.left) else (1, t, Dir.right))
    else if q = 2 then (if g = hs then (4, t, Dir.stay) else (2, g, Dir.left))
    else (q, g, Dir.stay)

theorem trTM_not_halted (s t : ΓH) (q : ℕ) (h0 : q ≠ 4) (h1 : q ≠ 5)
    (L : List ΓH) (h : ΓH) (R : List ΓH) :
    ¬ (trTM s t).halted (cfH q L (h :: R)) := by
  simp only [TM.halted, trTM, cfH]
  omega

/-! ### 2.1 单步：标首格 / 正向改写 / 反向过格 / 反向撞哨兵 -/

theorem trTM_step_mark (s t : ΓH) (hsz : s ≠ hz) (L R : List ΓH) :
    (trTM s t).step (cfH 0 L (s :: R)) = cfH 1 (hs :: L) R := by
  have hh := trTM_not_halted s t 0 (by decide) (by decide) L s R
  rw [TM.step, if_neg hh]
  cases R with
  | nil => simp [trTM, hsz, TM.move, cfH]
  | cons b R' => simp [trTM, hsz, TM.move, cfH]

theorem trTM_step_fwd (s t : ΓH) (hsz : s ≠ hz) (L R : List ΓH) :
    (trTM s t).step (cfH 1 L (s :: R)) = cfH 1 (t :: L) R := by
  have hh := trTM_not_halted s t 1 (by decide) (by decide) L s R
  rw [TM.step, if_neg hh]
  cases R with
  | nil => simp [trTM, hsz, TM.move, cfH]
  | cons b R' => simp [trTM, hsz, TM.move, cfH]

theorem trTM_step_empty (s t : ΓH) (L R : List ΓH) :
    (trTM s t).step (cfH 0 L (hz :: R)) = cfH 4 L (hz :: R) := by
  have hh := trTM_not_halted s t 0 (by decide) (by decide) L hz R
  rw [TM.step, if_neg hh]
  simp [trTM, TM.move, cfH]

theorem trTM_step_toBack (s t : ΓH) (b : ΓH) (L' R : List ΓH) :
    (trTM s t).step (cfH 1 (b :: L') (hz :: R)) = cfH 2 L' (b :: hz :: R) := by
  have hh := trTM_not_halted s t 1 (by decide) (by decide) (b :: L') hz R
  rw [TM.step, if_neg hh]
  simp [trTM, TM.move, cfH]

theorem trTM_step_back (s t : ΓH) (hth : t ≠ hs) (b : ΓH) (L' R : List ΓH) :
    (trTM s t).step (cfH 2 (b :: L') (t :: R)) = cfH 2 L' (b :: t :: R) := by
  have hh := trTM_not_halted s t 2 (by decide) (by decide) (b :: L') t R
  rw [TM.step, if_neg hh]
  simp [trTM, hth, TM.move, cfH]

theorem trTM_step_accept (s t : ΓH) (L R : List ΓH) :
    (trTM s t).step (cfH 2 L (hs :: R)) = cfH 4 L (t :: R) := by
  have hh := trTM_not_halted s t 2 (by decide) (by decide) L hs R
  rw [TM.step, if_neg hh]
  simp [trTM, TM.move, cfH]

/-- `run 1 = step`（定义展开，`rfl` 可证）。 -/
theorem trTM_run_one (s t : ΓH) (c : Cfg ℕ ΓH) :
    (trTM s t).run 1 c = (trTM s t).step c := rfl

/-! ### 2.2 正向改写相位：`j` 步走完 `s^j` -/

theorem trTM_fwd (s t : ΓH) (hsz : s ≠ hz) :
    ∀ (j : ℕ) (L rest : List ΓH),
      (trTM s t).run j (cfH 1 L (List.replicate j s ++ hz :: rest))
        = cfH 1 ((List.replicate j t).reverse ++ L) (hz :: rest)
  | 0, L, rest => by simp [TM.run]
  | j + 1, L, rest => by
    show (trTM s t).run (j + 1) (cfH 1 L (s :: (List.replicate j s ++ hz :: rest)))
        = cfH 1 ((List.replicate (j + 1) t).reverse ++ L) (hz :: rest)
    rw [TM.run, trTM_step_fwd s t hsz L (List.replicate j s ++ hz :: rest)]
    rw [trTM_fwd s t hsz j (t :: L) rest]
    simp [List.replicate_succ, List.reverse_cons, List.append_assoc]

/-! ### 2.3 反向复位相位：走过 `m` 格 `t` 后撞哨兵接受 -/

/-- `x^(m+1) ++ (x :: R) = x^(m+2) ++ R`（拼块用）。 -/
theorem rep_succ_append (m : ℕ) (x : ΓH) (R : List ΓH) :
    List.replicate (m + 1) x ++ (x :: R) = List.replicate (m + 2) x ++ R := by
  induction m generalizing R with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ (n := i + 1) (a := x),
      List.replicate_succ (n := i + 2) (a := x), List.cons_append,
      List.cons_append, ih]

/-- 反向复位：读头压在 `t` 上、`left` 是 `t^m ++ [hs]`（哨兵在最左），
`m + 2` 步后接受、读头在块首 `t`、右带 `t^m ++ R`。 -/
theorem trTM_back (s t : ΓH) (hth : t ≠ hs) :
    ∀ (m : ℕ) (R : List ΓH),
      (trTM s t).run (m + 2) (cfH 2 (List.replicate m t ++ [hs]) (t :: R))
        = cfH 4 [] (t :: (List.replicate (m + 1) t ++ R))
  | 0, R => by
    show (trTM s t).step ((trTM s t).step (cfH 2 ([hs]) (t :: R)))
        = cfH 4 [] (t :: (List.replicate 1 t ++ R))
    rw [trTM_step_back s t hth hs [] R, trTM_step_accept s t [] (t :: R)]
    rfl
  | m + 1, R => by
    show (trTM s t).run ((m + 1) + 2)
        (cfH 2 (t :: (List.replicate m t ++ [hs])) (t :: R))
        = cfH 4 [] (t :: (List.replicate (m + 2) t ++ R))
    rw [show (m + 1) + 2 = (m + 2) + 1 from rfl, TM.run,
      trTM_step_back s t hth t (List.replicate m t ++ [hs]) R]
    rw [trTM_back s t hth m (t :: R)]
    rw [rep_succ_append m t R]

/-! ## 3. 主定理：`2k + 1` 步把 `s^k` 整块改成 `t^k`，读头回块首 -/

theorem trTM_run (s t : ΓH) (hsz : s ≠ hz) (hth : t ≠ hs)
    (k : ℕ) (rest : List ΓH) :
    (trTM s t).run (2 * k + 1) (cfH 0 [] (List.replicate k s ++ hz :: rest))
      = cfH 4 [] (List.replicate k t ++ hz :: rest) := by
  cases k with
  | zero =>
    show (trTM s t).step (cfH 0 [] (hz :: rest)) = cfH 4 [] (hz :: rest)
    rw [trTM_step_empty]
  | succ j =>
    have hA : (trTM s t).step (cfH 0 [] (List.replicate (j + 1) s ++ hz :: rest))
        = cfH 1 [hs] (List.replicate j s ++ hz :: rest) := by
      show (trTM s t).step (cfH 0 [] (s :: (List.replicate j s ++ hz :: rest))) = _
      rw [trTM_step_mark s t hsz [] (List.replicate j s ++ hz :: rest)]
    have hB : (trTM s t).run j (cfH 1 [hs] (List.replicate j s ++ hz :: rest))
        = cfH 1 (List.replicate j t ++ [hs]) (hz :: rest) := by
      have h := trTM_fwd s t hsz j [hs] rest
      simpa [rev_rep] using h
    rw [show 2 * (j + 1) + 1 = 1 + (j + (1 + (j + 1))) by omega]
    rw [TM.run_add (m := 1) (n := j + (1 + (j + 1))),
      trTM_run_one, hA]
    rw [TM.run_add (m := j) (n := 1 + (j + 1)), hB]
    rw [TM.run_add (m := 1) (n := j + 1), trTM_run_one]
    cases j with
    | zero =>
      -- 块长 1：一步转反向即撞哨兵接受
      rw [trTM_run_one]
      show (trTM s t).step ((trTM s t).step (cfH 1 ([hs]) (hz :: rest))) = _
      rw [trTM_step_toBack s t hs [] rest, trTM_step_accept s t [] (hz :: rest)]
      rfl
    | succ i =>
      -- 块长 ≥ 2：转反向一步后反向复位
      show (trTM s t).run (i + 2)
          ((trTM s t).step (cfH 1 (List.replicate (i + 1) t ++ [hs]) (hz :: rest)))
        = cfH 4 [] (List.replicate (i + 2) t ++ hz :: rest)
      rw [show List.replicate (i + 1) t ++ [hs] = t :: (List.replicate i t ++ [hs]) by
            rw [List.replicate_succ, List.cons_append]]
      rw [trTM_step_toBack s t t (List.replicate i t ++ [hs]) rest]
      show (trTM s t).run (i + 2) (cfH 2 (List.replicate i t ++ [hs]) (t :: hz :: rest))
        = cfH 4 [] (List.replicate (i + 2) t ++ hz :: rest)
      rw [trTM_back s t hth i (hz :: rest)]
      simp [List.replicate_succ]


/-! ### 3.1 推广：左带任意 `L`（链入口把 `some false` 标记格留在左带里，正好用这条） -/

/-- 反向复位（左带带 `L`）：`left = t^m ++ hs :: L`（哨兵还是最左），`m + 2` 步后
接受、读头在块首 `t`、左带回到 `L`、右带 `t^m ++ R`。 -/
theorem trTM_backL (s t : ΓH) (hth : t ≠ hs) :
    ∀ (m : ℕ) (L R : List ΓH),
      (trTM s t).run (m + 2) (cfH 2 (List.replicate m t ++ hs :: L) (t :: R))
        = cfH 4 L (t :: (List.replicate (m + 1) t ++ R))
  | 0, L, R => by
    show (trTM s t).step ((trTM s t).step (cfH 2 (hs :: L) (t :: R)))
        = cfH 4 L (t :: (List.replicate 1 t ++ R))
    rw [trTM_step_back s t hth hs L R, trTM_step_accept s t L (t :: R)]
    rfl
  | m + 1, L, R => by
    show (trTM s t).run ((m + 1) + 2)
        (cfH 2 (t :: (List.replicate m t ++ hs :: L)) (t :: R))
        = cfH 4 L (t :: (List.replicate (m + 2) t ++ R))
    rw [show (m + 1) + 2 = (m + 2) + 1 from rfl, TM.run,
      trTM_step_back s t hth t (List.replicate m t ++ hs :: L) R]
    rw [trTM_backL s t hth m L (t :: R)]
    rw [rep_succ_append m t R]

/-- **主定理（左带任意 `L`）**：`2k + 1` 步把 `cfH 0 L (s^k ++ hz :: rest)` 整块改成 `t^k`，
左带 `L` 原样保存、读头回块首。 -/
theorem trTM_runL (s t : ΓH) (hsz : s ≠ hz) (hth : t ≠ hs) (L : List ΓH)
    (k : ℕ) (rest : List ΓH) :
    (trTM s t).run (2 * k + 1) (cfH 0 L (List.replicate k s ++ hz :: rest))
      = cfH 4 L (List.replicate k t ++ hz :: rest) := by
  cases k with
  | zero =>
    show (trTM s t).step (cfH 0 L (hz :: rest)) = cfH 4 L (hz :: rest)
    rw [trTM_step_empty]
  | succ j =>
    have hA : (trTM s t).step (cfH 0 L (List.replicate (j + 1) s ++ hz :: rest))
        = cfH 1 (hs :: L) (List.replicate j s ++ hz :: rest) := by
      show (trTM s t).step (cfH 0 L (s :: (List.replicate j s ++ hz :: rest))) = _
      rw [trTM_step_mark s t hsz L (List.replicate j s ++ hz :: rest)]
    have hB : (trTM s t).run j (cfH 1 (hs :: L) (List.replicate j s ++ hz :: rest))
        = cfH 1 (List.replicate j t ++ hs :: L) (hz :: rest) := by
      have h := trTM_fwd s t hsz j (hs :: L) rest
      simpa [rev_rep] using h
    rw [show 2 * (j + 1) + 1 = 1 + (j + (1 + (j + 1))) by omega]
    rw [TM.run_add (m := 1) (n := j + (1 + (j + 1))), trTM_run_one, hA]
    rw [TM.run_add (m := j) (n := 1 + (j + 1)), hB]
    rw [TM.run_add (m := 1) (n := j + 1), trTM_run_one]
    cases j with
    | zero =>
      rw [trTM_run_one]
      show (trTM s t).step ((trTM s t).step (cfH 1 (hs :: L) (hz :: rest))) = _
      rw [trTM_step_toBack s t hs L rest, trTM_step_accept s t L (hz :: rest)]
      rfl
    | succ i =>
      show (trTM s t).run (i + 2)
          ((trTM s t).step (cfH 1 (List.replicate (i + 1) t ++ hs :: L) (hz :: rest)))
        = cfH 4 L (List.replicate (i + 2) t ++ hz :: rest)
      rw [show List.replicate (i + 1) t ++ hs :: L
            = t :: (List.replicate i t ++ hs :: L) by
            rw [List.replicate_succ, List.cons_append]]
      rw [trTM_step_toBack s t t (List.replicate i t ++ hs :: L) rest]
      show (trTM s t).run (i + 2)
          (cfH 2 (List.replicate i t ++ hs :: L) (t :: hz :: rest))
        = cfH 4 L (List.replicate (i + 2) t ++ hz :: rest)
      rw [trTM_backL s t hth i L (hz :: rest)]
      simp [List.replicate_succ]

/-! ## 4. 两台转码机 -/

/-- `encU`：`1^k`（`ho^k`）→ `ΓH` 一元块 `hw^k`。 -/
def encU : TM ℕ ΓH := trTM ho hw
/-- `decU`：`ΓH` 一元块 `hw^k` → `1^k`（`ho^k`）。 -/
def decU : TM ℕ ΓH := trTM hw ho

/-- 转码步数（线性）：`2k + 1`。 -/
def encUSteps (k : ℕ) : ℕ := 2 * k + 1
/-- 转码步数（线性）：`2k + 1`。 -/
def decUSteps (k : ℕ) : ℕ := 2 * k + 1

/-! ## 5. run 主定理（逐字） -/

/-- **`encU` 主定理**：`ho^k` 之后是 `rest`，`2k+1` 步 → 左带空、读头在块首 `hw`、状态 4。 -/
theorem encU_run (k : ℕ) (rest : List ΓH) :
    encU.run (encUSteps k) (cfH 0 [] (List.replicate k ho ++ hz :: rest))
      = cfH 4 [] (List.replicate k hw ++ hz :: rest) :=
  trTM_run ho hw (by decide) (by decide) k rest

/-- **`decU` 主定理**：`hw^k` 之后是 `rest`，`2k+1` 步 → 左带空、读头在块首 `ho`、状态 4。 -/
theorem decU_run (k : ℕ) (rest : List ΓH) :
    decU.run (decUSteps k) (cfH 0 [] (List.replicate k hw ++ hz :: rest))
      = cfH 4 [] (List.replicate k ho ++ hz :: rest) :=
  trTM_run hw ho (by decide) (by decide) k rest

/-- `encU` 从 `Option Bool` 带面看（`1^k` 用 `c2h` 写出）。 -/
theorem encU_run_bits (k : ℕ) (rest : List ΓH) :
    encU.run (encUSteps k)
        (cfH 0 [] (List.map c2h (List.replicate k (some true)) ++ hz :: rest))
      = cfH 4 [] (List.replicate k hw ++ hz :: rest) := by
  rw [List.map_replicate, c2h_true]
  exact encU_run k rest


/-- **`encU` 主定理（左带任意 `L`）**：链入口带着标记格时用它。 -/
theorem encU_runL (L : List ΓH) (k : ℕ) (rest : List ΓH) :
    encU.run (encUSteps k) (cfH 0 L (List.replicate k ho ++ hz :: rest))
      = cfH 4 L (List.replicate k hw ++ hz :: rest) :=
  trTM_runL ho hw (by decide) (by decide) L k rest

/-- **`decU` 主定理（左带任意 `L`）**。 -/
theorem decU_runL (L : List ΓH) (k : ℕ) (rest : List ΓH) :
    decU.run (decUSteps k) (cfH 0 L (List.replicate k hw ++ hz :: rest))
      = cfH 4 L (List.replicate k ho ++ hz :: rest) :=
  trTM_runL hw ho (by decide) (by decide) L k rest

/-! ## 6. 「读头复位」接口 `rehead` 与互逆 -/

/-- 只把状态换成机器起点（带子一格不动）——转码机之间的接口惯例。 -/
def rehead (c : Cfg ℕ ΓH) : Cfg ℕ ΓH := ⟨0, c.left, c.head, c.right⟩

theorem rehead_ho (k : ℕ) (rest : List ΓH) :
    rehead (cfH 4 [] (List.replicate k ho ++ hz :: rest))
      = cfH 0 [] (List.replicate k ho ++ hz :: rest) := by
  cases k <;> rfl

theorem rehead_hw (k : ℕ) (rest : List ΓH) :
    rehead (cfH 4 [] (List.replicate k hw ++ hz :: rest))
      = cfH 0 [] (List.replicate k hw ++ hz :: rest) := by
  cases k <;> rfl

theorem tapeBits_cfH_ho (k : ℕ) (rest : List ΓH) :
    tapeBits (cfH 4 [] (List.replicate k ho ++ hz :: rest))
      = List.replicate k ho ++ hz :: rest := by
  cases k with
  | zero => simp [tapeBits, cfH]
  | succ j => rw [List.replicate_succ, List.cons_append]; simp [tapeBits, cfH]

theorem tapeBits_cfH_hw (k : ℕ) (rest : List ΓH) :
    tapeBits (cfH 4 [] (List.replicate k hw ++ hz :: rest))
      = List.replicate k hw ++ hz :: rest := by
  cases k with
  | zero => simp [tapeBits, cfH]
  | succ j => rw [List.replicate_succ, List.cons_append]; simp [tapeBits, cfH]

/-- **`decU ∘ encU = id`**（带层面）：转出去再转回来，整条带子一格不差。 -/
theorem decU_encU_tape (k : ℕ) (rest : List ΓH) :
    tapeBits (decU.run (decUSteps k)
        (rehead (encU.run (encUSteps k) (cfH 0 [] (List.replicate k ho ++ hz :: rest)))))
      = List.replicate k ho ++ hz :: rest := by
  rw [encU_run, rehead_hw, decU_run, tapeBits_cfH_ho]

/-- **`encU ∘ decU = id`**（带层面）。 -/
theorem encU_decU_tape (k : ℕ) (rest : List ΓH) :
    tapeBits (encU.run (encUSteps k)
        (rehead (decU.run (decUSteps k) (cfH 0 [] (List.replicate k hw ++ hz :: rest)))))
      = List.replicate k hw ++ hz :: rest := by
  rw [decU_run, rehead_ho, encU_run, tapeBits_cfH_hw]

/-- 从 `Option Bool` 带面出发的往返（`1^k` ↦ `hw^k` ↦ `1^k`）。 -/
theorem decU_encU_tape_bits (k : ℕ) (rest : List ΓH) :
    tapeBits (decU.run (decUSteps k) (rehead (encU.run (encUSteps k)
        (cfH 0 [] (List.map c2h (List.replicate k (some true)) ++ hz :: rest)))))
      = List.map c2h (List.replicate k (some true)) ++ hz :: rest := by
  rw [encU_run_bits, rehead_hw, decU_run, tapeBits_cfH_ho, List.map_replicate, c2h_true]

/-! ## 7. `decide` 真跑：`k = 0, 1, 3` -/

theorem encU_run_zero :
    encU.run (encUSteps 0) (cfH 0 [] ([hz])) = cfH 4 [] ([hz]) := by decide

theorem encU_run_one :
    encU.run (encUSteps 1) (cfH 0 [] ([ho, hz])) = cfH 4 [] ([hw, hz]) := by decide

theorem encU_run_three :
    encU.run (encUSteps 3) (cfH 0 [] ([ho, ho, ho, hz]))
      = cfH 4 [] ([hw, hw, hw, hz]) := by decide

theorem decU_run_zero :
    decU.run (decUSteps 0) (cfH 0 [] ([hz])) = cfH 4 [] ([hz]) := by decide

theorem decU_run_one :
    decU.run (decUSteps 1) (cfH 0 [] ([hw, hz])) = cfH 4 [] ([ho, hz]) := by decide

theorem decU_run_three :
    decU.run (decUSteps 3) (cfH 0 [] ([hw, hw, hw, hz]))
      = cfH 4 [] ([ho, ho, ho, hz]) := by decide

end TranscodeU
end PvsNP

#print axioms PvsNP.TranscodeU.h2c_c2h
#print axioms PvsNP.TranscodeU.rep_succ_append
#print axioms PvsNP.TranscodeU.trTM_step_mark
#print axioms PvsNP.TranscodeU.trTM_step_fwd
#print axioms PvsNP.TranscodeU.trTM_step_toBack
#print axioms PvsNP.TranscodeU.trTM_step_back
#print axioms PvsNP.TranscodeU.trTM_step_accept
#print axioms PvsNP.TranscodeU.trTM_fwd
#print axioms PvsNP.TranscodeU.trTM_back
#print axioms PvsNP.TranscodeU.trTM_run
#print axioms PvsNP.TranscodeU.trTM_backL
#print axioms PvsNP.TranscodeU.trTM_runL
#print axioms PvsNP.TranscodeU.encU_runL
#print axioms PvsNP.TranscodeU.decU_runL
#print axioms PvsNP.TranscodeU.encU_run
#print axioms PvsNP.TranscodeU.decU_run
#print axioms PvsNP.TranscodeU.decU_encU_tape
#print axioms PvsNP.TranscodeU.encU_decU_tape
#print axioms PvsNP.TranscodeU.decU_encU_tape_bits
#print axioms PvsNP.TranscodeU.encU_run_three
#print axioms PvsNP.TranscodeU.map_h2c_c2h
#print axioms PvsNP.TranscodeU.decU_run_three
