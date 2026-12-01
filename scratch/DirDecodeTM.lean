import PvsNP.ApplyTM

/-!
# 洞#4 · C：`dirDecodeTM` —— 从一元块 `ho^(c+1)` 读出方向 `c ∈ {0,1,2}`

判定见 `GAP_DECISION_1_20261129.md` §3 第 4 行（C 段，80–120 行，风险低）。
它是 8 段一致版 `stepHTM` 里的第 6 段：

```
… ▸ wRead ▸ dirDecode ▸ patchSymFrom ▸ setStateFrom
```

## 为什么把方向写成「位置」而不是「新符号」

`ΓH = Fin 10` 的 10 个符号**全都被别处占了**（`hz ho hk1 hx hk2 hy hhd hm hw hs`），
没有空闲符号可当方向标志。所以本机不发明符号，而是**用位置编码**：

方向标志块 = 3 个连续的 `hz` 格（`f₀ f₁ f₂`）。解出 `c` 后，把第 `c` 格改写成
标记 `dfl`（`= 3`，即 `hx`），读头**停在这一格上**：

| `c` | 方向 | 写入格 | 块内下标 | 读头终位 |
|---|---|---|---|---|
| 0 | `right` | `f₀` | 0 | `f₀` |
| 1 | `stay`  | `f₁` | 1 | `f₁` |
| 2 | `left`  | `f₂` | 2 | `f₂` |

下游 `patchSymFrom` 只要「这个块里哪一格是 `dfl`」就知道方向 —— 这是**带上的数据**，
不依赖任何 Lean 参数，所以同一台机能仿所有 `SpaceDecider`（路线 b 的要求）。

⚠️ 区域不相交是语义前提：`dfl = hx` 在别处只出现在**表项区**（`ApplyTM.lean` §0 注释），
而本机的标志块在**配置段**；同一格不会既当表项又当方向标志。本文件所有定理都按
「列表逐字」陈述，不依赖全局唯一性；下游只需 `dfl ≠ hhd`、`dfl ≠ hz/ho/hs`（都可 `decide`）。

## 几何（物理带子，左→右）

```
L : … | ho^(c+1) | hz | f₀ f₁ f₂ | rest          （块内三格入口全 hz）
         ^起手(读头)  ^段末  ^标志块
```

* 入口状态 `cnt 0`，读头在 `ho^(c+1)` 的第一格；
* `cnt n` 右行数 `ho`（原样回写），撞 `hz` 时已数到 `n = c+1`；
* 转入 `wr (n-1)`：右行跳过 `n-1` 个标志格（原样回写），在第 `n-1` 格写 `dfl`，**停住**；
* `done` 是接受态，`dead` 是拒绝态（本机从不进）。

## 交付

1. `dirDecode_run`：入口 → 出口，**精确步数 `2n+1 = 2(c+1)+1`**（对 `c` 线性，`1 ≤ n ≤ 3`）。
2. `dirDecode_out_R / _S / _L`：`c = 0 / 1 / 2` 三支逐字落点（写哪格、头停哪）。
3. `dirDecode_notHalted`：`t < 2n+1` 全程不停机（喂 `seq` 用）。
4. `dirBlock_eq_cbody`：一元块就是 `cbody`（`ApplyTM.lean:43`）的前 `c+1` 位 —— 口径一致。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

namespace PvsNP
namespace DirDecodeTM

open PvsNP.HeadTM3

/-! ## 1. 方向标记与状态 -/

/-- 方向标记：`ΓH` 的 `3`（`= hx`）。只在配置段的标志块里出现。 -/
abbrev dfl : ΓH := 3

theorem dfl_ne_hz : dfl ≠ hz := by decide
theorem dfl_ne_ho : dfl ≠ ho := by decide
theorem dfl_ne_hs : dfl ≠ hs := by decide
theorem dfl_ne_hw : dfl ≠ hw := by decide
theorem dfl_ne_hm : dfl ≠ hm := by decide
theorem dfl_ne_hhd : dfl ≠ PvsNP.ApplyTM.hhd := by decide

/-- `c ↦ Dir`：`0 ↦ right`、`1 ↦ stay`、其余 `↦ left`。 -/
def dirOf (c : ℕ) : Dir := if c = 0 then Dir.right else if c = 1 then Dir.stay else Dir.left

theorem dirOf_zero : dirOf 0 = Dir.right := by simp [dirOf]
theorem dirOf_one : dirOf 1 = Dir.stay := by simp [dirOf]
theorem dirOf_two : dirOf 2 = Dir.left := by simp [dirOf]

/-- 状态：`cnt n`（已数 `n` 个 `ho`）、`wr j`（还要跳过 `j` 个标志格再写）、
`done`（接受）、`dead`（拒绝，从不进）。 -/
inductive DD
  | cnt (n : ℕ)
  | wr (j : ℕ)
  | done
  | dead
  deriving DecidableEq

/-- **`dirDecode`**：读 `ho^(c+1)`，在第 `c` 个标志格写 `dfl`、停在那里。 -/
def dirDecodeTM : TM DD ΓH where
  start := DD.cnt 0
  accept := DD.done
  reject := DD.dead
  blank := hz
  inp := inpB
  δ := fun q g =>
    match q with
    | DD.cnt n => if g = ho then (DD.cnt (n + 1), ho, Dir.right) else (DD.wr (n - 1), g, Dir.right)
    | DD.wr 0 => (DD.done, dfl, Dir.stay)
    | DD.wr (j + 1) => (DD.wr j, g, Dir.right)
    | DD.done => (DD.done, g, Dir.stay)
    | DD.dead => (DD.dead, g, Dir.stay)

/-- 空表当读空白 `hz`（与 `WReadTM.cf` 同）。 -/
def cf (q : DD) (L t : List ΓH) : Cfg DD ΓH :=
  match t with
  | [] => ⟨q, L, hz, []⟩
  | a :: r => ⟨q, L, a, r⟩

theorem cf_cons (q : DD) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    cf q L (a :: r) = ⟨q, L, a, r⟩ := rfl

/-- `cf` 的三段同余（最后收口用，避免对 `cf` 里的 `match` 做 `congr`）。 -/
theorem cf_congr {q q' : DD} {L L' t t' : List ΓH} (h1 : q = q') (h2 : L = L')
    (h3 : t = t') : cf q L t = cf q' L' t' := by rw [h1, h2, h3]

/-! ## 2. 单步 -/

theorem step_run (st : DD) (hst : st ≠ DD.done) (hst' : st ≠ DD.dead)
    (l : List ΓH) (a : ΓH) (r : List ΓH) (q' : DD) (a' : ΓH) (dd : Dir)
    (h : dirDecodeTM.δ st a = (q', a', dd)) :
    dirDecodeTM.run 1 ⟨st, l, a, r⟩ = dirDecodeTM.move q' l a' r dd := by
  have hh : ¬ dirDecodeTM.halted ⟨st, l, a, r⟩ := by
    show ¬(st = DD.done ∨ st = DD.dead)
    simp [hst, hst']
  have hstep : dirDecodeTM.step ⟨st, l, a, r⟩ = dirDecodeTM.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show dirDecodeTM.run 1 ⟨st, l, a, r⟩ = dirDecodeTM.step ⟨st, l, a, r⟩ from rfl, hstep]

theorem hz_ne_ho : hz ≠ ho := by decide

/-- `cnt n` 撞 `ho`：数进一格。 -/
theorem st_cnt_ho (n : ℕ) (L : List ΓH) (t : List ΓH) :
    dirDecodeTM.run 1 (cf (DD.cnt n) L (ho :: t)) = cf (DD.cnt (n + 1)) (ho :: L) t := by
  have hδ : dirDecodeTM.δ (DD.cnt n) ho = (DD.cnt (n + 1), ho, Dir.right) := by
    simp [dirDecodeTM]
  cases t with
  | nil =>
    rw [cf_cons, step_run (DD.cnt n) (by simp) (by simp) L ho [] (DD.cnt (n + 1)) ho Dir.right hδ]
    simp [TM.move, cf, dirDecodeTM]
  | cons a r =>
    rw [cf_cons,
      step_run (DD.cnt n) (by simp) (by simp) L ho (a :: r) (DD.cnt (n + 1)) ho Dir.right hδ]
    simp [TM.move, cf, dirDecodeTM]

/-- `cnt n` 撞块前的 `hz`：数完了（`n`），转入跳过相 `wr (n-1)`。 -/
theorem st_cnt_hz (n : ℕ) (L : List ΓH) (t : List ΓH) :
    dirDecodeTM.run 1 (cf (DD.cnt n) L (hz :: t)) = cf (DD.wr (n - 1)) (hz :: L) t := by
  have hδ : dirDecodeTM.δ (DD.cnt n) hz = (DD.wr (n - 1), hz, Dir.right) := by
    simp [dirDecodeTM, hz_ne_ho]
  cases t with
  | nil =>
    rw [cf_cons, step_run (DD.cnt n) (by simp) (by simp) L hz [] (DD.wr (n - 1)) hz Dir.right hδ]
    simp [TM.move, cf, dirDecodeTM]
  | cons a r =>
    rw [cf_cons,
      step_run (DD.cnt n) (by simp) (by simp) L hz (a :: r) (DD.wr (n - 1)) hz Dir.right hδ]
    simp [TM.move, cf, dirDecodeTM]

/-- `wr (j+1)`：跳过一格（原样回写 `hz`，读头符号不限）。 -/
theorem st_wr (j : ℕ) (L : List ΓH) (t : List ΓH) :
    dirDecodeTM.run 1 (cf (DD.wr (j + 1)) L (hz :: t)) = cf (DD.wr j) (hz :: L) t := by
  have hδ : dirDecodeTM.δ (DD.wr (j + 1)) hz = (DD.wr j, hz, Dir.right) := by
    simp [dirDecodeTM]
  cases t with
  | nil =>
    rw [cf_cons, step_run (DD.wr (j + 1)) (by simp) (by simp) L hz [] (DD.wr j) hz Dir.right hδ]
    simp [TM.move, cf, dirDecodeTM]
  | cons a r =>
    rw [cf_cons,
      step_run (DD.wr (j + 1)) (by simp) (by simp) L hz (a :: r) (DD.wr j) hz Dir.right hδ]
    simp [TM.move, cf, dirDecodeTM]

/-- `wr 0`：在这一格写 `dfl`，读头**停住**，进接受态。 -/
theorem st_write (L : List ΓH) (a : ΓH) (r : List ΓH) :
    dirDecodeTM.run 1 (cf (DD.wr 0) L (a :: r)) = ⟨DD.done, L, dfl, r⟩ := by
  have hδ : dirDecodeTM.δ (DD.wr 0) a = (DD.done, dfl, Dir.stay) := by simp [dirDecodeTM]
  rw [cf_cons, step_run (DD.wr 0) (by simp) (by simp) L a r DD.done dfl Dir.stay hδ]
  simp [TM.move, dirDecodeTM]

theorem rep_append_ho (n : ℕ) (L : List ΓH) :
    List.replicate n ho ++ ho :: L = List.replicate (n + 1) ho ++ L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ih, ← List.cons_append, ← List.replicate_succ]

theorem rep_append_hz (n : ℕ) (L : List ΓH) :
    List.replicate n hz ++ hz :: L = List.replicate (n + 1) hz ++ L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ih, ← List.cons_append, ← List.replicate_succ]

/-! ## 3. 走带 -/

/-- 数一元块：`run n` 从 `ho^n` 头走到块尾。 -/
theorem cnt_run (n c : ℕ) (L t : List ΓH) :
    dirDecodeTM.run n (cf (DD.cnt c) L (List.replicate n ho ++ t))
      = cf (DD.cnt (c + n)) (List.replicate n ho ++ L) t := by
  induction n generalizing c L with
  | zero =>
    show cf (DD.cnt c) L t = cf (DD.cnt (c + 0)) L t
    rw [Nat.add_zero]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append,
      show n + 1 = 1 + n from by omega, dirDecodeTM.run_add 1 n,
      st_cnt_ho c L (List.replicate n ho ++ t),
      ih (c + 1)]
    exact cf_congr (by rw [show c + 1 + n = c + (n + 1) from by omega])
      (rep_append_ho n L) rfl

/-- 跳过标志格：`run j` 在 `hz^j` 上逐格回写 `hz`。 -/
theorem wr_run (j : ℕ) (L t : List ΓH) :
    dirDecodeTM.run j (cf (DD.wr j) L (List.replicate j hz ++ t))
      = cf (DD.wr 0) (List.replicate j hz ++ L) t := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, show j + 1 = 1 + j from by omega, dirDecodeTM.run_add 1 j,
      show 1 + j = j + 1 from by omega,
      st_wr j L (List.replicate j hz ++ t),
      ih (hz :: L)]
    exact cf_congr rfl (by rw [rep_append_hz j L, List.replicate_succ]) rfl

/-! ## 4. 主规格 -/

/-- 入口：读头在一元块 `ho^n` 第一格，块后是 `hz`，再后是 3 格标志块。 -/
def entry (n : ℕ) (L rest : List ΓH) : Cfg DD ΓH :=
  cf (DD.cnt 0) L
    (List.replicate n ho ++ hz :: List.replicate 3 hz ++ rest)

/-- 出口左带（读头最近在前）：跳过 `n-1` 格 + 块前那格 `hz` + 一元块原样 + `L`。 -/
def exitL (n : ℕ) (L : List ΓH) : List ΓH :=
  List.replicate (n - 1) hz ++ hz :: List.replicate n ho ++ L

/-- 出口右带：标志块剩下的 `3-n` 格 + `rest`。 -/
def exitR (n : ℕ) (rest : List ΓH) : List ΓH :=
  List.replicate (3 - n) hz ++ rest

/-- 前 `n+1` 步：数完一元块，落到块后第一个标志格上（状态 `wr (n-1)`）。 -/
theorem run_n1 (n : ℕ) (L rest : List ΓH) :
    dirDecodeTM.run (n + 1) (entry n L rest)
      = cf (DD.wr (n - 1)) (hz :: List.replicate n ho ++ L) (List.replicate 3 hz ++ rest) := by
  unfold entry
  rw [dirDecodeTM.run_add n 1, cnt_run n 0 L (hz :: List.replicate 3 hz ++ rest),
    st_cnt_hz n (List.replicate n ho ++ L) (List.replicate 3 hz ++ rest)]
  exact cf_congr (by rw [Nat.zero_add]) rfl rfl

/-- **`dirDecode_run`**：走 `2n+1` 步，读头停在**第 `n-1 = c` 格**（写着 `dfl`）。 -/
theorem dirDecode_run (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (L rest : List ΓH) :
    dirDecodeTM.run (2 * n + 1) (entry n L rest)
      = ⟨DD.done, exitL n L, dfl, exitR n rest⟩ := by
  have h2 : dirDecodeTM.run (n - 1)
      (cf (DD.wr (n - 1)) (hz :: List.replicate n ho ++ L) (List.replicate 3 hz ++ rest))
      = cf (DD.wr 0) (List.replicate (n - 1) hz ++ hz :: List.replicate n ho ++ L)
          (List.replicate (3 - (n - 1)) hz ++ rest) := by
    rw [show List.replicate 3 hz ++ rest
        = List.replicate (n - 1) hz ++ (List.replicate (3 - (n - 1)) hz ++ rest) from by
      rw [← List.replicate_add]; congr 1; omega]
    exact wr_run (n - 1) (hz :: List.replicate n ho ++ L)
      (List.replicate (3 - (n - 1)) hz ++ rest)
  have hw : dirDecodeTM.run 1
      (cf (DD.wr 0) (List.replicate (n - 1) hz ++ hz :: List.replicate n ho ++ L)
        (hz :: (List.replicate (3 - n) hz ++ rest)))
      = ⟨DD.done, List.replicate (n - 1) hz ++ hz :: List.replicate n ho ++ L, dfl,
          List.replicate (3 - n) hz ++ rest⟩ :=
    st_write _ hz _
  unfold exitL exitR
  rw [show 2 * n + 1 = (n + 1) + ((n - 1) + 1) from by omega,
    dirDecodeTM.run_add (n + 1) ((n - 1) + 1), run_n1,
    dirDecodeTM.run_add (n - 1) 1, h2,
    show List.replicate (3 - (n - 1)) hz ++ rest
        = hz :: (List.replicate (3 - n) hz ++ rest) from by
      rw [show 3 - (n - 1) = (3 - n) + 1 from by omega, List.replicate_succ',
        List.cons_append]]
  exact hw

/-! ## 5. 三支逐字落点（`c = 0 / 1 / 2`） -/

/-- `c = 0`（`n = 1`）：方向 `right`，写 `f₀`，头停 `f₀`，右带剩 `hz hz`。 -/
theorem dirDecode_out_R (L rest : List ΓH) :
    dirDecodeTM.run 3 (entry 1 L rest)
        = ⟨DD.done, hz :: ho :: L, dfl, hz :: hz :: rest⟩
    ∧ dirOf 0 = Dir.right := by
  refine ⟨?_, dirOf_zero⟩
  rw [show (3:ℕ) = 2 * 1 + 1 from rfl, dirDecode_run 1 (by omega) (by omega) L rest]
  simp [exitL, exitR]

/-- `c = 1`（`n = 2`）：方向 `stay`，写 `f₁`，头停 `f₁`，右带剩 `hz`。 -/
theorem dirDecode_out_S (L rest : List ΓH) :
    dirDecodeTM.run 5 (entry 2 L rest)
        = ⟨DD.done, hz :: hz :: ho :: ho :: L, dfl, hz :: rest⟩
    ∧ dirOf 1 = Dir.stay := by
  refine ⟨?_, dirOf_one⟩
  rw [show (5:ℕ) = 2 * 2 + 1 from rfl, dirDecode_run 2 (by omega) (by omega) L rest]
  simp [exitL, exitR]

/-- `c = 2`（`n = 3`）：方向 `left`，写 `f₂`，头停 `f₂`，标志块恰好用完。 -/
theorem dirDecode_out_L (L rest : List ΓH) :
    dirDecodeTM.run 7 (entry 3 L rest)
        = ⟨DD.done, hz :: hz :: hz :: ho :: ho :: ho :: L, dfl, rest⟩
    ∧ dirOf 2 = Dir.left := by
  refine ⟨?_, dirOf_two⟩
  rw [show (7:ℕ) = 2 * 3 + 1 from rfl, dirDecode_run 3 (by omega) (by omega) L rest]
  simp [exitL, exitR]

/-! ## 6. 口径一致性：一元块 = `cbody` 的前 `c+1` 位 -/

/-- 被仿真机 `v` 的格体是 `ho^(v+1) ++ hz^…`（`ApplyTM.lean:43`），本机读的就是前 `c+1` 位。 -/
theorem dirBlock_eq_cbody (W c : ℕ) (h : c + 2 ≤ W) :
    List.replicate (c + 1) ho = (PvsNP.ApplyTM.cbody W c).take (c + 1) := by
  unfold PvsNP.ApplyTM.cbody
  rw [List.take_append_of_le_length (by simp)]
  exact List.take_of_length_le (by simp)

/-! ## 7. 全程不停机（喂 `seq`） -/

theorem halted_iff (c : Cfg DD ΓH) :
    dirDecodeTM.halted c ↔ (c.state = DD.done ∨ c.state = DD.dead) := Iff.rfl

/-- 部分走带：`t ≤ n` 时还在 `cnt`。 -/
theorem cnt_le (n t : ℕ) (ht : t ≤ n) (L t1 : List ΓH) :
    dirDecodeTM.run t (cf (DD.cnt 0) L (List.replicate n ho ++ t1))
      = cf (DD.cnt t) (List.replicate t ho ++ L) (List.replicate (n - t) ho ++ t1) := by
  have h : n = t + (n - t) := (Nat.add_sub_of_le ht).symm
  conv_lhs => rw [h, List.replicate_add, List.append_assoc]
  rw [cnt_run t 0 L]
  exact cf_congr (by rw [Nat.zero_add]) rfl rfl

/-- 部分走带：`s ≤ j` 时还在 `wr`。 -/
theorem wr_le (s j : ℕ) (hs : s ≤ j) (L t1 : List ΓH) :
    dirDecodeTM.run s (cf (DD.wr j) L (List.replicate j hz ++ t1))
      = cf (DD.wr (j - s)) (List.replicate s hz ++ L) (List.replicate (j - s) hz ++ t1) := by
  induction s generalizing j with
  | zero => simp
  | succ s ih =>
    rw [show j = (j - 1) + 1 from by omega, List.replicate_succ,
      show s + 1 = 1 + s from by omega, dirDecodeTM.run_add 1 s,
      st_wr (j - 1) L (List.replicate (j - 1) hz ++ t1),
      ih (by omega : s ≤ j - 1)]
    exact cf_congr (by rw [show j - 1 - s = j - (s + 1) from by omega])
      (rep_append_hz s L) (by rw [show j - 1 - s = j - (s + 1) from by omega])

/-- **`dirDecode_notHalted`**：前 `2n+1` 步全程不停机。 -/
theorem dirDecode_notHalted (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (L rest : List ΓH) :
    ∀ t : ℕ, t < 2 * n + 1 → ¬ dirDecodeTM.halted (dirDecodeTM.run t (entry n L rest)) := by
  intro t ht
  rw [halted_iff]
  by_cases htn : t ≤ n
  · have hcfg : dirDecodeTM.run t (entry n L rest)
        = cf (DD.cnt t) (List.replicate t ho ++ L)
            (List.replicate (n - t) ho ++ hz :: List.replicate 3 hz ++ rest) := by
      unfold entry
      rw [cnt_le n t htn]
    rw [hcfg]
    rintro (h | h) <;> exact DD.noConfusion h
  · have ht1 : n + 1 ≤ t := by omega
    obtain ⟨s, hs⟩ : ∃ s, t = n + 1 + s := ⟨t - (n + 1), by omega⟩
    have hsn : s ≤ n - 1 := by omega
    have hcfg : dirDecodeTM.run t (entry n L rest)
        = cf (DD.wr (n - 1 - s)) (List.replicate s hz ++ hz :: List.replicate n ho ++ L)
            (List.replicate (n - 1 - s) hz ++ rest) := by
      rw [hs, show n + 1 + s = (n + 1) + s from rfl, dirDecodeTM.run_add (n + 1) s, run_n1]
      rw [show List.replicate 3 hz ++ rest
          = List.replicate (n - 1) hz ++ (List.replicate (3 - (n - 1)) hz ++ rest) from by
        rw [← List.replicate_add]; congr 1; omega]
      rw [wr_le s (n - 1) hsn (hz :: List.replicate n ho ++ L)
        (List.replicate (3 - (n - 1)) hz ++ rest)]
      exact cf_congr rfl rfl (by rw [show 3 - (n - 1) = 3 - n + 1 from by omega,
        List.replicate_succ, List.cons_append]; rfl)
    rw [hcfg]
    rintro (h | h) <;> exact DD.noConfusion h

end DirDecodeTM
end PvsNP
