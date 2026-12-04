/-
# E28：`MachineOrCombine` 的**真实例** —— 两台具体机器之并（无条件）

E25（`PvsNP/PolyNTIMEClosure.lean` §3.3）把「两台不同机器的并 / 交合成」写成
显式假设 `MachineOrCombine` / `MachineAndCombine`，并说明缺口是
状态嵌入 + 首步非确定分派 + 逐格局模拟关系。本文件把这个缺口在**一个具体实例上**
补上：真的构造出合并机，并证明 `MachineOrCombine` 的**全部字段**对该实例成立。

## 做什么

1. 两台极简机器（共用同一字母表 `Fin 3`：`0` = 空白，`1` = `inp false`，
   `2` = `inp true`）：
   * `M1`（`nQ = 2`，3 个状态）识别 `{[]}`：起始态读空白 → 接受态 1，否则 → 拒绝态 2；
   * `M2`（`nQ = 4`，5 个状态）识别 `{[true,true]}`：状态 0/1 依次读两个 `inp true`
     并右移，状态 2 读空白 → 接受态 4，任何不符 → 拒绝态 3。
2. 合并机 `M12`（`nQ = 8`，9 个状态）：
   * 状态 `0` = 新的起始态，第一步**非确定地**同时进入
     `emb1 M1.start = 1` 与 `emb2 M2.start = 4`（`Dir.stay`，带子不动）；
   * 状态 `1 + i`（`i : Fin 3`）逐字复制 `M1` 的转移（状态经 `emb1` 嵌入）；
   * 状态 `4 + j`（`j : Fin 5`）逐字复制 `M2` 的转移（状态经 `emb2` 嵌入）；
   * 接受集：`emb1 q` 接受 ⟺ `acc1 q`，`emb2 q` 接受 ⟺ `acc2 q`，状态 `0` 拒绝。
3. **模拟引理**（本文件的核心技术内容）：对任意输入 `x` 与任意 `t`，

       run M12 (t+1) (init M12 x)
         = (run M1 t (init M1 x)).map emb1 ++ (run M2 t (init M2 x)).map emb2

   即「先分支一步，此后两条分支各自逐字模拟」。由它得到
   `M12` 的全停机性与接受等价。
4. **`MachineOrCombine` 的实例**：给出 `M12, acc12, c = 4, k = 0`，
   `M1` 取界 `1 * (n+1)^0`、`M2` 取界 `3 * (n+1)^0`，逐字段证明（`orCombine_fields`），
   于是**无条件**得到

       union_empty_pair_tt_mem : PolyNTIME (fun x => x = [] ∨ x = [true,true])

5. 防退化：`M12` 不接受 `[true]`、`[false,true]`（`merge_rejects`），
   且两条分支在第一步都真的可达（`branch1_reachable`、`branch2_reachable`）。

## 不做什么（明确边界）

* 本文件**只做这两台具体机器**的并。`MachineOrCombine` 作为**全称命题**
  （任意两台机、任意界）**没有**被证明，本文件也不声称一般并集封闭。
  这里证成的是该全称命题的一个**非空实例**：E25 里那条假设不再是空条件。
* 不碰 `MachineAndCombine`（交）与 `PolyRecodeClosed`（重编码）。
* 零 `sorry` / `admit` / 新增 `axiom`。
-/

import PvsNP.PolyNTIMEClosure
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PvsNP.PolyNTIMECombineInstance

open PvsNP.NondetTMReal
open PvsNP.PolyNTIMEClosure (MachineOrCombine)
open PvsNP.PolyNTIMESingle (PolyNTIME)

/-! ## 1. 公共字母表与 `Fin` 字面值 -/

/-- 输入位到带符号：`false ↦ 1`、`true ↦ 2`；空白是 `0`。
两者不同，所以机器能区分「读到空白」与「读到 0 位」。 -/
def bitSym (b : Bool) : Fin 3 := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩

/-- `Fin 3` 的三个元素（显式 `Fin.mk`，避免 `OfNat` 的取模，计算更干净）。 -/
def a0 : Fin 3 := ⟨0, by omega⟩
def a1 : Fin 3 := ⟨1, by omega⟩
def a2 : Fin 3 := ⟨2, by omega⟩

/-- `Fin 5` 的五个元素。 -/
def e0 : Fin 5 := ⟨0, by omega⟩
def e1 : Fin 5 := ⟨1, by omega⟩
def e2 : Fin 5 := ⟨2, by omega⟩
def e3 : Fin 5 := ⟨3, by omega⟩
def e4 : Fin 5 := ⟨4, by omega⟩

/-- 合并机的起始态（`Fin 9` 的第 0 个元素）。 -/
def g0 : Fin 9 := ⟨0, by omega⟩

/-! ## 2. 两台具体机器 -/

/-- `M1`：识别 `{[]}`。起始态读空白 → 接受态 1；读到输入位 → 拒绝态 2。 -/
def M1 : NondetTM :=
  let nQ := 2
  let nΓ := 2
  { nQ := nQ
    nΓ := nΓ
    start := a0
    blank := a0
    inp := bitSym
    stepN := fun q a =>
      if (q : Nat) = 0 then
        (if (a : Nat) = 0 then [(a1, a, Dir.stay)] else [(a2, a, Dir.stay)])
      else [] }

theorem M1_nQ : M1.nQ = 2 := rfl
theorem M1_nG : M1.nΓ = 2 := rfl
theorem M1_start : M1.start = a0 := rfl
theorem M1_blank : M1.blank = a0 := rfl

/-- `M2`：识别 `{[true,true]}`。
状态 0 读 `2`（`inp true`）→ 1 并右移；状态 1 读 `2` → 2 并右移；
状态 2 读 `0`（空白，说明输入恰好结束）→ 接受态 4；任何不符 → 拒绝态 3。 -/
def M2 : NondetTM :=
  let nQ := 4
  let nΓ := 2
  { nQ := nQ
    nΓ := nΓ
    start := e0
    blank := a0
    inp := bitSym
    stepN := fun q a =>
      if (q : Nat) = 0 then
        (if (a : Nat) = 2 then [(e1, a, Dir.right)] else [(e3, a, Dir.stay)])
      else if (q : Nat) = 1 then
        (if (a : Nat) = 2 then [(e2, a, Dir.right)] else [(e3, a, Dir.stay)])
      else if (q : Nat) = 2 then
        (if (a : Nat) = 0 then [(e4, a, Dir.stay)] else [(e3, a, Dir.stay)])
      else [] }

theorem M2_nQ : M2.nQ = 4 := rfl
theorem M2_nG : M2.nΓ = 2 := rfl
theorem M2_start : M2.start = e0 := rfl
theorem M2_blank : M2.blank = a0 := rfl

/-- `M1` 的接受集：状态 1。 -/
def acc1 : Fin (M1.nQ + 1) → Bool := fun q => (q : Nat) = 1

/-- `M2` 的接受集：状态 4。 -/
def acc2 : Fin (M2.nQ + 1) → Bool := fun q => (q : Nat) = 4

/-! ## 3. 合并机的状态嵌入 -/

/-- `M1` 的状态嵌入 `Fin 3 → Fin 9`：`i ↦ 1 + i`。 -/
def emb1 : Fin (M1.nQ + 1) → Fin 9 :=
  fun q => ⟨1 + q.val, by have h := q.isLt; have hn := M1_nQ; omega⟩

/-- `emb1` 的解码（带钳制，只在前像上有意义）。 -/
def dec1 : Fin 9 → Fin (M1.nQ + 1) :=
  fun q => ⟨min (q.val - 1) 2, by have hn := M1_nQ; omega⟩

/-- `M2` 的状态嵌入 `Fin 5 → Fin 9`：`j ↦ 4 + j`。 -/
def emb2 : Fin (M2.nQ + 1) → Fin 9 :=
  fun q => ⟨4 + q.val, by have h := q.isLt; have hn := M2_nQ; omega⟩

/-- `emb2` 的解码（带钳制）。 -/
def dec2 : Fin 9 → Fin (M2.nQ + 1) :=
  fun q => ⟨min (q.val - 4) 4, by have hn := M2_nQ; omega⟩

theorem dec1_emb1 (i : Fin (M1.nQ + 1)) : dec1 (emb1 i) = i := by
  apply Fin.ext
  show min (1 + (i : Nat) - 1) 2 = (i : Nat)
  have := i.isLt
  have hn := M1_nQ
  omega

theorem dec2_emb2 (j : Fin (M2.nQ + 1)) : dec2 (emb2 j) = j := by
  apply Fin.ext
  show min (4 + (j : Nat) - 4) 4 = (j : Nat)
  have := j.isLt
  have hn := M2_nQ
  omega

/-- 两个嵌入的像不相交（`emb1` 落在 1–3，`emb2` 落在 4–8）。 -/
theorem emb1_val_lt_four (i : Fin (M1.nQ + 1)) : (emb1 i : Nat) < 4 := by
  have h := i.isLt
  have hn := M1_nQ
  show 1 + (i : Nat) < 4
  omega

theorem emb2_val_ge_four (j : Fin (M2.nQ + 1)) : 4 ≤ (emb2 j : Nat) := by
  show 4 ≤ 4 + (j : Nat)
  omega

/-! ## 4. 合并机 `M12` -/

/-- 合并机：状态 `0` 首步非确定分派到两个分支，其余转移逐字复制。 -/
def M12 : NondetTM :=
  let nQ := 8
  let nΓ := 2
  { nQ := nQ
    nΓ := nΓ
    start := g0
    blank := a0
    inp := bitSym
    stepN := fun q a =>
      if _h0 : (q : Nat) = 0 then
        [(emb1 M1.start, a, Dir.stay), (emb2 M2.start, a, Dir.stay)]
      else if _h1 : (q : Nat) ≤ 3 then
        (M1.stepN (dec1 q) a).map (fun p => (emb1 p.1, p.2.1, p.2.2))
      else
        (M2.stepN (dec2 q) a).map (fun p => (emb2 p.1, p.2.1, p.2.2)) }

theorem M12_nQ : M12.nQ = 8 := rfl
theorem M12_nG : M12.nΓ = 2 := rfl
theorem M12_start : M12.start = g0 := rfl
theorem M12_blank : M12.blank = a0 := rfl

/-- 合并机的接受集：分支状态上转交给对应子机的接受集，起始态拒绝。 -/
def acc12 : Fin (M12.nQ + 1) → Bool := fun q =>
  if (q : Nat) = 0 then false
  else if (q : Nat) ≤ 3 then acc1 (dec1 q)
  else acc2 (dec2 q)

/-! ## 5. 逐分支的转移表还原 -/

/-- 起始态：恰好两个后继（真正的非确定分派，带子不动）。 -/
theorem stepN_M12_zero (a : Fin 3) :
    M12.stepN g0 a = [(emb1 M1.start, a, Dir.stay), (emb2 M2.start, a, Dir.stay)] := by
  rfl

/-- `M1` 分支的状态上，转移表就是 `M1` 的转移表（状态经 `emb1` 嵌入）。 -/
theorem stepN_M12_emb1 (i : Fin (M1.nQ + 1)) (a : Fin (M1.nΓ + 1)) :
    M12.stepN (emb1 i) a =
      (M1.stepN i a).map (fun p => (emb1 p.1, p.2.1, p.2.2)) := by
  simp only [M12]
  have hv : (emb1 i : Nat) = 1 + (i : Nat) := rfl
  rw [hv]
  have h0 : ¬ (1 + (i : Nat) = 0) := by omega
  rw [dif_neg h0]
  have h1 : 1 + (i : Nat) ≤ 3 := by have := i.isLt; have hn := M1_nQ; omega
  rw [dif_pos h1]
  rw [dec1_emb1]
  rfl

/-- `M2` 分支的状态上，转移表就是 `M2` 的转移表（状态经 `emb2` 嵌入）。 -/
theorem stepN_M12_emb2 (j : Fin (M2.nQ + 1)) (a : Fin (M2.nΓ + 1)) :
    M12.stepN (emb2 j) a =
      (M2.stepN j a).map (fun p => (emb2 p.1, p.2.1, p.2.2)) := by
  simp only [M12]
  have hv : (emb2 j : Nat) = 4 + (j : Nat) := rfl
  rw [hv]
  have h0 : ¬ (4 + (j : Nat) = 0) := by omega
  rw [dif_neg h0]
  have h1 : ¬ (4 + (j : Nat) ≤ 3) := by omega
  rw [dif_neg h1]
  rw [dec2_emb2]
  rfl

/-! ## 6. 格局级模拟：一条分支的 `step` 就是子机的 `step` -/

/-- 只换状态、带子原样保留：`M1` 的格局进合并机。 -/
def mapCfg1 (c : C M1) : C M12 :=
  ⟨emb1 c.state, c.left, c.head, c.right⟩

/-- 只换状态、带子原样保留：`M2` 的格局进合并机。 -/
def mapCfg2 (c : C M2) : C M12 :=
  ⟨emb2 c.state, c.left, c.head, c.right⟩

/-- 带头移动只依赖空白符，与状态无关；因此 `move` 与 `mapCfg` 交换。 -/
theorem move_M12_emb1 (s : Fin (M1.nQ + 1)) (l : List (Fin (M1.nΓ + 1)))
    (a : Fin (M1.nΓ + 1)) (r : List (Fin (M1.nΓ + 1))) (d : Dir) :
    move M12 (emb1 s) l a r d = mapCfg1 (move M1 s l a r d) := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

theorem move_M12_emb2 (s : Fin (M2.nQ + 1)) (l : List (Fin (M2.nΓ + 1)))
    (a : Fin (M2.nΓ + 1)) (r : List (Fin (M2.nΓ + 1))) (d : Dir) :
    move M12 (emb2 s) l a r d = mapCfg2 (move M2 s l a r d) := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- `M1` 分支的整步模拟。 -/
theorem step_M12_emb1 (c : C M1) :
    step M12 (mapCfg1 c) = (step M1 c).map (mapCfg1) := by
  have hstep : step M1 c =
      (M1.stepN c.state c.head).map
        (fun p : Fin (M1.nQ + 1) × Fin (M1.nΓ + 1) × Dir =>
          move M1 p.1 c.left p.2.1 c.right p.2.2) := rfl
  have h12 : step M12 (mapCfg1 c) =
      (M1.stepN c.state c.head).map
        ((fun p : Fin (M12.nQ + 1) × Fin (M12.nΓ + 1) × Dir =>
            move M12 p.1 c.left p.2.1 c.right p.2.2) ∘
         (fun p : Fin (M1.nQ + 1) × Fin (M1.nΓ + 1) × Dir =>
            (emb1 p.1, p.2.1, p.2.2))) := by
    simp only [step, mapCfg1]
    rw [stepN_M12_emb1]
    exact List.map_map
  rw [h12, hstep, List.map_map]
  apply List.map_congr_left
  intro p hp
  exact move_M12_emb1 p.1 c.left p.2.1 c.right p.2.2

/-- `M2` 分支的整步模拟。 -/
theorem step_M12_emb2 (c : C M2) :
    step M12 (mapCfg2 c) = (step M2 c).map (mapCfg2) := by
  have hstep : step M2 c =
      (M2.stepN c.state c.head).map
        (fun p : Fin (M2.nQ + 1) × Fin (M2.nΓ + 1) × Dir =>
          move M2 p.1 c.left p.2.1 c.right p.2.2) := rfl
  have h12 : step M12 (mapCfg2 c) =
      (M2.stepN c.state c.head).map
        ((fun p : Fin (M12.nQ + 1) × Fin (M12.nΓ + 1) × Dir =>
            move M12 p.1 c.left p.2.1 c.right p.2.2) ∘
         (fun p : Fin (M2.nQ + 1) × Fin (M2.nΓ + 1) × Dir =>
            (emb2 p.1, p.2.1, p.2.2))) := by
    simp only [step, mapCfg2]
    rw [stepN_M12_emb2]
    exact List.map_map
  rw [h12, hstep, List.map_map]
  apply List.map_congr_left
  intro p hp
  exact move_M12_emb2 p.1 c.left p.2.1 c.right p.2.2

/-- 停机性在嵌入下不变。 -/
theorem halted_mapCfg_emb1 (c : C M1) :
    Halted M12 (mapCfg1 c) ↔ Halted M1 c := by
  unfold Halted
  simp only [mapCfg1]
  rw [stepN_M12_emb1]
  exact List.map_eq_nil_iff

theorem halted_mapCfg_emb2 (c : C M2) :
    Halted M12 (mapCfg2 c) ↔ Halted M2 c := by
  unfold Halted
  simp only [mapCfg2]
  rw [stepN_M12_emb2]
  exact List.map_eq_nil_iff

/-- 接受集在嵌入下不变。 -/
theorem acc12_mapCfg_emb1 (c : C M1) : acc12 (mapCfg1 c).state = acc1 c.state := by
  have hv : ((emb1 c.state : Fin 9) : Nat) = 1 + (c.state : Nat) := rfl
  have h0 : ¬ (1 + (c.state : Nat) = 0) := by omega
  have h1 : 1 + (c.state : Nat) ≤ 3 := by have := c.state.isLt; have hn := M1_nQ; omega
  simp only [acc12, mapCfg1, hv, h0, h1, if_false, if_true]
  rw [dec1_emb1]

theorem acc12_mapCfg_emb2 (c : C M2) : acc12 (mapCfg2 c).state = acc2 c.state := by
  have hv : ((emb2 c.state : Fin 9) : Nat) = 4 + (c.state : Nat) := rfl
  have h0 : ¬ (4 + (c.state : Nat) = 0) := by omega
  have h1 : ¬ (4 + (c.state : Nat) ≤ 3) := by omega
  simp only [acc12, mapCfg2, hv, h0, h1, if_false]
  rw [dec2_emb2]

/-! ## 7. 运行级模拟：先分派一步，此后两支各自模拟 -/

/-- 第一步：从新的起始态非确定地分成两支，带子不变。 -/
theorem run_M12_one (x : List Bool) :
    run M12 1 (init M12 x) =
      [mapCfg1 (init M1 x), mapCfg2 (init M2 x)] := by
  cases x with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- **核心模拟引理**：`t + 1` 步的运行集恰是两支各自 `t` 步运行集的像之并
（按重数计；两支状态的像不相交，所以不会混淆）。 -/
theorem run_M12 (x : List Bool) (t : Nat) :
    run M12 (t + 1) (init M12 x) =
      (run M1 t (init M1 x)).map (mapCfg1) ++
      (run M2 t (init M2 x)).map (mapCfg2) := by
  induction t with
  | zero => simpa using run_M12_one x
  | succ t ih =>
      rw [show t + 1 + 1 = (t + 1) + 1 from rfl, run_succ, ih, List.flatMap_append]
      congr 1
      · rw [List.flatMap_map]
        rw [show (fun a => step M12 (mapCfg1 a))
              = (fun a => (step M1 a).map (mapCfg1)) from
            funext (fun a => step_M12_emb1 a)]
        rw [run_succ, List.map_flatMap]
      · rw [List.flatMap_map]
        rw [show (fun a => step M12 (mapCfg2 a))
              = (fun a => (step M2 a).map (mapCfg2)) from
            funext (fun a => step_M12_emb2 a)]
        rw [run_succ, List.map_flatMap]

/-! ## 8. `M1` 的接受刻画：一步定胜负 -/

/-- `M1` 在空输入上一步后的格局。 -/
def m1Accept : C M1 := { state := a1, left := [], head := a0, right := [] }

/-- `M1` 在非空输入上一步后的格局（读到的是首个输入位）。 -/
def m1Reject (b : Bool) (bs : List Bool) : C M1 :=
  { state := a2, left := [], head := bitSym b, right := bs.map bitSym }

theorem m1_run_one_nil : run M1 1 (init M1 []) = [m1Accept] := rfl

theorem m1_run_one_cons (b : Bool) (bs : List Bool) :
    run M1 1 (init M1 (b :: bs)) = [m1Reject b bs] := by
  cases b <;> rfl

theorem m1_halted_accept : Halted M1 m1Accept := rfl

theorem m1_halted_reject (b : Bool) (bs : List Bool) : Halted M1 (m1Reject b bs) := rfl

theorem m1_acc_accept : acc1 m1Accept.state = true := rfl

theorem m1_acc_reject (b : Bool) (bs : List Bool) : acc1 (m1Reject b bs).state = false := by
  simp [acc1, m1Reject, a1, a2]

/-- `M1` 的初始格局永不停机。 -/
theorem m1_not_halted_init (x : List Bool) : ¬ Halted M1 (init M1 x) := by
  cases x with
  | nil => simp [Halted, init, M1, a0]
  | cons b bs => cases b <;> simp [Halted, init, M1, bitSym, a0, a1, a2]

/-- **`M1` 的接受刻画**：在 1 步内接受 ⟺ 输入为空。 -/
theorem m1_accepts_iff (x : List Bool) : AcceptsWithin M1 acc1 x 1 ↔ x = [] := by
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    interval_cases s
    · rw [run_zero] at hc
      have hc' : c = init M1 x := by simpa using hc
      rw [hc'] at hh
      exact absurd hh (m1_not_halted_init x)
    · cases x with
      | nil => rfl
      | cons b bs =>
          rw [m1_run_one_cons b bs] at hc
          have hc' : c = m1Reject b bs := by simpa using hc
          rw [hc'] at ha
          exact absurd ha (by rw [m1_acc_reject]; simp)
  · intro hx
    subst hx
    exact ⟨1, le_rfl, m1Accept, by rw [m1_run_one_nil]; simp, m1_halted_accept, m1_acc_accept⟩

/-- `M1` 在 1 步时所有格局都已停机。 -/
theorem m1_total_one (x : List Bool) : ∀ c ∈ run M1 1 (init M1 x), Halted M1 c := by
  cases x with
  | nil =>
      intro c hc
      rw [m1_run_one_nil] at hc
      have hc' : c = m1Accept := by simpa using hc
      rw [hc']; exact m1_halted_accept
  | cons b bs =>
      intro c hc
      rw [m1_run_one_cons b bs] at hc
      have hc' : c = m1Reject b bs := by simpa using hc
      rw [hc']; exact m1_halted_reject b bs

/-- `M1` 两步后运行集为空（一步全停）。 -/
theorem m1_run_two_nil (x : List Bool) : run M1 2 (init M1 x) = [] := by
  rw [show (2 : Nat) = 1 + 1 from rfl, run_succ]
  exact flatMap_step_eq_nil M1 _ (m1_total_one x)

/-! ## 9. `M2` 的接受刻画：最多三步，接受 ⟺ `[true,true]` -/

def m2Reject (l : List (Fin 3)) (a : Fin 3) (r : List (Fin 3)) : C M2 :=
  { state := e3, left := l, head := a, right := r }

def m2Accept (l : List (Fin 3)) (a : Fin 3) (r : List (Fin 3)) : C M2 :=
  { state := e4, left := l, head := a, right := r }

theorem m2_halted_accept (l a r) : Halted M2 (m2Accept l a r) := rfl
theorem m2_halted_reject (l a r) : Halted M2 (m2Reject l a r) := rfl

theorem m2_acc_reject (l a r) : acc2 (m2Reject l a r).state = false := by
  simp [acc2, m2Reject, e3, e4]

theorem m2_acc_accept (l a r) : acc2 (m2Accept l a r).state = true := rfl

theorem m2_not_halted_init (x : List Bool) : ¬ Halted M2 (init M2 x) := by
  cases x with
  | nil => simp [Halted, init, M2, a0, e0]
  | cons b bs => cases b <;> simp [Halted, init, M2, bitSym, a0, a1, a2, e0, e1, e2, e3]

/-- 拒绝格局的状态不是接受态，因此「`1/2/3` 步运行集里全是拒绝格局」直接排除接受。 -/
theorem m2_not_accepts (x : List Bool) (r1 r2 r3 : List (C M2))
    (h1 : run M2 1 (init M2 x) = r1) (h2 : run M2 2 (init M2 x) = r2)
    (h3 : run M2 3 (init M2 x) = r3)
    (e1 : ∀ c ∈ r1, acc2 c.state = false)
    (e2 : ∀ c ∈ r2, acc2 c.state = false)
    (e3 : ∀ c ∈ r3, acc2 c.state = false) :
    ¬ AcceptsWithin M2 acc2 x 3 := by
  rintro ⟨s, hs, c, hc, hh, ha⟩
  interval_cases s
  · rw [run_zero] at hc
    have hc' : c = init M2 x := by simpa using hc
    rw [hc'] at ha
    cases x with
    | nil => simp [acc2, init, M2, a0, e0, e4] at ha
    | cons b bs => cases b <;> simp [acc2, init, M2, bitSym, a0, a1, a2, e0, e4] at ha
  · rw [h1] at hc
    exact absurd ha (by rw [e1 c hc]; simp)
  · rw [h2] at hc
    exact absurd ha (by rw [e2 c hc]; simp)
  · rw [h3] at hc
    exact absurd ha (by rw [e3 c hc]; simp)

theorem m2_run_two_nil_of_one (x : List Bool) (r1 : List (C M2))
    (h1 : run M2 1 (init M2 x) = r1) (e1 : ∀ c ∈ r1, Halted M2 c) :
    run M2 2 (init M2 x) = [] := by
  rw [show (2 : Nat) = 1 + 1 from rfl, run_succ, h1]
  exact flatMap_step_eq_nil M2 _ e1

theorem m2_run_three_nil_of_one (x : List Bool) (r1 : List (C M2))
    (h1 : run M2 1 (init M2 x) = r1) (e1 : ∀ c ∈ r1, Halted M2 c) :
    run M2 3 (init M2 x) = [] := by
  rw [show (3 : Nat) = 2 + 1 from rfl, run_succ, m2_run_two_nil_of_one x r1 h1 e1]
  rfl

/-- 一步就全停（全为拒绝格局）⇒ 三步内不接受。 -/
theorem m2_not_accepts_of_run1 (x : List Bool) (r1 : List (C M2))
    (h1 : run M2 1 (init M2 x) = r1)
    (halt : ∀ c ∈ r1, Halted M2 c)
    (e1 : ∀ c ∈ r1, acc2 c.state = false) :
    ¬ AcceptsWithin M2 acc2 x 3 := by
  have h2 : run M2 2 (init M2 x) = [] := m2_run_two_nil_of_one x r1 h1 halt
  have h3 : run M2 3 (init M2 x) = [] := by
    rw [show (3 : Nat) = 2 + 1 from rfl, run_succ, h2]; rfl
  exact m2_not_accepts x r1 [] [] h1 h2 h3 e1 (by intro c hc; simp at hc)
    (by intro c hc; simp at hc)

/-- 两步才全停（第一步的格局不是接受态、第二步全是拒绝格局）⇒ 三步内不接受。 -/
theorem m2_not_accepts_of_run2 (x : List Bool) (c1 : C M2) (r2 : List (C M2))
    (h1 : run M2 1 (init M2 x) = [c1])
    (e1 : acc2 c1.state = false)
    (h2 : run M2 2 (init M2 x) = r2)
    (halt2 : ∀ c ∈ r2, Halted M2 c)
    (e2 : ∀ c ∈ r2, acc2 c.state = false) :
    ¬ AcceptsWithin M2 acc2 x 3 := by
  have h3 : run M2 3 (init M2 x) = [] := by
    rw [show (3 : Nat) = 2 + 1 from rfl, run_succ, h2]
    exact flatMap_step_eq_nil M2 _ halt2
  exact m2_not_accepts x [c1] r2 [] h1 h2 h3
    (by intro c hc; simp at hc; subst hc; exact e1) e2 (by intro c hc; simp at hc)

/-- 三步内接受 ⟺ 输入恰为 `[true,true]`。 -/
theorem m2_accepts_iff (x : List Bool) : AcceptsWithin M2 acc2 x 3 ↔ x = [true, true] := by
  constructor
  · intro h
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · refine absurd h (m2_not_accepts_of_run1 [] [m2Reject [] a0 []] rfl ?_ ?_)
      · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
      · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
    · cases a with
      | false =>
          refine absurd h (m2_not_accepts_of_run1 [false] [m2Reject [] a1 []] rfl ?_ ?_)
          · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
          · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      | true =>
          refine absurd h (m2_not_accepts_of_run2 [true] ⟨e1, [a2], a0, []⟩
            [m2Reject [a2] a0 []] rfl ?_ rfl ?_ ?_)
          · simp [acc2, M2, e1, e4]
          · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
          · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
    · rcases a with _ | _ <;> rcases b with _ | _
      · refine absurd h (m2_not_accepts_of_run1 [false, false] [m2Reject [] a1 [a1]] rfl ?_ ?_)
        · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · refine absurd h (m2_not_accepts_of_run1 [false, true] [m2Reject [] a1 [a2]] rfl ?_ ?_)
        · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · refine absurd h (m2_not_accepts_of_run2 [true, false] ⟨e1, [a2], a1, []⟩
          [m2Reject [a2] a1 []] rfl ?_ rfl ?_ ?_)
        · simp [acc2, M2, e1, e4]
        · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · rfl
    · rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _
      · refine absurd h (m2_not_accepts_of_run1 (false :: false :: false :: rest)
          [m2Reject [] a1 ((false :: false :: rest).map bitSym)] rfl ?_ ?_)
        · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · refine absurd h (m2_not_accepts_of_run1 (false :: false :: true :: rest)
          [m2Reject [] a1 ((false :: true :: rest).map bitSym)] rfl ?_ ?_)
        · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · refine absurd h (m2_not_accepts_of_run1 (false :: true :: false :: rest)
          [m2Reject [] a1 ((true :: false :: rest).map bitSym)] rfl ?_ ?_)
        · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · refine absurd h (m2_not_accepts_of_run1 (false :: true :: true :: rest)
          [m2Reject [] a1 ((true :: true :: rest).map bitSym)] rfl ?_ ?_)
        · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · refine absurd h (m2_not_accepts_of_run2 (true :: false :: false :: rest)
          ⟨e1, [a2], a1, ((false :: rest).map bitSym)⟩
          [m2Reject [a2] a1 ((false :: rest).map bitSym)] rfl ?_ rfl ?_ ?_)
        · simp [acc2, M2, e1, e4]
        · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · refine absurd h (m2_not_accepts_of_run2 (true :: false :: true :: rest)
          ⟨e1, [a2], a1, ((true :: rest).map bitSym)⟩
          [m2Reject [a2] a1 ((true :: rest).map bitSym)] rfl ?_ rfl ?_ ?_)
        · simp [acc2, M2, e1, e4]
        · intro cf hc; simp at hc; subst hc; exact m2_halted_reject _ _ _
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · refine absurd h (m2_not_accepts (true :: true :: false :: rest)
          [⟨e1, [a2], a2, ((false :: rest).map bitSym)⟩]
          [⟨e2, [a2, a2], a1, rest.map bitSym⟩]
          [m2Reject [a2, a2] a1 (rest.map bitSym)] rfl rfl rfl ?_ ?_ ?_)
        · intro cf hc; simp at hc; subst hc; simp [acc2, M2, e1, e4]
        · intro cf hc; simp at hc; subst hc; simp [acc2, M2, e2, e4]
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
      · refine absurd h (m2_not_accepts (true :: true :: true :: rest)
          [⟨e1, [a2], a2, ((true :: rest).map bitSym)⟩]
          [⟨e2, [a2, a2], a2, rest.map bitSym⟩]
          [m2Reject [a2, a2] a2 (rest.map bitSym)] rfl rfl rfl ?_ ?_ ?_)
        · intro cf hc; simp at hc; subst hc; simp [acc2, M2, e1, e4]
        · intro cf hc; simp at hc; subst hc; simp [acc2, M2, e2, e4]
        · intro cf hc; simp at hc; subst hc; exact m2_acc_reject _ _ _
  · intro hx
    subst hx
    exact ⟨3, le_rfl, m2Accept [a2, a2] a0 [],
      by rw [show run M2 3 (init M2 [true, true]) = [m2Accept [a2, a2] a0 []] from rfl]; simp,
      m2_halted_accept _ _ _, m2_acc_accept _ _ _⟩

/-! ## 10. `M2` 三步全停机、`M12` 四步全停机 -/

/-- `M2` 在 3 步时全部停机（每个分支要么已消失，要么停在状态 3 / 4）。 -/
theorem m2_total_three (x : List Bool) : ∀ c ∈ run M2 3 (init M2 x), Halted M2 c := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · intro cf hc
    rw [show run M2 3 (init M2 []) = [] from by
      exact m2_run_three_nil_of_one [] [m2Reject [] a0 []] rfl
        (by intro d hd; simp at hd; subst hd; exact m2_halted_reject _ _ _)] at hc
    exact absurd hc (by simp)
  · cases a with
    | false =>
        intro cf hc
        rw [show run M2 3 (init M2 [false]) = [] from by
          exact m2_run_three_nil_of_one [false] [m2Reject [] a1 []] rfl
            (by intro d hd; simp at hd; subst hd; exact m2_halted_reject _ _ _)] at hc
        exact absurd hc (by simp)
    | true =>
        intro cf hc
        rw [show run M2 3 (init M2 [true]) = [] from by
          rw [show (3 : Nat) = 2 + 1 from rfl, run_succ]
          rw [show run M2 2 (init M2 [true]) = [m2Reject [a2] a0 []] from rfl]
          rw [flatMap_singleton, show step M2 (m2Reject [a2] a0 []) = [] from rfl]
          ] at hc
        exact absurd hc (by simp)
  · rcases a with _ | _ <;> rcases b with _ | _
    · intro cf hc
      rw [show run M2 3 (init M2 [false, false]) = [] from by
        exact m2_run_three_nil_of_one [false, false] [m2Reject [] a1 [a1]] rfl
          (by intro d hd; simp at hd; subst hd; exact m2_halted_reject _ _ _)] at hc
      exact absurd hc (by simp)
    · intro cf hc
      rw [show run M2 3 (init M2 [false, true]) = [] from by
        exact m2_run_three_nil_of_one [false, true] [m2Reject [] a1 [a2]] rfl
          (by intro d hd; simp at hd; subst hd; exact m2_halted_reject _ _ _)] at hc
      exact absurd hc (by simp)
    · intro cf hc
      rw [show run M2 3 (init M2 [true, false]) = [] from by
        rw [show (3 : Nat) = 2 + 1 from rfl, run_succ]
        rw [show run M2 2 (init M2 [true, false]) = [m2Reject [a2] a1 []] from rfl]
        rw [flatMap_singleton, show step M2 (m2Reject [a2] a1 []) = [] from rfl]] at hc
      exact absurd hc (by simp)
    · intro cf hc
      rw [show run M2 3 (init M2 [true, true]) = [m2Accept [a2, a2] a0 []] from rfl] at hc
      have hc' : cf = m2Accept [a2, a2] a0 [] := by simpa using hc
      rw [hc']; exact m2_halted_accept _ _ _
  · rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _
    · intro cf hc
      rw [show run M2 3 (init M2 (false :: false :: false :: rest)) = [] from by
        exact m2_run_three_nil_of_one _ [m2Reject [] a1 ((false :: false :: rest).map bitSym)] rfl
          (by intro d hd; simp at hd; subst hd; exact m2_halted_reject _ _ _)] at hc
      exact absurd hc (by simp)
    · intro cf hc
      rw [show run M2 3 (init M2 (false :: false :: true :: rest)) = [] from by
        exact m2_run_three_nil_of_one _ [m2Reject [] a1 ((false :: true :: rest).map bitSym)] rfl
          (by intro d hd; simp at hd; subst hd; exact m2_halted_reject _ _ _)] at hc
      exact absurd hc (by simp)
    · intro cf hc
      rw [show run M2 3 (init M2 (false :: true :: false :: rest)) = [] from by
        exact m2_run_three_nil_of_one _ [m2Reject [] a1 ((true :: false :: rest).map bitSym)] rfl
          (by intro d hd; simp at hd; subst hd; exact m2_halted_reject _ _ _)] at hc
      exact absurd hc (by simp)
    · intro cf hc
      rw [show run M2 3 (init M2 (false :: true :: true :: rest)) = [] from by
        exact m2_run_three_nil_of_one _ [m2Reject [] a1 ((true :: true :: rest).map bitSym)] rfl
          (by intro d hd; simp at hd; subst hd; exact m2_halted_reject _ _ _)] at hc
      exact absurd hc (by simp)
    · intro cf hc
      rw [show run M2 3 (init M2 (true :: false :: false :: rest)) = [] from by
        rw [show (3 : Nat) = 2 + 1 from rfl, run_succ]
        rw [show run M2 2 (init M2 (true :: false :: false :: rest)) =
          [m2Reject [a2] a1 ((false :: rest).map bitSym)] from rfl]
        rw [flatMap_singleton, show step M2 (m2Reject [a2] a1 ((false::rest).map bitSym)) = [] from rfl]] at hc
      exact absurd hc (by simp)
    · intro cf hc
      rw [show run M2 3 (init M2 (true :: false :: true :: rest)) = [] from by
        rw [show (3 : Nat) = 2 + 1 from rfl, run_succ]
        rw [show run M2 2 (init M2 (true :: false :: true :: rest)) =
          [m2Reject [a2] a1 ((true :: rest).map bitSym)] from rfl]
        rw [flatMap_singleton, show step M2 (m2Reject [a2] a1 ((true::rest).map bitSym)) = [] from rfl]] at hc
      exact absurd hc (by simp)
    · intro cf hc
      rw [show run M2 3 (init M2 (true :: true :: false :: rest)) =
        [m2Reject [a2, a2] a1 (rest.map bitSym)] from rfl] at hc
      have hc' : cf = m2Reject [a2, a2] a1 (rest.map bitSym) := by simpa using hc
      rw [hc']; exact m2_halted_reject _ _ _
    · intro cf hc
      rw [show run M2 3 (init M2 (true :: true :: true :: rest)) =
        [m2Reject [a2, a2] a2 (rest.map bitSym)] from rfl] at hc
      have hc' : cf = m2Reject [a2, a2] a2 (rest.map bitSym) := by simpa using hc
      rw [hc']; exact m2_halted_reject _ _ _

/-- `M1` 三步后运行集也为空。 -/
theorem m1_run_three_nil (x : List Bool) : run M1 3 (init M1 x) = [] := by
  rw [show (3 : Nat) = 2 + 1 from rfl, run_succ, m1_run_two_nil]
  rfl

/-- `M12` 的初始格局永不停机。 -/
theorem m12_not_halted_init (x : List Bool) : ¬ Halted M12 (init M12 x) := by
  cases x with
  | nil => simp [Halted, init, M12, g0]
  | cons b bs => cases b <;> simp [Halted, init, M12, g0, bitSym]

/-! ## 11. 接受等价与 `MachineOrCombine` 的实例 -/

/-- `M12` 在 4 步内接受 ⟺ `M1` 在 1 步内接受或 `M2` 在 3 步内接受。 -/
theorem m12_accepts_iff (x : List Bool) :
    AcceptsWithin M12 acc12 x 4 ↔
      AcceptsWithin M1 acc1 x 1 ∨ AcceptsWithin M2 acc2 x 3 := by
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    rcases s with _ | t
    · rw [run_zero] at hc
      have hc' : c = init M12 x := by simpa using hc
      rw [hc'] at hh
      exact absurd hh (m12_not_halted_init x)
    · have hmem : c ∈ (run M1 t (init M1 x)).map mapCfg1 ++
          (run M2 t (init M2 x)).map mapCfg2 := by
        rw [← run_M12 x t]
        exact hc
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨c1, hc1, hc1eq⟩
        subst hc1eq
        have hh1 : Halted M1 c1 := (halted_mapCfg_emb1 c1).mp hh
        have ha1 : acc1 c1.state = true := by
          rw [← acc12_mapCfg_emb1 c1]
          exact ha
        have ht : t ≤ 3 := by omega
        have ht1 : 1 ≤ t := by
          rcases t with _ | t'
          · rw [run_zero] at hc1
            have hc1' : c1 = init M1 x := by simpa using hc1
            rw [hc1'] at hh1
            exact absurd hh1 (m1_not_halted_init x)
          · omega
        exact Or.inl (acceptsWithin_of_le_of_total M1 acc1 x (t := 1)
          (m1_total_one x) ht1 ⟨t, le_rfl, c1, hc1, hh1, ha1⟩)
      · rcases List.mem_map.mp h2 with ⟨c2, hc2, hc2eq⟩
        subst hc2eq
        have hh2 : Halted M2 c2 := (halted_mapCfg_emb2 c2).mp hh
        have ha2 : acc2 c2.state = true := by
          rw [← acc12_mapCfg_emb2 c2]
          exact ha
        exact Or.inr (acceptsWithin_mono M2 acc2 x (by omega)
          ⟨t, le_rfl, c2, hc2, hh2, ha2⟩)
  · rintro (h1 | h2)
    · obtain ⟨s, hs, c, hc, hh, ha⟩ := h1
      refine ⟨s + 1, by omega, mapCfg1 c, ?_, (halted_mapCfg_emb1 c).mpr hh, ?_⟩
      · rw [run_M12 x s]
        exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      · rw [acc12_mapCfg_emb1]
        exact ha
    · obtain ⟨s, hs, c, hc, hh, ha⟩ := h2
      refine ⟨s + 1, by omega, mapCfg2 c, ?_, (halted_mapCfg_emb2 c).mpr hh, ?_⟩
      · rw [run_M12 x s]
        exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      · rw [acc12_mapCfg_emb2]
        exact ha

/-- `M12` 的 4 步接受刻画。 -/
theorem m12_accepts_iff_four (x : List Bool) :
    AcceptsWithin M12 acc12 x 4 ↔ x = [] ∨ x = [true, true] := by
  rw [m12_accepts_iff x]
  exact ⟨fun h => h.elim (fun h1 => Or.inl ((m1_accepts_iff x).mp h1))
      (fun h2 => Or.inr ((m2_accepts_iff x).mp h2)),
    fun h => h.elim (fun h1 => Or.inl ((m1_accepts_iff x).mpr h1))
      (fun h2 => Or.inr ((m2_accepts_iff x).mpr h2))⟩

/-- `M12` 在 4 步时全停机（`4 * (n+1)^0 = 4`）。 -/
theorem m12_total_four (x : List Bool) :
    ∀ c ∈ run M12 (4 * (x.length + 1) ^ 0) (init M12 x), Halted M12 c := by
  have h4 : 4 * (x.length + 1) ^ 0 = 3 + 1 := by simp
  intro c hc
  rw [h4, run_M12 x 3, m1_run_three_nil] at hc
  simp only [List.nil_append, List.map_nil] at hc
  rcases List.mem_map.mp hc with ⟨c2, hc2, rfl⟩
  exact (halted_mapCfg_emb2 c2).mpr (m2_total_three x c2 hc2)

/-- **`MachineOrCombine` 的字段对本实例成立**：合并机 `M12`、接受集 `acc12`、
时间界 `4 = 4(n+1)^0`，两支的界分别是 `1 = 1(n+1)^0` 与 `3 = 3(n+1)^0`。

这正是 E25 §3.3 里 `MachineOrCombine` 的那两个字段（对该实例取值）。 -/
theorem orCombine_fields :
    (∀ x : List Bool, ∀ c' ∈ run M12 (4 * (x.length + 1) ^ 0) (init M12 x),
        Halted M12 c') ∧
      (∀ x : List Bool,
        AcceptsWithin M12 acc12 x (4 * (x.length + 1) ^ 0) ↔
          AcceptsWithin M1 acc1 x (1 * (x.length + 1) ^ 0) ∨
          AcceptsWithin M2 acc2 x (3 * (x.length + 1) ^ 0)) := by
  refine ⟨m12_total_four, ?_⟩
  intro x
  have h4 : 4 * (x.length + 1) ^ 0 = 4 := by simp
  have h1 : 1 * (x.length + 1) ^ 0 = 1 := by simp
  have h3 : 3 * (x.length + 1) ^ 0 = 3 := by simp
  rw [h4, h1, h3]
  exact m12_accepts_iff x

/-- **存在性形式**：`MachineOrCombine` 的见证（对该实例）。 -/
theorem orCombine_instance :
    ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (c k : Nat),
      (∀ x : List Bool, ∀ c' ∈ run M (c * (x.length + 1) ^ k) (init M x),
        Halted M c') ∧
      (∀ x : List Bool,
        AcceptsWithin M acc x (c * (x.length + 1) ^ k) ↔
          AcceptsWithin M1 acc1 x (1 * (x.length + 1) ^ 0) ∨
          AcceptsWithin M2 acc2 x (3 * (x.length + 1) ^ 0)) :=
  ⟨M12, acc12, 4, 0, m12_total_four, fun x => (orCombine_fields.2 x)⟩

/-- **无条件主定理**：`{[]} ∪ {[true,true]} ∈ PolyNTIME`。
这不是条件式：合并机是显式构造的。 -/
theorem union_empty_pair_tt_mem :
    PvsNP.PolyNTIMESingle.PolyNTIME (fun x : List Bool => x = [] ∨ x = [true, true]) := by
  refine ⟨M12, acc12, 4, 0, m12_total_four, fun x => ?_⟩
  rw [orCombine_fields.2 x]
  have hb1 : 1 * (x.length + 1) ^ 0 = 1 := by simp
  have hb3 : 3 * (x.length + 1) ^ 0 = 3 := by simp
  rw [hb1, hb3]
  exact ⟨fun h => h.elim (fun h1 => Or.inl ((m1_accepts_iff x).mpr h1))
      (fun h2 => Or.inr ((m2_accepts_iff x).mpr h2)),
    fun h => h.elim (fun h1 => Or.inl ((m1_accepts_iff x).mp h1))
      (fun h2 => Or.inr ((m2_accepts_iff x).mp h2))⟩

/-- `{[]}` 本身属于 `PolyNTIME`（界 `1 * (n+1)^0`）。 -/
theorem m1_mem_PolyNTIME : PvsNP.PolyNTIMESingle.PolyNTIME (fun x : List Bool => x = []) := by
  refine ⟨M1, acc1, 1, 0, ?_, ?_⟩
  · intro x c hc
    rw [show 1 * (x.length + 1) ^ 0 = 1 from by simp] at hc
    exact m1_total_one x c hc
  · intro x
    rw [show 1 * (x.length + 1) ^ 0 = 1 from by simp]
    exact (m1_accepts_iff x).symm

/-- `{[true,true]}` 本身属于 `PolyNTIME`（界 `3 * (n+1)^0`）。 -/
theorem m2_mem_PolyNTIME : PvsNP.PolyNTIMESingle.PolyNTIME (fun x : List Bool => x = [true, true]) := by
  refine ⟨M2, acc2, 3, 0, ?_, ?_⟩
  · intro x c hc
    rw [show 3 * (x.length + 1) ^ 0 = 3 from by simp] at hc
    exact m2_total_three x c hc
  · intro x
    rw [show 3 * (x.length + 1) ^ 0 = 3 from by simp]
    exact (m2_accepts_iff x).symm

/-! ## 12. 防退化：拒绝的输入与两条都可达的分支 -/

/-- 合并机**不**接受 `[true]` 与 `[false,true]`（它不退化成一个「全接受」的机器）。 -/
theorem merge_rejects :
    ¬ AcceptsWithin M12 acc12 [true] 4 ∧
      ¬ AcceptsWithin M12 acc12 [false, true] 4 := by
  constructor <;> intro h <;> rw [m12_accepts_iff_four] at h
  · rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- 第一步分支 1 真的可达（落在 `emb1 M1.start`）。 -/
theorem branch1_reachable :
    ∃ c ∈ run M12 1 (init M12 []), c.state = emb1 M1.start := by
  refine ⟨mapCfg1 (init M1 []), ?_, rfl⟩
  rw [run_M12_one]
  simp

/-- 第一步分支 2 真的可达（落在 `emb2 M2.start`）。 -/
theorem branch2_reachable :
    ∃ c ∈ run M12 1 (init M12 [true, true]), c.state = emb2 M2.start := by
  refine ⟨mapCfg2 (init M2 [true, true]), ?_, rfl⟩
  rw [run_M12_one]
  simp

/-! ## 13. 边界（必读）

* 本文件证明的是：**这一对**具体机器 `M1`（`{[]}`）与 `M2`（`{[true,true]}`）
  可以被合并成一台机器，且 `MachineOrCombine` 的两个字段对
  `(M12, acc12, c = 4, k = 0, 两台界 1 与 3)` 成立。
  因此 E25 的 `MachineOrCombine` **不是空条件** —— 它至少有一个真实例。
* 本文件**没有**证明 `MachineOrCombine` 本身（全称命题：任意两台机、任意多项式界）。
  语言层面的并集封闭（任意 `L₁ L₂ ∈ PolyNTIME`）仍然只有 E25 的条件式
  `PolyNTIME_union_of_combine`，本文件没有把它变成无条件定理。
* 本文件没有碰 `MachineAndCombine`（交）与 `PolyRecodeClosed`（重编码）。
* 零 `sorry` / `admit` / 新增 `axiom`；公理足迹见 §14。
-/

/-! ## 14. 公理足迹 -/

#print axioms m1_accepts_iff
#print axioms m1_mem_PolyNTIME
#print axioms m2_mem_PolyNTIME
#print axioms m2_accepts_iff
#print axioms m2_total_three
#print axioms run_M12
#print axioms m12_accepts_iff
#print axioms m12_total_four
#print axioms orCombine_fields
#print axioms orCombine_instance
#print axioms union_empty_pair_tt_mem
#print axioms merge_rejects
#print axioms branch1_reachable
#print axioms branch2_reachable
#print axioms MachineOrCombine
