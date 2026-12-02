/-
# L7ep · 控制边落到**真 δ**：`init→test→descend→pushRd` 真单步

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 做了什么

`L7eo` 的 `stepK8` 是**设计层**控制图：`init/test/descend` 三边在 `realTM7` 的 δ 表里
还是恒等（`delta` 的 `_` 支），所以 `realTM7.run 1 start = start`。本卡把这三条边
**落到真 δ**：新机器 `realTM8`（δ = `delta8`，只在 `init/test/descend` 三相与 `realTM7`
不同，其余逐字相同），一步改状态字即可——因为这四相的 `enc` 形状相同
（`SavitchControl.enc_shape_ctrl`：左=栈、头=`scratch` 头、右=`scratch` 尾）。

| 边 | 真 δ 动作 | 结果 |
|---|---|---|
| `init → test` | 读头写回、`stay`；状态 `st7 init c → st7 test c` | `enc⟨c,test,stk,scr⟩` |
| `test → descend` | 同上，`st7 test c → st7 descend c` | `enc⟨c,descend,stk,scr⟩` |
| `descend → pushRd` | 同上，`st7 descend c → st7 pushRd c` | `enc⟨c,pushRd,stk,scr⟩` |

- **唯一验收** `start_moves`：`realTM8.run 1 start ≠ start`，且 `start_step` 给出
  **动到哪里**：`⟨st7 test bl, [], blankA, []⟩`（状态字换了，带面/头/尾一个格没动）。
- **`step_eq_ctrl`**：全 16 相位逐字 `realTM8.step (enc n s) = enc n (stepK9 n s)`，
  其中 `stepK9` = `stepK` 在 `init/test/descend` 补真转发（其余相位沿用 `stepK`）。
- **跨帧/跨相位真边**（真 δ 单步，逐字）：`popRd→popMv`、`popMv→back`、
  `mergeAll→back`、`mergeAny→back`、`base→backOpen`、`readParent→pushRd`、
  `depthInc→back`、`depthDec→back`、`pushRd→pushWr`、`pushWr→pushRd`、`pushRd→halt`。

## 诚实边界（单带一步做不到的边）

设计图里这几条边在 `realTM7` 的 δ 上**一步到不了**，本卡不出假定理：

1. `back → mergeAll/Any`：`back` 的头格是**进位符**（`symOf carry`），`merge*` 的头格是
   **`scratch` 头**。单带一步只能写一格 + 左/右移一格，移到 `scratch` 区至少要
   **2 相**（右移 ∥ 写回）。
2. `backOpen → readParent`：`readParent` 的头在**父累加偏移** `parentAccOffset n = 2W+2`
   处，`backOpen` 的头在 `stack`/`scratch` 交界。需右移 `parentAccOffset n` 格，
   **≥ 2W+3 相**。
3. `popRd → base`（空栈分支）：真 δ 的 `popRd` 无论栈空否都写空白转 `popMv`（两相擦格），
   没有「测空分支」。要测空需**再插 1 相**（`popRd` 读头为空白 → `base`）。
4. `depthInc → pushRd`、`merge* → depthDec`：真 δ 里 `depthInc`/`merge*` 直接收在
   `back`（`step_depthInc7`/`step_mergeAll7`），设计图让它们转 `pushRd`/`depthDec`，
   差 **1 相**（经 `back` 再转）。
-/

import PvsNP.SavitchControl

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchRealControl

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM SavitchRealTQBF
  SavitchRealTQBF2 SavitchFullRun SavitchControl

/-- 本文件固定用 `Fin 64` 的 `enc`（消歧）。 -/
local notation "enc" => SavitchRealTQBF2.enc

/-! ## §1 真机器 `realTM8`：只改三条控制边的 δ -/

/-- `delta8`：在 `delta` 上把 `init/test/descend` 三相改成真转发（改状态字），其余逐字照抄。 -/
def delta8 (q : Fin 64) (g : Alph) : Fin 64 × Alph × Dir :=
  match phOf7 q with
  | .init => (st7 .test (carryOf7 q), g, .stay)
  | .test => (st7 .descend (carryOf7 q), g, .stay)
  | .descend => (st7 .pushRd (carryOf7 q), g, .stay)
  | _ => delta q g

/-- **真机器 `realTM8`**：`realTM7` 的控制边升级版（启动/接受/拒绝/空白/输入全同）。 -/
def realTM8 : TM (Fin 64) Alph where
  start := st7 .init .bl
  accept := st7 .halt .z1
  reject := st7 .halt .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta8

/-- 设计单步（真 δ 版）：`init/test/descend` 真转发，其余沿用 `stepK`。 -/
def stepK9 (n : ℕ) (s : K7) : K7 :=
  match s.ph with
  | .init => { s with ph := .test }
  | .test => { s with ph := .descend }
  | .descend => { s with ph := .pushRd }
  | _ => stepK n s

/-! ## §2 三相的真 δ 单步（逐字，符号无关但相位相关） -/

theorem not_halted8 {p : Ph7} (hp : p ≠ .halt) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM8.halted (⟨st7 p c, l, a, r⟩ : Cfg (Fin 64) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st7_inj (show st7 p c = st7 .halt .z1 from hh)).1
  · exact hp (st7_inj (show st7 p c = st7 .halt .z0 from hh)).1

/-- `enc` 在 `init` 上逐字段字面。 -/
theorem enc_init (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc n ⟨c, .init, stk, scr⟩ : Cfg (Fin 64) Alph) =
      ⟨st7 .init c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- `enc` 在 `test` 上逐字段字面。 -/
theorem enc_test (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc n ⟨c, .test, stk, scr⟩ : Cfg (Fin 64) Alph) =
      ⟨st7 .test c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- `enc` 在 `descend` 上逐字段字面。 -/
theorem enc_descend (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc n ⟨c, .descend, stk, scr⟩ : Cfg (Fin 64) Alph) =
      ⟨st7 .descend c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- `enc` 在 `pushRd` 上逐字段字面。 -/
theorem enc_pushRd (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc n ⟨c, .pushRd, stk, scr⟩ : Cfg (Fin 64) Alph) =
      ⟨st7 .pushRd c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- **真 δ 边 `init → test`**（任意状态/栈/草稿，一步）。 -/
theorem step_init8 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .init, stk, scr⟩) = enc n ⟨c, .test, stk, scr⟩ := by
  have hlt := not_halted8 (p := .init) (by decide) c (stk.map symOf) (headSym scr)
    (scr.tail.map symOf)
  rw [enc_init n c stk scr]
  have hstep : realTM8.step
      (⟨st7 .init c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ : Cfg (Fin 64) Alph)
      = ⟨st7 .test c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM8.halted _› hlt
    · simp [realTM8, delta8, phOf7_st, carryOf7_st, TM.move]
  rw [hstep]
  exact (enc_test n c stk scr).symm

/-- **真 δ 边 `test → descend`**。 -/
theorem step_test8 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .test, stk, scr⟩) = enc n ⟨c, .descend, stk, scr⟩ := by
  have hlt := not_halted8 (p := .test) (by decide) c (stk.map symOf) (headSym scr)
    (scr.tail.map symOf)
  rw [enc_test n c stk scr]
  have hstep : realTM8.step
      (⟨st7 .test c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ : Cfg (Fin 64) Alph)
      = ⟨st7 .descend c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM8.halted _› hlt
    · simp [realTM8, delta8, phOf7_st, carryOf7_st, TM.move]
  rw [hstep]
  exact (enc_descend n c stk scr).symm

/-- **真 δ 边 `descend → pushRd`**。 -/
theorem step_descend8 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .descend, stk, scr⟩) = enc n ⟨c, .pushRd, stk, scr⟩ := by
  have hlt := not_halted8 (p := .descend) (by decide) c (stk.map symOf) (headSym scr)
    (scr.tail.map symOf)
  rw [enc_descend n c stk scr]
  have hstep : realTM8.step
      (⟨st7 .descend c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ : Cfg (Fin 64) Alph)
      = ⟨st7 .pushRd c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM8.halted _› hlt
    · simp [realTM8, delta8, phOf7_st, carryOf7_st, TM.move]
  rw [hstep]
  exact (enc_pushRd n c stk scr).symm

/-! ## §3 其余相位：`realTM8` 与 `realTM7` 单步逐字相同 -/

/-- 三相之外，`delta8 = delta`。 -/
theorem delta8_agree (q : Fin 64) (g : Alph)
    (h1 : phOf7 q ≠ .init) (h2 : phOf7 q ≠ .test) (h3 : phOf7 q ≠ .descend) :
    delta8 q g = SavitchRealTQBF2.delta q g := by
  generalize hp : phOf7 q = P at *
  cases P <;> simp_all [delta8, SavitchRealTQBF2.delta]

/-- 三相之外，两机器在任一构型上单步相同（`halted` 条件同，`move` 同空白）。 -/
theorem step8_eq7 (q : Fin 64) (l : List Alph) (a : Alph) (r : List Alph)
    (h1 : phOf7 q ≠ .init) (h2 : phOf7 q ≠ .test) (h3 : phOf7 q ≠ .descend) :
    realTM8.step (⟨q, l, a, r⟩ : Cfg (Fin 64) Alph) = realTM7.step ⟨q, l, a, r⟩ := by
  have hd : delta8 q a = SavitchRealTQBF2.delta q a := delta8_agree q a h1 h2 h3
  simp only [TM.step]
  apply if_congr Iff.rfl
  · rfl
  · simp only [realTM8, realTM7]
    rw [hd]
    simp [TM.move]

/-- 三相之外，任一构型上两机器单步相同（构型可先按状态字认）。 -/
theorem step8_eq7_cfg (cfg : Cfg (Fin 64) Alph) (q : Fin 64) (hq : cfg.state = q)
    (h1 : phOf7 q ≠ .init) (h2 : phOf7 q ≠ .test) (h3 : phOf7 q ≠ .descend) :
    realTM8.step cfg = realTM7.step cfg := by
  obtain ⟨q', l, a, r⟩ := cfg
  have hq' : q' = q := hq
  subst hq'
  exact step8_eq7 q' l a r h1 h2 h3

/-- 编码态上：三相之外单步同 `realTM7`。 -/
theorem step8_eq7_enc (n : ℕ) (c : SG) (p : Ph7) (stk scr : List SG)
    (h1 : p ≠ .init) (h2 : p ≠ .test) (h3 : p ≠ .descend) :
    realTM8.step (enc n ⟨c, p, stk, scr⟩) = realTM7.step (enc n ⟨c, p, stk, scr⟩) :=
  step8_eq7_cfg (enc n ⟨c, p, stk, scr⟩) (st7 p c) (SavitchFullRun.enc_state n _)
    (by rwa [phOf7_st]) (by rwa [phOf7_st]) (by rwa [phOf7_st])

/-! ## §4 验收引擎：全 16 相位 `step_eq_ctrl` -/

/-- **`step_eq_ctrl`**：`realTM8.step ∘ enc = enc ∘ stepK9`，全 16 相位逐字。 -/
theorem step_eq_ctrl (n : ℕ) (s : K7) :
    realTM8.step (enc n s) = enc n (stepK9 n s) := by
  obtain ⟨c, p, stk, scr⟩ := s
  cases p
  case init => exact step_init8 n c stk scr
  case test => exact step_test8 n c stk scr
  case descend => exact step_descend8 n c stk scr
  case pushRd =>
    rw [step8_eq7_enc n c .pushRd stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .pushRd, stk, scr⟩
  case pushWr =>
    rw [step8_eq7_enc n c .pushWr stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .pushWr, stk, scr⟩
  case popRd =>
    rw [step8_eq7_enc n c .popRd stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .popRd, stk, scr⟩
  case popMv =>
    rw [step8_eq7_enc n c .popMv stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .popMv, stk, scr⟩
  case back =>
    rw [step8_eq7_enc n c .back stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .back, stk, scr⟩
  case backOpen =>
    rw [step8_eq7_enc n c .backOpen stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .backOpen, stk, scr⟩
  case halt =>
    rw [step8_eq7_enc n c .halt stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .halt, stk, scr⟩
  case readParent =>
    rw [step8_eq7_enc n c .readParent stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .readParent, stk, scr⟩
  case base =>
    rw [step8_eq7_enc n c .base stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .base, stk, scr⟩
  case mergeAll =>
    rw [step8_eq7_enc n c .mergeAll stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .mergeAll, stk, scr⟩
  case mergeAny =>
    rw [step8_eq7_enc n c .mergeAny stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .mergeAny, stk, scr⟩
  case depthInc =>
    rw [step8_eq7_enc n c .depthInc stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .depthInc, stk, scr⟩
  case depthDec =>
    rw [step8_eq7_enc n c .depthDec stk scr (by decide) (by decide) (by decide)]
    exact step_eq n ⟨c, .depthDec, stk, scr⟩

/-! ## §5 唯一验收：起点 `run 1` 真的动，且给出动到哪里 -/

/-- 真机器的起始构型。 -/
def start8 : Cfg (Fin 64) Alph := ⟨realTM8.start, [], blankA, []⟩

theorem start8_is_enc : start8 = enc 0 ⟨SG.bl, .init, [], []⟩ := rfl

/-- **动到哪**：一步后 = `init → test`（状态字换、带面一个格没动）。 -/
theorem start_step : realTM8.run 1 start8 = enc 0 ⟨SG.bl, .test, [], []⟩ := by
  show realTM8.step start8 = _
  rw [start8_is_enc]
  exact step_init8 0 SG.bl [] []

/-- 一步后的四字段全貌。 -/
theorem start_step_cfg : realTM8.run 1 start8 = ⟨st7 .test .bl, [], blankA, []⟩ := by
  rw [start_step]
  rfl

/-- **验收**：`realTM8.run 1 start ≠ start`（且上定理给出动到 `st7 .test .bl`）。 -/
theorem start_moves : realTM8.run 1 start8 ≠ start8 := by
  intro h
  have hs := congrArg (fun c : Cfg (Fin 64) Alph => c.state) h
  rw [show (realTM8.run 1 start8).state = st7 .test .bl from by rw [start_step]; rfl,
      show start8.state = st7 .init .bl from rfl] at hs
  exact absurd hs (by decide)

/-! ## §6 跨相位真 δ 单步（真机器上本来就有的边，逐字引用） -/

/-- `popRd → popMv`：两相擦格第一相（写空白，进位 := 栈顶）。 -/
theorem edge8_popRd_popMv (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .popRd, stk, scr⟩)
      = enc n (stepK n ⟨c, .popRd, stk, scr⟩) := by
  rw [step8_eq7_enc n c .popRd stk scr (by decide) (by decide) (by decide)]
  exact step_popRd7 n c stk scr

/-- `popMv → back`：擦格第二相（写回进位符）。 -/
theorem edge8_popMv_back (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .popMv, stk, scr⟩)
      = enc n (stepK n ⟨c, .popMv, stk, scr⟩) := by
  rw [step8_eq7_enc n c .popMv stk scr (by decide) (by decide) (by decide)]
  exact step_popMv7 n c stk scr

/-- `mergeAll → back`（∧ 支，真 δ 直接收在 `back`）。 -/
theorem edge8_mergeAll_back (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .mergeAll, stk, scr⟩)
      = enc n (stepK n ⟨c, .mergeAll, stk, scr⟩) := by
  rw [step8_eq7_enc n c .mergeAll stk scr (by decide) (by decide) (by decide)]
  exact step_mergeAll7 n c stk scr

/-- `mergeAny → back`（∨ 支）。 -/
theorem edge8_mergeAny_back (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .mergeAny, stk, scr⟩)
      = enc n (stepK n ⟨c, .mergeAny, stk, scr⟩) := by
  rw [step8_eq7_enc n c .mergeAny stk scr (by decide) (by decide) (by decide)]
  exact step_mergeAny7 n c stk scr

/-- `base → backOpen`（真 δ：把进位压栈后转 `backOpen`）。 -/
theorem edge8_base_backOpen (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .base, stk, scr⟩)
      = enc n (stepK n ⟨c, .base, stk, scr⟩) := by
  rw [step8_eq7_enc n c .base stk scr (by decide) (by decide) (by decide)]
  exact step_base7 n c stk scr

/-- `readParent → pushRd`（真 δ：读父累加位进进位，回 `pushRd`）。 -/
theorem edge8_readParent_pushRd (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .readParent, stk, scr⟩)
      = enc n (stepK n ⟨c, .readParent, stk, scr⟩) := by
  rw [step8_eq7_enc n c .readParent stk scr (by decide) (by decide) (by decide)]
  exact step_readParent7 n c stk scr

/-- `depthInc → back`（真 δ：进位链收官）。 -/
theorem edge8_depthInc_back (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .depthInc, stk, scr⟩)
      = enc n (stepK n ⟨c, .depthInc, stk, scr⟩) := by
  rw [step8_eq7_enc n c .depthInc stk scr (by decide) (by decide) (by decide)]
  exact step_depthInc7 n c stk scr

/-- `depthDec → back`（真 δ：退位链收官）。 -/
theorem edge8_depthDec_back (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .depthDec, stk, scr⟩)
      = enc n (stepK n ⟨c, .depthDec, stk, scr⟩) := by
  rw [step8_eq7_enc n c .depthDec stk scr (by decide) (by decide) (by decide)]
  exact step_depthDec7 n c stk scr

/-- `pushRd → pushWr`（读非空白符号，进位 := 该符号）。 -/
theorem edge8_pushRd_pushWr (n : ℕ) (c : SG) (stk : List SG) (a : SG) (t : List SG) :
    realTM8.step (enc n ⟨c, .pushRd, stk, a :: t⟩) = enc n ⟨a, .pushWr, stk, t⟩ := by
  rw [step8_eq7_enc n c .pushRd stk (a :: t) (by decide) (by decide) (by decide)]
  exact step_pushRd_cons7 n c stk a t

/-- `pushWr → pushRd`（把进位压进栈，回 `pushRd`）。 -/
theorem edge8_pushWr_pushRd (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.step (enc n ⟨c, .pushWr, stk, scr⟩) = enc n ⟨c, .pushRd, c :: stk, scr⟩ := by
  rw [step8_eq7_enc n c .pushWr stk scr (by decide) (by decide) (by decide)]
  exact step_pushWr7 n c stk scr

/-- `pushRd → halt`（草稿空，收在 `halt`）。 -/
theorem edge8_pushRd_halt (n : ℕ) (c : SG) (stk : List SG) :
    realTM8.step (enc n ⟨c, .pushRd, stk, []⟩) = enc n ⟨c, .halt, stk, []⟩ := by
  rw [step8_eq7_enc n c .pushRd stk [] (by decide) (by decide) (by decide)]
  exact step_pushRd_nil7 n c stk

/-! ## §7 三条新边在 `run` 层的连走：`init → test → descend → pushRd` 三步 -/

/-- 三步连走：从 `init` 编码跑到 `pushRd` 编码，全程真 δ（`rw` 逐条，不用 `rfl` 蒙）。 -/
theorem run_three_phases (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM8.run 3 (enc n ⟨c, .init, stk, scr⟩)
      = enc n ⟨c, .pushRd, stk, scr⟩ := by
  show realTM8.step (realTM8.step (realTM8.step (enc n ⟨c, .init, stk, scr⟩)))
      = enc n ⟨c, .pushRd, stk, scr⟩
  rw [step_init8, step_test8, step_descend8]

/-- **起点三步到哪里**：`start` 三步后落在 `pushRd`，带面仍整片空。 -/
theorem start_three :
    realTM8.run 3 start8 = enc 0 ⟨SG.bl, .pushRd, [], []⟩ := by
  rw [start8_is_enc]
  exact run_three_phases 0 SG.bl [] []

/-! ## §8 状态数不变（16 × 4 = 64） -/

theorem stateCount_real8 (n : ℕ) : phaseList7.length * 4 = 64 := by
  simp [phaseList7_length]

theorem stateCount_invariant (n : ℕ) : stateCount8 n = 64 := SavitchControl.stateCount8_eq n

/-! ## §9 数值自检 -/

#eval (realTM8.run 1 start8).state
#eval (realTM8.run 1 start8).left.length
#eval (realTM8.run 1 start8).right.length
#eval (realTM8.run 3 start8).state
#eval (st7 .test .bl).val
#eval (st7 .init .bl).val
#eval (stepK9 4 ⟨SG.bl, .init, [], []⟩).ph
#eval (stepK9 4 ⟨SG.bl, .descend, [], []⟩).ph

example : (realTM8.run 1 start8).state = st7 .test .bl := by rw [start_step]; rfl
example : (realTM8.run 1 start8).state ≠ start8.state := by
  rw [start_step, start8_is_enc]
  decide
example : realTM8.run 1 start8 ≠ start8 := start_moves
example : (realTM8.run 3 start8).state = st7 .pushRd .bl := by rw [start_three]; rfl

/-! ## §10 公理自检 -/

#print axioms delta8_agree
#print axioms step8_eq7
#print axioms step8_eq7_enc
#print axioms step_init8
#print axioms step_test8
#print axioms step_descend8
#print axioms step_eq_ctrl
#print axioms start8_is_enc
#print axioms start_step
#print axioms start_step_cfg
#print axioms start_moves
#print axioms edge8_popRd_popMv
#print axioms edge8_popMv_back
#print axioms edge8_mergeAll_back
#print axioms edge8_mergeAny_back
#print axioms edge8_base_backOpen
#print axioms edge8_readParent_pushRd
#print axioms edge8_depthInc_back
#print axioms edge8_depthDec_back
#print axioms edge8_pushRd_pushWr
#print axioms edge8_pushWr_pushRd
#print axioms edge8_pushRd_halt
#print axioms run_three_phases
#print axioms start_three

end SavitchRealControl
end PvsNP
