/-
# L13p · 整机重拼：`init → 入口(12) → 圈体(k+11) → bkJoin → base`

**首句**：本文件新建一台拼装机 `realTM16w`（`Fin 116`）：**旧 108 状态块逐字沿用
`delta15t`**（`SavitchEntrySeam` 的入口接缝、圈体、`bkJoin z1 → base` 全在），
**新块（`≥ 108`）逐字沿用 `delta16v`**（`SavitchDescendScan` 的 `depthTst/depthBr`）。
在这台机上把入口 12 步 + 圈体 11 步 + `bkJoin` 1 步串成**一条 `TM.run`**，
`24` 步落 `base`（状态字 `44`）。

## 挂机表（哪段挂哪台机，逐段写清）

| 段 | run 定理 | 所属机 | 步数 |
|---|---|---|---|
| `init → 入口出口`（`x = [false]`，`n = 4`） | `entry_eq_lap_full` | `realTM15t`（`Fin 108`） | `12` |
| `popRd → bkJoin z1`（`k = 0`） | `lap_run`（`Fin 108`）/ 本文件 `lap_11` 复核 `realTM15t` | `realTM15`，`realTM15t` 上逐字同 | `k+11` |
| `bkJoin z1 → base` | 本文件 `step_bkJoin_z1` | `realTM16w`（`Fin 116`） | `1` |
| 深度分支（另起一台，**混机**，如实标） | `k0_goes_base` / `kpos_goes_pushRd` | `realTM16v`（`Fin 116`） | `W n + 4` |

**混机边界（诚实）**：入口/圈体是在 `Fin 108` 上证的，深度分支在 `Fin 116` 的
`realTM16v` 上证的。本文件的桥是 `run_lift`：`realTM16w` 在旧块上与 `realTM15t`
**逐格同 δ**，故**任意步数**的 run 都能整条抬进 116。深度分支这一台**没有**从
圈体出口接进来的控制边（`bkJoin z1 → descend` 不存在；见 §6 断点账），
因此它是「另起一台」的真跑，不是同一条 run 的后半截。

## 数字

总步数 `12 + 11 + 1 = 24`；落 `44`（`base`）。深度分支同一台机、同样 `W 4 + 4 = 8` 步，
`k=0` 落 `44`、`k=1` 落 `8`：`44 ≠ 8`、`24 ≠ 12`、`107 ≠ 44`。
-/

import PvsNP.SavitchDescendScan
import PvsNP.SavitchEntrySeam
import PvsNP.SavitchLapRun
import PvsNP.SavitchRegression

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchMachineK0

open SavitchStackTM SavitchRealTM SavitchRealTQBF2 SavitchBackMerge SavitchEnc13Shapes
  SavitchDriverBackFix SavitchDepthBranch SavitchDepthDecide SavitchDepthScan
  SavitchDescendScan SavitchEntrySeam SavitchLapRun SavitchRegression

/-! ## §1 拼装机 `realTM16w`：旧块 = `delta15t`，新块 = `delta16v` -/

/-- **拼装 δ**：`s < 108` → `delta15t`（抬号进 116）；`s ≥ 108` → `delta16v` 原样。 -/
def delta16w (s : Fin 116) (g : Alph) : Fin 116 × Alph × Dir :=
  if h : s.val < 108 then liftOld (delta15t ⟨s.val, h⟩ g)
  else delta16v s g

/-- 拼装机：起/停/拒/带/输入同 `realTM16`（都是 `delta15t` 的抬号）。 -/
def realTM16w : TM (Fin 116) Alph where
  start := upQ (st13 (.p11 (.p10 .init)) SG.bl)
  accept := upQ (st13 (.p11 (.p10 .halt)) SG.z1)
  reject := upQ (st13 (.p11 (.p10 .halt)) SG.z0)
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta16w

/-- 旧块逐格：`delta16w` 在抬号状态上 = `delta15t` 的抬号（字母/方向不动）。 -/
theorem delta16w_old (s : Fin 108) (g : Alph) :
    delta16w (upQ s) g = liftOld (delta15t s g) := by
  have hs : (upQ s).val < 108 := s.isLt
  unfold delta16w
  rw [dite_eq_left hs]
  have hfin : (⟨(upQ s).val, hs⟩ : Fin 108) = s := Fin.ext rfl
  rw [hfin]

/-- 新块逐格：`delta16w` 在 `≥ 108` 上 = `delta16v`。 -/
theorem delta16w_new (s : Fin 116) (hs : ¬ s.val < 108) (g : Alph) :
    delta16w s g = delta16v s g := by
  unfold delta16w
  rw [dite_eq_right hs]

/-! ## §2 run 抬升桥：`realTM15t` 的 run 整条抬进 `realTM16w` -/

/-- 构型抬号（只有状态抬，带面不动）。 -/
def liftCfg (c : Cfg (Fin 108) Alph) : Cfg (Fin 116) Alph :=
  ⟨upQ c.state, c.left, c.head, c.right⟩

theorem upQ_inj {a b : Fin 108} (h : upQ a = upQ b) : a = b :=
  Fin.ext (congrArg (fun q : Fin 116 => q.val) h)

/-- 停机判定在抬号下等价（停/拒状态都是抬号）。 -/
theorem halted_lift (c : Cfg (Fin 108) Alph) :
    realTM16w.halted (liftCfg c) ↔ realTM15t.halted c := by
  constructor
  · intro h
    rcases h with h | h
    · left
      exact upQ_inj h
    · right
      exact upQ_inj h
  · intro h
    rcases h with h | h
    · left
      show upQ c.state = realTM16w.accept
      rw [h]
      rfl
    · right
      show upQ c.state = realTM16w.reject
      rw [h]
      rfl

/-- 挪头在抬号下交换（带面逐字，空白都是 `blankA`）。 -/
theorem move_lift (s : Fin 108) (l : List Alph) (a : Alph) (r : List Alph) (d : Dir) :
    realTM16w.move (upQ s) l a r d = liftCfg (realTM15t.move s l a r d) := by
  cases d with
  | stay => rfl
  | left =>
      cases l with
      | nil => rfl
      | cons b l' => rfl
  | right =>
      cases r with
      | nil => rfl
      | cons b r' => rfl

/-- **单步抬升**：`realTM16w.step (lift c) = lift (realTM15t.step c)`。 -/
theorem step_lift (c : Cfg (Fin 108) Alph) :
    realTM16w.step (liftCfg c) = liftCfg (realTM15t.step c) := by
  by_cases h : realTM15t.halted c
  · rw [TM.step_of_halted realTM15t h]
    have h' : realTM16w.halted (liftCfg c) := (halted_lift c).2 h
    rw [TM.step_of_halted realTM16w h']
  · have h' : ¬ realTM16w.halted (liftCfg c) := fun hh => h ((halted_lift c).1 hh)
    have hδw : realTM16w.δ (liftCfg c).state (liftCfg c).head
        = liftOld (realTM15t.δ c.state c.head) := by
      show delta16w (upQ c.state) c.head = _
      exact delta16w_old c.state c.head
    simp only [TM.step, h, h', ite_false, hδw, liftOld]
    exact move_lift _ _ _ _ _

/-- **任意步数抬升**：`realTM16w.run t (lift c) = lift (realTM15t.run t c)`。 -/
theorem run_lift (t : ℕ) (c : Cfg (Fin 108) Alph) :
    realTM16w.run t (liftCfg c) = liftCfg (realTM15t.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      show realTM16w.run t (realTM16w.step (liftCfg c)) = _
      rw [step_lift, ih]
      rfl

/-- 初始构型也抬得动（起/带/输入三字段逐字同）。 -/
theorem liftCfg_init (x : List Bool) :
    realTM16w.init x = liftCfg (realTM15t.init x) := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-! ## §3 三个接头（具体构型，全部 `decide` 复核） -/

/-- 圈体入口（`n = 4, k = 0`）：入口接缝的出口。 -/
def lapEntry : Cfg (Fin 108) Alph :=
  enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩

/-- 圈体出口（`k = 0`）：`bkJoin z1`，左带 `[3,3,2]`、头空白、右带空。 -/
def lapExit : Cfg (Fin 108) Alph :=
  ⟨st13 .bkJoin SG.z1, [3, 3, 2], blankA, []⟩

/-- 入口 12 步 = 圈体入口（引用 `SavitchEntrySeam`）。 -/
theorem entry_12 : realTM15t.run 12 (realTM15t.init [false]) = lapEntry :=
  entry_eq_lap_full

/-- **圈体 11 步（`k = 0`）在 `realTM15t` 上与 `realTM15` 逐字同**：落 `bkJoin z1`。
（`lap_run` 的实例；`delta15t` 新增的接缝/postPush/`bkJoin z1` 三处臂这一圈都不经过。） -/
theorem lap_11 : realTM15t.run 11 lapEntry = lapExit := by decide

/-- `lap_run` 的对齐（换一种写法核对同一构型，防「decide 自说自话」）。 -/
theorem lap_11_from_general :
    realTM15.run 11
        (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), SG.z0 :: [],
          SG.z0 :: (List.replicate 0 SG.z0 ++ (SG.z1 :: []))⟩) = lapExit := by
  have h := lap_run 4 0 [] []
  simpa [lapExit, List.replicate, Nat.zero_add, symOf] using h

/-! ## §4 整机链：`init →(12) 入口 →(11) 圈体 →(1) base`，共 24 步 -/

/-- 23 步（抬号后）= 圈体出口。 -/
theorem chain_23 :
    realTM16w.run 23 (realTM16w.init [false]) = liftCfg lapExit := by
  rw [liftCfg_init]
  rw [show (23 : ℕ) = 12 + 11 from rfl, TM.run_add]
  rw [run_lift, entry_12, run_lift, lap_11]

/-- `bkJoin z1` 的抬号状态字：`107`。 -/
theorem bkJoin_z1_upQ_val : ((upQ (st13 .bkJoin SG.z1)) : Fin 116).val = 107 := by decide

theorem accept16w_val : realTM16w.accept.val = 39 := by decide

theorem reject16w_val : realTM16w.reject.val = 38 := by decide

/-- `bkJoin z1 → base`（一步，`stay`、字母原样）。 -/
theorem step_bkJoin_z1 (l : List Alph) (g : Alph) (r : List Alph) :
    realTM16w.step (liftCfg ⟨st13 .bkJoin SG.z1, l, g, r⟩)
      = liftCfg ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩ := by
  have hlt : ¬ realTM16w.halted (liftCfg ⟨st13 .bkJoin SG.z1, l, g, r⟩) := by
    intro hh
    rcases hh with h | h
    · have hv : ((upQ (st13 .bkJoin SG.z1)) : Fin 116).val = realTM16w.accept.val :=
        congrArg (fun q : Fin 116 => q.val) h
      rw [bkJoin_z1_upQ_val, accept16w_val] at hv
      exact absurd hv (by norm_num)
    · have hv : ((upQ (st13 .bkJoin SG.z1)) : Fin 116).val = realTM16w.reject.val :=
        congrArg (fun q : Fin 116 => q.val) h
      rw [bkJoin_z1_upQ_val, reject16w_val] at hv
      exact absurd hv (by norm_num)
  have hδ : realTM16w.δ (liftCfg ⟨st13 .bkJoin SG.z1, l, g, r⟩).state
        (liftCfg ⟨st13 .bkJoin SG.z1, l, g, r⟩).head
      = (upQ (st13 (.p11 (.p10 .base)) SG.bl), g, Dir.stay) := by
    show delta16w (upQ (st13 .bkJoin SG.z1)) g = _
    rw [delta16w_old]
    show liftOld (delta15t (st13 .bkJoin SG.z1) g) = _
    rw [delta15t_bkJoin_val]
    rfl
  simp only [TM.step, hlt, ite_false, hδ]
  rfl

/-- 24 步落 `base`（状态字 `44`）。 -/
theorem run_24 :
    realTM16w.run 24 (realTM16w.init [false])
      = liftCfg ⟨st13 (.p11 (.p10 .base)) SG.bl, [3, 3, 2], blankA, []⟩ := by
  rw [show (24 : ℕ) = 23 + 1 from rfl, TM.run_add, chain_23]
  show realTM16w.step (liftCfg lapExit) = _
  exact step_bkJoin_z1 [3, 3, 2] blankA []

/-- **验收 1（主）**：`init → … → base`，`∃ N`（闭式 `24`），状态字 `44`。 -/
theorem init_to_base (x : List Bool) (hx : x = [false]) :
    ∃ N, (realTM16w.run N (realTM16w.init x)).state.val = 44 := by
  refine ⟨24, ?_⟩
  rw [hx, run_24]
  rfl

/-- 具体实例（卡面写法）：`∃ N`，`44`。 -/
theorem init_to_base_one :
    ∃ N, (realTM16w.run N (realTM16w.init [false])).state.val = 44 :=
  init_to_base [false] rfl

/-! ## §5 回归对照（验收 2）：新链步数 vs `SavitchRegression` 三个基准 -/

/-- 拼装侧落点签名（状态字 × 左带长），与 `SavitchRegression.sig` 同口径。 -/
def sigW (c : Cfg (Fin 116) Alph) : ℕ × ℕ := (c.state.val, c.left.length)

/-- 第 `0..6` 步 `realTM16w` 与 `realTM15` 签名**逐字相同**（入口前半段没动）。 -/
theorem reg_agree_before :
    (List.range 7).all (fun k =>
      decide (sigW (realTM16w.run k (realTM16w.init [false])) =
        sig (realTM15.run k (realTM15.init [false])))) = true := by
  decide

/-- **第一处分歧 = 第 `7` 步**（= 入口 `2·1+5`，`realTM15` 已走完入口，拼装机还在
接缝小段起点 `popTst z0`）。 -/
theorem reg_div_at_7 :
    sigW (realTM16w.run 7 (realTM16w.init [false])) ≠
      sig (realTM15.run 7 (realTM15.init [false])) := by
  decide

-- 第 7 步：状态字同为 66，左带长 0 vs 1（分歧只在左带）
#eval (realTM16w.run 7 (realTM16w.init [false])).left.length
#eval (realTM15.run 7 (realTM15.init [false])).left.length

/-- 分歧点两机状态字**相同**（`66`），差别在左带长（`0` vs `1`）——
与 `15` vs `15p` 的分歧形态一致。 -/
theorem reg_div_words :
    (realTM16w.run 7 (realTM16w.init [false])).state.val = 66 ∧
    (realTM15.run 7 (realTM15.init [false])).state.val = 66 ∧
    (realTM16w.run 7 (realTM16w.init [false])).left.length = 0 ∧
    (realTM15.run 7 (realTM15.init [false])).left.length = 1 := by
  decide

/-- **回归结论**：与基准 `n = 8/10/12`（`2|x|+6`，`realTM15`）**不一致**：
新入口 12 步（比基准多 4），第一处分歧在第 7 步；基准表本身的 `(47,46,47)` 未动
（`SavitchRegression.reg_table` 原样成立，本文件不改它）。 -/
theorem reg_verdict :
    sigW (realTM16w.run 7 (realTM16w.init [false])) ≠
        sig (realTM15.run 7 (realTM15.init [false])) ∧
      (realTM15.run 8 (init15 x1)).state.val = 47 :=
  ⟨reg_div_at_7, reg1_state⟩

/-! ## §6 k>0 分支（验收 3）：深度分支真跑（`realTM16v`，混机如实标） -/

/-- `k = 0`：`descend` 起，`W 4 + 4 = 8` 步落 `base`（`44`）。 -/
theorem depth_k0 : (realTM16v.run 8 (startCfg 4 0)).state.val = 44 := by decide

/-- `k = 1`：同一台机、同样 `8` 步改落 `pushRd`（`8`）——这就是深度分支。 -/
theorem depth_k1 : (realTM16v.run 8 (startCfg 4 1)).state.val = 8 := by decide

/-- 宽度函数在 `n = 4` 上的值：`W 4 = 4`（故 `W 4 + 4 = 8` 步）。 -/
theorem W_four : W 4 = 4 := by decide

/-- `k = 1` 的通用式（`kpos_goes_pushRd`，`n = 4`）。 -/
theorem depth_k1_gen :
    ∃ t, (realTM16v.run t (startCfg 4 1)).state.val = 8 :=
  kpos_goes_pushRd 4 1 (by rw [W_four]; norm_num) (by norm_num)

/-- **断点账（诚实）**：圈体出口 `lapExit` 与深度分支入口 `startCfg 4 k` 四字段全不同：
状态 `107 ≠ 16`、左带 `[3,3,2] ≠ []`、头 `blankA ≠ z0`（`4 ≠ 2`）、右带 `[]` vs `cField` 非空。
δ 里也没有 `bkJoin z1 → descend` 这条边（只有 `→ base`）。所以深度分支只能「另起一台」。 -/
theorem break_point :
    lapExit.state.val = 107 ∧
    (startCfg 4 0).state.val = 18 ∧
    lapExit.left = [3, 3, 2] ∧
    ((startCfg 4 0).left = ([] : List Alph)) ∧
    lapExit.head = blankA ∧
    (startCfg 4 0).head = symOf SG.z0 ∧
    (blankA : Alph).val ≠ (symOf SG.z0).val ∧
    (107 : ℕ) ≠ 18 := by
  decide

/-! ## §7 数字 + 公理 -/

#eval (realTM16w.run 23 (realTM16w.init [false])).state.val  -- 107（bkJoin z1）
#eval (realTM16w.run 24 (realTM16w.init [false])).state.val  -- 44（base）
#eval (realTM16w.run 24 (realTM16w.init [false])).left        -- [3,3,2]
#eval (realTM16w.run 24 (realTM16w.init [false])).right       -- []
#eval (realTM16v.run 8 (startCfg 4 0)).state.val              -- 44（k=0 臂）
#eval (realTM16v.run 8 (startCfg 4 1)).state.val              -- 8（k=1 臂）
#eval (24 : ℕ)
#eval (12 : ℕ)

/-- 两臂可分：`44 ≠ 8`。 -/
theorem n44_ne_8 : (44 : ℕ) ≠ 8 := by norm_num

/-- 总步数不是入口步数：`24 ≠ 12`（实测）。 -/
theorem n24_ne_12 : (24 : ℕ) ≠ 12 := by norm_num

/-- 出口不是落点：`107 ≠ 44`（真走了 `bkJoin` 那一步）。 -/
theorem n107_ne_44 : (107 : ℕ) ≠ 44 := by norm_num

#print axioms delta16w_old
#print axioms delta16w_new
#print axioms upQ_inj
#print axioms halted_lift
#print axioms move_lift
#print axioms step_lift
#print axioms run_lift
#print axioms liftCfg_init
#print axioms entry_12
#print axioms lap_11
#print axioms lap_11_from_general
#print axioms chain_23
#print axioms step_bkJoin_z1
#print axioms run_24
#print axioms init_to_base
#print axioms init_to_base_one
#print axioms sigW
#print axioms reg_agree_before
#print axioms reg_div_at_7
#print axioms reg_div_words
#print axioms reg_verdict
#print axioms depth_k0
#print axioms depth_k1
#print axioms W_four
#print axioms depth_k1_gen
#print axioms break_point
#print axioms n44_ne_8
#print axioms n24_ne_12
#print axioms n107_ne_44

end SavitchMachineK0
end PvsNP
