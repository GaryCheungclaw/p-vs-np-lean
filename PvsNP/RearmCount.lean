import PvsNP.RearmH

/-!
# 第五段：重排机的**连程**（`q''` 次 `hw` 程 + 1 次 `hz` 程）

起点 `572add2`（`RearmH.rearmTM_run` 已绿）。本文件只**新增**，不动任何旧件。

`RearmH` 的单程定理是：

```
hz :: hw^j ++ ho^(q'+1) ++ hz :: Z  --(2j + 2q' + 9 步)-->  hz :: hw^j ++ w :: ho^(q'+1) ++ Z
```

程与程之间**只差一个 `arm`**：`rearmTM` 停在自己的 `halt`（不动的停态），下一程要从
`RS.arm` 起跑。所以「连跑」= 每程之后把状态字段复位成 `arm`（带子、读头逐字不动，
`armReset` —— 驱动的记账，不是带子步）。本文件把这套连跑写成定理：

* `rearmTape j q' c`：程间带形的闭式 `hz :: hw^j ++ ho^(q'+1) ++ hz^(c+1)`。
* `rearm_pass_hw`：一程 `hw`（`j ↦ j+1`、深区 `c ↦ c-1`），`2j + 2q' + 9` 步。
* `chainCfg` + `chainCfg_spec`：**归纳 `k`** 的连程（`k ≤ c`），带形逐字给出。
* `rearmMany_run`：`q''` 次 `hw` 程（每程 `armReset` 复位）**再**一次 `hz` 程 —— 出口
  `hz :: hw^q'' ++ hz :: ho^(q'+1) ++ hz^(c-q'')`，即 `stateIn` 形态（逐字）。
* `rearmMany_stateOut`：`RoundDrv.stateOut n q q'` ⇒ `RoundDrv.stateIn (n+q-q'') q' q''`
  —— `RoundDrv.rearm_gap` 那条缺口在这条路上被补上了。
* `chainSteps` / `chainSteps_le` / `rearmMany_total_le`：步数账 `Σ(2*(j+i)+2q'+9)` 与粗界
  `(q''+1) * (2*(j+q'')+2q'+9)`。

## ② 从参数区读 `q''`

`rearmFromParam_run` 把上面那条连程挂到**真几何**上：右带是
`cells ++ hm :: pRegion W g' q'' d ++ hz :: rest`（`UniformStep.pRegion`，段里的
`hw^q''` 块就是程数），定理说明连程跑完这个块**逐字不动**、而左带进了 `stateIn`。
读数机的骨架是 `markTM`（把 `hw` 块原地标成 `hj`、长度不变）：`markTM_run_two` 是
`decide` 真跑的固定实例；整环的配方写在最后一节注释里。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace RearmCount

open PvsNP.HeadTM3
open PvsNP.RoundDrv

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 1. 程间带形 -/

/-- 连程的带形：`hz :: hw^j ++ ho^(q'+1) ++ hz^(c+1)`（最近优先）。
`j` 是本回合已经补进去的 `hw` 数，`c` 是深区还剩的 `hz` 余量。 -/
def rearmTape (j q' c : ℕ) : List ΓH :=
  hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ List.replicate (c+1) hz)

/-- 带形拆成「`c` 格深区」+ 一格守门 `hz`（= 单程定理要的入口形）。 -/
theorem rearmTape_eq (j q' c : ℕ) :
    rearmTape j q' c
      = hz :: (List.replicate j hw ++ List.replicate (q'+1) ho
          ++ hz :: List.replicate c hz) := by
  simp [rearmTape, List.replicate_succ, List.append_assoc]

/-- `RoundDrv.stateOut` 正是 `j = 0`、深区 `c = n + q` 的带形。 -/
theorem stateOut_eq_rearmTape (n q q' : ℕ) :
    stateOut n q q' = rearmTape 0 q' (n + q) := by
  rw [stateOut_nf]
  simp [rearmTape]

/-! ## 2. 一程（`hw`）：`j ↦ j+1`、`c ↦ c-1` -/

/-- 阶梯引理：一整块 `hw` 与紧接的一个 `hw` 可以交换到队首（都是 `hw`）。 -/
theorem replicate_cons_swap (j : ℕ) (Y : List ΓH) :
    List.replicate j hw ++ hw :: Y = hw :: (List.replicate j hw ++ Y) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

/-- **一程 `hw`**：`rearmTape j q' c` ⇒ `rearmTape (j+1) q' (c-1)`，`2j + 2q' + 9` 步，
出口在自己的 `halt` 上（下一程前由 `armReset` 复位）。 -/
theorem rearm_pass_hw (j q' c : ℕ) (hc : 1 ≤ c) (W : List ΓH) :
    (PvsNP.RearmH.rearmTM hw).run (2*j + 2*q' + 9)
        ⟨PvsNP.RearmH.RS.arm, rearmTape j q' c, hs, W⟩
      = ⟨PvsNP.RearmH.RS.halt, rearmTape (j+1) q' (c-1), hs, W⟩ := by
  rw [rearmTape_eq j q' c]
  have h := PvsNP.RearmH.rearmTM_run hw (Or.inl rfl) j q' (List.replicate c hz) W
  rw [h]
  have hleft :
      hz :: (List.replicate j hw ++ hw :: List.replicate (q'+1) ho ++ List.replicate c hz)
        = rearmTape (j+1) q' (c-1) := by
    rw [rearmTape, show c - 1 + 1 = c from by omega, List.replicate_succ]
    simp only [List.append_assoc, List.cons_append]
    rw [replicate_cons_swap, List.replicate_succ]
    simp only [List.cons_append]
  rw [hleft]

/-! ## 3. 相位复位与连程 -/

/-- **相位复位**：只把状态字段改成 `arm`，带子、读头逐字不动（驱动的记账）。 -/
def armReset (c : Cfg PvsNP.RearmH.RS ΓH) : Cfg PvsNP.RearmH.RS ΓH :=
  ⟨PvsNP.RearmH.RS.arm, c.left, c.head, c.right⟩

theorem armReset_tape (c : Cfg PvsNP.RearmH.RS ΓH) :
    (armReset c).left = c.left ∧ (armReset c).head = c.head
      ∧ (armReset c).right = c.right := ⟨rfl, rfl, rfl⟩

/-- 连程的复合：`chainCfg k` = 跑了前 `k` 程（`hw`）、每程之间已复位。 -/
def chainCfg (j q' c : ℕ) (W : List ΓH) : ℕ → Cfg PvsNP.RearmH.RS ΓH
  | 0 => ⟨PvsNP.RearmH.RS.arm, rearmTape j q' c, hs, W⟩
  | (k+1) => armReset ((PvsNP.RearmH.rearmTM hw).run (2*(j+k) + 2*q' + 9)
      (chainCfg j q' c W k))

/-- **连程的带形（归纳 `k`）**：跑完 `k ≤ c` 程后，带子是 `rearmTape (j+k) q' (c-k)`，
状态已复位成 `arm`。 -/
theorem chainCfg_spec (j q' c : ℕ) (W : List ΓH) :
    ∀ k, k ≤ c →
      chainCfg j q' c W k = ⟨PvsNP.RearmH.RS.arm, rearmTape (j+k) q' (c-k), hs, W⟩ := by
  intro k
  induction k with
  | zero => intro _; simp [chainCfg]
  | succ k ih =>
    intro hk
    have h1 : k ≤ c := by omega
    have h2 : 1 ≤ c - k := by omega
    rw [chainCfg, ih h1, rearm_pass_hw (j+k) q' (c-k) h2 W]
    show armReset ⟨PvsNP.RearmH.RS.halt, rearmTape (j+k+1) q' (c-k-1), hs, W⟩
      = ⟨PvsNP.RearmH.RS.arm, rearmTape (j+k+1) q' (c-(k+1)), hs, W⟩
    rw [show c - k - 1 = c - (k+1) from by omega]
    rfl

/-! ## 4. 连程主定理：`q''` 次 `hw` 程 + 1 次 `hz` 程 -/

/-- **连程**：`q''` 次 `hw` 程（`chainCfg q''`，程间复位）后接一次 `hz` 程。
出口 `hz :: hw^q'' ++ hz :: ho^(q'+1) ++ hz^(c-q'')`；右带 `W` 全程逐字不动。 -/
theorem rearmMany_run (j q'' q' c : ℕ) (hc : q'' ≤ c) (W : List ΓH) :
    (PvsNP.RearmH.rearmTM hz).run (2*(j+q'') + 2*q' + 9) (chainCfg j q' c W q'')
      = ⟨PvsNP.RearmH.RS.halt,
          hz :: (List.replicate (j+q'') hw ++ hz :: List.replicate (q'+1) ho
            ++ List.replicate (c - q'') hz), hs, W⟩ := by
  rw [chainCfg_spec j q' c W q'' hc, rearmTape_eq (j+q'') q' (c-q'')]
  exact PvsNP.RearmH.rearmTM_run hz (Or.inr rfl) (j+q'') q' (List.replicate (c-q'') hz) W

/-- **补缺口的正命题**：`stateOut n q q'` 经 `q''` 次 `hw` 程 + 一次 `hz` 程，
逐字变成 `stateIn (n+q-q'') q' q''` —— 也就是 `RoundDrv.rearm_gap` 那条
「出口不能当入口」的缺口，被这台机器补上了。 -/
theorem rearmMany_stateOut (n q q' q'' : ℕ) (_hq'' : 1 ≤ q'') (hc : q'' ≤ n + q)
    (W : List ΓH) :
    (PvsNP.RearmH.rearmTM hz).run (2*q'' + 2*q' + 9) (chainCfg 0 q' (n+q) W q'')
      = ⟨PvsNP.RearmH.RS.halt, stateIn (n+q-q'') q' q'', hs, W⟩ := by
  have h := rearmMany_run 0 q'' q' (n+q) hc W
  rw [show 2*(0+q'') + 2*q' + 9 = 2*q'' + 2*q' + 9 from by omega] at h
  rw [h, stateIn_nf]
  simp [List.append_assoc]

/-- 小例（`q'' = 1`）：`stateOut 1 0 0` 经两程（1 次 `hw` + 1 次 `hz`，`2+9 = 11` 步）
逐字变 `stateIn 0 0 1` —— `RearmH.demo_full` 那条 `decide` 实例的一般形式。 -/
theorem rearm_gap_filled_one :
    (PvsNP.RearmH.rearmTM hz).run 11 (chainCfg 0 0 1 [] 1)
      = ⟨PvsNP.RearmH.RS.halt, stateIn 0 0 1, hs, []⟩ :=
  rearmMany_stateOut 1 0 0 1 (by omega) (by omega) []

/-- 小例（`q'' = 2`）：`stateOut 2 0 0` ⇒ `stateIn 0 0 2`（2 次 `hw` 程 + 1 次 `hz` 程，13 步）。 -/
theorem rearm_gap_filled_two :
    (PvsNP.RearmH.rearmTM hz).run 13 (chainCfg 0 0 2 [] 2)
      = ⟨PvsNP.RearmH.RS.halt, stateIn 0 0 2, hs, []⟩ :=
  rearmMany_stateOut 2 0 0 2 (by omega) (by omega) []

/-! ## 5. 步数账 -/

/-- 前 `k` 程的步数和（`Σ_{i<k} (2*(j+i) + 2q' + 9)`）。 -/
def chainSteps (j q' : ℕ) : ℕ → ℕ
  | 0 => 0
  | (k+1) => chainSteps j q' k + (2*(j+k) + 2*q' + 9)

/-- 粗界：`Σ ≤ k * (2*(j+k) + 2q' + 9)`（每程的步数随 `i` 单调涨）。 -/
theorem chainSteps_le (j q' : ℕ) :
    ∀ k, chainSteps j q' k ≤ k * (2*(j+k) + 2*q' + 9) := by
  intro k
  induction k with
  | zero => simp [chainSteps]
  | succ k ih =>
    have hA : 2*(j+k) + 2*q' + 9 ≤ 2*(j+(k+1)) + 2*q' + 9 := by omega
    calc chainSteps j q' (k+1)
        = chainSteps j q' k + (2*(j+k) + 2*q' + 9) := rfl
      _ ≤ k * (2*(j+k) + 2*q' + 9) + (2*(j+k) + 2*q' + 9) := Nat.add_le_add_right ih _
      _ = (k+1) * (2*(j+k) + 2*q' + 9) := by ring
      _ ≤ (k+1) * (2*(j+(k+1)) + 2*q' + 9) := Nat.mul_le_mul_left _ hA

/-- 整段（`q''` 次 `hw` 程 + 末程）的步数粗界：`(q''+1) * (2*(j+q'') + 2q' + 9)`。 -/
theorem rearmMany_total_le (j q'' q' : ℕ) :
    chainSteps j q' q'' + (2*(j+q'') + 2*q' + 9)
      ≤ (q''+1) * (2*(j+q'') + 2*q' + 9) := by
  have h := chainSteps_le j q' q''
  calc chainSteps j q' q'' + (2*(j+q'') + 2*q' + 9)
      ≤ q'' * (2*(j+q'') + 2*q' + 9) + (2*(j+q'') + 2*q' + 9) :=
        Nat.add_le_add_right h _
    _ = (q''+1) * (2*(j+q'') + 2*q' + 9) := by ring

/-! ## 6. ② 从参数区读 `q''` -/

/-- **读数机的骨架**：把一个 `hw` 块**原地**标成 `hj`（长度不变 ⇒ 可复原），
走到块尾（第一个非 `hw`）停。真环的配方见文末。 -/
inductive MS
  | go
  | done
  deriving DecidableEq, Repr

def mδ : MS → ΓH → MS × ΓH × Dir
  | .go, g => if g = hw then (.go, PvsNP.HeadTM3.hj, Dir.right) else (.done, g, Dir.stay)
  | .done, g => (.done, g, Dir.stay)

def markTM : TM MS ΓH where
  start := MS.go
  accept := MS.done
  reject := MS.done
  blank := hz
  inp := inpB
  δ := mδ

/-- 固定实例（`q'' = 2` 的块，2 步）：`hw hw ho` ⇒ `hj hj ho`，读头停在块尾的 `ho` 上，
右带只剩 `[hz]`。块长 = 左带上 `hj` 的格数（2），也就读出了 `q'' = 2`。 -/
theorem markTM_run_two :
    markTM.run 3 ⟨MS.go, [], hw, [hw, ho, hz]⟩
      = ⟨MS.done, [PvsNP.HeadTM3.hj, PvsNP.HeadTM3.hj], ho, [hz]⟩ := by
  decide

/-- `q'' = 1` 的退化实例（2 步，块只有一格）。 -/
theorem markTM_run_one :
    markTM.run 2 ⟨MS.go, [], hw, [ho, hz]⟩ = ⟨MS.done, [PvsNP.HeadTM3.hj], ho, [hz]⟩ := by
  decide

/-- 块长就是读数：`hj^q''` 的格数（连程要用它驱动 `q''` 程）。 -/
theorem block_length (q'' : ℕ) :
    (List.replicate q'' PvsNP.HeadTM3.hj).length = q'' := List.length_replicate

/-- **连程挂到真几何上**：右带是 `cells ++ hm :: pRegion W g' q'' d ++ hz :: rest`
（参数区里那段 `hw^q''` 就是程数），左带 `stateOut n q q'`；跑完 `q''` 次 `hw` 程
+ 一次 `hz` 程，左带逐字成为 `stateIn (n+q-q'') q' q''`，而**右带（模拟区 + 参数区）
逐字不动** —— 参数区没被吃掉，下一次读数照样能读。 -/
theorem rearmFromParam_run (W g' q'' q' n q : ℕ) (d : Dir) (cells rest : List ΓH)
    (hq'' : 1 ≤ q'') (hc : q'' ≤ n + q) :    (PvsNP.RearmH.rearmTM hz).run (2*q'' + 2*q' + 9)
        (chainCfg 0 q' (n+q)
          (cells ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' d ++ hz :: rest)) q'')
      = ⟨PvsNP.RearmH.RS.halt, stateIn (n+q-q'') q' q'', hs,
          cells ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' d ++ hz :: rest)⟩ :=
  rearmMany_stateOut n q q' q'' hq'' hc _

/-! ## 7. 未覆盖（下一棒的活）

* **真计数环**：`markTM` 只做「标块」，`rearmFromParam_run` 里的 `q''` 还是参数。
  接起来的配方：参数区尾段 `hw^q''` 先由 `markTM` 标成 `hj^q''`（`q''` 步，块长不变），
  然后主控相位每跑一程就左行回块、把一个 `hj` 写回 `hw`（`1` 程 1 格，块清空 = 环终止）；
  环的终止条件就是「块里还有 `hj`」，不必另存计数器（`CntRefill3H` 那一族是同一手法）。
  全机状态数 ≈ `RearmH.RS` 的 8 相 + 3 个扫块相，账 = `Σ` 上面这条 + `2q''` 的扫块步。
* **一整圈**：`patchSymFrom → setStateFrom → resetTM → rearmTM^(q'')` 的接续；
  四段的接缝（读头都在 `hs`、左带同名 `stateIn`/`stateOut`）已在 `RoundDrv` 对齐，
  剩下的就是 `TM.run_add` 串四段（`RoundDrv.roundDriver_run` + 本文 `rearmMany_run`）。
-/

end RearmCount
end PvsNP
