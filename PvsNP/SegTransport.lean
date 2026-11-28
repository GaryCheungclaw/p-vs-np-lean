import PvsNP.RoundDrv
import PvsNP.BudgetLoopH3
import PvsNP.ApplyTMWalk

/-!
# P30 B（第十棒）：跨口径搬段机 `SegTransport`

侦察见 `NOTES_P30_BUDGET.md` §1 第二行（「圈间交接」缺口）：

* 预算钟 `blh3` 的**状态段在右带**：读头停在分隔符 `ho` 上，右边是 `ho^q ++ hz :: t`
  （`ho^q` 是「还剩 q 格预算」的一元计数，`hz` 是它自己的近端分隔符）；
* `roundFull` / `InterpRound` 的**状态段在左带**：`stateIn n q q'` 的最靠读头的一格就是
  `hz`（`stateIn_nf : stateIn n q q' = hz :: …`），读头停在 `hz` 左边一格之上。

两台机之间没有搬段机 —— 本文件补这一台，并且**只做搬段**（整圈读数环由 A 线在
`RearmLoopFull.lean` 做，本文件不碰）。

## 搬段是什么（本文件的判据）

单带机不能「推」左带：左带内容只能由**读头自己走出来的格子**组成。所以「搬段」在物理上
就是**读头跨过一整段**，走过的格子按原序（列表序）落到另一侧 —— 带子的**字**
（`left.reverse ++ head :: right`）一格都不变，变的只是读头位置。两台机因此是**精确互逆**的：

```
toLeftTM :  ⟨L,  ho,  ho^q ++ hz :: t⟩  --(q+2 步)-->  ⟨ho^(q+1) ++ L,  hz,  t⟩
toRightTM:  ⟨ho^(q+1) ++ L,  hz,  t⟩    --(q+2 步)-->  ⟨L,  ho,  ho^q ++ hz :: t⟩
```

* 右 → 左（`toLeftTM`）：`ho^q` 块被搬到左带、读头共吃掉 `q+1` 个 `ho`（`ho^q` 加读头格
  本身那个 `ho`），读书头落在 `hz` 上 —— 这正是 `stateIn` 近端那一格；
* 左 → 右（`toRightTM`）：读头从 `hz` 往左走过 `q+1` 个 `ho`，把它们原序退回右带，落点
  正是原来的 `ho` 分隔符 —— 右带恢复成 `ho^q ++ hz :: t`，`blh3` 可以接着开下一回合。

两台机都**只动读头、不改任何符号**（`hz`/`ho` 原样写回），所以「逐字」是**字级恒等**；
`toLeftTM` 用现成的 `walkHit`（右行撞 `hz`），`toRightTM` 用现成的 `writeL`（数着步数左行，
`q+1` 由状态族 `c ↦ (0,c)` 记账），出口各**一步 `decide`** 落到接受态。

零 sorry、零 admit；不改任何已绿件。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace PvsNP
namespace SegTransport

open PvsNP.HeadTM3 (ΓH hz ho hx hw hs inpB)
open PvsNP.ApplyTM

/-! ## 0. 字母表小事实（本文件独立带一份，不依赖他文件的私有引理） -/

theorem hz_ne_ho_st : hz ≠ ho := by decide
theorem ho_ne_hz_st : ho ≠ hz := hz_ne_ho_st.symm

/-- 一元块 `ho^q` 里没有 `hz`（搬段机的撞墙前提）。 -/
theorem hz_not_mem_repl_ho (q : ℕ) : hz ∉ List.replicate q ho := by
  intro h
  exact hz_ne_ho_st (List.eq_of_mem_replicate h)

/-! ## 1. 右带 → 左带：`toLeftTM`（走 `ho` 块，停在 `hz` 上） -/

/-- 状态：`(0,c)`（`c` 只在 `toRightTM` 里用；本机恒 `c = 0`）、`(1,0)` 接受、`(2,0)` 拒绝。
两机共用同一状态类型，方便把搬段环写成一台机。 -/
abbrev Q3 : Type := Fin 3 × ℕ

/-- 搬段机（右带 → 左带）：读 `ho` 就往右走，读到 `hz` 就**原地停**（接受）。
其余符号（不该出现）⇒ 拒绝。 -/
def toLeftTM : TM Q3 ΓH where
  start := (0, 0)
  accept := (1, 0)
  reject := (2, 0)
  blank := hz
  inp := inpB
  δ := fun s g =>
    match s.1 with
    | 0 => if g = hz then ((1, 0), hz, Dir.stay) else ((0, 0), g, Dir.right)
    | _ => (s, g, Dir.stay)

theorem toLeft_start : toLeftTM.start = ((0, 0) : Q3) := rfl
theorem toLeft_accept : toLeftTM.accept = ((1, 0) : Q3) := rfl
theorem toLeft_reject : toLeftTM.reject = ((2, 0) : Q3) := rfl
theorem toLeft_blank : toLeftTM.blank = hz := rfl

/-- 走 `ho` 的转移（任意 `c` 分量都归零，右行原样写回）。 -/
theorem toLeft_δ_walk (c : ℕ) (g : ΓH) (h : g ≠ hz) :
    toLeftTM.δ (0, c) g = ((0, 0), g, Dir.right) := by
  simp [toLeftTM, h]

/-- 撞 `hz` 的转移：一步、原地、接受。 -/
theorem toLeft_δ_hit (c : ℕ) :
    toLeftTM.δ (0, c) hz = ((1, 0), hz, Dir.stay) := by
  simp [toLeftTM]

theorem q3_ne_acc (c : ℕ) : ((0, c) : Q3) ≠ (1, 0) := by
  intro h
  have h' : (0 : Fin 3) = 1 := congrArg Prod.fst h
  exact absurd h' (by decide)

theorem q3_ne_rej (c : ℕ) : ((0, c) : Q3) ≠ (2, 0) := by
  intro h
  have h' : (0 : Fin 3) = 2 := congrArg Prod.fst h
  exact absurd h' (by decide)

theorem toLeft_not_halted (c : ℕ) (L : List ΓH) (g : ΓH) (r : List ΓH) :
    ¬ toLeftTM.halted ⟨(0, c), L, g, r⟩ := by
  intro h
  rcases h with h | h
  · exact q3_ne_acc c h
  · exact q3_ne_rej c h

/-- **主规格（右带 → 左带）**：`q+2` 步，`ho^q` 搬到左带、多带一个读头格 `ho`，
读头落在 `hz` 上，右带只剩模拟区 `t`，其余逐字。 -/
theorem toLeft_run (q : ℕ) (L t : List ΓH) :
    toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨(1, 0), List.replicate (q + 1) ho ++ L, hz, t⟩ := by
  have h := walkHit toLeftTM hz (0, 0) (1, 0) hz Dir.stay
    (by simp [toLeftTM]) (by simp [toLeftTM])
    (fun g hg => toLeft_δ_walk 0 g hg) (toLeft_δ_hit 0)
    (List.replicate q ho) (hz_not_mem_repl_ho q) ho ho_ne_hz_st L t
  simpa [List.length_replicate, List.reverse_replicate, List.replicate_succ',
    List.append_assoc, mvStay] using h

/-- 逐字三条（左带 / 读头 / 右带）。 -/
theorem toLeft_drain (q : ℕ) (L t : List ΓH) :
    (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).left
        = List.replicate (q + 1) ho ++ L
      ∧ (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).head = hz
      ∧ (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).right = t := by
  rw [toLeft_run]
  exact ⟨rfl, rfl, rfl⟩

/-- 出口就在接受态：一步 `decide` 已经判完（无第三个出口）。 -/
theorem toLeft_halts (q : ℕ) (L t : List ΓH) :
    toLeftTM.halted (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩) := by
  rw [toLeft_run]; exact Or.inl rfl

/-- 空间账（格数不变，逐字搬运的副产品）。 -/
theorem toLeft_cells (q : ℕ) (L t : List ΓH) :
    (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).left.length
        + 1
        + (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).right.length
      = L.length + 1 + (List.replicate q ho ++ hz :: t).length := by
  rw [toLeft_run]
  simp [List.length_append, List.length_replicate]
  omega

/-! ## 2. 左带 → 右带：`toRightTM`（数着 `q+1` 步左行，停在 `ho` 上） -/

/-- 搬段机（左带 → 右带）：状态族 `(0,c)`，`c` 是「还剩几步左行」；
`(0,q+1)` 起步，走 `q+1` 步到 `(0,0)`，最后一步 `decide`：读到 `ho` ⇒ 接受、其余 ⇒ 拒绝。 -/
def toRightTM : TM Q3 ΓH where
  start := (0, 0)
  accept := (1, 0)
  reject := (2, 0)
  blank := hz
  inp := inpB
  δ := fun s g =>
    match s.1 with
    | 0 =>
      match s.2 with
      | 0 => if g = ho then ((1, 0), ho, Dir.stay) else ((2, 0), g, Dir.stay)
      | k + 1 => ((0, k), g, Dir.left)
    | _ => (s, g, Dir.stay)

theorem toRight_start : toRightTM.start = ((0, 0) : Q3) := rfl
theorem toRight_accept : toRightTM.accept = ((1, 0) : Q3) := rfl
theorem toRight_reject : toRightTM.reject = ((2, 0) : Q3) := rfl

/-- 计数步：`(0, k+1)` 读任意符号 ⇒ 左行、原样写回。 -/
theorem toRight_δ_left (k : ℕ) (g : ΓH) :
    toRightTM.δ (0, k + 1) g = ((0, k), g, Dir.left) := by
  simp [toRightTM]

/-- 收尾一步：`(0,0)` 读 `ho` ⇒ 接受、原地。 -/
theorem toRight_δ_hit :
    toRightTM.δ (0, 0) ho = ((1, 0), ho, Dir.stay) := by
  simp [toRightTM]

theorem toRight_δ_miss (g : ΓH) (h : g ≠ ho) :
    toRightTM.δ (0, 0) g = ((2, 0), g, Dir.stay) := by
  simp [toRightTM, h]

/-- **主规格（左带 → 右带）**：`q+2` 步。前 `q+1` 步把 `ho^(q+1)` 原序退回右带，
读头落到原来的 `ho` 分隔符上；最后一步 `decide` 接受。全程只动读头。 -/
theorem toRight_run (q : ℕ) (L t : List ΓH) :
    toRightTM.run (q + 2) ⟨(0, q + 1), List.replicate (q + 1) ho ++ L, hz, t⟩
      = ⟨(1, 0), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  have hwalk := writeL toRightTM (fun c => (0, c))
    (fun c _ => q3_ne_acc c) (fun c _ => q3_ne_rej c)
    (fun c g hc => by
      cases c with
      | zero => omega
      | succ k => exact toRight_δ_left k g)
    (q + 1) (Nat.le_add_left 1 q) (List.replicate q ho) (by simp)
    ho L t hz
  -- hwalk : run (q+1) ⟨(0,q+1), ho^q ++ ho :: L, hz, t⟩ = ⟨(0,0), L, ho, ho^q ++ hz :: t⟩
  have hL : List.replicate (q + 1) ho ++ L = List.replicate q ho ++ ho :: L := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hL, show q + 2 = (q + 1) + 1 from rfl,
    TM.run_add (M := toRightTM) (q + 1) 1, hwalk, List.reverse_replicate]
  exact stepOf toRightTM (0, 0) (1, 0) ho ho Dir.stay (q3_ne_acc 0) (q3_ne_rej 0)
    toRight_δ_hit L (List.replicate q ho ++ hz :: t)

/-- 逐字三条。 -/
theorem toRight_drain (q : ℕ) (L t : List ΓH) :
    (toRightTM.run (q + 2) ⟨(0, q + 1), List.replicate (q + 1) ho ++ L, hz, t⟩).left = L
      ∧ (toRightTM.run (q + 2) ⟨(0, q + 1), List.replicate (q + 1) ho ++ L, hz, t⟩).head = ho
      ∧ (toRightTM.run (q + 2) ⟨(0, q + 1), List.replicate (q + 1) ho ++ L, hz, t⟩).right
          = List.replicate q ho ++ hz :: t := by
  rw [toRight_run]
  exact ⟨rfl, rfl, rfl⟩

/-- 出口就是接受态。 -/
theorem toRight_halts (q : ℕ) (L t : List ΓH) :
    toRightTM.halted
      (toRightTM.run (q + 2) ⟨(0, q + 1), List.replicate (q + 1) ho ++ L, hz, t⟩) := by
  rw [toRight_run]; exact Or.inl rfl

/-! ## 3. 两台相接 = 回原状（带子逐字） -/

/-- 相位桥：`toLeftTM` 停在 `(1,0)`，接 `toRightTM` 前只改状态字段（`RoundDrv.resetTM` 同款）。 -/
def rearmR (c : Cfg Q3 ΓH) : Cfg Q3 ΓH := ⟨(0, 0), c.left, c.head, c.right⟩

theorem rearmR_tape (c : Cfg Q3 ΓH) :
    (rearmR c).left = c.left ∧ (rearmR c).head = c.head ∧ (rearmR c).right = c.right :=
  ⟨rfl, rfl, rfl⟩

/-- **搬段环**：右带形 →（`toLeftTM`）→ 左带形 → 桥 →（`toRightTM`）→ 回到右带形，
**三条逐字原样**（`left` / `head` / `right` 全等）。总步数 `2q + 4`（外加桥不动带子）。 -/
theorem segTransport_roundtrip (q : ℕ) (L t : List ΓH) :
    let mid := toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩
    toRightTM.run (q + 2) ⟨(0, q + 1), mid.left, mid.head, mid.right⟩
      = ⟨(1, 0), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  intro mid
  have hmid : mid = ⟨(1, 0), List.replicate (q + 1) ho ++ L, hz, t⟩ := toLeft_run q L t
  rw [hmid, toRight_run]

/-- 带子逐字（把 `segTransport_roundtrip` 的三条投影出来，用起来更顺手）。 -/
theorem segTransport_roundtrip_tape (q : ℕ) (L t : List ΓH) :
    (toRightTM.run (q + 2) ⟨(0, q + 1),
        (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).left,
        (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).head,
        (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).right⟩).left = L
      ∧ (toRightTM.run (q + 2) ⟨(0, q + 1),
        (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).left,
        (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).head,
        (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).right⟩).head = ho
      ∧ (toRightTM.run (q + 2) ⟨(0, q + 1),
        (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).left,
        (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).head,
        (toLeftTM.run (q + 2) ⟨(0, 0), L, ho, List.replicate q ho ++ hz :: t⟩).right⟩).right
          = List.replicate q ho ++ hz :: t := by
  rw [segTransport_roundtrip]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 4. 怎么嵌进 `blh3` 的继续回合 -/

/-- `blh3` 继续回合的接口：入口带是 `hz^c ++ hw^n ++ ho :: L0 | ho | ho^q hz t`（见
`BudgetLoopH3` 文件头几何）；搬段机只吃**分隔符右边**那截 `ho^q ++ hz :: t`，
左带 `L := hz^c ++ hw^n ++ ho :: L0` 一格不动 —— 于是「预算钟的出口」直接变成
「左带机的入口（读头停在 `hz`）」。 -/
theorem toLeft_blh3_entry (q c n : ℕ) (_vs : List ΓH) (L0 t : List ΓH) :
    toLeftTM.run (q + 2) ⟨(0, 0), List.replicate c hz ++ List.replicate n hw ++ ho :: L0,
        ho, List.replicate q ho ++ hz :: t⟩
      = ⟨(1, 0), List.replicate (q + 1) ho
          ++ (List.replicate c hz ++ List.replicate n hw ++ ho :: L0), hz, t⟩ :=
  toLeft_run q _ t

/-- 反过来：一回合读完后，`toRightTM` 把状态段原样推回右带，`blh3` 能接着数下一格 ——
再次强调**带子逐字**（`L0`、预算块 `hz^c hw^n`、分隔符 `ho`、`ho^q hz t` 全部复原）。 -/
theorem toRight_blh3_exit (q c n : ℕ) (L0 t : List ΓH) :
    toRightTM.run (q + 2) ⟨(0, q + 1),
        List.replicate (q + 1) ho
          ++ (List.replicate c hz ++ List.replicate n hw ++ ho :: L0), hz, t⟩
      = ⟨(1, 0), List.replicate c hz ++ List.replicate n hw ++ ho :: L0,
          ho, List.replicate q ho ++ hz :: t⟩ :=
  toRight_run q _ t

/-! ## 5. 判据实例（`decide`）+ 公理审计 -/

/-- 转移表两条在 `decide` 意义上是对的（状态/符号都在有限类型上）。 -/
example : toLeftTM.δ (0, 0) ho = ((0, 0), ho, Dir.right) := by decide
example : toLeftTM.δ (0, 0) hz = ((1, 0), hz, Dir.stay) := by decide
example : toRightTM.δ (0, 3) ho = ((0, 2), ho, Dir.left) := by decide
example : toRightTM.δ (0, 0) ho = ((1, 0), ho, Dir.stay) := by decide

/-- 小实例：`q = 3` 的搬段环，跑完三条逐字（`decide` 可验的有限算例的等式形式）。 -/
example : toLeftTM.run 5 ⟨(0, 0), [hs], ho, [ho, ho, ho, hz, hs]⟩
    = ⟨(1, 0), [ho, ho, ho, ho, hs], hz, [hs]⟩ := by decide
example : toRightTM.run 5 ⟨(0, 4), [ho, ho, ho, ho, hs], hz, [hs]⟩
    = ⟨(1, 0), [hs], ho, [ho, ho, ho, hz, hs]⟩ := by decide

#print axioms toLeft_run
#print axioms toRight_run
#print axioms segTransport_roundtrip
#print axioms toLeft_blh3_entry
#print axioms toRight_blh3_exit

end SegTransport
end PvsNP
