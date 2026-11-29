import PvsNP.UniversalFinS5

/-!
# L38 · 第 5b 段：让搬运原语**可重复**（`copySpanTM` 的 `p` 趟叠加闭式 + 布局级一步）

第 5 段（`PvsNP/UniversalFinS5.lean`）交的 `fivePasses` 是
`((copyFreeStep w)^[passSteps w d])^[5] c₀`——它**绕过停机判据**，所以「五趟叠加」这件事
并没有被证明；真实运行 `copySpanTM w` 时，`copySpan_run` 收尾头格是 `none`，
第二步就 `copyD_zero_none → ⟨1⟩` 进接受态，第 2..5 趟一步不走（§3 把这条写成了引理）。

本段（不改任何已存在 `.lean`）交：

## §1 `repeat_p`：`p` 趟叠加的闭式（**本段核心 ①**）

**判定（路 A，理由见 NOTES §1–§2）**：缺口不在机器而在**布局不变式**。
`copySpanTM d` 的一回合（`copySpan_round`）收尾本来就回到状态 `0`、头格落到**下一格**
——「归位」是免费的；真正的前提是**下一格不能是空白**。于是：

* 源区取 `p·w` 格**连续全 `some`**（`p` 个字段，字段间没有空白）；
* 其后 `d` 格空白 = 字段 k 的「间隙 + 目标区」（`d - p·w` 间隙 + `p·w` 目标区）。

这时 `p` 趟 = 把 `p·w` 格整段搬到「头格右侧 `d` 格」开外，闭式由 `copySpan_run` 一次给出：
`run (p·roundSteps) ⟨0, l, some b, src.tail ++ replicate d none ++ after⟩`
`= ⟨0, src.reverse ++ l, none, replicate (d-|src|-1) none ++ src ++ after⟩`。

## §2 五趟（`p = 5`）：`fivePasses` 的修正版

`simStepSteps w d = 5·roundSteps w d + 1`（与 S4 逐字一致），五趟闭式逐项写清。

## §3 旧计划的陷阱：头格落在空白上就进接受态、永久停住

`run_stuck_on_blank`：从「状态 `0`、头格空白」出发，`t+1` 步后恒为接受态。

## §4 布局级一步（**本段核心 ②**）

布局 `[入口: 5w 格][间隙 d-5w][目标: 5w 格][|R| 块][R][|L| 块][L]`：
入口与目标都在**绝对位置**（`0` 与 `d`），于是五趟搬运 = 「把入口的
`dst`/`sym` 字段搬进目标的 `状态块`/`符号块`」。`simStepTape`：
**跑五趟后解码出来的配置 = 被模拟机那一步（`stepByEntry`，`dir = stay` 时）**。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivFinS5b

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5
open PvsNP.UniversalSim

/-! ## §1 一趟的步数与 `p` 趟闭式 -/

/-- 一趟（搬一段 `w` 格）的步数：`w(2d+1)`（与 S5 的 `passSteps` 同义）。 -/
def roundSteps (w d : ℕ) : ℕ := w * (2 * d + 1)

/-- `roundSteps` 就是 S5 的 `passSteps`（同一个数）。 -/
theorem roundSteps_eq_passSteps (w d : ℕ) : roundSteps w d = passSteps w d := rfl

/-- 与 S4/S5 的整步步数对齐：`simStepSteps w d = 5·roundSteps w d + 1`。 -/
theorem simStepSteps_eq (w d : ℕ) : simStepSteps w d = 5 * roundSteps w d + 1 := by
  unfold simStepSteps roundSteps
  ring

/-- `p·w` 格全 `some` 的源区（`p` 个字段连成一段、**字段之间没有空白**，
这是「可重复」的唯一布局前提）。 -/
def srcBlock (b : Bool) (bs : List Bool) : List (Option Bool) := some b :: bs.map some

theorem srcBlock_eq (b : Bool) (bs : List Bool) :
    srcBlock b bs = some b :: bs.map some := rfl

/-- **`p` 趟叠加**（`p ≥ 1`；源区 `p·w` 格全 `some`、其后 `d` 格空白）：

    `run (p·roundSteps w d) ⟨0, l, some b, src.tail ++ replicate d none ++ after⟩`
    `= ⟨0, src.reverse ++ l, none, replicate (d - |src| - 1) none ++ src ++ after⟩`

其中 `src = some b :: bs.map some`、`|bs| + 1 = p·w`。逐项：状态回到 `0`（可再次启动）、
头格是源区之后的第一格（**空白**，见 §3）、左带攒下**逆序**的源区、目标区前 `p·w` 格 = 源区本身。 -/
theorem repeat_p (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (p * roundSteps w d)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩
      = ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ := by
  -- 步数：`p·roundSteps = (|bs|+1)·(2d+1)`
  have hsteps : p * roundSteps w d = (bs.length + 1) * (2 * d + 1) := by
    unfold roundSteps
    rw [← Nat.mul_assoc, hpw]
  -- 「`d` 格空白」= 「`d-(|bs|+1)` 格间隙 + `(|bs|+1)` 格目标区」
  have hfill : List.replicate d (none : Option Bool)
      = List.replicate (d - (bs.length + 1)) none
        ++ List.replicate (bs.length + 1) none := by
    rw [← List.replicate_add, Nat.sub_add_cancel (by omega)]
  -- 起手格局换成 `copySpan_run` 的口径
  have hcfg : (⟨⟨0, by omega⟩, l, some b,
      bs.map some ++ (List.replicate d none ++ after)⟩ : Cfg (Fin (3 * d + 5)) (Option Bool))
      = ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate (d - (bs.length + 1)) none
            ++ (List.replicate (bs.length + 1) none ++ after))⟩ := by
    rw [hfill, List.append_assoc]
  rw [hsteps, hcfg, copySpan_run d hd b bs l after hlen ha]
  rfl

/-- **`p` 趟不额外占格**（空间账，逐格搬、来回走，只在给出的格子上动）。 -/
theorem repeat_p_space (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    Cfg.width ((copySpanTM d).run (p * roundSteps w d)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩)
      = Cfg.width (⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate d none ++ after)⟩ :
        Cfg (Fin (3 * d + 5)) (Option Bool)) := by
  rw [repeat_p d p w hd hp b bs l after hlen hpw ha]
  simp only [Cfg.width, List.length_append, List.length_replicate, List.length_map,
    List.length_reverse, List.length_cons, srcBlock]
  omega

/-- **`p` 趟的逐格正确性**：源区起点量 `d` 格开始的那 `p·w` 格，恰好就是源区本身
（即「目标区 = 源区」）。 -/
theorem repeat_p_correct (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    (PvsNP.UnivFinS4.tapeOf ((copySpanTM d).run (p * roundSteps w d)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩)).drop
        (l.length + d)
      = srcBlock b bs ++ after := by
  have hsteps : p * roundSteps w d = (bs.length + 1) * (2 * d + 1) := by
    unfold roundSteps
    rw [← Nat.mul_assoc, hpw]
  have hfill : List.replicate d (none : Option Bool)
      = List.replicate (d - (bs.length + 1)) none
        ++ List.replicate (bs.length + 1) none := by
    rw [← List.replicate_add, Nat.sub_add_cancel (by omega)]
  have hcfg : (⟨⟨0, by omega⟩, l, some b,
      bs.map some ++ (List.replicate d none ++ after)⟩ : Cfg (Fin (3 * d + 5)) (Option Bool))
      = ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate (d - (bs.length + 1)) none
            ++ (List.replicate (bs.length + 1) none ++ after))⟩ := by
    rw [hfill, List.append_assoc]
  rw [hsteps, hcfg, copySpan_correct d hd b bs l after hlen ha]
  simp only [srcBlock, List.cons_append]

/-! ## §2 五趟：`fivePasses` 的修正版（`p = 5`，头格/带子/状态逐项） -/

/-- **五趟叠加（修正版）**：`p = 5` 的闭式。源区 = 5 个连续字段（`5w` 格全 `some`），
其后 `d` 格空白。

* 状态：回到 `⟨0⟩`（**不是**接受态——这正是原计划失手的地方）；
* 头格：源区之后第一格 = `none`，位置 `l.length + 5w`（自源区起点量）；
* 左带：`(源区).reverse ++ l`（五个字段的逆序都攒在这里）；
* 右带：`replicate (d-5w-1) none ++ 源区 ++ after`——目标区前 `5w` 格 = 源区。 -/
theorem fivePasses_run (d w : ℕ) (hd : 2 ≤ d) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = 5 * w) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (5 * roundSteps w d)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩
      = ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ :=
  repeat_p d 5 w hd (by omega) b bs l after hlen hpw ha

/-- 五趟整步（`5·roundSteps + 1`）与 S4 的 `simStepSteps` 逐字对齐。 -/
theorem fivePasses_run' (d w : ℕ) (hd : 2 ≤ d) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = 5 * w) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (simStepSteps w d - 1)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩
      = ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ := by
  rw [simStepSteps_eq, show 5 * roundSteps w d + 1 - 1 = 5 * roundSteps w d from by omega]
  exact fivePasses_run d w hd b bs l after hlen hpw ha

/-! ## §3 旧计划的陷阱：收尾头格落在空白上 ⇒ 进接受态、永久不动 -/

/-- **从「状态 `0`、头格空白」出发，`t+1` 步后恒为接受态 `⟨1⟩`、带子一字不动**。
这就是原「五趟 `copySpan_run` 直接叠加」跑不通的机理：第 1 趟收尾头格正是空白。 -/
theorem run_stuck_on_blank {d : ℕ} (l r : List (Option Bool)) (t : ℕ) :
    (copySpanTM d).run (t + 1) ⟨⟨0, by omega⟩, l, none, r⟩
      = ⟨⟨1, by omega⟩, l, none, r⟩ := by
  rw [show t + 1 = 1 + t from by omega, TM.run_add, run_one, copySpan_step_start_none]
  exact TM.run_of_halted (M := copySpanTM d) (Or.inl rfl) t

/-! ## §4 布局级一步：五趟搬运 = 「状态块 + 符号块」改写

布局（本段自定，两个关键位置都在**绝对下标**）：

    `[入口 5w][间隙 d-5w][目标 5w]［|R| 块 w］[R]［|L| 块 w］[L]`

* 入口 = `padEnt w e ++ padU w 0 ++ padU w 0`（**5 个 `w` 格字段**，正好「五趟」搬 `5w` 格）；
* 目标区起点 = 绝对下标 `d`，与入口起点的偏移 = `d`（搬运机的常数偏移）；
* 状态块 / 符号块 = 目标区的前两个字段（`d` 与 `d+w`）。

于是五趟搬运把入口逐字搬进目标区，解码读出：状态 = `e.dst`、符号 = `e.sym`、
左右带 = 原样（`|R|`/`|L|` 块与带子在目标区之外，一字未动）。 -/

/-- `Fin 3 ≃ Option Bool`（`0 ↦ ␣`、`1 ↦ 0`、`2 ↦ 1`）：模拟机自己的带子字母表。 -/
def e3 : Fin 3 ≃ Option Bool where
  toFun i := match (i : ℕ) with
    | 0 => none
    | 1 => some false
    | _ => some true
  invFun o := match o with
    | none => ⟨0, by omega⟩
    | some false => ⟨1, by omega⟩
    | some true => ⟨2, by omega⟩
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro o; cases o with
    | none => rfl
    | some b => cases b <;> rfl

/-- 符号码解码（`0 ↦ ␣`、`1 ↦ 0`、其余 `↦ 1`），与 `e3` 一致。 -/
def decSym : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

theorem decSym_fin3 (s : Fin 3) : decSym (s : ℕ) = e3 s := by
  fin_cases s <;> rfl

/-- 只把带子上的符号沿函数换掉（状态与左右结构不动）。 -/
def cfgSym {Q Γ Γ' : Type} (f : Γ → Γ') (c : Cfg Q Γ) : Cfg Q Γ' :=
  ⟨c.state, c.left.map f, f c.head, c.right.map f⟩

/-- 入口：`padEnt`（3 字段）+ 两条垫字段 = **5 个 `w` 格字段**（`5w` 格）。 -/
def ent5 (w : ℕ) (e : Ent) : List Bool := padEnt w e ++ padU w 0 ++ padU w 0

theorem ent5_length (w : ℕ) (e : Ent) (h : EntFits w e) (hw : 1 ≤ w) :
    (ent5 w e).length = 5 * w := by
  unfold ent5
  rw [List.length_append, List.length_append, padEnt_length w e h,
    padU_length w 0 (by omega)]
  omega

theorem ent5_cons (w : ℕ) (e : Ent) : ent5 w e = true :: (ent5 w e).tail := by
  unfold ent5
  rw [padEnt_cons, List.cons_append]
  rfl

/-- 布局（整条带子摊平）。 -/
def layTape (w d : ℕ) (e : Ent) (l r : List (Option Bool)) : List (Option Bool) :=
  (ent5 w e).map some
    ++ (List.replicate (d - 5 * w) none
      ++ (List.replicate (5 * w) none
        ++ (stateBlock w r.length ++ (r ++ (stateBlock w l.length ++ l)))))

/-- 起手格局：头格在入口首格（绝对下标 `0`），左带空。 -/
def layCfg (w d : ℕ) (e : Ent) (l r : List (Option Bool)) : Cfg (Fin (3 * d + 5)) (Option Bool) :=
  ⟨⟨0, by omega⟩, [], some true,
    ((ent5 w e).tail).map some
      ++ (List.replicate (d - 5 * w) none
        ++ (List.replicate (5 * w) none
          ++ (stateBlock w r.length ++ (r ++ (stateBlock w l.length ++ l)))))⟩

/-- **五趟之后**：目标区（绝对下标 `d` 起 `5w` 格）逐字 = 入口，其余一字不动。 -/
theorem lay_run (w d : ℕ) (e : Ent) (l r : List (Option Bool))
    (hif : EntFits w e) (hw : 2 ≤ w) (hd : 5 * w + 1 ≤ d)
    (hr : r.length + 1 < w) (hl : l.length + 1 < w) :
    PvsNP.UnivFinS4.tapeOf ((copySpanTM d).run (5 * roundSteps w d) (layCfg w d e l r))
      = (ent5 w e).map some
        ++ (List.replicate (d - 5 * w) none
          ++ ((ent5 w e).map some
            ++ (stateBlock w r.length ++ (r ++ (stateBlock w l.length ++ l))))) := by
  have hlen5 : (ent5 w e).tail.length + 1 = 5 * w := by
    have h := ent5_length w e hif (by omega)
    rw [ent5_cons] at h
    simp only [List.length_cons] at h
    omega
  have hfill : List.replicate (d - 5 * w) (none : Option Bool) ++ List.replicate (5 * w) none
      = List.replicate d none := by
    rw [← List.replicate_add, Nat.sub_add_cancel (by omega)]
  have hafter : 1 ≤ (stateBlock w r.length
      ++ (r ++ (stateBlock w l.length ++ l))).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    have := stateBlock_length (w := w) (q := r.length) (by omega)
    omega
  have hcfg : layCfg w d e l r
      = ⟨⟨0, by omega⟩, [], some true,
          ((ent5 w e).tail).map some
            ++ (List.replicate d none
              ++ (stateBlock w r.length ++ (r ++ (stateBlock w l.length ++ l))))⟩ := by
    simp only [layCfg, ← List.append_assoc, hfill]
  have hsrc : srcBlock true ((ent5 w e).tail) = (ent5 w e).map some := by
    rw [ent5_cons]
    rfl
  rw [hcfg, fivePasses_run d w (by omega) true ((ent5 w e).tail) []
    (stateBlock w r.length ++ (r ++ (stateBlock w l.length ++ l))) (by omega) hlen5 hafter]
  rw [hsrc]
  -- 现在只剩摊平带子
  simp only [PvsNP.UnivFinS4.tapeOf, srcBlock, List.reverse_nil, List.nil_append,
    List.reverse_cons, List.reverse_append, List.append_nil, List.reverse_reverse,
    List.cons_append, List.append_assoc]
  rw [show (ent5 w e).tail.length = 5 * w - 1 from by omega]
  rw [show d - (5 * w - 1) - 2 = d - 5 * w - 1 from by omega]
  rw [show d - 5 * w = (d - 5 * w - 1) + 1 from by omega, List.replicate_succ]
  rw [show d - 5 * w - 1 + 1 - 1 = d - 5 * w - 1 from by omega]
  simp only [List.cons_append]

/-- 解码：从布局读出「状态块」（`d`）、「`|R|` 块」（`d+5w`）、「`|L|` 块」与两段带子。 -/
def decLay (k w d : ℕ) (tape : List (Option Bool)) : Option (Cfg (Fin k) (Option Bool)) :=
  match readEntW w (deOption (tape.drop d)) with
  | none => none
  | some p =>
    match readUw w (deOption (tape.drop (d + 5 * w))) with
    | none => none
    | some q =>
      match readUw w (deOption (tape.drop (d + 6 * w + q.1))) with
      | none => none
      | some q2 =>
        if h : p.1.dst < k then
          some { state := ⟨p.1.dst, h⟩,
                 left := (tape.drop (d + 6 * w + q.1 + w)).take q2.1,
                 head := decSym p.1.sym,
                 right := (tape.drop (d + 6 * w)).take q.1 }
        else none


/-- `(A ++ (B ++ C)).drop (|A| + n) = (B ++ C).drop n`（右跳一整段）。 -/
theorem drop_a {α : Type} (A B C : List α) (n : ℕ) :
    (A ++ (B ++ C)).drop (A.length + n) = (B ++ C).drop n :=
  drop_append_length_add A (B ++ C) n

/-- 目标区起点（绝对下标 `d` = `|A| + |B|`）：整段 `A` 的副本。 -/
theorem drop_ABC1 {α : Type} (A B C : List α) :
    (A ++ (B ++ (A ++ C))).drop (A.length + B.length) = A ++ C := by
  rw [drop_a A B (A ++ C) B.length, drop_seg]

/-- 目标区之后（`|A| + |B| + |A|`）：`C` 原样。 -/
theorem drop_ABC2 {α : Type} (A B C : List α) :
    (A ++ (B ++ (A ++ C))).drop (A.length + B.length + A.length) = C := by
  rw [show A.length + B.length + A.length = A.length + (B.length + A.length) from by omega]
  rw [drop_a A B (A ++ C) (B.length + A.length)]
  rw [← List.append_assoc]
  rw [show B.length + A.length = (B ++ A).length + 0 from by simp]
  rw [drop_append_length_add, List.drop_zero]

/-- `(S ++ (t ++ X)).drop (|S| + |t|) = X`。 -/
theorem drop_two {α : Type} (S t X : List α) :
    (S ++ (t ++ X)).drop (S.length + t.length) = X := by
  rw [drop_append_length_add, drop_seg]

/-- `(S ++ (t ++ (U ++ l))).drop (|S| + |t| + |U|) = l`。 -/
theorem drop_three {α : Type} (S t U l : List α) :
    (S ++ (t ++ (U ++ l))).drop (S.length + t.length + U.length) = l := by
  have h1 : S ++ (t ++ (U ++ l)) = ((S ++ t) ++ U) ++ l := by
    simp only [List.append_assoc]
  have h2 : S.length + t.length + U.length = ((S ++ t) ++ U).length := by
    simp only [List.length_append]
  rw [h1, h2]
  exact drop_seg ((S ++ t) ++ U) l

/-- **解码正确**：目标区（绝对下标 `d` 起 `5w` 格）逐字 = 入口时，
解码读出的状态 = `e.dst`、符号 = `e.sym`、左右带 = 布局里那两段（原样）。 -/
theorem lay_decode (k w d : ℕ) (e : Ent) (l r : List (Option Bool))
    (hif : EntFits w e) (hw : 1 ≤ w) (hd : 5 * w + 1 ≤ d)
    (hr : r.length + 1 < w) (hl : l.length + 1 < w) (hk : e.dst < k) :
    decLay k w d ((ent5 w e).map some
        ++ (List.replicate (d - 5 * w) none
          ++ ((ent5 w e).map some
            ++ (stateBlock w r.length ++ (r ++ (stateBlock w l.length ++ l))))))
      = some ⟨⟨e.dst, hk⟩, l, decSym e.sym, r⟩ := by
  set A : List (Option Bool) := (ent5 w e).map some with hA
  set B : List (Option Bool) := List.replicate (d - 5 * w) none with hB
  set C : List (Option Bool) := stateBlock w r.length
    ++ (r ++ (stateBlock w l.length ++ l)) with hC
  set T : List (Option Bool) := A ++ (B ++ (A ++ C)) with hT
  have hAlen : A.length = 5 * w := by
    rw [hA, List.length_map, ent5_length w e hif (by omega)]
  have hBlen : B.length = d - 5 * w := by
    rw [hB, List.length_replicate]
  -- ① 位置 `d`：入口副本
  have h1 : T.drop d = A ++ C := by
    rw [hT, show d = A.length + B.length from by omega]
    exact drop_ABC1 A B C
  -- ② 位置 `d + 5w`：`C`（`|R|` 块打头）
  have h2 : T.drop (d + 5 * w) = C := by
    rw [hT, show d + 5 * w = A.length + B.length + A.length from by omega]
    exact drop_ABC2 A B C
  -- ③ 位置 `d + 6w + |r|`：`|L|` 块 ++ L
  have h3 : T.drop (d + 6 * w + r.length) = stateBlock w l.length ++ l := by
    have hidx : d + 6 * w + r.length
        = A.length + (B.length + (A.length + ((stateBlock w r.length).length + r.length))) := by
      rw [stateBlock_length (by omega)]; omega
    rw [hT, hidx, drop_a A B (A ++ C)
      (B.length + (A.length + ((stateBlock w r.length).length + r.length)))]
    rw [drop_append_length_add B (A ++ C) (A.length + ((stateBlock w r.length).length + r.length))]
    rw [drop_append_length_add A C ((stateBlock w r.length).length + r.length)]
    rw [hC]
    exact drop_two (stateBlock w r.length) r (stateBlock w l.length ++ l)
  -- ④ 两次 `take`
  have h4 : (T.drop (d + 6 * w)).take r.length = r := by
    have hidx : d + 6 * w
        = A.length + (B.length + (A.length + (stateBlock w r.length).length)) := by
      rw [stateBlock_length (by omega)]; omega
    rw [hT, hidx, drop_a A B (A ++ C) (B.length + (A.length + (stateBlock w r.length).length))]
    rw [drop_append_length_add B (A ++ C) (A.length + (stateBlock w r.length).length)]
    rw [drop_append_length_add A C (stateBlock w r.length).length]
    rw [hC, drop_seg, take_left_append]
  have h5 : (T.drop (d + 6 * w + r.length + w)).take l.length = l := by
    have hidx : d + 6 * w + r.length + w
        = A.length + (B.length + (A.length
          + ((stateBlock w r.length).length + r.length + (stateBlock w l.length).length))) := by
      rw [stateBlock_length (by omega), stateBlock_length (by omega)]
      omega
    rw [hT, hidx, drop_a A B (A ++ C) (B.length + (A.length
      + ((stateBlock w r.length).length + r.length + (stateBlock w l.length).length)))]
    rw [drop_append_length_add B (A ++ C) (A.length
      + ((stateBlock w r.length).length + r.length + (stateBlock w l.length).length))]
    rw [drop_append_length_add A C
      ((stateBlock w r.length).length + r.length + (stateBlock w l.length).length)]
    rw [hC, drop_three (stateBlock w r.length) r (stateBlock w l.length) l]
    rw [List.take_length]
  -- 三处读
  have r1 : readEntW w (deOption (T.drop d))
      = some (e, padU w 0 ++ padU w 0 ++ deOption C) := by
    rw [h1, deOption_append, hA, deOption_map_some,
      show ent5 w e = padEnt w e ++ (padU w 0 ++ padU w 0) from by rw [ent5, List.append_assoc],
      List.append_assoc, readEntW_padEnt (h := hif)]
  have r2 : readUw w (deOption (T.drop (d + 5 * w)))
      = some (r.length, deOption (r ++ (stateBlock w l.length ++ l))) := by
    rw [h2, hC, deOption_append, deOption_stateBlock, readUw_padU w r.length (by omega)]
  have r3 : readUw w (deOption (T.drop (d + 6 * w + r.length))) = some (l.length, deOption l) := by
    rw [h3, deOption_append, deOption_stateBlock, readUw_padU w l.length (by omega)]
  unfold decLay
  rw [r1]
  dsimp only
  rw [r2]
  dsimp only
  rw [r3]
  dsimp only
  rw [dite_eq_left hk]
  rw [h4, h5]

/-- **布局级一步**（本段核心 ②）：五趟搬运之后，从布局解码出来的配置
= 被模拟机 `U` 那一步（`stepByEntry U q a`，`dir = stay` 时）——即
「写回新状态、写回新符号、左右带原样」。

布局：`[入口 5w][间隙 d-5w][目标 5w][|R| 块][R][|L| 块][L]`，
入口 = `entryOf U q a`（`dst`/`sym`/`dir` 三个字段 + 两条垫）。 -/
theorem simStepTape {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a)) (hw : 2 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : l.length + 1 < w) (hr : r.length + 1 < w)
    (hdir : dirOfCode (entryOf U q a).dir = Dir.stay) :
    decLay k w d (PvsNP.UnivFinS4.tapeOf ((copySpanTM d).run (5 * roundSteps w d)
        (layCfg w d (entryOf U q a) (l.map e3) (r.map e3))))
      = some (cfgSym (fun x => e3 x) (stepByEntry U q a l r)) := by
  rw [lay_run w d (entryOf U q a) (l.map e3) (r.map e3) hif hw hd
    (by simpa using hr) (by simpa using hl)]
  rw [lay_decode k w d (entryOf U q a) (l.map e3) (r.map e3) hif (by omega) hd
    (by simpa using hr) (by simpa using hl) (entryOf_bounds U q a).1]
  unfold stepByEntry
  rw [hdir]
  simp only [cfgSym, TM.move]
  rw [show decSym (entryOf U q a).sym
      = e3 ⟨(entryOf U q a).sym, (entryOf_bounds U q a).2.1⟩ from decSym_fin3 _]

/-- 同一件事的直接写法：非停机时 `stepByEntry = M.step`（S3 `stepByEntry_eq`），
于是「五趟之后解码出来的配置 = 被模拟机跑了一步」。 -/
theorem simStepTape_step {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a)) (hw : 2 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : l.length + 1 < w) (hr : r.length + 1 < w)
    (hdir : dirOfCode (entryOf U q a).dir = Dir.stay)
    (hnh : ¬ U.halted ⟨q, l, a, r⟩) :
    decLay k w d (PvsNP.UnivFinS4.tapeOf ((copySpanTM d).run (5 * roundSteps w d)
        (layCfg w d (entryOf U q a) (l.map e3) (r.map e3))))
      = some (cfgSym (fun x => e3 x) (U.step ⟨q, l, a, r⟩)) := by
  rw [simStepTape U q a l r w d hif hw hd hl hr hdir,
    stepByEntry_eq U q a l r hnh]

end UnivFinS5b
end PvsNP
