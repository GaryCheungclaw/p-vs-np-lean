import PvsNP.TabTM
import PvsNP.CodeOracleRoute

/-!
# L1 · 布局输入机 `layoutInput`：从裸输入 `x` 数系数表、铺代码区与 `1 + g·W` 空白骨架

本文件补的是「**入口**」这一环：整条 `codeOracle` 链（`CodeOracleRoute.lean`）吃的是
一条**已经铺好**的带子 —— 代码区是 `codeTail s`（`unary k, unary m, …, encNats (tableFlat s)`），
代码区之后是 `1 + g·W` 格空白骨架（`W = s.m`，`g` 是圈数；`PvsNP/RoundLoop.lean` 的入口带
格全是 `hz`、读头压在段首）。本文件把「从裸带子 `x` 到这块布局」做成一台真机器，并给出
**逐字**出口规格。

## 三段几何（物理带子，左→右）

入口是 `TM.init x`：带子 `map inpB x`，读头在第一格，左带空。

1. **`parseInput`（纯函数，第 1 节）**：把 `x` 读成两张系数表 `cj`、`cq`（多项式 `j`、`q`
   的系数各写成一段一元 `unary`）。解析**直接复用 `TabTM.decNats`**（`hw` 长条的解码器），
   不另造解析器：输入位串过一层 `true ↦ hw / false ↦ hz` 的搬运，再喂 `decNats`。
2. **`layoutCode`（第 2 节）**：把 `codeWord s = map inpB (codeTail s)` 写到固定形状的
   代码区（`W = s.m` 是**第二段**，与 `WReadTM` 运行期重读的位置一致）。
3. **`layoutSpace`（第 3 节）**：走过 `1 + g·W` 格空白，写出那块骨架（骨架格全是 `hz`，
   与 `RoundLoop` 的入口空白是**同一个符号**：都是 `HeadTM3.hz = 0`）。
4. **主规格 `layoutInput_run`（第 4 节）**：`TM.init x` 出发，`2|x| + |codeWord s| + 1 + g·W`
   步后停机，出口带形**逐字**相等（左带、读头、右带三条各写出），另给
   `layoutInput_notHalted`（喂 `TM.seq` 用）与步数对 `|x|` 的显式多项式上界。

## 口径（别哄）

* 机器按**长度**驱动（`|x|` 进 `start`，与 `tabTM N` 只把 `N` 放进 `start` 同规约）：
  输入段里 `hz` 既是「0」又是空白，无法靠撞符号判断结束。
* 布局是「**先擦、再写**」：擦相把输入格全写成 `hz` 并右行到输入尾，回相走回第一格，
  写相把代码词逐格写上（写不下就由带子自动延伸），最后空间相走过 `1 + g·W` 格空白。
  因此出口左带是 `replicate (1+g·W) hz ++ (codeWord s).reverse`，左→右读就是
  「代码区 ++ `(1+g·W)` 格空白」，读头压在那块空白之后的一格。
* 空白骨架在带子上与空白**不可区分**（这是 `hz` 的本性），所以「骨架形状」只能用
  (a) 左右带切分的**逐字**等式、(b) 走过它的**精确步数**，两条一起钉死；本文件两者都给。
* 全程一台机器、一个转移函数（第 4 节的 `liδ`）：三个相位只是不同的入口态
  （`er n` 擦相 / `wr w` 写相 / `sp k` 空间相），所以第 2、3 节的定理与第 4 节主定理
  说的是**同一台机器**，不是三台长得像的机器。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace LayoutInput

open PvsNP.HeadTM3 (ΓH hz ho hw hs hx hm hy inpB)
open PvsNP.CodeBits (unary encNats)

/-! ## 1. `parseInput`：输入位串 → 两张系数表（复用 `decNats`）

输入编码：`x = encNats cj ++ encNats cq ++ rest`，`cj`、`cq` 是多项式 `j`、`q` 的系数表，
段数（= 次数 + 1）由调用方给出（与 `CodeBits.parseNs` 必须带段数是同一件事：
`unary 0 = [false]` 与空段在带子上不可区分）。 -/

/-- 输入位串的**计数块像**：`true ↦ hw`、`false ↦ hz`。
`decNats` 读的是 `hw` 长条（`TabTM.blocks` 的形状），输入带上是 `ho`（`inpB true = ho`），
中间就差这一层搬运。 -/
def inputBand (x : List Bool) : List ΓH := x.map (fun b => if b then hw else hz)

theorem inputBand_nil : inputBand [] = [] := rfl

theorem inputBand_cons (b : Bool) (r : List Bool) :
    inputBand (b :: r) = (if b then hw else hz) :: inputBand r := rfl

theorem inputBand_append (a b : List Bool) :
    inputBand (a ++ b) = inputBand a ++ inputBand b := by
  simp [inputBand, List.map_append]

theorem inputBand_unary : ∀ (v : ℕ),
    inputBand (PvsNP.CodeBits.unary v) = List.replicate v hw ++ [hz]
  | 0 => by
    show inputBand [false] = [hz]
    rfl
  | v + 1 => by
    have h : PvsNP.CodeBits.unary (v + 1) = true :: PvsNP.CodeBits.unary v := by
      show List.replicate (v + 1) true ++ [false]
        = true :: (List.replicate v true ++ [false])
      rw [List.replicate_succ]
      rfl
    rw [h]
    show hw :: inputBand (PvsNP.CodeBits.unary v) = List.replicate (v + 1) hw ++ [hz]
    rw [inputBand_unary v, List.replicate_succ]
    rfl

/-- **对齐**：`inputBand (encNats l)` 正好是 `decNats` 认的计数块 `blocks l`。 -/
theorem inputBand_encNats (l : List ℕ) :
    inputBand (PvsNP.CodeBits.encNats l) = PvsNP.TabTM.blocks l := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have h1 : PvsNP.CodeBits.encNats (v :: vs)
        = PvsNP.CodeBits.unary v ++ PvsNP.CodeBits.encNats vs := rfl
    rw [h1, inputBand_append, inputBand_unary, ih]
    rw [show PvsNP.TabTM.blocks (v :: vs)
      = List.replicate v hw ++ hz :: PvsNP.TabTM.blocks vs from rfl]
    simp

/-- **`parseInput` 本体**：读 `Ej` 段当第一张系数表、`Eq` 段当第二张，余下的带子一起交回。
解析器是 `TabTM.decNats`（连读 `E` 个计数块），这里只做两段串联。 -/
def parseInput (Ej Eq : ℕ) (x : List Bool) : Option (List ℕ × List ℕ × List ΓH) :=
  match PvsNP.TabTM.decNats Ej (inputBand x) with
  | none => none
  | some p =>
    (PvsNP.TabTM.decNats Eq p.2).map (fun q => (p.1, q.1, q.2))

/-- **主规格（第 1 件）**：编码串 `encNats cj ++ encNats cq ++ rest` 解析回 `(cj, cq, 余带)`。
`j`、`q` 的系数表逐字取回，余带是 `rest` 的计数块像。 -/
theorem parseInput_spec (cj cq : List ℕ) (rest : List Bool) :
    parseInput cj.length cq.length (PvsNP.CodeBits.encNats cj
        ++ PvsNP.CodeBits.encNats cq ++ rest)
      = some (cj, cq, inputBand rest) := by
  have hband : inputBand (PvsNP.CodeBits.encNats cj
        ++ PvsNP.CodeBits.encNats cq ++ rest)
      = PvsNP.TabTM.blocks cj ++ (PvsNP.TabTM.blocks cq ++ inputBand rest) := by
    rw [inputBand_append, inputBand_append, inputBand_encNats, inputBand_encNats,
      List.append_assoc]
  unfold parseInput
  rw [hband]
  show (match PvsNP.TabTM.decNats cj.length
        (PvsNP.TabTM.blocks cj ++ (PvsNP.TabTM.blocks cq ++ inputBand rest)) with
      | none => none
      | some p => Option.map (fun q => (p.1, q.1, q.2))
          (PvsNP.TabTM.decNats cq.length p.2))
      = some (cj, cq, inputBand rest)
  rw [PvsNP.TabTM.decNats_blocks cj (PvsNP.TabTM.blocks cq ++ inputBand rest)]
  show Option.map (fun q => (cj, q.1, q.2))
      (PvsNP.TabTM.decNats cq.length (PvsNP.TabTM.blocks cq ++ inputBand rest))
      = some (cj, cq, inputBand rest)
  rw [PvsNP.TabTM.decNats_blocks cq (inputBand rest)]
  rfl

/-- `decNats` 读出的表长**恰好**是段数：不多不少，`j`、`q` 的次数因此被钉死。 -/
theorem decNats_length {E : ℕ} {r : List ΓH} {t : List ℕ} {r' : List ΓH}
    (h : PvsNP.TabTM.decNats E r = some (t, r')) : t.length = E := by
  induction E generalizing r t r' with
  | zero =>
    rw [PvsNP.TabTM.decNats] at h
    have hp : ([], r) = (t, r') := Option.some.inj h
    have ht : t = [] := ((Prod.mk.injEq _ _ _ _ ▸ hp).1).symm
    rw [ht]
    rfl
  | succ E ih =>
    rw [PvsNP.TabTM.decNats] at h
    obtain ⟨p, -, hmap⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, hval⟩ := Option.map_eq_some_iff.mp hmap
    have ht : t = p.1 :: q.1 := (congrArg Prod.fst hval).symm
    have hr : r' = q.2 := (congrArg Prod.snd hval).symm
    rw [ht]
    simp only [List.length_cons]
    have := ih hq
    omega

/-- **系数表长度**：解析出的两张表的长度就是调用方给的段数。 -/
theorem parseInput_left_length {Ej Eq : ℕ} {x : List Bool} {cj cq : List ℕ}
    {r : List ΓH} (h : parseInput Ej Eq x = some (cj, cq, r)) : cj.length = Ej := by
  simp only [parseInput] at h
  cases hd : PvsNP.TabTM.decNats Ej (inputBand x) with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some p =>
    rw [hd] at h
    obtain ⟨q, hq, hval⟩ := Option.map_eq_some_iff.mp h
    have hcj : cj = p.1 := (congrArg (fun z => z.1) hval).symm
    rw [hcj]
    exact decNats_length hd

/-- **系数表长度（第二张）**。 -/
theorem parseInput_right_length {Ej Eq : ℕ} {x : List Bool} {cj cq : List ℕ}
    {r : List ΓH} (h : parseInput Ej Eq x = some (cj, cq, r)) : cq.length = Eq := by
  simp only [parseInput] at h
  cases hd : PvsNP.TabTM.decNats Ej (inputBand x) with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some p =>
    rw [hd] at h
    obtain ⟨q, hq, hval⟩ := Option.map_eq_some_iff.mp h
    have hcq : cq = q.1 := (congrArg (fun z => z.2.1) hval).symm
    rw [hcq]
    exact decNats_length hq

/-! ## 2. 机器骨架：一个转移函数、四个相位入口态

一台机器、一个 `liδ`（只依赖空间格数 `sw`）：

```
擦相  er c next   c 格还没擦；擦完进 `next`（坏格全写 hz）
回相  bk c w      c 格还没往回走；走完进写相 `wr w`
写相  wr rest     还要写的代码词
空间相 sp k       还要往右走 k 格空白（`sp 0` 是接受态）
坟    done        拒绝态（不可达）
```

* 按**长度**驱动（`er`/`bk`/`sp` 的计数都在状态里）：`ΓH` 上 `hz` 与「0」不可区分，
  不能靠撞符号判断输入结束。
* 写相把词放在状态里（`LI.wr rest`），不需要 `List.getD` 索引。
* 擦相/空间相在 `cf` 形（`t` = 读头及右侧）上推进：`hz` 与「0」不可区分，
  但输入带上的 `ho`（`inpB true`）要能被**冲掉**，`cf` 形里 `t.drop c` 正好表达这一点。 -/

/-- 状态。 -/
inductive LI
  | er (c : ℕ) (next : LI)
  | bk (c : ℕ) (w : List ΓH)
  | wr (rest : List ΓH)
  | sp (k : ℕ)
  | done
deriving DecidableEq

/-- **转移函数**（唯一的一份；三个入口态只是 `liTM` 的 `start` 不同）。 -/
def liδ (sw : ℕ) : LI → ΓH → LI × ΓH × Dir
  | LI.er 0 next, g => (next, g, Dir.stay)
  | LI.er (c + 1) next, _ => (LI.er c next, hz, Dir.right)
  | LI.bk 0 w, g => (LI.wr w, g, Dir.stay)
  | LI.bk (c + 1) w, _ => (LI.bk c w, hz, Dir.left)
  | LI.wr [], g => (LI.sp sw, g, Dir.stay)
  | LI.wr (a :: as), _ =>
    if as = [] then (LI.sp sw, a, Dir.right) else (LI.wr as, a, Dir.right)
  | LI.sp 0, g => (LI.sp 0, g, Dir.stay)
  | LI.sp (k + 1), _ => (LI.sp k, hz, Dir.right)
  | LI.done, g => (LI.done, g, Dir.stay)

/-- 布局机（入口态 `st`、空间格数 `sw`）。 -/
def liTM (st : LI) (sw : ℕ) : TM LI ΓH where
  start := st
  accept := LI.sp 0
  reject := LI.done
  blank := hz
  inp := inpB
  δ := liδ sw

/-! ### 2.1 配置构造器 `cf` 与基本引理 -/

/-- `t` = 读头及其右侧；`[]` 时读空白（与 `WReadTM.cf`、`TabTM.cfH` 同）。 -/
def cf (q : LI) (L : List ΓH) : List ΓH → Cfg LI ΓH
  | [] => ⟨q, L, hz, []⟩
  | a :: r => ⟨q, L, a, r⟩

theorem cf_nil (q : LI) (L : List ΓH) : cf q L [] = ⟨q, L, hz, []⟩ := rfl

theorem cf_cons (q : LI) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    cf q L (a :: r) = ⟨q, L, a, r⟩ := rfl

/-- 入口 `TM.init x` 就是 `cf start [] (map inpB x)`。 -/
theorem li_init (st : LI) (sw : ℕ) (x : List Bool) :
    (liTM st sw).init x = cf st [] (x.map inpB) := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-- 单步模板（与 `WReadTM.step_run` 同型）。 -/
theorem li_step (sw : ℕ) (st0 st : LI) (hst : st ≠ LI.sp 0) (hst' : st ≠ LI.done)
    (l : List ΓH) (a : ΓH) (r : List ΓH) (q' : LI) (a' : ΓH) (dd : Dir)
    (h : liδ sw st a = (q', a', dd)) :
    (liTM st0 sw).run 1 ⟨st, l, a, r⟩ = (liTM st0 sw).move q' l a' r dd := by
  have hh : ¬(liTM st0 sw).halted ⟨st, l, a, r⟩ := by
    rintro (h1 | h2)
    · exact hst h1
    · exact hst' h2
  have hhh : ¬(st = LI.sp 0 ∨ st = LI.done) := hh
  have hstep : (liTM st0 sw).step ⟨st, l, a, r⟩ = (liTM st0 sw).move q' l a' r dd := by
    simp only [TM.step, TM.halted, liTM, hhh, ite_false, h]
  rw [show (liTM st0 sw).run 1 ⟨st, l, a, r⟩ = (liTM st0 sw).step ⟨st, l, a, r⟩ from rfl, hstep]

/-- `run (t+1) = run t ∘ run 1`（定义即得）。 -/
theorem li_run_succ (st : LI) (sw : ℕ) (t : ℕ) (c : Cfg LI ΓH) :
    (liTM st sw).run (t + 1) c = (liTM st sw).run t ((liTM st sw).run 1 c) := rfl

/-- `start` 不进计算（`run` 只用 `accept`/`reject`/`δ`/`blank`，都由 `sw` 决定）。 -/
theorem li_run_start_irrel (st st' : LI) (sw : ℕ) :
    ∀ (t : ℕ) (c : Cfg LI ΓH), (liTM st sw).run t c = (liTM st' sw).run t c
  | 0, _ => rfl
  | t + 1, c => by
    rw [TM.run_succ (M := liTM st sw) t, TM.run_succ (M := liTM st' sw) t,
      li_run_start_irrel st st' sw t c]
    rfl

/-! ### 2.2 转移表逐条 -/

theorem liδ_er_zero (sw : ℕ) (next : LI) (g : ΓH) :
    liδ sw (LI.er 0 next) g = (next, g, Dir.stay) := by simp [liδ]

theorem liδ_er_succ (sw c : ℕ) (next : LI) (g : ΓH) :
    liδ sw (LI.er (c + 1) next) g = (LI.er c next, hz, Dir.right) := by simp [liδ]

theorem liδ_bk_zero (sw : ℕ) (w : List ΓH) (g : ΓH) :
    liδ sw (LI.bk 0 w) g = (LI.wr w, g, Dir.stay) := by simp [liδ]

theorem liδ_bk_succ (sw c : ℕ) (w : List ΓH) (g : ΓH) :
    liδ sw (LI.bk (c + 1) w) g = (LI.bk c w, hz, Dir.left) := by simp [liδ]

theorem liδ_sp_zero (sw : ℕ) (g : ΓH) :
    liδ sw (LI.sp 0) g = (LI.sp 0, g, Dir.stay) := by simp [liδ]

theorem liδ_sp_succ (sw k : ℕ) (g : ΓH) :
    liδ sw (LI.sp (k + 1)) g = (LI.sp k, hz, Dir.right) := by simp [liδ]

theorem liδ_wr_nil (sw : ℕ) (g : ΓH) :
    liδ sw (LI.wr []) g = (LI.sp sw, g, Dir.stay) := by simp [liδ]

theorem liδ_wr_single (sw : ℕ) (a : ΓH) (g : ΓH) :
    liδ sw (LI.wr [a]) g = (LI.sp sw, a, Dir.right) := by simp [liδ]

theorem liδ_wr_cons (sw : ℕ) (a b : ΓH) (bs : List ΓH) (g : ΓH) :
    liδ sw (LI.wr (a :: b :: bs)) g = (LI.wr (b :: bs), a, Dir.right) := by
  have h : (b :: bs) ≠ [] := by simp
  simp [liδ, h]

/-! ### 2.3 擦相（`cf` 形：输入带上的 `ho` 要被冲掉，按 `t.drop c` 推进） -/

/-- `drop 1` 再 `drop c` = `drop (c+1)`。 -/
theorem drop_one_drop (c : ℕ) (t : List ΓH) : (t.drop 1).drop c = t.drop (c + 1) := by
  rw [List.drop_drop, Nat.add_comm]

/-- 输入带全用完：`(map inpB x).drop |x| = []`。 -/
theorem drop_map_inpB (x : List Bool) : (x.map inpB).drop x.length = [] := by
  apply List.drop_eq_nil_of_le
  simp

/-- `hz` 长条的两段拼法：`hz^c ++ (hz :: L) = hz :: (hz^c ++ L)`。 -/
theorem replicate_append_cons (c : ℕ) (L : List ΓH) :
    List.replicate c hz ++ hz :: L = hz :: (List.replicate c hz ++ L) := by
  induction c with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append, ih]

/-- 擦相单步：写 `hz`、右行、`t` 掉一格。 -/
theorem er_step (st : LI) (sw c : ℕ) (next : LI) (L t : List ΓH) :
    (liTM st sw).run 1 (cf (LI.er (c + 1) next) L t)
      = cf (LI.er c next) (hz :: L) (t.drop 1) := by
  cases t with
  | nil =>
    rw [cf_nil, li_step sw st (LI.er (c + 1) next) (by simp) (by simp) L hz [] (LI.er c next) hz
      Dir.right (liδ_er_succ sw c next hz)]
    simp only [TM.move, cf] <;> rfl
  | cons a r =>
    rw [cf_cons, li_step sw st (LI.er (c + 1) next) (by simp) (by simp) L a r (LI.er c next) hz
      Dir.right (liδ_er_succ sw c next a)]
    cases r with
    | nil => simp only [TM.move, cf] <;> rfl
    | cons b r' => simp only [TM.move, cf] <;> rfl

/-- **擦相**：`c` 步把 `t` 前 `c` 格冲成 `hz`（左带长 `c`），停在 `er 0 next`。 -/
theorem er_run (st : LI) (sw : ℕ) (next : LI) :
    ∀ (c : ℕ) (L t : List ΓH),
      (liTM st sw).run c (cf (LI.er c next) L t)
      = cf (LI.er 0 next) (List.replicate c hz ++ L) (t.drop c)
  | 0, L, t => rfl
  | c + 1, L, t => by
    rw [li_run_succ, er_step st sw c next L t, er_run st sw next c (hz :: L) (t.drop 1)]
    rw [drop_one_drop]
    exact congrArg (cf (LI.er 0 next) · (t.drop (c + 1))) (replicate_append_cons c L)

/-- 擦相收尾：`er 0 next` 一步进 `next`（带子不动）。 -/
theorem er_enter (st : LI) (sw : ℕ) (next : LI) (L t : List ΓH) :
    (liTM st sw).run 1 (cf (LI.er 0 next) L t) = cf next L t := by
  cases t with
  | nil =>
    rw [cf_nil, li_step sw st (LI.er 0 next) (by simp) (by simp) L hz [] next hz Dir.stay
      (liδ_er_zero sw next hz)]
    simp only [TM.move, cf] <;> rfl
  | cons a r =>
    rw [cf_cons, li_step sw st (LI.er 0 next) (by simp) (by simp) L a r next a Dir.stay
      (liδ_er_zero sw next a)]
    simp only [TM.move, cf] <;> rfl

/-- 擦相收尾（`⟨⟩` 形，右带空）。 -/
theorem er_enter' (st : LI) (sw : ℕ) (next : LI) (L : List ΓH) :
    (liTM st sw).run 1 ⟨LI.er 0 next, L, hz, []⟩ = ⟨next, L, hz, []⟩ := by
  have h := er_enter st sw next L []
  rwa [cf_nil, cf_nil] at h

/-! ### 2.4 回相 -/

/-- 回相单步：把左带头的 `hz` 挪到右带，左行。 -/
theorem bk_step (st : LI) (sw c : ℕ) (w : List ΓH) (L' : List ΓH) (r : List ΓH) :
    (liTM st sw).run 1 ⟨LI.bk (c + 1) w, List.replicate (c + 1) hz ++ L', hz, r⟩
      = ⟨LI.bk c w, List.replicate c hz ++ L', hz, hz :: r⟩ := by
  rw [List.replicate_succ, List.cons_append]
  rw [li_step sw st (LI.bk (c + 1) w) (by simp) (by simp)
    (hz :: (List.replicate c hz ++ L')) hz r (LI.bk c w) hz Dir.left (liδ_bk_succ sw c w hz)]
  simp only [TM.move] <;> rfl

/-- **回相**：`c` 步把 `c` 格空白从左带到右带，停回段首（左带 `L'`）。 -/
theorem bk_run (st : LI) (sw : ℕ) (w : List ΓH) :
    ∀ (c : ℕ) (L' r : List ΓH),
      (liTM st sw).run c ⟨LI.bk c w, List.replicate c hz ++ L', hz, r⟩
      = ⟨LI.bk 0 w, L', hz, List.replicate c hz ++ r⟩
  | 0, L', r => rfl
  | c + 1, L', r => by
    rw [li_run_succ, bk_step st sw c w L' r, bk_run st sw w c L' (hz :: r)]
    rw [replicate_append_cons, List.replicate_succ, List.cons_append]

/-- 回相收尾：`bk 0 w` 一步进写相（带子不动）。 -/
theorem bk_enter (st : LI) (sw : ℕ) (w : List ΓH) (L' r : List ΓH) :
    (liTM st sw).run 1 ⟨LI.bk 0 w, L', hz, r⟩ = ⟨LI.wr w, L', hz, r⟩ := by
  rw [li_step sw st (LI.bk 0 w) (by simp) (by simp) L' hz r (LI.wr w) hz Dir.stay
    (liδ_bk_zero sw w hz)]
  simp only [TM.move] <;> rfl

/-! ## 3. 写相（`layoutCode`）：把代码词写到固定形状的代码区

`codeWord s = map inpB (codeTail s)`：`codeTail` 是 `CodeOracleRoute.lean:57-66` 的常数尾
（`unary k, unary m, unary d, unary start, unary accept, unary reject, unary blank,
unary inp false, unary inp true, encNats (tableFlat s)`），`map inpB` 把位串搬到 `ΓH`。
**第二段就是 `W = s.m`** —— 与 `WReadTM` 运行期重读的位置（`CodeOracleRoute.lean:48-49`）一致。 -/

/-- 代码词：`codeTail s` 的 `ΓH` 像。 -/
def codeWord (s : SpaceDecider) : List ΓH := (codeTail s).map inpB

/-- 代码区**固定形状**：逐段写出（每段一元 `ho^n hz`），第二段是 `W = s.m`。 -/
theorem codeWord_eq (s : SpaceDecider) :
    codeWord s
      = List.replicate s.k ho ++ hz ::
        (List.replicate s.m ho ++ hz ::
        (List.replicate s.d ho ++ hz ::
        (List.replicate s.M.start.val ho ++ hz ::
        (List.replicate s.M.accept.val ho ++ hz ::
        (List.replicate s.M.reject.val ho ++ hz ::
        (List.replicate s.M.blank.val ho ++ hz ::
        (List.replicate (s.M.inp false).val ho ++ hz ::
        (List.replicate (s.M.inp true).val ho ++ hz ::
          PvsNP.TabTM.segs (tableFlat s))))))))) := by
  simp [codeWord, codeTail, List.map_append, PvsNP.TabTM.map_inpB_unary,
    PvsNP.TabTM.map_inpB_encNats, PvsNP.CodeBits.unary, inpB, List.map_replicate]

/-- 代码区**长度**（每段一元 `n` 贡献 `n+1`，共 9 段，再接表段）。 -/
theorem codeWord_length (s : SpaceDecider) :
    (codeWord s).length
      = s.k + s.m + s.d + s.M.start.val + s.M.accept.val + s.M.reject.val
        + s.M.blank.val + (s.M.inp false).val + (s.M.inp true).val + 9
        + (PvsNP.CodeBits.encNats (tableFlat s)).length := by
  simp [codeWord, codeTail, PvsNP.CodeBits.unary_length, PvsNP.CodeBits.encNats_length,
    List.length_append]
  omega

/-- 代码词非空（第一段 `unary s.k` 至少一格）。 -/
theorem codeWord_ne_nil (s : SpaceDecider) : codeWord s ≠ [] := by
  intro h
  have h1 : (codeWord s).length = 0 := by rw [h]; rfl
  rw [codeWord_length] at h1
  omega

/-- 写相单步（词里还有两个以上符号）：写 `a`、右行。 -/
theorem wr_step_cons (st : LI) (sw : ℕ) (a b : ΓH) (bs L : List ΓH) (m : ℕ) :
    (liTM st sw).run 1 ⟨LI.wr (a :: b :: bs), L, hz, List.replicate m hz⟩
      = ⟨LI.wr (b :: bs), a :: L, hz, List.replicate (m - 1) hz⟩ := by
  rw [li_step sw st (LI.wr (a :: b :: bs)) (by simp) (by simp) L hz (List.replicate m hz)
    (LI.wr (b :: bs)) a Dir.right (liδ_wr_cons sw a b bs hz)]
  cases m with
  | zero => simp only [TM.move] <;> rfl
  | succ j => simp only [TM.move] <;> rfl

/-- 写相最后一步（词只剩一个符号）：写完直接进空间相。 -/
theorem wr_step_single (st : LI) (sw : ℕ) (a : ΓH) (L : List ΓH) (m : ℕ) :
    (liTM st sw).run 1 ⟨LI.wr [a], L, hz, List.replicate m hz⟩
      = ⟨LI.sp sw, a :: L, hz, List.replicate (m - 1) hz⟩ := by
  rw [li_step sw st (LI.wr [a]) (by simp) (by simp) L hz (List.replicate m hz)
    (LI.sp sw) a Dir.right (liδ_wr_single sw a hz)]
  cases m with
  | zero => simp only [TM.move] <;> rfl
  | succ j => simp only [TM.move] <;> rfl

/-- **写相（第 2 件）**：`|w|` 步把非空词 `w` 逐格写上（左带变 `w.reverse ++ L`），
进空间相 `sp sw`；右带缩短 `|w|` 格（写不下由带子自动延伸，截断到 `[]`）。 -/
theorem wr_run (st : LI) (sw : ℕ) (a : ΓH) (as : List ΓH) :
    ∀ (L : List ΓH) (m : ℕ),
      (liTM st sw).run (as.length + 1) ⟨LI.wr (a :: as), L, hz, List.replicate m hz⟩
      = ⟨LI.sp sw, (a :: as).reverse ++ L, hz, List.replicate (m - (as.length + 1)) hz⟩
  | L, m => by
    cases as with
    | nil => exact wr_step_single st sw a L m
    | cons b bs =>
      simp only [List.length_cons]
      rw [li_run_succ, wr_step_cons st sw a b bs L m, wr_run st sw b bs (a :: L) (m - 1)]
      rw [show (m - 1) - (bs.length + 1) = m - ((bs.length + 1) + 1) from by omega]
      simp [List.reverse_cons, List.append_assoc]

/-- **`layoutCode` 整机定理（第 2 件，验收）**：空白代码区 → 代码区写好，
步数 `|codeWord s|`，出口是接受态 `sp 0`（独立写码机取 `sw = 0`）。 -/
theorem layoutCode_run (s : SpaceDecider) (n : ℕ) (L : List ΓH) (m : ℕ) :
    (liTM (LI.wr (codeWord s)) 0).run (codeWord s).length
        ⟨LI.wr (codeWord s), L, hz, List.replicate m hz⟩
      = ⟨LI.sp 0, (codeWord s).reverse ++ L, hz,
          List.replicate (m - (codeWord s).length) hz⟩ := by
  have hne := codeWord_ne_nil s
  cases hcw : codeWord s with
  | nil => exact absurd hcw hne
  | cons a as =>
    simp only [List.length_cons]
    exact wr_run (LI.wr (a :: as)) 0 a as L m

/-- 代码区读法（左→右）：出口左带倒序就是 `codeWord s ++ L`。 -/
theorem layoutCode_tape (s : SpaceDecider) :
    (⟨LI.sp 0, (codeWord s).reverse, hz, []⟩ : Cfg LI ΓH).left.reverse = codeWord s := by
  simp

/-! ## 4. 空间骨架（`layoutSpace`）与主规格（`layoutInput`） -/

/-- `1 + g·W` 格的空白骨架（`W = s.m`，`g` = 圈数）。这就是 `RoundLoop` 入口带的形状：
**格全是 `hz`**（`RoundLoop` 从 `PvsNP.HeadTM3` 取的 `hz` 与这里同一个符号）。 -/
def spaceSkeleton (g W : ℕ) : List ΓH := List.replicate (1 + g * W) hz

/-- 骨架与 `RoundLoop` 用的空白符号**同一个**（`HeadTM3.hz = 0`；`RoundLoop.lean:30` 的 `open`）。 -/
theorem hz_eq_headTM3 : (hz : ΓH) = PvsNP.HeadTM3.hz := rfl

/-- 空间相单步（写 `hz`、右行）。 -/
theorem sp_step (st : LI) (sw k : ℕ) (L : List ΓH) (m : ℕ) :
    (liTM st sw).run 1 ⟨LI.sp (k + 1), L, hz, List.replicate m hz⟩
      = ⟨LI.sp k, hz :: L, hz, List.replicate (m - 1) hz⟩ := by
  rw [li_step sw st (LI.sp (k + 1)) (by simp) (by simp) L hz (List.replicate m hz)
    (LI.sp k) hz Dir.right (liδ_sp_succ sw k hz)]
  cases m with
  | zero => simp only [TM.move] <;> rfl
  | succ j => simp only [TM.move] <;> rfl

/-- **空间骨架（第 3 件）**：`k` 步走过 `k` 格空白，停在接受态 `sp 0`；
左带长出 `replicate k hz`，右带缩短 `k`。 -/
theorem sp_run (st : LI) (sw : ℕ) :
    ∀ (k : ℕ) (L : List ΓH) (m : ℕ),
      (liTM st sw).run k ⟨LI.sp k, L, hz, List.replicate m hz⟩
      = ⟨LI.sp 0, List.replicate k hz ++ L, hz, List.replicate (m - k) hz⟩
  | 0, L, m => rfl
  | k + 1, L, m => by
    rw [li_run_succ, sp_step st sw k L m, sp_run st sw k (hz :: L) (m - 1)]
    rw [show (m - 1) - k = m - (k + 1) from by omega]
    rw [replicate_append_cons, List.replicate_succ, List.cons_append]

/-- `layoutSpace`：走过 `k = 1 + g·W` 格空白即骨架（`sw = k`）。 -/
theorem layoutSpace_run (st : LI) (g W : ℕ) (L : List ΓH) (m : ℕ) :
    (liTM st (1 + g * W)).run (1 + g * W) ⟨LI.sp (1 + g * W), L, hz, List.replicate m hz⟩
      = ⟨LI.sp 0, spaceSkeleton g W ++ L, hz,
          List.replicate (m - (1 + g * W)) hz⟩ :=
  sp_run st (1 + g * W) (1 + g * W) L m

/-- 骨架**逐字**落在带子上（左→右读）：`L.reverse ++ [1+g·W 格 hz] ++ 读头 ++ 余下`。 -/
theorem layoutSpace_band (st : LI) (sw k : ℕ) (L : List ΓH) (m : ℕ) :
    (⟨LI.sp 0, List.replicate k hz ++ L, hz,
        List.replicate (m - k) hz⟩ : Cfg LI ΓH).left.reverse
      = L.reverse ++ List.replicate k hz := by
  simp [List.reverse_append, List.reverse_reverse]

/-- **布局机本体**：入口态 `er |x| → bk |x| → wr (codeWord s)`。 -/
def layoutInput (n sw : ℕ) (s : SpaceDecider) : TM LI ΓH :=
  liTM (LI.er n (LI.bk n (codeWord s))) sw

theorem layoutInput_eq (n sw : ℕ) (s : SpaceDecider) :
    layoutInput n sw s = liTM (LI.er n (LI.bk n (codeWord s))) sw := rfl

/-- **主规格（第 4 件，验收）**：`TM.init x` 出发，
`2|x| + 2 + |codeWord s| + sw` 步后停机（接受态 `sp 0`），出口带形**逐字**：

```
left  = replicate sw hz ++ (codeWord s).reverse     -- 左→右读 = 代码区 ++ sw 格空白
head  = hz
right = replicate (|x| - (|codeWord s| + sw)) hz
```

即：代码区写好（`W = s.m` 在第二段），其后是 `sw` 格空白骨架，读头压在骨架之后。 -/
theorem layoutInput_run (s : SpaceDecider) (sw : ℕ) (x : List Bool) :
    (layoutInput x.length sw s).run (2 * x.length + 2 + (codeWord s).length + sw)
        ((layoutInput x.length sw s).init x)
      = ⟨LI.sp 0, List.replicate sw hz ++ (codeWord s).reverse, hz,
          List.replicate (x.length - ((codeWord s).length + sw)) hz⟩ := by
  rw [layoutInput_eq, li_init]
  rw [show 2 * x.length + 2 + (codeWord s).length + sw
      = x.length + (1 + (x.length + (1 + ((codeWord s).length + sw)))) from by omega]
  rw [TM.run_add (M := liTM (LI.er x.length (LI.bk x.length (codeWord s))) sw) x.length
    (1 + (x.length + (1 + ((codeWord s).length + sw))))]
  rw [er_run (LI.er x.length (LI.bk x.length (codeWord s))) sw (LI.bk x.length (codeWord s))
    x.length [] (x.map inpB), drop_map_inpB, cf_nil]
  rw [TM.run_add (M := liTM (LI.er x.length (LI.bk x.length (codeWord s))) sw) 1
    (x.length + (1 + ((codeWord s).length + sw)))]
  rw [er_enter' (LI.er x.length (LI.bk x.length (codeWord s))) sw
    (LI.bk x.length (codeWord s)) (List.replicate x.length hz ++ [])]
  rw [TM.run_add (M := liTM (LI.er x.length (LI.bk x.length (codeWord s))) sw) x.length
    (1 + ((codeWord s).length + sw))]
  rw [bk_run (LI.er x.length (LI.bk x.length (codeWord s))) sw (codeWord s) x.length [] []]
  rw [TM.run_add (M := liTM (LI.er x.length (LI.bk x.length (codeWord s))) sw) 1
    ((codeWord s).length + sw)]
  rw [bk_enter (LI.er x.length (LI.bk x.length (codeWord s))) sw (codeWord s) []
    (List.replicate x.length hz ++ [])]
  simp only [List.append_nil]
  rw [TM.run_add (M := liTM (LI.er x.length (LI.bk x.length (codeWord s))) sw) (codeWord s).length sw]
  have hne := codeWord_ne_nil s
  cases hcw : codeWord s with
  | nil => exact absurd hcw hne
  | cons a as =>
    simp only [List.length_cons]
    rw [wr_run (LI.er x.length (LI.bk x.length (a :: as))) sw a as [] x.length]
    rw [sp_run (LI.er x.length (LI.bk x.length (a :: as))) sw sw ((a :: as).reverse ++ [])
      (x.length - (as.length + 1))]
    rw [List.append_nil]
    rw [show x.length - ((as.length + 1) + sw) = x.length - (as.length + 1) - sw from by omega]

/-- **步数多项式（第 4 件附）**：`sw = 1 + g·W`、`g ≤ |x|` 时，总步数是 `|x|` 的显式多项式，
系数只依赖机器常数 `W = s.m` 与 `|codeWord s|`。 -/
theorem layoutInput_steps_poly (s : SpaceDecider) (g W : ℕ) (x : List Bool)
    (hg : g ≤ x.length) :
    2 * x.length + 2 + (codeWord s).length + (1 + g * W)
      ≤ (3 + W) * x.length + (3 + (codeWord s).length) := by
  have h : g * W ≤ x.length * W := Nat.mul_le_mul_right W hg
  nlinarith


/-! ## 5. `layoutInput_notHalted`：出口之前不停机（喂 `TM.seq` 用）

用**度量** `rho`：每一非停机步恰好减 1，`sp 0` / `done` 的度量为 0。
主定理说总步数就是 `rho` 的初值，于是 `t < 总步数` 时读到的状态度量 > 0，不可能是
接受态 `sp 0`，也不可能是拒绝态 `done`。 -/

/-- 剩余步数（`sw` 格空白的空间相也算进去）；`sp 0` / `done` = 0。 -/
def rho (sw : ℕ) : LI → ℕ
  | LI.er c next => c + 1 + rho sw next
  | LI.bk c w => c + 1 + (if w = [] then sw + 1 else w.length + sw)
  | LI.wr rest => if rest = [] then sw + 1 else rest.length + sw
  | LI.sp k => k
  | LI.done => 0

/-- 非停机步：`rho` 恰好减 1。 -/
theorem rho_decr (sw : ℕ) (q : LI) (g : ΓH)
    (h1 : q ≠ LI.sp 0) (h2 : q ≠ LI.done) :
    rho sw (liδ sw q g).1 = rho sw q - 1 := by
  cases q with
  | er c next =>
    cases c with
    | zero => simp [liδ, rho]
    | succ c => simp [liδ, rho]
  | bk c w =>
    cases c with
    | zero =>
      by_cases hw : w = []
      · subst hw; simp [liδ, rho]
      · simp [liδ, rho, hw]
    | succ c => simp [liδ, rho]
  | wr rest =>
    cases rest with
    | nil => simp [liδ, rho]
    | cons a as =>
      cases as with
      | nil => simp [liδ, rho]
      | cons b bs => simp [liδ, rho]
  | sp k =>
    cases k with
    | zero => exact absurd rfl h1
    | succ k => simp [liδ, rho]
  | done => exact absurd rfl h2

theorem cf_state (q : LI) (L t : List ΓH) : (cf q L t).state = q := by
  cases t <;> rfl

/-- 非停机时，一步之后的状态就是 `liδ` 的第一分量。 -/
theorem step_state (st0 : LI) (sw : ℕ) (c : Cfg LI ΓH)
    (hnh : ¬(liTM st0 sw).halted c) :
    ((liTM st0 sw).step c).state = (liδ sw c.state c.head).1 := by
  rcases c with ⟨q, l, a, r⟩
  simp only [TM.step, TM.halted, liTM] at hnh ⊢
  cases h : liδ sw q a with
  | mk q' rest =>
    cases rest with
    | mk a' d' =>
      simp only [hnh, ite_false, h]
      cases d' <;> cases l <;> cases r <;> rfl

/-- **度量随步数线性下降**：`t ≤ rho` 时，`t` 步后状态的度量是 `初值 - t`。 -/
theorem run_rho (st : LI) (sw : ℕ) :
    ∀ (t : ℕ) (c : Cfg LI ΓH), t ≤ rho sw c.state →
      rho sw ((liTM st sw).run t c).state = rho sw c.state - t
  | 0, c, _ => rfl
  | t + 1, c, h => by
    rw [TM.run_succ]
    have hIH := run_rho st sw t c (by omega)
    set c' := (liTM st sw).run t c with hc'
    have hpos : 0 < rho sw c'.state := by rw [hIH]; omega
    have h1 : c'.state ≠ LI.sp 0 := by
      intro hx; rw [hx] at hIH; simp [rho] at hIH; omega
    have h2 : c'.state ≠ LI.done := by
      intro hx; rw [hx] at hIH; simp [rho] at hIH; omega
    have hnh : ¬(liTM st sw).halted c' := by
      rintro (hx | hx)
      · exact h1 hx
      · exact h2 hx
    rw [step_state st sw c' hnh]
    rw [rho_decr sw c'.state c'.head h1 h2]
    rw [hIH]
    omega

/-- `rho` 初值 = 主定理的步数。 -/
theorem rho_start (s : SpaceDecider) (sw n : ℕ) :
    rho sw (LI.er n (LI.bk n (codeWord s))) = 2 * n + 2 + (codeWord s).length + sw := by
  simp [rho, codeWord_ne_nil s]
  omega

/-- **`notHalted`（第 4 件附，喂 `TM.seq`）**：出口步数之前，机器一步都没停。 -/
theorem layoutInput_notHalted (s : SpaceDecider) (sw : ℕ) (x : List Bool) (t : ℕ)
    (ht : t < 2 * x.length + 2 + (codeWord s).length + sw) :
    ¬(layoutInput x.length sw s).halted
      ((layoutInput x.length sw s).run t ((layoutInput x.length sw s).init x)) := by
  rw [layoutInput_eq, li_init]
  have h0 : rho sw (LI.er x.length (LI.bk x.length (codeWord s)))
      = 2 * x.length + 2 + (codeWord s).length + sw := rho_start s sw x.length
  set c0 := cf (LI.er x.length (LI.bk x.length (codeWord s))) [] (x.map inpB) with hc0
  have hrun : rho sw ((liTM (LI.er x.length (LI.bk x.length (codeWord s))) sw).run t c0).state
      = 2 * x.length + 2 + (codeWord s).length + sw - t := by
    rw [run_rho _ sw t c0 (by rw [hc0, cf_state, h0]; omega)]
    rw [hc0, cf_state, h0]
  have hne1 : ((liTM (LI.er x.length (LI.bk x.length (codeWord s))) sw).run t c0).state
      ≠ LI.sp 0 := by
    intro hx
    rw [hx] at hrun
    simp [rho] at hrun
    omega
  have hne2 : ((liTM (LI.er x.length (LI.bk x.length (codeWord s))) sw).run t c0).state
      ≠ LI.done := by
    intro hx
    rw [hx] at hrun
    simp [rho] at hrun
    omega
  rintro (hx | hx)
  · exact hne1 hx
  · exact hne2 hx

/-! ## 公理体检 -/

#print axioms PvsNP.LayoutInput.parseInput_spec
#print axioms PvsNP.LayoutInput.layoutCode_run
#print axioms PvsNP.LayoutInput.layoutSpace_run
#print axioms PvsNP.LayoutInput.layoutInput_run
#print axioms PvsNP.LayoutInput.layoutInput_notHalted
#print axioms PvsNP.LayoutInput.rho_decr

end LayoutInput
end PvsNP
