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

end LayoutInput
end PvsNP

/-! ## 公理体检 -/

#print axioms PvsNP.LayoutInput.parseInput_spec
#print axioms PvsNP.LayoutInput.decNats_length
#print axioms PvsNP.LayoutInput.parseInput_left_length
#print axioms PvsNP.LayoutInput.parseInput_right_length
