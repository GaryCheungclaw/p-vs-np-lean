import PvsNP.CodeCodec

/-!
# T1：表在带子上的布局（读头层）

`codeBits` 把机器写成一串位：`|S| 0 |len z| 0 z |k| 0 ... |inpT| 0 <表>`。
解释器要查表，第一件事是**读头**：知道这段代码覆盖多少格子、机器有多少状态、
多少符号、表有多少项。因为每段都是 `1^n 0`（`CodeBits.unary`），
这件事不需要任何算术，只要「数到第一个 0」。

本文件交付（全部零 sorry）：

1. `readHeader`：读 `|S|`、`|len z|`、`z` 三段，返回 `(S, z, 剩下)`。
2. `readHeader_append`：只要前缀是这三段，读出来的就是它们。
3. `readHeader_codeBits`：喂真实的 `codeBits` 进去，同样成立。
4. `headerLen` / `headerLen_eq`：头部占多少格。
5. `readEntry` / `readEntry_table`：按线性位置取表项，取到的就是表里那一项。

为什么只要这几条：T2 的查表机是「逐段走」的，每走完一段消掉一个前缀，
消到表段就开始按 `i·m+j` 数项。这几条就是「消前缀」的合法性依据。
-/

namespace PvsNP
namespace Tape

open CodeBits

/-- 代码头部：`|S| 0`、`|len z| 0`、`z` 三段。 -/
def readHeader (bits : List Bool) : Option (ℕ × List Bool × List Bool) :=
  (parseUnary bits).bind (fun p =>
    (parseUnary p.2).bind (fun q =>
      if q.1 ≤ q.2.length then
        some (p.1, q.2.take q.1, q.2.drop q.1)
      else none))

/-- **读头往返（抽象版）**：前缀是 `unary S`、`unary |z|`、`z`，读回来就是它们。 -/
theorem readHeader_append (S : ℕ) (z r : List Bool) :
    readHeader (CodeBits.unary S ++ (CodeBits.unary z.length ++ (z ++ r))) = some (S, z, r) := by
  have h1 : parseUnary (CodeBits.unary S ++ (CodeBits.unary z.length ++ (z ++ r)))
      = some (S, CodeBits.unary z.length ++ (z ++ r)) := parseUnary_unary S _
  have h2 : parseUnary (CodeBits.unary z.length ++ (z ++ r)) = some (z.length, z ++ r) :=
    parseUnary_unary z.length _
  simp only [readHeader, h1, h2, Option.bind_some]
  simp

/-- **读头往返（`codeBits` 版）**：开头三段读回来就是 `S`、`z`，剩下的是机器其余部分。 -/
theorem readHeader_codeBits (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    (readHeader (codeBits s z S)).map (fun p => (p.1, p.2.1)) = some (S, z) := by
  simp only [codeBits, List.append_assoc, readHeader_append, Option.map_some]

/-- 头部长度：`(S+1) + (|z|+1) + |z|`。 -/
def headerLen (S : ℕ) (n : ℕ) : ℕ := (S + 1) + (n + 1) + n

/-- 头部占的格数化成 `S + 2|z| + 2`。 -/
theorem headerLen_eq (S n : ℕ) : headerLen S n = S + 2 * n + 2 := by
  simp [headerLen]; omega

/-- 线性取表项（T2 的语义目标：数格数到第 `i` 项）。 -/
def readEntry (tbl : List (ℕ × ℕ × ℕ)) (i : ℕ) : Option (ℕ × ℕ × ℕ) := tbl[i]?

/-- **取项往返**：位置合法时，取到的就是表里那一项。 -/
theorem readEntry_table (tbl : List (ℕ × ℕ × ℕ)) (i : ℕ) (h : i < tbl.length) :
    readEntry tbl i = some tbl[i] := by
  unfold readEntry
  exact List.getElem?_eq_getElem h

/-- 行主序：`(q, g)` 落在第 `q·m+g` 项。 -/
theorem entry_of_idx {k m q g : ℕ} (hq : q < k) (hg : g < m) :
    q * m + g < k * m :=
  CodeBits.idx_lt hq hg


/-! ## 表段：从带上读回整张表 -/

/-- 头部（A 段）12/12 段：`|S| |len z| z |k| |m| |d| start accept reject blank inpF inpT`。 -/
def headPrefix (s : SpaceDecider) (z : List Bool) (S : ℕ) : List Bool :=
  CodeBits.unary S ++ (CodeBits.unary z.length ++ z) ++ CodeBits.unary s.k
    ++ CodeBits.unary s.m ++ CodeBits.unary s.d
    ++ CodeBits.unary s.M.start.val ++ CodeBits.unary s.M.accept.val
    ++ CodeBits.unary s.M.reject.val ++ CodeBits.unary s.M.blank.val
    ++ CodeBits.unary (s.M.inp false).val ++ CodeBits.unary (s.M.inp true).val

/-- **头部 + 表段**：`codeBits` 正好是 A 段接表段。 -/
theorem codeBits_eq_headPrefix (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    codeBits s z S = headPrefix s z S ++ encNats (tableFlat s) := by
  simp [codeBits, headPrefix, List.append_assoc]

/-- 头部格数。 -/
theorem headPrefix_length (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    (headPrefix s z S).length
      = (S + 1) + (z.length + 1) + z.length
        + (s.k + 1) + (s.m + 1) + (s.d + 1)
        + (s.M.start.val + 1) + (s.M.accept.val + 1) + (s.M.reject.val + 1)
        + (s.M.blank.val + 1) + ((s.M.inp false).val + 1) + ((s.M.inp true).val + 1) := by
  simp [headPrefix, CodeBits.unary_length]
  omega

/-- 跳过整个 A 段。 -/
def dropHead (s : SpaceDecider) (z : List Bool) (S : ℕ) (bits : List Bool) : List Bool :=
  bits.drop (headPrefix s z S).length

/-- **跳头**：`codeBits` 去掉 A 段正好是表段。 -/
theorem dropHead_codeBits (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    dropHead s z S (codeBits s z S) = encNats (tableFlat s) := by
  rw [dropHead, codeBits_eq_headPrefix, List.drop_left]

/-- 读 `k·m` 项（每项三段一元），切成三元组。 -/
def readTable (k m : ℕ) (bits : List Bool) : Option (List (ℕ × ℕ × ℕ)) :=
  (parseNs (3 * (k * m)) bits).map (fun p => chunk3 p.1)

/-- **读表往返（抽象版）**：段数对得上就读回原表，后面的东西原样留着。 -/
theorem readTable_encNats (k m : ℕ) (l : List ℕ) (r : List Bool)
    (hlen : l.length = 3 * (k * m)) :
    readTable k m (encNats l ++ r) = some (chunk3 l) := by
  unfold readTable
  rw [show 3 * (k * m) = l.length from hlen.symm, parseNs_encNats]
  rfl

/-- **读表（`codeBits` 版，T2 的语义目标）**：跳过头、读 `3km` 段，读到的就是 `s` 的表。 -/
theorem readTable_codeBits (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    readTable s.k s.m (dropHead s z S (codeBits s z S)) = some (tableList s) := by
  rw [dropHead_codeBits]
  have h := readTable_encNats s.k s.m (tableFlat s) [] (tableFlat_length s)
  rw [chunk3_tableFlat] at h
  simpa using h


/-! ## 机器尺寸：`k`、`m`、`d` -/

/-- 读 `|k| 0 |m| 0 |d| 0` 三段。 -/
def readMeta (bits : List Bool) : Option (ℕ × ℕ × ℕ) :=
  (CodeBits.parseUnary bits).bind (fun a =>
    (CodeBits.parseUnary a.2).bind (fun b =>
      (CodeBits.parseUnary b.2).map (fun c => (a.1, b.1, c.1))))

/-- **读尺寸往返**：前缀是这三段就读回 `(k, m, d)`。 -/
theorem readMeta_append (k m d : ℕ) (r : List Bool) :
    readMeta (CodeBits.unary k ++ (CodeBits.unary m ++ (CodeBits.unary d ++ r)))
      = some (k, m, d) := by
  unfold readMeta
  rw [CodeBits.parseUnary_unary k (CodeBits.unary m ++ (CodeBits.unary d ++ r))]
  simp only [Option.bind_some]
  rw [CodeBits.parseUnary_unary m (CodeBits.unary d ++ r)]
  simp only [Option.bind_some]
  rw [CodeBits.parseUnary_unary d r]
  rfl

end Tape
end PvsNP

#print axioms PvsNP.Tape.readHeader_append
#print axioms PvsNP.Tape.readHeader_codeBits
#print axioms PvsNP.Tape.readEntry_table
#print axioms PvsNP.Tape.dropHead_codeBits
#print axioms PvsNP.Tape.readTable_codeBits
