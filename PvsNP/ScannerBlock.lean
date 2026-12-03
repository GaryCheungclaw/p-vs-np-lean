import PvsNP.TuringMachine

/-!
# N34 真扫描机（最小一块 + m 块版）

本文件回应前四条车道反复卡住的同一件事：**造一台真的单带 TM，并把步数写成闭式**。
做法是先把「读一块 → 写一块」压到最小：块宽固定为 `3` 格，
`Option (Fin 2) × Fin 4` 编码成 `tag / payload / sep` 三格。
机器只有 4 个状态、9 个符号（6 个构造子，payload 占 4 个），转移表逐条写死。

两个机器：

* `ScanMhalt`：读一块、改写、**停在该块右端**（第 3 格）。闭式步数 `k = 3`（常数，不是「存在」）。
* `ScanMloop`：同样的块处理，但第 3 格后**右移进入下一块**，用于连续扫 `m` 块。
  闭式步数 `3 * m`（即 `m * k + c0`，`k = 3`、`c0 = 0`）。

块变换是「有无标记取反」：`none ↦ some 0`，`some _ ↦ none`，payload 原样保留。
机器**必须读 tag 才能决定写什么**，所以这不是空转：`#eval` 与定理都钉住了输出块。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件，不改其它文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

noncomputable section

/-! ## §1 机器状态与字母表 -/

/-- 机器状态：读 tag / 读 payload / 接受停机 / 拒绝停机。 -/
inductive ScanQ where
  | readTag | readPay | haltOk | haltBad
  deriving DecidableEq, Repr

/-- 带字母表：空白、三种 tag、payload（`Fin 4`）、块内分隔符。 -/
inductive ScanΓ where
  | blank | tagNone | tagSome0 | tagSome1 | pay (p : Fin 4) | sep
  deriving DecidableEq, Repr

/-- 这个符号是不是一个合法 tag？ -/
def isTag : ScanΓ → Bool
  | .tagNone => true
  | .tagSome0 => true
  | .tagSome1 => true
  | _ => false

/-- 块变换在 tag 上的作用：有无标记取反。 -/
def outTag : ScanΓ → ScanΓ
  | .tagNone => .tagSome0
  | .tagSome0 => .tagNone
  | .tagSome1 => .tagNone
  | _ => .blank

/-! ## §2 单块机器：3 步停机在该块右端 -/

/-- 单块机器的转移表。第 3 格（`sep`）上写回后**停机**（`stay`，头停在第 3 格）。 -/
def deltaHalt : ScanQ → ScanΓ → ScanQ × ScanΓ × Dir
  | .readTag, t =>
      if isTag t then (ScanQ.readPay, outTag t, Dir.right)
      else (ScanQ.haltBad, t, Dir.stay)
  | .readPay, .pay p => (ScanQ.readPay, ScanΓ.pay p, Dir.right)
  | .readPay, .sep => (ScanQ.haltOk, ScanΓ.sep, Dir.stay)
  | .readPay, t => (ScanQ.haltBad, t, Dir.stay)
  | .haltOk, a => (ScanQ.haltOk, a, Dir.stay)
  | .haltBad, a => (ScanQ.haltBad, a, Dir.stay)

/-- 单块扫描机。 -/
def ScanMhalt : TM ScanQ ScanΓ where
  start := .readTag
  accept := .haltOk
  reject := .haltBad
  blank := .blank
  inp := fun b => ScanΓ.pay (if b then 1 else 0)
  δ := deltaHalt

/-- 块：`Option (Fin 2) × Fin 4`。 -/
abbrev Blk := Option (Fin 2) × Fin 4

/-- 块 → tag 符号。 -/
def tagOf : Option (Fin 2) → ScanΓ
  | none => .tagNone
  | some q => if q = 0 then .tagSome0 else .tagSome1

/-- 单块起始格局：头在 tag（第 1 格），右边是 payload 与 `sep`。 -/
def blockCfg (l : List ScanΓ) (b : Blk) : Cfg ScanQ ScanΓ :=
  ⟨ScanQ.readTag, l, tagOf b.1, ScanΓ.pay b.2 :: ScanΓ.sep :: []⟩

/-- 块经机器改写后的 tag。 -/
def outTagOf (b : Blk) : ScanΓ := outTag (tagOf b.1)

/-- 输入的块编码（3 格）。 -/
def encIn (b : Blk) : List ScanΓ := [tagOf b.1, ScanΓ.pay b.2, ScanΓ.sep]

/-- 输出的块编码（3 格，tag 已取反）。 -/
def encOut (b : Blk) : List ScanΓ := [outTagOf b, ScanΓ.pay b.2, ScanΓ.sep]

/-- `tagOf` 永远是合法 tag。 -/
theorem isTag_tagOf (o : Option (Fin 2)) : isTag (tagOf o) = true := by
  cases o with
  | none => rfl
  | some q =>
      unfold tagOf
      by_cases h : q = 0
      · simp [h, isTag]
      · simp [h, isTag]

/-- 合法 tag 上，3 步正好走完一块并停机，头停在第 3 格（`sep`）。 -/
theorem scanBlock_core (l : List ScanΓ) {t : ScanΓ} (ht : isTag t = true) (p : Fin 4) :
    ScanMhalt.run 3 ⟨ScanQ.readTag, l, t, [ScanΓ.pay p, ScanΓ.sep]⟩ =
      ⟨ScanQ.haltOk, ScanΓ.pay p :: outTag t :: l, ScanΓ.sep, []⟩ := by
  cases t <;> simp [isTag] at ht ⊢ <;> rfl

/-- **单块扫描机主定理（闭式步数）**：`k = 3`，不是「存在某个 k」。 -/
theorem scannerBlock_run (l : List ScanΓ) (b : Blk) :
    ScanMhalt.run 3 (blockCfg l b) =
      ⟨ScanQ.haltOk, ScanΓ.pay b.2 :: outTagOf b :: l, ScanΓ.sep, []⟩ := by
  unfold blockCfg outTagOf
  exact scanBlock_core l (isTag_tagOf b.1) b.2

/-! ## §3 `#eval` 实测的具体实例

取 `b = (none, 2)`，即输入块 `[tagNone, pay 2, sep]`。
跑 3 步后实测：

* `state = haltOk`（已停机，且是接受态）
* `left  = [pay 2, tagSome0]`（前两格已改写并落到头部左边）
* `head  = sep`（头正停在该块右端，第 3 格）
* `right = []`

即输出块为 `[tagSome0, pay 2, sep]`：`none` 被改成 `some 0`，payload 保持 `2`。
数字由下面的 `#eval` 直接印出，不靠手推。
-/

#eval (ScanMhalt.run 3 (blockCfg [] (none, (2 : Fin 4)))).state
#eval (ScanMhalt.run 3 (blockCfg [] (none, (2 : Fin 4)))).left
#eval (ScanMhalt.run 3 (blockCfg [] (none, (2 : Fin 4)))).head
#eval (ScanMhalt.run 3 (blockCfg [] (none, (2 : Fin 4)))).right

/-- 同一实例的等式形式（`#eval` 的数字由这条定理钉死）。 -/
theorem scannerBlock_example :
    ScanMhalt.run 3 (blockCfg [] (none, (2 : Fin 4))) =
      ⟨ScanQ.haltOk, [ScanΓ.pay 2, ScanΓ.tagSome0], ScanΓ.sep, []⟩ := by
  decide

/-- 单块机跑完 3 步确实处于停机态（接受态）。 -/
theorem scannerBlock_halted (l : List ScanΓ) (b : Blk) :
    ScanMhalt.halted (ScanMhalt.run 3 (blockCfg l b)) := by
  rw [scannerBlock_run]
  exact Or.inl rfl

/-! ## §4 m 块版：连续扫描，闭式步数 `3 * m` -/

/-- 连续扫描机器的转移表。与单块机的唯一区别：第 3 格后**右移进入下一块**（不停机）。 -/
def deltaLoop : ScanQ → ScanΓ → ScanQ × ScanΓ × Dir
  | .readTag, t =>
      if isTag t then (ScanQ.readPay, outTag t, Dir.right)
      else (ScanQ.haltBad, t, Dir.stay)
  | .readPay, .pay p => (ScanQ.readPay, ScanΓ.pay p, Dir.right)
  | .readPay, .sep => (ScanQ.readTag, ScanΓ.sep, Dir.right)
  | .readPay, t => (ScanQ.haltBad, t, Dir.stay)
  | .haltOk, a => (ScanQ.haltOk, a, Dir.stay)
  | .haltBad, a => (ScanQ.haltBad, a, Dir.stay)

/-- 连续扫描机。 -/
def ScanMloop : TM ScanQ ScanΓ where
  start := .readTag
  accept := .haltOk
  reject := .haltBad
  blank := .blank
  inp := fun b => ScanΓ.pay (if b then 1 else 0)
  δ := deltaLoop

/-- 块串的起始格局：头在头块 tag，其后是各块的 3 格编码。 -/
def tapeOf : List ScanΓ → List Blk → Cfg ScanQ ScanΓ
  | l, [] => ⟨ScanQ.readTag, l, ScanΓ.blank, []⟩
  | l, b :: bs =>
      ⟨ScanQ.readTag, l, tagOf b.1,
        ScanΓ.pay b.2 :: ScanΓ.sep :: (bs.map encIn).flatten⟩

/-- 扫一块后右端若有下一块：3 步，头落到下一块 tag。 -/
theorem scanBlk_cons (l : List ScanΓ) {t : ScanΓ} (ht : isTag t = true)
    (p : Fin 4) (c : ScanΓ) (rest : List ScanΓ) :
    ScanMloop.run 3 ⟨ScanQ.readTag, l, t, ScanΓ.pay p :: ScanΓ.sep :: c :: rest⟩ =
      ⟨ScanQ.readTag, ScanΓ.sep :: ScanΓ.pay p :: outTag t :: l, c, rest⟩ := by
  cases t <;> simp [isTag] at ht ⊢ <;> rfl

/-- 扫一块后右端为空（恰好最后一块）：3 步，头落到空白。 -/
theorem scanBlk_nil (l : List ScanΓ) {t : ScanΓ} (ht : isTag t = true) (p : Fin 4) :
    ScanMloop.run 3 ⟨ScanQ.readTag, l, t, [ScanΓ.pay p, ScanΓ.sep]⟩ =
      ⟨ScanQ.readTag, ScanΓ.sep :: ScanΓ.pay p :: outTag t :: l, ScanΓ.blank, []⟩ := by
  cases t <;> simp [isTag] at ht ⊢ <;> rfl

/-- 辅助定理：扫完 `bs` 的闭式结果（对任意左累加器 `l`）。 -/
theorem scanAll_aux : ∀ (bs : List Blk) (l : List ScanΓ),
    ScanMloop.run (3 * bs.length) (tapeOf l bs) =
      ⟨ScanQ.readTag, (bs.map encOut).flatten.reverse ++ l, ScanΓ.blank, []⟩
  | [], l => rfl
  | b :: bs, l => by
      rw [show 3 * (b :: bs).length = 3 + 3 * bs.length by
        rw [List.length_cons, Nat.mul_succ, Nat.add_comm]]
      rw [TM.run_add]
      have hstep : ScanMloop.run 3 (tapeOf l (b :: bs)) =
          tapeOf (ScanΓ.sep :: ScanΓ.pay b.2 :: outTagOf b :: l) bs := by
        cases bs with
        | nil =>
            simpa [tapeOf, outTagOf, encIn] using
              scanBlk_nil l (isTag_tagOf b.1) b.2
        | cons c cs =>
            simpa [tapeOf, outTagOf, encIn, List.flatten_cons, List.map_cons] using
              scanBlk_cons l (isTag_tagOf b.1) b.2 (tagOf c.1)
                (ScanΓ.pay c.2 :: ScanΓ.sep :: (cs.map encIn).flatten)
      rw [hstep]
      rw [scanAll_aux bs (ScanΓ.sep :: ScanΓ.pay b.2 :: outTagOf b :: l)]
      simp [encOut, outTagOf, List.append_assoc]

/-- **m 块版主定理（闭式步数）**：`run (m * 3 + 0)`，`k = 3`、`c0 = 0`。
`bs` 是 `m` 个块的具体列表。 -/
theorem scannerAll_run (m : ℕ) (bs : List Blk) (hm : bs.length = m) (l : List ScanΓ) :
    ScanMloop.run (m * 3 + 0) (tapeOf l bs) =
      ⟨ScanQ.readTag, (bs.map encOut).flatten.reverse ++ l, ScanΓ.blank, []⟩ := by
  subst hm
  simpa [Nat.mul_comm] using scanAll_aux bs l

/-! ## §5 `#eval`：2 块实例

输入两块：`(none, 1)` 与 `(some 0, 3)`。扫完 2 块共 `3 * 2 = 6` 步。
实测：`state = readTag`（未停机，准备读下一块），`head = blank`（越过最后一格），
`right = []`，`left` 是两块输出编码 `[tagSome0,1,sep]`、`[tagNone,3,sep]` 的逐格逆序。
-/

#eval (ScanMloop.run 6 (tapeOf [] [(none, (1 : Fin 4)), (some (0 : Fin 2), (3 : Fin 4))])).state
#eval (ScanMloop.run 6 (tapeOf [] [(none, (1 : Fin 4)), (some (0 : Fin 2), (3 : Fin 4))])).left
#eval (ScanMloop.run 6 (tapeOf [] [(none, (1 : Fin 4)), (some (0 : Fin 2), (3 : Fin 4))])).head
#eval (ScanMloop.run 6 (tapeOf [] [(none, (1 : Fin 4)), (some (0 : Fin 2), (3 : Fin 4))])).right

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.isTag_tagOf
#print axioms PvsNP.scanBlock_core
#print axioms PvsNP.scannerBlock_run
#print axioms PvsNP.scannerBlock_example
#print axioms PvsNP.scannerBlock_halted
#print axioms PvsNP.scanBlk_cons
#print axioms PvsNP.scanBlk_nil
#print axioms PvsNP.scanAll_aux
#print axioms PvsNP.scannerAll_run
