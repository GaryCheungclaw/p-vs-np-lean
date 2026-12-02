import PvsNP.Read3EmitRun

/-!
# L7cb · 段 A：真发带机 `emitTM` 的相位、δ 全表、`wf`

上一线（`6c19463`）的硬结论：`read3EmitTM` 的发带只存在于「带面口径」——
`phDone` 上 δ 恒左，段 2 的右走永不发生，段 3 是 0 步自由补带。
本文件开始补一台**真的**会走会写的机器 `emitTM k s`：

* 相位（8 个）：`eBack`（左走找首 `sep`）、`eBackWrite`（改 `start`）、
  `eFwd`（右走找项尾，数分隔）、`eFwdWrite`（在项尾后**插入** `hd`）、
  `eTail`（补尾 `endCfg·cellm s·endSt`）、`eHome`（走回 `start`）、
  `eAcc` / `eRej`（停机）。
* 状态带两个计数：`cnt`（通用计数：左走步数 / 已过分隔数 / 移位子模式 / 尾写下标）、
  `sym`（移位时**携带的符号码**——这就是「插入」与「替换」的区别：写 `hd` 之前
  必须把原格内容右移一格，符号靠状态带走，不能就地覆盖）。
* `eBack` 按已知前缀长 `3(k+1)` 数着左走，**不越界探空**：越过左端会在 `left`
  里多造一格 `blank`，`flat` 就不再等于 `emitFrame` 的带面。

本段只交：相位定义 + δ 全表（含逐相位具体转移的验证引理）+ `wf`。
run 的正确性（B/C 段）留给后续。

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitTM

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Emit (readerExit emitFrame c0 c1 c2 c3 c4 segLeft)

/-- 读机字母表（与 `Read3Emit` 同层）。 -/
abbrev Γ : Type := Option V3Sym

/-! ## 1. 相位 -/

/-- 发带相位。每个相位只干一件事，方向写死在 δ 里。 -/
inductive EPh : Type
  | eBack       -- 左走（数 3(k+1) 步）到首 `sep`
  | eBackWrite  -- 首 `sep` 改写为 `start`
  | eFwd        -- 右走，数分隔找项尾（第 3 个字段的 `sep`）
  | eFwdWrite   -- 项尾后插入 `hd`（先走右端、逐格右移、再写 `hd`）
  | eTail       -- 补尾 `endCfg · cellm s · endSt`
  | eHome       -- 左走回 `start`
  | eAcc        -- 出口（accept）
  | eRej        -- 备用出口（reject）
  deriving DecidableEq, Repr

/-- 机器状态：相位 + 通用计数 + 携带符号码。 -/
structure ES : Type where
  ph : EPh
  cnt : ℕ
  sym : ℕ
  deriving DecidableEq, Repr

/-! ## 2. 符号编号（移位携带用） -/

/-- `Γ` 的编号：`0 = blank`，`1..5 = sep/hd/start/endCfg/endSt`，`6+x = b x`。 -/
def symCode : Γ → ℕ
  | none => 0
  | some (V3Sym.b x) => x + 6
  | some V3Sym.sep => 1
  | some V3Sym.hd => 2
  | some V3Sym.start => 3
  | some V3Sym.endCfg => 4
  | some V3Sym.endSt => 5

/-- `symCode` 的反函数（越界落到 `blank`；本机不会越界）。 -/
def symDec : ℕ → Γ
  | 0 => none
  | 1 => some V3Sym.sep
  | 2 => some V3Sym.hd
  | 3 => some V3Sym.start
  | 4 => some V3Sym.endCfg
  | 5 => some V3Sym.endSt
  | n + 6 => some (V3Sym.b n)

/-- 编号往返：携带的符号原样写回。 -/
theorem symDec_symCode (g : Γ) : symDec (symCode g) = g := by
  cases g with
  | none => rfl
  | some s => cases s <;> rfl

/-! ## 3. 尾部要写的串 -/

/-- 尾串：`endCfg · cellm s · endSt`（`s` 是机器参数，见 `emitTM` 的 `s`）。 -/
def tailList (k s : ℕ) : List Γ :=
  some V3Sym.endCfg :: (PvsNP.Read3Fixed.cellm k s ++ [some V3Sym.endSt])

/-- 尾串按下标取符号（越界给 `blank`）。 -/
def tailGet (k s cnt : ℕ) : Γ := (tailList k s)[cnt]?.getD none

/-! ## 4. δ 全表 -/

/-- **转移函数**（总函数；`k` 是位宽，`s` 是尾部状态码）。 -/
def emitδ (k s : ℕ) (q : ES) (g : Γ) : ES × Γ × Dir :=
  match q.ph with
  | EPh.eBack =>
      -- 数着左走 `3(k+1)` 步；最后一步落到首 `sep` 并转入改写相位
      if q.cnt + 1 < 3 * (k + 1) then
        (⟨EPh.eBack, q.cnt + 1, 0⟩, g, Dir.left)
      else
        (⟨EPh.eBackWrite, 0, 0⟩, g, Dir.left)
  | EPh.eBackWrite =>
      -- 首 `sep` 改写成 `start`，右移进入右扫
      (⟨EPh.eFwd, 0, 0⟩, some V3Sym.start, Dir.right)
  | EPh.eFwd =>
      -- 数分隔：`cnt` = 已过的 `sep` 数；第 3 个 `sep`（cnt = 2）是项尾
      if g = some V3Sym.sep then
        if q.cnt = 2 then
          (⟨EPh.eFwdWrite, 0, 0⟩, g, Dir.right)
        else
          (⟨EPh.eFwd, q.cnt + 1, 0⟩, g, Dir.right)
      else
        (⟨EPh.eFwd, q.cnt, 0⟩, g, Dir.right)
  | EPh.eFwdWrite =>
      -- 插入 `hd`：cnt 是子模式
      -- 0 = 右走到项尾块后的空白；1 = 读符号并携带；2 = 右移一格写回携带符；
      -- 3 = 左移一格；4 = 探左邻（`sep` 即块首，否则继续）；
      -- 5 = 在块首写 `hd`
      match q.cnt with
      | 0 =>
          if g = none then
            (⟨EPh.eFwdWrite, 1, q.sym⟩, g, Dir.left)
          else
            (⟨EPh.eFwdWrite, 0, 0⟩, g, Dir.right)
      | 1 => (⟨EPh.eFwdWrite, 2, symCode g⟩, g, Dir.right)
      | 2 => (⟨EPh.eFwdWrite, 3, q.sym⟩, symDec q.sym, Dir.left)
      | 3 => (⟨EPh.eFwdWrite, 4, q.sym⟩, g, Dir.left)
      | 4 =>
          if g = some V3Sym.sep then
            (⟨EPh.eFwdWrite, 5, q.sym⟩, g, Dir.right)
          else
            (⟨EPh.eFwdWrite, 1, symCode g⟩, g, Dir.stay)
      | 5 => (⟨EPh.eTail, 0, 0⟩, some V3Sym.hd, Dir.right)
      | _ => (⟨EPh.eTail, 0, 0⟩, g, Dir.stay)
  | EPh.eTail =>
      -- 右走到空白后补尾串，写完左移进入回程
      if q.cnt < (tailList k s).length then
        (⟨EPh.eTail, q.cnt + 1, 0⟩, tailGet k s q.cnt, Dir.right)
      else
        (⟨EPh.eHome, 0, 0⟩, g, Dir.left)
  | EPh.eHome =>
      -- 左走回 `start`；`start` 只在带首出现（不越界）
      if g = some V3Sym.start then
        (⟨EPh.eAcc, 0, 0⟩, g, Dir.stay)
      else
        (⟨EPh.eHome, 0, 0⟩, g, Dir.left)
  | EPh.eAcc => (q, g, Dir.stay)
  | EPh.eRej => (q, g, Dir.stay)

/-- **真发带机**：入口在 `eBack`，出口在 `eAcc`。 -/
def emitTM (k s : ℕ) : TM ES Γ where
  start := ⟨EPh.eBack, 0, 0⟩
  accept := ⟨EPh.eAcc, 0, 0⟩
  reject := ⟨EPh.eRej, 0, 0⟩
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := emitδ k s

/-! ## 5. δ 全表验证（逐相位一条具体转移） -/

/-- `eBack`：未到步数上限时左走并加计数。 -/
theorem emitδ_eBack_step (k s cnt : ℕ) (g : Γ) (h : cnt + 1 < 3 * (k + 1)) :
    (emitTM k s).δ ⟨EPh.eBack, cnt, 0⟩ g
      = (⟨EPh.eBack, cnt + 1, 0⟩, g, Dir.left) := by
  simp [emitTM, emitδ, h]

/-- `eBack`：最后一步仍左走，转入改写相位（落点即首 `sep`）。 -/
theorem emitδ_eBack_last (k s cnt : ℕ) (g : Γ) (h : ¬ cnt + 1 < 3 * (k + 1)) :
    (emitTM k s).δ ⟨EPh.eBack, cnt, 0⟩ g
      = (⟨EPh.eBackWrite, 0, 0⟩, g, Dir.left) := by
  simp [emitTM, emitδ, h]

/-- `eBackWrite`：写 `start` 并右移（双向走的第一处「写 + 右」）。 -/
theorem emitδ_eBackWrite (k s : ℕ) (g : Γ) :
    (emitTM k s).δ ⟨EPh.eBackWrite, 0, 0⟩ g
      = (⟨EPh.eFwd, 0, 0⟩, some V3Sym.start, Dir.right) := by
  simp [emitTM, emitδ]

/-- `eFwd`：项尾 `sep`（已过 2 个分隔）⇒ 右移进入插入相位。 -/
theorem emitδ_eFwd_stop (k s : ℕ) :
    (emitTM k s).δ ⟨EPh.eFwd, 2, 0⟩ (some V3Sym.sep)
      = (⟨EPh.eFwdWrite, 0, 0⟩, some V3Sym.sep, Dir.right) := by
  simp [emitTM, emitδ]

/-- `eFwd`：普通 `sep` ⇒ 计数加一继续右走。 -/
theorem emitδ_eFwd_sep (k s cnt : ℕ) (h : cnt ≠ 2) :
    (emitTM k s).δ ⟨EPh.eFwd, cnt, 0⟩ (some V3Sym.sep)
      = (⟨EPh.eFwd, cnt + 1, 0⟩, some V3Sym.sep, Dir.right) := by
  simp [emitTM, emitδ, h]

/-- `eFwdWrite`：读符号并携带（插入的关键一步：符号进状态）。 -/
theorem emitδ_eFwdWrite_carry (k s sym : ℕ) (g : Γ) :
    (emitTM k s).δ ⟨EPh.eFwdWrite, 1, sym⟩ g
      = (⟨EPh.eFwdWrite, 2, symCode g⟩, g, Dir.right) := by
  simp [emitTM, emitδ]

/-- `eFwdWrite`：右移一格把携带符写回（真正「插入」而非「替换」）。 -/
theorem emitδ_eFwdWrite_write (k s sym : ℕ) (g : Γ) :
    (emitTM k s).δ ⟨EPh.eFwdWrite, 2, sym⟩ g
      = (⟨EPh.eFwdWrite, 3, sym⟩, symDec sym, Dir.left) := by
  simp [emitTM, emitδ]

/-- `eFwdWrite`：写完 `hd` 转入补尾（右移）。 -/
theorem emitδ_eFwdWrite_hd (k s sym : ℕ) (g : Γ) :
    (emitTM k s).δ ⟨EPh.eFwdWrite, 5, sym⟩ g
      = (⟨EPh.eTail, 0, 0⟩, some V3Sym.hd, Dir.right) := by
  simp [emitTM, emitδ]

/-- `eTail`：按序写尾串的一格（右移）。 -/
theorem emitδ_eTail_step (k s cnt : ℕ) (g : Γ)
    (h : cnt < (tailList k s).length) :
    (emitTM k s).δ ⟨EPh.eTail, cnt, 0⟩ g
      = (⟨EPh.eTail, cnt + 1, 0⟩, tailGet k s cnt, Dir.right) := by
  simp [emitTM, emitδ, h]

/-- `eTail`：尾串写完 ⇒ 左移回到程。 -/
theorem emitδ_eTail_done (k s cnt : ℕ) (g : Γ)
    (h : ¬ cnt < (tailList k s).length) :
    (emitTM k s).δ ⟨EPh.eTail, cnt, 0⟩ g
      = (⟨EPh.eHome, 0, 0⟩, g, Dir.left) := by
  simp [emitTM, emitδ, h]

/-- `eHome`：见到 `start` ⇒ 进 accept（出口状态）。 -/
theorem emitδ_eHome_stop (k s : ℕ) :
    (emitTM k s).δ ⟨EPh.eHome, 0, 0⟩ (some V3Sym.start)
      = (⟨EPh.eAcc, 0, 0⟩, some V3Sym.start, Dir.stay) := by
  simp [emitTM, emitδ]

/-- `eHome`：非 `start` ⇒ 继续左走。 -/
theorem emitδ_eHome_walk (k s : ℕ) (g : Γ) (h : g ≠ some V3Sym.start) :
    (emitTM k s).δ ⟨EPh.eHome, 0, 0⟩ g
      = (⟨EPh.eHome, 0, 0⟩, g, Dir.left) := by
  simp [emitTM, emitδ, h]

/-! ## 6. `wf`：三个停机状态互异 -/

/-- 良构：`start ≠ accept`、`start ≠ reject`、`accept ≠ reject`。 -/
theorem emitTM_wf (k s : ℕ) :
    (emitTM k s).start ≠ (emitTM k s).accept
      ∧ (emitTM k s).start ≠ (emitTM k s).reject
      ∧ (emitTM k s).accept ≠ (emitTM k s).reject := by
  refine ⟨?_, ?_, ?_⟩
  · show (⟨EPh.eBack, 0, 0⟩ : ES) ≠ ⟨EPh.eAcc, 0, 0⟩
    decide
  · show (⟨EPh.eBack, 0, 0⟩ : ES) ≠ ⟨EPh.eRej, 0, 0⟩
    decide
  · show (⟨EPh.eAcc, 0, 0⟩ : ES) ≠ ⟨EPh.eRej, 0, 0⟩
    decide

/-- 双向走自检：本相位表里确实同时出现 `Dir.left` 与 `Dir.right`
（`eBackWrite` 写 `start` 右移；`eHome` 左移回带首）。 -/
theorem emitTM_two_way (k s : ℕ) :
    (emitTM k s).δ ⟨EPh.eBackWrite, 0, 0⟩ (some V3Sym.sep)
        = (⟨EPh.eFwd, 0, 0⟩, some V3Sym.start, Dir.right)
      ∧ (emitTM k s).δ ⟨EPh.eHome, 0, 0⟩ (some V3Sym.sep)
        = (⟨EPh.eHome, 0, 0⟩, some V3Sym.sep, Dir.left) := by
  constructor
  · simp [emitTM, emitδ]
  · simp [emitTM, emitδ]

#print axioms symDec_symCode
#print axioms emitδ_eBack_step
#print axioms emitδ_eBack_last
#print axioms emitδ_eBackWrite
#print axioms emitδ_eFwd_stop
#print axioms emitδ_eFwd_sep
#print axioms emitδ_eFwdWrite_carry
#print axioms emitδ_eFwdWrite_write
#print axioms emitδ_eFwdWrite_hd
#print axioms emitδ_eTail_step
#print axioms emitδ_eTail_done
#print axioms emitδ_eHome_stop
#print axioms emitδ_eHome_walk
#print axioms emitTM_wf
#print axioms emitTM_two_way

end EmitTM
end PvsNP
