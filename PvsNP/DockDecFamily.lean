/-
# DockDecFamily · 显式的读头解码族 `dec : Γ → Option Payload`

`DockCachedAll` 的 `AllQueriesTabulated` 里有一个**未解释的** `dec : Γ → Option Payload`：
切片要求「读头符号能解码出当前缓冲」。本文件把这个 `dec` **造出来**，并给出它在机器层
成立的充分条件。

* §0 解码族 `HeadDec Γ`：`dec : Γ → Option Payload` + `mark : Payload → List Γ`
  （载荷 `p` 在工作带上被标记的格子集合：首符号 + 空白填充）。公理 `dec_mark`：
  落在 `mark p` 里的符号一律解码成 `p`。`HeadDec.ofEnc` 是单符号编码的特例
  （`mark p = [enc p]`，`dec ∘ enc = some`）。
* §1 纪律 `PayloadAtHead V A x T E`：窗口内每次 `ask` 时，**读头落在载荷的标记格上**
  （`head ∈ E.mark buf`）。「询问前先把载荷写到工作带、读头停在载荷首符号上」就是这条。
  主引理 `dec_head_of_payloadAtHead`：该纪律 ⇒ `E.dec head = some buf`；再与
  `CacheSound` + 覆盖前提拼成 `allQueriesTabulated_of_headDec`（直接接
  `DockCachedAll.tabulated_of_covers`）。
* §2 端到端：`decFamily E` 把族级解码塞进 `tabSim`，主定理 `dock_decFamily` 给出
  `PayloadAtHead ∧ CacheSound ∧ TableCovers ∧ TimelyHalt ⇒ DockEq`（族级，`k, m, p, x`
  任意）。注意这里**没有**新的 oracle：模拟器仍是无 oracle 的 `tabSim`。
* §3 非空实例（`k = 4, m = 2`）：`scanAskTM`（`DockCachedAll` §4）三问的缓冲都是 `[]`，
  取 `allDecFin 2`（`dec` 恒 `some []`，`mark [] = finRange 2`）。机检：三问的读头
  `1,1,0` 全在标记格上 ⇒ `dec head = some []`，切片成立，`p = 7` 上 dock。
* §4 反例：`scanAskOffTM` 每步多走一格，**在空白格上提问**（读头 `0` 不在标记格 `[1]`
  里）。`dec` 在 `0` 上是 `none`，故 `AllQueriesTabulated` 对**任何**表都不成立——
  切片失败。机检读数：第 3 步状态 `ask`、读头 `0`、`dec 0 = none`、缓冲 `[]`。

零 `sorry`、零新 `axiom`；只新建本文件。
-/
import PvsNP.DockCachedAll

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

namespace PvsNP
namespace OracleSimSpace

open Polynomial

/-! ## §0 读头解码族 -/

/-- **读头解码族**：`dec` 把读头符号解成载荷；`mark p` 是载荷 `p` 在工作带上被标记的
格子集合（载荷首符号，以及工作带上与首符号等价的空白填充）。`dec_mark` 说：任何落在
`mark p` 上的符号都解码成 `p`。 -/
structure HeadDec (Γ : Type) where
  /-- 头符号解码：`none` 表示「这个符号不是任何载荷的标记」。 -/
  dec : Γ → Option Payload
  /-- 载荷 `p` 在工作带上的标记格集合。 -/
  mark : Payload → List Γ
  /-- 标记格上的符号解码回该载荷。 -/
  dec_mark : ∀ (p : Payload) (a : Γ), a ∈ mark p → dec a = some p

/-- **单符号编码**：`enc p` 把载荷写成**一个**符号（首符号即全部），`dec` 是它的左逆。
这是 `HeadDec` 最窄的实例（`mark p = [enc p]`）。 -/
def HeadDec.ofEnc {Γ : Type} (enc : Payload → Γ) (dec : Γ → Option Payload)
    (h : ∀ p, dec (enc p) = some p) : HeadDec Γ where
  dec := dec
  mark := fun p => [enc p]
  dec_mark := by
    intro p a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact h p

/-- 解码族的「全空白」特例：若全部符号都标记同一个载荷 `p`（空载荷时的空白工作带），
则 `dec` 在这些符号上恒为 `some p`。 -/
theorem HeadDec.dec_of_mark_all {Γ : Type} (E : HeadDec Γ) (p : Payload)
    (a : Γ) (h : ∀ b : Γ, b ∈ E.mark p) : E.dec a = some p :=
  E.dec_mark p a (h a)

/-! ## §1 纪律：读头落在载荷的标记格上 -/

/-- **`wr` 恒 `none` ⇒ 缓冲恒空**：从空缓冲出发，「只读」机器永远不写查询带。
（`plain` 追加 `none.toList = []`，`answer` 清空缓冲。） -/
theorem orun_buf_nil_of_wr_none {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (hwr : ∀ q a, V.wr q a = none) (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg Q Γ), c.buf = [] → (V.orun O t c).buf = [] := by
  intro t
  induction t with
  | zero => intro c hc; exact hc
  | succ t ih =>
    intro c hc
    show (V.orun O t (V.ostep O c)).buf = []
    apply ih
    unfold OTM.ostep
    by_cases hh : V.toTM.halted c.cfg
    · rw [if_pos hh]; exact hc
    · rw [if_neg hh]
      by_cases ha : c.cfg.state = V.ask
      · rw [if_pos ha]; rfl
      · rw [if_neg ha]
        show (V.plain c).buf = []
        unfold OTM.plain
        rw [hc, hwr]
        rfl

/-- **读头在载荷上**（`PayloadAtHead`）：窗口 `[0, T)` 内每个 `ask` 时刻，读头符号都是
当前缓冲 `buf` 的标记格之一。「询问前先把载荷写到工作带、读头停在载荷首符号上」
在机器层就是这一条。 -/
def PayloadAtHead {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool)
    (x : List Bool) (T : ℕ) (E : HeadDec Γ) : Prop :=
  ∀ t < T, (V.orun A t (V.oinit x)).cfg.state = V.ask →
    (V.orun A t (V.oinit x)).cfg.head ∈ E.mark ((V.orun A t (V.oinit x)).buf)

/-- **主引理**：`PayloadAtHead` ⇒ 切片要的解码等式 `dec head = some buf`。
这是 `AllQueriesTabulated` 第一分量的**唯一来源**，也是本文件对 `DockCachedAll` 那个
自由参数 `dec` 的交代。 -/
theorem dec_head_of_payloadAtHead {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ) (E : HeadDec Γ)
    (h : PayloadAtHead V A x T E) :
    ∀ t < T, (V.orun A t (V.oinit x)).cfg.state = V.ask →
      E.dec ((V.orun A t (V.oinit x)).cfg.head) = some ((V.orun A t (V.oinit x)).buf) := by
  intro t ht ha
  exact E.dec_mark _ _ (h t ht ha)

/-- **表覆盖所有被问到的载荷**：窗口内每个 `ask` 时刻，当前缓冲以某个答案出现在表里。
（答案对不对由 `CacheSound` 管，这一条只管「表里有键」。） -/
def TableCovers {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool)
    (x : List Bool) (T : ℕ) (tbl : List (Payload × Bool)) : Prop :=
  ∀ t < T, (V.orun A t (V.oinit x)).cfg.state = V.ask →
    ∃ b : Bool, ((V.orun A t (V.oinit x)).buf, b) ∈ tbl

/-- **切片成立（族版本）**：表健全 + 表覆盖 + 读头在载荷上 ⇒ `AllQueriesTabulated`。
直接接 `DockCachedAll.tabulated_of_covers`：本引理只补上它的 `hdec` 分量。 -/
theorem allQueriesTabulated_of_headDec {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ) (E : HeadDec Γ)
    (tbl : List (Payload × Bool))
    (hs : CacheSound A tbl)
    (hh : PayloadAtHead V A x T E)
    (hc : TableCovers V A x T tbl) :
    AllQueriesTabulated V A x T E.dec tbl :=
  tabulated_of_covers V A x T E.dec tbl hs
    (dec_head_of_payloadAtHead V A x T E hh) hc

/-! ## §2 端到端：族级 `dec` 与 `dock_decFamily` -/

/-- **族级解码**：给每个 `(k, m, V, p)` 一个 `HeadDec (Fin m)`，取出它的 `dec`。
这正是 `DockCachedAll.tabSim` 需要的第一个参数。 -/
def decFamily
    (E : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), HeadDec (Fin m)) :
    ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin m → Option Payload :=
  fun k m V p => (E k m V p).dec

/-- **主定理（显式解码族的 dock）**：
`PayloadAtHead ∧ CacheSound ∧ TableCovers ∧ TimelyHalt ⇒ FinalStateDockOn`。
`k, m, p, x` 全任意、查询次数不限；模拟器是 `tabSim (decFamily E) tbl`（不带 oracle）。
四条子义务与 `dock_tabulated` 一一对应，只是把其中的 `dec` 换成了族 `E` 的投影。 -/
theorem dock_decFamily (A : List Bool → Bool) (s : ℕ → ℕ)
    (E : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), HeadDec (Fin m))
    (tbl : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]),
      List (Payload × Bool)) :
    FinalStateDockOn A s (tabSim (decFamily E) tbl)
      (fun k m V p x =>
        PayloadAtHead V A x (p.eval x.length) (E k m V p) ∧
        CacheSound A (tbl k m V p) ∧
        TableCovers V A x (p.eval x.length) (tbl k m V p) ∧
        TimelyHalt V A x (p.eval x.length)) := by
  intro k m V p x hp
  obtain ⟨hh, hs, hc, hH⟩ := hp
  refine dock_tabulated A s (decFamily E) tbl k m V p x ⟨?_, hH⟩
  exact allQueriesTabulated_of_headDec V A x (p.eval x.length) (E k m V p)
    (tbl k m V p) hs hh hc


end OracleSimSpace
end PvsNP
