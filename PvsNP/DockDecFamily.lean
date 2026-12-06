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

/-! ## §3 非空实例（`k = 4, m = 2`）：`scanAskTM` 的三次提问 -/

/-- **全空白解码族**（任意 `m`）：`dec` 恒为 `some []`，只有空载荷 `[]` 被标记，
标记格是整条字母表 `finRange m`（空载荷没有首符号，工作带全是空白填充）。 -/
def allDecFin (m : ℕ) : HeadDec (Fin m) where
  dec := fun _ => some []
  mark := fun p => if p = [] then List.finRange m else []
  dec_mark := by
    intro p a ha
    by_cases hp : p = []
    · subst hp
      rfl
    · rw [if_neg hp] at ha
      cases ha

/-- `scanAskTM` 的 `wr` 恒为 `none`，故缓冲从 `[]` 出发永远为空。 -/
theorem scanAsk_buf_nil (t : ℕ) :
    (scanAskTM.orun (fun _ => true) t (scanAskTM.oinit [true, true, true])).buf = [] :=
  orun_buf_nil_of_wr_none scanAskTM (fun _ _ => rfl) _ t _ rfl

/-- **`scanAskTM` 满足 `PayloadAtHead`**：三问的读头是 `1, 1, 0`，缓冲都是 `[]`，
而 `mark [] = finRange 2` 含全部两个符号。 -/
theorem scanAsk_payloadAtHead :
    PayloadAtHead scanAskTM (fun _ => true) [true, true, true] 7 (allDecFin 2) := by
  intro t ht ha
  have hb := scanAsk_buf_nil t
  show (scanAskTM.orun (fun _ => true) t (scanAskTM.oinit [true, true, true])).cfg.head
    ∈ (allDecFin 2).mark
      ((scanAskTM.orun (fun _ => true) t (scanAskTM.oinit [true, true, true])).buf)
  rw [hb]
  show (scanAskTM.orun (fun _ => true) t (scanAskTM.oinit [true, true, true])).cfg.head
    ∈ (if ([] : Payload) = [] then List.finRange 2 else [])
  rw [if_pos rfl]
  exact List.mem_finRange _

/-- **解码等式机检（`scanAskTM`）**：第 1、3、5 步读头 `1, 1, 0` 都被 `allDecFin 2`
解成 `some []`，与缓冲一致。 -/
theorem scanAsk_dec_reading :
    (allDecFin 2).dec
        ((scanAskTM.orun (fun _ => true) 1
          (scanAskTM.oinit [true, true, true])).cfg.head) = some [] ∧
      (allDecFin 2).dec
        ((scanAskTM.orun (fun _ => true) 3
          (scanAskTM.oinit [true, true, true])).cfg.head) = some [] ∧
      (allDecFin 2).dec
        ((scanAskTM.orun (fun _ => true) 5
          (scanAskTM.oinit [true, true, true])).cfg.head) = some [] :=
  ⟨rfl, rfl, rfl⟩

/-- 单行表 `[([], true)]` 对常真 oracle 健全。 -/
theorem cacheSound_single_true :
    CacheSound (fun _ : List Bool => true) [(([] : Payload), true)] := by
  intro k v h
  rw [List.mem_singleton, Prod.mk.injEq] at h
  exact h.2.symm

/-- 单行表覆盖 `scanAskTM` 的三次提问（缓冲全为 `[]`）。 -/
theorem scanAsk_covers :
    TableCovers scanAskTM (fun _ => true) [true, true, true] 7
      [(([] : Payload), true)] := by
  intro t ht ha
  refine ⟨true, ?_⟩
  rw [scanAsk_buf_nil t]
  simp

/-- **切片成立（机检）**：`scanAskTM` 在 `T = 7`、`dec = allDecFin 2`、表 `[([], true)]`
上满足 `AllQueriesTabulated`。 -/
theorem scanAsk_slice_dec :
    AllQueriesTabulated scanAskTM (fun _ => true) [true, true, true] 7
      (allDecFin 2).dec [(([] : Payload), true)] :=
  allQueriesTabulated_of_headDec scanAskTM (fun _ => true) [true, true, true] 7
    (allDecFin 2) [(([] : Payload), true)] cacheSound_single_true
    scanAsk_payloadAtHead scanAsk_covers

/-- **三查询 dock 实例（族版本）**：`k = 4, m = 2`、`p = 7`、`x = [true,true,true]`、
表 `[([], true)]`，主定理直接给出 `DockEq`。 -/
theorem dock_instance_scan3_dec :
    DockEq (fun _ => true)
      (tabSim (decFamily (fun _ m _ _ => allDecFin m))
        (fun _ _ _ _ => [(([] : Payload), true)]))
      4 2 scanAskTM 7 [true, true, true] := by
  refine dock_decFamily (fun _ => true) (fun _ => 0)
    (fun _ m _ _ => allDecFin m) (fun _ _ _ _ => [(([] : Payload), true)])
    4 2 scanAskTM 7 [true, true, true] ?_
  dsimp only
  have h7 : ((7 : ℕ[X]).eval [true, true, true].length) = 7 := by simp
  rw [h7]
  exact ⟨scanAsk_payloadAtHead, cacheSound_single_true, scanAsk_covers, scanAsk_slice.2⟩

/-! ## §4 反例：读头不在载荷上，`dec` 返回 `none` -/

/-- **走位过头的扫描机**（`k = 4, m = 2`）：与 `scanAskTM` 同构，但工作态读到 `1` 时
只右移、不转 `ask`；读到空白 `0` 才转 `ask`。于是提问发生在**空白格**上，读头不在
载荷标记 `[1]` 上。 -/
def scanAskOffTM : OTM (Fin 4) (Fin 2) where
  start := 0
  accept := 2
  reject := 3
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a =>
    if q = (0 : Fin 4) then
      (if a = (1 : Fin 2) then (0, a, Dir.right) else (1, a, Dir.stay))
    else (0, a, Dir.stay)
  ask := 1
  yes := 0
  no := 0
  wr := fun _ _ => none

/-- **只认 `1` 的解码族**：`dec 1 = some []`、`dec 0 = none`；`mark [] = [1]`。
这对「读头停在载荷首符号 `1` 上」的机器是对的，对 `scanAskOffTM` 不是。 -/
def allDecOne : HeadDec (Fin 2) where
  dec := fun a => if a = 1 then some [] else none
  mark := fun p => if p = [] then [1] else []
  dec_mark := by
    intro p a ha
    by_cases hp : p = []
    · subst hp
      rw [if_pos rfl, List.mem_singleton] at ha
      subst ha
      rfl
    · rw [if_neg hp] at ha
      cases ha

/-- `scanAskOffTM` 的缓冲恒为空（`wr` 恒 `none`）。 -/
theorem scanAskOff_buf_nil (t : ℕ) :
    (scanAskOffTM.orun (fun _ => true) t (scanAskOffTM.oinit [true, true, true])).buf = [] :=
  orun_buf_nil_of_wr_none scanAskOffTM (fun _ _ => rfl) _ t _ rfl

/-- **机检读数（一）**：`scanAskOffTM` 第 4 步停在 `ask`。 -/
theorem scanAskOff_state_four :
    (scanAskOffTM.orun (fun _ => true) 4
      (scanAskOffTM.oinit [true, true, true])).cfg.state = scanAskOffTM.ask := by
  decide

/-- **机检读数（二）**：第 4 步读头在空白 `0` 上（不在标记格 `1` 上）。 -/
theorem scanAskOff_head_four :
    (scanAskOffTM.orun (fun _ => true) 4
      (scanAskOffTM.oinit [true, true, true])).cfg.head = (0 : Fin 2) := by
  decide

/-- **`PayloadAtHead` 不成立**：第 4 步在 `ask`，读头 `0`，而 `mark [] = [1]` 不含 `0`。 -/
theorem scanAskOff_not_payloadAtHead :
    ¬ PayloadAtHead scanAskOffTM (fun _ => true) [true, true, true] 7 allDecOne := by
  intro h
  have hm := h 4 (by norm_num) scanAskOff_state_four
  have hb := scanAskOff_buf_nil 4
  rw [hb, scanAskOff_head_four] at hm
  simp [allDecOne] at hm

/-- **解码读数（反例）**：第 4 步读头 `0` 上 `allDecOne.dec` 返回 `none`。 -/
theorem scanAskOff_dec_none :
    allDecOne.dec
      ((scanAskOffTM.orun (fun _ => true) 4
        (scanAskOffTM.oinit [true, true, true])).cfg.head) = none := by
  rw [scanAskOff_head_four]
  show (if (0 : Fin 2) = 1 then some [] else none) = none
  rw [if_neg (by decide)]

/-- **切片失败（对任何表）**：第 4 步在 `ask`，切片第一分量要求
`dec head = some buf`，但左边是 `none`，矛盾。故 `scanAskOffTM` 不可能经
`allQueriesTabulated_of_headDec` 进入 `dock_decFamily`。 -/
theorem scanAskOff_slice_fails (tbl : List (Payload × Bool)) :
    ¬ AllQueriesTabulated scanAskOffTM (fun _ => true) [true, true, true] 7
      allDecOne.dec tbl := by
  intro h
  have h1 := (h 4 (by norm_num) scanAskOff_state_four).1
  rw [scanAskOff_dec_none] at h1
  cases h1

/-- **反例总读数**：第 4 步「状态 `ask` ∧ 读头 `0` ∧ `dec 0 = none` ∧ 缓冲 `[]`」。 -/
theorem scanAskOff_reading :
    (scanAskOffTM.orun (fun _ => true) 4
        (scanAskOffTM.oinit [true, true, true])).cfg.state = scanAskOffTM.ask ∧
      (scanAskOffTM.orun (fun _ => true) 4
        (scanAskOffTM.oinit [true, true, true])).cfg.head = (0 : Fin 2) ∧
      allDecOne.dec
        ((scanAskOffTM.orun (fun _ => true) 4
          (scanAskOffTM.oinit [true, true, true])).cfg.head) = none ∧
      (scanAskOffTM.orun (fun _ => true) 4
        (scanAskOffTM.oinit [true, true, true])).buf = [] :=
  ⟨scanAskOff_state_four, scanAskOff_head_four, scanAskOff_dec_none,
    scanAskOff_buf_nil 4⟩

/-! ## §5 公理审计 -/

#print axioms dec_head_of_payloadAtHead
#print axioms allQueriesTabulated_of_headDec
#print axioms dock_decFamily
#print axioms scanAsk_dec_reading
#print axioms scanAsk_slice_dec
#print axioms dock_instance_scan3_dec
#print axioms scanAskOff_not_payloadAtHead
#print axioms scanAskOff_slice_fails
#print axioms scanAskOff_reading

end OracleSimSpace
end PvsNP
