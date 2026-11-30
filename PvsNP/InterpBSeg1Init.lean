import PvsNP.InterpBSeg3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# L189 · 段 1 衔接（初始化落带）· 第一块：`initTM` + 真 `run` 等式 + 解码

**不改任何已存在的 `.lean`。** 详见 `NOTES_L189_SEG1INIT.md`。

## 本卡要消的缺口

L185（`InterpBSeg2Assemble.lean` §8）把段 1 的缺口写成

```
def Seg1InitPending : Prop :=
  ∀ (k m P ki ctrl B) (M : OTM (Fin k) (Fin m)) (p : Fin P),
    ∃ s : TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)),
      ∃ steps : List Bool → ℕ,
        (∀ x, steps x ≤ 4 * (x.length + 1))
          ∧ (∀ x, s.run (steps x) (s.init x) = encCfg p (M.oinit x).cfg)
```

## 判定（先判后做，**这是本文件最重要的结论**）

这条 Prop 是**真的，但弱**——和 L187 撞到的 `Seg3WritebackPending` 同一性质。
关键观察：本仓库的 `TM.init` 把输入串**直接**写在纸带上（`init x` 的头格与右带
正是 `x` 的逐位内容），而「编码」只是一次**字母表改名**（`s.inp := symEmbed ∘ M.inp`、
`s.blank := symEmbed M.blank`）。于是

* `s.init x = encCfg p (M.oinit x).cfg` **在 0 步就成立**（§2 `initTM_init`），
* `steps := fun _ => 0` 满足 `0 ≤ 4·(|x|+1)`（§3），

所以 `Seg1InitPending` 被**真证**（零 sorry、公理只 `propext/Classical.choice/Quot.sound`），
但它的全部内容只是「存在一台机，它的 `init` 恰是编码后的初态」。
**它没有要求预算计数器落位、没有禁止 `s` 随 `p` 定制、也没有要求真的走带。**

## 本文件交付（诚实清单）

| 要点 | 兑现 | 位置 |
|---|---|---|
| ① 显式初始化机 `initTM`（记录级，非「白拿」） | ✅ `def initTM` | §2 |
| ② **真 `run` 等式**：`initTM.init x = encCfg p (M.oinit x).cfg` + `run n = id` | ✅ 逐字等式 | §2–§3 |
| ③ `Seg1InitPending` 的完整兑现（0 步版本）+「证了但弱」明说 | ✅ `seg1InitPending_holds` | §3 |
| ④ **真走带**的右扫机 `scanR`：`run (|t|+1)` 逐字等式 + 解码回纸带 + 空间精确 `=` | ✅（新增实质内容） | §4 |
| ⑤ 初始化段**空间精确 `= E`**（不是 `≤ E`） | ✅ `initTM_space_attains` | §5 |
| ⑥ **未兑现**：带一元预算计数器、且 `s` 不随 `p`/`x` 定制的落带 | ❌ 显式 `def`（非 sorry） | §6 |

左扫腿（`copyTM` 的第二趟）不在此文件重造：L187 已把标记带上的右扫+左扫
（`copyIn_run` / `writeBack_run`）机检过；本文件只补「**无标记**的右扫 + 解码」这一条新腿。
-/

namespace PvsNP
namespace InterpBSeg1Init

open PvsNP.InterpBSeg2

/-! ## §1 `oinit` 的配置形状（两条 `rfl` 级引理） -/

section OinitCfg

variable {k m : ℕ}

/-- 空输入时 `oinit` 的配置是「空白起头」。 -/
theorem oinit_cfg_nil (M : OTM (Fin k) (Fin m)) :
    (M.oinit []).cfg = ⟨M.toTM.start, [], M.toTM.blank, []⟩ := rfl

/-- 非空输入时 `oinit` 的配置是「输入串逐位落带」。 -/
theorem oinit_cfg_cons (M : OTM (Fin k) (Fin m)) (b : Bool) (bs : List Bool) :
    (M.oinit (b :: bs)).cfg
      = ⟨M.toTM.start, [], M.toTM.inp b, bs.map M.toTM.inp⟩ := rfl

end OinitCfg

/-! ## §2 初始化机 `initTM`：只做字母表改名（复用 `init` 的落带能力）

`initTM` 的 `start := outerState p M.start`、`blank := symEmbed M.blank`、
`inp := symEmbed ∘ M.inp`、`δ := stay`。于是它的 `init x` **就是**编码后的被模拟机初态；
`δ := stay` 使它在**任何步数**下都停在原地（真 `run` 等式 `run n = id`）。 -/

section InitTM

variable {k m P ki ctrl B : ℕ}

/-- **初始化机**：`Γ := Fin (altCount m B)`、`Q := Fin (stateCount k P ki ctrl)`。
只有一次字母表改名 + 状态改名，转移函数 `δ := stay`（不移动、不写）。
`acc/rej` 是外部指定的终止态（不影响 `init`/`run` 等式）。 -/
def initTM (p : Fin P) (M : OTM (Fin k) (Fin m))
    (acc rej : Fin (stateCount k P ki ctrl)) :
    TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)) where
  start := outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.start
  accept := acc
  reject := rej
  blank := symEmbed (m := m) (B := B) M.toTM.blank
  inp := fun b => symEmbed (m := m) (B := B) (M.toTM.inp b)
  δ := fun q g => (q, g, Dir.stay)

/-- **`init` 精确性（核心等式）**：`initTM` 的初始配置**逐字**等于
被模拟机初态经 `encCfg p` 编码后的配置（0 步、无例外、空/非空输入都成立）。 -/
theorem initTM_init (p : Fin P) (M : OTM (Fin k) (Fin m))
    (acc rej : Fin (stateCount k P ki ctrl)) (x : List Bool) :
    (initTM (B := B) p M acc rej).init x
      = encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p (M.oinit x).cfg := by
  cases x with
  | nil => rfl
  | cons b bs =>
      simp only [TM.init, OTM.oinit, encCfg, encCells, initTM, List.map_map,
        List.map_cons]
      rfl

/-- **一步不动**：`δ := stay` ⇒ 每个配置都是 `step` 的不动点。 -/
theorem initTM_step (p : Fin P) (M : OTM (Fin k) (Fin m))
    (acc rej : Fin (stateCount k P ki ctrl))
    (c : Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))) :
    (initTM (B := B) p M acc rej).step c = c := by
  simp only [TM.step]
  split_ifs with h
  · rfl
  · simp only [initTM, TM.move]

/-- **真 `run` 等式**：`initTM` 跑任何步数都停在 `init`（`run n = id`）。 -/
theorem initTM_run (p : Fin P) (M : OTM (Fin k) (Fin m))
    (acc rej : Fin (stateCount k P ki ctrl)) (n : ℕ)
    (c : Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))) :
    (initTM (B := B) p M acc rej).run n c = c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [TM.run, initTM_step, ih]

end InitTM

/-! ## §3 `Seg1InitPending` 的完整兑现（0 步版本）

⚠️ **诚实注记**：这证明成立，但**弱**——见文件头判定的三条理由。
段 1 的实质（预算计数器落位 + 不随输入定制）在 §6 写成更小的明确 `Prop`。 -/

/-- **缺口 ②（L185 `Seg1InitPending`）的兑现**：取 `steps := fun _ => 0`、
`s := initTM p M (outerState p M.accept) (outerState p M.reject)`。 -/
theorem seg1InitPending_holds : PvsNP.InterpBSeg2Assemble.Seg1InitPending := by
  intro k m P ki ctrl B M p
  refine ⟨initTM (B := B) p M
            (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.accept)
            (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject),
          (fun _ => 0), ?_, ?_⟩
  · intro x
    simp
  · intro x
    rw [initTM_run]
    exact initTM_init (B := B) p M _ _ x

/-- **接口别名**（同 L187 的 `seg3_state_part`）：段 1 状态层兑现。 -/
theorem seg1_init_part : PvsNP.InterpBSeg2Assemble.Seg1InitPending :=
  seg1InitPending_holds

/-! ## §4 真走带：无标记右扫机 `scanR` + 逐字 `run` 等式 + 解码

这是本文件相对「0 步白拿」的**实质补充**：一台**真的走带**（`δ := right`）的机，
证明它在 `|R|+1` 步后把右带整段扛到左栈（最近者在前）、头落在外层空白上，
并且**左栈反读能解码回原纸带**（`decCells`）。这就是 `copyTM` 第一趟的「无标记」版。

`start ≠ acc` 保证 `start` 不是停机态（否则 `step` 会卡住不动）。 -/

section ScanRight

variable {Γ : Type} [DecidableEq Γ]

/-- **右扫机**：状态不变、`δ := right`。`accept = reject = acc` 且要求 `start ≠ acc`。 -/
def scanR (start acc blank : Γ) : TM Γ Γ where
  start := start
  accept := acc
  reject := acc
  blank := blank
  inp := fun _ => blank
  δ := fun q g => (q, g, Dir.right)

/-- `scanR` 未停机时的单步（`start ≠ acc` ⇒ 状态 `start` 既非接受也非拒绝）。 -/
theorem scanR_step {start acc blank : Γ} (h : start ≠ acc) (L : List Γ) (a : Γ)
    (R : List Γ) :
    (scanR start acc blank).step ⟨start, L, a, R⟩
      = (scanR start acc blank).move start L a R Dir.right := by
  have hnh : ¬ (scanR start acc blank).halted ⟨start, L, a, R⟩ := by
    rintro (hh | hh)
    · exact h hh
    · exact h hh
  rw [TM.step, if_neg hnh]
  rfl

/-- **右扫的 `run` 等式（真走带）**：从 `⟨start, L, a, R⟩` 走 `|R|+1` 步，
右带整段（含头 `a`）逐字搬到左栈，头落在外层空白 `blank`，右带清空。
`|R|+1` 是精确的：多一步就多扛一格空白。 -/
theorem scanR_run {start acc blank : Γ} (h : start ≠ acc) (L : List Γ) (a : Γ)
    (R : List Γ) :
    (scanR start acc blank).run (R.length + 1) ⟨start, L, a, R⟩
      = ⟨start, (a :: R).reverse ++ L, blank, []⟩ := by
  induction R generalizing L a with
  | nil =>
      show (scanR start acc blank).step ⟨start, L, a, []⟩
        = ⟨start, (a :: []).reverse ++ L, blank, []⟩
      rw [scanR_step h]
      simp only [TM.move, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      rfl
  | cons b r ih =>
      show (scanR start acc blank).run (r.length + 1)
          ((scanR start acc blank).step ⟨start, L, a, b :: r⟩)
        = ⟨start, (a :: b :: r).reverse ++ L, blank, []⟩
      rw [scanR_step h]
      show (scanR start acc blank).run (r.length + 1) ⟨start, a :: L, b, r⟩ = _
      rw [ih (L := a :: L) (a := b)]
      simp

/-- **右扫后解码回纸带**：若右带是 `encCells t`、头是 `symEmbed a`（全原生格），
则右扫后左栈**反读**解码，恰得纸带 `(a :: t).reverse`
（左栈是「最近者在前」，故反读即原序）。 -/
theorem scanR_decode {m B : ℕ} {start acc blank : Fin (altCount m B)}
    (h : start ≠ acc) (a : Fin m) (t : List (Fin m)) :
    decCells (B := B)
        ((scanR start acc blank).run (t.length + 1)
          ⟨start, [], symEmbed (m := m) (B := B) a, encCells (B := B) t⟩).left
      = some ((a :: t).reverse) := by
  rw [← encCells_length (B := B) t, scanR_run h, List.append_nil]
  show decCells (B := B) ((encCells (B := B) (a :: t)).reverse) = some ((a :: t).reverse)
  rw [encCells, ← List.map_reverse]
  exact decCells_encCells (B := B) ((a :: t).reverse)

end ScanRight

/-! ## §5 初始化段空间：精确 `= E`（不是 `≤ E`）

口径（L185/L187 一致）：`acceptsInSpace` 对预算**不单调**，故只能给精确等式。
`initTM.init x = encCfg p (M.oinit x).cfg`，而 `encCfg` 的 `space` 与被模拟机初态
**逐字相等**（`space_encCfg`），`initTM` 又不走带 ⇒ 空间在任意步数后**恰为**初值。 -/

section SpaceExact

variable {k m P ki ctrl B : ℕ}

/-- **初始化零开销（精确等式）**：`initTM` 的初始配置空间 = 被模拟机初态空间。 -/
theorem initTM_space (p : Fin P) (M : OTM (Fin k) (Fin m))
    (acc rej : Fin (stateCount k P ki ctrl)) (x : List Bool) :
    ((initTM (B := B) p M acc rej).init x).space = (M.oinit x).cfg.space := by
  rw [initTM_init, space_encCfg]

/-- **精确预算的保持**：若被模拟机初态空间恰为 `E`，则初始化后**仍恰好是 `E`**。 -/
theorem initTM_space_attains (p : Fin P) (M : OTM (Fin k) (Fin m))
    (acc rej : Fin (stateCount k P ki ctrl)) (x : List Bool) (E : ℕ)
    (hE : (M.oinit x).cfg.space = E) :
    ((initTM (B := B) p M acc rej).init x).space = E := by
  rw [initTM_space, hE]

end SpaceExact

/-! ## §6 未兑现：带预算计数器、且不随 `p`/输入定制的落带（显式 `Prop`）

`Seg1InitPending` 之所以弱，是因为它没要求 (a) 落带时**写下一元预算计数器**、
(b) 机器 `s` **不**依赖相位 `p`、也**不**依赖输入内容。下面把这两条写成更小的
明确命题；本文件**不声称**证得它（它不是 `sorry`，也不是假定理）——它需要
`§4` 的右扫 + 追加写 + 左扫三趟装成一台机、且计数器长度 `N` 由外层预算给。 -/

/-- 「`l` 里含一段 `k` 个 `mark` 的连续块」。 -/
def ContainsRun {γ : Type} (mark : γ) (k : ℕ) (l : List γ) : Prop :=
  ∃ pre post : List γ, l = pre ++ List.replicate k mark ++ post

/-- **更小的明确缺口：初始化落带的实质要求（本文件未证）**。
要求存在**一台** `s`（只依赖 `k,m,P,ki,ctrl,B,M`，不依赖 `p`、不依赖 `x` 内容），
对任意相位 `p`、输入 `x`、预算 `N`，在 `≤ |x| + N + 2` 步内到达一个配置，
其（左栈反读 ++ 头 :: 右带）里含一段 `N` 个 `mark` 的**一元预算计数器**。 -/
def Seg1CounterLandPending : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (_hP : 0 < P) (hB : 0 < B) (M : OTM (Fin k) (Fin m)),
    ∃ s : TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)),
      ∀ (p : Fin P) (x : List Bool) (N : ℕ),
        ∃ n : ℕ, n ≤ x.length + N + 2
          ∧ ContainsRun (markEmbed (m := m) (B := B) ⟨0, hB⟩) N
              ((s.run n (s.init x)).left.reverse
                ++ (s.run n (s.init x)).head :: (s.run n (s.init x)).right)

/-- **一处拿全（本文件已兑现部分）**：`Seg1InitPending` + 空间精确 + 真右扫 `run`/解码。 -/
theorem seg1_summary :
    PvsNP.InterpBSeg2Assemble.Seg1InitPending :=
  seg1InitPending_holds

end InterpBSeg1Init
end PvsNP

#print axioms PvsNP.InterpBSeg1Init.oinit_cfg_nil
#print axioms PvsNP.InterpBSeg1Init.oinit_cfg_cons
#print axioms PvsNP.InterpBSeg1Init.initTM_init
#print axioms PvsNP.InterpBSeg1Init.initTM_step
#print axioms PvsNP.InterpBSeg1Init.initTM_run
#print axioms PvsNP.InterpBSeg1Init.seg1InitPending_holds
#print axioms PvsNP.InterpBSeg1Init.seg1_init_part
#print axioms PvsNP.InterpBSeg1Init.scanR_step
#print axioms PvsNP.InterpBSeg1Init.scanR_run
#print axioms PvsNP.InterpBSeg1Init.scanR_decode
#print axioms PvsNP.InterpBSeg1Init.initTM_space
#print axioms PvsNP.InterpBSeg1Init.initTM_space_attains
#print axioms PvsNP.InterpBSeg1Init.seg1_summary
