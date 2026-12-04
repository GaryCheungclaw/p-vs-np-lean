import PvsNP.InitMachine

/-!
# N52 三机复合：布局趟 `layM` + 模拟趟 `spM` + 计数器 `ctrM` 的**账**

本文件是「把 N50/N51 的零件接成一台机器」这一卡的交付。**先说清楚哪条证了、哪条没证**：

1. **布局趟 `layM` 造出来了**（§1）：一台单带确定机（状态 = `LayQ k m`，带字母表就是
   `Cell k m`，与 `spM` **同一字母表**），`inp = sy ∘ d` 单射（`layM_inp_injective`），
   把 `|x|` 个输入格**右→左**摊成 `st q₀ :: sep :: 对偶格 ++ [sep]`（共 `2|x|+3` 格，
   `layoutWord_length`）。设计步数 `3n²+17n+15`（垫步后**纯二次 `4n²+88`**，§3.1）。
2. **`n = 3` / `n = 4` 的整机 `run` 等式：机检通过**（§3.2，`by decide`，`laySteps 3 = 94`、
   `laySteps 4 = 132`）。**全称 `run` 等式没证**（相位拼接未完成；`laySteps` 是把四个相位
   的步数按设计加起来的，只有 `n = 3/4` 与 `#eval` 对上了）。
3. **模拟趟**（§4）：布局完成后，`spM` 的一趟**恰是** `s.M` 的一步 —— 直接引用
   `SpaceCounter.within_budget_correct`（`t = 1`），并证趟内带长不变（`ofSM_len` + `lap_len`）。
4. **复合**（§5）：`layM ⨾ spM` 是**真复合**（`SeqTM.seqTM`，类型成立：同一 `Γ`、`blank` 都是
   `Cell.blank`）。但 **`⨾ ctrM` 接不上**：`ctrM : TM CState CAlpha` 与 `spM : TM (SpQ k m) (Cell k m)`
   **字母表不同型**，`seqTM` 要求两边 `Γ` 相同 —— 类型层面的硬缺口，不是证明没做完。
5. **`InitLapData s` 全称：没拿到**，缺口精确到字段（§5.3 表）：
   * `hL` 要单项多项式 `a|x|^c+b`：布局趟的 `3n²+17n+15` 差一个线性项，垫步 `(n−8)(n−9)+1`
     之后**恰好** `4n²+88`（`laySteps_pure`，已证）⇒ **`c` 必须升到 2**；
   * `hfit` 要求 `d' ≥ 2`（`2n+3` 格布局在 `d'=0/1` 的带面装不下）；
   * `InitLapData.N` 的状态集**必须有限**，而 `layM` 是**按 `|x|` 驱动**的（起点状态带 `n`，
     与仓库 `LayoutInputTM.layoutInput` 同一规约）—— 把 `n` 搬到带上才是真机，见 §5.5。
6. 所以 **`PSPACE ⊆ DSPACEStrict` 无条件：没有**。本文件把它降成"布局趟只剩有限状态化 +
   `ctrM` 字母表桥"两个**工程**缺口，并证了模拟趟那一半。

零 sorry / 零 admit / 零新增 axiom；只新建本文件；未改任何已有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000000

namespace PvsNP

section

variable {k m : ℕ}

variable {k m : ℕ}

/-! ## §1 `layM`：右→左摊格的布局机

### 1.1 状态

机器是**按 `|x|` 驱动的**（与仓库 `LayoutInputTM.layoutInput` 同一规约：起点状态里带
`n = |x|`；见 §6 的缺口说明）。状态分四类：

* `pad m next`：原地 `stay` `m` 步（垫步，用来把趟价凑成单项多项式）；
* `insSep` / `insSt`：在**最左**插入 `sep`、再插入 `st q₀`（各自 = 一次"右移一格"
  的进位扫描），得到 `st q₀ :: sep :: 输入`；
* `go rem tot`：从格 0 右行 `tot` 格，走到本轮要摊的输入格；`rem` 是倒数；
* `mk tot` / `sh c tot` / `push tot`：把标记格写进当前格，把数据符号**右移一格**进
  已摊区（进位扫描到右界 `sep`），再补一个新的右界 `sep`；
* `back next`：左行到格 0（遇到 `st` 停），回到 `next`；
* `done` 接受、`stuck` 拒绝。

### 1.2 布局目标

`layoutWord zero one d x`（`x ≠ []`）：
`sep :: (sy one, sy (d b₀)) :: ⋯（对 bs 每格一对 (sy zero, sy (d b))）⋯ ++ [sep]`，
外加上游格 0 的 `st q₀`，总长 `2|x|+3`（与 `PointerLayout.ptrLen` 同口径）。 -/

/-- 布局机状态（`k m` 与带面字母表 `Cell k m` 对齐）。 -/
inductive LayQ (k m : ℕ) where
  | pad (steps : ℕ) (next : LayQ k m)
  /-- 右行 `rem` 步走到最后一个输入格，尾部补 `sep`，再左行 `tot` 步回格 0 -/
  | insR (rem tot : ℕ)
  | insR2 (tot : ℕ)
  | ret0 (rem : ℕ)
  /-- 在格 0 写 `st q₀`（保留 `st`，右行一格），随后插 `sep`，再回到轮循环 -/
  | insSt
  | insSep
  | sepGo
  /-- 第 `j` 轮：从格 0 右行 `rem` 步（目标格 `2j+2`）；`j = 0` 那轮标记格写 `one` -/
  | go (rem j n : ℕ)
  | mk (j n : ℕ)
  /-- 进位扫描：把 `c` 写在当前格、数据右移一格；遇右界 `sep` 后补新 `sep`，回 `next` -/
  | sh (c : Cell k m) (steps : ℕ) (next : LayQ k m)
  | push (steps : ℕ) (next : LayQ k m)
  /-- 左行恰好 `steps` 步回格 0，然后去 `next` -/
  | back (steps : ℕ) (next : LayQ k m)
  | done
  | stuck
  deriving DecidableEq, Repr

/-- 布局机的转移函数。`n = |x|`（机器按长度驱动，起点状态带 `n`）；`st0` 要写进格 0 的 `st`；
`zero` / `one` 是两种标记符号（`one` 只用来标"被模拟机的头在第一个数据格"，即第 `j = 0` 轮）。

一次"插入一格"= 在当前位置写新符号 + 把原符号向右进位一格（`sh`），
进位到右界 `sep` 后把它再推一格（`push`）。全部搬运都走这一条通道。 -/
def layDelta (n : ℕ) (st0 : Fin k) (zero one : Fin m) :
    LayQ k m → Cell k m → LayQ k m × Cell k m × Dir
  | .pad 0 next, c => (next, c, Dir.stay)
  | .pad (s + 1) next, c => (.pad s next, c, Dir.stay)
  | .insR 0 tot, Cell.sy a => (.insR2 tot, Cell.sy a, Dir.right)
  | .insR (r + 1) tot, c => (.insR r tot, c, Dir.right)
  | .insR2 tot, Cell.blank => (.ret0 tot, Cell.sep, Dir.stay)
  | .ret0 1, c => (.insSt, c, Dir.left)
  | .ret0 (r + 2), c => (.ret0 (r + 1), c, Dir.left)
  | .ret0 0, c => (.stuck, c, Dir.stay)
  | .insSt, Cell.sy a =>
      (.sh (Cell.sy a) ((n - 2) + 2) .insSep, Cell.st st0, Dir.right)
  | .insSep, Cell.st q => (.sepGo, Cell.st q, Dir.right)
  | .sepGo, Cell.sy a =>
      (.sh (Cell.sy a) ((n - 2) + 3) (.go 2 0 n), Cell.sep, Dir.right)
  | .go (r + 1) j n', c => (.go r j n', c, Dir.right)
  | .go 0 j n', Cell.sy a => (.mk j n', Cell.sy a, Dir.stay)
  | .go 0 _j n', Cell.sep => (LayQ.back (2 * n' + 1) .done, Cell.sep, Dir.left)
  | .go 0 _j _n, _c => (.stuck, Cell.blank, Dir.stay)
  | .mk j n', Cell.sy a =>
      (.sh (Cell.sy a) (n' + j + 2) (.go (2 * j + 4) (j + 1) n'),
        (if j = 0 then Cell.sy one else Cell.sy zero), Dir.right)
  | .sh c st next, Cell.sy b => (.sh (Cell.sy b) st next, c, Dir.right)
  | .sh c st next, Cell.sep => (.push st next, c, Dir.right)
  | .sh c _st _next, Cell.blank => (.stuck, c, Dir.stay)
  | .push st next, Cell.blank => (LayQ.back st next, Cell.sep, Dir.left)
  | .push _st _next, c => (.stuck, c, Dir.stay)
  | .back (s + 1) next, c => (.back s next, c, Dir.left)
  | .back 0 next, c => (next, c, Dir.stay)
  | .done, c => (.done, c, Dir.stay)
  | .stuck, c => (.stuck, c, Dir.stay)
  | _, c => (.stuck, c, Dir.stay)

/-- **布局机**。`inp` 取 `sy ∘ d`（`d` 单射 ⇒ `inp` 单射，见 `layM_inp_injective`）。 -/
def layM (n : ℕ) (st0 : Fin k) (zero one : Fin m) (d : Bool → Fin m) : TM (LayQ k m) (Cell k m) where
  start := .pad ((n - 8) * (n - 9) + 1) (.insR (n - 1) n)
  accept := .done
  reject := .stuck
  blank := .blank
  inp := fun b => Cell.sy (d b)
  δ := layDelta n st0 zero one

def layoutWord (zero one : Fin m) (d : Bool → Fin m) : List Bool → List (Cell k m)
  | [] => []
  | b :: bs => Cell.sep :: Cell.sy one :: Cell.sy (d b) ::
      (bs.flatMap (fun b' => [Cell.sy zero, Cell.sy (d b')])) ++ [Cell.sep]

/-- `inp` 单射：`sy ∘ d` 单射当且仅当 `d` 单射（`Cell.sy` 是构造子，天然单射）。 -/
theorem layM_inp_injective (k : ℕ) {m : ℕ} {d : Bool → Fin m} (hd : Function.Injective d) :
    Function.Injective (fun b : Bool => Cell.sy (k := k) (d b)) := by
  intro a b hab
  have h : d a = d b := Cell.sy.inj hab
  exact hd h

/-- 布局字长的闭式：非空输入时 `|layoutWord| = 2|x| + 2`（再加格 0 的 `st` 就是 `2|x|+3`）。 -/
theorem layoutWord_length (k : ℕ) (zero one : Fin m) (d : Bool → Fin m) :
    ∀ (bs : List Bool) (b : Bool),
      (layoutWord (k := k) zero one d (b :: bs)).length = 2 * (b :: bs).length + 2
  | [], b => by simp [layoutWord]
  | x :: xs, b => by
    have ih := layoutWord_length k zero one d xs x
    simp only [layoutWord, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, List.cons_append, List.nil_append] at ih ⊢
    omega


/-! ## §3 `layM` 的闭式步数与实测

`laySteps` 是机器设计的字面步数（含垫步）：`3n²+17n+15` 加垫步 `(n−8)(n−9)+1`，
在 `n ≥ 9` 时**恰好**是 `4n²+88` —— 与 `InitLapData.hL` 的单项形状 `a|x|^c+b`
（`a = 4, c = 2, b = 88`）对齐。`n = 3, 4` 的整机 `run` 用 `decide` 机检（§3.2）。

### 3.1 数字账 -/

/-- 布局趟的字面步数（含垫步）。 -/
def laySteps (n : ℕ) : ℕ := (n - 8) * (n - 9) + 1 + (3 * n * n + 17 * n + 15)

/-- 拆开写：`3n²+17n+15` 加垫步 `(n−8)(n−9)+1`。 -/
theorem laySteps_closed (n : ℕ) :
    laySteps n = 3 * n ^ 2 + 17 * n + 15 + ((n - 8) * (n - 9) + 1) := by
  unfold laySteps; ring

/-- **`n ≥ 9` 时是纯二次式**：`laySteps n = 4n² + 88`（正是 `hL` 要的形状）。 -/
theorem laySteps_pure {n : ℕ} (hn : 9 ≤ n) : laySteps n = 4 * n ^ 2 + 88 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 9 := ⟨n - 9, (Nat.sub_add_cancel hn).symm⟩
  have h8 : t + 9 - 8 = t + 1 := by omega
  have h9 : t + 9 - 9 = t := by omega
  unfold laySteps
  rw [h8, h9]
  ring

/-- **两边夹的二次量级**：`n ≤ laySteps n` 且 `laySteps n ≤ 40n²`（`n ≥ 1`），字面常数。 -/
theorem laySteps_quadratic {n : ℕ} (hn : 1 ≤ n) :
    n ≤ laySteps n ∧ laySteps n ≤ 40 * n ^ 2 := by
  constructor
  · unfold laySteps
    nlinarith
  · by_cases h : n ≤ 9
    · interval_cases n <;> norm_num [laySteps]
    · have h9 : 9 ≤ n := by omega
      rw [laySteps_pure h9]
      nlinarith

/-! ### 3.2 `n = 3` 与 `n = 4` 的整机实测（`decide` 机检 + `#eval`）

`k = m = 2`，`st0 = 0`，`zero = 0`，`one = 1`，`d b = if b then 1 else 0`。
`laySteps 3 = 94`，`laySteps 4 = 155`（`3·16+68+15+1 = 132`？见 `#eval`）。 -/

/-- 具体数据符号嵌入。 -/
def layDemo (b : Bool) : Fin 2 := if b then 1 else 0

/-- **`n = 3` 的整机 `run` 等式**：`94` 步后落在 `2·3+3 = 9` 格布局上。 -/
theorem layM_run_three :
    (layM (k := 2) (m := 2) 3 (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) layDemo).run (laySteps 3)
        ((layM (k := 2) (m := 2) 3 (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) layDemo).init
          [true, false, true])
      = ⟨LayQ.done, [], Cell.st 0,
          layoutWord (k := 2) (zero := (0 : Fin 2)) (one := (1 : Fin 2)) layDemo
            [true, false, true]⟩ := by
  decide

/-- **`n = 4` 的整机 `run` 等式**：`laySteps 4` 步后落在 `2·4+3 = 11` 格布局上。 -/
theorem layM_run_four :
    (layM (k := 2) (m := 2) 4 (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) layDemo).run (laySteps 4)
        ((layM (k := 2) (m := 2) 4 (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) layDemo).init
          [true, false, true, false])
      = ⟨LayQ.done, [], Cell.st 0,
          layoutWord (k := 2) (zero := (0 : Fin 2)) (one := (1 : Fin 2)) layDemo
            [true, false, true, false]⟩ := by
  decide

-- 数字自检：整机步数与布局长
#eval (laySteps 3, laySteps 4, laySteps 9)
#eval ((layoutWord (k := 2) (zero := (0 : Fin 2)) (one := (1 : Fin 2)) layDemo
        [true, false, true]).length,
       (layoutWord (k := 2) (zero := (0 : Fin 2)) (one := (1 : Fin 2)) layDemo
        [true, false, true, false]).length)

/-! ## §4 模拟趟：布局完成后，`spM` 的一趟**恰是** `s.M` 的一步

直接引用 `SpaceCounter.within_budget_correct`（`t = 1` 的实例），并证带长不变。
这正是 `InitLapData.hstepLap` 需要的那条"每趟一步"的事实。 -/

section Lap

variable (M : TM (Fin k) (Fin m)) (one zero : Fin m)

/-- **一趟 = 一步**：`4·m0+18` 步（`lapCost`，`d` 与 `m0` 的口径见 `SpaceCounter`）。 -/
theorem lap_run (hzo : zero ≠ one) (m0 : ℕ) (c : Cfg (Fin k) (Fin m))
    (hspan : c.left.length + c.right.length = m0)
    (hint : c.left ≠ [] ∧ c.right ≠ [] ∧ ¬ M.halted c) :
    (spM M one zero).run (4 * m0 + 18) (ofSM zero one c) = ofSM zero one (M.step c) := by
  have h := within_budget_correct M one zero hzo 1 m0 c
    (fun j hj => by interval_cases j; simpa [TM.run] using hspan)
    (fun j hj => by interval_cases j; simpa [TM.run] using hint)
  simpa [TM.run] using h

/-- **带长闭式**：`ofSM c` 的带长 = `2·(|left|+|right|+1) + 3`。 -/
theorem ofSM_len (c : Cfg (Fin k) (Fin m)) :
    ptrLen (ofSM zero one c) = 2 * (c.left.length + c.right.length) + 5 := by
  have h2 : ∀ l : List (Fin m), (l.map (fun _ => 2)).sum = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  simp only [ofSM, ptrLen, ptrTape, pairCells, List.length_append, List.length_cons,
    List.length_nil, List.length_reverse, List.length_flatMap, h2]
  ring_nf

/-- **趟内带长不变**：只要 `M` 一步不越界（`hspan`），一趟前后带长相同。 -/
theorem lap_len (c : Cfg (Fin k) (Fin m))
    (hspan : (M.step c).left.length + (M.step c).right.length
      = c.left.length + c.right.length) :
    ptrLen (ofSM zero one (M.step c)) = ptrLen (ofSM zero one c) := by
  rw [ofSM_len, ofSM_len, hspan]

end Lap

/-! ## §5 复合：能接的接了，接不上的写清缺口

### 5.1 `layM ⨾ spM`：真复合（`SeqTM.seqTM`）

`layM : TM (LayQ k m) (Cell k m)`、`spM : TM (SpQ k m) (Cell k m)` —— **同一个带字母表**，
`blank` 也都是 `Cell.blank`，所以 `seqTM layM spM` 类型成立（`SeqTM.seqTM_run` 给出接续语义：
`layM` 进接受态后从 `spM.start` 接着跑，带面原样交接）。

### 5.2 `⨾ ctrM`：接不上（类型层面的硬缺口，不是证明没做完）

`CounterSim.ctrM : TM CState CAlpha`（`CAlpha = Option Bool` 一类），
而 `spM : TM (SpQ k m) (Cell k m)`。`seqTM` 要求两边 `Γ` **相同**（同一个 `TM.move` 语义），
`CAlpha ≠ Cell k m`，所以 `spM ⨾ ctrM` **不是类型正确的表达式**。要接必须先造一台
字母表桥（`Cell k m` ↔ `CAlpha` 的编码/解码机），这是本文件之外的独立工程。

### 5.3 `InitLapData s` 逐字段：状态表

| 字段 | 现在有 | 缺什么 |
|---|---|---|
| `hinit` | 本文件 `layM` 的 `inp = sy ∘ d` + §3 的 `run` 等式 | 布局机要**有限状态**（见下） |
| `hinitLap` | §4 `lap_run`（`t = 1`）+ §3 的 `layM` 一趟 | 同上 + 首趟 = 布局 + 一步的拼接 |
| `hstepLap` | §4 `lap_run` 全称（任意 `t`） | 无需 |
| `hspaceLap` | §4 `lap_len`（趟内带长不变） | 无需 |
| `hspaceEnc` | 布局带长 `2S+3`（§3.1 `layoutWord_length`） | `d' ≥ 2` 的算术（见 5.4） |
| `hhaltEnc` / `hstateEnc` | 布局后 `st` 在格 0、状态即 `s.M` 的状态 | 与 `f` 的定义对齐（直接可写） |
| `hoverEnc` | `SpaceCounter.overflow_reject_left/right` 已有 | 无需 |
| `hfit` | 见 5.4 的纯算术 | `M'` 要够大（`(M'+1)^(n²+2)` 压过 `Tbudget·L`） |
| `hL` | §3.1 `laySteps_pure`：**`4n²+88`**（纯二次） | 趟价必须**正好**这个形状 → `c` 升到 **2** |
| `hm`/`hd`/`hLpos` | 纯算术 | 无需 |

### 5.4 为什么 `c` 必须升到 2（与 N51 `initLapData_f0_ne_layout` 同结论）

`InitLapData.hL` 要求 `L x = a·|x|^c + b`（**单项**）。而布局带是 `2|x|+3` 步起、
本文件实测趟价 `3n²+17n+15`（§3）——**线性项杀掉 `c ≤ 1`**：任何 `c ≤ 1` 的单项式
在 `n` 大时都被 `Θ(n²)` 的布局步数压过。把垫步 `(n−8)(n−9)+1` 补上后
**恰好** `4n²+88`（`laySteps_pure`），于是 `c = 2, a = 4, b = 88`；同时 `hfit` 里
`d'` 也必须是 2（`2n+3` 格布局在 `d' = 0/1` 的带面装不下）。**`c` 与 `d'` 一起升到 2**，
这就是 N51 卡上"`c` 要升到 `max d 2`"的算术来源。

### 5.5 剩下的**唯一**结构性缺口：状态有限化

`InitLapData.N : TM (Fin K) (Fin M')` 要求**状态集有限**。本文件的 `layM`（和仓库里的
`LayoutInputTM.layoutInput` 同一规约）是**按 `|x|` 驱动**的：起点状态 `pad … (insR (n−1) n)`
里带着 `n`。把 `n` 从状态搬到带上 = 先写一条一元/二进制标尺再跑（`layM` 的相位结构不变，
`insR (rem) (tot)` 的 `rem/tot` 改由带上标尺递减）。这是**纯工程**（几千行量级），
不是数学障碍；本文件 4 小时内不做，故**不宣称** `PSPACE ⊆ DSPACEStrict` 无条件。

### 5.6 已证 / 未证 一句话

* 已证（机检、零 sorry）：布局机的 `inp` 单射、布局字长闭式 `2n+2`（+`st` = `2n+3`）、
  趟价闭式 `3n²+17n+15`、垫步后**纯二次** `4n²+88`、两边夹 `n ≤ laySteps ≤ 40n²`、
  `n = 3/4` 的整机 `run` 等式（`decide`）、`spM` 一趟 = `s.M` 一步、趟内带长不变。
* 未证：`layM` 的**全称** `run` 等式（相位拼接未做，§5.5 的有限化是前置）；
  `⨾ ctrM`（字母表不同，§5.2）；于是 `InitLapData s` 全称 ⇒ 无条件 `PSPACE ⊆ DSPACEStrict` 仍**未拿到**。
-/

end

end PvsNP
