import PvsNP.ExactPrinter
import PvsNP.CodeEmit
import PvsNP.OCatGood
import PvsNP.RunSafe

/-!
# L21：里程表式（odometer）`n^d` 发位机

`ExactBlockDn.lean` 的相位表有 5 处语义缺陷（见 `../NOTES_L17_BLOCKDN_SIMREVIEW.md`），
实测只发 `n + d - 1` 个记号、步数对 `n` 线性 ⇒ `d ≥ 2` 不可能。本文件**另起一台**
机器，采用复核 §7 推荐的**里程表（odometer）**结构：

## 带形

```
cC  1^{d-1}  cH   S  cH  B₂  cH  B₃ ... cH  B_d  ␣
```

* `cC`：最左锚点；`1^{d-1}`：**预算块**（每复制一块消耗一格）；
* `cH` + `1^n`：每一块（`S` 是第一块，即输入的 `n` 格被改写成 `1^n`）；
* 块的值 = 左侧 `cX` 的个数（`X^k 1^{n-k}`，`k ∈ {0,…,n-1}` 是静止状态）。

## 里程表语义

一次 tick = 「给最不显著的非满块加一」：`O1` 右扫跳过 `X`，在第一个 `1` 写 `X`；
`O2` 看下一格决定：`1` ⇒ **停住**（发一个 `true`），`cH` ⇒ **进位**（复位本块、
进右邻块，不发），空白 ⇒ **绕回**（全计数器走完，发一个 `true` 并收尾）。
于是 tick 数 = `n^d`：块 1 每 `n` tick 进位一次，块 `k` 每 `n^k` tick 进位一次。

## 相位表（与 `d` 无关；只有两条链依赖 `d`）

| 状态 | 名字 | 动作 |
|---|---|---|
| 0 | `oQ0` START | 空输入 → 空支；否则发 `true` 右移 |
| 1 | `oQ1` | 第一遍扫描：发 `true`；空白 → 发 `false` |
| 2,3 | `oQ2,oQ3` | 回卷到左端空白 |
| 4 | `oQ4` | 右移一格（进第一格） |
| 5 | `oQ5` | 第二遍首格：发 `bitOf`、写 `c1` |
| 6 | `oQ6` | 第二遍扫描：发 `bitOf`、写 `c1`；空白 → 停止 |
| 7,8 | `oQ7,oQ8` | 回卷到左端空白 |
| 9 | `oQ9` | 在左端空白写 `cH`，进预算链 |
| `30+i` | 预算链 | 写 `c1` 左移；最后一格写 `cC` 右移进 `oQ17` |
| 10 | `oQ10` C1 | 找一个未标记的源格：`X` 右移；`1` → 标 `X` 进 `oQ11`；`cH` → 复制完 |
| 11 | `oQ11` C2 | 右行到写前沿，写 `c1` |
| 12 | `oQ12` C3 | 左行到 `cC` |
| 13 | `oQ13` C4a | 右移一格进 `oQ15` |
| 14 | `oQ14` C4b | 右移一格进 `oQ24` |
| 15 | `oQ15` C6 | 跨预算块与锚点 `cH`，落到源首格 |
| 16 | `oQ16` CU | 左行把源块的 `X` 擦回 `1`；锚点 `cH` → `oQ17` |
| 17 | `oQ17` CB | 消耗一格预算（`1`→`X`）→ `oQ18`；`X` 左移；`cC` → 退出到里程表 |
| 18 | `oQ18` CD | 右行到写前沿，写 `cH`（新块的开头） |
| 19 | `oQ19` CD2 | 左行到 `cC` |
| 20 | `oQ20` O1 | 里程表扫描：`X` 右移；`1` → 写 `X` 进 `O2`；`cH` → 复位进位 |
| 21 | `oQ21` O2 | 下一格 `1` ⇒ 发 `true` 回起始；`cH` ⇒ 进位；空白 ⇒ 绕回 |
| 22 | `oQ22` O3 | 左行把整块 `X` 复位成 `1` |
| 23 | `oQ23` O4 | 右行跨过复位块，进右邻块 |
| 24 | `oQ24` O5 | 右行跨预算块回块 1 首格 |
| 25 | `oQ25` OB | 左行到 `cC` |
| 26,27,28 | ASK/ACC/REJ | 询问/接受/拒绝 |
| `30+d+j` | 空支链 | 发 `d` 个 `true`（`x = []` 与收尾共用） |
| 29 | `oQ29` | 发最后一个 `false` 后进 ASK |

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP

/-! ## §1 状态空间与相位常量 -/

/-- 状态总数：30 个常量相位 + 两条长 `d` 的链（+1 个空位让 `d = 0` 也有定义）。 -/
def odoQ (d : ℕ) : ℕ := 2 * d + 31

/-- 预算链第 `i` 格（`i < d`）。 -/
def bud (d i : ℕ) (h : i < d) : Fin (2 * d + 31) := ⟨30 + i, by omega⟩

/-- 空支链第 `j` 格（`j < d`）。 -/
def emp (d j : ℕ) (h : j < d) : Fin (2 * d + 31) := ⟨30 + d + j, by omega⟩

/-- 预算链起点（`d = 0` 时也合法，只是不可达）。 -/
def bud0 (d : ℕ) : Fin (2 * d + 31) := ⟨30, by omega⟩

/-- 空支链起点（`d = 0` 时也合法，只是不可达）。 -/
def emp0 (d : ℕ) : Fin (2 * d + 31) := ⟨30 + d, by omega⟩

def oQ0 (d : ℕ) : Fin (2 * d + 31) := ⟨0, by omega⟩
def oQ1 (d : ℕ) : Fin (2 * d + 31) := ⟨1, by omega⟩
def oQ2 (d : ℕ) : Fin (2 * d + 31) := ⟨2, by omega⟩
def oQ3 (d : ℕ) : Fin (2 * d + 31) := ⟨3, by omega⟩
def oQ4 (d : ℕ) : Fin (2 * d + 31) := ⟨4, by omega⟩
def oQ5 (d : ℕ) : Fin (2 * d + 31) := ⟨5, by omega⟩
def oQ6 (d : ℕ) : Fin (2 * d + 31) := ⟨6, by omega⟩
def oQ7 (d : ℕ) : Fin (2 * d + 31) := ⟨7, by omega⟩
def oQ8 (d : ℕ) : Fin (2 * d + 31) := ⟨8, by omega⟩
def oQ9 (d : ℕ) : Fin (2 * d + 31) := ⟨9, by omega⟩
def oQ10 (d : ℕ) : Fin (2 * d + 31) := ⟨10, by omega⟩
def oQ11 (d : ℕ) : Fin (2 * d + 31) := ⟨11, by omega⟩
def oQ12 (d : ℕ) : Fin (2 * d + 31) := ⟨12, by omega⟩
def oQ13 (d : ℕ) : Fin (2 * d + 31) := ⟨13, by omega⟩
def oQ14 (d : ℕ) : Fin (2 * d + 31) := ⟨14, by omega⟩
def oQ15 (d : ℕ) : Fin (2 * d + 31) := ⟨15, by omega⟩
def oQ16 (d : ℕ) : Fin (2 * d + 31) := ⟨16, by omega⟩
def oQ17 (d : ℕ) : Fin (2 * d + 31) := ⟨17, by omega⟩
def oQ18 (d : ℕ) : Fin (2 * d + 31) := ⟨18, by omega⟩
def oQ19 (d : ℕ) : Fin (2 * d + 31) := ⟨19, by omega⟩
def oQ20 (d : ℕ) : Fin (2 * d + 31) := ⟨20, by omega⟩
def oQ21 (d : ℕ) : Fin (2 * d + 31) := ⟨21, by omega⟩
def oQ22 (d : ℕ) : Fin (2 * d + 31) := ⟨22, by omega⟩
def oQ23 (d : ℕ) : Fin (2 * d + 31) := ⟨23, by omega⟩
def oQ24 (d : ℕ) : Fin (2 * d + 31) := ⟨24, by omega⟩
def oQ25 (d : ℕ) : Fin (2 * d + 31) := ⟨25, by omega⟩
def oQ26 (d : ℕ) : Fin (2 * d + 31) := ⟨26, by omega⟩
def oQ27 (d : ℕ) : Fin (2 * d + 31) := ⟨27, by omega⟩
def oQ28 (d : ℕ) : Fin (2 * d + 31) := ⟨28, by omega⟩
def oQ29 (d : ℕ) : Fin (2 * d + 31) := ⟨29, by omega⟩

@[simp] theorem oQ0_val (d : ℕ) : (oQ0 d).val = 0 := rfl
@[simp] theorem oQ10_val (d : ℕ) : (oQ10 d).val = 10 := rfl
@[simp] theorem oQ17_val (d : ℕ) : (oQ17 d).val = 17 := rfl
@[simp] theorem oQ20_val (d : ℕ) : (oQ20 d).val = 20 := rfl
@[simp] theorem oQ21_val (d : ℕ) : (oQ21 d).val = 21 := rfl
@[simp] theorem oQ26_val (d : ℕ) : (oQ26 d).val = 26 := rfl
@[simp] theorem oQ27_val (d : ℕ) : (oQ27 d).val = 27 := rfl
@[simp] theorem oQ28_val (d : ℕ) : (oQ28 d).val = 28 := rfl
@[simp] theorem oQ29_val (d : ℕ) : (oQ29 d).val = 29 := rfl
@[simp] theorem bud_val (d i : ℕ) (h : i < d) : (bud d i h).val = 30 + i := rfl
@[simp] theorem emp_val (d j : ℕ) (h : j < d) : (emp d j h).val = 30 + d + j := rfl

/-! ## §2 转移表 -/

/-- 常量相位的转移（`n < 30`；`n ≥ 30` 不进来）。 -/
def constD (d : ℕ) : ℕ → Γ₅ → Fin (2 * d + 31) × Γ₅ × Dir
  | 0, g => if g = c0 then (emp0 d, g, Dir.stay)
            else (oQ1 d, g, Dir.right)
  | 1, g => if g = c0 then (oQ2 d, g, Dir.stay) else (oQ1 d, g, Dir.right)
  | 2, g => (oQ3 d, g, Dir.left)
  | 3, g => if g = c0 then (oQ4 d, g, Dir.stay) else (oQ3 d, g, Dir.left)
  | 4, g => (oQ5 d, g, Dir.right)
  | 5, g => (oQ6 d, c1, Dir.right)
  | 6, g => if g = c0 then (oQ7 d, c0, Dir.left) else (oQ6 d, c1, Dir.right)
  | 7, g => (oQ8 d, g, Dir.left)
  | 8, g => if g = c0 then (oQ9 d, g, Dir.stay) else (oQ8 d, g, Dir.left)
  | 9, g => (bud0 d, cH, Dir.left)
  | 10, g => if g = cX then (oQ10 d, g, Dir.right)
             else if g = c1 then (oQ11 d, cX, Dir.right)
             else (oQ16 d, g, Dir.left)
  | 11, g => if g = c0 then (oQ12 d, c1, Dir.stay) else (oQ11 d, g, Dir.right)
  | 12, g => if g = cC then (oQ13 d, g, Dir.stay) else (oQ12 d, g, Dir.left)
  | 13, g => (oQ15 d, g, Dir.right)
  | 14, g => (oQ24 d, g, Dir.right)
  | 15, g => if g = cH then (oQ10 d, g, Dir.right) else (oQ15 d, g, Dir.right)
  | 16, g => if g = cX then (oQ16 d, c1, Dir.left)
             else if g = c1 then (oQ16 d, g, Dir.left)
             else (oQ17 d, g, Dir.left)
  | 17, g => if g = c1 then (oQ18 d, cX, Dir.right)
             else if g = cX then (oQ17 d, g, Dir.left)
             else if g = cC then (oQ14 d, g, Dir.stay)
             else (oQ20 d, g, Dir.right)
  | 18, g => if g = c0 then (oQ19 d, cH, Dir.stay) else (oQ18 d, g, Dir.right)
  | 19, g => if g = cC then (oQ13 d, g, Dir.stay) else (oQ19 d, g, Dir.left)
  | 20, g => if g = cX then (oQ20 d, g, Dir.right)
             else if g = c1 then (oQ21 d, cX, Dir.right)
             else if g = cH then (oQ22 d, g, Dir.left)
             else (emp0 d, g, Dir.stay)
  | 21, g => if g = c1 then (oQ25 d, g, Dir.stay)
             else if g = cH then (oQ22 d, g, Dir.left)
             else (emp0 d, g, Dir.stay)
  | 22, g => if g = cX then (oQ22 d, c1, Dir.left)
             else if g = c1 then (oQ22 d, g, Dir.left)
             else (oQ23 d, g, Dir.right)
  | 23, g => if g = c1 then (oQ23 d, g, Dir.right)
             else if g = cH then (oQ20 d, g, Dir.right)
             else (emp0 d, g, Dir.stay)
  | 24, g => if g = cH then (oQ20 d, g, Dir.right) else (oQ24 d, g, Dir.right)
  | 25, g => if g = cC then (oQ24 d, g, Dir.stay) else (oQ25 d, g, Dir.left)
  | 26, g => (oQ26 d, g, Dir.stay)
  | 27, g => (oQ27 d, g, Dir.stay)
  | 28, g => (oQ28 d, g, Dir.stay)
  | 29, g => (oQ26 d, g, Dir.stay)
  | _, g => (oQ1 d, g, Dir.stay)

/-- 常量相位的发射（与 `d` 无关）。 -/
def constW : ℕ → Γ₅ → Option Bool
  | 0, g => if g = c0 then some false else some true
  | 1, g => if g = c0 then some false else some true
  | 5, g => some (bitOf g)
  | 6, g => if g = c0 then none else some (bitOf g)
  | 21, g => if g = c1 ∨ g = c0 then some true else none
  | 29, _ => some false
  | _, _ => none

/-- **里程表式 `n^d` 发位机**（`d` 只进状态空间，相位表与 `d` 无关）。 -/
def odoTM (d : ℕ) : OTM (Fin (2 * d + 31)) Γ₅ where
  start := oQ0 d
  accept := oQ27 d
  reject := oQ28 d
  ask := oQ26 d
  yes := oQ27 d
  no := oQ28 d
  blank := c0
  inp := fun b => if b then c1 else cX
  wr := fun q g =>
    if q.val < 30 then constW q.val g
    else if q.val < 30 + d then none
    else some true
  δ := fun q g =>
    if q.val < 30 then constD d q.val g
    else if h2 : q.val < 30 + d then
      (if q.val + 1 = 30 + d then (oQ17 d, cC, Dir.right)
       else (⟨q.val + 1, by omega⟩, c1, Dir.left))
    else
      (if h3 : q.val + 1 < 30 + 2 * d then (⟨q.val + 1, by omega⟩, g, Dir.stay)
       else (oQ29 d, g, Dir.stay))

/-! ## §3 接口事实 -/

theorem odo_ask_ne_accept (d : ℕ) : (odoTM d).ask ≠ (odoTM d).accept := by
  intro h
  have := congrArg Fin.val h
  simp only [odoTM, oQ26_val, oQ27_val] at this
  omega

theorem odo_ask_ne_reject (d : ℕ) : (odoTM d).ask ≠ (odoTM d).reject := by
  intro h
  have := congrArg Fin.val h
  simp only [odoTM, oQ26_val, oQ28_val] at this
  omega

theorem odo_accept_ne_reject (d : ℕ) : (odoTM d).accept ≠ (odoTM d).reject := by
  intro h
  have := congrArg Fin.val h
  simp only [odoTM, oQ27_val, oQ28_val] at this
  omega

theorem odo_yes (d : ℕ) : (odoTM d).yes = (odoTM d).accept := rfl

theorem odo_no (d : ℕ) : (odoTM d).no = (odoTM d).reject := rfl

/-! ## §4 一步计算 -/

/-- 非停机、非询问态的一步：给出 `δ`、`wr` 就能算出 `ostep`。 -/
theorem hstep {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {g g' : Γ₅}
    {dir : Dir} {w : Option Bool} {l r : List Γ₅} {buf : List Bool}
    (h1 : q.val ≠ 27) (h2 : q.val ≠ 28) (h3 : q.val ≠ 26)
    (hδ : (odoTM d).δ q g = (q', g', dir)) (hwr : (odoTM d).wr q g = w) :
    (odoTM d).ostep O ⟨⟨q, l, g, r⟩, buf⟩ =
      ⟨(odoTM d).toTM.move q' l g' r dir, buf ++ w.toList⟩ := by
  have h27 : ((odoTM d).accept).val = 27 := rfl
  have h28 : ((odoTM d).reject).val = 28 := rfl
  have h26 : ((odoTM d).ask).val = 26 := rfl
  have hh : ¬ (odoTM d).toTM.halted ⟨q, l, g, r⟩ := by
    simp only [TM.halted]
    rintro (h | h)
    · exact h1 (by rw [h]; exact h27)
    · exact h2 (by rw [h]; exact h28)
  have hne : q ≠ (odoTM d).ask := by
    intro h; exact h3 (by rw [h]; exact h26)
  simp only [OTM.ostep, if_neg hh, if_neg hne, OTM.plain, TM.step, if_neg hh, hδ, hwr]

/-- `wr` 与 `d` 无关的常量表（`q.val < 30`）。 -/
theorem wr_const {d : ℕ} {q : Fin (2 * d + 31)} (n : ℕ) (g : Γ₅) (h : q.val = n) (hn : n < 30) :
    (odoTM d).wr q g = constW n g := by
  simp only [odoTM]
  rw [if_pos (by omega : q.val < 30)]
  rw [h]

/-- `δ` 在常量相位上走 `constD`。 -/
theorem d_const {d : ℕ} {q : Fin (2 * d + 31)} (n : ℕ) (g : Γ₅) (h : q.val = n) (hn : n < 30) :
    (odoTM d).δ q g = constD d n g := by
  simp only [odoTM]
  rw [if_pos (by omega : q.val < 30)]
  rw [h]

/-! ### 4.1 设置段单步（状态 0–9 + 预算链） -/

/-- 跑一步就是 `ostep`。 -/
theorem orun_one {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (c : OCfg Q Γ) : M.orun O 1 c = M.ostep O c := rfl

/-! ### 4.1 一步搬运引理 -/

/-- 右移一步（右上下文非空）。 -/
theorem stepR {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {n : ℕ}
    (hq : q.val = n) (hn : n < 26) {g g' : Γ₅} {w : Option Bool}
    {l : List Γ₅} {b : Γ₅} {r : List Γ₅} {buf : List Bool}
    (hδ : (odoTM d).δ q g = (q', g', Dir.right)) (hwr : (odoTM d).wr q g = w) :
    (odoTM d).ostep O ⟨⟨q, l, g, b :: r⟩, buf⟩ = ⟨⟨q', g' :: l, b, r⟩, buf ++ w.toList⟩ := by
  rw [hstep O (by omega) (by omega) (by omega) hδ hwr]
  rfl

/-- 右移一步（右上下文空）。 -/
theorem stepRn {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {n : ℕ}
    (hq : q.val = n) (hn : n < 26) {g g' : Γ₅} {w : Option Bool}
    {l : List Γ₅} {buf : List Bool}
    (hδ : (odoTM d).δ q g = (q', g', Dir.right)) (hwr : (odoTM d).wr q g = w) :
    (odoTM d).ostep O ⟨⟨q, l, g, []⟩, buf⟩ = ⟨⟨q', g' :: l, c0, []⟩, buf ++ w.toList⟩ := by
  rw [hstep O (by omega) (by omega) (by omega) hδ hwr]
  rfl

/-- 左移一步（左上下文非空）。 -/
theorem stepL {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {n : ℕ}
    (hq : q.val = n) (hn : n < 26) {g g' : Γ₅} {w : Option Bool}
    {b : Γ₅} {l : List Γ₅} {r : List Γ₅} {buf : List Bool}
    (hδ : (odoTM d).δ q g = (q', g', Dir.left)) (hwr : (odoTM d).wr q g = w) :
    (odoTM d).ostep O ⟨⟨q, b :: l, g, r⟩, buf⟩ = ⟨⟨q', l, b, g' :: r⟩, buf ++ w.toList⟩ := by
  rw [hstep O (by omega) (by omega) (by omega) hδ hwr]
  rfl

/-- 左移一步（左上下文空，自动补空白）。 -/
theorem stepLn {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {n : ℕ}
    (hq : q.val = n) (hn : n < 26) {g g' : Γ₅} {w : Option Bool}
    {r : List Γ₅} {buf : List Bool}
    (hδ : (odoTM d).δ q g = (q', g', Dir.left)) (hwr : (odoTM d).wr q g = w) :
    (odoTM d).ostep O ⟨⟨q, [], g, r⟩, buf⟩ = ⟨⟨q', [], c0, g' :: r⟩, buf ++ w.toList⟩ := by
  rw [hstep O (by omega) (by omega) (by omega) hδ hwr]
  rfl

/-- 原地一步。 -/
theorem stepS {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {n : ℕ}
    (hq : q.val = n) (hn : n < 26) {g g' : Γ₅} {w : Option Bool}
    {l : List Γ₅} {r : List Γ₅} {buf : List Bool}
    (hδ : (odoTM d).δ q g = (q', g', Dir.stay)) (hwr : (odoTM d).wr q g = w) :
    (odoTM d).ostep O ⟨⟨q, l, g, r⟩, buf⟩ = ⟨⟨q', l, g', r⟩, buf ++ w.toList⟩ := by
  rw [hstep O (by omega) (by omega) (by omega) hδ hwr]
  rfl

theorem s_oQ0_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ0 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ1 d, g :: l, b, R⟩, buf ++ [true]⟩ := by
  have hδ : (odoTM d).δ (oQ0 d) g = (oQ1 d, g, Dir.right) := by
    rw [d_const 0 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ0 d) g = some true := by
    rw [wr_const 0 g rfl (by decide)]
    simp only [constW, if_neg hg]
  rw [stepR O (n := 0) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ0_nil {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ0 d, l, g, []⟩, buf⟩ = ⟨⟨oQ1 d, g :: l, c0, []⟩, buf ++ [true]⟩ := by
  have hδ : (odoTM d).δ (oQ0 d) g = (oQ1 d, g, Dir.right) := by
    rw [d_const 0 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ0 d) g = some true := by
    rw [wr_const 0 g rfl (by decide)]
    simp only [constW, if_neg hg]
  rw [stepRn O (n := 0) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ0_blank {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ0 d, l, c0, R⟩, buf⟩ = ⟨⟨emp0 d, l, c0, R⟩, buf ++ [false]⟩ := by
  have hδ : (odoTM d).δ (oQ0 d) c0 = (emp0 d, c0, Dir.stay) := by
    rw [d_const 0 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ0 d) c0 = some false := by
    rw [wr_const 0 c0 rfl (by decide)]
    rfl
  rw [stepS O (n := 0) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ2 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ2 d, b :: l, g, R⟩, buf⟩ = ⟨⟨oQ3 d, l, b, g :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ2 d) g = (oQ3 d, g, Dir.left) := by
    rw [d_const 2 g rfl (by decide)]
    simp only [constD]
  have hwr : (odoTM d).wr (oQ2 d) g = none := by
    rw [wr_const 2 g rfl (by decide)]
    simp only [constW]
  rw [stepL O (n := 2) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ3_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ3 d, b :: l, g, R⟩, buf⟩ = ⟨⟨oQ3 d, l, b, g :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ3 d) g = (oQ3 d, g, Dir.left) := by
    rw [d_const 3 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ3 d) g = none := by
    rw [wr_const 3 g rfl (by decide)]
    simp only [constW]
  rw [stepL O (n := 3) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ3_nil {d : ℕ} (O : List Bool → Bool) (g : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ3 d, [], g, R⟩, buf⟩ = ⟨⟨oQ3 d, [], c0, g :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ3 d) g = (oQ3 d, g, Dir.left) := by
    rw [d_const 3 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ3 d) g = none := by
    rw [wr_const 3 g rfl (by decide)]
    simp only [constW]
  rw [stepLn O (n := 3) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ3_blank {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ3 d, l, c0, R⟩, buf⟩ = ⟨⟨oQ4 d, l, c0, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ3 d) c0 = (oQ4 d, c0, Dir.stay) := by
    rw [d_const 3 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ3 d) c0 = none := by
    rw [wr_const 3 c0 rfl (by decide)]
    rfl
  rw [stepS O (n := 3) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ4 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ4 d, l, c0, b :: R⟩, buf⟩ = ⟨⟨oQ5 d, c0 :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ4 d) c0 = (oQ5 d, c0, Dir.right) := by
    rw [d_const 4 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ4 d) c0 = none := by
    rw [wr_const 4 c0 rfl (by decide)]
    rfl
  rw [stepR O (n := 4) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ5_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ5 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ6 d, c1 :: l, b, R⟩, buf ++ [bitOf g]⟩ := by
  have hδ : (odoTM d).δ (oQ5 d) g = (oQ6 d, c1, Dir.right) := by
    rw [d_const 5 g rfl (by decide)]
    simp only [constD]
  have hwr : (odoTM d).wr (oQ5 d) g = some (bitOf g) := by
    rw [wr_const 5 g rfl (by decide)]
    simp only [constW]
  rw [stepR O (n := 5) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ5_nil {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ5 d, l, g, []⟩, buf⟩ = ⟨⟨oQ6 d, c1 :: l, c0, []⟩, buf ++ [bitOf g]⟩ := by
  have hδ : (odoTM d).δ (oQ5 d) g = (oQ6 d, c1, Dir.right) := by
    rw [d_const 5 g rfl (by decide)]
    simp only [constD]
  have hwr : (odoTM d).wr (oQ5 d) g = some (bitOf g) := by
    rw [wr_const 5 g rfl (by decide)]
    simp only [constW]
  rw [stepRn O (n := 5) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ6_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ6 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ6 d, c1 :: l, b, R⟩, buf ++ [bitOf g]⟩ := by
  have hδ : (odoTM d).δ (oQ6 d) g = (oQ6 d, c1, Dir.right) := by
    rw [d_const 6 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ6 d) g = some (bitOf g) := by
    rw [wr_const 6 g rfl (by decide)]
    simp only [constW, if_neg hg]
  rw [stepR O (n := 6) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ6_nil {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ6 d, l, g, []⟩, buf⟩ = ⟨⟨oQ6 d, c1 :: l, c0, []⟩, buf ++ [bitOf g]⟩ := by
  have hδ : (odoTM d).δ (oQ6 d) g = (oQ6 d, c1, Dir.right) := by
    rw [d_const 6 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ6 d) g = some (bitOf g) := by
    rw [wr_const 6 g rfl (by decide)]
    simp only [constW, if_neg hg]
  rw [stepRn O (n := 6) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ6_blank {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ6 d, b :: l, c0, R⟩, buf⟩ = ⟨⟨oQ7 d, l, b, c0 :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ6 d) c0 = (oQ7 d, c0, Dir.left) := by
    rw [d_const 6 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ6 d) c0 = none := by
    rw [wr_const 6 c0 rfl (by decide)]
    rfl
  rw [stepL O (n := 6) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ7 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ7 d, b :: l, g, R⟩, buf⟩ = ⟨⟨oQ8 d, l, b, g :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ7 d) g = (oQ8 d, g, Dir.left) := by
    rw [d_const 7 g rfl (by decide)]
    simp only [constD]
  have hwr : (odoTM d).wr (oQ7 d) g = none := by
    rw [wr_const 7 g rfl (by decide)]
    simp only [constW]
  rw [stepL O (n := 7) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ8_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ8 d, b :: l, g, R⟩, buf⟩ = ⟨⟨oQ8 d, l, b, g :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ8 d) g = (oQ8 d, g, Dir.left) := by
    rw [d_const 8 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ8 d) g = none := by
    rw [wr_const 8 g rfl (by decide)]
    simp only [constW]
  rw [stepL O (n := 8) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ8_blank {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ8 d, l, c0, R⟩, buf⟩ = ⟨⟨oQ9 d, l, c0, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ8 d) c0 = (oQ9 d, c0, Dir.stay) := by
    rw [d_const 8 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ8 d) c0 = none := by
    rw [wr_const 8 c0 rfl (by decide)]
    rfl
  rw [stepS O (n := 8) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_oQ9 {d : ℕ} (O : List Bool → Bool) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ9 d, [], c0, R⟩, buf⟩ = ⟨⟨bud0 d, [], c0, cH :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ9 d) c0 = (bud0 d, cH, Dir.left) := by
    rw [d_const 9 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ9 d) c0 = none := by
    rw [wr_const 9 c0 rfl (by decide)]
    rfl
  rw [stepLn O (n := 9) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C1_X {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ10 d, l, cX, b :: R⟩, buf⟩ = ⟨⟨oQ10 d, cX :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ10 d) cX = (oQ10 d, cX, Dir.right) := by
    rw [d_const 10 cX rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ10 d) cX = none := by
    rw [wr_const 10 cX rfl (by decide)]
    rfl
  rw [stepR O (n := 10) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C1_1 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ10 d, l, c1, b :: R⟩, buf⟩ = ⟨⟨oQ11 d, cX :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ10 d) c1 = (oQ11 d, cX, Dir.right) := by
    rw [d_const 10 c1 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ10 d) c1 = none := by
    rw [wr_const 10 c1 rfl (by decide)]
    rfl
  rw [stepR O (n := 10) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C1_h {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ10 d, b :: l, cH, R⟩, buf⟩ = ⟨⟨oQ16 d, l, b, cH :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ10 d) cH = (oQ16 d, cH, Dir.left) := by
    rw [d_const 10 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ10 d) cH = none := by
    rw [wr_const 10 cH rfl (by decide)]
    rfl
  rw [stepL O (n := 10) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C2_blank {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ11 d, l, c0, R⟩, buf⟩ = ⟨⟨oQ12 d, l, c1, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ11 d) c0 = (oQ12 d, c1, Dir.stay) := by
    rw [d_const 11 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ11 d) c0 = none := by
    rw [wr_const 11 c0 rfl (by decide)]
    rfl
  rw [stepS O (n := 11) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C2_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ11 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ11 d, g :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ11 d) g = (oQ11 d, g, Dir.right) := by
    rw [d_const 11 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ11 d) g = none := by
    rw [wr_const 11 g rfl (by decide)]
    simp only [constW]
  rw [stepR O (n := 11) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C3_c {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ12 d, l, cC, R⟩, buf⟩ = ⟨⟨oQ13 d, l, cC, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ12 d) cC = (oQ13 d, cC, Dir.stay) := by
    rw [d_const 12 cC rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ12 d) cC = none := by
    rw [wr_const 12 cC rfl (by decide)]
    rfl
  rw [stepS O (n := 12) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C3_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ cC) :
    (odoTM d).ostep O ⟨⟨oQ12 d, b :: l, g, R⟩, buf⟩ = ⟨⟨oQ12 d, l, b, g :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ12 d) g = (oQ12 d, g, Dir.left) := by
    rw [d_const 12 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ12 d) g = none := by
    rw [wr_const 12 g rfl (by decide)]
    simp only [constW]
  rw [stepL O (n := 12) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C4a {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ13 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ15 d, g :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ13 d) g = (oQ15 d, g, Dir.right) := by
    rw [d_const 13 g rfl (by decide)]
    simp only [constD]
  have hwr : (odoTM d).wr (oQ13 d) g = none := by
    rw [wr_const 13 g rfl (by decide)]
    simp only [constW]
  rw [stepR O (n := 13) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C4b {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ14 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ24 d, g :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ14 d) g = (oQ24 d, g, Dir.right) := by
    rw [d_const 14 g rfl (by decide)]
    simp only [constD]
  have hwr : (odoTM d).wr (oQ14 d) g = none := by
    rw [wr_const 14 g rfl (by decide)]
    simp only [constW]
  rw [stepR O (n := 14) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C6_cH {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ15 d, l, cH, b :: R⟩, buf⟩ = ⟨⟨oQ10 d, cH :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ15 d) cH = (oQ10 d, cH, Dir.right) := by
    rw [d_const 15 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ15 d) cH = none := by
    rw [wr_const 15 cH rfl (by decide)]
    rfl
  rw [stepR O (n := 15) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_C6_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ cH) :
    (odoTM d).ostep O ⟨⟨oQ15 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ15 d, g :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ15 d) g = (oQ15 d, g, Dir.right) := by
    rw [d_const 15 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ15 d) g = none := by
    rw [wr_const 15 g rfl (by decide)]
    simp only [constW]
  rw [stepR O (n := 15) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CU_X {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ16 d, b :: l, cX, R⟩, buf⟩ = ⟨⟨oQ16 d, l, b, c1 :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ16 d) cX = (oQ16 d, c1, Dir.left) := by
    rw [d_const 16 cX rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ16 d) cX = none := by
    rw [wr_const 16 cX rfl (by decide)]
    rfl
  rw [stepL O (n := 16) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CU_1 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ16 d, b :: l, c1, R⟩, buf⟩ = ⟨⟨oQ16 d, l, b, c1 :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ16 d) c1 = (oQ16 d, c1, Dir.left) := by
    rw [d_const 16 c1 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ16 d) c1 = none := by
    rw [wr_const 16 c1 rfl (by decide)]
    rfl
  rw [stepL O (n := 16) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CU_h {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ16 d, b :: l, cH, R⟩, buf⟩ = ⟨⟨oQ17 d, l, b, cH :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ16 d) cH = (oQ17 d, cH, Dir.left) := by
    rw [d_const 16 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ16 d) cH = none := by
    rw [wr_const 16 cH rfl (by decide)]
    rfl
  rw [stepL O (n := 16) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CB_1 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ17 d, l, c1, b :: R⟩, buf⟩ = ⟨⟨oQ18 d, cX :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ17 d) c1 = (oQ18 d, cX, Dir.right) := by
    rw [d_const 17 c1 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ17 d) c1 = none := by
    rw [wr_const 17 c1 rfl (by decide)]
    rfl
  rw [stepR O (n := 17) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CB_X {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ17 d, b :: l, cX, R⟩, buf⟩ = ⟨⟨oQ17 d, l, b, cX :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ17 d) cX = (oQ17 d, cX, Dir.left) := by
    rw [d_const 17 cX rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ17 d) cX = none := by
    rw [wr_const 17 cX rfl (by decide)]
    rfl
  rw [stepL O (n := 17) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CB_c {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ17 d, l, cC, R⟩, buf⟩ = ⟨⟨oQ14 d, l, cC, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ17 d) cC = (oQ14 d, cC, Dir.stay) := by
    rw [d_const 17 cC rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ17 d) cC = none := by
    rw [wr_const 17 cC rfl (by decide)]
    rfl
  rw [stepS O (n := 17) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CB_h {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ17 d, l, cH, b :: R⟩, buf⟩ = ⟨⟨oQ20 d, cH :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ17 d) cH = (oQ20 d, cH, Dir.right) := by
    rw [d_const 17 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ17 d) cH = none := by
    rw [wr_const 17 cH rfl (by decide)]
    rfl
  rw [stepR O (n := 17) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CD_blank {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ18 d, l, c0, R⟩, buf⟩ = ⟨⟨oQ19 d, l, cH, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ18 d) c0 = (oQ19 d, cH, Dir.stay) := by
    rw [d_const 18 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ18 d) c0 = none := by
    rw [wr_const 18 c0 rfl (by decide)]
    rfl
  rw [stepS O (n := 18) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CD_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ18 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ18 d, g :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ18 d) g = (oQ18 d, g, Dir.right) := by
    rw [d_const 18 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ18 d) g = none := by
    rw [wr_const 18 g rfl (by decide)]
    simp only [constW]
  rw [stepR O (n := 18) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CD2_c {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ19 d, l, cC, R⟩, buf⟩ = ⟨⟨oQ13 d, l, cC, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ19 d) cC = (oQ13 d, cC, Dir.stay) := by
    rw [d_const 19 cC rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ19 d) cC = none := by
    rw [wr_const 19 cC rfl (by decide)]
    rfl
  rw [stepS O (n := 19) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_CD2_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ cC) :
    (odoTM d).ostep O ⟨⟨oQ19 d, b :: l, g, R⟩, buf⟩ = ⟨⟨oQ19 d, l, b, g :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ19 d) g = (oQ19 d, g, Dir.left) := by
    rw [d_const 19 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ19 d) g = none := by
    rw [wr_const 19 g rfl (by decide)]
    simp only [constW]
  rw [stepL O (n := 19) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O1_X {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ20 d, l, cX, b :: R⟩, buf⟩ = ⟨⟨oQ20 d, cX :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ20 d) cX = (oQ20 d, cX, Dir.right) := by
    rw [d_const 20 cX rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ20 d) cX = none := by
    rw [wr_const 20 cX rfl (by decide)]
    rfl
  rw [stepR O (n := 20) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O1_1 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ20 d, l, c1, b :: R⟩, buf⟩ = ⟨⟨oQ21 d, cX :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ20 d) c1 = (oQ21 d, cX, Dir.right) := by
    rw [d_const 20 c1 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ20 d) c1 = none := by
    rw [wr_const 20 c1 rfl (by decide)]
    rfl
  rw [stepR O (n := 20) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O1_h {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ20 d, b :: l, cH, R⟩, buf⟩ = ⟨⟨oQ22 d, l, b, cH :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ20 d) cH = (oQ22 d, cH, Dir.left) := by
    rw [d_const 20 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ20 d) cH = none := by
    rw [wr_const 20 cH rfl (by decide)]
    rfl
  rw [stepL O (n := 20) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O1_end {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ20 d, l, c0, R⟩, buf⟩ = ⟨⟨emp0 d, l, c0, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ20 d) c0 = (emp0 d, c0, Dir.stay) := by
    rw [d_const 20 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ20 d) c0 = none := by
    rw [wr_const 20 c0 rfl (by decide)]
    rfl
  rw [stepS O (n := 20) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O2_1 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ21 d, l, c1, R⟩, buf⟩ = ⟨⟨oQ25 d, l, c1, R⟩, buf ++ [true]⟩ := by
  have hδ : (odoTM d).δ (oQ21 d) c1 = (oQ25 d, c1, Dir.stay) := by
    rw [d_const 21 c1 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ21 d) c1 = some true := by
    rw [wr_const 21 c1 rfl (by decide)]
    rfl
  rw [stepS O (n := 21) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O2_h {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ21 d, b :: l, cH, R⟩, buf⟩ = ⟨⟨oQ22 d, l, b, cH :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ21 d) cH = (oQ22 d, cH, Dir.left) := by
    rw [d_const 21 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ21 d) cH = none := by
    rw [wr_const 21 cH rfl (by decide)]
    rfl
  rw [stepL O (n := 21) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O2_blank {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ21 d, l, c0, R⟩, buf⟩ = ⟨⟨emp0 d, l, c0, R⟩, buf ++ [true]⟩ := by
  have hδ : (odoTM d).δ (oQ21 d) c0 = (emp0 d, c0, Dir.stay) := by
    rw [d_const 21 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ21 d) c0 = some true := by
    rw [wr_const 21 c0 rfl (by decide)]
    rfl
  rw [stepS O (n := 21) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O3_X {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ22 d, b :: l, cX, R⟩, buf⟩ = ⟨⟨oQ22 d, l, b, c1 :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ22 d) cX = (oQ22 d, c1, Dir.left) := by
    rw [d_const 22 cX rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ22 d) cX = none := by
    rw [wr_const 22 cX rfl (by decide)]
    rfl
  rw [stepL O (n := 22) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O3_1 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ22 d, b :: l, c1, R⟩, buf⟩ = ⟨⟨oQ22 d, l, b, c1 :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ22 d) c1 = (oQ22 d, c1, Dir.left) := by
    rw [d_const 22 c1 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ22 d) c1 = none := by
    rw [wr_const 22 c1 rfl (by decide)]
    rfl
  rw [stepL O (n := 22) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O3_h {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ22 d, l, cH, b :: R⟩, buf⟩ = ⟨⟨oQ23 d, cH :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ22 d) cH = (oQ23 d, cH, Dir.right) := by
    rw [d_const 22 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ22 d) cH = none := by
    rw [wr_const 22 cH rfl (by decide)]
    rfl
  rw [stepR O (n := 22) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O4_1 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ23 d, l, c1, b :: R⟩, buf⟩ = ⟨⟨oQ23 d, c1 :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ23 d) c1 = (oQ23 d, c1, Dir.right) := by
    rw [d_const 23 c1 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ23 d) c1 = none := by
    rw [wr_const 23 c1 rfl (by decide)]
    rfl
  rw [stepR O (n := 23) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O4_h {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ23 d, l, cH, b :: R⟩, buf⟩ = ⟨⟨oQ20 d, cH :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ23 d) cH = (oQ20 d, cH, Dir.right) := by
    rw [d_const 23 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ23 d) cH = none := by
    rw [wr_const 23 cH rfl (by decide)]
    rfl
  rw [stepR O (n := 23) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O4_end {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ23 d, l, c0, R⟩, buf⟩ = ⟨⟨emp0 d, l, c0, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ23 d) c0 = (emp0 d, c0, Dir.stay) := by
    rw [d_const 23 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ23 d) c0 = none := by
    rw [wr_const 23 c0 rfl (by decide)]
    rfl
  rw [stepS O (n := 23) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O5_h {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ24 d, l, cH, b :: R⟩, buf⟩ = ⟨⟨oQ20 d, cH :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ24 d) cH = (oQ20 d, cH, Dir.right) := by
    rw [d_const 24 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ24 d) cH = none := by
    rw [wr_const 24 cH rfl (by decide)]
    rfl
  rw [stepR O (n := 24) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_O5_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ cH) :
    (odoTM d).ostep O ⟨⟨oQ24 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ24 d, g :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ24 d) g = (oQ24 d, g, Dir.right) := by
    rw [d_const 24 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ24 d) g = none := by
    rw [wr_const 24 g rfl (by decide)]
    simp only [constW]
  rw [stepR O (n := 24) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_OB_c {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ25 d, l, cC, R⟩, buf⟩ = ⟨⟨oQ24 d, l, cC, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ25 d) cC = (oQ24 d, cC, Dir.stay) := by
    rw [d_const 25 cC rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ25 d) cC = none := by
    rw [wr_const 25 cC rfl (by decide)]
    rfl
  rw [stepS O (n := 25) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
theorem s_OB_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool) (hg : g ≠ cC) :
    (odoTM d).ostep O ⟨⟨oQ25 d, b :: l, g, R⟩, buf⟩ = ⟨⟨oQ25 d, l, b, g :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ25 d) g = (oQ25 d, g, Dir.left) := by
    rw [d_const 25 g rfl (by decide)]
    simp only [constD, if_neg hg]
  have hwr : (odoTM d).wr (oQ25 d) g = none := by
    rw [wr_const 25 g rfl (by decide)]
    simp only [constW]
  rw [stepL O (n := 25) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]


/-! ### 4.2 第一遍扫描（发 `1^n` + `false`） -/

/-- `oQ1` 右移一格并发 `true`。 -/
theorem s_oQ1_cons {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g b : Γ₅) (R : List Γ₅)
    (buf : List Bool) (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ1 d, l, g, b :: R⟩, buf⟩ = ⟨⟨oQ1 d, g :: l, b, R⟩, buf ++ [true]⟩ := by
  have hδ : (odoTM d).δ (oQ1 d) g = (oQ1 d, g, Dir.right) := by
    rw [d_const 1 g rfl (by decide), constD]
    simp only [if_neg hg]
  have hwr : (odoTM d).wr (oQ1 d) g = some true := by
    rw [wr_const 1 g rfl (by decide), constW]
    simp only [if_neg hg]
  rw [stepR O (n := 1) rfl (by decide) hδ hwr]
  simp only [Option.toList_some]

/-- `oQ1` 右移一格并发 `true`（右上下文空）。 -/
theorem s_oQ1_nil {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (buf : List Bool)
    (hg : g ≠ c0) :
    (odoTM d).ostep O ⟨⟨oQ1 d, l, g, []⟩, buf⟩ = ⟨⟨oQ1 d, g :: l, c0, []⟩, buf ++ [true]⟩ := by
  have hδ : (odoTM d).δ (oQ1 d) g = (oQ1 d, g, Dir.right) := by
    rw [d_const 1 g rfl (by decide), constD]
    simp only [if_neg hg]
  have hwr : (odoTM d).wr (oQ1 d) g = some true := by
    rw [wr_const 1 g rfl (by decide), constW]
    simp only [if_neg hg]
  rw [stepRn O (n := 1) rfl (by decide) hδ hwr]
  simp only [Option.toList_some]

/-- `oQ1` 在空白上发 `false` 并转 `oQ2`。 -/
theorem s_oQ1_blank {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ1 d, l, c0, []⟩, buf⟩ = ⟨⟨oQ2 d, l, c0, []⟩, buf ++ [false]⟩ := by
  have hδ : (odoTM d).δ (oQ1 d) c0 = (oQ2 d, c0, Dir.stay) := by
    rw [d_const 1 c0 rfl (by decide), constD]
    simp only [if_true]
  have hwr : (odoTM d).wr (oQ1 d) c0 = some false := by
    rw [wr_const 1 c0 rfl (by decide), constW]
    simp only [if_true]
  rw [stepS O (n := 1) rfl (by decide) hδ hwr]
  simp only [Option.toList_some]

/-- 第一遍扫描：从 `oQ1` 沿右侧非空格右行，每格发 `true`，空白处发 `false`。 -/
theorem p1_walk {d : ℕ} (O : List Bool → Bool) :
    ∀ (l : List Γ₅) (g : Γ₅) (R : List Γ₅) (buf : List Bool), g ≠ c0 →
      (∀ y ∈ R, y ≠ c0) →
      (odoTM d).orun O (R.length + 2) ⟨⟨oQ1 d, l, g, R⟩, buf⟩ =
        ⟨⟨oQ2 d, R.reverse ++ g :: l, c0, []⟩,
          buf ++ List.replicate (R.length + 1) true ++ [false]⟩ := by
  intro l g R
  induction R generalizing l g with
  | nil =>
    intro buf hg _
    simp only [List.length_nil]
    rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add]
    rw [orun_one, orun_one]
    rw [s_oQ1_nil O l g buf hg]
    rw [s_oQ1_blank O (g :: l) (buf ++ [true])]
    simp only [List.reverse_nil, List.nil_append, List.replicate_succ, List.replicate_zero,
      List.append_assoc, List.singleton_append]
  | cons b R' ih =>
    intro buf hg hR
    have hb : b ≠ c0 := hR b (List.mem_cons_self ..)
    have hR' : ∀ y ∈ R', y ≠ c0 := fun y hy => hR y (List.mem_cons_of_mem b hy)
    rw [show ((b :: R').length + 2) = 1 + (R'.length + 2) by
      simp only [List.length_cons]; omega, OTM.orun_add]
    rw [orun_one]
    rw [s_oQ1_cons O l g b R' buf hg]
    rw [ih (g :: l) b (buf ++ [true]) hb hR']
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.singleton_append, List.replicate_succ]

/-! ### 4.3 里程表走位：扫块 / 进位 / 归位 / 回左端 -/

/-- `oQ20` 右行跳过一串已标记 `cX`，在第一个 `c1` 处写 `cX` 并转 `oQ21`。 -/
theorem o1_scan {d : ℕ} (O : List Bool → Bool) :
    ∀ (L : List Γ₅) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool),
      (∀ x ∈ L, x = cX) →
      (odoTM d).orun O (L.length + 2) ⟨⟨oQ20 d, l, cX, L ++ c1 :: b :: R⟩, buf⟩
        = ⟨⟨oQ21 d, cX :: L.reverse ++ cX :: l, b, R⟩, buf⟩ := by
  intro L
  induction L with
  | nil =>
    intro l b R buf _
    simp only [List.length_nil, List.nil_append]
    rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add]
    rw [orun_one, orun_one]
    rw [s_O1_X O l c1 (b :: R) buf]
    rw [s_O1_1 O (cX :: l) b R buf]
    simp only [List.reverse_nil, List.nil_append, List.singleton_append]
  | cons x L' ih =>
    intro l b R buf hL
    have hx : x = cX := hL x (List.mem_cons_self ..)
    have hL' : ∀ y ∈ L', y = cX := fun y hy => hL y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons]
    rw [show (L'.length + 1 + 2 : ℕ) = 1 + (L'.length + 2) by omega, OTM.orun_add]
    rw [orun_one]
    subst hx
    simp only [List.cons_append]
    rw [s_O1_X O l cX (L' ++ c1 :: b :: R) buf]
    rw [ih (cX :: l) b R buf hL']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

/-- 同色 `c1` 前缀前移一格。 -/
theorem map_c1_cons (L X : List Γ₅) :
    L.map (fun _ => c1) ++ c1 :: X = c1 :: (L.map (fun _ => c1) ++ X) := by
  induction L with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, List.cons_append, ih]

/-- `oQ22` 左行把一串 `cX` 复位成 `c1`，遇 `cH` 转 `oQ23` 右行。 -/
theorem o3_scan {d : ℕ} (O : List Bool → Bool) :
    ∀ (L : List Γ₅) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool),
      (∀ x ∈ L, x = cX) →
      (odoTM d).orun O (L.length + 2) ⟨⟨oQ22 d, L ++ cH :: l, cX, b :: R⟩, buf⟩
        = ⟨⟨oQ23 d, cH :: l, c1, L.map (fun _ => c1) ++ b :: R⟩, buf⟩ := by
  intro L
  induction L with
  | nil =>
    intro l b R buf _
    simp only [List.length_nil, List.nil_append]
    rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add]
    rw [orun_one, orun_one]
    rw [s_O3_X O l cH (b :: R) buf]
    rw [s_O3_h O l c1 (b :: R) buf]
    simp only [List.map_nil, List.nil_append, List.singleton_append]
  | cons x L' ih =>
    intro l b R buf hL
    have hx : x = cX := hL x (List.mem_cons_self ..)
    have hL' : ∀ y ∈ L', y = cX := fun y hy => hL y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons]
    rw [show (L'.length + 1 + 2 : ℕ) = 1 + (L'.length + 2) by omega, OTM.orun_add]
    rw [orun_one]
    subst hx
    simp only [List.cons_append]
    rw [s_O3_X O (L' ++ cH :: l) cX (b :: R) buf]
    rw [ih l c1 (b :: R) buf hL']
    rw [List.map_cons, List.cons_append, map_c1_cons]

/-- `oQ23` 右行越过一串 `c1`，遇 `cH` 转 `oQ20`（进位到下一块）。 -/
theorem o4_scan {d : ℕ} (O : List Bool → Bool) :
    ∀ (L : List Γ₅) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool),
      (∀ x ∈ L, x = c1) →
      (odoTM d).orun O (L.length + 2) ⟨⟨oQ23 d, l, c1, L ++ cH :: b :: R⟩, buf⟩
        = ⟨⟨oQ20 d, cH :: L.reverse ++ c1 :: l, b, R⟩, buf⟩ := by
  intro L
  induction L with
  | nil =>
    intro l b R buf _
    simp only [List.length_nil, List.nil_append]
    rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add]
    rw [orun_one, orun_one]
    rw [s_O4_1 O l cH (b :: R) buf]
    rw [s_O4_h O (c1 :: l) b R buf]
    simp only [List.reverse_nil, List.nil_append, List.singleton_append]
  | cons x L' ih =>
    intro l b R buf hL
    have hx : x = c1 := hL x (List.mem_cons_self ..)
    have hL' : ∀ y ∈ L', y = c1 := fun y hy => hL y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons]
    rw [show (L'.length + 1 + 2 : ℕ) = 1 + (L'.length + 2) by omega, OTM.orun_add]
    rw [orun_one]
    subst hx
    simp only [List.cons_append]
    rw [s_O4_1 O l c1 (L' ++ cH :: b :: R) buf]
    rw [ih (c1 :: l) b R buf hL']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

/-- `oQ24` 右行越过一串 `c1`，遇 `cH` 转 `oQ20`（回到第 1 块）。 -/
theorem o5_scan {d : ℕ} (O : List Bool → Bool) :
    ∀ (L : List Γ₅) (l : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool),
      (∀ x ∈ L, x = c1) →
      (odoTM d).orun O (L.length + 2) ⟨⟨oQ24 d, l, c1, L ++ cH :: b :: R⟩, buf⟩
        = ⟨⟨oQ20 d, cH :: L.reverse ++ c1 :: l, b, R⟩, buf⟩ := by
  intro L
  induction L with
  | nil =>
    intro l b R buf _
    simp only [List.length_nil, List.nil_append]
    rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add]
    rw [orun_one, orun_one]
    rw [s_O5_cons O l c1 cH (b :: R) buf (by decide)]
    rw [s_O5_h O (c1 :: l) b R buf]
    simp only [List.reverse_nil, List.nil_append, List.singleton_append]
  | cons x L' ih =>
    intro l b R buf hL
    have hx : x = c1 := hL x (List.mem_cons_self ..)
    have hL' : ∀ y ∈ L', y = c1 := fun y hy => hL y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons]
    rw [show (L'.length + 1 + 2 : ℕ) = 1 + (L'.length + 2) by omega, OTM.orun_add]
    rw [orun_one]
    subst hx
    simp only [List.cons_append]
    rw [s_O5_cons O l c1 c1 (L' ++ cH :: b :: R) buf (by decide)]
    rw [ih (c1 :: l) b R buf hL']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

/-- `oQ25` 左行回到最左 `cC`，再转 `oQ24`。 -/
theorem ob_left {d : ℕ} (O : List Bool → Bool) :
    ∀ (L : List Γ₅) (g : Γ₅) (R : List Γ₅) (buf : List Bool),
      (∀ x ∈ L, x ≠ cC) → g ≠ cC →
      (odoTM d).orun O (L.length + 2) ⟨⟨oQ25 d, L ++ [cC], g, R⟩, buf⟩
        = ⟨⟨oQ24 d, [], cC, L.reverse ++ g :: R⟩, buf⟩ := by
  intro L
  induction L with
  | nil =>
    intro g R buf _ hg
    simp only [List.length_nil, List.nil_append]
    rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add]
    rw [orun_one, orun_one]
    rw [s_OB_cons O [] g cC R buf hg]
    rw [s_OB_c O [] (g :: R) buf]
    simp only [List.reverse_nil, List.nil_append]
  | cons x L' ih =>
    intro g R buf hL hg
    have hx : x ≠ cC := hL x (List.mem_cons_self ..)
    have hL' : ∀ y ∈ L', y ≠ cC := fun y hy => hL y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons]
    rw [show (L'.length + 1 + 2 : ℕ) = 1 + (L'.length + 2) by omega, OTM.orun_add]
    rw [orun_one]
    simp only [List.cons_append]
    rw [s_OB_cons O (L' ++ [cC]) g x R buf hg]
    rw [ih x (g :: R) buf hL' hx]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

/-! ## §5 设置段（仿真对过数的分段账；`x = 1^n`）

**数值真值**（见 `../NOTES_L21_ODO_SIM.md` §2/§4，逐例仿真核对）：

* 设置段总步数 `4n+7+d`，其中 `oQ0→oQ2` 用 `n+1`、`oQ2→oQ5` 用 `n+3`、`oQ5→oQ7` 用 `n+1`、
  `oQ7→oQ9` 用 `n+1`、`oQ9` 用 1、预算链用 `d`；
* 出 `oQ17` 时带子 `cC 1^{d-1} cH 1^n ␣`、缓冲 `1^n ␣ 1^n`。

本节先落两条最基础的分段引理（`oQ0→oQ2`、`oQ3` 左扫），供后续 run 定理拼接。 -/

/-- 全 `1` 的块。 -/
def odoAll (n : ℕ) : List Γ₅ := List.replicate n c1

theorem odoAll_ne {n : ℕ} : ∀ y ∈ odoAll n, y ≠ c0 := by
  intro y hy
  simp only [odoAll, List.mem_replicate] at hy
  rw [hy.2]
  decide

theorem odoAll_succ (n : ℕ) : odoAll (n + 1) = c1 :: odoAll n := by
  simp only [odoAll, List.replicate_succ]

/-- `oQ2` 在空白上左移（左上下文非空）。 -/
theorem s_oQ2_c0 {d : ℕ} (O : List Bool → Bool) (b : Γ₅) (l : List Γ₅) (R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ2 d, b :: l, c0, R⟩, buf⟩ =
      ⟨⟨oQ3 d, l, b, c0 :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ2 d) c0 = (oQ3 d, c0, Dir.left) := by
    rw [d_const 2 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ2 d) c0 = none := by
    rw [wr_const 2 c0 rfl (by decide)]
    rfl
  rw [stepL O (n := 2) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil]

/-- 第一遍：`oQ0 → oQ2`，`L.length + 2` 步，发 `1^{L.length+1} ␣`。 -/
theorem odo_p1_run {d : ℕ} (O : List Bool → Bool) (L : List Γ₅) (buf : List Bool)
    (hL : ∀ y ∈ L, y ≠ c0) :
    (odoTM d).orun O (L.length + 2) ⟨⟨oQ0 d, [], c1, L⟩, buf⟩ =
      ⟨⟨oQ2 d, L.reverse ++ [c1], c0, []⟩,
        buf ++ List.replicate (L.length + 1) true ++ [false]⟩ := by
  induction L with
  | nil =>
    rw [show ([].length + 2 : ℕ) = 1 + 1 by simp, OTM.orun_add, orun_one, orun_one]
    rw [s_oQ0_nil O [] c1 [] buf (by decide)]
    rw [s_oQ1_blank O [c1] (buf ++ [true])]
    simp
  | cons b L' ih =>
    have hb : b ≠ c0 := hL b (List.mem_cons_self ..)
    have hL' : ∀ y ∈ L', y ≠ c0 := fun y hy => hL y (List.mem_cons_of_mem b hy)
    rw [show (b :: L').length + 2 = 1 + (L'.length + 2) by
      simp only [List.length_cons]
      omega, OTM.orun_add, orun_one]
    rw [s_oQ0_cons O [] c1 b L' buf (by decide)]
    rw [p1_walk O [c1] b L' (buf ++ [true]) hb hL']
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.singleton_append, List.replicate_succ]

/-- `oQ3` 左扫到左端空白，`L.length + 2` 步（`oQ3` 走完自动进 `oQ4`）。 -/
theorem w3_run {d : ℕ} (O : List Bool → Bool) (L : List Γ₅) (g : Γ₅) (r : List Γ₅)
    (buf : List Bool) (hL : ∀ y ∈ L, y ≠ c0) (hg : g ≠ c0) :
    (odoTM d).orun O (L.length + 2) ⟨⟨oQ3 d, L, g, r⟩, buf⟩ =
      ⟨⟨oQ4 d, [], c0, (g :: L).reverse ++ r⟩, buf⟩ := by
  induction L generalizing g r buf with
  | nil =>
    rw [show ([].length + 2 : ℕ) = 1 + 1 by simp, OTM.orun_add, orun_one, orun_one]
    rw [s_oQ3_nil O g r buf hg]
    rw [s_oQ3_blank O [] (g :: r) buf]
    simp
  | cons b L' ih =>
    have hb : b ≠ c0 := hL b (List.mem_cons_self ..)
    have hL' : ∀ y ∈ L', y ≠ c0 := fun y hy => hL y (List.mem_cons_of_mem b hy)
    rw [show (b :: L').length + 2 = 1 + (L'.length + 2) by
      simp only [List.length_cons]
      omega, OTM.orun_add, orun_one]
    rw [s_oQ3_cons O L' g b r buf hg]
    rw [ih b (g :: r) buf hL' hb]
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.singleton_append]

theorem odoAll_length (n : ℕ) : (odoAll n).length = n := by
  simp only [odoAll, List.length_replicate]

theorem odoAll_append_c1 (n : ℕ) : odoAll n ++ [c1] = c1 :: odoAll n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show (c1 :: odoAll k) ++ [c1] = c1 :: (c1 :: odoAll k)
    rw [List.cons_append, ih]

theorem odoAll_rev_cons (n : ℕ) (t : List Γ₅) :
    (c1 :: odoAll n).reverse ++ t = c1 :: (odoAll n ++ t) := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
    show (c1 :: (c1 :: odoAll k)).reverse ++ t = c1 :: ((c1 :: odoAll k) ++ t)
    rw [List.reverse_cons, List.append_assoc, ih, ← List.append_assoc, odoAll_append_c1,
      List.cons_append]

/-- 回卷①：`oQ2 → oQ5`，`n+3` 步（`n ≥ 1`），无发射。 -/
theorem odo_rew1_run {d : ℕ} (O : List Bool → Bool) {n : ℕ} (hn : 1 ≤ n) (buf : List Bool) :
    (odoTM d).orun O (n + 3) ⟨⟨oQ2 d, odoAll n, c0, []⟩, buf⟩ =
      ⟨⟨oQ5 d, [c0], c1, odoAll (n - 1) ++ [c0]⟩, buf⟩ := by
  have h1 : (odoTM d).orun O 1 ⟨⟨oQ2 d, odoAll n, c0, []⟩, buf⟩ =
      ⟨⟨oQ3 d, odoAll (n - 1), c1, [c0]⟩, buf⟩ := by
    rw [orun_one]
    rw [show odoAll n = c1 :: odoAll (n - 1) from by
      rw [show n = (n - 1) + 1 by omega]
      exact odoAll_succ (n - 1)]
    rw [s_oQ2_c0 O c1 (odoAll (n - 1)) [] buf]
  have h2 : (odoTM d).orun O ((odoAll (n - 1)).length + 2)
      ⟨⟨oQ3 d, odoAll (n - 1), c1, [c0]⟩, buf⟩ =
      ⟨⟨oQ4 d, [], c0, (c1 :: odoAll (n - 1)).reverse ++ [c0]⟩, buf⟩ :=
    w3_run O (odoAll (n - 1)) c1 [c0] buf odoAll_ne (by decide)
  have h3 : (odoTM d).orun O 1
      ⟨⟨oQ4 d, [], c0, (c1 :: odoAll (n - 1)).reverse ++ [c0]⟩, buf⟩ =
      ⟨⟨oQ5 d, [c0], c1, odoAll (n - 1) ++ [c0]⟩, buf⟩ := by
    rw [orun_one]
    rw [odoAll_rev_cons]
    rw [s_oQ4 O [] c1 (odoAll (n - 1) ++ [c0]) buf]
  rw [show n + 3 = 1 + ((odoAll (n - 1)).length + 2 + 1) by
      rw [odoAll_length]; omega, OTM.orun_add, h1,
    show (odoAll (n - 1)).length + 2 + 1 = ((odoAll (n - 1)).length + 2) + 1 by omega,
    OTM.orun_add, h2, h3]

/-! ## §6 第二遍 `oQ5 → oQ7`、回卷② `oQ7 → oQ9` -/

/-- `replicate k a ++ (a :: l) = replicate (k+1) a ++ l`（左上下文搬运）。 -/
theorem odo_rep_cons_append (k : ℕ) (a : Γ₅) (l : List Γ₅) :
    List.replicate k a ++ (a :: l) = List.replicate (k + 1) a ++ l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    show a :: (List.replicate k a ++ (a :: l)) = a :: (List.replicate (k + 1) a ++ l)
    rw [ih]

/-- 全 `1` 块反转不变。 -/
theorem odoAll_reverse (n : ℕ) : (odoAll n).reverse = odoAll n := by
  simp only [odoAll, List.reverse_replicate]

@[simp] theorem bitOf_c1 : bitOf c1 = true := rfl

/-- 全 `1` 块发射全 `true`。 -/
theorem map_bitOf_odoAll (k : ℕ) : (odoAll k).map bitOf = List.replicate k true := by
  simp only [odoAll, List.map_replicate, bitOf_c1]

/-- 第二遍扫描：`oQ6` 右扫 `g :: M`，`M.length + 2` 步，停在 `oQ7`。 -/
theorem w6_run {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (M : List Γ₅)
    (buf : List Bool) (hg : g ≠ c0) (hM : ∀ y ∈ M, y ≠ c0) :
    (odoTM d).orun O (M.length + 2) ⟨⟨oQ6 d, l, g, M ++ [c0]⟩, buf⟩ =
      ⟨⟨oQ7 d, List.replicate M.length c1 ++ l, c1, [c0]⟩, buf ++ (g :: M).map bitOf⟩ := by
  induction M generalizing l g buf with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.map_cons, List.map_nil]
    rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add, orun_one, orun_one]
    rw [s_oQ6_cons (d := d) O l g c0 [] buf hg]
    rw [s_oQ6_blank (d := d) O l c1 [] (buf ++ [bitOf g])]
    simp
  | cons x M' ih =>
    have hx : x ≠ c0 := hM x (List.mem_cons_self ..)
    have hM' : ∀ y ∈ M', y ≠ c0 := fun y hy => hM y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons]
    rw [show (M'.length + 1 + 2 : ℕ) = 1 + (M'.length + 2) by omega, OTM.orun_add, orun_one]
    rw [show (x :: M') ++ [c0] = x :: (M' ++ [c0]) from List.cons_append ..]
    rw [s_oQ6_cons (d := d) O l g x (M' ++ [c0]) buf hg]
    rw [ih (c1 :: l) x (buf ++ [bitOf g]) hx hM']
    simp only [List.map_cons, List.cons_append, List.append_assoc, List.singleton_append,
      List.nil_append, odo_rep_cons_append]

/-- 第二遍总装：`oQ5 → oQ7`，`n+1` 步（`n ≥ 1`），发 `x`。 -/
theorem odo_p2_run {d : ℕ} (O : List Bool → Bool) {n : ℕ} (hn : 1 ≤ n) (buf : List Bool) :
    (odoTM d).orun O (n + 1) ⟨⟨oQ5 d, [c0], c1, odoAll (n - 1) ++ [c0]⟩, buf⟩ =
      ⟨⟨oQ7 d, odoAll (n - 1) ++ [c0], c1, [c0]⟩, buf ++ List.replicate n true⟩ := by
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    rw [show (1 + 1 : ℕ) = 1 + 1 from rfl, OTM.orun_add, orun_one, orun_one]
    rw [show odoAll (1 - 1) = [] from rfl]
    simp only [List.nil_append]
    rw [s_oQ5_cons (d := d) O [c0] c1 c0 [] buf (by decide)]
    rw [s_oQ6_blank (d := d) O [c0] c1 [] (buf ++ [bitOf c1])]
    rfl
  · have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [show n + 1 = 1 + ((n - 2) + 2) by omega, OTM.orun_add, orun_one]
    rw [show odoAll (n - 1) ++ [c0] = c1 :: (odoAll (n - 2) ++ [c0]) from by
      rw [h1, odoAll_succ, List.cons_append]]
    rw [s_oQ5_cons (d := d) O [c0] c1 c1 (odoAll (n - 2) ++ [c0]) buf (by decide)]
    simp only [odoAll]
    rw [show n - 2 + 2 = (List.replicate (n - 2) c1).length + 2 by
      rw [List.length_replicate]]
    rw [w6_run (d := d) O (c1 :: [c0]) c1 (List.replicate (n - 2) c1) (buf ++ [bitOf c1])
      (by decide) (fun y hy => odoAll_ne y hy)]
    rw [List.length_replicate]
    simp only [odoAll, List.map_cons, List.map_replicate, bitOf_c1]
    have hbuf : buf ++ [true] ++ true :: List.replicate (n - 2) true
        = buf ++ List.replicate n true := by
      conv_rhs =>
        rw [show n = (n - 2) + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
      simp only [List.cons_append, List.nil_append, List.singleton_append, List.append_assoc]
    rw [odo_rep_cons_append, List.replicate_succ, List.cons_append, hbuf]

/-- 回卷②的扫描：`oQ8` 左扫到左端空白，`k+2` 步，`oQ8 → oQ9`。 -/
theorem w8_run {d : ℕ} (O : List Bool → Bool) (k : ℕ) (g : Γ₅) (r : List Γ₅) (buf : List Bool)
    (hg : g ≠ c0) :
    (odoTM d).orun O (k + 2) ⟨⟨oQ8 d, List.replicate k c1 ++ [c0], g, r⟩, buf⟩ =
      ⟨⟨oQ9 d, [], c0, List.replicate k c1 ++ (g :: r)⟩, buf⟩ := by
  induction k generalizing g r buf with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add, orun_one, orun_one]
    rw [s_oQ8_cons (d := d) O [] g c0 r buf hg]
    rw [s_oQ8_blank (d := d) O [] (g :: r) buf]
  | succ k ih =>
    rw [show (k + 1 + 2 : ℕ) = 1 + (k + 2) by omega, OTM.orun_add, orun_one]
    rw [show List.replicate (k + 1) c1 ++ [c0] = c1 :: (List.replicate k c1 ++ [c0]) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [s_oQ8_cons (d := d) O (List.replicate k c1 ++ [c0]) g c1 r buf hg]
    rw [ih c1 (g :: r) buf (by decide)]
    simp only [List.cons_append, odo_rep_cons_append]

/-- 回卷②总装：`oQ7 → oQ9`，`n+1` 步（`n ≥ 1`），无发射。 -/
theorem odo_rew2_run {d : ℕ} (O : List Bool → Bool) {n : ℕ} (hn : 1 ≤ n) (buf : List Bool) :
    (odoTM d).orun O (n + 1) ⟨⟨oQ7 d, odoAll (n - 1) ++ [c0], c1, [c0]⟩, buf⟩ =
      ⟨⟨oQ9 d, [], c0, odoAll n ++ [c0]⟩, buf⟩ := by
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    rw [show (1 + 1 : ℕ) = 1 + 1 from rfl, OTM.orun_add, orun_one, orun_one]
    rw [show odoAll (1 - 1) = [] from rfl]
    simp only [List.nil_append]
    rw [s_oQ7 (d := d) O [] c1 c0 [c0] buf (by decide)]
    rw [s_oQ8_blank (d := d) O [] (c1 :: [c0]) buf]
    rfl
  · have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [show n + 1 = 1 + ((n - 2) + 2) by omega, OTM.orun_add, orun_one]
    rw [show odoAll (n - 1) ++ [c0] = c1 :: (odoAll (n - 2) ++ [c0]) from by
      rw [h1, odoAll_succ, List.cons_append]]
    rw [s_oQ7 (d := d) O (odoAll (n - 2) ++ [c0]) c1 c1 [c0] buf (by decide)]
    simp only [odoAll]
    rw [w8_run (d := d) O (n - 2) c1 (c1 :: [c0]) buf (by decide)]
    simp only [odo_rep_cons_append]
    rw [show n - 2 + 1 + 1 = n by omega]

/-! ## §7 预算链 `bud0 → oQ17`（`d` 步） -/

/-- 预算链上的一步 `δ`（非最后一步）。 -/
theorem d_bud_step {d : ℕ} (i : ℕ) (hi : i < d) (h : i + 1 < d) (g : Γ₅) :
    (odoTM d).δ (bud d i hi) g = (bud d (i + 1) h, c1, Dir.left) := by
  have hA : ¬ ((bud d i hi).val < 30) := by rw [bud_val]; omega
  have hB : (bud d i hi).val < 30 + d := by rw [bud_val]; omega
  have hE : ¬ ((bud d i hi).val + 1 = 30 + d) := by rw [bud_val]; omega
  simp only [odoTM]
  rw [if_neg hA, dif_pos hB, if_neg hE]
  rfl

/-- 预算链上的一步 `δ`（最后一步）。 -/
theorem d_bud_last {d : ℕ} (i : ℕ) (hi : i < d) (h : i + 1 = d) (g : Γ₅) :
    (odoTM d).δ (bud d i hi) g = (oQ17 d, cC, Dir.right) := by
  have hA : ¬ ((bud d i hi).val < 30) := by rw [bud_val]; omega
  have hB : (bud d i hi).val < 30 + d := by rw [bud_val]; omega
  have hE : (bud d i hi).val + 1 = 30 + d := by rw [bud_val]; omega
  simp only [odoTM]
  rw [if_neg hA, dif_pos hB, if_pos hE]

/-- 预算链不发射。 -/
theorem wr_bud {d : ℕ} (i : ℕ) (hi : i < d) (g : Γ₅) :
    (odoTM d).wr (bud d i hi) g = none := by
  have hA : ¬ ((bud d i hi).val < 30) := by rw [bud_val]; omega
  have hB : (bud d i hi).val < 30 + d := by rw [bud_val]; omega
  simp only [odoTM]
  rw [if_neg hA, if_pos hB]

/-- 预算链一步（非最后一步）。 -/
theorem s_bud {d : ℕ} (O : List Bool → Bool) (i : ℕ) (hi : i < d) (R : List Γ₅) (buf : List Bool)
    (h : i + 1 ≠ d) :
    (odoTM d).ostep O ⟨⟨bud d i hi, [], c0, R⟩, buf⟩ =
      ⟨⟨bud d (i + 1) (by omega), [], c0, c1 :: R⟩, buf⟩ := by
  have hδ := d_bud_step i hi (by omega) c0
  rw [hstep O (by rw [bud_val]; omega) (by rw [bud_val]; omega) (by rw [bud_val]; omega)
    hδ (wr_bud i hi c0)]
  simp only [Option.toList_none, List.append_nil]
  rfl

/-- 预算链一步（最后一步，`d ≥ 2`：右邻是 `c1`）。 -/
theorem s_bud_last {d : ℕ} (hd : 2 ≤ d) (O : List Bool → Bool) (R' : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨bud d (d - 1) (by omega), [], c0, c1 :: R'⟩, buf⟩ =
      ⟨⟨oQ17 d, [cC], c1, R'⟩, buf⟩ := by
  have hδ := d_bud_last (d := d) (d - 1) (by omega) (by omega) c0
  rw [hstep O (by rw [bud_val]; omega) (by rw [bud_val]; omega) (by rw [bud_val]; omega)
    hδ (wr_bud (d - 1) (by omega) c0)]
  simp only [Option.toList_none, List.append_nil]
  rfl

/-- 预算链前 `i` 步的形状。 -/
theorem bud_run {d : ℕ} (O : List Bool → Bool) (R : List Γ₅) (buf : List Bool) :
    ∀ (i : ℕ) (hi : i < d),
      (odoTM d).orun O i ⟨⟨bud0 d, [], c0, cH :: R⟩, buf⟩ =
        ⟨⟨bud d i hi, [], c0, List.replicate i c1 ++ cH :: R⟩, buf⟩ := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk' : k < d := by omega
    calc (odoTM d).orun O (k + 1) ⟨⟨bud0 d, [], c0, cH :: R⟩, buf⟩
        = (odoTM d).orun O 1
            ((odoTM d).orun O k ⟨⟨bud0 d, [], c0, cH :: R⟩, buf⟩) := by
          rw [OTM.orun_add]
      _ = (odoTM d).orun O 1
            ⟨⟨bud d k hk', [], c0, List.replicate k c1 ++ cH :: R⟩, buf⟩ := by
          rw [ih hk']
      _ = ⟨⟨bud d (k + 1) hk, [], c0, List.replicate (k + 1) c1 ++ cH :: R⟩, buf⟩ := by
          rw [orun_one, s_bud (d := d) O k hk' (List.replicate k c1 ++ cH :: R) buf (by omega)]
          simp only [List.replicate_succ, List.cons_append]

/-- 预算链总装（`d ≥ 2`）：`bud0 → oQ17`，`d` 步。 -/
theorem bud_run_ge2 {d : ℕ} (hd : 2 ≤ d) (O : List Bool → Bool) (R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).orun O d ⟨⟨bud0 d, [], c0, cH :: R⟩, buf⟩ =
      ⟨⟨oQ17 d, [cC], c1, List.replicate (d - 2) c1 ++ cH :: R⟩, buf⟩ := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  calc (odoTM (e + 1)).orun O (e + 1) ⟨⟨bud0 (e + 1), [], c0, cH :: R⟩, buf⟩
      = (odoTM (e + 1)).orun O 1
          ((odoTM (e + 1)).orun O e ⟨⟨bud0 (e + 1), [], c0, cH :: R⟩, buf⟩) := by
        rw [OTM.orun_add]
    _ = (odoTM (e + 1)).orun O 1
          ⟨⟨bud (e + 1) e (by omega), [], c0, List.replicate e c1 ++ cH :: R⟩, buf⟩ := by
        rw [bud_run O R buf e (by omega)]
    _ = ⟨⟨oQ17 (e + 1), [cC], c1, List.replicate (e + 1 - 2) c1 ++ cH :: R⟩, buf⟩ := by
        have hrep : List.replicate e c1 = c1 :: List.replicate (e + 1 - 2) c1 := by
          conv_lhs => rw [show e = (e + 1 - 2) + 1 by omega]
          rw [List.replicate_succ]
        rw [orun_one, hrep, List.cons_append]
        exact s_bud_last (by omega : 2 ≤ e + 1) O (List.replicate (e + 1 - 2) c1 ++ cH :: R) buf

/-- 预算链一步（`d = 1`：右邻是 `cH`）。 -/
theorem s_bud_last_one {d : ℕ} (hd : d = 1) (O : List Bool → Bool) (R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨bud0 d, [], c0, cH :: R⟩, buf⟩ =
      ⟨⟨oQ17 d, [cC], cH, R⟩, buf⟩ := by
  subst hd
  have hb : (bud0 1) = bud 1 0 (by omega) := rfl
  have hv : (bud0 1).val = 30 := rfl
  have hδ : (odoTM 1).δ (bud0 1) c0 = (oQ17 1, cC, Dir.right) := by
    rw [hb]; exact d_bud_last (d := 1) 0 (by omega) (by omega) c0
  have hwr : (odoTM 1).wr (bud0 1) c0 = none := by
    rw [hb]; exact wr_bud (d := 1) 0 (by omega) c0
  rw [hstep O (by omega) (by omega) (by omega) hδ hwr]
  simp only [Option.toList_none, List.append_nil]
  rfl

/-! ## §8 设置段总装 `oQ0 → oQ17`：`4n+7+d` 步

输入块 `1^n`。出口带子 `cC 1^{d-1} cH 1^n ␣`，缓冲 `1^n ␣ 1^n`。 -/

/-- 设置段（`d ≥ 2`）：`4n+7+d` 步，`oQ0 → oQ17`。 -/
theorem odo_setup_run {d : ℕ} (hd : 2 ≤ d) (O : List Bool → Bool) {n : ℕ} (hn : 1 ≤ n) :
    (odoTM d).orun O (4 * n + 7 + d) ⟨⟨oQ0 d, [], c1, odoAll (n - 1)⟩, []⟩ =
      ⟨⟨oQ17 d, [cC], c1, List.replicate (d - 2) c1 ++ cH :: (odoAll n ++ [c0])⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ := by
  have h1 : (odoTM d).orun O (n + 1) ⟨⟨oQ0 d, [], c1, odoAll (n - 1)⟩, []⟩ =
      ⟨⟨oQ2 d, odoAll n, c0, []⟩, List.replicate n true ++ [false]⟩ := by
    have hp := odo_p1_run (d := d) O (odoAll (n - 1)) [] odoAll_ne
    rw [odoAll_length, show n - 1 + 2 = n + 1 by omega, odoAll_reverse, odoAll_append_c1,
      ← odoAll_succ, show n - 1 + 1 = n by omega] at hp
    exact hp
  have h2 := odo_rew1_run (d := d) O hn (List.replicate n true ++ [false])
  have h3 := odo_p2_run (d := d) O hn (List.replicate n true ++ [false])
  have h4 := odo_rew2_run (d := d) O hn (List.replicate n true ++ [false] ++ List.replicate n true)
  have h5 : (odoTM d).orun O 1
      ⟨⟨oQ9 d, [], c0, odoAll n ++ [c0]⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ =
      ⟨⟨bud0 d, [], c0, cH :: (odoAll n ++ [c0])⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ := by
    rw [orun_one, s_oQ9 (d := d)]
  have h6 := bud_run_ge2 hd O (odoAll n ++ [c0])
    (List.replicate n true ++ [false] ++ List.replicate n true)
  rw [show 4 * n + 7 + d
      = (n + 1) + ((n + 3) + ((n + 1) + ((n + 1) + (1 + d)))) by omega]
  rw [OTM.orun_add, h1, OTM.orun_add, h2, OTM.orun_add, h3, OTM.orun_add, h4,
    OTM.orun_add, h5]
  exact h6

/-- 设置段（`d = 1`）：`4n+8` 步，`oQ0 → oQ17`。 -/
theorem odo_setup_run_one {d : ℕ} (hd : d = 1) (O : List Bool → Bool) {n : ℕ} (hn : 1 ≤ n) :
    (odoTM d).orun O (4 * n + 7 + d) ⟨⟨oQ0 d, [], c1, odoAll (n - 1)⟩, []⟩ =
      ⟨⟨oQ17 d, [cC], cH, odoAll n ++ [c0]⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ := by
  have h1 : (odoTM d).orun O (n + 1) ⟨⟨oQ0 d, [], c1, odoAll (n - 1)⟩, []⟩ =
      ⟨⟨oQ2 d, odoAll n, c0, []⟩, List.replicate n true ++ [false]⟩ := by
    have hp := odo_p1_run (d := d) O (odoAll (n - 1)) [] odoAll_ne
    rw [odoAll_length, show n - 1 + 2 = n + 1 by omega, odoAll_reverse, odoAll_append_c1,
      ← odoAll_succ, show n - 1 + 1 = n by omega] at hp
    exact hp
  have h2 := odo_rew1_run (d := d) O hn (List.replicate n true ++ [false])
  have h3 := odo_p2_run (d := d) O hn (List.replicate n true ++ [false])
  have h4 := odo_rew2_run (d := d) O hn (List.replicate n true ++ [false] ++ List.replicate n true)
  have h5 : (odoTM d).orun O 1
      ⟨⟨oQ9 d, [], c0, odoAll n ++ [c0]⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ =
      ⟨⟨bud0 d, [], c0, cH :: (odoAll n ++ [c0])⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ := by
    rw [orun_one, s_oQ9 (d := d)]
  have h6 := s_bud_last_one hd O (odoAll n ++ [c0])
    (List.replicate n true ++ [false] ++ List.replicate n true)
  rw [show 4 * n + 7 + d
      = (n + 1) + ((n + 3) + ((n + 1) + ((n + 1) + (1 + 1)))) by omega]
  rw [OTM.orun_add, h1, OTM.orun_add, h2, OTM.orun_add, h3, OTM.orun_add, h4,
    OTM.orun_add, h5, orun_one, h6]

/-! ## §8b 设置段的内容一般化（任意块，`_gen`）

§8 的引理只对全 `1` 输入块成立。但机器在 `oQ0..oQ9` 上**不看块内容**：
`δ` 只区分「空白 / 非空白」，发射位取 `bitOf`。所以整段对任意非空白块同构。
一般化后的链路：

* 第一遍「量长」：块原样保留，缓冲 `1^n ␣`（`n` = 块长）；
* 回卷①：到块首格；
* 第二遍「抄内容 + 改写」：缓冲追加块内容位，块改写成 `1^n`；
* 之后 `odo_rew2_run` / `s_oQ9` / `bud_run_ge2` **原样可用**（只依赖「块是 `1^n`」）。

出口：带子 `cC 1^{d-1} cH 1^n ␣`，缓冲 `1^n ␣ x`（`x` = 块内容位）。 -/

/-- 第一遍（任意块）：`oQ0 → oQ2`，`L.length + 2` 步，发 `1^{L.length+1} ␣`，块原样不动。 -/
theorem odo_p1_run_gen {d : ℕ} (O : List Bool → Bool) (g₀ : Γ₅) (L : List Γ₅) (buf : List Bool)
    (hg : g₀ ≠ c0) (hL : ∀ y ∈ L, y ≠ c0) :
    (odoTM d).orun O (L.length + 2) ⟨⟨oQ0 d, [], g₀, L⟩, buf⟩ =
      ⟨⟨oQ2 d, L.reverse ++ [g₀], c0, []⟩,
        buf ++ List.replicate (L.length + 1) true ++ [false]⟩ := by
  induction L generalizing buf with
  | nil =>
    rw [show ([].length + 2 : ℕ) = 1 + 1 by simp, OTM.orun_add, orun_one, orun_one]
    rw [s_oQ0_nil O [] g₀ [] buf hg]
    rw [s_oQ1_blank O [g₀] (buf ++ [true])]
    simp
  | cons b L' ih =>
    have hb : b ≠ c0 := hL b (List.mem_cons_self ..)
    have hL' : ∀ y ∈ L', y ≠ c0 := fun y hy => hL y (List.mem_cons_of_mem b hy)
    rw [show (b :: L').length + 2 = 1 + (L'.length + 2) by
      simp only [List.length_cons]
      omega, OTM.orun_add, orun_one]
    rw [s_oQ0_cons O [] g₀ b L' buf hg]
    rw [p1_walk O [g₀] b L' (buf ++ [true]) hb hL']
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.singleton_append, List.replicate_succ]

/-- 回卷①（任意块）：`oQ2 → oQ5`，`L.length + 3` 步。左上下文 `L` ⇒ 块 = `L.reverse`；
出口头在块首格 `hd`（`hrev : L.reverse = hd :: tl`），左上下文 `[c0]`，右带 `tl ++ [c0]`。 -/
theorem odo_rew1_run_gen {d : ℕ} (O : List Bool → Bool) (L : List Γ₅) (hd : Γ₅) (tl : List Γ₅)
    (buf : List Bool) (hL : ∀ y ∈ L, y ≠ c0) (hrev : L.reverse = hd :: tl) :
    (odoTM d).orun O (L.length + 3) ⟨⟨oQ2 d, L, c0, []⟩, buf⟩ =
      ⟨⟨oQ5 d, [c0], hd, tl ++ [c0]⟩, buf⟩ := by
  cases L with
  | nil => simp at hrev
  | cons b l =>
    have hb : b ≠ c0 := hL b (List.mem_cons_self ..)
    have hl : ∀ y ∈ l, y ≠ c0 := fun y hy => hL y (List.mem_cons_of_mem b hy)
    have h1 : (odoTM d).orun O 1 ⟨⟨oQ2 d, b :: l, c0, []⟩, buf⟩ =
        ⟨⟨oQ3 d, l, b, [c0]⟩, buf⟩ := by
      rw [orun_one]
      exact s_oQ2_c0 O b l [] buf
    have h2 : (odoTM d).orun O (l.length + 2) ⟨⟨oQ3 d, l, b, [c0]⟩, buf⟩ =
        ⟨⟨oQ4 d, [], c0, (b :: l).reverse ++ [c0]⟩, buf⟩ :=
      w3_run O l b [c0] buf hl hb
    have h3 : (odoTM d).orun O 1 ⟨⟨oQ4 d, [], c0, hd :: (tl ++ [c0])⟩, buf⟩ =
        ⟨⟨oQ5 d, [c0], hd, tl ++ [c0]⟩, buf⟩ := by
      rw [orun_one]
      exact s_oQ4 O [] hd (tl ++ [c0]) buf
    rw [show (b :: l).length + 3 = 1 + ((l.length + 2) + 1) by
      simp only [List.length_cons]
      omega]
    rw [OTM.orun_add, h1, OTM.orun_add, h2]
    rw [show (b :: l).reverse ++ [c0] = hd :: (tl ++ [c0]) by rw [hrev, List.cons_append]]
    exact h3

/-- 第二遍（任意块）：`oQ5 → oQ7`，`T.length + 2` 步；块改写成全 `1`，缓冲追加内容位。 -/
theorem odo_p2_run_gen {d : ℕ} (O : List Bool → Bool) (g₀ : Γ₅) (T : List Γ₅) (buf : List Bool)
    (hg : g₀ ≠ c0) (hT : ∀ y ∈ T, y ≠ c0) :
    (odoTM d).orun O (T.length + 2) ⟨⟨oQ5 d, [c0], g₀, T ++ [c0]⟩, buf⟩ =
      ⟨⟨oQ7 d, List.replicate T.length c1 ++ [c0], c1, [c0]⟩,
        buf ++ (g₀ :: T).map bitOf⟩ := by
  cases T with
  | nil =>
    rw [show ([].length + 2 : ℕ) = 1 + 1 by simp, OTM.orun_add, orun_one, orun_one]
    simp only [List.nil_append]
    rw [s_oQ5_cons O [c0] g₀ c0 [] buf hg]
    rw [s_oQ6_blank O [c0] c1 [] (buf ++ [bitOf g₀])]
    simp
  | cons b T' =>
    have hb : b ≠ c0 := hT b (List.mem_cons_self ..)
    have hT' : ∀ y ∈ T', y ≠ c0 := fun y hy => hT y (List.mem_cons_of_mem b hy)
    have h1 : (odoTM d).orun O 1 ⟨⟨oQ5 d, [c0], g₀, b :: (T' ++ [c0])⟩, buf⟩ =
        ⟨⟨oQ6 d, c1 :: [c0], b, T' ++ [c0]⟩, buf ++ [bitOf g₀]⟩ := by
      rw [orun_one]
      exact s_oQ5_cons O [c0] g₀ b (T' ++ [c0]) buf hg
    have h2 : (odoTM d).orun O (T'.length + 2)
        ⟨⟨oQ6 d, c1 :: [c0], b, T' ++ [c0]⟩, buf ++ [bitOf g₀]⟩ =
        ⟨⟨oQ7 d, List.replicate T'.length c1 ++ (c1 :: [c0]), c1, [c0]⟩,
          (buf ++ [bitOf g₀]) ++ (b :: T').map bitOf⟩ :=
      w6_run O (c1 :: [c0]) b T' (buf ++ [bitOf g₀]) hb hT'
    rw [show (b :: T').length + 2 = 1 + (T'.length + 2) by
      simp only [List.length_cons]
      omega, OTM.orun_add]
    rw [show (b :: T') ++ [c0] = b :: (T' ++ [c0]) from List.cons_append ..]
    rw [h1, h2]
    simp only [List.length_cons, List.map_cons, List.cons_append, List.append_assoc,
      List.singleton_append, List.nil_append, odo_rep_cons_append]

/-- 设置段一般化（`d ≥ 2`，任意非空白块 `g₀ :: T`）：`4*(T.length+1)+7+d` 步，
`oQ0 → oQ17`；带子 `cC 1^{d-1} cH 1^n ␣`（`n = T.length+1`），
缓冲 `1^n ␣ x`（`x = (g₀::T).map bitOf` = 块内容位）。 -/
theorem odo_setup_run_gen {d : ℕ} (hd : 2 ≤ d) (O : List Bool → Bool) (g₀ : Γ₅) (T : List Γ₅)
    (hg : g₀ ≠ c0) (hT : ∀ y ∈ T, y ≠ c0) :
    (odoTM d).orun O (4 * (T.length + 1) + 7 + d) ⟨⟨oQ0 d, [], g₀, T⟩, []⟩ =
      ⟨⟨oQ17 d, [cC], c1,
          List.replicate (d - 2) c1 ++ cH :: (odoAll (T.length + 1) ++ [c0])⟩,
        List.replicate (T.length + 1) true ++ [false] ++ (g₀ :: T).map bitOf⟩ := by
  -- 第一遍：量长（块原样保留）
  have h1 : (odoTM d).orun O (T.length + 2) ⟨⟨oQ0 d, [], g₀, T⟩, []⟩ =
      ⟨⟨oQ2 d, T.reverse ++ [g₀], c0, []⟩,
        List.replicate (T.length + 1) true ++ [false]⟩ :=
    odo_p1_run_gen O g₀ T [] hg hT
  -- 回卷①：到块首格
  have hrev : (T.reverse ++ [g₀]).reverse = g₀ :: T := by
    rw [List.reverse_append, List.reverse_reverse, List.reverse_singleton, List.singleton_append]
  have hL : ∀ y ∈ T.reverse ++ [g₀], y ≠ c0 := by
    intro y hy
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hT y hy
    · exact hg
  have h2 : (odoTM d).orun O (T.length + 4)
      ⟨⟨oQ2 d, T.reverse ++ [g₀], c0, []⟩,
        List.replicate (T.length + 1) true ++ [false]⟩ =
      ⟨⟨oQ5 d, [c0], g₀, T ++ [c0]⟩,
        List.replicate (T.length + 1) true ++ [false]⟩ := by
    have h := odo_rew1_run_gen (d := d) O (T.reverse ++ [g₀]) g₀ T
      (List.replicate (T.length + 1) true ++ [false]) hL hrev
    rw [show (T.reverse ++ [g₀]).length + 3 = T.length + 4 by
      rw [List.length_append, List.length_reverse, List.length_singleton]] at h
    exact h
  -- 第二遍：抄内容 + 改写成 `1^n`
  have h3 : (odoTM d).orun O (T.length + 2)
      ⟨⟨oQ5 d, [c0], g₀, T ++ [c0]⟩,
        List.replicate (T.length + 1) true ++ [false]⟩ =
      ⟨⟨oQ7 d, odoAll T.length ++ [c0], c1, [c0]⟩,
        List.replicate (T.length + 1) true ++ [false] ++ (g₀ :: T).map bitOf⟩ := by
    have h := odo_p2_run_gen (d := d) O g₀ T
      (List.replicate (T.length + 1) true ++ [false]) hg hT
    simpa only [odoAll] using h
  -- 回卷② / `oQ9` / 预算链：原样可用
  have h4 := odo_rew2_run (d := d) O (n := T.length + 1) (by omega)
    (List.replicate (T.length + 1) true ++ [false] ++ (g₀ :: T).map bitOf)
  rw [show (T.length + 1) - 1 = T.length by omega] at h4
  have h5 : (odoTM d).orun O 1
      ⟨⟨oQ9 d, [], c0, odoAll (T.length + 1) ++ [c0]⟩,
        List.replicate (T.length + 1) true ++ [false] ++ (g₀ :: T).map bitOf⟩ =
      ⟨⟨bud0 d, [], c0, cH :: (odoAll (T.length + 1) ++ [c0])⟩,
        List.replicate (T.length + 1) true ++ [false] ++ (g₀ :: T).map bitOf⟩ := by
    rw [orun_one, s_oQ9 (d := d)]
  have h6 := bud_run_ge2 hd O (odoAll (T.length + 1) ++ [c0])
    (List.replicate (T.length + 1) true ++ [false] ++ (g₀ :: T).map bitOf)
  rw [show 4 * (T.length + 1) + 7 + d
      = (T.length + 2) + ((T.length + 4) + ((T.length + 2) +
          (((T.length + 1) + 1) + (1 + d)))) by omega]
  rw [OTM.orun_add, h1, OTM.orun_add, h2, OTM.orun_add, h3, OTM.orun_add, h4,
    OTM.orun_add, h5]
  exact h6

/-! ## §9 空输入（`n = 0`）出口：`oQ0 → oQ26`（`d+3` 步）

`x = []` ⇒ 缓冲 `␣ 1^d ␣`，带子不动；`d+2` 步。这是 `PrintsExactQueryAt` 的 `x = []` 支。 -/

/-- 空支链上的一步 `δ`。 -/
theorem d_emp {d : ℕ} (j : ℕ) (hj : j < d) (g : Γ₅) :
    (odoTM d).δ (emp d j hj) g =
      (if h : j + 1 < d then (emp d (j + 1) h, g, Dir.stay) else (oQ29 d, g, Dir.stay)) := by
  have hA : ¬ ((emp d j hj).val < 30) := by rw [emp_val]; omega
  have hB : ¬ ((emp d j hj).val < 30 + d) := by rw [emp_val]; omega
  simp only [odoTM]
  rw [if_neg hA, dif_neg hB]
  by_cases h : j + 1 < d
  · rw [dif_pos (by rw [emp_val]; omega), dif_pos h]
    congr 1
  · rw [dif_neg (by rw [emp_val]; omega), dif_neg h]

/-- 空支链上发 `true`。 -/
theorem wr_emp {d : ℕ} (j : ℕ) (hj : j < d) (g : Γ₅) :
    (odoTM d).wr (emp d j hj) g = some true := by
  have hA : ¬ ((emp d j hj).val < 30) := by rw [emp_val]; omega
  have hB : ¬ ((emp d j hj).val < 30 + d) := by rw [emp_val]; omega
  simp only [odoTM]
  rw [if_neg hA, if_neg hB]

/-- 空支链一步（非最后一步）：发 `true`，原地。 -/
theorem s_emp {d : ℕ} (O : List Bool → Bool) (j : ℕ) (hj : j < d) (h : j + 1 ≠ d)
    (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨emp d j hj, [], c0, []⟩, buf⟩ =
      ⟨⟨emp d (j + 1) (by omega), [], c0, []⟩, buf ++ [true]⟩ := by
  have hδ := d_emp (d := d) j hj c0
  rw [dif_pos (by omega)] at hδ
  rw [hstep O (by rw [emp_val]; omega) (by rw [emp_val]; omega) (by rw [emp_val]; omega)
    hδ (wr_emp j hj c0)]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
  rfl

/-- 空支链最后一步：发 `true`，进 `oQ29`。 -/
theorem s_emp_last {d : ℕ} (hd : 1 ≤ d) (O : List Bool → Bool) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨emp d (d - 1) (by omega), [], c0, []⟩, buf⟩ =
      ⟨⟨oQ29 d, [], c0, []⟩, buf ++ [true]⟩ := by
  have hδ := d_emp (d := d) (d - 1) (by omega) c0
  rw [dif_neg (by omega)] at hδ
  rw [hstep O (by rw [emp_val]; omega) (by rw [emp_val]; omega) (by rw [emp_val]; omega)
    hδ (wr_emp (d - 1) (by omega) c0)]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
  rfl

/-- `oQ29`：发最后一个 `false`，进询问态。 -/
theorem s_oQ29 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ29 d, l, g, R⟩, buf⟩ = ⟨⟨oQ26 d, l, g, R⟩, buf ++ [false]⟩ := by
  have hδ : (odoTM d).δ (oQ29 d) g = (oQ26 d, g, Dir.stay) := by
    rw [d_const 29 g rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ29 d) g = some false := by
    rw [wr_const 29 g rfl (by decide)]
    rfl
  rw [hstep O (by rw [oQ29_val]; omega) (by rw [oQ29_val]; omega) (by rw [oQ29_val]; omega)
    hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
  rfl

/-- 空支链前 `i` 步（`i ≤ d-1`）。 -/
theorem emp_run {d : ℕ} (hd : 1 ≤ d) (O : List Bool → Bool) :
    ∀ (i : ℕ) (hi : i < d),
      (odoTM d).orun O i ⟨⟨emp0 d, [], c0, []⟩, [false]⟩ =
        ⟨⟨emp d i hi, [], c0, []⟩, [false] ++ List.replicate i true⟩ := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk' : k < d := by omega
    have hb : emp0 d = emp d 0 (by omega) := rfl
    calc (odoTM d).orun O (k + 1) ⟨⟨emp0 d, [], c0, []⟩, [false]⟩
        = (odoTM d).orun O 1
            ((odoTM d).orun O k ⟨⟨emp0 d, [], c0, []⟩, [false]⟩) := by rw [OTM.orun_add]
      _ = (odoTM d).orun O 1 ⟨⟨emp d k hk', [], c0, []⟩, [false] ++ List.replicate k true⟩ := by
            rw [ih hk']
      _ = ⟨⟨emp d (k + 1) hk, [], c0, []⟩, [false] ++ List.replicate (k + 1) true⟩ := by
            rw [orun_one, s_emp (d := d) O k hk' (by omega)]
            simp only [List.cons_append, List.append_assoc, ← List.replicate_succ']

/-- 空输入出口：`oQ0 → oQ26`，`d+2` 步，缓冲 `␣ 1^d ␣`。 -/
theorem odo_empty_run {d : ℕ} (hd : 1 ≤ d) (O : List Bool → Bool) :
    (odoTM d).orun O (d + 2) ⟨⟨oQ0 d, [], c0, []⟩, []⟩ =
      ⟨⟨oQ26 d, [], c0, []⟩, [false] ++ List.replicate d true ++ [false]⟩ := by
  have hdm : d - 1 < d := by omega
  have h1 : (odoTM d).orun O 1 ⟨⟨oQ0 d, [], c0, []⟩, []⟩ =
      ⟨⟨emp0 d, [], c0, []⟩, [false]⟩ := by
    rw [orun_one]; exact s_oQ0_blank O [] [] []
  have h2 : (odoTM d).orun O (d - 1) ⟨⟨emp0 d, [], c0, []⟩, [false]⟩ =
      ⟨⟨emp d (d - 1) hdm, [], c0, []⟩, [false] ++ List.replicate (d - 1) true⟩ :=
    emp_run (d := d) hd O (d - 1) (by omega)
  have h3 : (odoTM d).orun O 1
      ⟨⟨emp d (d - 1) hdm, [], c0, []⟩,
        [false] ++ List.replicate (d - 1) true⟩ =
      ⟨⟨oQ29 d, [], c0, []⟩, [false] ++ List.replicate (d - 1) true ++ [true]⟩ := by
    rw [orun_one]; exact s_emp_last (d := d) hd O _
  have h4 : (odoTM d).orun O 1 ⟨⟨oQ29 d, [], c0, []⟩,
        [false] ++ List.replicate (d - 1) true ++ [true]⟩ =
      ⟨⟨oQ26 d, [], c0, []⟩, [false] ++ List.replicate (d - 1) true ++ [true] ++ [false]⟩ := by
    rw [orun_one]; exact s_oQ29 (d := d) O [] c0 [] _
  rw [show d + 2 = 1 + ((d - 1) + (1 + 1)) by omega]
  rw [OTM.orun_add, h1, OTM.orun_add, h2, OTM.orun_add, h3, h4]
  have hrep : List.replicate d true = List.replicate (d - 1) true ++ [true] := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [List.replicate_succ']
  rw [hrep]
  simp only [List.cons_append, List.append_assoc, List.nil_append, List.singleton_append]

/-! ## §10 里程表绕回出口：`oQ21`（空白）→ `oQ26`（`d+2` 步）

最后一次 tick 撞到右边空白 ⇒ 发一个 `true`、走空支链 `d` 个 `true`、再发 `oQ29` 的 `false`；
带子不动。这是全机出口（`odo_run` 的收尾段）。 -/

/-- 空支链一步（一般带子：原地不动）。 -/
theorem s_emp_gen {d : ℕ} (O : List Bool → Bool) (l R : List Γ₅) (j : ℕ) (hj : j < d)
    (h : j + 1 ≠ d) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨emp d j hj, l, c0, R⟩, buf⟩ =
      ⟨⟨emp d (j + 1) (by omega), l, c0, R⟩, buf ++ [true]⟩ := by
  have hδ := d_emp (d := d) j hj c0
  rw [dif_pos (by omega)] at hδ
  rw [hstep O (by rw [emp_val]; omega) (by rw [emp_val]; omega) (by rw [emp_val]; omega)
    hδ (wr_emp j hj c0)]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
  rfl

/-- 空支链最后一步（一般带子）。 -/
theorem s_emp_last_gen {d : ℕ} (hd : 1 ≤ d) (O : List Bool → Bool) (l R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨emp d (d - 1) (by omega), l, c0, R⟩, buf⟩ =
      ⟨⟨oQ29 d, l, c0, R⟩, buf ++ [true]⟩ := by
  have hδ := d_emp (d := d) (d - 1) (by omega) c0
  rw [dif_neg (by omega)] at hδ
  rw [hstep O (by rw [emp_val]; omega) (by rw [emp_val]; omega) (by rw [emp_val]; omega)
    hδ (wr_emp (d - 1) (by omega) c0)]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
  rfl

/-- 空支链前 `i` 步（一般带子）。 -/
theorem emp_run_gen {d : ℕ} (hd : 1 ≤ d) (O : List Bool → Bool) (l R : List Γ₅)
    (buf : List Bool) :
    ∀ (i : ℕ) (hi : i < d),
      (odoTM d).orun O i ⟨⟨emp0 d, l, c0, R⟩, buf⟩ =
        ⟨⟨emp d i hi, l, c0, R⟩, buf ++ List.replicate i true⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [show emp0 d = emp d 0 hi from
      Fin.ext (by show 30 + d = 30 + d + 0; omega)]
    rw [List.replicate_zero, List.append_nil]
    rfl
  | succ k ih =>
    intro hk
    have hk' : k < d := by omega
    have hb : emp0 d = emp d 0 (by omega) := rfl
    calc (odoTM d).orun O (k + 1) ⟨⟨emp0 d, l, c0, R⟩, buf⟩
        = (odoTM d).orun O 1
            ((odoTM d).orun O k ⟨⟨emp0 d, l, c0, R⟩, buf⟩) := by rw [OTM.orun_add]
      _ = (odoTM d).orun O 1 ⟨⟨emp d k hk', l, c0, R⟩, buf ++ List.replicate k true⟩ := by
            rw [ih hk']
      _ = ⟨⟨emp d (k + 1) hk, l, c0, R⟩, buf ++ List.replicate (k + 1) true⟩ := by
            rw [orun_one, s_emp_gen (d := d) O l R k hk' (by omega)]
            simp only [List.cons_append, List.append_assoc, ← List.replicate_succ']

/-- `oQ21` 撞空白：发 `true`，进空支链（带子不动）。 -/
theorem s_oQ21_blank {d : ℕ} (O : List Bool → Bool) (l R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ21 d, l, c0, R⟩, buf⟩ =
      ⟨⟨emp0 d, l, c0, R⟩, buf ++ [true]⟩ := by
  have hδ : (odoTM d).δ (oQ21 d) c0 = (emp0 d, c0, Dir.stay) := by
    rw [d_const 21 c0 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ21 d) c0 = some true := by
    rw [wr_const 21 c0 rfl (by decide)]
    rfl
  rw [hstep O (by rw [oQ21_val]; omega) (by rw [oQ21_val]; omega) (by rw [oQ21_val]; omega)
    hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]
  rfl

/-- **绕回出口**：`oQ21`（空白）→ `oQ26`，`d+2` 步，缓冲 `+= 1^{d+1} ␣`。 -/
theorem odo_wrap_run {d : ℕ} (hd : 1 ≤ d) (O : List Bool → Bool) (l R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).orun O (d + 2) ⟨⟨oQ21 d, l, c0, R⟩, buf⟩ =
      ⟨⟨oQ26 d, l, c0, R⟩, buf ++ true :: (List.replicate d true ++ [false])⟩ := by
  have hdm : d - 1 < d := by omega
  have h1 : (odoTM d).orun O 1 ⟨⟨oQ21 d, l, c0, R⟩, buf⟩ =
      ⟨⟨emp0 d, l, c0, R⟩, buf ++ [true]⟩ := by
    rw [orun_one]; exact s_oQ21_blank O l R buf
  have h2 : (odoTM d).orun O (d - 1) ⟨⟨emp0 d, l, c0, R⟩, buf ++ [true]⟩ =
      ⟨⟨emp d (d - 1) hdm, l, c0, R⟩, buf ++ [true] ++ List.replicate (d - 1) true⟩ :=
    emp_run_gen hd O l R (buf ++ [true]) (d - 1) hdm
  have h3 : (odoTM d).orun O 1
      ⟨⟨emp d (d - 1) hdm, l, c0, R⟩,
        buf ++ [true] ++ List.replicate (d - 1) true⟩ =
      ⟨⟨oQ29 d, l, c0, R⟩, buf ++ [true] ++ List.replicate (d - 1) true ++ [true]⟩ := by
    rw [orun_one]; exact s_emp_last_gen hd O l R _
  have h4 : (odoTM d).orun O 1
      ⟨⟨oQ29 d, l, c0, R⟩, buf ++ [true] ++ List.replicate (d - 1) true ++ [true]⟩ =
      ⟨⟨oQ26 d, l, c0, R⟩,
        buf ++ [true] ++ List.replicate (d - 1) true ++ [true] ++ [false]⟩ := by
    rw [orun_one]; exact s_oQ29 O l c0 R _
  rw [show d + 2 = 1 + ((d - 1) + (1 + 1)) by omega]
  rw [OTM.orun_add, h1, OTM.orun_add, h2, OTM.orun_add, h3, h4]
  have hrep : List.replicate d true = List.replicate (d - 1) true ++ [true] := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [List.replicate_succ']
  rw [hrep]
  simp only [List.cons_append, List.append_assoc, List.nil_append, List.singleton_append]

/-! ## §11 `oQ17` / `oQ21` 的单步（tick 段入口用；下一步做不变量时直接用） -/

/-- `oQ17` 消耗一格预算：`c1` → 写 `cX`，进 `oQ18`。 -/
theorem s_oQ17_c1 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ17 d, l, c1, b :: R⟩, buf⟩ = ⟨⟨oQ18 d, cX :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ17 d) c1 = (oQ18 d, cX, Dir.right) := by
    rw [d_const 17 c1 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ17 d) c1 = none := by
    rw [wr_const 17 c1 rfl (by decide)]
    rfl
  rw [stepR O (n := 17) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil]

/-- `oQ17` 在 `cX` 上左移。 -/
theorem s_oQ17_cX {d : ℕ} (O : List Bool → Bool) (b : Γ₅) (l : List Γ₅) (R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ17 d, b :: l, cX, R⟩, buf⟩ = ⟨⟨oQ17 d, l, b, cX :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ17 d) cX = (oQ17 d, cX, Dir.left) := by
    rw [d_const 17 cX rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ17 d) cX = none := by
    rw [wr_const 17 cX rfl (by decide)]
    rfl
  rw [stepL O (n := 17) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil]

/-- `oQ17` 在 `cC`（预算耗尽）：原地进 `oQ14`。 -/
theorem s_oQ17_cC {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ17 d, l, cC, R⟩, buf⟩ = ⟨⟨oQ14 d, l, cC, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ17 d) cC = (oQ14 d, cC, Dir.stay) := by
    rw [d_const 17 cC rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ17 d) cC = none := by
    rw [wr_const 17 cC rfl (by decide)]
    rfl
  rw [stepS O (n := 17) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil]

/-- `oQ17` 在 `cH` 上（`d = 1` 的入口）：右移进 `oQ20`。 -/
theorem s_oQ17_cH {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : Γ₅) (R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ17 d, l, cH, b :: R⟩, buf⟩ = ⟨⟨oQ20 d, cH :: l, b, R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ17 d) cH = (oQ20 d, cH, Dir.right) := by
    rw [d_const 17 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ17 d) cH = none := by
    rw [wr_const 17 cH rfl (by decide)]
    rfl
  rw [stepR O (n := 17) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil]

/-- `oQ21` 看到 `c1`：发 `true`，原地进 `oQ25`（本 tick 结束、不进位）。 -/
theorem s_oQ21_c1 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (R : List Γ₅) (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ21 d, l, c1, R⟩, buf⟩ = ⟨⟨oQ25 d, l, c1, R⟩, buf ++ [true]⟩ := by
  have hδ : (odoTM d).δ (oQ21 d) c1 = (oQ25 d, c1, Dir.stay) := by
    rw [d_const 21 c1 rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ21 d) c1 = some true := by
    rw [wr_const 21 c1 rfl (by decide)]
    rfl
  rw [stepS O (n := 21) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil, Option.toList_some]

/-- `oQ21` 看到 `cH`：进位（不发），左移进 `oQ22`。 -/
theorem s_oQ21_cH {d : ℕ} (O : List Bool → Bool) (b : Γ₅) (l : List Γ₅) (R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).ostep O ⟨⟨oQ21 d, b :: l, cH, R⟩, buf⟩ = ⟨⟨oQ22 d, l, b, cH :: R⟩, buf⟩ := by
  have hδ : (odoTM d).δ (oQ21 d) cH = (oQ22 d, cH, Dir.left) := by
    rw [d_const 21 cH rfl (by decide)]
    rfl
  have hwr : (odoTM d).wr (oQ21 d) cH = none := by
    rw [wr_const 21 cH rfl (by decide)]
    rfl
  rw [stepL O (n := 21) rfl (by decide) hδ hwr]
  simp only [Option.toList_none, List.append_nil]

/-! ## §12 里程表带形与 tick 段（`d` 块，每块长 `n`）

带形：`cC 1^{d-1} cH B₁ cH B₂ … cH B_d ␣`，块 `B_j = X^{b_j} 1^{n-b_j}`，
`b_j` 是第 `j` 块的**值**（块 1 最低位）。tick = 加一（带进位），总 tick 数 `n^d`。 -/

/-- 一个块：`b` 个 `cX` 后接 `n-b` 个 `c1`（`b ≤ n`）。 -/
def odoBlk (n b : ℕ) : List Γ₅ := List.replicate b cX ++ List.replicate (n - b) c1

/-- 块首格。 -/
def odoHead (n b : ℕ) : Γ₅ := if b = 0 then c1 else cX

/-- 块首格之后的部分。 -/
def odoTail (n b : ℕ) : List Γ₅ :=
  if b = 0 then List.replicate (n - 1) c1
  else List.replicate (b - 1) cX ++ List.replicate (n - b) c1

theorem odoBlk_eq {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ n) :
    odoBlk n b = odoHead n b :: odoTail n b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h
    rw [odoBlk, odoHead, odoTail, if_pos rfl, if_pos rfl]
    simp only [Nat.sub_zero, List.replicate_zero, List.nil_append]
    have hn' : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn']
    rw [List.replicate_succ]
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have hk : ¬ (k + 1 = 0) := by omega
    rw [odoBlk, odoHead, odoTail, if_neg hk, if_neg hk, show k + 1 - 1 = k by omega,
      List.replicate_succ, List.cons_append]

/-- 一个块之后的带形（分隔符 `cH`，末尾空白）。 -/
def odoSuf (n : ℕ) : List ℕ → List Γ₅
  | [] => [c0]
  | b :: bs => cH :: (odoBlk n b ++ odoSuf n bs)

/-- 从块 1 首格开始的整条右带子。 -/
def odoR (n : ℕ) : List ℕ → List Γ₅
  | [] => [c0]
  | b :: bs => odoBlk n b ++ odoSuf n bs

/-- `cC` 左侧的带子（`d` 块时的预算段，全部已消耗）。 -/
def odoL (d : ℕ) : List Γ₅ := cH :: (List.replicate (d - 1) cX ++ [cC])

/-- 里程表值（块 1 最低位）。 -/
def odoVal (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + n * odoVal n bs

/-- 加一（`none` = 溢出）。 -/
def odoInc (n : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | b :: bs => if b + 1 < n then some ((b + 1) :: bs)
               else Option.map (fun t => 0 :: t) (odoInc n bs)

/-- tick 入口格局（`oQ20` 在块 1 首格）。 -/
def tickCfg (d n : ℕ) (L : List Γ₅) (bs : List ℕ) (buf : List Bool) :
    OCfg (Fin (2 * d + 31)) Γ₅ :=
  match bs with
  | [] => ⟨⟨oQ20 d, L, c0, [c0]⟩, buf⟩
  | b :: bs' => ⟨⟨oQ20 d, L, odoHead n b, odoTail n b ++ odoSuf n bs'⟩, buf⟩

/-! ### 12.1 回位扫描（`oQ25` 到 `cC`，`oQ24` 跨预算段回块 1） -/

/-- `oQ25` 左行到 `cC`：`|w|+2` 步。 -/
theorem run_OB {d : ℕ} (O : List Bool → Bool) (w : List Γ₅) (g : Γ₅) (r : List Γ₅)
    (buf : List Bool) (hg : g ≠ cC) (hw : ∀ y ∈ w, y ≠ cC) :
    (odoTM d).orun O (w.length + 2) ⟨⟨oQ25 d, w ++ [cC], g, r⟩, buf⟩ =
      ⟨⟨oQ24 d, [], cC, w.reverse ++ g :: r⟩, buf⟩ := by
  induction w generalizing g r buf with
  | nil =>
    rw [show ([].length + 2 : ℕ) = 1 + 1 by simp, OTM.orun_add, orun_one, orun_one]
    simp only [List.nil_append, List.reverse_nil]
    rw [s_OB_cons O [] g cC r buf hg]
    rw [s_OB_c O [] (g :: r) buf]
  | cons a w' ih =>
    have ha : a ≠ cC := hw a (List.mem_cons_self ..)
    have hw' : ∀ y ∈ w', y ≠ cC := fun y hy => hw y (List.mem_cons_of_mem a hy)
    rw [show (a :: w').length + 2 = 1 + (w'.length + 2) by
      simp only [List.length_cons]; omega, OTM.orun_add, orun_one]
    rw [show (a :: w') ++ [cC] = a :: (w' ++ [cC]) from List.cons_append ..]
    rw [s_OB_cons O (w' ++ [cC]) g a r buf hg]
    rw [ih a (g :: r) buf ha hw']
    simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append,
      List.nil_append]

/-- `oQ24` 自 `g`（`g ≠ cH`）起右行跨过一段全 `cX` 的 `m`，落在 `cH` 上：`|m|+1` 步。 -/
theorem run_O5_X {d : ℕ} (O : List Bool → Bool) (m : List Γ₅) (l : List Γ₅) (g : Γ₅)
    (b : Γ₅) (t : List Γ₅) (buf : List Bool) (hm : ∀ y ∈ m, y = cX) (hg : g ≠ cH) :
    (odoTM d).orun O (m.length + 1) ⟨⟨oQ24 d, l, g, m ++ cH :: b :: t⟩, buf⟩ =
      ⟨⟨oQ24 d, m.reverse ++ g :: l, cH, b :: t⟩, buf⟩ := by
  revert l g
  induction m with
  | nil =>
    intro l g hg
    rw [show ([].length + 1 : ℕ) = 1 by simp, orun_one]
    simp only [List.nil_append, List.reverse_nil]
    rw [s_O5_cons O l g cH (b :: t) buf hg]
  | cons a m' ih =>
    intro l g hg
    have ha : a = cX := hm a (List.mem_cons_self ..)
    have hm' : ∀ y ∈ m', y = cX := fun y hy => hm y (List.mem_cons_of_mem a hy)
    subst ha
    rw [show (cX :: m').length + 1 = 1 + (m'.length + 1) by
      simp only [List.length_cons]; omega, OTM.orun_add, orun_one]
    rw [show (cX :: m') ++ cH :: b :: t = cX :: (m' ++ cH :: b :: t) from List.cons_append ..]
    rw [s_O5_cons O l g cX (m' ++ cH :: b :: t) buf hg]
    rw [ih hm' (g :: l) cX (by decide)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `oQ24` 从 `cC` 跨预算段回块 1 首格：`k+2` 步。 -/
theorem run_O5 {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (k : ℕ) (b : Γ₅)
    (t : List Γ₅) (buf : List Bool) :
    (odoTM d).orun O (k + 2) ⟨⟨oQ24 d, l, cC, List.replicate k cX ++ cH :: b :: t⟩, buf⟩ =
      ⟨⟨oQ20 d, cH :: (List.replicate k cX ++ cC :: l), b, t⟩, buf⟩ := by
  rcases k with _ | j
  · rw [show (0 + 2 : ℕ) = 1 + 1 by omega, OTM.orun_add, orun_one, orun_one]
    simp only [List.replicate_zero, List.nil_append]
    rw [s_O5_cons O l cC cH (b :: t) buf (by decide)]
    rw [s_O5_h O (cC :: l) b t buf]
  · rw [show (j + 1 + 2 : ℕ) = 1 + (j + 2) by omega, OTM.orun_add, orun_one]
    rw [show j + 2 = (j + 1) + 1 by omega, OTM.orun_add]
    rw [show List.replicate (j + 1) cX ++ cH :: b :: t
        = cX :: (List.replicate j cX ++ cH :: b :: t) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [s_O5_cons O l cC cX (List.replicate j cX ++ cH :: b :: t) buf (by decide)]
    have hX := run_O5_X (d := d) O (List.replicate j cX) (cC :: l) cX b t buf
      (by intro y hy; exact (List.mem_replicate.mp hy).2) (by decide)
    rw [List.length_replicate] at hX
    rw [hX]
    rw [orun_one, List.reverse_replicate]
    rw [s_O5_h O (List.replicate j cX ++ cX :: cC :: l) b t buf]
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- 回位一段：`oQ25` 到 `cC` 再跨预算段回块 1 首格。 -/
theorem run_return {d : ℕ} (O : List Bool → Bool) (w : List Γ₅) (g : Γ₅) (r : List Γ₅)
    (buf : List Bool) (k : ℕ) (b : Γ₅) (t : List Γ₅)
    (hg : g ≠ cC) (hw : ∀ y ∈ w, y ≠ cC)
    (htape : w.reverse ++ g :: r = List.replicate k cX ++ cH :: b :: t) :
    (odoTM d).orun O (w.length + 2 + (k + 2)) ⟨⟨oQ25 d, w ++ [cC], g, r⟩, buf⟩ =
      ⟨⟨oQ20 d, cH :: (List.replicate k cX ++ cC :: []), b, t⟩, buf⟩ := by
  rw [show w.length + 2 + (k + 2) = (w.length + 2) + (k + 2) by omega,
    OTM.orun_add, run_OB O w g r buf hg hw, htape, run_O5 O [] k b t buf]

/-! ### 12.2 `oQ20` 扫块：跳 `X`、在首个 `c1` 写 `X` -/

/-- `oQ20` 自 `cX` 起右行跨过一段全 `cX` 的 `m`，落在其后一格：`|m|+1` 步。 -/
theorem run_O1_X {d : ℕ} (O : List Bool → Bool) (m : List Γ₅) (l : List Γ₅)
    (b : Γ₅) (t : List Γ₅) (buf : List Bool) (hm : ∀ y ∈ m, y = cX) :
    (odoTM d).orun O (m.length + 1) ⟨⟨oQ20 d, l, cX, m ++ b :: t⟩, buf⟩ =
      ⟨⟨oQ20 d, m.reverse ++ cX :: l, b, t⟩, buf⟩ := by
  revert l
  induction m with
  | nil =>
    intro l
    rw [show ([].length + 1 : ℕ) = 1 by simp, orun_one]
    simp only [List.nil_append, List.reverse_nil]
    rw [s_O1_X O l b t buf]
  | cons a m' ih =>
    intro l
    have ha : a = cX := hm a (List.mem_cons_self ..)
    have hm' : ∀ y ∈ m', y = cX := fun y hy => hm y (List.mem_cons_of_mem a hy)
    subst ha
    rw [show (cX :: m').length + 1 = 1 + (m'.length + 1) by
      simp only [List.length_cons]; omega, OTM.orun_add, orun_one]
    rw [show (cX :: m') ++ b :: t = cX :: (m' ++ b :: t) from List.cons_append ..]
    rw [s_O1_X O l cX (m' ++ b :: t) buf]
    rw [ih hm' (cX :: l)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `oQ20` 扫完 `k` 个 `X` 后在首个 `c1` 写 `X`（`k+2` 步），进 `oQ21`。 -/
theorem run_O1_block {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (k : ℕ) (b : Γ₅)
    (t : List Γ₅) (buf : List Bool) :
    (odoTM d).orun O (k + 2) ⟨⟨oQ20 d, l, cX, List.replicate k cX ++ c1 :: b :: t⟩, buf⟩ =
      ⟨⟨oQ21 d, cX :: (List.replicate k cX ++ cX :: l), b, t⟩, buf⟩ := by
  rw [show k + 2 = (k + 1) + 1 by omega, OTM.orun_add]
  have hX := run_O1_X (d := d) O (List.replicate k cX) l c1 (b :: t) buf
    (by intro y hy; exact (List.mem_replicate.mp hy).2)
  rw [List.length_replicate] at hX
  rw [hX]
  rw [orun_one, List.reverse_replicate]
  rw [s_O1_1 O (List.replicate k cX ++ cX :: l) b t buf]

/-! ### 12.3 里程表算术：`odoInc` 保界、值 `+1`

这两条是 `tick` 段（总 tick 数 `n^d`、进位总数 `(n^d-n)/(n-1)`）的算术底座：
只要每位都 `< n`，`odoInc` 就保持「每位 `< n`」且值恰 `+1`。 -/

/-- `odoInc` 保持「每位 `< n`」。 -/
theorem odoInc_bound {n : ℕ} :
    ∀ {bs : List ℕ}, (∀ b ∈ bs, b < n) →
      ∀ bs', odoInc n bs = some bs' → ∀ b ∈ bs', b < n := by
  intro bs
  induction bs with
  | nil =>
    intro hb bs' h
    simp only [odoInc] at h
    exact absurd h (by simp)
  | cons a as ih =>
    intro hb bs' h
    have ha : a < n := hb a (List.mem_cons_self ..)
    have has : ∀ y ∈ as, y < n := fun y hy => hb y (List.mem_cons_of_mem a hy)
    simp only [odoInc] at h
    by_cases hc : a + 1 < n
    · rw [if_pos hc] at h
      simp only [Option.some.injEq] at h
      subst h
      intro b hbm
      rcases List.mem_cons.mp hbm with rfl | h'
      · omega
      · exact has b h'
    · rw [if_neg hc] at h
      rcases he : odoInc n as with _ | t
      · rw [he] at h
        exact absurd h (by simp)
      · rw [he] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        intro b hbm
        rcases List.mem_cons.mp hbm with rfl | h'
        · omega
        · exact ih has t he b h'

/-- `odoInc` 成功时值恰 `+1`。 -/
theorem odoInc_val {n : ℕ} :
    ∀ {bs : List ℕ}, (∀ b ∈ bs, b < n) →
      ∀ bs', odoInc n bs = some bs' → odoVal n bs' = odoVal n bs + 1 := by
  intro bs
  induction bs with
  | nil =>
    intro hb bs' h
    simp only [odoInc] at h
    exact absurd h (by simp)
  | cons a as ih =>
    intro hb bs' h
    have ha : a < n := hb a (List.mem_cons_self ..)
    have has : ∀ y ∈ as, y < n := fun y hy => hb y (List.mem_cons_of_mem a hy)
    simp only [odoInc] at h
    by_cases hc : a + 1 < n
    · rw [if_pos hc] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [odoVal]
      omega
    · rw [if_neg hc] at h
      rcases he : odoInc n as with _ | t
      · rw [he] at h
        exact absurd h (by simp)
      · rw [he] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have hih : odoVal n t = odoVal n as + 1 := ih has t he
        have hae : a + 1 = n := by omega
        have hmul : n * (odoVal n as + 1) = a + n * odoVal n as + 1 := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        simp only [odoVal, Nat.zero_add, hih, hmul]

/-! ## §13 里程表算术（二）：保长 · 值界 · `none` 判据 · 迭代值

`§12.3` 的 `odoInc_bound` / `odoInc_val` 只说「成功时值 +1」。要给出
「总 tick 数 `n^d`」还差三件事：`odoInc` 保长（位数不变 ⇒ 模数 `n^d` 不变）、
值有界（`odoVal < n^d`）、以及 `none` 判据（各位全 `n-1`）。补齐后可迭代：
从全 `0` 出发走 `t < n^d` 步，值恰为 `t` 且始终不溢出。 -/

/-- `odoInc` 保长。 -/
theorem odoInc_length {n : ℕ} :
    ∀ {bs : List ℕ}, ∀ bs', odoInc n bs = some bs' → bs'.length = bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro bs' h
    simp only [odoInc] at h
    exact absurd h (by simp)
  | cons a as ih =>
    intro bs' h
    simp only [odoInc] at h
    by_cases hc : a + 1 < n
    · rw [if_pos hc] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.length_cons]
    · rw [if_neg hc] at h
      rcases he : odoInc n as with _ | t
      · rw [he] at h
        exact absurd h (by simp)
      · rw [he] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have hih := ih t he
        simp only [List.length_cons]
        omega

/-- 每位都是 `n-1` 时值 `+1` 恰为 `n^k`（不用减法，后面更好用）。 -/
theorem odoVal_all_last {n : ℕ} (hn : 1 ≤ n) :
    ∀ (bs : List ℕ), (∀ b ∈ bs, b = n - 1) → odoVal n bs + 1 = n ^ bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro _
    simp only [odoVal, List.length_nil, Nat.pow_zero]
  | cons a as ih =>
    intro h
    have ha : a = n - 1 := h a (List.mem_cons_self ..)
    have has : ∀ b ∈ as, b = n - 1 := fun b hb => h b (List.mem_cons_of_mem a hb)
    have hih := ih has
    have h2 : ((n - 1) + n * odoVal n as) + 1 = n * (odoVal n as + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h3 : n * (odoVal n as + 1) = n ^ (as.length + 1) := by
      rw [hih, Nat.pow_succ']
    simp only [odoVal, List.length_cons]
    rw [ha, h2, h3]

/-- 每位都 `< n` 时值 `< n^k`（`k` = 位数）。 -/
theorem odoVal_lt {n : ℕ} (hn : 1 ≤ n) :
    ∀ (bs : List ℕ), (∀ b ∈ bs, b < n) → odoVal n bs < n ^ bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro _
    simp only [odoVal, List.length_nil, Nat.pow_zero]
    omega
  | cons a as ih =>
    intro hb
    have ha : a < n := hb a (List.mem_cons_self ..)
    have has : ∀ y ∈ as, y < n := fun y hy => hb y (List.mem_cons_of_mem a hy)
    have hv := ih has
    simp only [odoVal, List.length_cons, Nat.pow_succ']
    have h1 : a + n * odoVal n as < n * (odoVal n as + 1) := by
      have h2 : n * (odoVal n as + 1) = n + n * odoVal n as := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      omega
    have h3 : n * (odoVal n as + 1) ≤ n * n ^ as.length :=
      Nat.mul_le_mul_left n (by omega)
    omega

/-- `odoInc` 溢出 ⇔ 每位都是 `n-1`。 -/
theorem odoInc_none {n : ℕ} :
    ∀ {bs : List ℕ}, (∀ b ∈ bs, b < n) → (odoInc n bs = none ↔ ∀ b ∈ bs, b = n - 1) := by
  intro bs
  induction bs with
  | nil =>
    intro _
    simp only [odoInc]
    simp
  | cons a as ih =>
    intro hb
    have ha : a < n := hb a (List.mem_cons_self ..)
    have has : ∀ y ∈ as, y < n := fun y hy => hb y (List.mem_cons_of_mem a hy)
    have hmem : (∀ b ∈ a :: as, b = n - 1) ↔ a = n - 1 ∧ ∀ b ∈ as, b = n - 1 := by
      constructor
      · intro h
        exact ⟨h a (List.mem_cons_self ..), fun b hbm => h b (List.mem_cons_of_mem a hbm)⟩
      · rintro ⟨h1, h2⟩ b hb
        rcases List.mem_cons.mp hb with hba | hbm
        · rw [hba]; exact h1
        · exact h2 b hbm
    rw [hmem]
    simp only [odoInc]
    by_cases hc : a + 1 < n
    · rw [if_pos hc]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨h1, _⟩; omega
    · rw [if_neg hc]
      constructor
      · intro h
        rcases he : odoInc n as with _ | t
        · rw [he] at h
          exact ⟨by omega, (ih has).mp he⟩
        · rw [he] at h
          exact absurd h (by simp)
      · rintro ⟨h1, h2⟩
        rw [(ih has).mpr h2]
        rfl

/-- 迭代加一 `t` 次（`odoInc` 溢出则停在原地）。 -/
def odoIter (n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, bs => bs
  | t + 1, bs => odoIter n t ((odoInc n bs).getD bs)

/-- 迭代保长。 -/
theorem odoIter_length {n : ℕ} (hn : 1 ≤ n) :
    ∀ (t : ℕ) (bs : List ℕ), (∀ b ∈ bs, b < n) → (odoIter n t bs).length = bs.length := by
  intro t
  induction t with
  | zero => intro bs _; rfl
  | succ k ih =>
    intro bs hb
    rcases he : odoInc n bs with _ | bs'
    · rw [odoIter, he, Option.getD_none]
      exact ih bs hb
    · rw [odoIter, he, Option.getD_some]
      rw [ih bs' (odoInc_bound hb bs' he)]
      exact odoInc_length bs' he

/-- **迭代值**：位数 `k`、各位 `< n`、`值 + t < n^k` ⇒ 走 `t` 步后值恰 `值 + t`。
这是「总 tick 数 `n^d`」的归纳核心。 -/
theorem odoIter_val {n : ℕ} (hn : 1 ≤ n) :
    ∀ (t : ℕ) (bs : List ℕ), (∀ b ∈ bs, b < n) → odoVal n bs + t < n ^ bs.length →
      odoVal n (odoIter n t bs) = odoVal n bs + t := by
  intro t
  induction t with
  | zero =>
    intro bs _ _
    rfl
  | succ k ih =>
    intro bs hb hlt
    have hne : odoInc n bs ≠ none := by
      intro h
      have hall := (odoInc_none hb).mp h
      have hv := odoVal_all_last hn bs hall
      omega
    rcases he : odoInc n bs with _ | bs'
    · exact absurd he hne
    · rw [odoIter, he, Option.getD_some]
      have hval : odoVal n bs' = odoVal n bs + 1 := odoInc_val hb bs' he
      have hb' : ∀ b ∈ bs', b < n := odoInc_bound hb bs' he
      have hlen : bs'.length = bs.length := odoInc_length bs' he
      have hlt' : odoVal n bs' + k < n ^ bs'.length := by
        rw [hlen, hval]
        omega
      rw [ih bs' hb' hlt', hval]
      omega

/-- 全 `0` 块的值为 `0`。 -/
theorem odoVal_zeros (n : ℕ) : ∀ (d : ℕ), odoVal n (List.replicate d 0) = 0 := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, odoVal, ih, Nat.mul_zero, Nat.add_zero]

/-- **总 tick 数 `n^d`**（算术版）：从全 `0`（`d` 位）出发，`t < n^d` 时走 `t` 步的值恰为 `t`。 -/
theorem odoIter_zeros {n d : ℕ} (hn : 1 ≤ n) (t : ℕ) (ht : t < n ^ d) :
    odoVal n (odoIter n t (List.replicate d 0)) = t := by
  have hz := odoVal_zeros n d
  have hb : ∀ b ∈ List.replicate d 0, b < n := by
    intro b hb
    rw [List.eq_of_mem_replicate hb]
    omega
  have hlen : (List.replicate d 0).length = d := List.length_replicate
  have h := odoIter_val hn t (List.replicate d 0) hb (by rw [hz, hlen]; omega)
  rw [h, hz, Nat.zero_add]

/-! ## §14 tick 段：单次加一（`odoInc` 的 TM 实现）

`oQ20` 在第 `j+1` 块首格、前 `j` 块已复位成 `1^n` 时的带形：
左 `tickL d n j`，右 `odoHead/odoTail ++ odoSuf`。一次 tick = 块 1 加一；
若满则进位（复位本块、进右邻块），直到某块不满为止，然后发一个 `true`
回位到块 1。 -/

/-- `oQ20` 在第 `j+1` 块首格时左侧带子（不含锚点 `cC`）。 -/
def tickW (d n : ℕ) : ℕ → List Γ₅
  | 0 => cH :: List.replicate (d - 1) cX
  | j + 1 => cH :: (List.replicate n c1 ++ tickW d n j)

/-- 加锚点 `cC` 的左侧带子。 -/
def tickL (d n j : ℕ) : List Γ₅ := tickW d n j ++ [cC]

/-- 复位块 `1^n cH` 重复 `j` 次（尾接形式，用于反向）。 -/
def tickP (n : ℕ) : ℕ → List Γ₅
  | 0 => []
  | j + 1 => List.replicate n c1 ++ [cH] ++ tickP n j

/-- 复位块 `cH 1^n` 重复 `j` 次（头接形式，与 `odoSuf` 对齐）。 -/
def tickQ (n : ℕ) : ℕ → List Γ₅
  | 0 => []
  | j + 1 => cH :: (List.replicate n c1 ++ tickQ n j)

theorem tickL_zero (d n : ℕ) :
    tickL d n 0 = cH :: (List.replicate (d - 1) cX ++ [cC]) := rfl

theorem tickL_succ (d n j : ℕ) :
    tickL d n (j + 1) = cH :: (List.replicate n c1 ++ tickL d n j) := by
  simp only [tickL, tickW, List.cons_append, List.append_assoc]

/-- `tickW` 里没有锚点 `cC`。 -/
theorem tickW_no_cC (d n : ℕ) : ∀ (j : ℕ) (y : Γ₅), y ∈ tickW d n j → y ≠ cC := by
  intro j
  induction j with
  | zero =>
    intro y hy
    simp only [tickW] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · decide
    · rw [List.eq_of_mem_replicate hy]; decide
  | succ k ih =>
    intro y hy
    simp only [tickW] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · decide
    · rcases List.mem_append.mp hy with h | h
      · rw [List.eq_of_mem_replicate h]; decide
      · exact ih y h

/-- 复位块两种书写形式的交换（右嵌套、尾接 `s`）。 -/
theorem tickP_comm (n : ℕ) : ∀ (j : ℕ) (s : List Γ₅),
    tickP n j ++ (List.replicate n c1 ++ ([cH] ++ s)) =
      List.replicate n c1 ++ ([cH] ++ (tickP n j ++ s)) := by
  intro j
  induction j with
  | zero =>
    intro s
    simp only [tickP, List.nil_append]
  | succ k ih =>
    intro s
    simp only [tickP, List.append_assoc]
    rw [ih s]

/-- `cH :: tickP k` = `tickQ k ++ [cH]`。 -/
theorem tickQ_eq_tickP (n : ℕ) : ∀ (k : ℕ),
    cH :: tickP n k = tickQ n k ++ [cH] := by
  intro k
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [tickP, tickQ, List.cons_append, List.append_assoc, List.nil_append, ← ih]

/-- `tickP` 的头接形式。 -/
theorem tickP_split (n : ℕ) : ∀ (j : ℕ),
    tickP n (j + 1) = List.replicate n c1 ++ (tickQ n j ++ [cH]) := by
  intro j
  simp only [tickP, List.singleton_append, ← tickQ_eq_tickP n j, List.append_assoc]

/-- **`tickW` 的反向形式**：`X^{d-1} cH` 在最左，其后是 `j` 个复位块。 -/
theorem tickW_rev (d n : ℕ) : ∀ (j : ℕ) (s : List Γ₅),
    (tickW d n j).reverse ++ s = List.replicate (d - 1) cX ++ (cH :: (tickP n j ++ s)) := by
  intro j
  induction j with
  | zero =>
    intro s
    simp only [tickW, List.reverse_cons, List.reverse_replicate, List.singleton_append,
      tickP, List.nil_append, List.append_assoc]
  | succ j ih =>
    intro s
    have hstep : (tickW d n (j + 1)).reverse =
        (tickW d n j).reverse ++ (List.replicate n c1 ++ [cH]) := by
      simp only [tickW, List.reverse_cons, List.reverse_append, List.reverse_replicate,
        List.append_assoc, List.nil_append, List.cons_append]
    rw [hstep]
    simp only [List.append_assoc, List.append_nil]
    rw [ih (List.replicate n c1 ++ ([cH] ++ s))]
    rw [tickP_comm n j s]
    simp only [tickP, List.append_assoc]

theorem odoBlk_zero (n : ℕ) : odoBlk n 0 = List.replicate n c1 := by
  simp only [odoBlk, List.replicate_zero, Nat.sub_zero, List.nil_append]
/-- `odoSuf` 在 `j` 个 `0` 块上拆开。 -/
theorem odoSuf_zeros (n : ℕ) : ∀ (j : ℕ) (bs : List ℕ),
    odoSuf n (List.replicate j 0 ++ bs) = tickQ n j ++ odoSuf n bs := by
  intro j
  induction j with
  | zero => intro bs; simp only [List.replicate_zero, List.nil_append, tickQ]
  | succ k ih =>
    intro bs
    rw [List.replicate_succ, List.cons_append]
    rw [show odoSuf n (0 :: (List.replicate k 0 ++ bs))
        = cH :: (odoBlk n 0 ++ odoSuf n (List.replicate k 0 ++ bs)) from rfl]
    rw [ih bs, odoBlk_zero]
    rw [show tickQ n (k + 1) = cH :: (List.replicate n c1 ++ tickQ n k) from rfl,
      List.cons_append, List.append_assoc]

/-! ### 14.1 单块内的辅助（扫描 / 复位 / 跨块） -/

/-- `a` 可以跨过一段全 `a` 的列表。 -/
theorem cons_replicate_shift (a : Γ₅) : ∀ (m : ℕ) (l : List Γ₅),
    a :: (List.replicate m a ++ l) = List.replicate m a ++ (a :: l) := by
  intro m
  induction m with
  | zero => intro l; rfl
  | succ k ih =>
    intro l
    rw [List.replicate_succ, List.cons_append, List.cons_append, ih]

theorem cX_cons_shift (m : ℕ) (l : List Γ₅) :
    cX :: (List.replicate m cX ++ l) = List.replicate m cX ++ (cX :: l) :=
  cons_replicate_shift cX m l

/-- `cX :: (X^m ++ cX :: l) = X^{m+2} ++ l`。 -/
theorem cX_push_replicate (m : ℕ) (l : List Γ₅) :
    cX :: (List.replicate m cX ++ cX :: l) = List.replicate (m + 2) cX ++ l := by
  rw [cX_cons_shift m (cX :: l)]
  conv_rhs =>
    rw [show m + 2 = (m + 1) + 1 by omega, List.replicate_succ', List.replicate_succ',
      List.append_assoc]
  simp only [List.singleton_append, List.append_assoc]

theorem odoHead_zero (n : ℕ) : odoHead n 0 = c1 := by simp [odoHead]

theorem odoHead_pos {n b : ℕ} (hb : b ≠ 0) : odoHead n b = cX := by
  simp only [odoHead, if_neg hb]

theorem odoTail_zero (n : ℕ) : odoTail n 0 = List.replicate (n - 1) c1 := by simp [odoTail]

theorem odoTail_pos {n b : ℕ} (hb : b ≠ 0) :
    odoTail n b = List.replicate (b - 1) cX ++ List.replicate (n - b) c1 := by
  simp only [odoTail, if_neg hb]

/-- 满块（`b = n-1`）的 `odoTail`。 -/
theorem odoTail_full {n : ℕ} (hn : 2 ≤ n) :
    odoTail n (n - 1) = List.replicate (n - 2) cX ++ [c1] := by
  rw [odoTail_pos (by omega), show n - 1 - 1 = n - 2 by omega,
    show n - (n - 1) = 1 by omega, List.replicate_one]

/-- `oQ20` 自 `cX` 扫 `b` 个 `X` 后在首个 `c1` 写 `X`（`b+1` 步，`b ≥ 1`）。 -/
theorem run_O1_blk {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : ℕ) (hb : 1 ≤ b)
    (g : Γ₅) (t : List Γ₅) (buf : List Bool) :
    (odoTM d).orun O (b + 1) ⟨⟨oQ20 d, l, cX, List.replicate (b - 1) cX ++ c1 :: g :: t⟩, buf⟩ =
      ⟨⟨oQ21 d, List.replicate (b + 1) cX ++ l, g, t⟩, buf⟩ := by
  have hmain := run_O1_block (d := d) O l (b - 1) g t buf
  rw [show b - 1 + 2 = b + 1 by omega] at hmain
  rw [hmain, cX_push_replicate (b - 1) l, show b - 1 + 2 = b + 1 by omega]

/-- 满块扫描：`odoTail n (n-1) = X^{n-2} ++ [c1]`，`n` 步。 -/
theorem run_O1_full {d n : ℕ} (hn : 2 ≤ n) (O : List Bool → Bool) (l : List Γ₅)
    (g : Γ₅) (t : List Γ₅) (buf : List Bool) :
    (odoTM d).orun O n ⟨⟨oQ20 d, l, cX, List.replicate (n - 2) cX ++ c1 :: g :: t⟩, buf⟩ =
      ⟨⟨oQ21 d, List.replicate n cX ++ l, g, t⟩, buf⟩ := by
  have h := run_O1_blk (d := d) O l (n - 1) (by omega) g t buf
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 + 1 = n by omega] at h
  exact h

/-- 非满块扫描（`b+1 < n`）：从 `odoHead/odoTail` 到 `oQ21`（下一格是 `c1`）。 -/
theorem run_O1_scan {d n : ℕ} (O : List Bool → Bool) (l : List Γ₅) (b : ℕ) (hb : b < n)
    (hbn : b + 1 < n) (rest : List Γ₅) (buf : List Bool) :
    (odoTM d).orun O (b + 1) ⟨⟨oQ20 d, l, odoHead n b, odoTail n b ++ rest⟩, buf⟩ =
      ⟨⟨oQ21 d, List.replicate (b + 1) cX ++ l, c1, List.replicate (n - b - 2) c1 ++ rest⟩, buf⟩ := by
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    rw [odoHead_zero, odoTail_zero, orun_one,
      show List.replicate (n - 1) c1 = c1 :: List.replicate (n - 2) c1 by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
        rw [List.replicate_succ],
      List.cons_append,
      s_O1_1 O l c1 (List.replicate (n - 2) c1 ++ rest) buf]
    simp only [List.replicate_one, List.singleton_append, Nat.zero_add, Nat.sub_zero]
  · have h1 : odoHead n b = cX := odoHead_pos (by omega)
    have h2 : odoTail n b = List.replicate (b - 1) cX ++ List.replicate (n - b) c1 :=
      odoTail_pos (by omega)
    rw [h1, h2]
    rw [show List.replicate (n - b) c1 = c1 :: c1 :: List.replicate (n - b - 2) c1 by
      conv_lhs => rw [show n - b = (n - b - 2) + 1 + 1 by omega]
      rw [List.replicate_succ, List.replicate_succ]]
    rw [show List.replicate (b - 1) cX ++ c1 :: c1 :: List.replicate (n - b - 2) c1 ++ rest
        = List.replicate (b - 1) cX ++ c1 :: c1 :: (List.replicate (n - b - 2) c1 ++ rest) from by
      simp only [List.cons_append, List.append_assoc]]
    rw [run_O1_blk (d := d) O l b hbpos c1 (List.replicate (n - b - 2) c1 ++ rest) buf]

/-- `oQ22` 左行把本块 `X` 复位成 `1`，在左边 `cH` 停下并右移进 `oQ23`（`m+2` 步）。 -/
theorem run_O3_erase {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (m : ℕ) (R : List Γ₅)
    (buf : List Bool) :
    (odoTM d).orun O (m + 2) ⟨⟨oQ22 d, List.replicate m cX ++ cH :: l, cX, R⟩, buf⟩ =
      ⟨⟨oQ23 d, cH :: l, c1, List.replicate m c1 ++ R⟩, buf⟩ := by
  induction m generalizing R with
  | zero =>
    rw [show (0 + 2 : ℕ) = 1 + 1 by omega, OTM.orun_add, orun_one, orun_one]
    simp only [List.replicate_zero, List.nil_append]
    rw [s_O3_X O l cH R buf, s_O3_h O l c1 R buf]
  | succ k ih =>
    rw [show (k + 1 + 2 : ℕ) = 1 + (k + 2) by omega, OTM.orun_add, orun_one]
    rw [show List.replicate (k + 1) cX ++ cH :: l = cX :: (List.replicate k cX ++ cH :: l) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [s_O3_X O (List.replicate k cX ++ cH :: l) cX R buf]
    rw [ih (c1 :: R)]
    rw [List.replicate_succ, List.cons_append, cons_replicate_shift]

/-- `X^m ++ c1 :: l = X^{m+1} ++ l`。 -/
theorem replicate_c1_cons_append (m : ℕ) (l : List Γ₅) :
    List.replicate m c1 ++ (c1 :: l) = List.replicate (m + 1) c1 ++ l := by
  rw [List.replicate_succ, List.cons_append, cons_replicate_shift]

/-- `oQ23` 右行跨过复位块 `1^m`，在 `cH` 处右移进 `oQ20`（`m+2` 步）。 -/
theorem run_O4_walk {d : ℕ} (O : List Bool → Bool) (l : List Γ₅) (m : ℕ) (b' : Γ₅)
    (t' : List Γ₅) (buf : List Bool) :
    (odoTM d).orun O (m + 2) ⟨⟨oQ23 d, l, c1, List.replicate m c1 ++ cH :: b' :: t'⟩, buf⟩ =
      ⟨⟨oQ20 d, cH :: (List.replicate m c1 ++ c1 :: l), b', t'⟩, buf⟩ := by
  induction m generalizing l with
  | zero =>
    rw [show (0 + 2 : ℕ) = 1 + 1 by omega, OTM.orun_add, orun_one, orun_one]
    simp only [List.replicate_zero, List.nil_append]
    rw [s_O4_1 O l cH (b' :: t') buf, s_O4_h O (c1 :: l) b' t' buf]
  | succ k ih =>
    rw [show (k + 1 + 2 : ℕ) = 1 + (k + 2) by omega, OTM.orun_add, orun_one]
    rw [show List.replicate (k + 1) c1 ++ cH :: b' :: t'
        = c1 :: (List.replicate k c1 ++ cH :: b' :: t') from by
      rw [List.replicate_succ, List.cons_append]]
    rw [s_O4_1 O l c1 (List.replicate k c1 ++ cH :: b' :: t') buf]
    rw [ih (c1 :: l)]
    rw [List.replicate_succ, List.cons_append, cons_replicate_shift c1 k (c1 :: l)]

/-! ### 14.2 tick 段格局与两步（进位 / 收尾） -/

/-- `tickL` 去掉首格 `cH` 后的部分。 -/
def tickT (d n : ℕ) : ℕ → List Γ₅
  | 0 => List.replicate (d - 1) cX ++ [cC]
  | j + 1 => List.replicate n c1 ++ cH :: tickT d n j

theorem tickL_cons (d n : ℕ) : ∀ (j : ℕ), tickL d n j = cH :: tickT d n j := by
  intro j
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [tickL_succ, ih,
      show tickT d n (k + 1) = List.replicate n c1 ++ cH :: tickT d n k from rfl]

theorem tickW_length (d n : ℕ) (hd : 1 ≤ d) : ∀ (j : ℕ),
    (tickW d n j).length = d + j * (n + 1) := by
  intro j
  induction j with
  | zero =>
    simp only [tickW, List.length_cons, List.length_replicate]
    omega
  | succ k ih =>
    simp only [tickW, List.length_cons, List.length_append, List.length_replicate, ih]
    ring

/-- tick 段入口格局：`oQ20` 在第 `j+1` 块首格，前 `j` 块已复位成 `1^n`。 -/
def tickCfgJ (d n j : ℕ) (bs : List ℕ) (buf : List Bool) :
    OCfg (Fin (2 * d + 31)) Γ₅ :=
  match bs with
  | [] => ⟨⟨oQ20 d, tickL d n j, c0, [c0]⟩, buf⟩
  | b :: bs' => ⟨⟨oQ20 d, tickL d n j, odoHead n b, odoTail n b ++ odoSuf n bs'⟩, buf⟩

theorem replicate_cX_succ_cons (k : ℕ) (L : List Γ₅) :
    List.replicate (k + 1) cX ++ L = cX :: (List.replicate k cX ++ L) := by
  rw [List.replicate_succ, List.cons_append]

theorem replicate_c1_succ_cons (k : ℕ) (L : List Γ₅) :
    List.replicate (k + 1) c1 ++ L = c1 :: (List.replicate k c1 ++ L) := by
  rw [List.replicate_succ, List.cons_append]

theorem odoBlk_succ_append {n b : ℕ} (hb : b + 1 ≤ n) (R : List Γ₅) :
    List.replicate (b + 1) cX ++ (List.replicate (n - b - 1) c1 ++ R) =
      odoBlk n (b + 1) ++ R := by
  rw [odoBlk, show n - (b + 1) = n - b - 1 by omega, List.append_assoc]

/-- **进位一步**：块 `j+1` 满（`n-1`）时复位它并进到块 `j+2`（`3n+3` 步，不发 `true`）。 -/
theorem tick_carry_step {d n : ℕ} (hn : 2 ≤ n) (O : List Bool → Bool) (j : ℕ) (b₂ : ℕ)
    (hb₂ : b₂ < n) (bs : List ℕ) (buf : List Bool) :
    (odoTM d).orun O (3 * n + 3) (tickCfgJ d n j ((n - 1) :: b₂ :: bs) buf) =
      tickCfgJ d n (j + 1) (b₂ :: bs) buf := by
  have hT : odoBlk n b₂ ++ odoSuf n bs = odoHead n b₂ :: (odoTail n b₂ ++ odoSuf n bs) := by
    rw [odoBlk_eq (n := n) (b := b₂) (by omega) (Nat.le_of_lt hb₂), List.cons_append]
  have htw : tickL d n j = cH :: tickT d n j := tickL_cons d n j
  have hexp : List.replicate n cX ++ tickL d n j
      = cX :: (List.replicate (n - 1) cX ++ tickL d n j) := by
    have h := replicate_cX_succ_cons (n - 1) (tickL d n j)
    rw [show (n - 1) + 1 = n from by omega] at h
    exact h
  have hpl : cH :: (List.replicate (n - 1) c1 ++ c1 :: (cH :: tickT d n j))
      = tickL d n (j + 1) := by
    rw [tickL_succ, htw, replicate_c1_cons_append, show (n - 1) + 1 = n by omega]
  simp only [tickCfgJ]
  rw [show odoHead n (n - 1) = cX from odoHead_pos (n := n) (b := n - 1) (by omega),
    show odoTail n (n - 1) = List.replicate (n - 2) cX ++ [c1] from odoTail_full hn,
    show odoSuf n (b₂ :: bs) = cH :: (odoBlk n b₂ ++ odoSuf n bs) from rfl]
  rw [show List.replicate (n - 2) cX ++ [c1] ++ cH :: (odoBlk n b₂ ++ odoSuf n bs)
      = List.replicate (n - 2) cX ++ c1 :: cH :: (odoBlk n b₂ ++ odoSuf n bs) from by
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]]
  rw [show 3 * n + 3 = n + (1 + ((n - 1 + 2) + (n - 1 + 2))) by omega, OTM.orun_add,
    show (odoTM d).orun O n ⟨⟨oQ20 d, tickL d n j, cX,
        List.replicate (n - 2) cX ++ c1 :: cH :: (odoBlk n b₂ ++ odoSuf n bs)⟩, buf⟩
        = ⟨⟨oQ21 d, List.replicate n cX ++ tickL d n j, cH,
          odoBlk n b₂ ++ odoSuf n bs⟩, buf⟩ from
      run_O1_full hn O (tickL d n j) cH (odoBlk n b₂ ++ odoSuf n bs) buf,
    OTM.orun_add, orun_one,
    show (odoTM d).ostep O ⟨⟨oQ21 d, List.replicate n cX ++ tickL d n j, cH,
        odoBlk n b₂ ++ odoSuf n bs⟩, buf⟩
        = ⟨⟨oQ22 d, List.replicate (n - 1) cX ++ tickL d n j, cX,
          cH :: (odoBlk n b₂ ++ odoSuf n bs)⟩, buf⟩ from by
      rw [hexp]
      exact s_O2_h O (List.replicate (n - 1) cX ++ tickL d n j) cX
        (odoBlk n b₂ ++ odoSuf n bs) buf,
    OTM.orun_add,
    show (odoTM d).orun O (n - 1 + 2) ⟨⟨oQ22 d, List.replicate (n - 1) cX ++ tickL d n j, cX,
        cH :: (odoBlk n b₂ ++ odoSuf n bs)⟩, buf⟩
        = ⟨⟨oQ23 d, cH :: tickT d n j, c1,
          List.replicate (n - 1) c1 ++ cH :: (odoBlk n b₂ ++ odoSuf n bs)⟩, buf⟩ from by
      rw [htw]
      exact run_O3_erase O (tickT d n j) (n - 1) (cH :: (odoBlk n b₂ ++ odoSuf n bs)) buf,
    show (odoTM d).orun O (n - 1 + 2) ⟨⟨oQ23 d, cH :: tickT d n j, c1,
        List.replicate (n - 1) c1 ++ cH :: (odoBlk n b₂ ++ odoSuf n bs)⟩, buf⟩
        = ⟨⟨oQ20 d, cH :: (List.replicate (n - 1) c1 ++ c1 :: (cH :: tickT d n j)),
          odoHead n b₂, odoTail n b₂ ++ odoSuf n bs⟩, buf⟩ from by
      rw [hT]
      exact run_O4_walk O (cH :: tickT d n j) (n - 1) (odoHead n b₂)
        (odoTail n b₂ ++ odoSuf n bs) buf]
  rw [hpl]

/-- 回位段（`oQ25` → `oQ24`）：左行到 `cC`。 -/
theorem tick_walkback {d n : ℕ} (O : List Bool → Bool) (j b : ℕ) (r : List Γ₅)
    (buf : List Bool) :
    (odoTM d).orun O ((b + 1) + (tickW d n j).length + 2)
        ⟨⟨oQ25 d, List.replicate (b + 1) cX ++ tickL d n j, c1, r⟩, buf⟩
      = ⟨⟨oQ24 d, [], cC, List.replicate (d - 1) cX ++ cH ::
          (tickP n j ++ (List.replicate (b + 1) cX ++ c1 :: r))⟩, buf⟩ := by
  have hw : ∀ y ∈ List.replicate (b + 1) cX ++ tickW d n j, y ≠ cC := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · exact tickW_no_cC d n j y h
  rw [show List.replicate (b + 1) cX ++ tickL d n j
      = (List.replicate (b + 1) cX ++ tickW d n j) ++ [cC] from by
    rw [tickL, List.append_assoc]]
  rw [show (b + 1) + (tickW d n j).length + 2
      = (List.replicate (b + 1) cX ++ tickW d n j).length + 2 from by
    rw [List.length_append, List.length_replicate]]
  rw [run_OB O (List.replicate (b + 1) cX ++ tickW d n j) c1 r buf (by decide) hw]
  rw [show (List.replicate (b + 1) cX ++ tickW d n j).reverse ++ c1 :: r
      = List.replicate (d - 1) cX ++ cH ::
        (tickP n j ++ (List.replicate (b + 1) cX ++ c1 :: r)) from by
    rw [List.reverse_append, List.reverse_replicate, tickW_rev]
    simp only [List.append_assoc, List.cons_append]]

/-- 不满块的前半段：扫描 + 发 `true` + 左行到 `cC`。 -/
theorem tick_prefix {d n : ℕ} (O : List Bool → Bool) (j b : ℕ) (hb : b < n)
    (hbn : b + 1 < n) (bs : List ℕ) (buf : List Bool) :
    (odoTM d).orun O ((b + 1) + 1 + ((b + 1) + (tickW d n j).length + 2))
        (tickCfgJ d n j (b :: bs) buf)
      = ⟨⟨oQ24 d, [], cC, List.replicate (d - 1) cX ++ cH ::
          (tickP n j ++ (List.replicate (b + 1) cX ++ c1 ::
            (List.replicate (n - b - 2) c1 ++ odoSuf n bs)))⟩, buf ++ [true]⟩ := by
  simp only [tickCfgJ]
  rw [show (b + 1) + 1 + ((b + 1) + (tickW d n j).length + 2)
      = (b + 1) + (1 + ((b + 1) + (tickW d n j).length + 2)) by omega]
  conv_lhs => rw [OTM.orun_add]
  rw [show (odoTM d).orun O (b + 1)
        ⟨⟨oQ20 d, tickL d n j, odoHead n b, odoTail n b ++ odoSuf n bs⟩, buf⟩
      = ⟨⟨oQ21 d, List.replicate (b + 1) cX ++ tickL d n j, c1,
          List.replicate (n - b - 2) c1 ++ odoSuf n bs⟩, buf⟩ from
    run_O1_scan O (tickL d n j) b hb hbn (odoSuf n bs) buf]
  conv_lhs => rw [OTM.orun_add]
  rw [orun_one]
  rw [show (odoTM d).ostep O ⟨⟨oQ21 d, List.replicate (b + 1) cX ++ tickL d n j, c1,
          List.replicate (n - b - 2) c1 ++ odoSuf n bs⟩, buf⟩
      = ⟨⟨oQ25 d, List.replicate (b + 1) cX ++ tickL d n j, c1,
          List.replicate (n - b - 2) c1 ++ odoSuf n bs⟩, buf ++ [true]⟩ from
    s_O2_1 O (List.replicate (b + 1) cX ++ tickL d n j)
      (List.replicate (n - b - 2) c1 ++ odoSuf n bs) buf]
  rw [tick_walkback O j b (List.replicate (n - b - 2) c1 ++ odoSuf n bs) (buf ++ [true])]

/-- **收尾一步**：块 `j+1` 不满（`b+1 < n`）时加一、发 `true`、回位到块 1。 -/
theorem tick_end_step {d n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (O : List Bool → Bool) (j : ℕ)
    (b : ℕ) (hb : b < n) (hbn : b + 1 < n) (bs : List ℕ) (buf : List Bool) :
    (odoTM d).orun O (2 * b + j * (n + 1) + 2 * d + 6) (tickCfgJ d n j (b :: bs) buf) =
      tickCfgJ d n 0 (List.replicate j 0 ++ (b + 1) :: bs) (buf ++ [true]) := by
  have hc1 : c1 :: (List.replicate (n - b - 2) c1 ++ odoSuf n bs)
      = List.replicate (n - b - 1) c1 ++ odoSuf n bs := by
    rw [cons_replicate_shift, replicate_c1_cons_append,
      show n - b - 2 + 1 = n - b - 1 from by omega]
  have hblk : List.replicate (b + 1) cX ++ (List.replicate (n - b - 1) c1 ++ odoSuf n bs)
      = odoBlk n (b + 1) ++ odoSuf n bs := odoBlk_succ_append (by omega) (odoSuf n bs)
  cases j with
  | zero =>
    rw [show 2 * b + 0 * (n + 1) + 2 * d + 6
        = (b + 1) + 1 + ((b + 1) + (tickW d n 0).length + 2) + (d + 1) from by
      rw [tickW_length d n hd 0]; omega]
    conv_lhs => rw [OTM.orun_add]
    rw [tick_prefix O 0 b hb hbn bs buf]
    simp only [tickP, List.nil_append, List.replicate_zero]
    rw [show List.replicate (b + 1) cX ++ c1 :: (List.replicate (n - b - 2) c1 ++ odoSuf n bs)
        = odoHead n (b + 1) :: (odoTail n (b + 1) ++ odoSuf n bs) from by
      rw [hc1, hblk, odoBlk_eq (n := n) (b := b + 1) (by omega) (by omega), List.cons_append]]
    simp only [List.replicate_zero, List.nil_append, tickCfgJ]
    rw [show tickL d n 0 = cH :: (List.replicate (d - 1) cX ++ [cC]) from tickL_zero d n]
    rw [show d + 1 = (d - 1) + 2 from by omega]
    rw [run_O5 O [] (d - 1) (odoHead n (b + 1)) (odoTail n (b + 1) ++ odoSuf n bs)
      (buf ++ [true])]
  | succ k =>
    rw [show 2 * b + (k + 1) * (n + 1) + 2 * d + 6
        = (b + 1) + 1 + ((b + 1) + (tickW d n (k + 1)).length + 2) + (d + 1) from by
      rw [tickW_length d n hd (k + 1)]; omega]
    conv_lhs => rw [OTM.orun_add]
    rw [tick_prefix O (k + 1) b hb hbn bs buf]
    simp only [List.replicate_succ, List.cons_append, tickCfgJ]
    rw [show odoHead n 0 = c1 from odoHead_zero n,
      show odoTail n 0 = List.replicate (n - 1) c1 from odoTail_zero n,
      show odoSuf n (List.replicate k 0 ++ (b + 1) :: bs)
        = tickQ n k ++ odoSuf n ((b + 1) :: bs) from odoSuf_zeros n k ((b + 1) :: bs),
      show odoSuf n ((b + 1) :: bs) = cH :: (odoBlk n (b + 1) ++ odoSuf n bs) from rfl,
      hc1, ← replicate_cX_succ_cons b (List.replicate (n - b - 1) c1 ++ odoSuf n bs), hblk]
    rw [show tickP n (k + 1) ++ (odoBlk n (b + 1) ++ odoSuf n bs)
        = c1 :: (List.replicate (n - 1) c1 ++ (tickQ n k ++ (cH ::
            (odoBlk n (b + 1) ++ odoSuf n bs)))) from by
      rw [tickP_split n k]
      have h := replicate_c1_succ_cons (n - 1)
        (tickQ n k ++ (cH :: (odoBlk n (b + 1) ++ odoSuf n bs)))
      rw [show (n - 1) + 1 = n from by omega] at h
      rw [← h]
      simp only [List.cons_append, List.singleton_append, List.nil_append, List.append_assoc]]
    rw [show tickL d n 0 = cH :: (List.replicate (d - 1) cX ++ [cC]) from tickL_zero d n]
    rw [show d + 1 = (d - 1) + 2 from by omega]
    rw [run_O5 O [] (d - 1) c1
      (List.replicate (n - 1) c1 ++ (tickQ n k ++ (cH :: (odoBlk n (b + 1) ++ odoSuf n bs))))
      (buf ++ [true])]

/-- **进位链**：从层 `j` 起，连续 `k` 个满位（`n-1`）依次进位。buf 不变。 -/
theorem tick_carry_k {d n : ℕ} (hn : 2 ≤ n) (O : List Bool → Bool) (j k b₂ : ℕ)
    (hb₂ : b₂ < n) (bs : List ℕ) (buf : List Bool) :
    (odoTM d).orun O (k * (3 * n + 3))
        (tickCfgJ d n j (List.replicate k (n - 1) ++ b₂ :: bs) buf)
      = tickCfgJ d n (j + k) (b₂ :: bs) buf := by
  induction k generalizing j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.zero_mul, Nat.add_zero]
    rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    rw [show (k + 1) * (3 * n + 3) = (3 * n + 3) + k * (3 * n + 3) from by ring]
    rw [OTM.orun_add]
    cases k with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      rw [show (odoTM d).orun O (3 * n + 3)
            (tickCfgJ d n j ((n - 1) :: b₂ :: bs) buf)
          = tickCfgJ d n (j + 1) (b₂ :: bs) buf from tick_carry_step hn O j b₂ hb₂ bs buf]
      simp only [Nat.zero_mul, Nat.zero_add]
      rfl
    | succ k' =>
      rw [List.replicate_succ, List.cons_append]
      rw [show (odoTM d).orun O (3 * n + 3)
            (tickCfgJ d n j ((n - 1) :: (n - 1) :: (List.replicate k' (n - 1) ++ b₂ :: bs)) buf)
          = tickCfgJ d n (j + 1) ((n - 1) :: (List.replicate k' (n - 1) ++ b₂ :: bs)) buf from
        tick_carry_step hn O j (n - 1) (by omega) (List.replicate k' (n - 1) ++ b₂ :: bs) buf]
      rw [← List.cons_append, ← List.replicate_succ]
      rw [ih (j + 1)]
      rw [show j + 1 + (k' + 1) = j + (k' + 1 + 1) from by omega]

/-- **一整 tick（非溢出）**：`k` 个满位进位 + 一位加一，回到层 0，发一个 `true`。 -/
theorem tick_one {d n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (O : List Bool → Bool) (j k b : ℕ)
    (hb : b + 1 < n) (bs : List ℕ) (buf : List Bool) :
    (odoTM d).orun O (k * (3 * n + 3) + (2 * b + (j + k) * (n + 1) + 2 * d + 6))
        (tickCfgJ d n j (List.replicate k (n - 1) ++ b :: bs) buf)
      = tickCfgJ d n 0 (List.replicate (j + k) 0 ++ (b + 1) :: bs) (buf ++ [true]) := by
  rw [OTM.orun_add]
  rw [show (odoTM d).orun O (k * (3 * n + 3))
        (tickCfgJ d n j (List.replicate k (n - 1) ++ b :: bs) buf)
      = tickCfgJ d n (j + k) (b :: bs) buf from tick_carry_k hn O j k b (by omega) bs buf]
  rw [tick_end_step hn hd O (j + k) b (by omega) hb bs buf]

/-! ## §16 tick 段连跑：单 tick 代价 · `n^d` 次迭代

§15 的 `tick_one` 是「块形给定」的一次 tick。这里把它做成**与 `odoInc` 对齐**的形状：
`tickCost` 逐块累加步数（不满块收尾 `2b+2d+6`，每个满块进位 `4n+4`），
于是「一次 tick = `tickCost` 步 + 值 `+1` + 发一个 `true`」可对 `odoInc` 归纳，
再迭代成「总 tick `n^d`」。 -/

/-- 单 tick 的步数（按 `odoInc` 的走向逐块累加）。 -/
def tickCost (d n : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => if b + 1 < n then 2 * b + 2 * d + 6 else (4 * n + 4) + tickCost d n bs

/-- `a^j ++ a :: L = a^{j+1} ++ L`（任意类型）。 -/
theorem replicate_append_self_cons {α : Type} (j : ℕ) (a : α) (L : List α) :
    List.replicate j a ++ a :: L = List.replicate (j + 1) a ++ L := by
  induction j with
  | zero => rfl
  | succ k ih =>
    have h1 : List.replicate (k + 1) a ++ a :: L = a :: (List.replicate k a ++ a :: L) := by
      rw [List.replicate_succ, List.cons_append]
    have h2 : List.replicate (k + 1 + 1) a ++ L = a :: (List.replicate (k + 1) a ++ L) := by
      rw [List.replicate_succ, List.cons_append]
    rw [h1, ih, h2]

/-- 层 0 进、`k` 个满块进位后在层 `k` 收尾：一次 tick（不成文：层 0 入口）。 -/
theorem tick_one_zero {d n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (O : List Bool → Bool)
    (j b : ℕ) (bs : List ℕ) (buf : List Bool) (hb : b < n) (hbn : b + 1 < n) :
    (odoTM d).orun O (j * (3 * n + 3) + (2 * b + j * (n + 1) + 2 * d + 6))
        (tickCfgJ d n 0 (List.replicate j (n - 1) ++ b :: bs) buf) =
      tickCfgJ d n 0 (List.replicate j 0 ++ (b + 1) :: bs) (buf ++ [true]) := by
  conv_lhs => rw [OTM.orun_add]
  rw [show (odoTM d).orun O (j * (3 * n + 3))
        (tickCfgJ d n 0 (List.replicate j (n - 1) ++ b :: bs) buf)
      = tickCfgJ d n (0 + j) (b :: bs) buf from tick_carry_k hn O 0 j b hb bs buf]
  rw [Nat.zero_add]
  exact tick_end_step hn hd O j b hb hbn bs buf

/-- **一次 tick（`odoInc` 版）**：`j` 个满块在前，代价 `j*(4n+4) + tickCost`。 -/
theorem tick_one_gen {d n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (O : List Bool → Bool) :
    ∀ (j : ℕ) (ds ds' : List ℕ) (buf : List Bool), (∀ b ∈ ds, b < n) →
      odoInc n ds = some ds' →
      (odoTM d).orun O (j * (4 * n + 4) + tickCost d n ds)
          (tickCfgJ d n 0 (List.replicate j (n - 1) ++ ds) buf) =
        tickCfgJ d n 0 (List.replicate j 0 ++ ds') (buf ++ [true]) := by
  intro j ds
  induction ds generalizing j with
  | nil =>
    intro ds' buf hb hinc
    simp only [odoInc] at hinc
    exact absurd hinc (by simp)
  | cons b bs ih =>
    intro ds' buf hb hinc
    have hbn0 : b < n := hb b (List.mem_cons_self ..)
    have hbs : ∀ y ∈ bs, y < n := fun y hy => hb y (List.mem_cons_of_mem b hy)
    rw [tickCost]
    by_cases hc : b + 1 < n
    · rw [if_pos hc]
      simp only [odoInc, if_pos hc, Option.some.injEq] at hinc
      subst hinc
      rw [show j * (4 * n + 4) + (2 * b + 2 * d + 6)
          = j * (3 * n + 3) + (2 * b + j * (n + 1) + 2 * d + 6) from by ring]
      exact tick_one_zero hn hd O j b bs buf hbn0 hc
    · rw [if_neg hc]
      have hbe : b = n - 1 := by omega
      simp only [odoInc, if_neg hc] at hinc
      rcases he : odoInc n bs with _ | t
      · rw [he] at hinc
        exact absurd hinc (by simp)
      · rw [he, Option.map_some, Option.some.injEq] at hinc
        subst hinc
        rw [show List.replicate j (n - 1) ++ (b :: bs) = List.replicate (j + 1) (n - 1) ++ bs from by
          rw [hbe, replicate_append_self_cons]]
        rw [show j * (4 * n + 4) + (4 * n + 4 + tickCost d n bs)
            = (j + 1) * (4 * n + 4) + tickCost d n bs from by ring]
        rw [ih (j + 1) t buf hbs he]
        rw [← replicate_append_self_cons j (0 : ℕ) t]

/-- 一次 tick（层 0 入口）：代价恰 `tickCost`。 -/
theorem tick_one' {d n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (O : List Bool → Bool)
    (ds ds' : List ℕ) (buf : List Bool) (hb : ∀ b ∈ ds, b < n)
    (hinc : odoInc n ds = some ds') :
    (odoTM d).orun O (tickCost d n ds) (tickCfgJ d n 0 ds buf) =
      tickCfgJ d n 0 ds' (buf ++ [true]) := by
  have h := tick_one_gen hn hd O 0 ds ds' buf hb hinc
  simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append] at h
  exact h

/-- 正向迭代：`t` 次 tick 后的里程表状态（`odoInc` 溢出则原地不动）。 -/
def tickIter (n t : ℕ) (bs : List ℕ) : List ℕ :=
  (fun bs => (odoInc n bs).getD bs)^[t] bs

theorem tickIter_zero (n : ℕ) (bs : List ℕ) : tickIter n 0 bs = bs := rfl

theorem tickIter_succ (n t : ℕ) (bs : List ℕ) :
    tickIter n (t + 1) bs = (odoInc n (tickIter n t bs)).getD (tickIter n t bs) := by
  show (fun bs => (odoInc n bs).getD bs)^[t + 1] bs = _
  rw [Function.iterate_succ_apply']
  rfl

theorem tickIter_succ' (n t : ℕ) (bs : List ℕ) :
    tickIter n (t + 1) bs = tickIter n t ((odoInc n bs).getD bs) := by
  show (fun bs => (odoInc n bs).getD bs)^[t + 1] bs = _
  rw [Function.iterate_succ_apply]
  rfl

/-- 迭代保「每位 `< n`」。 -/
theorem tickIter_bound {n : ℕ} (hn : 1 ≤ n) :
    ∀ (t : ℕ) {bs : List ℕ}, (∀ b ∈ bs, b < n) → ∀ b ∈ tickIter n t bs, b < n := by
  intro t
  induction t with
  | zero => intro bs hb; exact hb
  | succ k ih =>
    intro bs hb
    rw [tickIter_succ]
    have hb' : ∀ y ∈ tickIter n k bs, y < n := ih hb
    rcases he : odoInc n (tickIter n k bs) with _ | bs'
    · exact hb'
    · exact odoInc_bound hb' bs' he

/-- 迭代保长。 -/
theorem tickIter_length {n : ℕ} (hn : 1 ≤ n) :
    ∀ (t : ℕ) (bs : List ℕ), (∀ b ∈ bs, b < n) → (tickIter n t bs).length = bs.length := by
  intro t
  induction t with
  | zero => intro bs _; rfl
  | succ k ih =>
    intro bs hb
    rw [tickIter_succ]
    have hb' : ∀ y ∈ tickIter n k bs, y < n := tickIter_bound hn k hb
    rcases he : odoInc n (tickIter n k bs) with _ | bs'
    · exact ih bs hb
    · show bs'.length = bs.length
      rw [odoInc_length (bs := tickIter n k bs) bs' he, ih bs hb]

theorem tickIter_succ_of {n : ℕ} {bs bs' : List ℕ} (he : odoInc n bs = some bs') (k : ℕ) :
    tickIter n (k + 1) bs = tickIter n k bs' := by
  rw [tickIter_succ', he]
  rfl

/-- 迭代值：有空间（值 `+ t < n^k`）时值恰 `+ t`。 -/
theorem tickIter_val {n : ℕ} (hn : 1 ≤ n) :
    ∀ (t : ℕ) (bs : List ℕ), (∀ b ∈ bs, b < n) → odoVal n bs + t < n ^ bs.length →
      odoVal n (tickIter n t bs) = odoVal n bs + t := by
  intro t
  induction t with
  | zero => intro bs _ _; rfl
  | succ k ih =>
    intro bs hb hlt
    have hne : odoInc n bs ≠ none := by
      intro h
      have hall := (odoInc_none hb).mp h
      have hv := odoVal_all_last hn bs hall
      omega
    rcases he : odoInc n bs with _ | bs'
    · exact absurd he hne
    · rw [tickIter_succ_of he k]
      have hval : odoVal n bs' = odoVal n bs + 1 := odoInc_val hb bs' he
      have hb' : ∀ b ∈ bs', b < n := odoInc_bound hb bs' he
      have hlen : bs'.length = bs.length := odoInc_length bs' he
      have hlt' : odoVal n bs' + k < n ^ bs'.length := by rw [hval, hlen]; omega
      rw [ih bs' hb' hlt', hval]
      omega

/-- `t` 个 tick 的总步数（沿 `odoInc` 路径逐 tick 累加）。 -/
def tickSum (d n : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | t + 1, bs => tickCost d n bs + tickSum d n t ((odoInc n bs).getD bs)

/-- **总 tick**：从任意（每位 `< n`、值 `+ t < n^d`）状态连跑 `t` 次 tick，
状态恰为 `tickIter`、缓冲恰多 `t` 个 `true`，步数恰为 `tickSum`。 -/
theorem tick_carry {d n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (O : List Bool → Bool) :
    ∀ (t : ℕ) (bs : List ℕ) (buf : List Bool), (∀ b ∈ bs, b < n) →
      odoVal n bs + t < n ^ bs.length →
      (odoTM d).orun O (tickSum d n t bs) (tickCfgJ d n 0 bs buf) =
        tickCfgJ d n 0 (tickIter n t bs) (buf ++ List.replicate t true) := by
  intro t
  induction t with
  | zero =>
    intro bs buf hb hlt
    simp only [tickSum, tickIter_zero, List.replicate_zero, List.append_nil]
    rfl
  | succ k ih =>
    intro bs buf hb hlt
    have hne : odoInc n bs ≠ none := by
      intro h
      have hall := (odoInc_none hb).mp h
      have hv := odoVal_all_last (by omega : 1 ≤ n) bs hall
      omega
    rcases he : odoInc n bs with _ | bs'
    · exact absurd he hne
    · have hb' : ∀ b ∈ bs', b < n := odoInc_bound hb bs' he
      have hval : odoVal n bs' = odoVal n bs + 1 := odoInc_val hb bs' he
      have hlen : bs'.length = bs.length := odoInc_length bs' he
      have hlt' : odoVal n bs' + k < n ^ bs'.length := by rw [hval, hlen]; omega
      have hsum : tickSum d n (k + 1) bs = tickCost d n bs + tickSum d n k bs' := by
        simp only [tickSum, he, Option.getD_some]
      rw [hsum]
      conv_lhs => rw [OTM.orun_add]
      rw [tick_one' hn hd O bs bs' buf hb he]
      rw [tickIter_succ_of he k]
      rw [ih bs' (buf ++ [true]) hb' hlt']
      rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]

theorem tickSum_zero (d n : ℕ) (bs : List ℕ) : tickSum d n 0 bs = 0 := rfl

theorem tickSum_succ (d n t : ℕ) (bs : List ℕ) :
    tickSum d n (t + 1) bs = tickCost d n bs + tickSum d n t ((odoInc n bs).getD bs) := rfl

/-- 单 tick 代价上界。 -/
theorem tickCost_le {d n : ℕ} (hn : 1 ≤ n) :
    ∀ (bs : List ℕ), (∀ b ∈ bs, b < n) →
      tickCost d n bs ≤ bs.length * (4 * n + 4) + (2 * n + 2 * d + 6) := by
  intro bs
  induction bs with
  | nil => intro _; simp only [tickCost]; omega
  | cons b bs ih =>
    intro hb
    have hbn : b < n := hb b (List.mem_cons_self ..)
    have hbs : ∀ y ∈ bs, y < n := fun y hy => hb y (List.mem_cons_of_mem b hy)
    rw [tickCost]
    by_cases hc : b + 1 < n
    · rw [if_pos hc]
      simp only [List.length_cons]
      have h1 : b ≤ n - 1 := by omega
      have h2 : (bs.length + 1) * (4 * n + 4) = bs.length * (4 * n + 4) + (4 * n + 4) := by ring
      omega
    · rw [if_neg hc]
      simp only [List.length_cons]
      have h1 := ih hbs
      have h2 : (bs.length + 1) * (4 * n + 4) = bs.length * (4 * n + 4) + (4 * n + 4) := by ring
      omega

/-- 总 tick 步数上界。 -/
theorem tickSum_le {d n : ℕ} (hn : 1 ≤ n) :
    ∀ (t : ℕ) (bs : List ℕ), (∀ b ∈ bs, b < n) →
      tickSum d n t bs ≤ t * (bs.length * (4 * n + 4) + (2 * n + 2 * d + 6)) := by
  intro t
  induction t with
  | zero => intro bs _; rw [tickSum_zero]; exact Nat.zero_le _
  | succ k ih =>
    intro bs hb
    rw [tickSum_succ]
    have hb' : ∀ b ∈ (odoInc n bs).getD bs, b < n := by
      rcases he : odoInc n bs with _ | bs'
      · exact hb
      · exact odoInc_bound hb bs' he
    have hlen : ((odoInc n bs).getD bs).length = bs.length := by
      rcases he : odoInc n bs with _ | bs'
      · rfl
      · show bs'.length = bs.length
        rw [odoInc_length bs' he]
    have h1 := tickCost_le (d := d) hn bs hb
    have h2 := ih ((odoInc n bs).getD bs) hb'
    rw [hlen] at h2
    have h3 : (k + 1) * (bs.length * (4 * n + 4) + (2 * n + 2 * d + 6))
        = k * (bs.length * (4 * n + 4) + (2 * n + 2 * d + 6))
          + (bs.length * (4 * n + 4) + (2 * n + 2 * d + 6)) := by ring
    rw [h3]
    omega

/-! ### 16.1 收尾：全满撞空白绕回

`odoVal` 取满（值 `= n^k - 1`）时每位必为 `n-1`，所以连跑 `n^d - 1` 次 tick 后
块形就是 `(n-1)^d`；最后一次 tick 撞到空白，走 `odo_wrap_run` 收尾。 -/

/-- 每位都是 `a` 的列表就是 `a^k`。 -/
theorem List.eq_replicate_of_forall {α : Type} (a : α) :
    ∀ (bs : List α), (∀ b ∈ bs, b = a) → bs = List.replicate bs.length a := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro h
    have hb : b = a := h b (List.mem_cons_self ..)
    have hbs : ∀ y ∈ bs, y = a := fun y hy => h y (List.mem_cons_of_mem b hy)
    rw [hb, List.length_cons, List.replicate_succ]
    conv_lhs => rw [ih hbs]

/-- **`odoVal` 取满**：每位 `< n` 且值 `+1` 恰为 `n^k` ⇒ 每位都是 `n-1`。 -/
theorem odoVal_last_of {n : ℕ} (hn : 2 ≤ n) :
    ∀ (bs : List ℕ), (∀ b ∈ bs, b < n) → odoVal n bs + 1 = n ^ bs.length →
      ∀ b ∈ bs, b = n - 1 := by
  intro bs
  induction bs with
  | nil => intro _ _ b hb; exact absurd hb (by simp)
  | cons a as ih =>
    intro hb hval
    have ha : a < n := hb a (List.mem_cons_self ..)
    have has : ∀ y ∈ as, y < n := fun y hy => hb y (List.mem_cons_of_mem a hy)
    have hlt := odoVal_lt (by omega : 1 ≤ n) as has
    have hpow : n ^ (a :: as).length = n * n ^ as.length := by
      rw [List.length_cons, Nat.pow_succ']
    rw [hpow] at hval
    simp only [odoVal] at hval
    have key : a + 1 = n * (n ^ as.length - odoVal n as) := by
      rw [Nat.mul_sub]
      omega
    have hle : n * (n ^ as.length - odoVal n as) ≤ n * 1 := by
      rw [← key]; omega
    have hne : n ^ as.length - odoVal n as ≠ 0 := by
      rintro h0
      rw [h0, Nat.mul_zero] at key
      omega
    have hmv1 : n ^ as.length - odoVal n as = 1 := by
      have h1 : n ^ as.length - odoVal n as ≤ 1 := Nat.le_of_mul_le_mul_left hle (by omega)
      omega
    have ha' : a = n - 1 := by
      rw [hmv1, Nat.mul_one] at key
      omega
    have hval' : odoVal n as + 1 = n ^ as.length := by
      have h2 : n * (odoVal n as + 1) = n * n ^ as.length := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    intro b hbm
    rcases List.mem_cons.mp hbm with h | h'
    · rw [h]; exact ha'
    · exact ih has hval' b h'

/-- **收尾一步**：全满（`(n-1)^d`）时最后一次 tick 撞空白绕回 `oQ26`，并发出剩下的一位 `true`
和 d 位 `true`、最后一位 `false`（`(d-1)(3n+3) + n + (d+2)` 步）。 -/
theorem tick_final {d n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (O : List Bool → Bool)
    (buf : List Bool) :
    (odoTM d).orun O ((d - 1) * (3 * n + 3) + (n + (d + 2)))
        (tickCfgJ d n 0 (List.replicate d (n - 1)) buf) =
      ⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
        buf ++ true :: (List.replicate d true ++ [false])⟩ := by
  have hcarry : (odoTM d).orun O ((d - 1) * (3 * n + 3))
      (tickCfgJ d n 0 (List.replicate d (n - 1)) buf) =
        tickCfgJ d n (d - 1) ((n - 1) :: []) buf := by
    have h := tick_carry_k (d := d) hn O 0 (d - 1) (n - 1) (by omega) [] buf
    rw [show List.replicate d (n - 1) = List.replicate (d - 1) (n - 1) ++ (n - 1) :: [] from by
      conv_lhs => rw [show d = (d - 1) + 1 from by omega]
      rw [List.replicate_add, List.replicate_one]]
    rw [Nat.zero_add] at h
    exact h
  have hscan : (odoTM d).orun O n
      (tickCfgJ d n (d - 1) ((n - 1) :: []) buf) =
        ⟨⟨oQ21 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩, buf⟩ := by
    have h1 : tickCfgJ d n (d - 1) ((n - 1) :: []) buf =
        ⟨⟨oQ20 d, tickL d n (d - 1), odoHead n (n - 1),
          odoTail n (n - 1) ++ odoSuf n []⟩, buf⟩ := rfl
    rw [h1, odoHead_pos (n := n) (b := n - 1) (by omega), odoTail_full hn]
    rw [show List.replicate (n - 2) cX ++ [c1] ++ odoSuf n []
        = List.replicate (n - 2) cX ++ c1 :: (c0 :: []) from by
      rw [show odoSuf n ([] : List ℕ) = [c0] from rfl]
      simp only [List.append_assoc, List.singleton_append]]
    exact run_O1_full hn O (tickL d n (d - 1)) c0 [] buf
  rw [show (d - 1) * (3 * n + 3) + (n + (d + 2)) = ((d - 1) * (3 * n + 3)) + (n + (d + 2)) from rfl]
  rw [OTM.orun_add, hcarry, OTM.orun_add, hscan]
  exact odo_wrap_run hd O (List.replicate n cX ++ tickL d n (d - 1)) [] buf

/-- **tick 段总装**：从全 `0` 块型连跑 `n^d` 次 tick 到 `oQ26`，
缓冲恰为 `1^{n^d+d} ␣`（**无尾段**）。 -/
theorem tick_segment {d n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (O : List Bool → Bool)
    (buf : List Bool) :
    (odoTM d).orun O (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2))))
        (tickCfgJ d n 0 (List.replicate d 0) buf) =
      ⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
        buf ++ List.replicate (n ^ d + d) true ++ [false]⟩ := by
  have hnd : 1 ≤ n ^ d := Nat.one_le_pow d n (by omega)
  have hlt : odoVal n (List.replicate d 0) + (n ^ d - 1) < n ^ (List.replicate d 0).length := by
    rw [odoVal_zeros, List.length_replicate]
    omega
  have hb : ∀ b ∈ List.replicate d 0, b < n := by
    intro b hb
    rw [List.eq_of_mem_replicate hb]
    omega
  have hrun := tick_carry (d := d) hn hd O (n ^ d - 1) (List.replicate d 0) buf hb hlt
  -- 值取满 ⇒ 块形全 `n-1`
  have hval : odoVal n (tickIter n (n ^ d - 1) (List.replicate d 0)) + 1 = n ^ d := by
    have hz := tickIter_val (by omega : 1 ≤ n) (n ^ d - 1) (List.replicate d 0) hb hlt
    rw [hz, odoVal_zeros, Nat.zero_add]
    omega
  have hlen : (tickIter n (n ^ d - 1) (List.replicate d 0)).length = d := by
    rw [tickIter_length (by omega : 1 ≤ n) (n ^ d - 1) (List.replicate d 0) hb,
      List.length_replicate]
  have hall : ∀ b ∈ tickIter n (n ^ d - 1) (List.replicate d 0), b = n - 1 := by
    refine odoVal_last_of hn _ ?_ ?_
    · exact tickIter_bound (by omega : 1 ≤ n) (n ^ d - 1) hb
    · rw [hlen]; exact hval
  have hshape : tickIter n (n ^ d - 1) (List.replicate d 0) = List.replicate d (n - 1) := by
    rw [List.eq_replicate_of_forall (n - 1) _ hall, hlen]
  rw [show tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2)))
      = tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2))) from rfl]
  rw [OTM.orun_add, hrun, hshape]
  rw [tick_final hn hd O (buf ++ List.replicate (n ^ d - 1) true)]
  -- 缓冲：`replicate (n^d-1) ++ [true] ++ replicate d ++ [false] = replicate (n^d+d) ++ [false]`
  have hbuf : List.replicate (n ^ d - 1) true ++ true :: (List.replicate d true ++ [false])
      = List.replicate (n ^ d + d) true ++ [false] := by
    rw [replicate_append_self_cons, show n ^ d - 1 + 1 = n ^ d from by omega,
      ← List.append_assoc, ← List.replicate_add]
  rw [List.append_assoc]
  rw [hbuf]
  rw [List.append_assoc]

/-! ## §17 出口：`oseq` 接 `codeEmitOTM (codeTail s)`

到询问态时缓冲是 `1^n ␣ x 1^{n^d+d} ␣`（**无尾段**）。把尾段用 `oseq` 接上，
缓冲就成 `codeQuery s x (|x|^d + d)`。这里把「跑到询问态」当**前提**：
它需要设置段 + 复制段（`oQ17 → oQ20`）+ `tick_segment`，复制段尚未入库（见 NOTES §H）。 -/

/-- 复合机初始格局 = 左嵌入。 -/
theorem odo_oseq_oinit {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : OTM Q₁ Γ) (N : OTM Q₂ Γ) (x : List Bool) :
    (M.oseq N).oinit x = OSeq.embL (Q₂ := Q₂) (M.oinit x) := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-- **出口连接器**：`odoTM d` 若在 `K` 步内到询问态、缓冲 `1^n ␣ x 1^{n^d+d} ␣`，
则与 `codeEmitOTM (codeTail s)` 复合后（`K + 1 + |codeTail s|` 步）缓冲恰为
`codeQuery s x (|x|^d + d)`——即 `PrintsExactQueryAt s (·^d + ·)` 的逐点尾巴。 -/
theorem odo_oseq_query {d : ℕ} (s : SpaceDecider) (x : List Bool) (K : ℕ)
    (l : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (hcore : (odoTM d).orun codeOracle2 K ((odoTM d).oinit x)
      = ⟨⟨(odoTM d).ask, l, a, r⟩,
          CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length ^ d + d)⟩) :
    ∃ (l' : List Γ₅) (a' : Γ₅) (r' : List Γ₅),
      ((odoTM d).oseq (codeEmitOTM (codeTail s))).orun codeOracle2
          (K + 1 + (codeTail s).length)
          (((odoTM d).oseq (codeEmitOTM (codeTail s))).oinit x) =
        ⟨⟨((odoTM d).oseq (codeEmitOTM (codeTail s))).ask, l', a', r'⟩,
          codeQuery s x (x.length ^ d + d)⟩ := by
  have hstate : ((odoTM d).orun codeOracle2 K ((odoTM d).oinit x)).cfg.state
      = (odoTM d).ask := by
    rw [hcore]
  have hgood := OTM.good_of_endpoint_ask (odoTM d) codeOracle2
    (odo_ask_ne_accept d) (odo_ask_ne_reject d) (odo_yes d) (odo_no d) hstate
  have hbl : (odoTM d).blank = (codeEmitOTM (codeTail s)).blank := rfl
  have hrun := OSeqProof.run_oseq (M := odoTM d) (N := codeEmitOTM (codeTail s)) hbl
    codeOracle2 ((odoTM d).oinit x) K hgood hstate (codeTail s).length
  rw [hcore] at hrun
  have hE := codeEmit_run (codeTail s) codeOracle2
    (CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length ^ d + d)) l a r
  rw [hE] at hrun
  have hbuf : (CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length ^ d + d))
      ++ codeTail s = codeQuery s x (x.length ^ d + d) := by
    rw [codeQuery]
  rw [hbuf] at hrun
  refine ⟨l, a, r, ?_⟩
  rw [odo_oseq_oinit]
  exact hrun

/-- `oinit (1^n)` 就是 `oQ0` 开头的 `1^n` 块（供设置段 / 整跑用）。 -/
theorem odo_oinit_unary {d n : ℕ} (hn : 1 ≤ n) :
    (odoTM d).oinit (List.replicate n true) = ⟨⟨oQ0 d, [], c1, odoAll (n - 1)⟩, []⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [List.replicate_succ]
  show (odoTM d).oinit (true :: List.replicate k true) = ⟨⟨oQ0 d, [], c1, odoAll k⟩, []⟩
  rw [show odoAll k = (List.replicate k true).map (odoTM d).toTM.inp from by
    rw [odoAll, List.map_replicate]
    rfl]
  rfl

/-- **整跑骨架**：设置段 + 复制段（**前提 `hcopy`，尚未入库**）+ tick 段 ⇒ 到询问态。
入口 `oinit (1^n)`，缓冲恰为 `1^n ␣ 1^n 1^{n^d+d} ␣`（= `unary n ++ x ++ unary (n^d+d)`，
`x = 1^n`；**无尾段**）。补上 `hcopy` 就立刻接上 `odo_oseq_query`。 -/
theorem odo_run_via_copy {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (O : List Bool → Bool) (C : ℕ)
    (hcopy : (odoTM d).orun O C
      ⟨⟨oQ17 d, [cC], c1, List.replicate (d - 2) c1 ++ cH :: (odoAll n ++ [c0])⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩
      = tickCfgJ d n 0 (List.replicate d 0)
          (List.replicate n true ++ [false] ++ List.replicate n true)) :
    (odoTM d).orun O (4 * n + 7 + d + C + (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2)))))
        ((odoTM d).oinit (List.replicate n true)) =
      ⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
        List.replicate n true ++ [false] ++ List.replicate n true
          ++ List.replicate (n ^ d + d) true ++ [false]⟩ := by
  rw [odo_oinit_unary (by omega : 1 ≤ n)]
  rw [show 4 * n + 7 + d + C + (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2))))
      = (4 * n + 7 + d) + (C + (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2))))) from by ring]
  rw [OTM.orun_add, odo_setup_run (by omega : 2 ≤ d) O (by omega : 1 ≤ n)]
  rw [show C + (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2))))
      = C + (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2)))) from rfl]
  rw [OTM.orun_add, hcopy]
  exact tick_segment (by omega : 2 ≤ n) (by omega : 1 ≤ d) O
    (List.replicate n true ++ [false] ++ List.replicate n true)

/-- 带宽：带子总长（左 + 头格 + 右）。 -/
def odoWidth {Q : Type} (c : OCfg Q Γ₅) : ℕ := c.cfg.left.length + 1 + c.cfg.right.length

theorem odoBlk_length {n b : ℕ} (hb : b ≤ n) : (odoBlk n b).length = n := by
  rw [odoBlk, List.length_append, List.length_replicate, List.length_replicate]
  omega

theorem odoTail_length {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ n) : (odoTail n b).length = n - 1 := by
  rw [odoTail]
  by_cases h : b = 0
  · rw [if_pos h, List.length_replicate]
  · rw [if_neg h, List.length_append, List.length_replicate, List.length_replicate]
    omega

theorem odoSuf_length (n : ℕ) :
    ∀ (bs : List ℕ), (∀ b ∈ bs, b ≤ n) → (odoSuf n bs).length = bs.length * (n + 1) + 1 := by
  intro bs
  induction bs with
  | nil => intro _; simp only [odoSuf, List.length_cons, List.length_nil, Nat.zero_mul,
      Nat.zero_add]
  | cons b bs ih =>
    intro hb
    have hbb : b ≤ n := hb b (List.mem_cons_self ..)
    have hbs : ∀ y ∈ bs, y ≤ n := fun y hy => hb y (List.mem_cons_of_mem b hy)
    rw [odoSuf, List.length_cons, List.length_append, odoBlk_length hbb, ih hbs,
      List.length_cons]
    ring

/-- **tick 段带宽**：`j` 个复位块在前、后接 `d-j-1` 个块时，带宽恰 `d(n+2)+1`（取等）。 -/
theorem tickCfgJ_width {d n j : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (b : ℕ) (bs' : List ℕ)
    (buf : List Bool) (hb : b ≤ n) (hbs' : ∀ y ∈ bs', y ≤ n)
    (hcnt : j + 1 + bs'.length = d) :
    odoWidth (tickCfgJ d n j (b :: bs') buf) = d * (n + 2) + 1 := by
  rw [odoWidth]
  show (tickL d n j).length + 1
      + (odoTail n b ++ odoSuf n bs').length = d * (n + 2) + 1
  rw [tickL, List.length_append, tickW_length d n hd j, List.length_append,
    odoTail_length hn hb, odoSuf_length n bs' hbs']
  have hlen : bs'.length = d - j - 1 := by omega
  rw [hlen]
  simp only [List.length_singleton]
  have h1 : n - 1 + 1 = n := by omega
  have h2 : (d - j - 1) + (j + 1) = d := by omega
  nlinarith [h1, h2]

/-! ## §18 复制段（`oQ17 → oQ20`）：`d-1` 轮「消耗一格预算 + 复制一个块」

`j` 轮完成后（`1 ≤ j ≤ d-2`）的带形（头 = 右数第一格未消耗预算 `c1`）：
左（近→远）`1^{d-2-j} cX cC`，右 `X^{j-1} cH 1^n (cH 1^n)^j`。
最后一轮后头落在 `cX` 上（`d-2` 个 `cX` 在左）。 -/

/-- 右带末端补一个空白格。 -/
def ocfgPad {Q : Type} (c : OCfg Q Γ₅) : OCfg Q Γ₅ :=
  ⟨{ c.cfg with right := c.cfg.right ++ [c0] }, c.buf⟩

/-- 「`A` 与 `B` 至多差右带末端一个空白格（`A` 多）」。 -/
def padRel {Q : Type} (A B : OCfg Q Γ₅) : Prop :=
  A = B ∨ (A.cfg.state = B.cfg.state ∧ A.cfg.left = B.cfg.left ∧ A.cfg.head = B.cfg.head ∧
    A.cfg.right = B.cfg.right ++ [c0] ∧ A.buf = B.buf)

/-- 一步：末端补的空白格不会改变机器行为（至多把空格吃掉）。 -/
theorem cstep_pad {Q : Type} [DecidableEq Q] (M : TM Q Γ₅) (hbl : M.blank = c0) (c : Cfg Q Γ₅) :
    ∃ (s' : Q) (l' : List Γ₅) (a' : Γ₅) (R' : List Γ₅),
      M.step c = ⟨s', l', a', R'⟩ ∧
      (M.step ⟨c.state, c.left, c.head, c.right ++ [c0]⟩ = ⟨s', l', a', R' ++ [c0]⟩ ∨
       M.step ⟨c.state, c.left, c.head, c.right ++ [c0]⟩ = ⟨s', l', a', R'⟩) := by
  by_cases h : M.halted c
  · have h2 : M.halted ⟨c.state, c.left, c.head, c.right ++ [c0]⟩ := h
    exact ⟨c.state, c.left, c.head, c.right,
      by simp only [TM.step, if_pos h],
      Or.inl (by simp only [TM.step, if_pos h2])⟩
  · have h2 : ¬ M.halted ⟨c.state, c.left, c.head, c.right ++ [c0]⟩ := h
    generalize hδ : M.δ c.state c.head = t
    obtain ⟨s, a, dr⟩ := t
    simp only [TM.step, if_neg h, if_neg h2, hδ]
    cases dr with
    | stay => exact ⟨s, c.left, a, c.right, rfl, Or.inl rfl⟩
    | left =>
        cases hl : c.left with
        | nil =>
            exact ⟨s, [], M.blank, a :: c.right,
              by simp only [TM.move, hl], Or.inl (by simp only [TM.move, hl, List.cons_append])⟩
        | cons b l' =>
            exact ⟨s, l', b, a :: c.right,
              by simp only [TM.move, hl], Or.inl (by simp only [TM.move, hl, List.cons_append])⟩
    | right =>
        cases hr : c.right with
        | nil =>
            exact ⟨s, a :: c.left, M.blank, [],
              by simp only [TM.move, hr],
              Or.inr (by simp only [TM.move, hr, List.nil_append]; rw [hbl])⟩
        | cons b r' =>
            exact ⟨s, a :: c.left, b, r',
              by simp only [TM.move, hr], Or.inl (by simp only [TM.move, hr, List.cons_append])⟩

/-- 末端补空白的一步（OTM 级）：`padRel` 保持。 -/
theorem ostep_pad {Q : Type} [DecidableEq Q] (M : OTM Q Γ₅) (hbl : M.blank = c0)
    (O : List Bool → Bool) (c : OCfg Q Γ₅) :
    padRel (M.ostep O (ocfgPad c)) (M.ostep O c) := by
  obtain ⟨⟨st, l, a, r⟩, buf⟩ := c
  by_cases h1 : M.halted (⟨st, l, a, r⟩ : Cfg Q Γ₅)
  · have h1' : M.halted (⟨st, l, a, r ++ [c0]⟩ : Cfg Q Γ₅) := h1
    simp only [OTM.ostep, h1, h1', ocfgPad, reduceIte]
    simp [padRel]
  · have h1' : ¬ M.halted (⟨st, l, a, r ++ [c0]⟩ : Cfg Q Γ₅) := h1
    by_cases h2 : st = M.ask
    · subst h2
      simp only [OTM.ostep, h1, h1', OTM.answer, ocfgPad, reduceIte]
      refine Or.inr ⟨rfl, rfl, rfl, rfl, ?_⟩
      by_cases hb : O buf = true <;> simp [hb]
    · obtain ⟨s', l', a', R', hstep, hpad⟩ :=
        cstep_pad (M := M.toTM) hbl (⟨st, l, a, r⟩ : Cfg Q Γ₅)
      simp only [OTM.ostep, h1, h1', h2, OTM.plain, ocfgPad, reduceIte]
      rw [hstep] at *
      rcases hpad with hpad | hpad
      · simp only [hpad]; simp [padRel]
      · left; rw [hpad]

/-- `padRel` 就是「相等或末端多一格」。 -/
theorem padRel_pad {Q : Type} {A B : OCfg Q Γ₅} (h : padRel A B) : A = B ∨ A = ocfgPad B := by
  rcases h with h | ⟨hs, hl, ha, hr, hb⟩
  · exact Or.inl h
  · right
    obtain ⟨⟨st, l, a, r⟩, buf⟩ := A
    obtain ⟨⟨st', l', a', r'⟩, buf'⟩ := B
    simp only [OCfg.mk.injEq, Cfg.mk.injEq, ocfgPad] at hs hl ha hr hb ⊢
    exact ⟨⟨hs, hl, ha, hr⟩, hb⟩

/-- 一步（任意 `padRel` 对）：`padRel` 保持。 -/
theorem ostep_padrel {Q : Type} [DecidableEq Q] (M : OTM Q Γ₅) (hbl : M.blank = c0)
    (O : List Bool → Bool) {A B : OCfg Q Γ₅} (h : padRel A B) :
    padRel (M.ostep O A) (M.ostep O B) := by
  rcases padRel_pad h with rfl | hA
  · exact Or.inl rfl
  · rw [hA]; exact ostep_pad (M := M) hbl O B

/-- `k` 步：`padRel` 保持。 -/
theorem orun_padrel {Q : Type} [DecidableEq Q] (M : OTM Q Γ₅) (hbl : M.blank = c0)
    (O : List Bool → Bool) {A B : OCfg Q Γ₅} (h : padRel A B) (k : ℕ) :
    padRel (M.orun O k A) (M.orun O k B) := by
  induction k generalizing A B with
  | zero => exact h
  | succ k ih => exact ih (ostep_padrel (M := M) hbl O h)

/-- 末端补空白：跑 `k` 步后仍然只差（至多）一个末端空白格。 -/
theorem orun_pad {Q : Type} [DecidableEq Q] (M : OTM Q Γ₅) (hbl : M.blank = c0)
    (O : List Bool → Bool) (k : ℕ) (c : OCfg Q Γ₅) :
    padRel (M.orun O k (ocfgPad c)) (M.orun O k c) := by
  apply orun_padrel (M := M) hbl O _ k
  exact Or.inr ⟨rfl, rfl, rfl, by simp only [ocfgPad], rfl⟩

/-! ### 18.1 扫描引理 -/

/-- 右扫过 `W`（全非空白）到空白，写 `g'` 并停：`|W|+2` 步，不发位。 -/
theorem walkR_stop {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {n : ℕ}
    (hq : q.val = n) (hn : n < 26) {g' : Γ₅}
    (hδ1 : ∀ y : Γ₅, y ≠ c0 → (odoTM d).δ q y = (q, y, Dir.right))
    (hwr1 : ∀ y : Γ₅, y ≠ c0 → (odoTM d).wr q y = none)
    (hδ0 : (odoTM d).δ q c0 = (q', g', Dir.stay))
    (hwr0 : (odoTM d).wr q c0 = none) :
    ∀ (l : List Γ₅) (g : Γ₅) (W : List Γ₅) (buf : List Bool), g ≠ c0 → (∀ y ∈ W, y ≠ c0) →
      (odoTM d).orun O (W.length + 2) ⟨⟨q, l, g, W⟩, buf⟩ =
        ⟨⟨q', W.reverse ++ g :: l, g', []⟩, buf⟩ := by
  intro l g W
  induction W generalizing l g with
  | nil =>
      intro buf hg _
      rw [show (([].length : ℕ) + 2) = 1 + 1 by norm_num, OTM.orun_add, orun_one, orun_one]
      rw [stepRn (d := d) O hq hn (hδ := hδ1 g hg) (hwr := hwr1 g hg),
        stepS (d := d) O hq hn (hδ := hδ0) (hwr := hwr0)]
      simp
  | cons a W' ih =>
      intro buf hg hW
      have ha : a ≠ c0 := hW a (List.mem_cons_self ..)
      have hW' : ∀ y ∈ W', y ≠ c0 := fun y hy => hW y (List.mem_cons_of_mem a hy)
      rw [show ((a :: W').length + 2) = 1 + (W'.length + 2) by
        simp only [List.length_cons]; omega, OTM.orun_add, orun_one]
      rw [stepR (d := d) O hq hn (b := a) (r := W') (hδ := hδ1 g hg) (hwr := hwr1 g hg)]
      simp only [Option.toList_none, List.append_nil]
      rw [ih (g :: l) a buf ha hW']
      simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append,
        List.nil_append]

/-- 左扫过 `W`（全 `≠ cC`）到 `cC` 并停：`|W|+2` 步。 -/
theorem walkL_cC {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {n : ℕ}
    (hq : q.val = n) (hn : n < 26)
    (hδ1 : ∀ y : Γ₅, y ≠ cC → (odoTM d).δ q y = (q, y, Dir.left))
    (hwr1 : ∀ y : Γ₅, y ≠ cC → (odoTM d).wr q y = none)
    (hδc : (odoTM d).δ q cC = (q', cC, Dir.stay))
    (hwrc : (odoTM d).wr q cC = none) :
    ∀ (W : List Γ₅) (g : Γ₅) (R : List Γ₅) (buf : List Bool), g ≠ cC → (∀ y ∈ W, y ≠ cC) →
      (odoTM d).orun O (W.length + 2) ⟨⟨q, W ++ [cC], g, R⟩, buf⟩ =
        ⟨⟨q', [], cC, W.reverse ++ g :: R⟩, buf⟩ := by
  intro W
  induction W with
  | nil =>
      intro g R buf hg _
      rw [show (([].length : ℕ) + 2) = 1 + 1 by norm_num, OTM.orun_add, orun_one, orun_one]
      simp only [List.nil_append, List.reverse_nil]
      rw [stepL (d := d) O hq hn (l := ([] : List Γ₅)) (b := cC) (hδ := hδ1 g hg) (hwr := hwr1 g hg),
        stepS (d := d) O hq hn (l := ([] : List Γ₅)) (hδ := hδc) (hwr := hwrc)]
      simp
  | cons a W' ih =>
      intro g R buf hg hW
      have ha : a ≠ cC := hW a (List.mem_cons_self ..)
      have hW' : ∀ y ∈ W', y ≠ cC := fun y hy => hW y (List.mem_cons_of_mem a hy)
      rw [show ((a :: W').length + 2) = 1 + (W'.length + 2) by
        simp only [List.length_cons]; omega, OTM.orun_add, orun_one]
      simp only [List.cons_append, Option.toList_none, List.append_nil]
      rw [stepL (d := d) O hq hn (l := W' ++ [cC]) (b := a) (hδ := hδ1 g hg) (hwr := hwr1 g hg)]
      simp only [Option.toList_none, List.append_nil]
      rw [ih a (g :: R) buf ha hW']
      simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append,
        List.nil_append]

/-- 右扫过 `W`（全 `≠ cH`）到 `cH`，再右移落在 `b`：`|W|+2` 步。 -/
theorem walkR_cH {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {n : ℕ}
    (hq : q.val = n) (hn : n < 26)
    (hδ1 : ∀ y : Γ₅, y ≠ cH → (odoTM d).δ q y = (q, y, Dir.right))
    (hwr1 : ∀ y : Γ₅, y ≠ cH → (odoTM d).wr q y = none)
    (hδh : (odoTM d).δ q cH = (q', cH, Dir.right))
    (hwrh : (odoTM d).wr q cH = none) :
    ∀ (l : List Γ₅) (g : Γ₅) (W : List Γ₅) (b : Γ₅) (t : List Γ₅) (buf : List Bool),
      g ≠ cH → (∀ y ∈ W, y ≠ cH) →
      (odoTM d).orun O (W.length + 2) ⟨⟨q, l, g, W ++ cH :: b :: t⟩, buf⟩ =
        ⟨⟨q', cH :: (W.reverse ++ g :: l), b, t⟩, buf⟩ := by
  intro l g W
  induction W generalizing l g with
  | nil =>
      intro b t buf hg _
      rw [show (([].length : ℕ) + 2) = 1 + 1 by norm_num, OTM.orun_add, orun_one, orun_one]
      simp only [List.nil_append, List.reverse_nil]
      rw [stepR (d := d) O hq hn (b := cH) (r := b :: t) (hδ := hδ1 g hg) (hwr := hwr1 g hg),
        stepR (d := d) O hq hn (b := b) (r := t) (hδ := hδh) (hwr := hwrh)]
      simp
  | cons a W' ih =>
      intro b t buf hg hW
      have ha : a ≠ cH := hW a (List.mem_cons_self ..)
      have hW' : ∀ y ∈ W', y ≠ cH := fun y hy => hW y (List.mem_cons_of_mem a hy)
      rw [show ((a :: W').length + 2) = 1 + (W'.length + 2) by
        simp only [List.length_cons]; omega, OTM.orun_add, orun_one]
      simp only [List.cons_append, Option.toList_none, List.append_nil]
      rw [stepR (d := d) O hq hn (b := a) (r := W' ++ cH :: b :: t)
        (hδ := hδ1 g hg) (hwr := hwr1 g hg)]
      simp only [Option.toList_none, List.append_nil]
      rw [ih (g :: l) a b t buf ha hW']
      simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append,
        List.nil_append]

/-! ## §19 复制段（`oQ17` → `oQ20`）预备：扫描引理 -/

/-- `oQ15` 右扫过 `W`（全 `≠ cH`）撞上 `cH` 后转 `oQ10`：`|W|+2` 步。 -/
theorem walk15 {d : ℕ} (O : List Bool → Bool) :
    ∀ (l : List Γ₅) (g : Γ₅) (W : List Γ₅) (b : Γ₅) (t : List Γ₅) (buf : List Bool),
      g ≠ cH → (∀ y ∈ W, y ≠ cH) →
      (odoTM d).orun O (W.length + 2) ⟨⟨oQ15 d, l, g, W ++ cH :: b :: t⟩, buf⟩ =
        ⟨⟨oQ10 d, cH :: (W.reverse ++ g :: l), b, t⟩, buf⟩ := by
  intro l g W
  induction W generalizing l g with
  | nil =>
      intro b t buf hg _
      rw [show (([].length : ℕ) + 2) = 1 + 1 by norm_num, OTM.orun_add]
      rw [orun_one, orun_one]
      simp only [List.nil_append]
      rw [s_C6_cons O l g cH (b :: t) buf hg]
      rw [s_C6_cH O (g :: l) b t buf]
      simp only [List.reverse_nil, List.nil_append]
  | cons a W' ih =>
      intro b t buf hg hW
      have ha : a ≠ cH := hW a (List.mem_cons_self ..)
      have hW' : ∀ y ∈ W', y ≠ cH := fun y hy => hW y (List.mem_cons_of_mem a hy)
      rw [show ((a :: W').length + 2) = 1 + (W'.length + 2) by
        simp only [List.length_cons]; omega, OTM.orun_add]
      rw [orun_one]
      simp only [List.cons_append]
      rw [s_C6_cons O l g a (W' ++ cH :: b :: t) buf hg]
      rw [ih (g :: l) a b t buf ha hW']
      simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append,
        List.nil_append]

/-- `oQ13` 读 `cC` 转 `oQ15`，再右扫 `W`（全 `≠ cH`）到 `cH` 后进 `oQ10`：`|W|+2` 步。 -/
theorem run_oQ13_oQ15 {d : ℕ} (O : List Bool → Bool) (W : List Γ₅) (b : Γ₅) (t : List Γ₅)
    (buf : List Bool) (hW : ∀ y ∈ W, y ≠ cH) :
    (odoTM d).orun O (W.length + 2) ⟨⟨oQ13 d, [], cC, W ++ cH :: b :: t⟩, buf⟩ =
      ⟨⟨oQ10 d, cH :: (W.reverse ++ [cC]), b, t⟩, buf⟩ := by
  cases W with
  | nil =>
      rw [show (([].length : ℕ) + 2) = 1 + 1 by norm_num, OTM.orun_add]
      rw [orun_one, orun_one]
      simp only [List.nil_append]
      rw [s_C4a O ([] : List Γ₅) cC cH (b :: t) buf (by decide)]
      rw [s_C6_cH O [cC] b t buf]
      simp only [List.reverse_nil, List.nil_append]
  | cons a W' =>
      have ha : a ≠ cH := hW a (List.mem_cons_self ..)
      have hW' : ∀ y ∈ W', y ≠ cH := fun y hy => hW y (List.mem_cons_of_mem a hy)
      rw [show ((a :: W').length + 2) = 1 + (W'.length + 2) by
        simp only [List.length_cons]; omega, OTM.orun_add]
      rw [orun_one]
      simp only [List.cons_append]
      rw [s_C4a O ([] : List Γ₅) cC a (W' ++ cH :: b :: t) buf (by decide)]
      rw [walk15 O ([cC] : List Γ₅) a W' b t buf ha hW']
      simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append,
        List.nil_append]

/-- 块内 `c1` 缓冲左移一格：`x^k ++ (x :: R) = x^{k+1} ++ R`。 -/
theorem rep_cons_append {α : Type} (k : ℕ) (x : α) (R : List α) :
    List.replicate k x ++ (x :: R) = List.replicate (k + 1) x ++ R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, ih R, List.replicate_succ]
      simp only [List.replicate_succ, List.cons_append]

/-- `oQ16` 左扫复位一个块（`k+1` 格 `cX` 全改回 `c1`），落到分隔 `cH` 左边进 `oQ17`：`k+2` 步。 -/
theorem run_oQ16_restore {d : ℕ} (O : List Bool → Bool) :
    ∀ (k : ℕ) (l0 : List Γ₅) (a : Γ₅) (R : List Γ₅) (buf : List Bool),
      (odoTM d).orun O (k + 2) ⟨⟨oQ16 d, List.replicate k cX ++ (cH :: a :: l0), cX, R⟩, buf⟩ =
        ⟨⟨oQ17 d, l0, a, cH :: (List.replicate (k + 1) c1 ++ R)⟩, buf⟩ := by
  intro k
  induction k with
  | zero =>
      intro l0 a R buf
      rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add]
      rw [orun_one, orun_one]
      simp only [List.replicate_zero, List.nil_append]
      rw [s_CU_X O (a :: l0) cH R buf]
      rw [s_CU_h O l0 a (c1 :: R) buf]
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.singleton_append]
  | succ k ih =>
      intro l0 a R buf
      rw [show (k + 1 + 2 : ℕ) = 1 + (k + 2) by omega, OTM.orun_add]
      rw [orun_one]
      simp only [List.replicate_succ, List.cons_append]
      rw [s_CU_X O (List.replicate k cX ++ (cH :: a :: l0)) cX R buf]
      rw [ih l0 a (c1 :: R) buf]
      rw [rep_cons_append (k + 1) c1 R]
      simp only [List.replicate_succ, List.cons_append]

/-- `oQ17` 左扫过 `W`（全 `cX`）撞 `cC` 转 `oQ14`：`|W|+2` 步。 -/
theorem run_oQ17_cXwalk {d : ℕ} (O : List Bool → Bool) :
    ∀ (W : List Γ₅) (R : List Γ₅) (buf : List Bool), (∀ y ∈ W, y = cX) →
      (odoTM d).orun O (W.length + 2) ⟨⟨oQ17 d, W ++ [cC], cX, R⟩, buf⟩ =
        ⟨⟨oQ14 d, [], cC, W.reverse ++ cX :: R⟩, buf⟩ := by
  intro W
  induction W with
  | nil =>
      intro R buf _
      rw [show (([].length : ℕ) + 2) = 1 + 1 by norm_num, OTM.orun_add]
      rw [orun_one, orun_one]
      simp only [List.nil_append, List.reverse_nil]
      rw [s_CB_X O ([] : List Γ₅) cC R buf]
      rw [s_CB_c O ([] : List Γ₅) (cX :: R) buf]
  | cons a W' ih =>
      intro R buf hW
      have ha : a = cX := hW a (List.mem_cons_self ..)
      have hW' : ∀ y ∈ W', y = cX := fun y hy => hW y (List.mem_cons_of_mem a hy)
      rw [show ((a :: W').length + 2) = 1 + (W'.length + 2) by
        simp only [List.length_cons]; omega, OTM.orun_add]
      rw [orun_one]
      simp only [List.cons_append]
      rw [s_CB_X O (W' ++ [cC]) a R buf]
      rw [ha]
      rw [ih (cX :: R) buf hW']
      simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append,
        List.nil_append]

/-! ### 18.5 复制段（`oQ17 → oQ20`）—— 基本砖块 -/

/-- 右扫过 `W`（全非空白）到**显式**末尾空白 `[c0]`，写 `g'` 并停：`|W|+2` 步。
（`walkR_stop` 的「右端带一个显式 `c0`」版本，复制段第 0 轮要用。） -/
theorem walkR_stop_c0 {d : ℕ} (O : List Bool → Bool) {q q' : Fin (2 * d + 31)} {n : ℕ}
    (hq : q.val = n) (hn : n < 26) {g' : Γ₅}
    (hδ1 : ∀ y : Γ₅, y ≠ c0 → (odoTM d).δ q y = (q, y, Dir.right))
    (hwr1 : ∀ y : Γ₅, y ≠ c0 → (odoTM d).wr q y = none)
    (hδ0 : (odoTM d).δ q c0 = (q', g', Dir.stay))
    (hwr0 : (odoTM d).wr q c0 = none) :
    ∀ (l : List Γ₅) (g : Γ₅) (W : List Γ₅) (buf : List Bool), g ≠ c0 → (∀ y ∈ W, y ≠ c0) →
      (odoTM d).orun O (W.length + 2) ⟨⟨q, l, g, W ++ [c0]⟩, buf⟩ =
        ⟨⟨q', W.reverse ++ g :: l, g', []⟩, buf⟩ := by
  intro l g W
  induction W generalizing l g with
  | nil =>
      intro buf hg _
      rw [show (([].length : ℕ) + 2) = 1 + 1 by norm_num, OTM.orun_add, orun_one, orun_one]
      simp only [List.nil_append]
      rw [stepR (d := d) O hq hn (b := c0) (r := ([] : List Γ₅))
        (hδ := hδ1 g hg) (hwr := hwr1 g hg)]
      simp only [Option.toList_none, List.append_nil]
      rw [stepS (d := d) O hq hn (hδ := hδ0) (hwr := hwr0)]
      simp only [Option.toList_none, List.append_nil, List.reverse_nil, List.nil_append]
  | cons a W' ih =>
      intro buf hg hW
      have ha : a ≠ c0 := hW a (List.mem_cons_self ..)
      have hW' : ∀ y ∈ W', y ≠ c0 := fun y hy => hW y (List.mem_cons_of_mem a hy)
      rw [show ((a :: W').length + 2) = 1 + (W'.length + 2) by
        simp only [List.length_cons]; omega, OTM.orun_add, orun_one]
      simp only [List.cons_append]
      rw [stepR (d := d) O hq hn (b := a) (r := W' ++ [c0])
        (hδ := hδ1 g hg) (hwr := hwr1 g hg)]
      simp only [Option.toList_none, List.append_nil]
      rw [ih (g :: l) a buf ha hW']
      simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append,
        List.nil_append]

/-- 复制段已写好的块（`cH 1^n` 重复 `k` 次，**右端无尾空白**）。 -/
def copyB (n : ℕ) : ℕ → List Γ₅
  | 0 => []
  | k + 1 => cH :: (odoAll n ++ copyB n k)

theorem copyB_succ (n k : ℕ) : copyB n (k + 1) = cH :: (odoAll n ++ copyB n k) := rfl

theorem copyB_length (n : ℕ) : ∀ k : ℕ, (copyB n k).length = k * (n + 1) := by
  intro k
  induction k with
  | zero => simp only [copyB, List.length_nil]; omega
  | succ k ih =>
      simp only [copyB, List.length_cons, List.length_append, odoAll_length, ih]
      ring

/-- 复制段一轮的开头（右端**无**显式空白）：消耗头格预算（`1`→`X`）、右扫到隐式空白写 `cH`、
再左扫回 `cC` 进 `oQ13`。`|A| + 2|W| + 5` 步。 -/
theorem copy_sweep {d : ℕ} (O : List Bool → Bool)
    (A : List Γ₅) (hA0 : ∀ y ∈ A, y ≠ c0) (hAc : ∀ y ∈ A, y ≠ cC)
    (W : List Γ₅) (hW0 : ∀ y ∈ W, y ≠ c0) (hWc : ∀ y ∈ W, y ≠ cC) (hw : W ≠ [])
    (buf : List Bool) :
    (odoTM d).orun O (A.length + 2 * W.length + 5)
      ⟨⟨oQ17 d, A ++ [cC], c1, W⟩, buf⟩
      = ⟨⟨oQ13 d, [], cC, A.reverse ++ cX :: W ++ [cH]⟩, buf⟩ := by
  obtain ⟨w0, W', rfl⟩ : ∃ w0 W', W = w0 :: W' := by
    cases W with
    | nil => exact absurd rfl hw
    | cons w0 W' => exact ⟨w0, W', rfl⟩
  have hw0 : w0 ≠ c0 := hW0 w0 (List.mem_cons_self ..)
  have hW' : ∀ y ∈ W', y ≠ c0 := fun y hy => hW0 y (List.mem_cons_of_mem w0 hy)
  have hW2c : ∀ y ∈ W'.reverse ++ w0 :: cX :: A, y ≠ cC := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hWc y (List.mem_cons_of_mem w0 (by simpa using h))
    · rcases List.mem_cons.mp h with h1 | h2
      · rw [h1]; exact hWc w0 (List.mem_cons_self ..)
      · rcases List.mem_cons.mp h2 with h3 | h4
        · rw [h3]; decide
        · exact hAc y h4
  have hshape : W'.reverse ++ w0 :: cX :: (A ++ [cC])
      = (W'.reverse ++ w0 :: cX :: A) ++ [cC] := by
    simp only [List.cons_append, List.append_assoc]
  have hrev : (W'.reverse ++ w0 :: cX :: A).reverse = A.reverse ++ cX :: w0 :: W' := by
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.reverse_nil,
      List.nil_append, List.singleton_append, List.cons_append, List.append_assoc]
  rw [show (A.length + 2 * (w0 :: W').length + 5)
        = 1 + ((W'.length + 2) + ((W'.reverse ++ w0 :: cX :: A).length + 2)) by
      simp only [List.length_cons, List.length_append, List.length_reverse]; ring,
    OTM.orun_add, orun_one]
  rw [s_oQ17_c1 O (A ++ [cC]) w0 W' buf]
  rw [show (W'.length + 2 + ((W'.reverse ++ w0 :: cX :: A).length + 2))
        = (W'.length + 2) + ((W'.reverse ++ w0 :: cX :: A).length + 2) from rfl, OTM.orun_add]
  rw [walkR_stop (d := d) O (q := oQ18 d) (q' := oQ19 d) (n := 18) rfl (by decide)
    (g' := cH)
    (hδ1 := by intro y hy; rw [d_const 18 y rfl (by decide)]; simp only [constD, if_neg hy])
    (hwr1 := by intro y _; rw [wr_const 18 y rfl (by decide)]; simp only [constW])
    (hδ0 := by rw [d_const 18 c0 rfl (by decide)]; simp only [constD]; simp)
    (hwr0 := by rw [wr_const 18 c0 rfl (by decide)]; simp only [constW])
    (l := cX :: (A ++ [cC])) (g := w0) (W := W') (buf := buf) hw0 hW']
  simp only [List.cons_append, List.append_assoc]
  rw [hshape]
  rw [walkL_cC (d := d) O (q := oQ19 d) (q' := oQ13 d) (n := 19) rfl (by decide)
    (W := W'.reverse ++ w0 :: cX :: A) (g := cH) (R := []) (buf := buf)
    (by decide) hW2c
    (hδ1 := by intro y hy; rw [d_const 19 y rfl (by decide)]; simp only [constD, if_neg hy])
    (hwr1 := by intro y _; rw [wr_const 19 y rfl (by decide)]; simp only [constW])
    (hδc := by rw [d_const 19 cC rfl (by decide)]; simp only [constD]; simp)
    (hwrc := by rw [wr_const 19 cC rfl (by decide)]; simp only [constW])]
  rw [hrev]
  simp only [List.cons_append, List.append_assoc]

/-- 同 `copy_sweep`，但右端带**显式空白** `[c0]`（复制段第 0 轮用）。 -/
theorem copy_sweep_c0 {d : ℕ} (O : List Bool → Bool)
    (A : List Γ₅) (hA0 : ∀ y ∈ A, y ≠ c0) (hAc : ∀ y ∈ A, y ≠ cC)
    (W : List Γ₅) (hW0 : ∀ y ∈ W, y ≠ c0) (hWc : ∀ y ∈ W, y ≠ cC) (hw : W ≠ [])
    (buf : List Bool) :
    (odoTM d).orun O (A.length + 2 * W.length + 5)
      ⟨⟨oQ17 d, A ++ [cC], c1, W ++ [c0]⟩, buf⟩
      = ⟨⟨oQ13 d, [], cC, A.reverse ++ cX :: W ++ [cH]⟩, buf⟩ := by
  obtain ⟨w0, W', rfl⟩ : ∃ w0 W', W = w0 :: W' := by
    cases W with
    | nil => exact absurd rfl hw
    | cons w0 W' => exact ⟨w0, W', rfl⟩
  have hw0 : w0 ≠ c0 := hW0 w0 (List.mem_cons_self ..)
  have hW' : ∀ y ∈ W', y ≠ c0 := fun y hy => hW0 y (List.mem_cons_of_mem w0 hy)
  have hW2c : ∀ y ∈ W'.reverse ++ w0 :: cX :: A, y ≠ cC := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hWc y (List.mem_cons_of_mem w0 (by simpa using h))
    · rcases List.mem_cons.mp h with h1 | h2
      · rw [h1]; exact hWc w0 (List.mem_cons_self ..)
      · rcases List.mem_cons.mp h2 with h3 | h4
        · rw [h3]; decide
        · exact hAc y h4
  have hshape : W'.reverse ++ w0 :: cX :: (A ++ [cC])
      = (W'.reverse ++ w0 :: cX :: A) ++ [cC] := by
    simp only [List.cons_append, List.append_assoc]
  have hrev : (W'.reverse ++ w0 :: cX :: A).reverse = A.reverse ++ cX :: w0 :: W' := by
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.reverse_nil,
      List.nil_append, List.singleton_append, List.cons_append, List.append_assoc]
  rw [show (A.length + 2 * (w0 :: W').length + 5)
        = 1 + ((W'.length + 2) + ((W'.reverse ++ w0 :: cX :: A).length + 2)) by
      simp only [List.length_cons, List.length_append, List.length_reverse]; ring,
    OTM.orun_add, orun_one]
  simp only [List.cons_append]
  rw [s_oQ17_c1 O (A ++ [cC]) w0 (W' ++ [c0]) buf]
  rw [show (W'.length + 2 + ((W'.reverse ++ w0 :: cX :: A).length + 2))
        = (W'.length + 2) + ((W'.reverse ++ w0 :: cX :: A).length + 2) from rfl, OTM.orun_add]
  rw [walkR_stop_c0 (d := d) O (q := oQ18 d) (q' := oQ19 d) (n := 18) rfl (by decide)
    (g' := cH)
    (hδ1 := by intro y hy; rw [d_const 18 y rfl (by decide)]; simp only [constD, if_neg hy])
    (hwr1 := by intro y _; rw [wr_const 18 y rfl (by decide)]; simp only [constW])
    (hδ0 := by rw [d_const 18 c0 rfl (by decide)]; simp only [constD]; simp)
    (hwr0 := by rw [wr_const 18 c0 rfl (by decide)]; simp only [constW])
    (l := cX :: (A ++ [cC])) (g := w0) (W := W') (buf := buf) hw0 hW']
  simp only [List.cons_append, List.append_assoc]
  rw [hshape]
  rw [walkL_cC (d := d) O (q := oQ19 d) (q' := oQ13 d) (n := 19) rfl (by decide)
    (W := W'.reverse ++ w0 :: cX :: A) (g := cH) (R := []) (buf := buf)
    (by decide) hW2c
    (hδ1 := by intro y hy; rw [d_const 19 y rfl (by decide)]; simp only [constD, if_neg hy])
    (hwr1 := by intro y _; rw [wr_const 19 y rfl (by decide)]; simp only [constW])
    (hδc := by rw [d_const 19 cC rfl (by decide)]; simp only [constD]; simp)
    (hwrc := by rw [wr_const 19 cC rfl (by decide)]; simp only [constW])]
  rw [hrev]
  simp only [List.cons_append, List.append_assoc]

/-- `replicate k cX ++ cX :: L = cX :: (replicate k cX ++ L)`（列表归纳）。 -/
theorem rep_cons_cX : ∀ (k : ℕ) (L : List Γ₅), List.replicate k cX ++ cX :: L
    = cX :: (List.replicate k cX ++ L) := by
  intro k
  induction k with
  | zero => intro L; rfl
  | succ k ih =>
      intro L
      rw [List.replicate_succ]
      exact congrArg (fun t => cX :: t) (ih L)

/-- 复制段一轮收尾：`oQ10` 从块1第1格（已是 `cX`）右扫过 `k` 个 `cX` 撞 `cH`，再退一格进 `oQ16`。
`k+2` 步。 -/
theorem copy_scan {d : ℕ} (O : List Bool → Bool) :
    ∀ (k : ℕ) (L U : List Γ₅) (buf : List Bool),
      (odoTM d).orun O (k + 2)
        ⟨⟨oQ10 d, L, cX, List.replicate k cX ++ cH :: U⟩, buf⟩
        = ⟨⟨oQ16 d, List.replicate k cX ++ L, cX, cH :: U⟩, buf⟩ := by
  intro k
  induction k with
  | zero =>
      intro L U buf
      rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add, orun_one, orun_one]
      simp only [List.replicate_zero, List.nil_append]
      rw [s_C1_X O L cH U buf]
      rw [s_C1_h O L cX U buf]
  | succ k ih =>
      intro L U buf
      rw [show (k + 1 + 2 : ℕ) = 1 + (k + 2) by omega, OTM.orun_add, orun_one]
      simp only [List.replicate_succ, List.cons_append]
      rw [s_C1_X O L cX (List.replicate k cX ++ cH :: U) buf]
      rw [ih (cX :: L) U buf]
      rw [rep_cons_cX]

/-! ### 18.6 P5 逐格复制（`oQ10` 标记一格并回到块1第1格）

一格复制 = 消费（把本格标成 `cX`，`j+1` 步）→ 右扫到空白写 `c1`（`walkR_stop`）
→ 左扫回 `cC`（`walkL_cC`）→ 过预算段回到块1首格（`run_oQ13_oQ15`）。 -/

/-- `oQ10` 从块1第1格（已 `cX`）右移 `k` 个 `cX`，再吃掉一格 `c1`（写 `cX`）转 `oQ11`：`k+2` 步。
`k = j-1` 即第 `j` 格（`j ≥ 1`）。 -/
theorem copy_consumeX {d : ℕ} (O : List Bool → Bool) :
    ∀ (k : ℕ) (L : List Γ₅) (b : Γ₅) (R : List Γ₅) (buf : List Bool),
      (odoTM d).orun O (k + 2)
        ⟨⟨oQ10 d, L, cX, List.replicate k cX ++ c1 :: b :: R⟩, buf⟩ =
        ⟨⟨oQ11 d, List.replicate (k + 2) cX ++ L, b, R⟩, buf⟩ := by
  intro k
  induction k with
  | zero =>
      intro L b R buf
      rw [show (0 + 2 : ℕ) = 1 + 1 by norm_num, OTM.orun_add, orun_one, orun_one]
      simp only [List.replicate_zero, List.nil_append]
      rw [s_C1_X O L c1 (b :: R) buf]
      rw [s_C1_1 O (cX :: L) b R buf]
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
  | succ k ih =>
      intro L b R buf
      rw [show (k + 1 + 2 : ℕ) = 1 + (k + 2) by omega, OTM.orun_add, orun_one]
      simp only [List.replicate_succ, List.cons_append]
      rw [s_C1_X O L cX (List.replicate k cX ++ c1 :: b :: R) buf]
      rw [ih (cX :: L) b R buf]
      rw [replicate_append_self_cons (k + 2) cX L]
      rw [show k + 2 + 1 = 1 + (k + 2) by omega]

/-- `replicate (j+1) c1 = replicate j c1 ++ [c1]`（尾接形式）。 -/
theorem rep_c1_succ_append (j : ℕ) :
    List.replicate (j + 1) c1 = List.replicate j c1 ++ [c1] := by
  induction j with
  | zero => rfl
  | succ j ih =>
      conv_lhs => rw [List.replicate_succ, ih]
      conv_rhs => rw [List.replicate_succ, List.cons_append]

/-- P5 复制第 `j` 格（`j ≥ 1`）：把块1第 `j` 格 `c1` 标成 `cX`、带尾追加一个 `c1`，回到块1首格。
`2|budget| + 2|U| + 2n + 2j + 8` 步。 -/
theorem copy_cell {d : ℕ} (O : List Bool → Bool) (budget U : List Γ₅) (n j : ℕ)
    (b : Γ₅) (R : List Γ₅) (buf : List Bool)
    (hbudC : ∀ y ∈ budget, y ≠ cC) (hbudH : ∀ y ∈ budget, y ≠ cH)
    (hBR0 : ∀ y ∈ (b :: R), y ≠ c0) (hBRC : ∀ y ∈ (b :: R), y ≠ cC)
    (hsplit : b :: R = List.replicate (n - j - 1) c1 ++ U ++ [cH] ++ List.replicate j c1)
    (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    (odoTM d).orun O (2 * budget.length + 2 * U.length + 2 * n + 2 * j + 8)
      ⟨⟨oQ10 d, cH :: (budget.reverse ++ [cC]), cX,
          List.replicate (j - 1) cX ++ List.replicate (n - j) c1 ++ U ++ [cH]
            ++ List.replicate j c1⟩, buf⟩
      = ⟨⟨oQ10 d, cH :: (budget.reverse ++ [cC]), cX,
          List.replicate j cX ++ List.replicate (n - j - 1) c1 ++ U ++ [cH]
            ++ List.replicate (j + 1) c1⟩, buf⟩ := by
  have hb0 : b ≠ c0 := hBR0 b (List.mem_cons_self ..)
  have hbC : b ≠ cC := hBRC b (List.mem_cons_self ..)
  have hR0 : ∀ y ∈ R, y ≠ c0 := fun y hy => hBR0 y (List.mem_cons_of_mem b hy)
  have hRC : ∀ y ∈ R, y ≠ cC := fun y hy => hBRC y (List.mem_cons_of_mem b hy)
  have hRlen : R.length = U.length + n - 1 := by
    have hl := congrArg List.length hsplit
    simp only [List.length_cons, List.length_append, List.length_replicate,
      List.length_nil] at hl
    omega
  have h1 : List.replicate (n - j) c1 = c1 :: List.replicate (n - j - 1) c1 := by
    conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega, List.replicate_succ]
  have hin : List.replicate (j - 1) cX ++ List.replicate (n - j) c1 ++ U ++ [cH]
        ++ List.replicate j c1 = List.replicate (j - 1) cX ++ c1 :: b :: R := by
    rw [h1]
    simp only [List.cons_append, List.append_assoc]
    rw [hsplit]
    simp only [List.append_assoc, List.nil_append, List.singleton_append, List.cons_append]
  have hcost : 2 * budget.length + 2 * U.length + 2 * n + 2 * j + 8
      = (j + 1) + ((R.length + 2)
          + ((R.length + budget.length + j + 5) + (budget.length + 2))) := by
    rw [hRlen]; omega
  rw [hin, hcost, OTM.orun_add]
  rw [show j + 1 = j - 1 + 2 by omega]
  rw [copy_consumeX (d := d) O (j - 1) (cH :: (budget.reverse ++ [cC])) b R buf]
  rw [show j - 1 + 2 = j + 1 by omega]
  rw [OTM.orun_add]
  rw [walkR_stop (d := d) O (q := oQ11 d) (q' := oQ12 d) (n := 11) rfl (by decide)
    (g' := c1)
    (hδ1 := by intro y hy; rw [d_const 11 y rfl (by decide)]; simp only [constD, if_neg hy])
    (hwr1 := by intro y _; rw [wr_const 11 y rfl (by decide)]; simp only [constW])
    (hδ0 := by rw [d_const 11 c0 rfl (by decide)]; simp only [constD]; simp)
    (hwr0 := by rw [wr_const 11 c0 rfl (by decide)]; simp only [constW])
    (l := List.replicate (j + 1) cX ++ (cH :: (budget.reverse ++ [cC]))) (g := b) (W := R) (buf := buf)
    hb0 hR0]
  set W : List Γ₅ := R.reverse ++ b :: (List.replicate (j + 1) cX ++ (cH :: budget.reverse)) with hWdef
  have hWeq : R.reverse ++ b :: (List.replicate (j + 1) cX ++ (cH :: (budget.reverse ++ [cC])))
      = W ++ [cC] := by
    rw [hWdef]
    simp only [List.cons_append, List.append_assoc, List.singleton_append]
  have hWlen : W.length = R.length + budget.length + j + 3 := by
    rw [hWdef]
    simp only [List.length_append, List.length_cons, List.length_reverse,
      List.length_replicate, List.length_singleton]
    omega
  have hWne : ∀ y ∈ W, y ≠ cC := by
    intro y hy
    rw [hWdef] at hy
    rcases List.mem_append.mp hy with h | h
    · exact hRC y (by simpa using h)
    · rcases List.mem_cons.mp h with h1 | h2
      · rw [h1]; exact hbC
      · rcases List.mem_append.mp h2 with h3 | h3
        · have hy3 : y = cX := (List.mem_replicate.mp h3).2
          rw [hy3]; decide
        · rcases List.mem_cons.mp h3 with h4 | h4
          · rw [h4]; decide
          · exact hbudC y (by simpa using h4)
  rw [hWeq]
  rw [show ((R.length + budget.length + j + 5) + (budget.length + 2))
        = (W.length + 2) + (budget.length + 2) by rw [hWlen], OTM.orun_add]
  rw [walkL_cC (d := d) O (q := oQ12 d) (q' := oQ13 d) (n := 12) rfl (by decide)
    (W := W) (g := c1) (R := []) (buf := buf) (by decide) hWne
    (hδ1 := by intro y hy; rw [d_const 12 y rfl (by decide)]; simp only [constD, if_neg hy])
    (hwr1 := by intro y _; rw [wr_const 12 y rfl (by decide)]; simp only [constW])
    (hδc := by rw [d_const 12 cC rfl (by decide)]; simp only [constD]; simp)
    (hwrc := by rw [wr_const 12 cC rfl (by decide)]; simp only [constW])]
  have hWrev : W.reverse = budget ++ cH :: (List.replicate (j + 1) cX ++ b :: R) := by
    rw [hWdef]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
      List.reverse_replicate, List.singleton_append, List.cons_append, List.append_assoc,
      List.nil_append]
  have hright3 : W.reverse ++ c1 :: []
      = budget ++ cH :: cX :: (List.replicate j cX ++ b :: R ++ [c1]) := by
    rw [hWrev]
    simp only [List.replicate_succ, List.cons_append, List.append_assoc,
      List.singleton_append, List.nil_append]
  rw [hright3]
  rw [run_oQ13_oQ15 (d := d) O budget cX (List.replicate j cX ++ b :: R ++ [c1]) buf hbudH]
  have htarget : List.replicate j cX ++ b :: R ++ [c1]
      = List.replicate j cX ++ List.replicate (n - j - 1) c1 ++ U ++ [cH]
          ++ List.replicate (j + 1) c1 := by
    rw [hsplit]
    simp only [List.append_assoc]
    rw [show List.replicate j c1 ++ [c1] = List.replicate (j + 1) c1 from
      (rep_c1_succ_append j).symm]
  rw [htarget]

/-! ### 18.7 P5 逐格复制的第 0 格与归纳 -/

/-- P5 复制第 `0` 格（入口头 = `c1`）：标记块1首格为 `cX`，带尾追加一个 `c1`，回到块1首格。
`2|budget| + 2|U| + 2n + 8` 步。 -/
theorem copy_cell0 {d : ℕ} (O : List Bool → Bool) (budget U : List Γ₅) (n : ℕ) (buf : List Bool)
    (hbudC : ∀ y ∈ budget, y ≠ cC) (hbudH : ∀ y ∈ budget, y ≠ cH)
    (hU0 : ∀ y ∈ U, y ≠ c0) (hUc : ∀ y ∈ U, y ≠ cC)
    (hn : 2 ≤ n) :
    (odoTM d).orun O (2 * budget.length + 2 * U.length + 2 * n + 8)
      ⟨⟨oQ10 d, cH :: (budget.reverse ++ [cC]), c1,
          List.replicate (n - 1) c1 ++ U ++ [cH]⟩, buf⟩
      = ⟨⟨oQ10 d, cH :: (budget.reverse ++ [cC]), cX,
          (List.replicate (n - 1) c1 ++ U ++ [cH]) ++ [c1]⟩, buf⟩ := by
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  set R : List Γ₅ := List.replicate (n - 2) c1 ++ U ++ [cH] with hRdef
  have hR0 : ∀ y ∈ R, y ≠ c0 := by
    intro y hy
    rw [hRdef] at hy
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_append.mp h with h2 | h2
      · have hy1 : y = c1 := (List.mem_replicate.mp h2).2
        rw [hy1]; decide
      · exact hU0 y h2
    · have hy1 : y = cH := List.mem_singleton.mp h
      rw [hy1]; decide
  have hRc : ∀ y ∈ R, y ≠ cC := by
    intro y hy
    rw [hRdef] at hy
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_append.mp h with h2 | h2
      · have hy1 : y = c1 := (List.mem_replicate.mp h2).2
        rw [hy1]; decide
      · exact hUc y h2
    · have hy1 : y = cH := List.mem_singleton.mp h
      rw [hy1]; decide
  have hRlen : R.length = U.length + n - 1 := by
    rw [hRdef]
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hsplit : List.replicate (n - 1) c1 ++ U ++ [cH] = c1 :: R := by
    rw [hRdef, hn1, List.replicate_succ]
    simp only [List.cons_append, List.append_assoc]
  set W : List Γ₅ := R.reverse ++ c1 :: (cX :: (cH :: budget.reverse)) with hWdef
  have hWlen : W.length = R.length + budget.length + 3 := by
    rw [hWdef]
    simp only [List.length_append, List.length_cons, List.length_reverse]
    omega
  have hWne : ∀ y ∈ W, y ≠ cC := by
    intro y hy
    rw [hWdef] at hy
    rcases List.mem_append.mp hy with h | h
    · exact hRc y (by simpa using h)
    · rcases List.mem_cons.mp h with h1 | h2
      · rw [h1]; decide
      · rcases List.mem_cons.mp h2 with h3 | h3
        · rw [h3]; decide
        · rcases List.mem_cons.mp h3 with h4 | h4
          · rw [h4]; decide
          · exact hbudC y (by simpa using h4)
  have hcost : 2 * budget.length + 2 * U.length + 2 * n + 8
      = 1 + ((R.length + 2) + ((W.length + 2) + (budget.length + 2))) := by
    rw [hWlen, hRlen]; omega
  rw [hsplit, hcost, OTM.orun_add, orun_one]
  rw [s_C1_1 O (cH :: (budget.reverse ++ [cC])) c1 R buf]
  rw [OTM.orun_add]
  rw [walkR_stop (d := d) O (q := oQ11 d) (q' := oQ12 d) (n := 11) rfl (by decide)
    (g' := c1)
    (hδ1 := by intro y hy; rw [d_const 11 y rfl (by decide)]; simp only [constD, if_neg hy])
    (hwr1 := by intro y _; rw [wr_const 11 y rfl (by decide)]; simp only [constW])
    (hδ0 := by rw [d_const 11 c0 rfl (by decide)]; simp only [constD]; simp)
    (hwr0 := by rw [wr_const 11 c0 rfl (by decide)]; simp only [constW])
    (l := cX :: (cH :: (budget.reverse ++ [cC]))) (g := c1) (W := R) (buf := buf)
    (by decide) hR0]
  rw [show (R.reverse ++ c1 :: (cX :: (cH :: (budget.reverse ++ [cC]))))
        = W ++ [cC] from by
    rw [hWdef]
    simp only [List.cons_append, List.append_assoc, List.singleton_append]]
  rw [OTM.orun_add]
  rw [walkL_cC (d := d) O (q := oQ12 d) (q' := oQ13 d) (n := 12) rfl (by decide)
    (W := W) (g := c1) (R := []) (buf := buf) (by decide) hWne
    (hδ1 := by intro y hy; rw [d_const 12 y rfl (by decide)]; simp only [constD, if_neg hy])
    (hwr1 := by intro y _; rw [wr_const 12 y rfl (by decide)]; simp only [constW])
    (hδc := by rw [d_const 12 cC rfl (by decide)]; simp only [constD]; simp)
    (hwrc := by rw [wr_const 12 cC rfl (by decide)]; simp only [constW])]
  have hWrev : W.reverse = budget ++ cH :: (cX :: (c1 :: R)) := by
    rw [hWdef]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
      List.reverse_replicate, List.singleton_append, List.cons_append, List.append_assoc,
      List.nil_append]
  have hright3 : W.reverse ++ c1 :: []
      = budget ++ cH :: cX :: ((c1 :: R) ++ [c1]) := by
    rw [hWrev]
    simp only [List.singleton_append, List.cons_append, List.append_assoc]
  rw [hright3]
  rw [run_oQ13_oQ15 (d := d) O budget cX ((c1 :: R) ++ [c1]) buf hbudH]

/-- P5 复制第 `1..t` 格累计（`t ≤ n-2`）：`t(2|budget|+2|U|+2n+8) + t(t+1)` 步。 -/
theorem copy_cells {d : ℕ} (O : List Bool → Bool) (budget U : List Γ₅) (n : ℕ) (buf : List Bool)
    (hbudC : ∀ y ∈ budget, y ≠ cC) (hbudH : ∀ y ∈ budget, y ≠ cH)
    (hU0 : ∀ y ∈ U, y ≠ c0) (hUc : ∀ y ∈ U, y ≠ cC) :
    ∀ t : ℕ, t ≤ n - 2 →
      (odoTM d).orun O (t * (2 * budget.length + 2 * U.length + 2 * n + 8) + t * (t + 1))
        ⟨⟨oQ10 d, cH :: (budget.reverse ++ [cC]), cX,
            List.replicate 0 cX ++ List.replicate (n - 1) c1 ++ U ++ [cH]
              ++ List.replicate 1 c1⟩, buf⟩
        = ⟨⟨oQ10 d, cH :: (budget.reverse ++ [cC]), cX,
            List.replicate t cX ++ List.replicate (n - 1 - t) c1 ++ U ++ [cH]
              ++ List.replicate (t + 1) c1⟩, buf⟩ := by
  intro t
  induction t with
  | zero =>
      intro _
      have h0 : (0:ℕ) * (2 * budget.length + 2 * U.length + 2 * n + 8) + 0 * (0 + 1) = 0 := by ring
      rw [h0]
      rfl
  | succ t ih =>
      intro ht
      have ht' : t ≤ n - 2 := by omega
      have hA : 2 * budget.length + 2 * U.length + 2 * n + 8 + (2 * t + 2)
          = 2 * budget.length + 2 * U.length + 2 * n + 2 * (t + 1) + 8 := by ring
      rw [show (t + 1) * (2 * budget.length + 2 * U.length + 2 * n + 8) + (t + 1) * (t + 1 + 1)
            = (t * (2 * budget.length + 2 * U.length + 2 * n + 8) + t * (t + 1))
              + (2 * budget.length + 2 * U.length + 2 * n + 8 + (2 * t + 2)) from by ring]
      rw [OTM.orun_add, ih ht', hA]
      rw [show List.replicate t cX = List.replicate (t + 1 - 1) cX from by
        rw [show t + 1 - 1 = t by omega]]
      rw [show List.replicate (n - 1 - t) c1 = List.replicate (n - (t + 1)) c1 from by
        rw [show n - 1 - t = n - (t + 1) by omega]]
      rw [show List.replicate (n - 1 - (t + 1)) c1 = List.replicate (n - (t + 1) - 1) c1 from by
        rw [show n - 1 - (t + 1) = n - (t + 1) - 1 by omega]]
      rw [copy_cell (d := d) O budget U n (t + 1) c1
        (List.replicate (n - (t + 1) - 1 - 1) c1 ++ U ++ [cH] ++ List.replicate (t + 1) c1) buf
        hbudC hbudH ?_ ?_ ?_ (by omega) (by omega)]
      · intro y hy
        rcases List.mem_cons.mp hy with h1 | h1
        · rw [h1]; decide
        · rcases List.mem_append.mp h1 with h2 | h2
          · rcases List.mem_append.mp h2 with h3 | h3
            · rcases List.mem_append.mp h3 with h5 | h5
              · have hy1 : y = c1 := (List.mem_replicate.mp h5).2
                rw [hy1]; decide
              · exact hU0 y h5
            · have hy1 : y = cH := List.mem_singleton.mp h3
              rw [hy1]; decide
          · have hy1 : y = c1 := (List.mem_replicate.mp h2).2
            rw [hy1]; decide
      · intro y hy
        rcases List.mem_cons.mp hy with h1 | h1
        · rw [h1]; decide
        · rcases List.mem_append.mp h1 with h2 | h2
          · rcases List.mem_append.mp h2 with h3 | h3
            · rcases List.mem_append.mp h3 with h5 | h5
              · have hy1 : y = c1 := (List.mem_replicate.mp h5).2
                rw [hy1]; decide
              · exact hUc y h5
            · have hy1 : y = cH := List.mem_singleton.mp h3
              rw [hy1]; decide
          · have hy1 : y = c1 := (List.mem_replicate.mp h2).2
            rw [hy1]; decide
      · obtain ⟨m, hm⟩ : ∃ m, n - (t + 1) - 1 = m + 1 := ⟨n - (t + 1) - 1 - 1, by omega⟩
        rw [hm]
        rw [show m + 1 - 1 = m by omega]
        rw [show List.replicate (m + 1) c1 = c1 :: List.replicate m c1 from
          List.replicate_succ (a := c1) (n := m)]
        rw [List.cons_append]
        rfl

/-- P5 复制的最后一格（`j = n-1`，`U` 为空或以 `cH` 打头）。 -/
theorem copy_last {d : ℕ} (O : List Bool → Bool) (budget U : List Γ₅) (n : ℕ) (buf : List Bool)
    (hbudC : ∀ y ∈ budget, y ≠ cC) (hbudH : ∀ y ∈ budget, y ≠ cH)
    (hU0 : ∀ y ∈ U, y ≠ c0) (hUc : ∀ y ∈ U, y ≠ cC)
    (hU : U = [] ∨ ∃ U', U = cH :: U')
    (hn : 2 ≤ n) :
    (odoTM d).orun O (2 * budget.length + 2 * U.length + 2 * n + 2 * (n - 1) + 8)
      ⟨⟨oQ10 d, cH :: (budget.reverse ++ [cC]), cX,
          List.replicate (n - 1 - 1) cX ++ List.replicate (n - (n - 1)) c1 ++ U ++ [cH]
            ++ List.replicate (n - 1) c1⟩, buf⟩
      = ⟨⟨oQ10 d, cH :: (budget.reverse ++ [cC]), cX,
          List.replicate (n - 1) cX ++ List.replicate (n - (n - 1) - 1) c1 ++ U ++ [cH]
            ++ List.replicate (n - 1 + 1) c1⟩, buf⟩ := by
  have hz : n - (n - 1) - 1 = 0 := by omega
  rcases hU with h1 | ⟨U', h2⟩
  · subst h1
    refine copy_cell (d := d) O budget [] n (n - 1) cH (List.replicate (n - 1) c1) buf
      hbudC hbudH ?_ ?_ ?_ (by omega) (by omega)
    · intro y hy
      rcases List.mem_cons.mp hy with h1 | h1
      · rw [h1]; decide
      · have hy1 : y = c1 := (List.mem_replicate.mp h1).2
        rw [hy1]; decide
    · intro y hy
      rcases List.mem_cons.mp hy with h1 | h1
      · rw [h1]; decide
      · have hy1 : y = c1 := (List.mem_replicate.mp h1).2
        rw [hy1]; decide
    · rw [hz]
      simp only [List.replicate_zero, List.nil_append, List.singleton_append]
  · subst h2
    refine copy_cell (d := d) O budget (cH :: U') n (n - 1) cH
      (U' ++ [cH] ++ List.replicate (n - 1) c1) buf hbudC hbudH ?_ ?_ ?_ (by omega) (by omega)
    · intro y hy
      rcases List.mem_cons.mp hy with h1 | h1
      · rw [h1]; decide
      · rcases List.mem_append.mp h1 with h2 | h2
        · rcases List.mem_append.mp h2 with h3 | h3
          · exact hU0 y (List.mem_cons_of_mem cH h3)
          · have hy1 : y = cH := List.mem_singleton.mp h3
            rw [hy1]; decide
        · have hy1 : y = c1 := (List.mem_replicate.mp h2).2
          rw [hy1]; decide
    · intro y hy
      rcases List.mem_cons.mp hy with h1 | h1
      · rw [h1]; decide
      · rcases List.mem_append.mp h1 with h2 | h2
        · rcases List.mem_append.mp h2 with h3 | h3
          · exact hUc y (List.mem_cons_of_mem cH h3)
          · have hy1 : y = cH := List.mem_singleton.mp h3
            rw [hy1]; decide
        · have hy1 : y = c1 := (List.mem_replicate.mp h2).2
          rw [hy1]; decide
    · rw [hz]
      simp only [List.replicate_zero, List.nil_append, List.cons_append, List.append_assoc]

/-! ### 18.8 复制段：块串工具与单轮成本 -/

/-- `copyB n k ++ cH · 1^n = cH · (1^n ++ copyB n k)`（块串平移）。 -/
theorem copyB_shift (n : ℕ) : ∀ k : ℕ,
    copyB n k ++ cH :: List.replicate n c1 = cH :: (List.replicate n c1 ++ copyB n k)
  | 0 => by simp [copyB]
  | k + 1 => by
      rw [copyB_succ]
      simp only [List.cons_append, List.append_assoc]
      rw [copyB_shift n k]
      simp only [odoAll, List.cons_append, List.append_assoc]

/-- `copyB` 的字母只有 `c1` 和 `cH`。 -/
theorem mem_copyB {n k : ℕ} {y : Γ₅} (hy : y ∈ copyB n k) : y = c1 ∨ y = cH := by
  induction k with
  | zero => rw [copyB] at hy; exact absurd hy (by simp)
  | succ j ih =>
      rw [copyB_succ] at hy
      rcases List.mem_cons.mp hy with h | h
      · exact Or.inr h
      · rcases List.mem_append.mp h with h2 | h2
        · exact Or.inl ((List.mem_replicate.mp h2).2)
        · exact ih h2

/-- `replicate k a = a :: replicate (k-1) a`（`k ≥ 1`）。 -/
theorem rep_cons_last {α : Type} (k : ℕ) (a : α) (hk : 1 ≤ k) :
    List.replicate k a = a :: List.replicate (k - 1) a := by
  conv_lhs => rw [show k = (k - 1) + 1 by omega, List.replicate_succ]

/-- 复制段「单格带子成本项」`2|budget| + 2|U| + 2n + 8` 的数值形式。 -/
def copyCellA (d n i : ℕ) : ℕ := 2 * (d - 1) + 2 * (i * (n + 1)) + 2 * n + 8

/-- 复制段第 `i` 轮（`1 ≤ i ≤ d-2`，不含 bridge）的数值成本。 -/
def copyCoreCost (d n i : ℕ) : ℕ :=
  (d - 1 - i) + 2 * (i + n + i * (n + 1)) + 5
    + (d + 1)
    + (n * copyCellA d n i + n * (n - 1))
    + ((n + 1) + (n + 1))

/-! ### 18.9 复制段收尾：`oQ17` 左行桥接、出口、单轮、总装 -/

/-- `replicate (k+1) a = replicate k a ++ [a]`。 -/
theorem rep_succ_append_gen {α : Type} (k : ℕ) (a : α) :
    List.replicate (k + 1) a = List.replicate k a ++ [a] := by
  rw [List.replicate_add]
  rfl

/-- `oQ17` 在 `cX` 上连续左行 `j` 格（左侧全是 `cX`）：`j` 步。 -/
theorem oQ17_walkL_cX {d : ℕ} (O : List Bool → Bool) :
    ∀ (j : ℕ) (M R : List Γ₅) (buf : List Bool),
      (odoTM d).orun O j
        ⟨⟨oQ17 d, List.replicate j cX ++ M, cX, R⟩, buf⟩
        = ⟨⟨oQ17 d, M, cX, List.replicate j cX ++ R⟩, buf⟩ := by
  intro j
  induction j with
  | zero =>
      intro M R buf
      rfl
  | succ j ih =>
      intro M R buf
      conv_lhs => rw [List.replicate_succ, List.cons_append]
      conv_lhs => rw [show j + 1 = 1 + j by omega]
      rw [OTM.orun_add, orun_one]
      rw [s_oQ17_cX O cX (List.replicate j cX ++ M) R buf]
      rw [ih M (cX :: R) buf]
      rw [rep_cons_append]

/-- 复制段入口（`1 ≤ i ≤ d-2`）：`oQ17` 在块 1 首格，块 2..`i` 已复制。 -/
def copyEnt (d n i : ℕ) (buf : List Bool) : OCfg (Fin (2 * d + 31)) Γ₅ :=
  ⟨⟨oQ17 d, List.replicate (d - 2 - i) c1 ++ [cX, cC], c1,
     List.replicate (i - 1) cX ++ cH :: (odoAll n ++ copyB n i)⟩, buf⟩

/-- 复制段一轮收尾态（`1 ≤ i ≤ d-2`）：头部在 `cX` 上、右侧是多出的复制块。 -/
def copyP7 (d n i : ℕ) (buf : List Bool) : OCfg (Fin (2 * d + 31)) Γ₅ :=
  ⟨⟨oQ17 d, List.replicate (i - 1) cX ++ List.replicate (d - 2 - i) c1 ++ [cX, cC], cX,
     cH :: (odoAll n ++ copyB n (i + 1))⟩, buf⟩

/-- 复制段桥接（`1 ≤ i ≤ d-3`）：从 `copyP7 i` 左行 `i` 步到 `copyEnt (i+1)`。 -/
theorem copy_bridge {d n i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ d - 3)
    (O : List Bool → Bool) (buf : List Bool) :
    (odoTM d).orun O i (copyP7 d n i buf) = copyEnt d n (i + 1) buf := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj3 : j ≤ d - 4 := by omega
  have hj2 : 1 ≤ d - 2 - (j + 1) := by omega
  have hrep : List.replicate (j + 1 - 1) cX = List.replicate j cX := by
    rw [show j + 1 - 1 = j by omega]
  simp only [copyP7, hrep, List.append_assoc]
  rw [OTM.orun_add]
  rw [oQ17_walkL_cX (d := d) O j (List.replicate (d - 2 - (j + 1)) c1 ++ [cX, cC])
    (cH :: (odoAll n ++ copyB n (j + 1 + 1))) buf]
  rw [orun_one]
  have hstep : (List.replicate (d - 2 - (j + 1)) c1 ++ [cX, cC])
      = c1 :: (List.replicate (d - 2 - (j + 1) - 1) c1 ++ [cX, cC]) := by
    rw [rep_cons_last (d - 2 - (j + 1)) c1 (by omega), List.cons_append]
  rw [hstep, s_oQ17_cX O c1 (List.replicate (d - 2 - (j + 1) - 1) c1 ++ [cX, cC])
    (List.replicate j cX ++ cH :: (odoAll n ++ copyB n (j + 1 + 1))) buf]
  rw [copyEnt]
  rw [show List.replicate (d - 2 - (j + 1) - 1) c1 = List.replicate (d - 2 - (j + 1 + 1)) c1 from by
    rw [show d - 2 - (j + 1) - 1 = d - 2 - (j + 1 + 1) by omega]]
  rw [show cX :: (List.replicate j cX ++ (cH :: (odoAll n ++ copyB n (j + 1 + 1))))
        = List.replicate (j + 1) cX ++ cH :: (odoAll n ++ copyB n (j + 1 + 1)) from by
    rw [List.replicate_succ, List.cons_append]]
  rw [show j + 1 + 1 - 1 = j + 1 by omega]

/-- 复制段出口：`oQ17` 左扫过 `(cX)^{d-2}` 到 `cC`，再右行到块 1 首格进 `oQ20`。`2d+1` 步。 -/
theorem copy_exit {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (O : List Bool → Bool) (buf : List Bool) :
    (odoTM d).orun O (2 * d + 1)
      ⟨⟨oQ17 d, List.replicate (d - 2) cX ++ [cC], cX,
          cH :: (odoAll n ++ copyB n (d - 1))⟩, buf⟩
      = ⟨⟨oQ20 d, tickL d n 0, c1,
          List.replicate (n - 1) c1 ++ copyB n (d - 1)⟩, buf⟩ := by
  have hWX : ∀ y ∈ List.replicate (d - 2) cX, y = cX :=
    fun y hy => (List.mem_replicate.mp hy).2
  have hWnH : ∀ y ∈ List.replicate (d - 2) cX, y ≠ cH :=
    fun y hy => by rw [hWX y hy]; decide
  -- 三段成本：`(d-2)+2`, `1`, `(d-2)+2`
  rw [show 2 * d + 1 = (List.replicate (d - 2) cX).length + 2
        + (1 + ((List.replicate (d - 2) cX).length + 2)) by
      rw [List.length_replicate]; omega]
  rw [OTM.orun_add]
  rw [run_oQ17_cXwalk (d := d) O (List.replicate (d - 2) cX)
    (cH :: (odoAll n ++ copyB n (d - 1))) buf hWX]
  rw [OTM.orun_add, orun_one]
  -- 第一阶段出口：右带 `(cX)^{d-1} ++ cH :: ...`
  have hsplit1 : (List.replicate (d - 2) cX).reverse ++ cX :: (cH :: (odoAll n ++ copyB n (d - 1)))
      = List.replicate (d - 1) cX ++ cH :: (odoAll n ++ copyB n (d - 1)) := by
    rw [List.reverse_replicate, show d - 1 = (d - 2) + 1 by omega, rep_succ_append_gen]
    simp only [List.append_assoc, List.singleton_append]
  rw [hsplit1]
  -- s_C4b：`oQ14` 吃掉 `cC`，右移一格进 `oQ24`
  have hsplit2 : List.replicate (d - 1) cX ++ cH :: (odoAll n ++ copyB n (d - 1))
      = cX :: (List.replicate (d - 1 - 1) cX ++ cH :: (odoAll n ++ copyB n (d - 1))) := by
    rw [rep_cons_last (d - 1) cX (by omega), List.cons_append]
  rw [hsplit2]
  rw [s_C4b O [] cC cX (List.replicate (d - 1 - 1) cX ++ cH :: (odoAll n ++ copyB n (d - 1))) buf
    (by decide)]
  -- walkR_cH `oQ24 → oQ20`
  have hd2 : d - 1 - 1 = d - 2 := by omega
  rw [hd2]
  have hodo : odoAll n = c1 :: List.replicate (n - 1) c1 := by
    rw [odoAll, show n = (n - 1) + 1 by omega, List.replicate_succ,
      show n - 1 + 1 - 1 = n - 1 by omega]
  rw [hodo, List.cons_append]
  rw [walkR_cH (d := d) O (q := oQ24 d) (q' := oQ20 d) (n := 24) rfl (by decide)
    (hδ1 := by intro y hy; rw [d_const 24 y rfl (by decide)]; simp only [constD, if_neg hy])
    (hwr1 := by intro y _; rw [wr_const 24 y rfl (by decide)]; simp only [constW])
    (hδh := by rw [d_const 24 cH rfl (by decide)]; simp only [constD]; simp)
    (hwrh := by rw [wr_const 24 cH rfl (by decide)]; simp only [constW])
    (l := [cC]) (g := cX) (W := List.replicate (d - 2) cX) (b := c1)
    (t := List.replicate (n - 1) c1 ++ copyB n (d - 1)) (buf := buf)
    (by decide) hWnH]
  -- 左带整理成 `tickL d n 0`
  rw [show cH :: ((List.replicate (d - 2) cX).reverse ++ cX :: [cC])
        = cH :: (List.replicate (d - 1) cX ++ [cC]) from by
    rw [List.reverse_replicate, show d - 1 = (d - 2) + 1 by omega, rep_succ_append_gen]
    simp only [List.append_assoc, List.singleton_append]]
  rw [tickL_zero]

/-! ### 18.10 复制段：单轮（`copyEnt i → copyP7 i`） -/

theorem c1_ne_c0 : (c1 : Γ₅) ≠ c0 := by decide
theorem c1_ne_cC : (c1 : Γ₅) ≠ cC := by decide
theorem cX_ne_c0 : (cX : Γ₅) ≠ c0 := by decide
theorem cX_ne_cC : (cX : Γ₅) ≠ cC := by decide
theorem cX_ne_cH : (cX : Γ₅) ≠ cH := by decide
theorem cH_ne_c0 : (cH : Γ₅) ≠ c0 := by decide
theorem cH_ne_cC : (cH : Γ₅) ≠ cC := by decide

theorem mem_rep_c1 {k : ℕ} {y : Γ₅} (hy : y ∈ List.replicate k c1) : y = c1 :=
  (List.mem_replicate.mp hy).2

theorem mem_rep_cX {k : ℕ} {y : Γ₅} (hy : y ∈ List.replicate k cX) : y = cX :=
  (List.mem_replicate.mp hy).2

/-- `copyB` 的元素既不是空白也不是 `cC`。 -/
theorem copyB_ne {n k : ℕ} {y : Γ₅} (hy : y ∈ copyB n k) : y ≠ c0 ∧ y ≠ cC := by
  rcases mem_copyB hy with h | h
  · rw [h]; exact ⟨c1_ne_c0, c1_ne_cC⟩
  · rw [h]; exact ⟨cH_ne_c0, cH_ne_cC⟩

/-- 复制段单轮（`1 ≤ i ≤ d-2`）：`copyEnt i` 跑 `copyCoreCost d n i` 步到 `copyP7 i`。 -/
theorem copy_roundCore {d n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hid : i ≤ d - 2)
    (O : List Bool → Bool) (buf : List Bool) :
    (odoTM d).orun O (copyCoreCost d n i) (copyEnt d n i buf) = copyP7 d n i buf := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj3 : j ≤ d - 3 := by omega
  -- 列表缩写
  set G : List Γ₅ := List.replicate (d - 2 - (j + 1)) c1 with hG
  set U : List Γ₅ := copyB n (j + 1) with hU
  set W : List Γ₅ := List.replicate j cX ++ cH :: (odoAll n ++ U) with hW
  set B : List Γ₅ := [cX] ++ G ++ List.replicate (j + 1) cX with hB
  -- 长度
  have hGlen : G.length = d - 2 - (j + 1) := by rw [hG]; simp
  have hUlen : U.length = (j + 1) * (n + 1) := by rw [hU]; exact copyB_length n (j + 1)
  have hWlen : W.length = j + 1 + n + (j + 1) * (n + 1) := by
    rw [hW, List.length_append, List.length_cons, List.length_append, List.length_replicate,
      odoAll_length, hUlen]
    ring
  have hBlen : B.length = d - 1 := by
    rw [hB, List.length_append, List.length_append, List.length_cons, List.length_nil,
      hGlen, List.length_replicate]
    omega
  -- 侧条件
  have hG1 : ∀ y ∈ G, y = c1 := by
    intro y hy
    rw [hG] at hy
    exact (List.mem_replicate.mp hy).2
  have hodo1 : ∀ y ∈ odoAll n, y = c1 := by
    intro y hy
    rw [odoAll] at hy
    exact (List.mem_replicate.mp hy).2
  have hA0 : ∀ y ∈ (G ++ [cX]), y ≠ c0 := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · rw [hG1 y h]; exact c1_ne_c0
    · rw [List.mem_singleton.mp h]; exact cX_ne_c0
  have hAc : ∀ y ∈ (G ++ [cX]), y ≠ cC := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · rw [hG1 y h]; exact c1_ne_cC
    · rw [List.mem_singleton.mp h]; exact cX_ne_cC
  have hW0 : ∀ y ∈ W, y ≠ c0 := by
    intro y hy
    rw [hW] at hy
    rcases List.mem_append.mp hy with h | h
    · rw [mem_rep_cX h]; exact cX_ne_c0
    · rcases List.mem_cons.mp h with h2 | h2
      · rw [h2]; exact cH_ne_c0
      · rcases List.mem_append.mp h2 with h3 | h3
        · rw [hodo1 y h3]; exact c1_ne_c0
        · exact (copyB_ne h3).1
  have hWc : ∀ y ∈ W, y ≠ cC := by
    intro y hy
    rw [hW] at hy
    rcases List.mem_append.mp hy with h | h
    · rw [mem_rep_cX h]; exact cX_ne_cC
    · rcases List.mem_cons.mp h with h2 | h2
      · rw [h2]; exact cH_ne_cC
      · rcases List.mem_append.mp h2 with h3 | h3
        · rw [hodo1 y h3]; exact c1_ne_cC
        · exact (copyB_ne h3).2
  have hWne : W ≠ [] := by
    rw [hW]; intro hc; simp at hc
  have hB0 : ∀ y ∈ B, y ≠ c0 := by
    intro y hy
    rw [hB] at hy
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · rw [List.mem_singleton.mp h1]; exact cX_ne_c0
      · rw [hG1 y h1]; exact c1_ne_c0
    · rw [mem_rep_cX h]; exact cX_ne_c0
  have hBc : ∀ y ∈ B, y ≠ cC := by
    intro y hy
    rw [hB] at hy
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · rw [List.mem_singleton.mp h1]; exact cX_ne_cC
      · rw [hG1 y h1]; exact c1_ne_cC
    · rw [mem_rep_cX h]; exact cX_ne_cC
  have hBH : ∀ y ∈ B, y ≠ cH := by
    intro y hy
    rw [hB] at hy
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · rw [List.mem_singleton.mp h1]; exact cX_ne_cH
      · rw [hG1 y h1]; decide
    · rw [mem_rep_cX h]; exact cX_ne_cH
  have hU0 : ∀ y ∈ U, y ≠ c0 := fun y hy => (copyB_ne (by rw [hU] at hy; exact hy)).1
  have hUc : ∀ y ∈ U, y ≠ cC := fun y hy => (copyB_ne (by rw [hU] at hy; exact hy)).2
  have hUcH : True := trivial
  have hcopyB0 : copyB n (j + 1) ≠ [] := by
    rw [copyB_succ]; simp
  have hAlen : (G ++ [cX]).length = d - 1 - (j + 1) := by
    rw [List.length_append, List.length_singleton, hGlen]
    omega
  -- 入口形式
  have hent : copyEnt d n (j + 1) buf
      = ⟨⟨oQ17 d, (G ++ [cX]) ++ [cC], c1, W⟩, buf⟩ := by
    rw [copyEnt, hG, hW, hU, show j + 1 - 1 = j by omega]
    rw [show List.replicate (d - 2 - (j + 1)) c1 ++ [cX, cC]
          = (List.replicate (d - 2 - (j + 1)) c1 ++ [cX]) ++ [cC] from by
      rw [List.append_assoc]; rfl]
  -- 出口形式（copyP7）
  have hexit : copyP7 d n (j + 1) buf
      = ⟨⟨oQ17 d, List.replicate j cX ++ G ++ [cX, cC], cX,
          cH :: (odoAll n ++ copyB n (j + 1 + 1))⟩, buf⟩ := rfl
  rw [hent, hexit]
  -- 成本分相位
  have hcost : copyCoreCost d n (j + 1)
      = ((G ++ [cX]).length + 2 * W.length + 5)
        + ((B.length + 2)
          + ((2 * B.length + 2 * U.length + 2 * n + 8)
            + (((n - 2) * (2 * B.length + 2 * U.length + 2 * n + 8) + (n - 2) * (n - 1))
              + ((2 * B.length + 2 * U.length + 2 * n + 2 * (n - 1) + 8)
                + ((n + 1) + (n + 1)))))) := by
    rw [copyCoreCost, copyCellA, hAlen, hUlen, hBlen, hWlen]
    rw [show d + 1 = (d - 1) + 2 by omega]
    set k := n - 2 with hk
    have hn1 : n - 1 = k + 1 := by omega
    have hn2 : n = k + 2 := by omega
    rw [hn1, hn2]
    ring
  rw [hcost]
  -- 相位 1：`copy_sweep`
  rw [OTM.orun_add]
  rw [copy_sweep (d := d) O (G ++ [cX]) hA0 hAc W hW0 hWc hWne buf]
  -- 相位 2：`run_oQ13_oQ15`
  rw [OTM.orun_add]
  have hGrev : G.reverse = G := by rw [hG, List.reverse_replicate]
  have hrevA : (G ++ [cX]).reverse = [cX] ++ G := by
    rw [List.reverse_append, List.reverse_singleton, hGrev]
  have hstep1 : (G ++ [cX]).reverse ++ cX :: W ++ [cH]
      = B ++ cH :: c1 :: (List.replicate (n - 1) c1 ++ U ++ [cH]) := by
    rw [hrevA, hB, hW, hU, show odoAll n = c1 :: List.replicate (n - 1) c1 from by
      rw [odoAll, show n = (n - 1) + 1 by omega, List.replicate_succ,
        show n - 1 + 1 - 1 = n - 1 by omega]]
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
      List.replicate_succ, List.replicate_zero]
  rw [show (G ++ [cX]).reverse ++ cX :: W ++ [cH]
        = B ++ cH :: c1 :: (List.replicate (n - 1) c1 ++ U ++ [cH]) from hstep1]
  rw [run_oQ13_oQ15 (d := d) O B c1 (List.replicate (n - 1) c1 ++ U ++ [cH]) buf hBH]
  -- 相位 3：`copy_cell0`
  rw [OTM.orun_add]
  rw [copy_cell0 (d := d) O B U n buf hBc hBH hU0 hUc hn]
  -- 相位 4：`copy_cells`
  rw [OTM.orun_add]
  rw [show ((List.replicate (n - 1) c1 ++ U ++ [cH]) ++ [c1])
        = (List.replicate 0 cX ++ List.replicate (n - 1) c1 ++ U ++ [cH]
            ++ List.replicate 1 c1) from by
    simp only [List.replicate_zero, List.replicate_succ, List.nil_append, List.append_nil,
      List.append_assoc]]
  rw [show (n - 2) * (n - 1) = (n - 2) * (n - 2 + 1) from by
    rw [show n - 2 + 1 = n - 1 by omega]]
  rw [copy_cells (d := d) O B U n buf hBc hBH hU0 hUc (n - 2) (by omega)]
  -- 相位 5：`copy_last`
  rw [OTM.orun_add]
  rw [show n - 1 - (n - 2) = n - (n - 1) by omega, show n - 2 = n - 1 - 1 by omega,
    show n - 1 - 1 + 1 = n - 1 by omega]
  rw [copy_last (d := d) O B U n buf hBc hBH hU0 hUc (Or.inr ⟨odoAll n ++ copyB n j, by
    rw [hU, copyB_succ]⟩) hn]
  -- 相位 6：`copy_scan`
  rw [OTM.orun_add]
  rw [show (List.replicate (n - 1) cX ++ List.replicate (n - (n - 1) - 1) c1 ++ U ++ [cH]
          ++ List.replicate (n - 1 + 1) c1)
        = List.replicate (n - 1) cX
          ++ cH :: ((odoAll n ++ copyB n j) ++ [cH] ++ List.replicate n c1) from by
    rw [show n - (n - 1) - 1 = 0 by omega, show n - 1 + 1 = n by omega]
    rw [List.replicate_zero, List.append_nil, hU, copyB_succ]
    simp only [List.append_assoc, List.cons_append]]
  rw [show n + 1 = n - 1 + 2 by omega]
  rw [copy_scan (d := d) O (n - 1) (cH :: (B.reverse ++ [cC]))
    ((odoAll n ++ copyB n j) ++ [cH] ++ List.replicate n c1) buf]
  -- 相位 7：`run_oQ16_restore`
  have hBrev : B.reverse = List.replicate (j + 1) cX ++ G ++ [cX] := by
    rw [hB, List.reverse_append, List.reverse_append, List.reverse_singleton,
      List.reverse_replicate, hGrev]
    simp only [List.append_assoc]
  have hsplit3 : cH :: (B.reverse ++ [cC])
      = cH :: cX :: (List.replicate (j + 1 - 1) cX ++ G ++ [cX, cC]) := by
    rw [hBrev, show List.replicate (j + 1) cX = cX :: List.replicate (j + 1 - 1) cX from
      rep_cons_last (j + 1) cX (by omega)]
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
  rw [hsplit3]
  rw [run_oQ16_restore (d := d) O (n - 1) (List.replicate (j + 1 - 1) cX ++ G ++ [cX, cC]) cX
    (cH :: ((odoAll n ++ copyB n j) ++ [cH] ++ List.replicate n c1)) buf]
  -- 收尾：`copyB_shift`
  rw [show n - 1 + 1 = n by omega, show j + 1 - 1 = j by omega]
  have hsh : ((List.replicate n c1 ++ copyB n j) ++ [cH]) ++ List.replicate n c1
      = List.replicate n c1 ++ (cH :: (List.replicate n c1 ++ copyB n j)) := by
    rw [List.append_assoc]
    rw [List.singleton_append]
    rw [List.append_assoc]
    rw [copyB_shift]
  have hfin : cH :: (List.replicate n c1 ++ cH ::
        ((odoAll n ++ copyB n j) ++ [cH] ++ List.replicate n c1))
      = cH :: (odoAll n ++ copyB n (j + 1 + 1)) := by
    rw [copyB_succ n (j + 1), copyB_succ n j]
    simp only [odoAll]
    rw [hsh]
  rw [hfin]

/-- 复制段第 0 轮（`i = 0`）：`entry(0)` 跑一轮到 `P7end(0)`。
出口的左带/头部由 `a :: l0 = (c1)^{d-2} ++ [cX, cC]` 给出（`d ≥ 3` 时 `a = c1`，`d = 2` 时 `a = cX`）。 -/
theorem copy_round0 {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (O : List Bool → Bool)
    (a : Γ₅) (l0 : List Γ₅) (buf : List Bool)
    (hsplit : List.replicate (d - 2) c1 ++ [cX, cC] = a :: l0) :
    (odoTM d).orun O (2 * (d + n - 1) + 5 + (d + 1)
        + (n * copyCellA d n 0 + n * (n - 1)) + 2 * (n + 1))
      ⟨⟨oQ17 d, [cC], c1, List.replicate (d - 2) c1 ++ cH :: (odoAll n ++ [c0])⟩, buf⟩
      = ⟨⟨oQ17 d, l0, a, cH :: (List.replicate n c1 ++ cH :: List.replicate n c1)⟩, buf⟩ := by
  set R : List Γ₅ := List.replicate (d - 2) c1 with hR
  set W2 : List Γ₅ := cX :: R with hW2
  set W : List Γ₅ := R ++ cH :: odoAll n with hW
  have hRlen : R.length = d - 2 := by rw [hR]; simp
  have hW2len : W2.length = d - 1 := by
    rw [hW2, List.length_cons, hRlen]; omega
  have hWlen : W.length = d - 2 + 1 + n := by
    rw [hW, List.length_append, List.length_cons, odoAll_length, hRlen]; ring
  -- 侧条件
  have hR1 : ∀ y ∈ R, y = c1 := by
    intro y hy; rw [hR] at hy; exact (List.mem_replicate.mp hy).2
  have hA0 : ∀ y ∈ ([] : List Γ₅), y ≠ c0 := by intro y hy; simp at hy
  have hAc : ∀ y ∈ ([] : List Γ₅), y ≠ cC := by intro y hy; simp at hy
  have hodo1 : ∀ y ∈ odoAll n, y = c1 := by
    intro y hy; rw [odoAll] at hy; exact (List.mem_replicate.mp hy).2
  have hW0 : ∀ y ∈ W, y ≠ c0 := by
    intro y hy
    rw [hW] at hy
    rcases List.mem_append.mp hy with h | h
    · rw [hR1 y h]; exact c1_ne_c0
    · rcases List.mem_cons.mp h with h2 | h2
      · rw [h2]; exact cH_ne_c0
      · rw [hodo1 y h2]; exact c1_ne_c0
  have hWc : ∀ y ∈ W, y ≠ cC := by
    intro y hy
    rw [hW] at hy
    rcases List.mem_append.mp hy with h | h
    · rw [hR1 y h]; exact c1_ne_cC
    · rcases List.mem_cons.mp h with h2 | h2
      · rw [h2]; exact cH_ne_cC
      · rw [hodo1 y h2]; exact c1_ne_cC
  have hWne : W ≠ [] := by rw [hW]; intro hc; simp at hc
  have hW20 : ∀ y ∈ W2, y ≠ c0 := by
    intro y hy
    rw [hW2] at hy
    rcases List.mem_cons.mp hy with h2 | h2
    · rw [h2]; exact cX_ne_c0
    · rw [hR1 y h2]; exact c1_ne_c0
  have hW2c : ∀ y ∈ W2, y ≠ cC := by
    intro y hy
    rw [hW2] at hy
    rcases List.mem_cons.mp hy with h2 | h2
    · rw [h2]; exact cX_ne_cC
    · rw [hR1 y h2]; exact c1_ne_cC
  have hW2H : ∀ y ∈ W2, y ≠ cH := by
    intro y hy
    rw [hW2] at hy
    rcases List.mem_cons.mp hy with h2 | h2
    · rw [h2]; exact cX_ne_cH
    · rw [hR1 y h2]; decide
  have hU0 : ∀ y ∈ ([] : List Γ₅), y ≠ c0 := by intro y hy; simp at hy
  have hUc : ∀ y ∈ ([] : List Γ₅), y ≠ cC := by intro y hy; simp at hy
  -- 入口换成砖块的形状
  have hent : (⟨⟨oQ17 d, [cC], c1,
        List.replicate (d - 2) c1 ++ cH :: (odoAll n ++ [c0])⟩, buf⟩
      : OCfg (Fin (2 * d + 31)) Γ₅)
      = ⟨⟨oQ17 d, ([] : List Γ₅) ++ [cC], c1, W ++ [c0]⟩, buf⟩ := by
    rw [hW]
    simp only [List.nil_append, List.cons_append, List.append_assoc]
    rfl
  rw [hent]
  -- 成本分相位
  have hcost : 2 * (d + n - 1) + 5 + (d + 1)
        + (n * copyCellA d n 0 + n * (n - 1)) + 2 * (n + 1)
      = (([] : List Γ₅).length + 2 * W.length + 5)
        + ((W2.length + 2)
          + ((2 * W2.length + 2 * ([] : List Γ₅).length + 2 * n + 8)
            + (((n - 2) * (2 * W2.length + 2 * ([] : List Γ₅).length + 2 * n + 8)
                + (n - 2) * (n - 1))
              + ((2 * W2.length + 2 * ([] : List Γ₅).length + 2 * n + 2 * (n - 1) + 8)
                + ((n + 1) + (n + 1)))))) := by
    rw [copyCellA, hWlen, hW2len]
    rw [show d + 1 = (d - 1) + 2 by omega, show d - 2 + 1 + n = d + n - 1 by omega]
    simp only [List.length_nil]
    set k := n - 2 with hk
    have hn1 : n - 1 = k + 1 := by omega
    have hn2 : n = k + 2 := by omega
    rw [hn1, hn2]
    ring
  rw [hcost]
  -- 相位 1：`copy_sweep_c0`
  rw [OTM.orun_add]
  rw [copy_sweep_c0 (d := d) O ([] : List Γ₅) hA0 hAc W hW0 hWc hWne buf]
  -- 相位 2：`run_oQ13_oQ15`
  rw [OTM.orun_add]
  have hsplit1 : ([] : List Γ₅).reverse ++ cX :: W ++ [cH]
      = W2 ++ cH :: c1 :: (List.replicate (n - 1) c1 ++ [cH]) := by
    rw [hW2, hW, hR, List.reverse_nil, List.nil_append]
    rw [show odoAll n = c1 :: List.replicate (n - 1) c1 from by
      rw [odoAll, show n = (n - 1) + 1 by omega, List.replicate_succ,
        show n - 1 + 1 - 1 = n - 1 by omega]]
    simp only [List.append_assoc, List.cons_append]
  rw [show ([] : List Γ₅).reverse ++ cX :: W ++ [cH]
        = W2 ++ cH :: c1 :: (List.replicate (n - 1) c1 ++ [cH]) from hsplit1]
  rw [run_oQ13_oQ15 (d := d) O W2 c1 (List.replicate (n - 1) c1 ++ [cH]) buf hW2H]
  -- 相位 3：`copy_cell0`（U := []）
  rw [OTM.orun_add]
  rw [show (List.replicate (n - 1) c1 ++ [cH])
        = List.replicate (n - 1) c1 ++ ([] : List Γ₅) ++ [cH] from by
    rw [List.append_nil]]
  rw [copy_cell0 (d := d) O W2 ([] : List Γ₅) n buf hW2c hW2H hU0 hUc hn]
  -- 相位 4：`copy_cells`
  rw [OTM.orun_add]
  rw [show ((List.replicate (n - 1) c1 ++ ([] : List Γ₅) ++ [cH]) ++ [c1])
        = (List.replicate 0 cX ++ List.replicate (n - 1) c1 ++ ([] : List Γ₅) ++ [cH]
            ++ List.replicate 1 c1) from by
    simp only [List.replicate_zero, List.replicate_succ, List.nil_append, List.append_nil,
      List.append_assoc]]
  rw [show (n - 2) * (n - 1) = (n - 2) * (n - 2 + 1) from by
    rw [show n - 2 + 1 = n - 1 by omega]]
  rw [copy_cells (d := d) O W2 ([] : List Γ₅) n buf hW2c hW2H hU0 hUc (n - 2) (by omega)]
  -- 相位 5：`copy_last`
  rw [OTM.orun_add]
  rw [show n - 1 - (n - 2) = n - (n - 1) by omega, show n - 2 = n - 1 - 1 by omega,
    show n - 1 - 1 + 1 = n - 1 by omega]
  rw [copy_last (d := d) O W2 ([] : List Γ₅) n buf hW2c hW2H hU0 hUc (Or.inl rfl) hn]
  -- 相位 6：`copy_scan`
  rw [OTM.orun_add]
  rw [show (List.replicate (n - 1) cX ++ List.replicate (n - (n - 1) - 1) c1
        ++ ([] : List Γ₅) ++ [cH] ++ List.replicate (n - 1 + 1) c1)
        = List.replicate (n - 1) cX ++ cH :: List.replicate n c1 from by
    rw [show n - (n - 1) - 1 = 0 by omega, show n - 1 + 1 = n by omega]
    rw [List.replicate_zero, List.append_nil, List.append_nil, List.append_assoc,
      List.singleton_append]]
  rw [show n + 1 = n - 1 + 2 by omega]
  rw [copy_scan (d := d) O (n - 1) (cH :: (W2.reverse ++ [cC])) (List.replicate n c1) buf]
  -- 相位 7：`run_oQ16_restore`
  have hW2rev : W2.reverse = R ++ [cX] := by
    rw [hW2, List.reverse_cons,
      show R.reverse = R from by rw [hR, List.reverse_replicate]]
  have hsplit3 : cH :: (W2.reverse ++ [cC])
      = cH :: a :: l0 := by
    rw [hW2rev, ← hsplit]
    simp only [List.append_assoc, List.singleton_append]
  rw [hsplit3]
  rw [run_oQ16_restore (d := d) O (n - 1) l0 a (cH :: List.replicate n c1) buf]
  rw [show n - 1 + 1 = n by omega]

/-- 复制段中段累计成本：`Σ_{j=1..k} (copyCoreCost d n j + j)`。 -/
def copyMidCost (d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => copyMidCost d n k + (copyCoreCost d n (k + 1) + (k + 1))

/-- 复制段中段链：`copyEnt 1` 连跑 `k` 轮（每轮后接桥接）到 `copyEnt (k+1)`。 -/
theorem copy_mid {d n : ℕ} (hn : 2 ≤ n) (O : List Bool → Bool) (buf : List Bool) :
    ∀ k, k ≤ d - 3 →
      (odoTM d).orun O (copyMidCost d n k) (copyEnt d n 1 buf)
        = copyEnt d n (1 + k) buf := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [show copyMidCost d n 0 = 0 from rfl]
      rw [show (1 : ℕ) + 0 = 1 from rfl]
      rfl
  | succ k ih =>
      intro hk
      have hk' : k ≤ d - 3 := by omega
      rw [copyMidCost, OTM.orun_add, ih hk', show (1 : ℕ) + k = k + 1 from by omega]
      rw [OTM.orun_add]
      rw [copy_roundCore (d := d) (n := n) (i := k + 1) hn (by omega) (by omega) O buf]
      rw [copy_bridge (d := d) (n := n) (i := k + 1) (by omega) (by omega) O buf]
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega]

/-- 复制段总成本（`3 ≤ d`）。 -/
def odoCopyCost (d n : ℕ) : ℕ :=
  (2 * (d + n - 1) + 5 + (d + 1) + (n * copyCellA d n 0 + n * (n - 1)) + 2 * (n + 1))
    + copyMidCost d n (d - 3) + copyCoreCost d n (d - 2) + (2 * d + 1)

/-- 复制段主引理（`3 ≤ d`）：从 `entry(0)` 一路跑到 `oQ20` 的块首，
右带比 `tickCfgJ` 少一个尾 `c0`。 -/
theorem copySeg_run {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (O : List Bool → Bool) (buf : List Bool) :
    (odoTM d).orun O (odoCopyCost d n)
      ⟨⟨oQ17 d, [cC], c1, List.replicate (d - 2) c1 ++ cH :: (odoAll n ++ [c0])⟩, buf⟩
      = ⟨⟨oQ20 d, tickL d n 0, c1,
          List.replicate (n - 1) c1 ++ copyB n (d - 1)⟩, buf⟩ := by
  -- 1) 第 0 轮 → copyEnt 1
  have hsplit0 : List.replicate (d - 2) c1 ++ [cX, cC]
      = c1 :: (List.replicate (d - 2 - 1) c1 ++ [cX, cC]) := by
    rw [rep_cons_last (d - 2) c1 (by omega), List.cons_append]
  rw [show odoCopyCost d n
        = (2 * (d + n - 1) + 5 + (d + 1) + (n * copyCellA d n 0 + n * (n - 1)) + 2 * (n + 1))
          + (copyMidCost d n (d - 3) + (copyCoreCost d n (d - 2) + (2 * d + 1))) from by
    rw [odoCopyCost]; ring]
  rw [OTM.orun_add]
  rw [copy_round0 (d := d) (n := n) (by omega) hn O c1
    (List.replicate (d - 2 - 1) c1 ++ [cX, cC]) buf hsplit0]
  -- 1') `copyEnt 1` 的形状与 `copy_round0` 出口一致
  have hent1 : (⟨⟨oQ17 d, List.replicate (d - 2 - 1) c1 ++ [cX, cC], c1,
        cH :: (List.replicate n c1 ++ cH :: List.replicate n c1)⟩, buf⟩
        : OCfg (Fin (2 * d + 31)) Γ₅)
      = copyEnt d n 1 buf := by
    rw [copyEnt]
    simp only [odoAll, copyB_succ, List.replicate_zero, List.nil_append, List.append_nil,
      show (1 : ℕ) - 1 = 0 from by omega, show copyB n 0 = ([] : List Γ₅) from rfl]
  rw [hent1]
  -- 2) 中段链
  rw [OTM.orun_add]
  rw [copy_mid (d := d) (n := n) hn O buf (d - 3) (by omega)]
  rw [show 1 + (d - 3) = d - 2 from by omega]
  -- 3) 最后一轮
  rw [OTM.orun_add]
  rw [copy_roundCore (d := d) (n := n) (i := d - 2) hn (by omega) (by omega) O buf]
  -- 4) 出口
  have hstate : copyP7 d n (d - 2) buf
      = ⟨⟨oQ17 d, List.replicate (d - 2) cX ++ [cC], cX,
          cH :: (odoAll n ++ copyB n (d - 1))⟩, buf⟩ := by
    rw [copyP7]
    rw [show d - 2 - (d - 2) = 0 from by omega, List.replicate_zero]
    rw [List.append_nil]
    rw [show d - 2 + 1 = d - 1 from by omega]
    rw [show List.replicate (d - 2 - 1) cX ++ [cX, cC] = List.replicate (d - 2) cX ++ [cC] from by
      rw [show List.replicate (d - 2) cX = List.replicate (d - 2 - 1) cX ++ [cX] from by
        rw [show d - 2 = d - 2 - 1 + 1 from by omega, rep_succ_append_gen,
          show d - 2 - 1 + 1 - 1 = d - 2 - 1 from by omega],
        List.append_assoc, List.singleton_append]]
  rw [hstate]
  rw [copy_exit (d := d) (n := n) (by omega) (by omega) O buf]

/-- 复制段主引理（`d = 2`）：从 `entry(0)` 一轮到底 + 出口。 -/
theorem copySeg_run_two {n : ℕ} (hn : 2 ≤ n) (O : List Bool → Bool) (buf : List Bool) :
    (odoTM 2).orun O (2 * (2 + n - 1) + 5 + (2 + 1)
        + (n * copyCellA 2 n 0 + n * (n - 1)) + 2 * (n + 1) + (2 * 2 + 1))
      ⟨⟨oQ17 2, [cC], c1, List.replicate (2 - 2) c1 ++ cH :: (odoAll n ++ [c0])⟩, buf⟩
      = ⟨⟨oQ20 2, tickL 2 n 0, c1,
          List.replicate (n - 1) c1 ++ copyB n (2 - 1)⟩, buf⟩ := by
  have hsplit : List.replicate (2 - 2) c1 ++ [cX, cC] = cX :: [cC] := by
    rw [show (2 : ℕ) - 2 = 0 from by omega, List.replicate_zero]
    rw [List.nil_append]
  rw [show 2 * (2 + n - 1) + 5 + (2 + 1) + (n * copyCellA 2 n 0 + n * (n - 1))
        + 2 * (n + 1) + (2 * 2 + 1)
      = (2 * (2 + n - 1) + 5 + (2 + 1) + (n * copyCellA 2 n 0 + n * (n - 1))
          + 2 * (n + 1)) + (2 * 2 + 1) from by
    ring]
  rw [OTM.orun_add]
  rw [copy_round0 (d := 2) (n := n) (by omega) hn O cX [cC] buf hsplit]
  rw [show cH :: (List.replicate n c1 ++ cH :: List.replicate n c1)
        = cH :: (odoAll n ++ copyB n (2 - 1)) from by
    rw [show (2 : ℕ) - 1 = 1 from by omega, odoAll, copyB_succ]
    simp only [odoAll, copyB, List.append_nil]]
  rw [show ([cC] : List Γ₅) = List.replicate (2 - 2) cX ++ [cC] from by
    rw [show (2 : ℕ) - 2 = 0 from by omega, List.replicate_zero, List.nil_append]]
  rw [show (2 : ℕ) - 1 = 1 from by omega]
  rw [copy_exit (d := 2) (n := n) (by omega) (by omega) O buf]

/-! ### 18.2 整机收口：`odo_run`（`d ≥ 3`、`n ≥ 2`）与出口

`tickCfgJ` 的 `0^d` 块型右带末端**带一格空白**（`odoSuf _ [] = [c0]`），
复制段出口**不带**。所以整跑不能直接实例化 `odo_run_via_copy`，
而是：复制段落到无尾形态，用 `orun_pad` 把「多一格空白」的差消掉。 -/

/-- `odoSuf` 在 `j` 个 `0` 块上 = `copyB n j` 再接一格尾空白（末端多一格 `c0`）。 -/
theorem odoSuf_zeros_copyB (n : ℕ) : ∀ j : ℕ,
    odoSuf n (List.replicate j 0) = copyB n j ++ [c0] := by
  intro j
  induction j with
  | zero => rfl
  | succ k ih =>
      rw [show List.replicate (k + 1) 0 = 0 :: List.replicate k 0 from List.replicate_succ]
      rw [show odoSuf n (0 :: List.replicate k 0)
          = cH :: (odoBlk n 0 ++ odoSuf n (List.replicate k 0)) from rfl]
      rw [ih, show odoBlk n 0 = odoAll n from by
        rw [odoBlk, List.replicate_zero, List.nil_append, Nat.sub_zero]
        rfl]
      rw [copyB_succ]
      simp only [List.cons_append, List.append_assoc]

/-- 复制段出口（无尾空白）补一格空白 = `tickCfgJ` 入口（`0^d` 块型）。 -/
theorem copySeg_end_pad {d n : ℕ} (hd : 3 ≤ d) (buf : List Bool) :
    ocfgPad (⟨⟨oQ20 d, tickL d n 0, c1,
        List.replicate (n - 1) c1 ++ copyB n (d - 1)⟩, buf⟩ : OCfg (Fin (2 * d + 31)) Γ₅)
      = tickCfgJ d n 0 (List.replicate d 0) buf := by
  have hrp : List.replicate d 0 = 0 :: List.replicate (d - 1) 0 := by
    conv_lhs => rw [show d = (d - 1) + 1 from by omega]
    rw [List.replicate_succ]
  rw [hrp]
  rw [show tickCfgJ d n 0 (0 :: List.replicate (d - 1) 0) buf
      = ⟨⟨oQ20 d, tickL d n 0, odoHead n 0,
          odoTail n 0 ++ odoSuf n (List.replicate (d - 1) 0)⟩, buf⟩ from rfl]
  rw [odoHead_zero, odoTail, if_pos rfl, odoSuf_zeros_copyB]
  simp only [ocfgPad, List.append_assoc]

/-- **整机步数闭式**（``d ≥ 3`、`n ≥ 2`）：`oinit (1^n)` 跑
`4n+7+d + 复制段 + tickSum + ((d-1)(3n+3)+n+(d+2))` 步，恰停在询问态 `oQ26`，
缓冲 `1^n ␣ 1^n 1^{n^d+d} ␣`（= `unary n ++ 1^n ++ unary (n^d+d)`）。 -/
theorem odo_run {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (O : List Bool → Bool) :
    (odoTM d).orun O (4 * n + 7 + d + odoCopyCost d n
        + (tickSum d n (n ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * n + 3) + (n + (d + 2)))))
        ((odoTM d).oinit (List.replicate n true)) =
      ⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
        List.replicate n true ++ [false] ++ List.replicate n true
          ++ List.replicate (n ^ d + d) true ++ [false]⟩ := by
  set buf : List Bool := List.replicate n true ++ [false] ++ List.replicate n true with hbuf
  set E : OCfg (Fin (2 * d + 31)) Γ₅ :=
    ⟨⟨oQ17 d, [cC], c1,
      List.replicate (d - 2) c1 ++ cH :: (odoAll n ++ [c0])⟩, buf⟩ with hE
  set F : OCfg (Fin (2 * d + 31)) Γ₅ :=
    ⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
      buf ++ List.replicate (n ^ d + d) true ++ [false]⟩ with hF
  -- 1) 设置段：`oinit (1^n) → E`
  have h1 : (odoTM d).orun O (4 * n + 7 + d) ((odoTM d).oinit (List.replicate n true)) = E := by
    rw [odo_oinit_unary (by omega : 1 ≤ n)]
    exact odo_setup_run (by omega) O (by omega : 1 ≤ n)
  set C : OCfg (Fin (2 * d + 31)) Γ₅ :=
    ⟨⟨oQ20 d, tickL d n 0, c1,
      List.replicate (n - 1) c1 ++ copyB n (d - 1)⟩, buf⟩ with hC
  -- 2) 复制段：`E → C`（`copySeg_run`，出口右带**无**尾空白）
  have h2 : (odoTM d).orun O (odoCopyCost d n) E = C := by
    rw [hE, hC]
    exact copySeg_run (d := d) (n := n) hd hn O buf
  -- 2') `ocfgPad C = tickCfgJ 0 0^d`（唯一差别：末端一格空白）
  have hCpad : ocfgPad C = tickCfgJ d n 0 (List.replicate d 0) buf := by
    rw [hC]
    exact copySeg_end_pad (d := d) (n := n) hd buf
  -- 3) tick 段：`tickCfgJ` 形态 → F（`tick_segment`）
  have h3 : (odoTM d).orun O (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2))))
        (tickCfgJ d n 0 (List.replicate d 0) buf) = F := by
    rw [hF]
    exact tick_segment (by omega) (by omega) O buf
  -- 4) `ocfgPad C` 和 `C` 起跑：每步都只差末端一格 ⇒ 结果也只差一格
  have h4 : padRel F ((odoTM d).orun O (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2)))) C) := by
    have hp := orun_pad (odoTM d) rfl O
      (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2)))) C
    rw [hCpad, h3] at hp
    exact hp
  -- 5) `F.right = []` ⇒ 「至多差一格」退化为相等
  have h5 : (odoTM d).orun O (tickSum d n (n ^ d - 1) (List.replicate d 0)
        + ((d - 1) * (3 * n + 3) + (n + (d + 2)))) C = F := by
    rcases h4 with h | ⟨_, _, _, hr, _⟩
    · exact h.symm
    · rw [hF] at hr
      have hlen := congrArg List.length hr
      simp only [List.length_nil, List.length_append, List.length_singleton] at hlen
      omega
  -- 6) 拼起来
  rw [show 4 * n + 7 + d + odoCopyCost d n
        + (tickSum d n (n ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * n + 3) + (n + (d + 2))))
      = (4 * n + 7 + d) + (odoCopyCost d n
          + (tickSum d n (n ^ d - 1) (List.replicate d 0)
            + ((d - 1) * (3 * n + 3) + (n + (d + 2))))) from by ring]
  rw [OTM.orun_add, h1]
  rw [OTM.orun_add, h2, h5, hF]

/-! ### 18.3 整机出口（一元输入）与分段空间界 -/

/-- `tickL` 长度：`d + j*(n+1) + 1`。 -/
theorem tickL_length {d n : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    (tickL d n j).length = d + j * (n + 1) + 1 := by
  rw [tickL, List.length_append, tickW_length d n hd j, List.length_singleton]

/-- **出口（一元输入 `1^n`）**：复合机 `odoTM d ○ codeEmitOTM (codeTail s)` 在
`4n+7+d + 复制段 + tickSum + ((d-1)(3n+3)+n+(d+2)) + 1 + |codeTail s|` 步后
停在询问态，缓冲逐字为 `codeQuery s (1^n) (n^d+d)`。
（这是 `PrintsExactQueryAt` 的**一元输入实例**；任意 `x` 还要 §E 的 `_gen` 一般化。） -/
theorem printsExactQueryAt_odo_unary {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (s : SpaceDecider) :
    ∃ (l' : List Γ₅) (a' : Γ₅) (r' : List Γ₅),
      ((odoTM d).oseq (codeEmitOTM (codeTail s))).orun codeOracle2
          (4 * n + 7 + d + odoCopyCost d n
            + (tickSum d n (n ^ d - 1) (List.replicate d 0)
              + ((d - 1) * (3 * n + 3) + (n + (d + 2)))) + 1 + (codeTail s).length)
          (((odoTM d).oseq (codeEmitOTM (codeTail s))).oinit (List.replicate n true)) =
        ⟨⟨((odoTM d).oseq (codeEmitOTM (codeTail s))).ask, l', a', r'⟩,
          codeQuery s (List.replicate n true) (n ^ d + d)⟩ := by
  have hcore : (odoTM d).orun codeOracle2
      (4 * n + 7 + d + odoCopyCost d n
        + (tickSum d n (n ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * n + 3) + (n + (d + 2)))))
      ((odoTM d).oinit (List.replicate n true))
      = ⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
          CodeBits.unary (List.replicate n true).length ++ List.replicate n true
            ++ CodeBits.unary ((List.replicate n true).length ^ d + d)⟩ := by
    rw [odo_run hd hn]
    simp only [List.length_replicate, CodeBits.unary, List.append_assoc]
  simpa only [List.length_replicate] using
    (odo_oseq_query s (List.replicate n true) _ _ _ _ hcore)

/-! ### 18.4 任意输入：`odo_run_gen` 与 `printsExactQueryAt_odo`

§18.2 只覆盖一元输入 `1^n`（设置段只吃全 `1` 块）。§8b 把设置段一般化后，
复制段 / tick 段 / 出口只依赖「块是 `1^n`」这个中间状态，所以整跑直接推广到任意 `x`：
把 `x = b :: bs` 写成块 `(inp b) :: bs.map inp`，内容位 `(g₀::T).map bitOf` 恰为 `x`。 -/

/-- `inp` 不改长度。 -/
theorem odo_map_inp_length {d : ℕ} (bs : List Bool) :
    (bs.map (odoTM d).toTM.inp).length = bs.length := by
  rw [List.length_map]

/-- `inp` 的位还原：`bitOf (inp b) = b`。 -/
theorem odo_bitOf_inp {d : ℕ} (b : Bool) : bitOf ((odoTM d).toTM.inp b) = b := by
  cases b
  · show bitOf cX = false
    decide
  · show bitOf c1 = true
    decide

/-- `inp` 不出空白。 -/
theorem odo_inp_ne_c0 {d : ℕ} (b : Bool) : (odoTM d).toTM.inp b ≠ c0 := by
  cases b
  · show cX ≠ c0
    decide
  · show c1 ≠ c0
    decide

/-- 输入块的位序列（无首格） = 原输入。 -/
theorem odo_map_inp_bitOf {d : ℕ} (bs : List Bool) :
    (bs.map (odoTM d).toTM.inp).map bitOf = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, List.map_cons, odo_bitOf_inp, ih]

/-- 输入块（含首格）的位序列 = 原输入。 -/
theorem odo_map_inp_bitOf_cons {d : ℕ} (b : Bool) (bs : List Bool) :
    ((odoTM d).toTM.inp b :: bs.map (odoTM d).toTM.inp).map bitOf = b :: bs := by
  rw [List.map_cons, odo_bitOf_inp, odo_map_inp_bitOf]

/-- `oinit (b :: bs)` 就是 `oQ0` 开头的输入块。 -/
theorem odo_oinit_gen {d : ℕ} (b : Bool) (bs : List Bool) :
    (odoTM d).oinit (b :: bs) =
      ⟨⟨oQ0 d, [], (odoTM d).toTM.inp b, bs.map (odoTM d).toTM.inp⟩, []⟩ := rfl

/-- **整机步数闭式（任意输入 `x`，`|x| ≥ 2`）**：`oinit x` 跑
`4|x|+7+d + 复制段 + tickSum + ((d-1)(3|x|+3)+|x|+(d+2))` 步，恰停在询问态 `oQ26`，
缓冲 `1^{|x|} ␣ x 1^{|x|^d+d} ␣`（= `unary |x| ++ x ++ unary (|x|^d+d)`）。 -/
theorem odo_run_gen {d : ℕ} (hd : 3 ≤ d) {x : List Bool} (hx : 2 ≤ x.length)
    (O : List Bool → Bool) :
    (odoTM d).orun O (4 * x.length + 7 + d + odoCopyCost d x.length
        + (tickSum d x.length (x.length ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * x.length + 3) + (x.length + (d + 2)))))
        ((odoTM d).oinit x) =
      ⟨⟨oQ26 d, List.replicate x.length cX ++ tickL d x.length (d - 1), c0, []⟩,
        List.replicate x.length true ++ [false] ++ x
          ++ List.replicate (x.length ^ d + d) true ++ [false]⟩ := by
  cases x with
  | nil => simp at hx
  | cons b bs =>
    simp only [List.length_cons]
    set buf : List Bool := List.replicate (bs.length + 1) true ++ [false] ++ (b :: bs) with hbuf
    -- 1) 设置段（一般化）：`oinit x → oQ17`
    have h1 : (odoTM d).orun O (4 * (bs.length + 1) + 7 + d) ((odoTM d).oinit (b :: bs)) =
        ⟨⟨oQ17 d, [cC], c1,
          List.replicate (d - 2) c1 ++ cH :: (odoAll (bs.length + 1) ++ [c0])⟩, buf⟩ := by
      rw [odo_oinit_gen b bs, hbuf]
      have hs := odo_setup_run_gen (d := d) (by omega) O ((odoTM d).toTM.inp b)
        (bs.map (odoTM d).toTM.inp) (odo_inp_ne_c0 b)
        (fun y hy => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy
          exact odo_inp_ne_c0 z)
      rw [odo_map_inp_length] at hs
      rw [odo_map_inp_bitOf_cons] at hs
      exact hs
    -- 2) 复制段
    set C : OCfg (Fin (2 * d + 31)) Γ₅ :=
      ⟨⟨oQ20 d, tickL d (bs.length + 1) 0, c1,
        List.replicate (bs.length + 1 - 1) c1 ++ copyB (bs.length + 1) (d - 1)⟩, buf⟩ with hC
    have h2 : (odoTM d).orun O (odoCopyCost d (bs.length + 1))
        ⟨⟨oQ17 d, [cC], c1,
          List.replicate (d - 2) c1 ++ cH :: (odoAll (bs.length + 1) ++ [c0])⟩, buf⟩ = C := by
      rw [hC]
      exact copySeg_run (by omega) (by omega) O buf
    have hCpad : ocfgPad C = tickCfgJ d (bs.length + 1) 0 (List.replicate d 0) buf := by
      rw [hC]
      exact copySeg_end_pad (by omega) buf
    -- 3) tick 段
    set F : OCfg (Fin (2 * d + 31)) Γ₅ :=
      ⟨⟨oQ26 d, List.replicate (bs.length + 1) cX ++ tickL d (bs.length + 1) (d - 1), c0, []⟩,
        buf ++ List.replicate ((bs.length + 1) ^ d + d) true ++ [false]⟩ with hF
    have h3 : (odoTM d).orun O (tickSum d (bs.length + 1) ((bs.length + 1) ^ d - 1)
          (List.replicate d 0)
        + ((d - 1) * (3 * (bs.length + 1) + 3) + ((bs.length + 1) + (d + 2))))
        (tickCfgJ d (bs.length + 1) 0 (List.replicate d 0) buf) = F := by
      rw [hF]
      exact tick_segment (by omega) (by omega) O buf
    -- 4) `ocfgPad C` 与 `C` 起跑每步只差末端一格
    have h4 : padRel F ((odoTM d).orun O
        (tickSum d (bs.length + 1) ((bs.length + 1) ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * (bs.length + 1) + 3) + ((bs.length + 1) + (d + 2)))) C) := by
      have hp := orun_pad (odoTM d) rfl O
        (tickSum d (bs.length + 1) ((bs.length + 1) ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * (bs.length + 1) + 3) + ((bs.length + 1) + (d + 2)))) C
      rw [hCpad, h3] at hp
      exact hp
    -- 5) `F.right = []` ⇒ 「至多差一格」退化为相等
    have h5 : (odoTM d).orun O
        (tickSum d (bs.length + 1) ((bs.length + 1) ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * (bs.length + 1) + 3) + ((bs.length + 1) + (d + 2)))) C = F := by
      rcases h4 with h | ⟨_, _, _, hr, _⟩
      · exact h.symm
      · rw [hF] at hr
        have hlen := congrArg List.length hr
        simp only [List.length_nil, List.length_append, List.length_singleton] at hlen
        omega
    -- 6) 拼起来
    rw [show 4 * (bs.length + 1) + 7 + d + odoCopyCost d (bs.length + 1)
          + (tickSum d (bs.length + 1) ((bs.length + 1) ^ d - 1) (List.replicate d 0)
            + ((d - 1) * (3 * (bs.length + 1) + 3) + ((bs.length + 1) + (d + 2))))
        = (4 * (bs.length + 1) + 7 + d) + (odoCopyCost d (bs.length + 1)
            + (tickSum d (bs.length + 1) ((bs.length + 1) ^ d - 1) (List.replicate d 0)
              + ((d - 1) * (3 * (bs.length + 1) + 3) + ((bs.length + 1) + (d + 2))))) from by
      ring]
    rw [OTM.orun_add, h1]
    rw [OTM.orun_add, h2, h5, hF]

/-- **出口（任意输入 `x`，`|x| ≥ 2`）**：复合机 `odoTM d ○ codeEmitOTM (codeTail s)` 在
`4|x|+7+d + 复制段 + tickSum + ((d-1)(3|x|+3)+|x|+(d+2)) + 1 + |codeTail s|` 步后停在询问态，
缓冲逐字 `codeQuery s x (|x|^d+d)`。这就是 `PrintsExactQueryAt s (·^d+·)` 的逐点尾巴（任意 `x`）。 -/
theorem printsExactQueryAt_odo {d : ℕ} (hd : 3 ≤ d) (s : SpaceDecider) {x : List Bool}
    (hx : 2 ≤ x.length) :
    ∃ (l' : List Γ₅) (a' : Γ₅) (r' : List Γ₅),
      ((odoTM d).oseq (codeEmitOTM (codeTail s))).orun codeOracle2
          (4 * x.length + 7 + d + odoCopyCost d x.length
            + (tickSum d x.length (x.length ^ d - 1) (List.replicate d 0)
              + ((d - 1) * (3 * x.length + 3) + (x.length + (d + 2))))
            + 1 + (codeTail s).length)
          (((odoTM d).oseq (codeEmitOTM (codeTail s))).oinit x) =
        ⟨⟨((odoTM d).oseq (codeEmitOTM (codeTail s))).ask, l', a', r'⟩,
          codeQuery s x (x.length ^ d + d)⟩ := by
  have hcore : (odoTM d).orun codeOracle2
      (4 * x.length + 7 + d + odoCopyCost d x.length
        + (tickSum d x.length (x.length ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * x.length + 3) + (x.length + (d + 2)))))
      ((odoTM d).oinit x)
      = ⟨⟨oQ26 d, List.replicate x.length cX ++ tickL d x.length (d - 1), c0, []⟩,
          CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length ^ d + d)⟩ := by
    rw [odo_run_gen hd hx]
    simp only [CodeBits.unary, List.append_assoc]
  simpa only using (odo_oseq_query s x _ _ _ _ hcore)

/-- **移动的带宽账（右扫到空白停）**：头进了右边新格子，带宽恰 **+1**。 -/
theorem odoWidth_walkR {Q : Type} (q q' : Q) (l : List Γ₅) (g g' : Γ₅) (W : List Γ₅)
    (buf : List Bool) :
    odoWidth (⟨⟨q', W.reverse ++ g :: l, g', []⟩, buf⟩ : OCfg Q Γ₅)
      = odoWidth (⟨⟨q, l, g, W⟩, buf⟩ : OCfg Q Γ₅) + 1 := by
  simp only [odoWidth, List.length_append, List.length_reverse, List.length_cons,
    List.length_nil]
  ring

/-- **移动不变（左移一格）**：头格进右带，带宽不变（不动新格子）。 -/
theorem odoWidth_move_left {l r : List Γ₅} {a : Γ₅} :
    (a :: l).length + 1 + r.length = l.length + 1 + (a :: r).length := by
  simp only [List.length_cons]
  ring

/-- **整机空间（分段口径，`d ≥ 3`、`n ≥ 2`）**：设置段出口带宽 `d+n+2`、
复制段出口与 tick 段出口带宽都恰 `d(n+2)`，全 `≤ d(n+2)+1`；
tick 段内部（`tickCfgJ` 形态）恰为 `d(n+2)+1`（`tickCfgJ_width`）；
扫描/移动不改变带宽（`odoWidth_walkR` / `odoWidth_move_left`）。 -/
theorem odo_space {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    odoWidth (⟨⟨oQ17 d, [cC], c1,
        List.replicate (d - 2) c1 ++ cH :: (odoAll n ++ [c0])⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ : OCfg (Fin (2 * d + 31)) Γ₅)
      ≤ d * (n + 2) + 1 ∧
    odoWidth (⟨⟨oQ20 d, tickL d n 0, c1,
        List.replicate (n - 1) c1 ++ copyB n (d - 1)⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ : OCfg (Fin (2 * d + 31)) Γ₅)
      ≤ d * (n + 2) + 1 ∧
    odoWidth (⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ : OCfg (Fin (2 * d + 31)) Γ₅)
      ≤ d * (n + 2) + 1 := by
  have hd1 : 1 ≤ d := by omega
  have hd1' : (d - 1) + 1 = d := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h : odoWidth (⟨⟨oQ17 d, [cC], c1,
        List.replicate (d - 2) c1 ++ cH :: (odoAll n ++ [c0])⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ : OCfg (Fin (2 * d + 31)) Γ₅)
        = d + n + 2 := by
      simp only [odoWidth, List.length_singleton, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil, odoAll_length]
      omega
    rw [h]
    nlinarith
  · have h : odoWidth (⟨⟨oQ20 d, tickL d n 0, c1,
        List.replicate (n - 1) c1 ++ copyB n (d - 1)⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ : OCfg (Fin (2 * d + 31)) Γ₅)
        = d * (n + 2) := by
      simp only [odoWidth, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil]
      rw [tickL_length hd1 0, copyB_length]
      simp only [Nat.zero_mul, Nat.add_zero]
      have hn1 : (n - 1) + 1 = n := by omega
      nlinarith
    rw [h]
    omega
  · have h : odoWidth (⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
        List.replicate n true ++ [false] ++ List.replicate n true⟩ : OCfg (Fin (2 * d + 31)) Γ₅)
        = d * (n + 2) + 1 := by
      simp only [odoWidth, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil]
      rw [tickL_length hd1 (d - 1)]
      have hn1 : (n - 1) + 1 = n := by omega
      nlinarith
    rw [h]

end PvsNP
