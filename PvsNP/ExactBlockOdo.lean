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
    if h : q.val < 30 then constD d q.val g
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

end PvsNP
