import PvsNP.ExactPrinter
import PvsNP.CodeEmit
import PvsNP.CountedChainFin
import PvsNP.OCatGood

/-!
# L15b：精确 `n^d + d` 块的 `d = 1` 切片（`PrintsExactQuery` 无条件版）

`ExactPrinter.lean` 把 B 路线压成一句话：缺一台把 `x` 变成「长度正好 `|x|^d + d` 的
连续非空白块」的机器。本文件给出 **`d = 1`** 的完整实现（`d ≥ 2` 不在本棒）。

## 机器（`exactBlockCore`，状态 `Fin 23`）

不用链（链的 pad 段只有 `≥ n^d`）、不用乘法机、不用复制块。整台机器就干一件事：
在带子上**扫三遍**位块、逐格往缓冲里发一位：

| 段 | 状态 | 动作 | 步数 | 缓冲增 |
|---|---|---|---|---|
| 检查/第一遍 | `0,1` | 右走，每格发 `true`；撞空白发 `false` | `n+1` | `1^n 0` |
| 回卷① | `2,3` | 左走回块左（不发位） | `n+2` | — |
| 第二遍 | `4,5` | 右走，每格发 `bitOf`（= 照抄 `x`） | `n+2` | `x` |
| 回卷② | `6,7` | 左走回块左 | `n+2` | — |
| 第三遍 | `8,9,10` | 右走，每格发 `true`；再补一个 `true` + 一个 `false` | `n+3` | `1^{n+1} 0` |

合计 `5n + 10` 步，缓冲 `1^n 0 ++ x ++ 1^{n+1} 0`；再接 `codeEmitOTM (codeTail s)`
（`CodeEmit.codeEmit_run`，`|C|` 步）⇒ **`codeQuery s x (|x| + 1)`**。
`x = []` 走守卫支（状态 `12,13` + 常数延迟 `14..20`），恰好也是 `10` 步、
缓冲 `1^0 0 ++ 1^1 0`，所以总步数对 `n` 是**同一个**多项式 `5n + |C| + 11`。

## 交付

1. `exactBlockCore` + `exactBlockOTM`（`core ▸ codeEmit`）+ `exactBlockFin`（重标定到 `Fin`）
2. 逐段 run 引理：`A_run` `B_run` `C_run` `D_run` `E_run`（对左/右表归纳）
3. `core_run_cons` / `core_run_nil` / `exactBlock_run`
4. `exactBlock_prints : PrintsExactQueryAt s (fun n => n + 1)`
5. `printsExactQuery_of_one : s.d = 1 → PrintsExactQuery s`
6. `exactQueryPrinter_of_one` / `pspace_subset_oracleP_codeOracle2_d1`（**无条件**：前提只有 `s.d = 1`）

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP

open Polynomial

/-! ## §1 核机器（`Fin 23`，`Γ₅`）

状态表（`0..10` 主路径，`11` 询问，`12..20` 空输入支，`21/22` 停机）：

```
0  检查：非空 → 1（右移、发 true）；空 → 12（发 false）
1  第一遍扫描：非空 → 1（右移、发 true）；空 → 2（发 false）
2  回卷①起步：（左移，不发）
3  回卷①扫描：非空 → 3（左移）；空 → 4
4  第二遍起步：（右移，不发）
5  第二遍扫描：非空 → 5（右移、发 bitOf）；空 → 6
6  回卷②起步：（左移，不发）
7  回卷②扫描：非空 → 7（左移）；空 → 8
8  第三遍起步：（右移，不发）
9  第三遍扫描：非空 → 9（右移、发 true）；空 → 10（发 true）
10 尾部 `false` → 11（询问）
11 询问态  ask
12 空输入：发 true → 13
13 空输入：发 false → 14
14..19 常数延迟（`stay`、不发）
20 延迟最后一步 → 11
21/22 接受 / 拒绝
```
-/

/-- **精确块核机器**（`d = 1` 的 `unary` 段）。 -/
def exactBlockCore : OTM (Fin 23) Γ₅ where
  start := ⟨0, by decide⟩
  accept := ⟨21, by decide⟩
  reject := ⟨22, by decide⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  ask := ⟨11, by decide⟩
  yes := ⟨21, by decide⟩
  no := ⟨22, by decide⟩
  wr := fun q g =>
    if q.val = 0 then (if g = (0 : Γ₅) then some false else some true)
    else if q.val = 1 then (if g = (0 : Γ₅) then some false else some true)
    else if q.val = 5 then (if g = (0 : Γ₅) then none else some (bitOf g))
    else if q.val = 9 then some true
    else if q.val = 10 then some false
    else if q.val = 12 then some true
    else if q.val = 13 then some false
    else none
  δ := fun q g =>
    if q.val = 0 then
      (if g = (0 : Γ₅) then (⟨12, by decide⟩, g, Dir.stay)
       else (⟨1, by decide⟩, g, Dir.right))
    else if q.val = 1 then
      (if g = (0 : Γ₅) then (⟨2, by decide⟩, g, Dir.stay)
       else (⟨1, by decide⟩, g, Dir.right))
    else if q.val = 2 then (⟨3, by decide⟩, g, Dir.left)
    else if q.val = 3 then
      (if g = (0 : Γ₅) then (⟨4, by decide⟩, g, Dir.stay)
       else (⟨3, by decide⟩, g, Dir.left))
    else if q.val = 4 then (⟨5, by decide⟩, g, Dir.right)
    else if q.val = 5 then
      (if g = (0 : Γ₅) then (⟨6, by decide⟩, g, Dir.stay)
       else (⟨5, by decide⟩, g, Dir.right))
    else if q.val = 6 then (⟨7, by decide⟩, g, Dir.left)
    else if q.val = 7 then
      (if g = (0 : Γ₅) then (⟨8, by decide⟩, g, Dir.stay)
       else (⟨7, by decide⟩, g, Dir.left))
    else if q.val = 8 then (⟨9, by decide⟩, g, Dir.right)
    else if q.val = 9 then
      (if g = (0 : Γ₅) then (⟨10, by decide⟩, g, Dir.stay)
       else (⟨9, by decide⟩, g, Dir.right))
    else if q.val = 10 then (⟨11, by decide⟩, g, Dir.stay)
    else if q.val = 12 then (⟨13, by decide⟩, g, Dir.stay)
    else if q.val = 13 then (⟨14, by decide⟩, g, Dir.stay)
    else if q.val = 14 then (⟨15, by decide⟩, g, Dir.stay)
    else if q.val = 15 then (⟨16, by decide⟩, g, Dir.stay)
    else if q.val = 16 then (⟨17, by decide⟩, g, Dir.stay)
    else if q.val = 17 then (⟨18, by decide⟩, g, Dir.stay)
    else if q.val = 18 then (⟨19, by decide⟩, g, Dir.stay)
    else if q.val = 19 then (⟨20, by decide⟩, g, Dir.stay)
    else if q.val = 20 then (⟨11, by decide⟩, g, Dir.stay)
    else (q, g, Dir.stay)

/-! ## §2 停机 / 询问态的小事实 -/

theorem core_not_halted (k : ℕ) (hk : k < 21) (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    ¬ exactBlockCore.halted (⟨⟨k, by omega⟩, l, g, r⟩ : Cfg (Fin 23) Γ₅) := by
  intro h
  rcases h with h | h
  · have h2 := congrArg Fin.val h
    rw [show (@Fin.val 23 ⟨k, by omega⟩) = k from rfl] at h2
    have h3 : (exactBlockCore.accept : Fin 23).val = 21 := rfl
    rw [h3] at h2
    omega
  · have h2 := congrArg Fin.val h
    rw [show (@Fin.val 23 ⟨k, by omega⟩) = k from rfl] at h2
    have h3 : (exactBlockCore.reject : Fin 23).val = 22 := rfl
    rw [h3] at h2
    omega

theorem core_ask_val : (exactBlockCore.ask : Fin 23).val = 11 := rfl

theorem core_not_ask (k : ℕ) (hk : k < 23) (hne : k ≠ 11) :
    (⟨k, by omega⟩ : Fin 23) ≠ exactBlockCore.ask := by
  intro h
  have hv := congrArg Fin.val h
  rw [show (@Fin.val 23 ⟨k, by omega⟩) = k from rfl, core_ask_val] at hv
  exact hne hv

/-! ## §3 单步分解：`orun 1` = `plain` = 按 `δ` 走一步 -/

/-- 没停机、不在询问态 ⇒ 一步就是 `plain`。 -/
theorem core_plain_step {A : List Bool → Bool} {k : ℕ} (hk : k < 21) (hne : k ≠ 11)
    (l : List Γ₅) (g : Γ₅) (r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      exactBlockCore.plain (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) := by
  have hnh := core_not_halted k hk l g r
  have hna := core_not_ask k (by omega) hne
  show exactBlockCore.ostep A (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) = _
  unfold OTM.ostep
  rw [if_neg hnh]
  split_ifs with h2
  · exact absurd h2 hna
  · rfl

/-- 一步的带子动作 = 按 `δ` 三项走 `move`。 -/
theorem core_move_step {k k' : ℕ} (hk : k < 21) (hk' : k' < 23) {g : Γ₅} {d : Dir}
    (hδ : exactBlockCore.δ (⟨k, by omega⟩ : Fin 23) g = (⟨k', by omega⟩, g, d))
    (l : List Γ₅) (r : List Γ₅) :
    exactBlockCore.toTM.step (⟨⟨k, by omega⟩, l, g, r⟩ : Cfg (Fin 23) Γ₅)
      = exactBlockCore.toTM.move ⟨k', by omega⟩ l g r d := by
  have hnh := core_not_halted k hk l g r
  rw [TM.step, if_neg hnh, hδ]

theorem core_blank : (exactBlockCore.blank : Γ₅) = 0 := rfl

theorem core_move_stay {k' : ℕ} (hk' : k' < 23) (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    exactBlockCore.toTM.move (⟨k', by omega⟩ : Fin 23) l g r Dir.stay
      = ⟨⟨k', by omega⟩, l, g, r⟩ := rfl

theorem core_move_right {k' : ℕ} (hk' : k' < 23) (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    exactBlockCore.toTM.move (⟨k', by omega⟩ : Fin 23) l g r Dir.right
      = ⟨⟨k', by omega⟩, g :: l, r.headD 0, r.tail⟩ := by
  cases r <;> first | rfl | (rw [core_blank]; rfl)

theorem core_move_left {k' : ℕ} (hk' : k' < 23) (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    exactBlockCore.toTM.move (⟨k', by omega⟩ : Fin 23) l g r Dir.left
      = ⟨⟨k', by omega⟩, l.tail, l.headD 0, g :: r⟩ := by
  cases l <;> first | rfl | (rw [core_blank]; rfl)

/-! ## §3b 三种「单步」模板（右移 / 左移 / 不动） -/

theorem core_step_right {A : List Bool → Bool} {k k' : ℕ} (hk : k < 21) (hne : k ≠ 11)
    (hk' : k' < 23) {g : Γ₅} {o : Option Bool}
    (hδ : exactBlockCore.δ (⟨k, by omega⟩ : Fin 23) g = (⟨k', by omega⟩, g, Dir.right))
    (hwr : exactBlockCore.wr (⟨k, by omega⟩ : Fin 23) g = o)
    (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨k', by omega⟩, g :: l, r.headD 0, r.tail⟩, pre ++ o.toList⟩ := by
  rw [core_plain_step (A := A) hk hne]
  simp only [OTM.plain]
  rw [core_move_step (k := k) (k' := k') hk hk' hδ, core_move_right hk', hwr]

theorem core_step_left {A : List Bool → Bool} {k k' : ℕ} (hk : k < 21) (hne : k ≠ 11)
    (hk' : k' < 23) {g : Γ₅} {o : Option Bool}
    (hδ : exactBlockCore.δ (⟨k, by omega⟩ : Fin 23) g = (⟨k', by omega⟩, g, Dir.left))
    (hwr : exactBlockCore.wr (⟨k, by omega⟩ : Fin 23) g = o)
    (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨k', by omega⟩, l.tail, l.headD 0, g :: r⟩, pre ++ o.toList⟩ := by
  rw [core_plain_step (A := A) hk hne]
  simp only [OTM.plain]
  rw [core_move_step (k := k) (k' := k') hk hk' hδ, core_move_left hk', hwr]

theorem core_step_stay {A : List Bool → Bool} {k k' : ℕ} (hk : k < 21) (hne : k ≠ 11)
    (hk' : k' < 23) {g : Γ₅} {o : Option Bool}
    (hδ : exactBlockCore.δ (⟨k, by omega⟩ : Fin 23) g = (⟨k', by omega⟩, g, Dir.stay))
    (hwr : exactBlockCore.wr (⟨k, by omega⟩ : Fin 23) g = o)
    (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨k', by omega⟩, l, g, r⟩, pre ++ o.toList⟩ := by
  rw [core_plain_step (A := A) hk hne]
  simp only [OTM.plain]
  rw [core_move_step (k := k) (k' := k') hk hk' hδ, core_move_stay hk', hwr]

/-! ## §4 转移表 / 发射表的具体形状（`rfl` 级） -/

theorem core_δ_0 (g : Γ₅) : exactBlockCore.δ (⟨0, by decide⟩ : Fin 23) g
    = (if g = (0 : Γ₅) then (⟨12, by decide⟩, g, Dir.stay)
       else (⟨1, by decide⟩, g, Dir.right)) := rfl

theorem core_δ_1 (g : Γ₅) : exactBlockCore.δ (⟨1, by decide⟩ : Fin 23) g
    = (if g = (0 : Γ₅) then (⟨2, by decide⟩, g, Dir.stay)
       else (⟨1, by decide⟩, g, Dir.right)) := rfl

theorem core_δ_2 (g : Γ₅) : exactBlockCore.δ (⟨2, by decide⟩ : Fin 23) g
    = (⟨3, by decide⟩, g, Dir.left) := rfl

theorem core_δ_3 (g : Γ₅) : exactBlockCore.δ (⟨3, by decide⟩ : Fin 23) g
    = (if g = (0 : Γ₅) then (⟨4, by decide⟩, g, Dir.stay)
       else (⟨3, by decide⟩, g, Dir.left)) := rfl

theorem core_δ_4 (g : Γ₅) : exactBlockCore.δ (⟨4, by decide⟩ : Fin 23) g
    = (⟨5, by decide⟩, g, Dir.right) := rfl

theorem core_δ_5 (g : Γ₅) : exactBlockCore.δ (⟨5, by decide⟩ : Fin 23) g
    = (if g = (0 : Γ₅) then (⟨6, by decide⟩, g, Dir.stay)
       else (⟨5, by decide⟩, g, Dir.right)) := rfl

theorem core_δ_6 (g : Γ₅) : exactBlockCore.δ (⟨6, by decide⟩ : Fin 23) g
    = (⟨7, by decide⟩, g, Dir.left) := rfl

theorem core_δ_7 (g : Γ₅) : exactBlockCore.δ (⟨7, by decide⟩ : Fin 23) g
    = (if g = (0 : Γ₅) then (⟨8, by decide⟩, g, Dir.stay)
       else (⟨7, by decide⟩, g, Dir.left)) := rfl

theorem core_δ_8 (g : Γ₅) : exactBlockCore.δ (⟨8, by decide⟩ : Fin 23) g
    = (⟨9, by decide⟩, g, Dir.right) := rfl

theorem core_δ_9 (g : Γ₅) : exactBlockCore.δ (⟨9, by decide⟩ : Fin 23) g
    = (if g = (0 : Γ₅) then (⟨10, by decide⟩, g, Dir.stay)
       else (⟨9, by decide⟩, g, Dir.right)) := rfl

theorem core_δ_10 (g : Γ₅) : exactBlockCore.δ (⟨10, by decide⟩ : Fin 23) g
    = (⟨11, by decide⟩, g, Dir.stay) := rfl

theorem core_δ_12 (g : Γ₅) : exactBlockCore.δ (⟨12, by decide⟩ : Fin 23) g
    = (⟨13, by decide⟩, g, Dir.stay) := rfl

theorem core_δ_13 (g : Γ₅) : exactBlockCore.δ (⟨13, by decide⟩ : Fin 23) g
    = (⟨14, by decide⟩, g, Dir.stay) := rfl

theorem core_δ_14 (g : Γ₅) : exactBlockCore.δ (⟨14, by decide⟩ : Fin 23) g
    = (⟨15, by decide⟩, g, Dir.stay) := rfl

theorem core_δ_15 (g : Γ₅) : exactBlockCore.δ (⟨15, by decide⟩ : Fin 23) g
    = (⟨16, by decide⟩, g, Dir.stay) := rfl

theorem core_δ_16 (g : Γ₅) : exactBlockCore.δ (⟨16, by decide⟩ : Fin 23) g
    = (⟨17, by decide⟩, g, Dir.stay) := rfl

theorem core_δ_17 (g : Γ₅) : exactBlockCore.δ (⟨17, by decide⟩ : Fin 23) g
    = (⟨18, by decide⟩, g, Dir.stay) := rfl

theorem core_δ_18 (g : Γ₅) : exactBlockCore.δ (⟨18, by decide⟩ : Fin 23) g
    = (⟨19, by decide⟩, g, Dir.stay) := rfl

theorem core_δ_19 (g : Γ₅) : exactBlockCore.δ (⟨19, by decide⟩ : Fin 23) g
    = (⟨20, by decide⟩, g, Dir.stay) := rfl

theorem core_δ_20 (g : Γ₅) : exactBlockCore.δ (⟨20, by decide⟩ : Fin 23) g
    = (⟨11, by decide⟩, g, Dir.stay) := rfl

theorem core_w_0 (g : Γ₅) : exactBlockCore.wr (⟨0, by decide⟩ : Fin 23) g
    = (if g = (0 : Γ₅) then some false else some true) := rfl

theorem core_w_1 (g : Γ₅) : exactBlockCore.wr (⟨1, by decide⟩ : Fin 23) g
    = (if g = (0 : Γ₅) then some false else some true) := rfl

theorem core_w_2 (g : Γ₅) : exactBlockCore.wr (⟨2, by decide⟩ : Fin 23) g = none := rfl

theorem core_w_3 (g : Γ₅) : exactBlockCore.wr (⟨3, by decide⟩ : Fin 23) g = none := rfl

theorem core_w_4 (g : Γ₅) : exactBlockCore.wr (⟨4, by decide⟩ : Fin 23) g = none := rfl

theorem core_w_5 (g : Γ₅) : exactBlockCore.wr (⟨5, by decide⟩ : Fin 23) g
    = (if g = (0 : Γ₅) then none else some (bitOf g)) := rfl

theorem core_w_6 (g : Γ₅) : exactBlockCore.wr (⟨6, by decide⟩ : Fin 23) g = none := rfl

theorem core_w_7 (g : Γ₅) : exactBlockCore.wr (⟨7, by decide⟩ : Fin 23) g = none := rfl

theorem core_w_8 (g : Γ₅) : exactBlockCore.wr (⟨8, by decide⟩ : Fin 23) g = none := rfl

theorem core_w_9 (g : Γ₅) : exactBlockCore.wr (⟨9, by decide⟩ : Fin 23) g = some true := rfl

theorem core_w_10 (g : Γ₅) : exactBlockCore.wr (⟨10, by decide⟩ : Fin 23) g = some false := rfl

theorem core_w_12 (g : Γ₅) : exactBlockCore.wr (⟨12, by decide⟩ : Fin 23) g = some true := rfl

theorem core_w_13 (g : Γ₅) : exactBlockCore.wr (⟨13, by decide⟩ : Fin 23) g = some false := rfl

theorem core_w_14 (g : Γ₅) : exactBlockCore.wr (⟨14, by decide⟩ : Fin 23) g = none := rfl
theorem core_w_15 (g : Γ₅) : exactBlockCore.wr (⟨15, by decide⟩ : Fin 23) g = none := rfl
theorem core_w_16 (g : Γ₅) : exactBlockCore.wr (⟨16, by decide⟩ : Fin 23) g = none := rfl
theorem core_w_17 (g : Γ₅) : exactBlockCore.wr (⟨17, by decide⟩ : Fin 23) g = none := rfl
theorem core_w_18 (g : Γ₅) : exactBlockCore.wr (⟨18, by decide⟩ : Fin 23) g = none := rfl
theorem core_w_19 (g : Γ₅) : exactBlockCore.wr (⟨19, by decide⟩ : Fin 23) g = none := rfl
theorem core_w_20 (g : Γ₅) : exactBlockCore.wr (⟨20, by decide⟩ : Fin 23) g = none := rfl

/-! ## §5 逐格单步引理 -/

theorem core_check_right {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨0, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨1, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre ++ [true]⟩ := by
  rw [core_step_right (k := 0) (k' := 1) (by decide) (by decide) (by decide)
    (o := some true) (by rw [core_δ_0, if_neg hg]) (by rw [core_w_0, if_neg hg])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_check_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨0, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨12, by decide⟩, l, 0, r⟩, pre ++ [false]⟩ := by
  rw [core_step_stay (k := 0) (k' := 12) (by decide) (by decide) (by decide)
    (o := some false) (by rw [core_δ_0, if_pos rfl]) (by rw [core_w_0, if_pos rfl])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_A_right {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨1, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨1, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre ++ [true]⟩ := by
  rw [core_step_right (k := 1) (k' := 1) (by decide) (by decide) (by decide)
    (o := some true) (by rw [core_δ_1, if_neg hg]) (by rw [core_w_1, if_neg hg])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_A_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨1, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨2, by decide⟩, l, 0, r⟩, pre ++ [false]⟩ := by
  rw [core_step_stay (k := 1) (k' := 2) (by decide) (by decide) (by decide)
    (o := some false) (by rw [core_δ_1, if_pos rfl]) (by rw [core_w_1, if_pos rfl])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_B_kick {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨2, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨3, by decide⟩, l.tail, l.headD 0, g :: r⟩, pre⟩ := by
  rw [core_step_left (k := 2) (k' := 3) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_2]) (by rw [core_w_2])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_B_left {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨3, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨3, by decide⟩, l.tail, l.headD 0, g :: r⟩, pre⟩ := by
  rw [core_step_left (k := 3) (k' := 3) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_3, if_neg hg]) (by rw [core_w_3])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_B_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨3, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨4, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 3) (k' := 4) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_3, if_pos rfl]) (by rw [core_w_3])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_C_kick {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨4, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨5, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre⟩ := by
  rw [core_step_right (k := 4) (k' := 5) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_4]) (by rw [core_w_4])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_C_right {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨5, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨5, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre ++ [bitOf g]⟩ := by
  rw [core_step_right (k := 5) (k' := 5) (by decide) (by decide) (by decide)
    (o := some (bitOf g)) (by rw [core_δ_5, if_neg hg]) (by rw [core_w_5, if_neg hg])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_C_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨5, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨6, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 5) (k' := 6) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_5, if_pos rfl]) (by rw [core_w_5, if_pos rfl])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_D_kick {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨6, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨7, by decide⟩, l.tail, l.headD 0, g :: r⟩, pre⟩ := by
  rw [core_step_left (k := 6) (k' := 7) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_6]) (by rw [core_w_6])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_D_left {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨7, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨7, by decide⟩, l.tail, l.headD 0, g :: r⟩, pre⟩ := by
  rw [core_step_left (k := 7) (k' := 7) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_7, if_neg hg]) (by rw [core_w_7])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_D_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨7, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨8, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 7) (k' := 8) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_7, if_pos rfl]) (by rw [core_w_7])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_E_kick {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨8, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨9, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre⟩ := by
  rw [core_step_right (k := 8) (k' := 9) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_8]) (by rw [core_w_8])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_E_right {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨9, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨9, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre ++ [true]⟩ := by
  rw [core_step_right (k := 9) (k' := 9) (by decide) (by decide) (by decide)
    (o := some true) (by rw [core_δ_9, if_neg hg]) (by rw [core_w_9])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_E_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨9, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨10, by decide⟩, l, 0, r⟩, pre ++ [true]⟩ := by
  rw [core_step_stay (k := 9) (k' := 10) (by decide) (by decide) (by decide)
    (o := some true) (by rw [core_δ_9, if_pos rfl]) (by rw [core_w_9])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_E_term {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨10, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨11, by decide⟩, l, g, r⟩, pre ++ [false]⟩ := by
  rw [core_step_stay (k := 10) (k' := 11) (by decide) (by decide) (by decide)
    (o := some false) (by rw [core_δ_10]) (by rw [core_w_10])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_n1 {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨12, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨13, by decide⟩, l, g, r⟩, pre ++ [true]⟩ := by
  rw [core_step_stay (k := 12) (k' := 13) (by decide) (by decide) (by decide)
    (o := some true) (by rw [core_δ_12]) (by rw [core_w_12])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem core_n2 {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨13, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨14, by decide⟩, l, g, r⟩, pre ++ [false]⟩ := by
  rw [core_step_stay (k := 13) (k' := 14) (by decide) (by decide) (by decide)
    (o := some false) (by rw [core_δ_13]) (by rw [core_w_13])]
  simp [TM.move, Option.toList_none, Option.toList_some]

/-! ## §6 常数延迟（7 步，`stay` 且不发位） -/

theorem core_d14 {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨14, by decide⟩, l, 0, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨15, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 14) (k' := 15) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_14]) (by rw [core_w_14])]
  simp [Option.toList_none]

theorem core_d15 {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨15, by decide⟩, l, 0, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨16, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 15) (k' := 16) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_15]) (by rw [core_w_15])]
  simp [Option.toList_none]

theorem core_d16 {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨16, by decide⟩, l, 0, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨17, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 16) (k' := 17) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_16]) (by rw [core_w_16])]
  simp [Option.toList_none]

theorem core_d17 {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨17, by decide⟩, l, 0, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨18, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 17) (k' := 18) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_17]) (by rw [core_w_17])]
  simp [Option.toList_none]

theorem core_d18 {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨18, by decide⟩, l, 0, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨19, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 18) (k' := 19) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_18]) (by rw [core_w_18])]
  simp [Option.toList_none]

theorem core_d19 {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨19, by decide⟩, l, 0, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨20, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 19) (k' := 20) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_19]) (by rw [core_w_19])]
  simp [Option.toList_none]

theorem core_d20 {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 1 (⟨⟨⟨20, by decide⟩, l, 0, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨11, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [core_step_stay (k := 20) (k' := 11) (by decide) (by decide) (by decide)
    (o := none) (by rw [core_δ_20]) (by rw [core_w_20])]
  simp [Option.toList_none]

/-- 拼接两个独立 run。 -/
theorem core_run_add {A : List Bool → Bool} {a b : ℕ} {c c' c'' : OCfg (Fin 23) Γ₅}
    (h1 : exactBlockCore.orun A a c = c') (h2 : exactBlockCore.orun A b c' = c'') :
    exactBlockCore.orun A (a + b) c = c'' := by
  rw [OTM.orun_add, h1, h2]

/-- **常数延迟 7 步**：`14 → 11`，带子与缓冲都不动。 -/
theorem core_delay {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    exactBlockCore.orun A 7 (⟨⟨⟨14, by decide⟩, l, 0, r⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨11, by decide⟩, l, 0, r⟩, pre⟩ := by
  have h1 := core_d14 (A := A) l r pre
  have h2 := core_run_add h1 (core_d15 (A := A) l r pre)
  have h3 := core_run_add h2 (core_d16 (A := A) l r pre)
  have h4 := core_run_add h3 (core_d17 (A := A) l r pre)
  have h5 := core_run_add h4 (core_d18 (A := A) l r pre)
  have h6 := core_run_add h5 (core_d19 (A := A) l r pre)
  have h7 := core_run_add h6 (core_d20 (A := A) l r pre)
  exact h7

/-! ## §7 逐段 run 引理（对左/右表归纳） -/

/-- `l.map (fun _ => true) = replicate l.length true`（最后一步换回 `replicate`）。 -/
theorem map_true_eq_replicate : ∀ (l : List Γ₅), l.map (fun _ => true) = List.replicate l.length true
  | [] => rfl
  | _ :: t => by
    rw [List.map_cons, map_true_eq_replicate t, List.length_cons, List.replicate_succ]

/-- **第一遍**：读头在块内（`g :: t`）→ 右走每格发 `true`，撞空白发 `false`。 -/
theorem A_run (A : List Bool → Bool) :
    ∀ (g : Γ₅) (t : List Γ₅), g ≠ 0 → (∀ x ∈ t, x ≠ 0) →
      ∀ (l : List Γ₅) (pre : List Bool),
      exactBlockCore.orun A (t.length + 2)
          (⟨⟨⟨1, by decide⟩, l, g, t⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
        ⟨⟨⟨2, by decide⟩, (g :: t).reverse ++ l, 0, []⟩,
          pre ++ (g :: t).map (fun _ => true) ++ [false]⟩
  | g, [], hg, _, l, pre => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from rfl, OTM.orun_add,
      core_A_right (g := g) hg (l := l) (r := ([] : List Γ₅))]
    rw [show (([].headD (0 : Γ₅)) : Γ₅) = 0 from rfl, show ([].tail : List Γ₅) = [] from rfl]
    rw [core_A_blank]
    first | rfl | simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.reverse_nil]
  | g, a :: t', hg, htn, l, pre => by
    rw [show (a :: t').length + 2 = 1 + (t'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add, core_A_right (g := g) hg (l := l) (r := a :: t')]
    rw [show ((a :: t').headD (0 : Γ₅)) = a from rfl, show (a :: t').tail = t' from rfl]
    rw [A_run A a t' (htn a (by simp)) (fun x hx => htn x (by simp [hx])) (g :: l) (pre ++ [true])]
    first | rfl | simp only [List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append, List.reverse_nil]

/-- **回卷①**：读头右侧空、左侧整块非空白 → 一路左走，撞空白后停（不发位）。 -/
theorem B_run (A : List Bool → Bool) :
    ∀ (g : Γ₅) (l : List Γ₅), g ≠ 0 → (∀ x ∈ l, x ≠ 0) → ∀ (R : List Γ₅) (pre : List Bool),
      exactBlockCore.orun A (l.length + 2)
          (⟨⟨⟨3, by decide⟩, l, g, R⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
        ⟨⟨⟨4, by decide⟩, [], 0, (g :: l).reverse ++ R⟩, pre⟩
  | g, [], hg, _, R, pre => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from rfl, OTM.orun_add,
      core_B_left (g := g) hg (l := ([] : List Γ₅)) (r := R)]
    rw [show ([].tail : List Γ₅) = [] from rfl, show (([].headD (0 : Γ₅)) : Γ₅) = 0 from rfl]
    rw [core_B_blank]
    rfl
  | g, a :: l', hg, hl, R, pre => by
    rw [show (a :: l').length + 2 = 1 + (l'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add, core_B_left (g := g) hg (l := a :: l') (r := R)]
    rw [show ((a :: l').headD (0 : Γ₅)) = a from rfl, show (a :: l').tail = l' from rfl]
    rw [B_run A a l' (hl a (by simp)) (fun x hx => hl x (by simp [hx])) (g :: R) pre]
    first | rfl | simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.reverse_nil]

/-- **第二遍**：右表是 `r ++ 0 :: rest`（`r` 非空白）→ 右走逐格发 `bitOf`。 -/
theorem C_run (A : List Bool → Bool) :
    ∀ (g : Γ₅) (r : List Γ₅), g ≠ 0 → (∀ x ∈ r, x ≠ 0) →
      ∀ (l : List Γ₅) (rest : List Γ₅) (pre : List Bool),
      exactBlockCore.orun A (r.length + 2)
          (⟨⟨⟨5, by decide⟩, l, g, r ++ 0 :: rest⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
        ⟨⟨⟨6, by decide⟩, r.reverse ++ g :: l, 0, rest⟩, pre ++ (g :: r).map bitOf⟩
  | g, [], hg, _, l, rest, pre => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from rfl, OTM.orun_add, List.nil_append,
      core_C_right (g := g) hg (l := l) (r := 0 :: rest)]
    rw [show (((0 : Γ₅) :: rest).headD (0 : Γ₅)) = 0 from rfl,
      show ((0 : Γ₅) :: rest).tail = rest from rfl]
    rw [core_C_blank]
    rfl
  | g, a :: r', hg, hr, l, rest, pre => by
    rw [show (a :: r').length + 2 = 1 + (r'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add, core_C_right (g := g) hg (l := l) (r := a :: r' ++ 0 :: rest)]
    rw [show (((a :: r' ++ 0 :: rest).headD (0 : Γ₅))) = a from rfl,
      show (a :: r' ++ 0 :: rest).tail = r' ++ 0 :: rest from rfl]
    rw [C_run A a r' (hr a (by simp)) (fun x hx => hr x (by simp [hx]))
      (g :: l) rest (pre ++ [bitOf g])]
    first | rfl | simp only [List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append, List.reverse_nil]

/-- **回卷②**：左侧 `l ++ 0 :: rest`（`l` 非空白）→ 左走回块左。 -/
theorem D_run (A : List Bool → Bool) :
    ∀ (g : Γ₅) (l : List Γ₅), g ≠ 0 → (∀ x ∈ l, x ≠ 0) →
      ∀ (rest : List Γ₅) (R : List Γ₅) (pre : List Bool),
      exactBlockCore.orun A (l.length + 2)
          (⟨⟨⟨7, by decide⟩, l ++ 0 :: rest, g, R⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
        ⟨⟨⟨8, by decide⟩, rest, 0, (g :: l).reverse ++ R⟩, pre⟩
  | g, [], hg, _, rest, R, pre => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from rfl, OTM.orun_add, List.nil_append,
      core_D_left (g := g) hg (l := 0 :: rest) (r := R)]
    rw [show (((0 : Γ₅) :: rest).headD (0 : Γ₅)) = 0 from rfl,
      show ((0 : Γ₅) :: rest).tail = rest from rfl]
    rw [core_D_blank]
    rfl
  | g, a :: l', hg, hl, rest, R, pre => by
    rw [show (a :: l').length + 2 = 1 + (l'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add, core_D_left (g := g) hg (l := a :: l' ++ 0 :: rest) (r := R)]
    rw [show (((a :: l' ++ 0 :: rest).headD (0 : Γ₅))) = a from rfl,
      show (a :: l' ++ 0 :: rest).tail = l' ++ 0 :: rest from rfl]
    rw [D_run A a l' (hl a (by simp)) (fun x hx => hl x (by simp [hx])) rest (g :: R) pre]
    first | rfl | simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.reverse_nil]

/-- **第三遍**：右表 `r ++ 0 :: rest` → 右走每格发 `true`，撞空白再补一个 `true`。 -/
theorem E_run (A : List Bool → Bool) :
    ∀ (g : Γ₅) (r : List Γ₅), g ≠ 0 → (∀ x ∈ r, x ≠ 0) →
      ∀ (l : List Γ₅) (rest : List Γ₅) (pre : List Bool),
      exactBlockCore.orun A (r.length + 2)
          (⟨⟨⟨9, by decide⟩, l, g, r ++ 0 :: rest⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
        ⟨⟨⟨10, by decide⟩, r.reverse ++ g :: l, 0, rest⟩,
          pre ++ (g :: r).map (fun _ => true) ++ [true]⟩
  | g, [], hg, _, l, rest, pre => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from rfl, OTM.orun_add, List.nil_append,
      core_E_right (g := g) hg (l := l) (r := 0 :: rest)]
    rw [show (((0 : Γ₅) :: rest).headD (0 : Γ₅)) = 0 from rfl,
      show ((0 : Γ₅) :: rest).tail = rest from rfl]
    rw [core_E_blank]
    first | rfl | simp only [List.map_cons, List.map_nil, List.reverse_nil, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append, List.reverse_nil]
  | g, a :: r', hg, hr, l, rest, pre => by
    rw [show (a :: r').length + 2 = 1 + (r'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add, core_E_right (g := g) hg (l := l) (r := a :: r' ++ 0 :: rest)]
    rw [show (((a :: r' ++ 0 :: rest).headD (0 : Γ₅))) = a from rfl,
      show (a :: r' ++ 0 :: rest).tail = r' ++ 0 :: rest from rfl]
    rw [E_run A a r' (hr a (by simp)) (fun x hx => hr x (by simp [hx]))
      (g :: l) rest (pre ++ [true])]
    first | rfl | simp only [List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append, List.reverse_nil]

end PvsNP
