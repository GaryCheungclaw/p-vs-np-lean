import PvsNP.ExactPrinter
import PvsNP.CodeEmit
import PvsNP.CountedChainFin
import PvsNP.OCatGood
import PvsNP.RunSafe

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

/-! ## §8 整段 core 的 run（非空 / 空输入）

`core_tail_run` 从「A 段落点」`⟨2, L, 0, []⟩` 起把 B/C/D/E 四段串完：
`L` 是左带上**倒序**的块（最近格在前），`L.reverse` 是带上的正序块。

四段的步数：`B = |L.tail| + 2`、`C = |L.reverse.tail| + 2`、`D = |L.tail| + 2`、
`E = |L.reverse.tail| + 2 + 1`，加上四次 kick 各 1 步 ⇒ `4|L| + 9`。 -/

/-- `(a ++ b).headD d = a.headD d`（`a` 非空）。 -/
theorem core_headD_append {α : Type} (d : α) (a b : List α) (h : a ≠ []) :
    (a ++ b).headD d = a.headD d := by
  cases a with
  | nil => exact absurd rfl h
  | cons x t => rfl

/-- `(a ++ b).tail = a.tail ++ b`（`a` 非空）。 -/
theorem core_tail_append {α : Type} (a b : List α) (h : a ≠ []) :
    (a ++ b).tail = a.tail ++ b := by
  cases a with
  | nil => exact absurd rfl h
  | cons x t => rfl

/-- `l.headD d :: l.tail = l`（`l` 非空）。 -/
theorem core_cons_headD_tail {α : Type} {l : List α} (d : α) (h : l ≠ []) :
    l.headD d :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- 倒序块的头仍是块内一格（非空白）。 -/
theorem core_reverse_headD_ne {L : List Γ₅} (hne : L ≠ []) (hall : ∀ x ∈ L, x ≠ 0) :
    L.reverse.headD (0 : Γ₅) ≠ 0 := by
  have hrev : L.reverse ≠ [] := by simpa using hne
  cases hr : L.reverse with
  | nil => exact absurd hr hrev
  | cons a t =>
    have hmem : a ∈ L := by
      have h1 : a ∈ L.reverse := by rw [hr]; simp
      simpa using h1
    exact hall a hmem

/-- 倒序块的尾巴仍全非空白。 -/
theorem core_reverse_tail_all {L : List Γ₅} (hall : ∀ x ∈ L, x ≠ 0) :
    ∀ x ∈ L.reverse.tail, x ≠ 0 := by
  intro x hx
  exact hall x (by simpa using List.mem_of_mem_tail hx)

/-- **B/C/D/E 四段**：从 `⟨2, L, 0, []⟩` 跑到询问态，缓冲补上
`bitOf` 串 + `1^{|L|+1}`。 -/
theorem core_tail_run {A : List Bool → Bool} (L : List Γ₅) (hne : L ≠ [])
    (hall : ∀ x ∈ L, x ≠ 0) (pre : List Bool) :
    exactBlockCore.orun A (4 * L.length + 9)
        (⟨⟨⟨2, by decide⟩, L, 0, []⟩, pre⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨11, by decide⟩, L ++ [0], 0, []⟩,
        pre ++ L.reverse.map bitOf ++ L.reverse.map (fun _ => true) ++ [true] ++ [false]⟩ := by
  have hhead : L.headD (0 : Γ₅) ≠ 0 := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a t => exact hall a (by simp)
  have htail : ∀ x ∈ L.tail, x ≠ 0 := fun x hx => hall x (List.mem_of_mem_tail hx)
  have hcons : L.headD (0 : Γ₅) :: L.tail = L := core_cons_headD_tail 0 hne
  have hLr : L.reverse ≠ [] := by simpa using hne
  have hRhead : L.reverse.headD (0 : Γ₅) ≠ 0 := core_reverse_headD_ne hne hall
  have hRtail : ∀ x ∈ L.reverse.tail, x ≠ 0 := core_reverse_tail_all hall
  have hRcons : L.reverse.headD (0 : Γ₅) :: L.reverse.tail = L.reverse :=
    core_cons_headD_tail 0 hLr
  have hA : (L.reverse.tail).reverse ++ L.reverse.headD (0 : Γ₅) :: ([0] : List Γ₅)
      = L ++ [0] := by
    rw [← List.singleton_append, ← List.append_assoc, ← List.reverse_cons, hRcons,
      List.reverse_reverse]
  have hB : (L.reverse.tail).reverse ++ L.reverse.headD (0 : Γ₅) :: ([0, 0] : List Γ₅)
      = L ++ [0, 0] := by
    rw [← List.singleton_append, ← List.append_assoc, ← List.reverse_cons, hRcons,
      List.reverse_reverse]
  have hlen1 : L.tail.length = L.length - 1 := by
    cases L with
    | nil => rfl
    | cons a t => rfl
  have hlen2 : L.reverse.tail.length = L.length - 1 := by
    rw [List.length_tail, List.length_reverse]
  have hpos : 1 ≤ L.length := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a t => simp
  -- ① 回卷① kick
  have s1 : exactBlockCore.orun A 1 (⟨⟨⟨2, by decide⟩, L, 0, []⟩, pre⟩ : OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨3, by decide⟩, L.tail, L.headD 0, [0]⟩, pre⟩ : OCfg (Fin 23) Γ₅) :=
    core_B_kick (A := A) L ([] : List Γ₅) (0 : Γ₅) pre
  -- ② 回卷①扫描
  have s2 : exactBlockCore.orun A (L.tail.length + 2)
      (⟨⟨⟨3, by decide⟩, L.tail, L.headD 0, [0]⟩, pre⟩ : OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨4, by decide⟩, [], 0, L.reverse ++ [0]⟩, pre⟩ : OCfg (Fin 23) Γ₅) := by
    rw [B_run A (L.headD 0) L.tail hhead htail ([0] : List Γ₅) pre, hcons]
  -- ③ 第二遍 kick
  have s3 : exactBlockCore.orun A 1
      (⟨⟨⟨4, by decide⟩, [], 0, L.reverse ++ [0]⟩, pre⟩ : OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨5, by decide⟩, [0], L.reverse.headD 0, L.reverse.tail ++ [0]⟩, pre⟩ :
          OCfg (Fin 23) Γ₅) := by
    rw [core_C_kick (A := A) ([] : List Γ₅) (L.reverse ++ [0]) (0 : Γ₅) pre,
      core_headD_append (0 : Γ₅) L.reverse ([0] : List Γ₅) hLr,
      core_tail_append L.reverse ([0] : List Γ₅) hLr]
  -- ④ 第二遍扫描
  have s4 : exactBlockCore.orun A (L.reverse.tail.length + 2)
      (⟨⟨⟨5, by decide⟩, [0], L.reverse.headD 0, L.reverse.tail ++ [0]⟩, pre⟩ :
          OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨6, by decide⟩, L ++ [0], 0, []⟩, pre ++ L.reverse.map bitOf⟩ :
          OCfg (Fin 23) Γ₅) := by
    rw [C_run A (L.reverse.headD 0) L.reverse.tail hRhead hRtail ([0] : List Γ₅)
      ([] : List Γ₅) pre, hA, hRcons]
  -- ⑤ 回卷② kick
  have s5 : exactBlockCore.orun A 1
      (⟨⟨⟨6, by decide⟩, L ++ [0], 0, []⟩, pre ++ L.reverse.map bitOf⟩ : OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨7, by decide⟩, L.tail ++ [0], L.headD 0, [0]⟩,
          pre ++ L.reverse.map bitOf⟩ : OCfg (Fin 23) Γ₅) := by
    rw [core_D_kick (A := A) (L ++ [0]) ([] : List Γ₅) (0 : Γ₅) (pre ++ L.reverse.map bitOf),
      core_headD_append (0 : Γ₅) L ([0] : List Γ₅) hne,
      core_tail_append L ([0] : List Γ₅) hne]
  -- ⑥ 回卷②扫描
  have s6 : exactBlockCore.orun A (L.tail.length + 2)
      (⟨⟨⟨7, by decide⟩, L.tail ++ [0], L.headD 0, [0]⟩, pre ++ L.reverse.map bitOf⟩ :
          OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨8, by decide⟩, [], 0, L.reverse ++ [0]⟩, pre ++ L.reverse.map bitOf⟩ :
          OCfg (Fin 23) Γ₅) := by
    rw [D_run A (L.headD 0) L.tail hhead htail ([] : List Γ₅) ([0] : List Γ₅)
      (pre ++ L.reverse.map bitOf), hcons]
  -- ⑦ 第三遍 kick
  have s7 : exactBlockCore.orun A 1
      (⟨⟨⟨8, by decide⟩, [], 0, L.reverse ++ [0]⟩, pre ++ L.reverse.map bitOf⟩ :
          OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨9, by decide⟩, [0], L.reverse.headD 0, L.reverse.tail ++ [0]⟩,
          pre ++ L.reverse.map bitOf⟩ : OCfg (Fin 23) Γ₅) := by
    rw [core_E_kick (A := A) ([] : List Γ₅) (L.reverse ++ [0]) (0 : Γ₅)
      (pre ++ L.reverse.map bitOf),
      core_headD_append (0 : Γ₅) L.reverse ([0] : List Γ₅) hLr,
      core_tail_append L.reverse ([0] : List Γ₅) hLr]
  -- ⑧ 第三遍扫描
  have s8 : exactBlockCore.orun A (L.reverse.tail.length + 2)
      (⟨⟨⟨9, by decide⟩, [0], L.reverse.headD 0, L.reverse.tail ++ [0]⟩,
          pre ++ L.reverse.map bitOf⟩ : OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨10, by decide⟩, L ++ [0], 0, []⟩,
          pre ++ L.reverse.map bitOf ++ L.reverse.map (fun _ => true) ++ [true]⟩ :
          OCfg (Fin 23) Γ₅) := by
    rw [E_run A (L.reverse.headD 0) L.reverse.tail hRhead hRtail ([0] : List Γ₅)
      ([] : List Γ₅) (pre ++ L.reverse.map bitOf), hA, hRcons]
  -- ⑨ 尾部 `false`
  have s9 : exactBlockCore.orun A 1
      (⟨⟨⟨10, by decide⟩, L ++ [0], 0, []⟩,
          pre ++ L.reverse.map bitOf ++ L.reverse.map (fun _ => true) ++ [true]⟩ :
          OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨11, by decide⟩, L ++ [0], 0, []⟩,
          pre ++ L.reverse.map bitOf ++ L.reverse.map (fun _ => true) ++ [true] ++ [false]⟩ :
          OCfg (Fin 23) Γ₅) :=
    core_E_term (A := A) (L ++ [0]) ([] : List Γ₅) (0 : Γ₅)
      (pre ++ L.reverse.map bitOf ++ L.reverse.map (fun _ => true) ++ [true])
  have hN : 4 * L.length + 9
      = 1 + (L.tail.length + 2) + 1 + (L.reverse.tail.length + 2) + 1
        + (L.tail.length + 2) + 1 + (L.reverse.tail.length + 2) + 1 := by
    omega
  have k12 := core_run_add s1 s2
  have k123 := core_run_add k12 s3
  have k1234 := core_run_add k123 s4
  have k12345 := core_run_add k1234 s5
  have k123456 := core_run_add k12345 s6
  have k1234567 := core_run_add k123456 s7
  have k12345678 := core_run_add k1234567 s8
  have kAll := core_run_add k12345678 s9
  rw [hN]
  exact kAll


/-- **整段 core（非空输入）**：`5|x| + 10` 步停在询问态，
缓冲 = `unary|x| ++ x ++ unary(|x|+1)`。 -/
theorem core_run_cons {A : List Bool → Bool} (g : Γ₅) (t : List Γ₅) (hg : g ≠ 0)
    (ht : ∀ x ∈ t, x ≠ 0) :
    exactBlockCore.orun A (5 * (g :: t).length + 10)
        (⟨⟨⟨0, by decide⟩, [], g, t⟩, []⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨11, by decide⟩, (g :: t).reverse ++ [0], 0, []⟩,
        (g :: t).map (fun _ => true) ++ [false] ++ (g :: t).map bitOf
          ++ (g :: t).map (fun _ => true) ++ [true] ++ [false]⟩ := by
  cases t with
  | nil =>
    have h1 : exactBlockCore.orun A 1 (⟨⟨⟨0, by decide⟩, [], g, []⟩, []⟩ : OCfg (Fin 23) Γ₅)
        = (⟨⟨⟨1, by decide⟩, [g], (0 : Γ₅), []⟩, [true]⟩ : OCfg (Fin 23) Γ₅) := by
      rw [core_check_right (g := g) hg ([] : List Γ₅) ([] : List Γ₅) ([] : List Bool)]
      rfl
    have h2 : exactBlockCore.orun A 1 (⟨⟨⟨1, by decide⟩, [g], (0 : Γ₅), []⟩, [true]⟩ :
        OCfg (Fin 23) Γ₅)
        = (⟨⟨⟨2, by decide⟩, [g], (0 : Γ₅), []⟩, [true, false]⟩ : OCfg (Fin 23) Γ₅) :=
      core_A_blank (A := A) ([g] : List Γ₅) ([] : List Γ₅) [true]
    have h3 := core_tail_run (A := A) ([g] : List Γ₅) (by simp) (by simp [hg]) [true, false]
    have k2 := core_run_add (core_run_add h1 h2) h3
    rw [show 5 * (g :: ([] : List Γ₅)).length + 10
        = 1 + 1 + (4 * ([g] : List Γ₅).length + 9) from rfl]
    exact k2
  | cons a t' =>
    have h1 : exactBlockCore.orun A 1 (⟨⟨⟨0, by decide⟩, [], g, a :: t'⟩, []⟩ :
        OCfg (Fin 23) Γ₅)
        = (⟨⟨⟨1, by decide⟩, [g], a, t'⟩, [true]⟩ : OCfg (Fin 23) Γ₅) := by
      rw [core_check_right (g := g) hg ([] : List Γ₅) (a :: t') ([] : List Bool)]
      rfl
    have h2 : exactBlockCore.orun A (t'.length + 2)
        (⟨⟨⟨1, by decide⟩, [g], a, t'⟩, [true]⟩ : OCfg (Fin 23) Γ₅)
        = (⟨⟨⟨2, by decide⟩, (a :: t').reverse ++ [g], 0, []⟩,
            [true] ++ (a :: t').map (fun _ => true) ++ [false]⟩ : OCfg (Fin 23) Γ₅) :=
      A_run A a t' (ht a (by simp)) (fun x hx => ht x (by simp [hx])) ([g] : List Γ₅) [true]
    have hLne : (a :: t').reverse ++ [g] ≠ [] := by simp
    have hLall : ∀ x ∈ (a :: t').reverse ++ [g], x ≠ 0 := by
      intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · have hx'' : x ∈ t' ∨ x = a := by simpa using hx'
        rcases hx'' with hxt | hxa
        · exact ht x (by simp [hxt])
        · rw [hxa]
          exact ht a (by simp)
      · have hxg : x = g := by simpa using hx'
        rw [hxg]
        exact hg
    have h3 := core_tail_run (A := A) ((a :: t').reverse ++ [g]) hLne hLall
      ([true] ++ (a :: t').map (fun _ => true) ++ [false])
    have hlen : (((a :: t').reverse ++ [g]) : List Γ₅).length = t'.length + 2 := by
      simp [List.length_append]
    have hidx : 5 * (g :: a :: t').length + 10
        = 1 + (t'.length + 2) + (4 * ((a :: t').reverse ++ [g]).length + 9) := by
      rw [hlen]
      simp only [List.length_cons]
      ring
    have hLrev : ((a :: t').reverse ++ [g]).reverse = g :: a :: t' := by
      rw [List.reverse_append, List.reverse_reverse]
      rfl
    have hrev : (g :: a :: t').reverse = (a :: t').reverse ++ [g] := List.reverse_cons ..
    have k2 := core_run_add (core_run_add h1 h2) h3
    rw [hLrev] at k2
    rw [hidx, hrev]
    exact k2

/-- **整段 core（空输入）**：`10` 步停在询问态，缓冲 = `[false,true,false]`
（= `unary 0 ++ unary 1`）。 -/
theorem core_run_nil {A : List Bool → Bool} :
    exactBlockCore.orun A 10
        (⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), []⟩, []⟩ : OCfg (Fin 23) Γ₅) =
      ⟨⟨⟨11, by decide⟩, [], 0, []⟩, [false, true, false]⟩ := by
  have h1 : exactBlockCore.orun A 1 (⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), []⟩, []⟩ :
      OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨12, by decide⟩, [], (0 : Γ₅), []⟩, [false]⟩ : OCfg (Fin 23) Γ₅) :=
    core_check_blank (A := A) ([] : List Γ₅) ([] : List Γ₅) ([] : List Bool)
  have h2 : exactBlockCore.orun A 1 (⟨⟨⟨12, by decide⟩, [], (0 : Γ₅), []⟩, [false]⟩ :
      OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨13, by decide⟩, [], (0 : Γ₅), []⟩, [false, true]⟩ : OCfg (Fin 23) Γ₅) :=
    core_n1 (A := A) ([] : List Γ₅) ([] : List Γ₅) (0 : Γ₅) [false]
  have h3 : exactBlockCore.orun A 1 (⟨⟨⟨13, by decide⟩, [], (0 : Γ₅), []⟩, [false, true]⟩ :
      OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨14, by decide⟩, [], (0 : Γ₅), []⟩, [false, true, false]⟩ : OCfg (Fin 23) Γ₅) :=
    core_n2 (A := A) ([] : List Γ₅) ([] : List Γ₅) (0 : Γ₅) [false, true]
  have h4 : exactBlockCore.orun A 7 (⟨⟨⟨14, by decide⟩, [], (0 : Γ₅), []⟩,
      [false, true, false]⟩ : OCfg (Fin 23) Γ₅)
      = (⟨⟨⟨11, by decide⟩, [], (0 : Γ₅), []⟩, [false, true, false]⟩ :
          OCfg (Fin 23) Γ₅) :=
    core_delay (A := A) ([] : List Γ₅) ([] : List Γ₅) [false, true, false]
  have k1 := core_run_add h1 h2
  have k2 := core_run_add k1 h3
  have k3 := core_run_add k2 h4
  exact k3

/-! ## §9 输入编码小事实 -/

/-- 输入位 → 带符号（与 `exactBlockCore.inp` 定义一致）。 -/
def d1Enc (b : Bool) : Γ₅ := if b then c1 else cX

theorem d1Enc_ne_zero (b : Bool) : d1Enc b ≠ 0 := by
  intro h
  have hv : (d1Enc b).val = (0 : Γ₅).val := congrArg Fin.val h
  cases b <;> simp [d1Enc, c1, cX] at hv

theorem bitOf_d1Enc (b : Bool) : bitOf (d1Enc b) = b := by
  cases b <;> decide

theorem d1Encs_ne_zero (x : List Bool) : ∀ y ∈ x.map d1Enc, y ≠ 0 := by
  intro y hy
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
  exact d1Enc_ne_zero b

theorem map_bitOf_d1Encs (x : List Bool) : (x.map d1Enc).map bitOf = x := by
  induction x with
  | nil => rfl
  | cons b t ih => simp [bitOf_d1Enc, ih]

theorem map_true_d1Encs (x : List Bool) :
    (x.map d1Enc).map (fun _ => true) = List.replicate x.length true := by
  rw [map_true_eq_replicate, List.length_map]

/-! ## §10 core 整段（以 `oinit` 为起点，缓冲已整理成 `unary ++ x ++ unary`） -/

/-- **整段 core**：`5|x| + 10` 步停在询问态（未停机），
缓冲 = `unary|x| ++ x ++ unary(|x|+1)`。 -/
theorem exactBlock_run (A : List Bool → Bool) (x : List Bool) :
    ∃ (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
      exactBlockCore.orun A (5 * x.length + 10) (exactBlockCore.oinit x) =
        ⟨⟨⟨11, by decide⟩, l, a, r⟩,
          CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length + 1)⟩ := by
  cases x with
  | nil =>
    refine ⟨[], 0, [], ?_⟩
    have h := core_run_nil (A := A)
    rw [show exactBlockCore.oinit ([] : List Bool)
        = ⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), []⟩, []⟩ from rfl]
    simpa [CodeBits.unary] using h
  | cons b bs =>
    refine ⟨(d1Enc b :: bs.map d1Enc).reverse ++ [0], 0, [], ?_⟩
    have hbuf : (d1Enc b :: bs.map d1Enc).map (fun _ => true) ++ [false]
        ++ (d1Enc b :: bs.map d1Enc).map bitOf
        ++ (d1Enc b :: bs.map d1Enc).map (fun _ => true) ++ [true] ++ [false]
        = CodeBits.unary (bs.length + 1) ++ (b :: bs) ++ CodeBits.unary (bs.length + 1 + 1) := by
      rw [show (d1Enc b :: bs.map d1Enc) = (b :: bs).map d1Enc from rfl]
      rw [map_true_d1Encs (b :: bs), map_bitOf_d1Encs (b :: bs)]
      simp [CodeBits.unary, List.replicate_succ']
    have h := core_run_cons (A := A) (d1Enc b) (bs.map d1Enc)
      (d1Enc_ne_zero b) (d1Encs_ne_zero bs)
    rw [show (d1Enc b :: bs.map d1Enc).length = (b :: bs).length from by simp] at h
    rw [hbuf] at h
    rw [show exactBlockCore.oinit (b :: bs)
        = ⟨⟨⟨0, by decide⟩, [], d1Enc b, bs.map d1Enc⟩, []⟩ from rfl]
    exact h

/-! ## §11 复合机：核机器 ▸ 常数尾发射器 -/

/-- 复合机的初始格局 = `M` 初始格局的左嵌入。 -/
theorem oseq_oinit {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : OTM Q₁ Γ) (N : OTM Q₂ Γ) (x : List Bool) :
    (M.oseq N).oinit x = OSeq.embL (Q₂ := Q₂) (M.oinit x) := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-- 复合机：`exactBlockCore` 交出 `unary ++ x ++ unary`，再串 `codeEmitOTM (codeTail s)`。 -/
abbrev exactBlockOTM (s : SpaceDecider) : OTM (Fin 23 ⊕ Fin ((codeTail s).length + 3)) Γ₅ :=
  exactBlockCore.oseq (codeEmitOTM (codeTail s))

theorem coreD1_ask_ne_accept : exactBlockCore.ask ≠ exactBlockCore.accept := by
  intro h
  have hv : (11 : ℕ) = 21 := congrArg Fin.val h
  omega

theorem coreD1_ask_ne_reject : exactBlockCore.ask ≠ exactBlockCore.reject := by
  intro h
  have hv : (11 : ℕ) = 22 := congrArg Fin.val h
  omega

/-- 复合机跑完整段：终点状态是复合机的询问态，缓冲 = `codeQuery s x (|x|+1)`。 -/
theorem exactBlockOTM_run (s : SpaceDecider) (x : List Bool) :
    ∃ (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
      (exactBlockOTM s).orun codeOracle2 (5 * x.length + 11 + (codeTail s).length)
        ((exactBlockOTM s).oinit x) =
      ⟨⟨(exactBlockOTM s).ask, l, a, r⟩, codeQuery s x (x.length + 1)⟩ := by
  obtain ⟨l, a, r, hcore⟩ := exactBlock_run codeOracle2 x
  have hstate : (exactBlockCore.orun codeOracle2 (5 * x.length + 10)
      (exactBlockCore.oinit x)).cfg.state = exactBlockCore.ask := by rw [hcore]; rfl
  have hgood := OTM.good_of_endpoint_ask exactBlockCore codeOracle2
    coreD1_ask_ne_accept coreD1_ask_ne_reject rfl rfl hstate
  have hbl : exactBlockCore.blank = (codeEmitOTM (codeTail s)).blank := rfl
  have hrun := OSeqProof.run_oseq (M := exactBlockCore) (N := codeEmitOTM (codeTail s)) hbl
    codeOracle2 (exactBlockCore.oinit x) (5 * x.length + 10) hgood hstate (codeTail s).length
  rw [hcore] at hrun
  have hE := codeEmit_run (codeTail s) codeOracle2
    (CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length + 1)) l a r
  rw [hE] at hrun
  have hidx : 5 * x.length + 10 + 1 + (codeTail s).length
      = 5 * x.length + 11 + (codeTail s).length := by omega
  rw [hidx] at hrun
  have hbuf : (CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length + 1)) ++ codeTail s
      = codeQuery s x (x.length + 1) := by rw [codeQuery]
  rw [hbuf] at hrun
  refine ⟨l, a, r, ?_⟩
  rw [oseq_oinit]
  exact hrun

/-! ## §12 复合机的询问/停机接口 + 多项式步数 -/

theorem oseqD1_ask_ne_accept (C : List Bool) :
    (exactBlockCore.oseq (codeEmitOTM C)).ask
      ≠ (exactBlockCore.oseq (codeEmitOTM C)).accept := by
  intro h
  have h2 : (codeEmitOTM C).ask = (codeEmitOTM C).accept := by
    have := congrArg (fun q : Fin 23 ⊕ Fin (C.length + 3) =>
      match q with | Sum.inl _ => (codeEmitOTM C).ask | Sum.inr y => y) h
    simpa only [OTM.oseq] using this
  have h3 : ((codeEmitOTM C).ask).val = ((codeEmitOTM C).accept).val := congrArg Fin.val h2
  have h4 : C.length = C.length + 1 := h3
  omega

theorem oseqD1_ask_ne_reject (C : List Bool) :
    (exactBlockCore.oseq (codeEmitOTM C)).ask
      ≠ (exactBlockCore.oseq (codeEmitOTM C)).reject := by
  intro h
  have h2 : (codeEmitOTM C).ask = (codeEmitOTM C).reject := by
    have := congrArg (fun q : Fin 23 ⊕ Fin (C.length + 3) =>
      match q with | Sum.inl _ => (codeEmitOTM C).ask | Sum.inr y => y) h
    simpa only [OTM.oseq] using this
  have h3 : ((codeEmitOTM C).ask).val = ((codeEmitOTM C).reject).val := congrArg Fin.val h2
  have h4 : C.length = C.length + 2 := h3
  omega

theorem oseqD1_accept_ne_reject (C : List Bool) :
    (exactBlockCore.oseq (codeEmitOTM C)).accept
      ≠ (exactBlockCore.oseq (codeEmitOTM C)).reject := by
  intro h
  have h2 : (codeEmitOTM C).accept = (codeEmitOTM C).reject := by
    have := congrArg (fun q : Fin 23 ⊕ Fin (C.length + 3) =>
      match q with | Sum.inl _ => (codeEmitOTM C).accept | Sum.inr y => y) h
    simpa only [OTM.oseq] using this
  have h3 : ((codeEmitOTM C).accept).val = ((codeEmitOTM C).reject).val := congrArg Fin.val h2
  have h4 : C.length + 1 = C.length + 2 := h3
  omega

/-! ## §13 交付：`PrintsExactQueryAt s (fun n => n+1)` 及其推论 -/

/-- **`d = 1` 的精确打印机**：复合机在 `5n+11+|codeTail s|` 步内停在询问态，
缓冲逐字等于 `codeQuery s x (|x|+1)`。 -/
theorem printsExactQueryAt_succ (s : SpaceDecider) :
    PrintsExactQueryAt s (fun n => n + 1) := by
  let K : ℕ := Fintype.card (Fin 23 ⊕ Fin ((codeTail s).length + 3))
  let e : (Fin 23 ⊕ Fin ((codeTail s).length + 3)) ≃ Fin K := Fintype.equivFin _
  let M : OTM (Fin K) (Fin 5) := (exactBlockOTM s).reindex e
  refine ⟨K, 5, M, (fun n => 5 * n + 11 + (codeTail s).length), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨6 + 11 + (codeTail s).length, 1, fun n => ?_⟩
    show 5 * n + 11 + (codeTail s).length ≤ (6 + 11 + (codeTail s).length) * (n + 1) ^ 1
    rw [pow_one]
    nlinarith
  · intro h
    exact oseqD1_ask_ne_accept (codeTail s) (e.injective h)
  · intro h
    exact oseqD1_ask_ne_reject (codeTail s) (e.injective h)
  · rfl
  · rfl
  · intro h
    exact oseqD1_accept_ne_reject (codeTail s) (e.injective h)
  · intro x
    obtain ⟨l, a, r, hrun⟩ := exactBlockOTM_run s x
    have h1 : M.orun codeOracle2 (5 * x.length + 11 + (codeTail s).length) (M.oinit x)
        = OCfg.reindex e ⟨⟨(exactBlockOTM s).ask, l, a, r⟩,
            codeQuery s x (x.length + 1)⟩ := by
      rw [OTMProof.reindex_oinit, OTMProof.reindex_orun, hrun]
    exact ⟨by rw [h1]; rfl, by rw [h1]; rfl⟩

/-- **`s.d = 1` 时 `PrintsExactQueryAt s g`**（`g` 显式给，只要点值上是 `n ↦ n+1`）。 -/
theorem exactQueryPrinter_of_one (s : SpaceDecider) (g : ℕ → ℕ) (hg : ∀ n, g n = n + 1)
    (_hd : s.d = 1) : PrintsExactQueryAt s g := by
  obtain ⟨k, m, M, T, hP, h1, h2, h3, h4, h5, hpt⟩ := printsExactQueryAt_succ s
  refine ⟨k, m, M, T, hP, h1, h2, h3, h4, h5, fun x => ?_⟩
  obtain ⟨hs, hb⟩ := hpt x
  refine ⟨hs, ?_⟩
  simpa [hg (x.length)] using hb

/-- **`s.d = 1` ⇒ `PrintsExactQuery s`**（目标口径 `|x|^1 + 1 = |x| + 1`）。 -/
theorem printsExactQuery_of_one (s : SpaceDecider) (hd : s.d = 1) : PrintsExactQuery s := by
  have h := exactQueryPrinter_of_one s (fun n => n + 1) (fun n => rfl) hd
  obtain ⟨k, m, M, T, hP, h1, h2, h3, h4, h5, hpt⟩ := h
  refine ⟨k, m, M, T, hP, h1, h2, h3, h4, h5, fun x => ?_⟩
  obtain ⟨hs, hb⟩ := hpt x
  refine ⟨hs, ?_⟩
  rw [hd]
  simpa using hb

/-- **主定理（`d = 1` 切片）**：若每个 `SpaceDecider` 的维度都是 `1`，
则 `PSPACE ⊆ P^{codeOracle2}` —— 无条件（唯一前提就是 `s.d = 1`）。 -/
theorem pspace_subset_oracleP_codeOracle2_d1
    (h : ∀ s : SpaceDecider, s.d = 1) : PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_oracleP_codeOracle2_of_prints (fun s => printsExactQuery_of_one s (h s))


/-! ## §9 组装：`d = 1` 的精确预算打印机

把核机器与 `codeEmitOTM (codeTail s)` 串起来，再 `reindex` 到 `Fin k`，
就是 `PrintsExactQueryAt s (fun n => n + 1)` 的机器。
`d = 1` 时 `n^1 + 1 = n + 1`，于是 `PrintsExactQuery s` 无条件成立。 -/

/-- 询问态 ≠ 接受态。 -/
theorem core_ask_ne_accept : exactBlockCore.ask ≠ exactBlockCore.accept := by
  intro h
  have hv : (11 : ℕ) = 21 := congrArg Fin.val h
  omega

/-- 询问态 ≠ 拒绝态。 -/
theorem core_ask_ne_reject : exactBlockCore.ask ≠ exactBlockCore.reject := by
  intro h
  have hv : (11 : ℕ) = 22 := congrArg Fin.val h
  omega

/-- 接受态 ≠ 拒绝态。 -/
theorem core_accept_ne_reject : exactBlockCore.accept ≠ exactBlockCore.reject := by
  intro h
  have hv : (21 : ℕ) = 22 := congrArg Fin.val h
  omega

theorem core_yes : exactBlockCore.yes = exactBlockCore.accept := rfl

theorem core_no : exactBlockCore.no = exactBlockCore.reject := rfl

/-- 起点：读头在 `blkOf x` 的第一格（空输入时是空白）。 -/
theorem core_oinit (x : List Bool) :
    exactBlockCore.oinit x
      = (⟨⟨⟨0, by decide⟩, [], (blkOf x).headD 0, (blkOf x).tail⟩, []⟩ :
          OCfg (Fin 23) Γ₅) := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-- 核机器的缓冲：`unary|x| ++ x ++ unary(|x|+1)`。 -/
theorem core_buf_eq (x : List Bool) :
    (blkOf x).map (fun _ => true) ++ [false] ++ (blkOf x).map bitOf
        ++ (blkOf x).map (fun _ => true) ++ [true] ++ [false]
      = CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length + 1) := by
  have hl : ∀ k : ℕ, true :: List.replicate k true = List.replicate k true ++ [true] := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, ih]; rfl
  have hr : ∀ n : ℕ, List.replicate (n + 1) true = List.replicate n true ++ [true] := by
    intro n
    rw [List.replicate_succ]
    exact hl n
  rw [map_true_eq_replicate, map_true_eq_replicate, map_bitOf_blkOf, blkOf_length, hr]
  simp only [CodeBits.unary, List.append_assoc]

/-- 左带上的块非空（`x` 非空）。 -/
theorem blkOf_ne_nil {x : List Bool} (h : x ≠ []) : blkOf x ≠ [] := by
  intro hc
  apply h
  have hlen : (blkOf x).length = x.length := blkOf_length x
  rw [hc] at hlen
  exact List.eq_nil_of_length_eq_zero hlen.symm

/-- 核机器跑完停在询问态。 -/
theorem core_run_state (x : List Bool) :
    (exactBlockCore.orun codeOracle2 (5 * x.length + 10) (exactBlockCore.oinit x)).cfg.state
      = exactBlockCore.ask := by
  rw [core_oinit]
  cases x with
  | nil => rw [core_run_nil]; rfl
  | cons b bs =>
    have hd : (blkOf (b :: bs)).headD (0 : Γ₅) ≠ 0 := by
      cases b with
      | true => show c1 ≠ (0 : Γ₅); decide
      | false => show cX ≠ (0 : Γ₅); decide
    have ht : ∀ y ∈ (blkOf (b :: bs)).tail, y ≠ 0 :=
      fun y hy => blkOf_ne_zero (b :: bs) y (List.mem_of_mem_tail hy)
    rw [show 5 * (b :: bs).length + 10
        = 5 * (blkOf (b :: bs)).length + 10 from by rw [blkOf_length],
      core_run_cons (A := codeOracle2) ((blkOf (b :: bs)).headD 0) ((blkOf (b :: bs)).tail) hd ht]
    rfl

/-- 核机器跑完缓冲 = `unary|x| ++ x ++ unary(|x|+1)`。 -/
theorem core_run_buf (x : List Bool) :
    (exactBlockCore.orun codeOracle2 (5 * x.length + 10) (exactBlockCore.oinit x)).buf
      = CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length + 1) := by
  rw [core_oinit]
  cases x with
  | nil => rw [core_run_nil]; rfl
  | cons b bs =>
    have hd : (blkOf (b :: bs)).headD (0 : Γ₅) ≠ 0 := by
      cases b with
      | true => show c1 ≠ (0 : Γ₅); decide
      | false => show cX ≠ (0 : Γ₅); decide
    have ht : ∀ y ∈ (blkOf (b :: bs)).tail, y ≠ 0 :=
      fun y hy => blkOf_ne_zero (b :: bs) y (List.mem_of_mem_tail hy)
    have hne : blkOf (b :: bs) ≠ [] := blkOf_ne_nil (by simp)
    have hcons : (blkOf (b :: bs)).headD (0 : Γ₅) :: (blkOf (b :: bs)).tail
        = blkOf (b :: bs) := core_cons_headD_tail 0 hne
    rw [show 5 * (b :: bs).length + 10
        = 5 * (blkOf (b :: bs)).length + 10 from by rw [blkOf_length],
      core_run_cons (A := codeOracle2) ((blkOf (b :: bs)).headD 0) ((blkOf (b :: bs)).tail) hd ht,
      hcons, core_buf_eq]

/-- 核机器的「前缀无害」证书（终点在询问态 ⇒ 全程无停机、无询问）。 -/
theorem core_good (x : List Bool) :
    OTM.Good codeOracle2 exactBlockCore (exactBlockCore.oinit x) (5 * x.length + 10) :=
  OTM.good_of_endpoint_ask exactBlockCore codeOracle2 core_ask_ne_accept core_ask_ne_reject
    core_yes core_no (core_run_state x)

/-! ### 与 `codeEmitOTM` 串联 -/

/-- 复合机：核机器打印 `unary|x| ++ x ++ unary(|x|+1)`，再把 `codeTail s` 接上。 -/
def exactBlockOTM (s : SpaceDecider) : OTM (Fin 23 ⊕ Fin ((codeTail s).length + 3)) Γ₅ :=
  OTM.oseq exactBlockCore (codeEmitOTM (codeTail s))

/-- 复合机的起点 = 核机器起点的左嵌入。 -/
theorem exactBlockOTM_oinit (s : SpaceDecider) (x : List Bool) :
    (exactBlockOTM s).oinit x = OSeq.embL (exactBlockCore.oinit x) := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-- **复合机整段 run**：`5|x| + 11 + |codeTail s|` 步停在复合询问态，
缓冲 = `codeQuery s x (|x|+1)`。 -/
theorem exactBlockOTM_run (s : SpaceDecider) (x : List Bool) :
    ∃ (l : List Γ₅),
      (exactBlockOTM s).orun codeOracle2 (5 * x.length + 10 + 1 + (codeTail s).length)
          ((exactBlockOTM s).oinit x)
        = OSeq.embR (⟨⟨(codeEmitOTM (codeTail s)).ask, l, 0, []⟩,
            codeQuery s x (x.length + 1)⟩) := by
  have hgood := core_good x
  have hstate := core_run_state x
  have hbuf := core_run_buf x
  have hrun := OSeqProof.run_oseq (M := exactBlockCore) (N := codeEmitOTM (codeTail s))
    (by rfl) codeOracle2 (exactBlockCore.oinit x) (5 * x.length + 10) hgood hstate
    (codeTail s).length
  refine ⟨(exactBlockCore.orun codeOracle2 (5 * x.length + 10)
    (exactBlockCore.oinit x)).cfg.left, ?_⟩
  rw [exactBlockOTM_oinit, hrun, hbuf]
  rw [codeEmit_run (codeTail s) codeOracle2 _ _ _ _]
  rfl

/-! ### 搬到 `Fin k` -/

/-- `PrintsExactQueryAt` 要的状态集形状（`Fin k`）。 -/
def exactBlockFin (s : SpaceDecider) :
    OTM (Fin (Fintype.card (Fin 23 ⊕ Fin ((codeTail s).length + 3)))) Γ₅ :=
  OTM.reindex (Fintype.equivFin _) (exactBlockOTM s)

theorem exactBlock_run_state (s : SpaceDecider) (x : List Bool) :
    ((exactBlockFin s).orun codeOracle2 (5 * x.length + 11 + (codeTail s).length)
      ((exactBlockFin s).oinit x)).cfg.state = (exactBlockFin s).ask := by
  obtain ⟨l, hl⟩ := exactBlockOTM_run s x
  rw [OTMProof.reindex_oinit, OTMProof.reindex_orun]
  rw [show 5 * x.length + 11 + (codeTail s).length
      = 5 * x.length + 10 + 1 + (codeTail s).length from by omega, hl]
  rfl

theorem exactBlock_run_buf (s : SpaceDecider) (x : List Bool) :
    ((exactBlockFin s).orun codeOracle2 (5 * x.length + 11 + (codeTail s).length)
      ((exactBlockFin s).oinit x)).buf = codeQuery s x (x.length + 1) := by
  obtain ⟨l, hl⟩ := exactBlockOTM_run s x
  rw [OTMProof.reindex_oinit, OTMProof.reindex_orun]
  rw [show 5 * x.length + 11 + (codeTail s).length
      = 5 * x.length + 10 + 1 + (codeTail s).length from by omega, hl]
  rfl

theorem codeEmit_ask_ne_accept (C : List Bool) :
    (codeEmitOTM C).ask ≠ (codeEmitOTM C).accept := by
  intro h
  have hv : C.length = C.length + 1 := congrArg Fin.val h
  omega

theorem codeEmit_ask_ne_reject (C : List Bool) :
    (codeEmitOTM C).ask ≠ (codeEmitOTM C).reject := by
  intro h
  have hv : C.length = C.length + 2 := congrArg Fin.val h
  omega

theorem codeEmit_accept_ne_reject (C : List Bool) :
    (codeEmitOTM C).accept ≠ (codeEmitOTM C).reject := by
  intro h
  have hv : C.length + 1 = C.length + 2 := congrArg Fin.val h
  omega

theorem exactBlock_ask_ne_accept (s : SpaceDecider) :
    (exactBlockFin s).ask ≠ (exactBlockFin s).accept := by
  intro h
  have h2 : (Sum.inr (codeEmitOTM (codeTail s)).ask : _ ⊕ _)
      = Sum.inr (codeEmitOTM (codeTail s)).accept := (Fintype.equivFin _).injective h
  exact codeEmit_ask_ne_accept (codeTail s) (Sum.inr.inj h2)

theorem exactBlock_ask_ne_reject (s : SpaceDecider) :
    (exactBlockFin s).ask ≠ (exactBlockFin s).reject := by
  intro h
  have h2 : (Sum.inr (codeEmitOTM (codeTail s)).ask : _ ⊕ _)
      = Sum.inr (codeEmitOTM (codeTail s)).reject := (Fintype.equivFin _).injective h
  exact codeEmit_ask_ne_reject (codeTail s) (Sum.inr.inj h2)

theorem exactBlock_accept_ne_reject (s : SpaceDecider) :
    (exactBlockFin s).accept ≠ (exactBlockFin s).reject := by
  intro h
  have h2 : (Sum.inr (codeEmitOTM (codeTail s)).accept : _ ⊕ _)
      = Sum.inr (codeEmitOTM (codeTail s)).reject := (Fintype.equivFin _).injective h
  exact codeEmit_accept_ne_reject (codeTail s) (Sum.inr.inj h2)

/-! ### 主定理：`d = 1` 时打印机义务无条件成立 -/

/-- **第 4 条**：`PrintsExactQueryAt s (fun n => n + 1)` 无条件。 -/
theorem printsExactQueryAt_one (s : SpaceDecider) :
    PrintsExactQueryAt s (fun n => n + 1) := by
  refine ⟨Fintype.card (Fin 23 ⊕ Fin ((codeTail s).length + 3)), 5, exactBlockFin s,
    fun n => 5 * n + 11 + (codeTail s).length, ?_, exactBlock_ask_ne_accept s,
    exactBlock_ask_ne_reject s, rfl, rfl, exactBlock_accept_ne_reject s, ?_⟩
  · -- 步数多项式：`5n + 11 + |C| ≤ (5 + |C| + 11)·(n+1)`
    refine ⟨5 + (codeTail s).length + 11, 1, fun n => ?_⟩
    have hp : (n + 1) ^ 1 = n + 1 := Nat.pow_one (n + 1)
    rw [hp]
    have hm : (5 + (codeTail s).length + 11) * (n + 1)
        = (5 + (codeTail s).length + 11) * n + (5 + (codeTail s).length + 11) :=
      Nat.mul_succ _ _
    omega
  · -- 终点：询问态 + `codeQuery`
    intro x
    exact ⟨exactBlock_run_state s x, exactBlock_run_buf s x⟩

/-- `d = 1` 时预算函数 `n^d + d` 就是 `n + 1`。 -/
theorem budget_of_one (s : SpaceDecider) (h : s.d = 1) :
    (fun n => n ^ s.d + s.d) = (fun n => n + 1) := by
  funext n
  rw [h]
  simp

/-- **第 4 条（目标口径）**：`s.d = 1` ⇒ `PrintsExactQuery s`，**无条件**。 -/
theorem printsExactQuery_of_one (s : SpaceDecider) (h : s.d = 1) :
    PrintsExactQuery s := by
  rw [PrintsExactQuery, budget_of_one s h]
  exact printsExactQueryAt_one s

/-- **第 5 条的前半**：`s.d = 1` ⇒ `ExactQueryPrinter s`（接 `ExactPrinter.lean` 条件版）。 -/
theorem exactQueryPrinter_of_one (s : SpaceDecider) (h : s.d = 1) :
    ExactQueryPrinter s :=
  exactQueryPrinter_holds s (printsExactQuery_of_one s h)

/-- **第 5 条**：`d = 1` 那一片 `PSPACE` 无条件落在 `P^codeOracle2` 里。 -/
theorem pspace_subset_oracleP_codeOracle2_d1 :
    {L : Language | ∃ s : SpaceDecider, s.d = 1 ∧
      ∀ x, x ∈ L ↔ acceptsInSpace s.M x (x.length + 1) = true} ⊆ OracleP codeOracle2 := by
  rintro L ⟨s, hd, hL⟩
  obtain ⟨k, m, M, p, hM⟩ := exactQueryPrinter_of_one s hd
  have hset : L = {x : List Bool | acceptsInSpace s.M x (x.length + 1) = true} := Set.ext hL
  refine ⟨k, m, M, p, ?_⟩
  rw [hset]
  convert hM using 2
  ext x
  rw [budget_of_one s hd]

end PvsNP
