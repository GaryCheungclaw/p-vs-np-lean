import PvsNP.ExactBlockD1

set_option maxHeartbeats 1600000

/-!
# L282 · 工单 L-D2：`d = 2` 的精确预算打印机（预算 `|x|² + 2`）

目标：`PrintsExactQuery s`（`s.d = 2`），即一台 `OTM (Fin k) (Fin 5)` 在多项式步内

* 停在**询问态**；
* 缓冲**逐字** = `codeQuery s x (|x|^2 + 2) = unary|x| ++ x ++ unary(|x|²+2) ++ codeTail s`。

## 机器 `d2Core`（状态 `Fin 21`）

`|x| ≥ 1` 走主路径（五段）：

| 段 | 状态 | 动作 | 步数 | 缓冲增 |
|---|---|---|---|---|
| 1 | `0,1` | 右走，每格发 `true`；撞空白 `stay` 发 `false` | `n+1` | `1^n 0` |
| 2a | `2,3` | 回卷到块左（不发位） | `n+2` | — |
| 2b | `4,5` | 右走，每格发 `bitOf` | `n+2` | `x` |
| 3 | `6..10` | **标记循环**：每轮「标记最右未标记格 + 整块右扫发 `true`」 | `n(2n+4)` | `1^{n²}` |
| 3' | `6,7,11` | 收尾：左扫全标记 → 空白 | `n+2` | — |
| 4 | `11..13` | `true,true,false` | `3` | `1²0` |

`|x| = 0` 走支路（状态 `17..20`）：`false,true,true,false` = `unary 0 ++ unary 2`（5 步）。

总步数（`n ≥ 1`）：`n+1 + (2n+4) + (2n²+5n+5) = 2n² + 8n + 10`；
再串 `codeEmitOTM (codeTail s)`（`+1+|codeTail|`）⇒ `T n = 2n² + 8n + 11 + |codeTail s|`。
`n = 0` 时 `T 0 = 6 + |codeTail s|`。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
-/

namespace PvsNP

namespace D2Proof

/-! ## §1 机器 -/

/-- `d = 2` 的核机器。状态表：

```
0   第一段：非空白 → 1（右移、发 true）；空白（= 空输入）→ 17
1   第一段扫描：非空白 → 1（右移、发 true）；空白 → 2（发 false）
2   回卷①起步：（左移，不发）
3   回卷①扫描：非空白 → 3（左移）；空白 → 4
4   第二遍起步：（右移，不发）
5   第二遍扫描：非空白 → 5（右移、发 bitOf）；空白 → 6
6   标记循环：右端空白 → 左移进块
7   找未标记：标记 → 7（左移）；空白（全标记）→ 11；未标记 → 8（写 cH、左移）
8   回左端：非空白 → 8（左移）；空白 → 9
9   起步：（右移）
10  整块右扫：非空白 → 10（右移、发 true）；空白 → 6
11  收尾 `true` → 12
12  收尾 `true` → 13
13  收尾 `false` → 14 = ask
17  空输入：发 false → 18
18  空输入：发 true → 19
19  空输入：发 true → 20
20  空输入：发 false → 14
14  询问 ask；15 accept；16 reject
```
-/
def d2Core : OTM (Fin 21) Γ₅ where
  start := ⟨0, by decide⟩
  accept := ⟨15, by decide⟩
  reject := ⟨16, by decide⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  ask := ⟨14, by decide⟩
  yes := ⟨15, by decide⟩
  no := ⟨16, by decide⟩
  wr := fun q g =>
    if q.val = 0 then (if g = (0 : Γ₅) then none else some true)
    else if q.val = 1 then (if g = (0 : Γ₅) then some false else some true)
    else if q.val = 5 then (if g = (0 : Γ₅) then none else some (bitOf g))
    else if q.val = 10 then (if g = (0 : Γ₅) then none else some true)
    else if q.val = 11 then some true
    else if q.val = 12 then some true
    else if q.val = 13 then some false
    else if q.val = 17 then some false
    else if q.val = 18 then some true
    else if q.val = 19 then some true
    else if q.val = 20 then some false
    else none
  δ := fun q g =>
    if q.val = 0 then
      (if g = (0 : Γ₅) then (⟨17, by decide⟩, g, Dir.stay)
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
      (if g = cH then (⟨7, by decide⟩, g, Dir.left)
       else if g = (0 : Γ₅) then (⟨11, by decide⟩, g, Dir.stay)
       else (⟨8, by decide⟩, cH, Dir.left))
    else if q.val = 8 then
      (if g = (0 : Γ₅) then (⟨9, by decide⟩, g, Dir.stay)
       else (⟨8, by decide⟩, g, Dir.left))
    else if q.val = 9 then (⟨10, by decide⟩, g, Dir.right)
    else if q.val = 10 then
      (if g = (0 : Γ₅) then (⟨6, by decide⟩, g, Dir.stay)
       else (⟨10, by decide⟩, g, Dir.right))
    else if q.val = 11 then (⟨12, by decide⟩, g, Dir.stay)
    else if q.val = 12 then (⟨13, by decide⟩, g, Dir.stay)
    else if q.val = 13 then (⟨14, by decide⟩, g, Dir.stay)
    else if q.val = 17 then (⟨18, by decide⟩, g, Dir.stay)
    else if q.val = 18 then (⟨19, by decide⟩, g, Dir.stay)
    else if q.val = 19 then (⟨20, by decide⟩, g, Dir.stay)
    else if q.val = 20 then (⟨14, by decide⟩, g, Dir.stay)
    else (q, g, Dir.stay)

/-! ## §2 停机 / 询问态的小事实 -/

theorem d2_not_halted (k : ℕ) (hk : k < 21) (h15 : k ≠ 15) (h16 : k ≠ 16)
    (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    ¬ d2Core.halted (⟨⟨k, by omega⟩, l, g, r⟩ : Cfg (Fin 21) Γ₅) := by
  intro h
  rcases h with h | h
  · have h2 := congrArg Fin.val h
    rw [show (@Fin.val 21 ⟨k, by omega⟩) = k from rfl] at h2
    have h3 : (d2Core.accept : Fin 21).val = 15 := rfl
    rw [h3] at h2
    exact h15 h2
  · have h2 := congrArg Fin.val h
    rw [show (@Fin.val 21 ⟨k, by omega⟩) = k from rfl] at h2
    have h3 : (d2Core.reject : Fin 21).val = 16 := rfl
    rw [h3] at h2
    exact h16 h2

theorem d2_ask_val : (d2Core.ask : Fin 21).val = 14 := rfl

theorem d2_not_ask (k : ℕ) (hk : k < 21) (hne : k ≠ 14) :
    (⟨k, by omega⟩ : Fin 21) ≠ d2Core.ask := by
  intro h
  have hv := congrArg Fin.val h
  rw [show (@Fin.val 21 ⟨k, by omega⟩) = k from rfl, d2_ask_val] at hv
  exact hne hv

/-- `cH` 与其它符号的区分（找/标记段用）。 -/
theorem cH_ne_zero : cH ≠ (0 : Γ₅) := by decide
theorem zero_ne_cH : (0 : Γ₅) ≠ cH := by decide
theorem cH_ne_c1 : cH ≠ c1 := by decide
theorem cH_ne_cX : cH ≠ cX := by decide

/-! ## §3 单步分解与三种模板 -/

theorem d2_plain_step {A : List Bool → Bool} {k : ℕ} (hk : k < 21) (hne : k ≠ 14)
    (h15 : k ≠ 15) (h16 : k ≠ 16)
    (l : List Γ₅) (g : Γ₅) (r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      d2Core.plain (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) := by
  have hnh := d2_not_halted k hk h15 h16 l g r
  have hna := d2_not_ask k (by omega) hne
  show d2Core.ostep A (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) = _
  unfold OTM.ostep
  rw [if_neg hnh]
  split_ifs with h2
  · exact absurd h2 hna
  · rfl

theorem d2_move_step {k k' : ℕ} (hk : k < 21) (h15 : k ≠ 15) (h16 : k ≠ 16)
    (hk' : k' < 21) {g g' : Γ₅} {d : Dir}
    (hδ : d2Core.δ (⟨k, by omega⟩ : Fin 21) g = (⟨k', by omega⟩, g', d))
    (l : List Γ₅) (r : List Γ₅) :
    d2Core.toTM.step (⟨⟨k, by omega⟩, l, g, r⟩ : Cfg (Fin 21) Γ₅)
      = d2Core.toTM.move ⟨k', by omega⟩ l g' r d := by
  have hnh := d2_not_halted k hk h15 h16 l g r
  rw [TM.step, if_neg hnh, hδ]

theorem d2_blank : (d2Core.blank : Γ₅) = 0 := rfl

theorem d2_move_stay {k' : ℕ} (hk' : k' < 21) (l : List Γ₅) (g' : Γ₅) (r : List Γ₅) :
    d2Core.toTM.move (⟨k', by omega⟩ : Fin 21) l g' r Dir.stay
      = ⟨⟨k', by omega⟩, l, g', r⟩ := rfl

theorem d2_move_right {k' : ℕ} (hk' : k' < 21) (l : List Γ₅) (g' : Γ₅) (r : List Γ₅) :
    d2Core.toTM.move (⟨k', by omega⟩ : Fin 21) l g' r Dir.right
      = ⟨⟨k', by omega⟩, g' :: l, r.headD 0, r.tail⟩ := by
  cases r <;> first | rfl | (rw [d2_blank]; rfl)

theorem d2_move_left {k' : ℕ} (hk' : k' < 21) (l : List Γ₅) (g' : Γ₅) (r : List Γ₅) :
    d2Core.toTM.move (⟨k', by omega⟩ : Fin 21) l g' r Dir.left
      = ⟨⟨k', by omega⟩, l.tail, l.headD 0, g' :: r⟩ := by
  cases l <;> first | rfl | (rw [d2_blank]; rfl)

theorem d2_step_right {A : List Bool → Bool} {k k' : ℕ} (hk : k < 21) (hne : k ≠ 14)
    (h15 : k ≠ 15) (h16 : k ≠ 16) (hk' : k' < 21) {g g' : Γ₅} {o : Option Bool}
    (hδ : d2Core.δ (⟨k, by omega⟩ : Fin 21) g = (⟨k', by omega⟩, g', Dir.right))
    (hwr : d2Core.wr (⟨k, by omega⟩ : Fin 21) g = o)
    (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨k', by omega⟩, g' :: l, r.headD 0, r.tail⟩, pre ++ o.toList⟩ := by
  rw [d2_plain_step (A := A) hk hne h15 h16]
  simp only [OTM.plain]
  rw [d2_move_step (k := k) (k' := k') hk h15 h16 hk' hδ, d2_move_right hk', hwr]

theorem d2_step_left {A : List Bool → Bool} {k k' : ℕ} (hk : k < 21) (hne : k ≠ 14)
    (h15 : k ≠ 15) (h16 : k ≠ 16) (hk' : k' < 21) {g g' : Γ₅} {o : Option Bool}
    (hδ : d2Core.δ (⟨k, by omega⟩ : Fin 21) g = (⟨k', by omega⟩, g', Dir.left))
    (hwr : d2Core.wr (⟨k, by omega⟩ : Fin 21) g = o)
    (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨k', by omega⟩, l.tail, l.headD 0, g' :: r⟩, pre ++ o.toList⟩ := by
  rw [d2_plain_step (A := A) hk hne h15 h16]
  simp only [OTM.plain]
  rw [d2_move_step (k := k) (k' := k') hk h15 h16 hk' hδ, d2_move_left hk', hwr]

theorem d2_step_stay {A : List Bool → Bool} {k k' : ℕ} (hk : k < 21) (hne : k ≠ 14)
    (h15 : k ≠ 15) (h16 : k ≠ 16) (hk' : k' < 21) {g g' : Γ₅} {o : Option Bool}
    (hδ : d2Core.δ (⟨k, by omega⟩ : Fin 21) g = (⟨k', by omega⟩, g', Dir.stay))
    (hwr : d2Core.wr (⟨k, by omega⟩ : Fin 21) g = o)
    (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨k, by omega⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨k', by omega⟩, l, g', r⟩, pre ++ o.toList⟩ := by
  rw [d2_plain_step (A := A) hk hne h15 h16]
  simp only [OTM.plain]
  rw [d2_move_step (k := k) (k' := k') hk h15 h16 hk' hδ, d2_move_stay (k' := k') hk', hwr]

/-- 拼接两个独立 run。 -/
theorem d2_run_add {A : List Bool → Bool} {a b : ℕ} {c c' c'' : OCfg (Fin 21) Γ₅}
    (h1 : d2Core.orun A a c = c') (h2 : d2Core.orun A b c' = c'') :
    d2Core.orun A (a + b) c = c'' := by
  rw [OTM.orun_add, h1, h2]

/-! ## §4 转移表 / 发射表的具体形状（`rfl` 级） -/

theorem d2_δ_0 (g : Γ₅) : d2Core.δ (⟨0, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then (⟨17, by decide⟩, g, Dir.stay)
       else (⟨1, by decide⟩, g, Dir.right)) := rfl

theorem d2_δ_1 (g : Γ₅) : d2Core.δ (⟨1, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then (⟨2, by decide⟩, g, Dir.stay)
       else (⟨1, by decide⟩, g, Dir.right)) := rfl

theorem d2_δ_2 (g : Γ₅) : d2Core.δ (⟨2, by decide⟩ : Fin 21) g
    = (⟨3, by decide⟩, g, Dir.left) := rfl

theorem d2_δ_3 (g : Γ₅) : d2Core.δ (⟨3, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then (⟨4, by decide⟩, g, Dir.stay)
       else (⟨3, by decide⟩, g, Dir.left)) := rfl

theorem d2_δ_4 (g : Γ₅) : d2Core.δ (⟨4, by decide⟩ : Fin 21) g
    = (⟨5, by decide⟩, g, Dir.right) := rfl

theorem d2_δ_5 (g : Γ₅) : d2Core.δ (⟨5, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then (⟨6, by decide⟩, g, Dir.stay)
       else (⟨5, by decide⟩, g, Dir.right)) := rfl

theorem d2_δ_6 (g : Γ₅) : d2Core.δ (⟨6, by decide⟩ : Fin 21) g
    = (⟨7, by decide⟩, g, Dir.left) := rfl

theorem d2_δ_7 (g : Γ₅) : d2Core.δ (⟨7, by decide⟩ : Fin 21) g
    = (if g = cH then (⟨7, by decide⟩, g, Dir.left)
       else if g = (0 : Γ₅) then (⟨11, by decide⟩, g, Dir.stay)
       else (⟨8, by decide⟩, cH, Dir.left)) := rfl

theorem d2_δ_8 (g : Γ₅) : d2Core.δ (⟨8, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then (⟨9, by decide⟩, g, Dir.stay)
       else (⟨8, by decide⟩, g, Dir.left)) := rfl

theorem d2_δ_9 (g : Γ₅) : d2Core.δ (⟨9, by decide⟩ : Fin 21) g
    = (⟨10, by decide⟩, g, Dir.right) := rfl

theorem d2_δ_10 (g : Γ₅) : d2Core.δ (⟨10, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then (⟨6, by decide⟩, g, Dir.stay)
       else (⟨10, by decide⟩, g, Dir.right)) := rfl

theorem d2_δ_11 (g : Γ₅) : d2Core.δ (⟨11, by decide⟩ : Fin 21) g
    = (⟨12, by decide⟩, g, Dir.stay) := rfl

theorem d2_δ_12 (g : Γ₅) : d2Core.δ (⟨12, by decide⟩ : Fin 21) g
    = (⟨13, by decide⟩, g, Dir.stay) := rfl

theorem d2_δ_13 (g : Γ₅) : d2Core.δ (⟨13, by decide⟩ : Fin 21) g
    = (⟨14, by decide⟩, g, Dir.stay) := rfl

theorem d2_δ_17 (g : Γ₅) : d2Core.δ (⟨17, by decide⟩ : Fin 21) g
    = (⟨18, by decide⟩, g, Dir.stay) := rfl

theorem d2_δ_18 (g : Γ₅) : d2Core.δ (⟨18, by decide⟩ : Fin 21) g
    = (⟨19, by decide⟩, g, Dir.stay) := rfl

theorem d2_δ_19 (g : Γ₅) : d2Core.δ (⟨19, by decide⟩ : Fin 21) g
    = (⟨20, by decide⟩, g, Dir.stay) := rfl

theorem d2_δ_20 (g : Γ₅) : d2Core.δ (⟨20, by decide⟩ : Fin 21) g
    = (⟨14, by decide⟩, g, Dir.stay) := rfl

theorem d2_w_0 (g : Γ₅) : d2Core.wr (⟨0, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then none else some true) := rfl

theorem d2_w_1 (g : Γ₅) : d2Core.wr (⟨1, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then some false else some true) := rfl

theorem d2_w_2 (g : Γ₅) : d2Core.wr (⟨2, by decide⟩ : Fin 21) g = none := rfl
theorem d2_w_3 (g : Γ₅) : d2Core.wr (⟨3, by decide⟩ : Fin 21) g = none := rfl
theorem d2_w_4 (g : Γ₅) : d2Core.wr (⟨4, by decide⟩ : Fin 21) g = none := rfl

theorem d2_w_5 (g : Γ₅) : d2Core.wr (⟨5, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then none else some (bitOf g)) := rfl

theorem d2_w_6 (g : Γ₅) : d2Core.wr (⟨6, by decide⟩ : Fin 21) g = none := rfl
theorem d2_w_7 (g : Γ₅) : d2Core.wr (⟨7, by decide⟩ : Fin 21) g = none := rfl
theorem d2_w_8 (g : Γ₅) : d2Core.wr (⟨8, by decide⟩ : Fin 21) g = none := rfl
theorem d2_w_9 (g : Γ₅) : d2Core.wr (⟨9, by decide⟩ : Fin 21) g = none := rfl

theorem d2_w_10 (g : Γ₅) : d2Core.wr (⟨10, by decide⟩ : Fin 21) g
    = (if g = (0 : Γ₅) then none else some true) := rfl

theorem d2_w_11 (g : Γ₅) : d2Core.wr (⟨11, by decide⟩ : Fin 21) g = some true := rfl
theorem d2_w_12 (g : Γ₅) : d2Core.wr (⟨12, by decide⟩ : Fin 21) g = some true := rfl
theorem d2_w_13 (g : Γ₅) : d2Core.wr (⟨13, by decide⟩ : Fin 21) g = some false := rfl
theorem d2_w_17 (g : Γ₅) : d2Core.wr (⟨17, by decide⟩ : Fin 21) g = some false := rfl
theorem d2_w_18 (g : Γ₅) : d2Core.wr (⟨18, by decide⟩ : Fin 21) g = some true := rfl
theorem d2_w_19 (g : Γ₅) : d2Core.wr (⟨19, by decide⟩ : Fin 21) g = some true := rfl
theorem d2_w_20 (g : Γ₅) : d2Core.wr (⟨20, by decide⟩ : Fin 21) g = some false := rfl

/-! ## §5 逐格单步引理 -/

theorem d2_s0_right {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨0, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨1, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre ++ [true]⟩ := by
  rw [d2_step_right (k := 0) (k' := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some true) (by rw [d2_δ_0, if_neg hg]) (by rw [d2_w_0, if_neg hg])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s0_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨0, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨17, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [d2_step_stay (k := 0) (k' := 17) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_0, if_pos rfl]) (by rw [d2_w_0, if_pos rfl])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s1_right {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨1, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨1, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre ++ [true]⟩ := by
  rw [d2_step_right (k := 1) (k' := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some true) (by rw [d2_δ_1, if_neg hg]) (by rw [d2_w_1, if_neg hg])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s1_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨1, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨2, by decide⟩, l, 0, r⟩, pre ++ [false]⟩ := by
  rw [d2_step_stay (k := 1) (k' := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some false) (by rw [d2_δ_1, if_pos rfl]) (by rw [d2_w_1, if_pos rfl])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s2_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨2, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨3, by decide⟩, l.tail, l.headD 0, g :: r⟩, pre⟩ := by
  rw [d2_step_left (k := 2) (k' := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_2]) (by rw [d2_w_2])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s3_left {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨3, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨3, by decide⟩, l.tail, l.headD 0, g :: r⟩, pre⟩ := by
  rw [d2_step_left (k := 3) (k' := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_3, if_neg hg]) (by rw [d2_w_3])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s3_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨3, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨4, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [d2_step_stay (k := 3) (k' := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_3, if_pos rfl]) (by rw [d2_w_3])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s4_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨4, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨5, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre⟩ := by
  rw [d2_step_right (k := 4) (k' := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_4]) (by rw [d2_w_4])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s5_right {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨5, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨5, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre ++ [bitOf g]⟩ := by
  rw [d2_step_right (k := 5) (k' := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some (bitOf g)) (by rw [d2_δ_5, if_neg hg]) (by rw [d2_w_5, if_neg hg])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s5_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨5, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨6, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [d2_step_stay (k := 5) (k' := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_5, if_pos rfl]) (by rw [d2_w_5, if_pos rfl])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s6_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨6, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨7, by decide⟩, l.tail, l.headD 0, g :: r⟩, pre⟩ := by
  rw [d2_step_left (k := 6) (k' := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_6]) (by rw [d2_w_6])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s7_skip {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨7, by decide⟩, l, cH, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨7, by decide⟩, l.tail, l.headD 0, cH :: r⟩, pre⟩ := by
  rw [d2_step_left (k := 7) (k' := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_7, if_pos rfl]) (by rw [d2_w_7])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s7_done {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨7, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨11, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [d2_step_stay (k := 7) (k' := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_7, if_neg zero_ne_cH, if_pos rfl]) (by rw [d2_w_7])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s7_mark {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (hgH : g ≠ cH)
    (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨7, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨8, by decide⟩, l.tail, l.headD 0, cH :: r⟩, pre⟩ := by
  rw [d2_step_left (k := 7) (k' := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_7, if_neg hgH, if_neg hg]) (by rw [d2_w_7])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s8_left {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨8, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨8, by decide⟩, l.tail, l.headD 0, g :: r⟩, pre⟩ := by
  rw [d2_step_left (k := 8) (k' := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_8, if_neg hg]) (by rw [d2_w_8])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s8_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨8, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨9, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [d2_step_stay (k := 8) (k' := 9) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_8, if_pos rfl]) (by rw [d2_w_8])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s9_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨9, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨10, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre⟩ := by
  rw [d2_step_right (k := 9) (k' := 10) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_9]) (by rw [d2_w_9])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s10_sweep {A : List Bool → Bool} {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅)
    (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨10, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨10, by decide⟩, g :: l, r.headD 0, r.tail⟩, pre ++ [true]⟩ := by
  rw [d2_step_right (k := 10) (k' := 10) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some true) (by rw [d2_δ_10, if_neg hg]) (by rw [d2_w_10, if_neg hg])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s10_blank {A : List Bool → Bool} (l r : List Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨10, by decide⟩, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨6, by decide⟩, l, 0, r⟩, pre⟩ := by
  rw [d2_step_stay (k := 10) (k' := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := none) (by rw [d2_δ_10, if_pos rfl]) (by rw [d2_w_10, if_pos rfl])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s11_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨11, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨12, by decide⟩, l, g, r⟩, pre ++ [true]⟩ := by
  rw [d2_step_stay (k := 11) (k' := 12) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some true) (by rw [d2_δ_11]) (by rw [d2_w_11])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s12_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨12, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨13, by decide⟩, l, g, r⟩, pre ++ [true]⟩ := by
  rw [d2_step_stay (k := 12) (k' := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some true) (by rw [d2_δ_12]) (by rw [d2_w_12])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s13_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨13, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨14, by decide⟩, l, g, r⟩, pre ++ [false]⟩ := by
  rw [d2_step_stay (k := 13) (k' := 14) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some false) (by rw [d2_δ_13]) (by rw [d2_w_13])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s17_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨17, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨18, by decide⟩, l, g, r⟩, pre ++ [false]⟩ := by
  rw [d2_step_stay (k := 17) (k' := 18) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some false) (by rw [d2_δ_17]) (by rw [d2_w_17])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s18_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨18, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨19, by decide⟩, l, g, r⟩, pre ++ [true]⟩ := by
  rw [d2_step_stay (k := 18) (k' := 19) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some true) (by rw [d2_δ_18]) (by rw [d2_w_18])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s19_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨19, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨20, by decide⟩, l, g, r⟩, pre ++ [true]⟩ := by
  rw [d2_step_stay (k := 19) (k' := 20) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some true) (by rw [d2_δ_19]) (by rw [d2_w_19])]
  simp [TM.move, Option.toList_none, Option.toList_some]

theorem d2_s20_step {A : List Bool → Bool} (l r : List Γ₅) (g : Γ₅) (pre : List Bool) :
    d2Core.orun A 1 (⟨⟨⟨20, by decide⟩, l, g, r⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨14, by decide⟩, l, g, r⟩, pre ++ [false]⟩ := by
  rw [d2_step_stay (k := 20) (k' := 14) (by decide) (by decide) (by decide) (by decide) (by decide)
    (o := some false) (by rw [d2_δ_20]) (by rw [d2_w_20])]
  simp [TM.move, Option.toList_none, Option.toList_some]

end D2Proof
end PvsNP

