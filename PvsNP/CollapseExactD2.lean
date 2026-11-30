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

/-! ## §6 段 run 引理（段 1 / 回卷 / 发位 / 整块扫 / 找未标记 / 回左端 / 收尾扫） -/

/-- **第一段**：读头在块内 → 右走每格发 `true`，撞空白发 `false`。 -/
theorem A_run (A : List Bool → Bool) :
    ∀ (g : Γ₅) (t : List Γ₅), g ≠ 0 → (∀ x ∈ t, x ≠ 0) →
      ∀ (l : List Γ₅) (pre : List Bool),
      d2Core.orun A (t.length + 2)
          (⟨⟨⟨1, by decide⟩, l, g, t⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
        ⟨⟨⟨2, by decide⟩, (g :: t).reverse ++ l, 0, []⟩,
          pre ++ (g :: t).map (fun _ => true) ++ [false]⟩
  | g, [], hg, _, l, pre => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from by simp, OTM.orun_add,
      d2_s1_right (g := g) hg (l := l) (r := ([] : List Γ₅))]
    rw [show (([].headD (0 : Γ₅)) : Γ₅) = 0 from rfl, show ([].tail : List Γ₅) = [] from rfl]
    rw [d2_s1_blank]
    first | rfl | simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  | g, a :: t', hg, htn, l, pre => by
    rw [show (a :: t').length + 2 = 1 + (t'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add, d2_s1_right (g := g) hg (l := l) (r := a :: t')]
    rw [show ((a :: t').headD (0 : Γ₅)) = a from rfl, show (a :: t').tail = t' from rfl]
    rw [A_run A a t' (htn a (by simp)) (fun x hx => htn x (by simp [hx])) (g :: l) (pre ++ [true])]
    first | rfl | simp only [List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append]

/-- **回卷**：左侧整块非空白、右侧空白 → 一路左走，撞空白后停（不发位）。 -/
theorem B_run (A : List Bool → Bool) :
    ∀ (g : Γ₅) (l : List Γ₅), g ≠ 0 → (∀ x ∈ l, x ≠ 0) → ∀ (R : List Γ₅) (pre : List Bool),
      d2Core.orun A (l.length + 2)
          (⟨⟨⟨3, by decide⟩, l, g, R⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
        ⟨⟨⟨4, by decide⟩, [], 0, (g :: l).reverse ++ R⟩, pre⟩
  | g, [], hg, _, R, pre => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from by simp, OTM.orun_add,
      d2_s3_left (g := g) hg (l := ([] : List Γ₅)) (r := R)]
    rw [show ([].tail : List Γ₅) = [] from rfl, show (([].headD (0 : Γ₅)) : Γ₅) = 0 from rfl]
    rw [d2_s3_blank]
    rfl
  | g, a :: l', hg, hl, R, pre => by
    rw [show (a :: l').length + 2 = 1 + (l'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add, d2_s3_left (g := g) hg (l := a :: l') (r := R)]
    rw [show ((a :: l').headD (0 : Γ₅)) = a from rfl, show (a :: l').tail = l' from rfl]
    rw [B_run A a l' (hl a (by simp)) (fun x hx => hl x (by simp [hx])) (g :: R) pre]
    first | rfl | simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

/-- **发位段**：右表是 `r ++ 0 :: rest` → 右走逐格发 `bitOf`。 -/
theorem C_run (A : List Bool → Bool) :
    ∀ (g : Γ₅) (r : List Γ₅), g ≠ 0 → (∀ x ∈ r, x ≠ 0) →
      ∀ (l : List Γ₅) (rest : List Γ₅) (pre : List Bool),
      d2Core.orun A (r.length + 2)
          (⟨⟨⟨5, by decide⟩, l, g, r ++ 0 :: rest⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
        ⟨⟨⟨6, by decide⟩, r.reverse ++ g :: l, 0, rest⟩, pre ++ (g :: r).map bitOf⟩
  | g, [], hg, _, l, rest, pre => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from by simp, OTM.orun_add, List.nil_append,
      d2_s5_right (g := g) hg (l := l) (r := 0 :: rest)]
    rw [show (((0 : Γ₅) :: rest).headD (0 : Γ₅)) = 0 from rfl,
      show ((0 : Γ₅) :: rest).tail = rest from rfl]
    rw [d2_s5_blank]
    rfl
  | g, a :: r', hg, hr, l, rest, pre => by
    rw [show (a :: r').length + 2 = 1 + (r'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add, d2_s5_right (g := g) hg (l := l) (r := a :: r' ++ 0 :: rest)]
    rw [show (((a :: r' ++ 0 :: rest).headD (0 : Γ₅))) = a from rfl,
      show (a :: r' ++ 0 :: rest).tail = r' ++ 0 :: rest from rfl]
    rw [C_run A a r' (hr a (by simp)) (fun x hx => hr x (by simp [hx]))
      (g :: l) rest (pre ++ [bitOf g])]
    first | rfl | simp only [List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append]

/-! ## §6b 附加小工具（`(X ++ [0])` 的 headD / tail） -/

theorem app0_headD_of_ne {X : List Γ₅} (hX : X ≠ []) (d : Γ₅) :
    (X ++ [0]).headD d = X.headD d := by
  cases X with
  | nil => exact absurd rfl hX
  | cons a t => rfl

theorem app0_tail_of_ne {X : List Γ₅} (hX : X ≠ []) : (X ++ [0]).tail = X.tail ++ [0] := by
  cases X with
  | nil => exact absurd rfl hX
  | cons a t => rfl

/-- 标记段：整块 `cH` 的左列表等于 `replicate k cH`。 -/
theorem eq_replicate_of_marked {L : List Γ₅} (h : ∀ x ∈ L, x = cH) :
    L = List.replicate L.length cH := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ha : a = cH := h a (by simp)
    have ht : ∀ x ∈ t, x = cH := fun x hx => h x (by simp [hx])
    rw [List.length_cons, List.replicate_succ, ← ih ht, ha]

/-- **整块右扫**：从块首右扫（每格发 `true`），撞空白后回状态 6。 -/
theorem sweep_run (A : List Bool → Bool) :
    ∀ (g : Γ₅) (t : List Γ₅), g ≠ 0 → (∀ x ∈ t, x ≠ 0) →
      ∀ (l : List Γ₅) (pre : List Bool),
      d2Core.orun A (t.length + 2)
          (⟨⟨⟨10, by decide⟩, l, g, t ++ [0]⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
        ⟨⟨⟨6, by decide⟩, (g :: t).reverse ++ l, 0, []⟩,
          pre ++ (g :: t).map (fun _ => true)⟩
  | g, [], hg, _, l, pre => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from by simp, OTM.orun_add,
      show ([] : List Γ₅) ++ [0] = [0] from rfl,
      d2_s10_sweep (g := g) hg (l := l) (r := [0])]
    rw [show (([0] : List Γ₅).headD (0 : Γ₅)) = 0 from rfl, show ([0] : List Γ₅).tail = [] from rfl]
    rw [d2_s10_blank]
    first | rfl | simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  | g, a :: t', hg, htn, l, pre => by
    rw [show (a :: t').length + 2 = 1 + (t'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add,
      show ((a :: t') ++ [0]) = a :: (t' ++ [0]) from rfl,
      d2_s10_sweep (g := g) hg (l := l) (r := a :: (t' ++ [0])) (pre := pre)]
    rw [show (a :: (t' ++ [0])).headD (0 : Γ₅) = a from rfl,
      show (a :: (t' ++ [0])).tail = t' ++ [0] from rfl]
    rw [sweep_run A a t' (htn a (by simp)) (fun x hx => htn x (by simp [hx]))
      (g :: l) (pre ++ [true])]
    first | rfl | simp only [List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append]

/-- **回左端（辅助）**：`⟨8, cells ++ [0], g, R⟩` → 一路左走 `|cells|+2` 步到状态 9。 -/
theorem goback_aux (A : List Bool → Bool) :
    ∀ (cells : List Γ₅) (g : Γ₅) (R : List Γ₅) (pre : List Bool),
      g ≠ 0 → (∀ x ∈ cells, x ≠ 0) →
      d2Core.orun A (cells.length + 2)
          (⟨⟨⟨8, by decide⟩, cells ++ [0], g, R⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
        ⟨⟨⟨9, by decide⟩, [], 0, cells.reverse ++ g :: R⟩, pre⟩
  | [], g, R, pre, hg, _ => by
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from by simp, OTM.orun_add,
      show ([] : List Γ₅) ++ [0] = [0] from rfl,
      d2_s8_left (g := g) hg (l := [0]) (r := R) (pre := pre)]
    rw [show (([0] : List Γ₅).headD (0 : Γ₅)) = 0 from rfl, show ([0] : List Γ₅).tail = [] from rfl]
    rw [d2_s8_blank]
    rfl
  | a :: cells', g, R, pre, hg, hall => by
    rw [show (a :: cells').length + 2 = 1 + (cells'.length + 2) from by
        simp only [List.length_cons]; omega,
      OTM.orun_add,
      show ((a :: cells') ++ [0]) = a :: (cells' ++ [0]) from rfl,
      d2_s8_left (g := g) hg (l := a :: (cells' ++ [0])) (r := R) (pre := pre)]
    rw [show (a :: (cells' ++ [0])).headD (0 : Γ₅) = a from rfl,
      show (a :: (cells' ++ [0])).tail = cells' ++ [0] from rfl]
    rw [goback_aux A cells' a (g :: R) pre (hall a (by simp)) (fun x hx => hall x (by simp [hx]))]
    first | rfl | simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append]

/-- 标记累加的身份：`rep j ++ (cH :: R) = rep (j+1) ++ R`。 -/
theorem mark_acc : ∀ (j : ℕ) (R : List Γ₅),
    List.replicate j cH ++ (cH :: R) = List.replicate (j + 1) cH ++ R
  | 0, R => by simp
  | j + 1, R => by
    show (cH :: List.replicate j cH) ++ (cH :: R) = (cH :: List.replicate (j + 1) cH) ++ R
    rw [List.cons_append, List.cons_append, mark_acc j]

/-- **找未标记（跳 `j` 个标记 + 打标）**：`j` 个 `cH` 之后的最右未标记格写 `cH`。 -/
theorem find_run (A : List Bool → Bool) (j : ℕ) (S2 : List Γ₅) (u : Γ₅)
    (R : List Γ₅) (pre : List Bool) (hu0 : u ≠ 0) (huH : u ≠ cH) :
    d2Core.orun A (j + 1)
        (⟨⟨⟨7, by decide⟩, (List.replicate j cH ++ (u :: S2)).tail ++ [0],
          (List.replicate j cH ++ (u :: S2)).headD 0, R⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨8, by decide⟩, (S2 ++ [0]).tail, (S2 ++ [0]).headD 0,
        List.replicate j cH ++ (cH :: R)⟩, pre⟩ := by
  induction j generalizing R with
  | zero =>
    have h1 : (List.replicate 0 cH ++ (u :: S2)).tail = S2 := rfl
    have h2 : (List.replicate 0 cH ++ (u :: S2)).headD (0 : Γ₅) = u := rfl
    rw [h1, h2]
    exact d2_s7_mark (A := A) (g := u) (hg := hu0) (hgH := huH)
      (l := S2 ++ [0]) (r := R) (pre := pre)
  | succ j ih =>
    have hrep : (List.replicate (j + 1) cH ++ (u :: S2))
        = cH :: (List.replicate j cH ++ (u :: S2)) := by
      rw [List.replicate_succ, List.cons_append]
    have hX : List.replicate j cH ++ (u :: S2) ≠ [] := by simp
    have hstep : d2Core.orun A 1
        (⟨⟨⟨7, by decide⟩, (List.replicate (j + 1) cH ++ (u :: S2)).tail ++ [0],
          (List.replicate (j + 1) cH ++ (u :: S2)).headD 0, R⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
        ⟨⟨⟨7, by decide⟩, (List.replicate j cH ++ (u :: S2)).tail ++ [0],
          (List.replicate j cH ++ (u :: S2)).headD 0, cH :: R⟩, pre⟩ := by
      rw [show List.replicate (j + 1) cH ++ (u :: S2)
          = cH :: (List.replicate j cH ++ (u :: S2)) from hrep]
      rw [show (cH :: (List.replicate j cH ++ (u :: S2))).headD (0 : Γ₅) = cH from rfl,
        show (cH :: (List.replicate j cH ++ (u :: S2))).tail
            = List.replicate j cH ++ (u :: S2) from rfl]
      rw [d2_s7_skip (A := A) (l := List.replicate j cH ++ (u :: S2) ++ [0])
        (r := R) (pre := pre)]
      rw [app0_tail_of_ne (X := List.replicate j cH ++ (u :: S2)) hX,
        app0_headD_of_ne (X := List.replicate j cH ++ (u :: S2)) hX (0 : Γ₅)]
    have hrec := ih (cH :: R)
    rw [mark_acc j (cH :: R)] at hrec
    rw [show (j + 1) + 1 = 1 + (j + 1) from by omega, OTM.orun_add, hstep, hrec]

/-- **收尾左扫**：`k` 个标记 + 末尾空白 → 状态 11。 -/
theorem skip_run (A : List Bool → Bool) (k : ℕ) (R : List Γ₅) (pre : List Bool) :
    d2Core.orun A (k + 2)
        (⟨⟨⟨7, by decide⟩, List.replicate k cH ++ [0], cH, R⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨11, by decide⟩, [], 0, List.replicate k cH ++ cH :: R⟩, pre⟩ := by
  induction k generalizing R with
  | zero =>
    rw [show (0 + 2) = 1 + 1 from by simp, OTM.orun_add,
      show (List.replicate 0 cH ++ [0]) = ([0] : List Γ₅) from rfl]
    rw [d2_s7_skip (A := A) (l := ([0] : List Γ₅)) (r := R) (pre := pre)]
    rw [show (([0] : List Γ₅).headD (0 : Γ₅)) = 0 from rfl, show ([0] : List Γ₅).tail = [] from rfl]
    rw [d2_s7_done (A := A) (l := ([] : List Γ₅)) (r := cH :: R) (pre := pre)]
    rfl
  | succ k ih =>
    rw [show (k + 1 + 2) = 1 + (k + 2) from by omega, OTM.orun_add,
      show (List.replicate (k + 1) cH ++ [0]) = cH :: (List.replicate k cH ++ [0]) from by
        rw [List.replicate_succ, List.cons_append]]
    rw [d2_s7_skip (A := A) (l := cH :: (List.replicate k cH ++ [0])) (r := R) (pre := pre)]
    rw [show (cH :: (List.replicate k cH ++ [0])).headD (0 : Γ₅) = cH from rfl,
      show (cH :: (List.replicate k cH ++ [0])).tail = List.replicate k cH ++ [0] from rfl]
    have hrec := ih (cH :: R)
    rw [mark_acc k (cH :: R)] at hrec
    exact hrec

/-! ## §7 标记循环：一轮 / `m` 轮 / 收尾 -/

theorem headD_append_ne {X Y : List Γ₅} (hX : X ≠ []) (d : Γ₅) :
    (X ++ Y).headD d = X.headD d := by
  cases X with
  | nil => exact absurd rfl hX
  | cons a t => rfl

theorem tail_append_ne {X Y : List Γ₅} (hX : X ≠ []) : (X ++ Y).tail = X.tail ++ Y := by
  cases X with
  | nil => exact absurd rfl hX
  | cons a t => rfl

theorem app_last (X : List Γ₅) : X ++ cH :: [0] = (X ++ [cH]) ++ [0] := by
  rw [List.append_assoc]; rfl

theorem headD_ne_zero {L : List Γ₅} (hL : L ≠ []) (h : ∀ x ∈ L, x ≠ 0) :
    L.headD 0 ≠ 0 := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t => exact h a (by simp)

theorem tail_length_add {L : List Γ₅} (h : L ≠ []) : L.tail.length + 2 = L.length + 1 := by
  cases L with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem cons_headD_tail {L : List Γ₅} (h : L ≠ []) : L.headD (0 : Γ₅) :: L.tail = L := by
  cases L with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- **一轮**：从「右端空白、已标 `k` 个」出发，标最右未标格并整块右扫一遍。 -/
theorem iter_run (A : List Bool → Bool) (k : ℕ) (U' : List Γ₅) (u : Γ₅)
    (pre : List Bool) (hu0 : u ≠ 0) (huH : u ≠ cH)
    (hU' : ∀ x ∈ U', x ≠ 0 ∧ x ≠ cH) :
    d2Core.orun A (2 * (k + 1 + U'.length) + 4)
        (⟨⟨⟨6, by decide⟩, List.replicate k cH ++ (u :: U') ++ [0], 0, []⟩, pre⟩ :
          OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨6, by decide⟩, List.replicate (k + 1) cH ++ U' ++ [0], 0, []⟩,
        pre ++ List.replicate (k + 1 + U'.length) true⟩ := by
  have hS : List.replicate k cH ++ (u :: U') ≠ [] := by simp
  have h1 : d2Core.orun A 1
      (⟨⟨⟨6, by decide⟩, List.replicate k cH ++ (u :: U') ++ [0], 0, []⟩, pre⟩ :
        OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨7, by decide⟩, (List.replicate k cH ++ (u :: U')).tail ++ [0],
        (List.replicate k cH ++ (u :: U')).headD 0, [0]⟩, pre⟩ := by
    rw [d2_s6_step (A := A) (l := List.replicate k cH ++ (u :: U') ++ [0])
      (g := 0) (r := []) (pre := pre),
      app0_tail_of_ne (X := List.replicate k cH ++ (u :: U')) hS,
      app0_headD_of_ne (X := List.replicate k cH ++ (u :: U')) hS (0 : Γ₅),
      show (0 : Γ₅) :: ([] : List Γ₅) = [0] from rfl]
  have h2 : d2Core.orun A (k + 1)
      (⟨⟨⟨7, by decide⟩, (List.replicate k cH ++ (u :: U')).tail ++ [0],
        (List.replicate k cH ++ (u :: U')).headD 0, [0]⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨8, by decide⟩, (U' ++ [0]).tail, (U' ++ [0]).headD 0,
        List.replicate k cH ++ (cH :: [0])⟩, pre⟩ :=
    find_run A k U' u ([0] : List Γ₅) pre hu0 huH
  have h3 : d2Core.orun A (U'.length + 1)
      (⟨⟨⟨8, by decide⟩, (U' ++ [0]).tail, (U' ++ [0]).headD 0,
        List.replicate k cH ++ (cH :: [0])⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨9, by decide⟩, [], 0,
        U'.reverse ++ (List.replicate k cH ++ (cH :: [0]))⟩, pre⟩ := by
    cases U' with
    | nil =>
      rw [show (([] : List Γ₅) ++ [0]) = [0] from rfl,
        show (([0] : List Γ₅).tail) = [] from rfl,
        show (([0] : List Γ₅).headD (0 : Γ₅)) = 0 from rfl]
      exact d2_s8_blank (A := A) (l := ([] : List Γ₅))
        (r := List.replicate k cH ++ (cH :: [0])) (pre := pre)
    | cons a U'' =>
      have ha : a ≠ 0 := (hU' a (by simp)).1
      have hga := goback_aux A U'' a (List.replicate k cH ++ (cH :: [0])) pre ha
        (fun x hx => (hU' x (by simp [hx])).1)
      rw [show ((a :: U'') ++ [0]) = a :: (U'' ++ [0]) from rfl,
        show (a :: (U'' ++ [0])).tail = U'' ++ [0] from rfl,
        show (a :: (U'' ++ [0])).headD (0 : Γ₅) = a from rfl,
        show ((a :: U'').length + 1) = U''.length + 2 from by simp [List.length_cons],
        show (a :: U'').reverse = U''.reverse ++ [a] from List.reverse_cons,
        List.append_assoc, List.singleton_append]
      exact hga
  set cells : List Γ₅ := U'.reverse ++ List.replicate (k + 1) cH with hcells_def
  have hR'' : U'.reverse ++ (List.replicate k cH ++ (cH :: [0])) = cells ++ [0] := by
    rw [hcells_def, List.append_assoc, mark_acc k ([0] : List Γ₅)]
  have h4 : d2Core.orun A 1
      (⟨⟨⟨9, by decide⟩, [], 0,
        U'.reverse ++ (List.replicate k cH ++ (cH :: [0]))⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨10, by decide⟩, [0], (cells ++ [0]).headD 0, (cells ++ [0]).tail⟩, pre⟩ := by
    rw [hR'', d2_s9_step (A := A) (l := ([] : List Γ₅)) (g := 0) (pre := pre),
      show ((0 : Γ₅) :: ([] : List Γ₅)) = [0] from rfl]
  have hcells_ne : cells ≠ [] := by simp [hcells_def]
  have hall_cells : ∀ x ∈ cells, x ≠ 0 := by
    intro x hx
    rw [hcells_def] at hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with hU | hM
    · exact (hU' x (by simpa using hU)).1
    · rw [hM.2]; exact cH_ne_zero
  have h5 : d2Core.orun A (cells.length + 1)
      (⟨⟨⟨10, by decide⟩, [0], (cells ++ [0]).headD 0, (cells ++ [0]).tail⟩, pre⟩ :
        OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨6, by decide⟩, cells.reverse ++ [0], 0, []⟩,
        pre ++ List.replicate cells.length true⟩ := by
    have hs := sweep_run A (cells.headD 0) cells.tail (headD_ne_zero hcells_ne hall_cells)
      (fun x hx => hall_cells x (List.mem_of_mem_tail hx)) (([0] : List Γ₅)) pre
    rw [tail_length_add hcells_ne, map_true_eq_replicate] at hs
    rw [headD_append_ne hcells_ne (0 : Γ₅), tail_append_ne hcells_ne, hs,
      cons_headD_tail hcells_ne]
  have hchain : d2Core.orun A (((1 + (k + 1)) + (U'.length + 1)) + 1 + (cells.length + 1))
      (⟨⟨⟨6, by decide⟩, List.replicate k cH ++ (u :: U') ++ [0], 0, []⟩, pre⟩ :
        OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨6, by decide⟩, cells.reverse ++ [0], 0, []⟩,
        pre ++ List.replicate cells.length true⟩ := by
    refine d2_run_add ?_ h5
    exact d2_run_add (d2_run_add (d2_run_add h1 h2) h3) h4
  rw [show (((1 + (k + 1)) + (U'.length + 1)) + 1 + (cells.length + 1))
        = 2 * (k + 1 + U'.length) + 4 from by
      rw [hcells_def]
      simp only [List.length_append, List.length_replicate, List.length_reverse]
      omega] at hchain
  rw [hchain]
  have hrev : cells.reverse ++ [0] = List.replicate (k + 1) cH ++ U' ++ [0] := by
    rw [hcells_def, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
      List.append_assoc]
  have hlen : cells.length = k + 1 + U'.length := by
    rw [hcells_def]
    simp only [List.length_append, List.length_replicate, List.length_reverse]
    omega
  rw [hrev, hlen]

/-- **`m` 轮**：`k` 个标记、`U` 个未标记出发，跑 `m` 轮（`m ≤ |U|`）。 -/
theorem loop_run (A : List Bool → Bool) :
    ∀ (m : ℕ) (k : ℕ) (U : List Γ₅) (pre : List Bool),
      (∀ x ∈ U, x ≠ 0 ∧ x ≠ cH) → m ≤ U.length →
      d2Core.orun A (m * (2 * (k + U.length) + 4))
          (⟨⟨⟨6, by decide⟩, List.replicate k cH ++ U ++ [0], 0, []⟩, pre⟩ :
            OCfg (Fin 21) Γ₅) =
        ⟨⟨⟨6, by decide⟩, List.replicate (k + m) cH ++ U.drop m ++ [0], 0, []⟩,
          pre ++ List.replicate (m * (k + U.length)) true⟩ := by
  intro m
  induction m with
  | zero =>
    intro k U pre hU hlen
    rw [show (0 : ℕ) * (2 * (k + U.length) + 4) = 0 from Nat.zero_mul _,
      show pre ++ List.replicate (0 * (k + U.length)) true = pre from by
        rw [Nat.zero_mul, List.replicate, List.append_nil]]
    rfl
  | succ m ih =>
    intro k U pre hU hlen
    have hne : U ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    cases U with
    | nil => exact absurd rfl hne
    | cons u U' =>
      have hu : u ≠ 0 ∧ u ≠ cH := hU u (by simp)
      have hU' : ∀ x ∈ U', x ≠ 0 ∧ x ≠ cH := fun x hx => hU x (by simp [hx])
      have hlen' : m ≤ U'.length := by simpa using hlen
      have h1 := iter_run A k U' u pre hu.1 hu.2 hU'
      have h2 := ih (k + 1) U' (pre ++ List.replicate (k + 1 + U'.length) true) hU' hlen'
      rw [show (m + 1) * (2 * (k + (u :: U').length) + 4)
          = (2 * (k + 1 + U'.length) + 4) + m * (2 * ((k + 1) + U'.length) + 4) from by
        simp only [List.length_cons]; ring,
        d2_run_add h1 h2]
      have hcfg_eq : (⟨⟨6, by decide⟩, List.replicate ((k + 1) + m) cH ++ U'.drop m ++ [0],
            0, []⟩ : Cfg (Fin 21) Γ₅) =
          ⟨⟨6, by decide⟩, List.replicate (k + (m + 1)) cH ++ (u :: U').drop (m + 1) ++ [0],
            0, []⟩ := by
        rw [show (u :: U').drop (m + 1) = U'.drop m from rfl,
          show (k + 1) + m = k + (m + 1) from by omega]
      have hbuf_eq : pre ++ List.replicate (k + 1 + U'.length) true
            ++ List.replicate (m * ((k + 1) + U'.length)) true
          = pre ++ List.replicate ((m + 1) * (k + (u :: U').length)) true := by
        rw [List.append_assoc, ← List.replicate_add,
          show (k + 1 + U'.length) + m * ((k + 1) + U'.length)
              = (m + 1) * (k + (u :: U').length) from by
            simp only [List.length_cons]; ring]
      rw [hcfg_eq, hbuf_eq]

/-- **收尾**：`n ≥ 1` 个标记 → 左扫全标记、撞空白、进 ask，再发 `1,1,0`。 -/
theorem finish_run (A : List Bool → Bool) (n : ℕ) (hn : 1 ≤ n) (pre : List Bool) :
    d2Core.orun A (n + 5)
        (⟨⟨⟨6, by decide⟩, List.replicate n cH ++ [0], 0, []⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨14, by decide⟩, [], 0, List.replicate (n - 1) cH ++ cH :: [0]⟩,
        pre ++ [true, true, false]⟩ := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 : d2Core.orun A 1
      (⟨⟨⟨6, by decide⟩, List.replicate (n' + 1) cH ++ [0], 0, []⟩, pre⟩ :
        OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨7, by decide⟩, List.replicate n' cH ++ [0], cH, [0]⟩, pre⟩ := by
    rw [d2_s6_step (A := A) (l := List.replicate (n' + 1) cH ++ [0]) (g := 0) (r := [])
      (pre := pre),
      show (List.replicate (n' + 1) cH ++ [0]) = cH :: (List.replicate n' cH ++ [0]) from by
        rw [List.replicate_succ, List.cons_append],
      show (cH :: (List.replicate n' cH ++ [0])).headD (0 : Γ₅) = cH from rfl,
      show (cH :: (List.replicate n' cH ++ [0])).tail = List.replicate n' cH ++ [0] from rfl,
      show (0 : Γ₅) :: ([] : List Γ₅) = [0] from rfl]
  have h2 : d2Core.orun A (n' + 2)
      (⟨⟨⟨7, by decide⟩, List.replicate n' cH ++ [0], cH, [0]⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨11, by decide⟩, [], 0, List.replicate n' cH ++ cH :: [0]⟩, pre⟩ :=
    skip_run A n' ([0] : List Γ₅) pre
  have h3 : d2Core.orun A 1
      (⟨⟨⟨11, by decide⟩, [], 0, List.replicate n' cH ++ cH :: [0]⟩, pre⟩ :
        OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨12, by decide⟩, [], 0, List.replicate n' cH ++ cH :: [0]⟩, pre ++ [true]⟩ :=
    d2_s11_step (A := A) (l := []) (g := 0) (r := List.replicate n' cH ++ cH :: [0]) (pre := pre)
  have h4 : d2Core.orun A 1
      (⟨⟨⟨12, by decide⟩, [], 0, List.replicate n' cH ++ cH :: [0]⟩, pre ++ [true]⟩ :
        OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨13, by decide⟩, [], 0, List.replicate n' cH ++ cH :: [0]⟩,
        pre ++ [true] ++ [true]⟩ :=
    d2_s12_step (A := A) (l := []) (g := 0) (r := List.replicate n' cH ++ cH :: [0])
      (pre := pre ++ [true])
  have h5 : d2Core.orun A 1
      (⟨⟨⟨13, by decide⟩, [], 0, List.replicate n' cH ++ cH :: [0]⟩,
        pre ++ [true] ++ [true]⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨14, by decide⟩, [], 0, List.replicate n' cH ++ cH :: [0]⟩,
        pre ++ [true] ++ [true] ++ [false]⟩ :=
    d2_s13_step (A := A) (l := []) (g := 0) (r := List.replicate n' cH ++ cH :: [0])
      (pre := pre ++ [true] ++ [true])
  have hchain : d2Core.orun A (1 + (n' + 2) + 1 + 1 + 1)
      (⟨⟨⟨6, by decide⟩, List.replicate (n' + 1) cH ++ [0], 0, []⟩, pre⟩ :
        OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨14, by decide⟩, [], 0, List.replicate n' cH ++ cH :: [0]⟩,
        pre ++ [true] ++ [true] ++ [false]⟩ :=
    d2_run_add (d2_run_add (d2_run_add (d2_run_add h1 h2) h3) h4) h5
  rw [show (1 + (n' + 2) + 1 + 1 + 1) = (n' + 1) + 5 from by omega] at hchain
  rw [hchain]
  rw [show (n' + 1 - 1) = n' from rfl,
    show (pre ++ [true] ++ [true] ++ [false]) = pre ++ [true, true, false] from by
      simp [List.append_assoc]]

/-! ## §8 整台核机器（从 `oinit` 出发） -/

/-- `b` 全空白/非空白判断的辅助：`b.headD 0 :: b.tail = b`（`b ≠ []`）。 -/
theorem core_headD_cons {b : List Γ₅} (h : b ≠ []) : b.headD 0 :: b.tail = b := by
  cases b with
  | nil => exact absurd rfl h
  | cons g t => rfl

/-- **核机器整段**（`n = |b| ≥ 1`）：`2n² + 8n + 10` 步。 -/
theorem core_run (A : List Bool → Bool) (b : List Γ₅) (hne : b ≠ [])
    (hall : ∀ x ∈ b, x ≠ 0) (hallH : ∀ x ∈ b, x ≠ cH) (pre : List Bool) :
    d2Core.orun A (2 * b.length * b.length + 8 * b.length + 10)
        (⟨⟨⟨0, by decide⟩, [], b.headD 0, b.tail⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨14, by decide⟩, [], 0, List.replicate (b.length - 1) cH ++ cH :: [0]⟩,
        pre ++ b.map (fun _ => true) ++ [false] ++ b.map bitOf
          ++ List.replicate (b.length * b.length) true ++ [true, true, false]⟩ := by
  set B0 : List Bool := pre ++ b.map (fun _ => true) ++ [false] with hB0
  set B1 : List Bool := B0 ++ b.map bitOf with hB1
  have hlen1 : 1 ≤ b.length := by
    have h0 : b.length ≠ 0 := by simpa using hne
    omega
  -- ① 第一段：`1ⁿ0`
  have hp1 : d2Core.orun A (b.length + 1)
      (⟨⟨⟨0, by decide⟩, [], b.headD 0, b.tail⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨2, by decide⟩, b.reverse, 0, []⟩, B0⟩ := by
    cases b with
    | nil => exact absurd rfl hne
    | cons g t =>
      have hg : g ≠ 0 := hall g (by simp)
      have hcfg : (⟨⟨⟨0, by decide⟩, [], (g :: t).headD 0, (g :: t).tail⟩, pre⟩ :
          OCfg (Fin 21) Γ₅) = ⟨⟨⟨0, by decide⟩, [], g, t⟩, pre⟩ := rfl
      rw [hcfg]
      have hstep : d2Core.orun A 1
          (⟨⟨⟨0, by decide⟩, [], g, t⟩, pre⟩ : OCfg (Fin 21) Γ₅) =
          ⟨⟨⟨1, by decide⟩, [g], t.headD 0, t.tail⟩, pre ++ [true]⟩ :=
        d2_s0_right (A := A) (g := g) hg (l := ([] : List Γ₅)) (r := t) (pre := pre)
      cases t with
      | nil =>
        rw [show ((g :: []).length + 1) = 1 + 1 from by simp, OTM.orun_add, hstep,
          show ([].headD (0 : Γ₅)) = 0 from rfl, show ([].tail : List Γ₅) = [] from rfl,
          d2_s1_blank (A := A) (l := [g]) (r := ([] : List Γ₅)) (pre := pre ++ [true]), hB0]
        rfl
      | cons a t' =>
        have ha : a ≠ 0 := hall a (by simp)
        have ht' : ∀ x ∈ t', x ≠ 0 := fun x hx => hall x (by simp [hx])
        rw [show ((g :: a :: t').length + 1) = 1 + (t'.length + 2) from by
            simp only [List.length_cons]; omega,
          OTM.orun_add, hstep,
          show ((a :: t').headD (0 : Γ₅)) = a from rfl, show (a :: t').tail = t' from rfl,
          A_run A a t' ha ht' [g] (pre ++ [true]), hB0]
        simp [List.reverse_cons, List.append_assoc]
  -- ② 回卷到块左
  have hp2a : d2Core.orun A (b.length + 2)
      (⟨⟨⟨2, by decide⟩, b.reverse, 0, []⟩, B0⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨4, by decide⟩, [], 0, b ++ [0]⟩, B0⟩ := by
    have hbr : b.reverse ≠ [] := by simp [hne]
    have hrev : ∀ x ∈ b.reverse, x ≠ 0 := fun x hx => hall x (by simpa using hx)
    have hlast : b.reverse.headD (0 : Γ₅) ≠ 0 := headD_ne_zero hbr hrev
    have hcell : b.reverse.headD (0 : Γ₅) :: b.reverse.tail = b.reverse := cons_headD_tail hbr
    have hlen1 : 1 ≤ b.length := by
      have h0 : b.length ≠ 0 := by simpa using hne
      omega
    rw [show (b.length + 2) = 1 + (b.reverse.tail.length + 2) from by
        simp only [List.length_tail, List.length_reverse]; omega,
      OTM.orun_add,
      d2_s2_step (A := A) (l := b.reverse) (g := 0) (r := ([] : List Γ₅)) (pre := B0),
      show ((0 : Γ₅) :: ([] : List Γ₅)) = [0] from rfl,
      B_run A (b.reverse.headD 0) (b.reverse.tail) hlast
        (fun x hx => hrev x (List.mem_of_mem_tail hx)) [0] B0,
      hcell, List.reverse_reverse]
  -- ③ 第二遍发 `x`
  have hp2b : d2Core.orun A (b.length + 2)
      (⟨⟨⟨4, by decide⟩, [], 0, b ++ [0]⟩, B0⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨6, by decide⟩, b.reverse ++ [0], 0, []⟩, B1⟩ := by
    cases b with
    | nil => exact absurd rfl hne
    | cons g t =>
      have hg : g ≠ 0 := hall g (by simp)
      have ht' : ∀ x ∈ t, x ≠ 0 := fun x hx => hall x (by simp [hx])
      rw [show ((g :: t).length + 2) = 1 + (t.length + 2) from by
          simp only [List.length_cons]; omega,
        OTM.orun_add,
        d2_s4_step (A := A) (l := ([] : List Γ₅)) (g := 0) (r := (g :: t) ++ [0]) (pre := B0),
        show ((((g :: t) ++ [0]) : List Γ₅).headD (0 : Γ₅)) = g from by simp,
        show (((g :: t) ++ [0]) : List Γ₅).tail = t ++ [0] from by simp,
        C_run A g t hg ht' [0] [] B0,
        hB1]
      simp [List.reverse_cons, List.append_assoc]
  -- ④ 标记循环：`n` 轮发 `n²` 个 `true`
  have hp3 : d2Core.orun A (b.length * (2 * (0 + b.reverse.length) + 4))
      (⟨⟨⟨6, by decide⟩, List.replicate 0 cH ++ b.reverse ++ [0], 0, []⟩, B1⟩ :
        OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨6, by decide⟩, List.replicate (0 + b.length) cH ++ b.reverse.drop b.length ++ [0],
        0, []⟩, B1 ++ List.replicate (b.length * (0 + b.reverse.length)) true⟩ :=
    loop_run A b.length 0 b.reverse B1
      (fun x hx => ⟨hall x (by simpa using hx), hallH x (by simpa using hx)⟩)
      (by rw [List.length_reverse])
  -- ⑤ 收尾
  have hp4 : d2Core.orun A (b.length + 5)
      (⟨⟨⟨6, by decide⟩,
        List.replicate (0 + b.length) cH ++ b.reverse.drop b.length ++ [0], 0, []⟩,
        B1 ++ List.replicate (b.length * (0 + b.reverse.length)) true⟩ : OCfg (Fin 21) Γ₅) =
      ⟨⟨⟨14, by decide⟩, [], 0, List.replicate (b.length - 1) cH ++ cH :: [0]⟩,
        B1 ++ List.replicate (b.length * (0 + b.reverse.length)) true
          ++ [true, true, false]⟩ := by
    have hdrop : b.reverse.drop b.length = [] := by
      rw [← List.length_reverse]
      exact List.drop_length
    rw [show (List.replicate (0 + b.length) cH ++ b.reverse.drop b.length ++ [0])
        = (List.replicate b.length cH ++ [0]) from by
          rw [hdrop, Nat.zero_add, List.append_nil]]
    exact finish_run A b.length hlen1 _
  -- 拼
  have hchain := d2_run_add (d2_run_add (d2_run_add hp1 hp2a) hp2b) hp3
  have hfull := d2_run_add hchain hp4
  rw [show (b.length + 1) + (b.length + 2) + (b.length + 2)
        + b.length * (2 * (0 + b.reverse.length) + 4) + (b.length + 5)
      = 2 * b.length * b.length + 8 * b.length + 10 from by
    rw [List.length_reverse]; ring] at hfull
  rw [hfull, hB1, hB0, List.length_reverse, Nat.zero_add]

/-! ## §9 交付：从 `oinit` 到询问态 -/

/-- `blkOf` 的格子都不是 `cH`（标记符）。 -/
theorem blkOf_ne_cH (x : List Bool) : ∀ g ∈ blkOf x, g ≠ cH := by
  intro g hg
  simp only [blkOf, List.mem_map] at hg
  obtain ⟨b, _, hb⟩ := hg
  subst hb
  cases b
  · intro h
    exact cH_ne_cX h.symm
  · intro h
    exact cH_ne_c1 h.symm

/-- **空输入支**：`5` 步停在询问态，缓冲 = `unary 0 ++ [] ++ unary 2`。 -/
theorem d2_run_nil (A : List Bool → Bool) :
    d2Core.orun A 5 (d2Core.oinit ([] : List Bool)) =
      ⟨⟨⟨14, by decide⟩, [], 0, []⟩,
        CodeBits.unary 0 ++ ([] : List Bool) ++ CodeBits.unary (0 * 0 + 2)⟩ := by
  rw [show d2Core.oinit ([] : List Bool)
      = (⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), []⟩, []⟩ : OCfg (Fin 21) Γ₅) from rfl]
  show d2Core.orun A (1 + (1 + (1 + (1 + 1))))
      (⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), []⟩, []⟩ : OCfg (Fin 21) Γ₅) = _
  rw [OTM.orun_add, OTM.orun_add, OTM.orun_add, OTM.orun_add,
    d2_s0_blank (A := A) (l := ([] : List Γ₅)) (r := ([] : List Γ₅)) (pre := ([] : List Bool)),
    d2_s17_step (A := A) (l := ([] : List Γ₅)) (r := ([] : List Γ₅)) (g := (0 : Γ₅)),
    d2_s18_step (A := A) (l := ([] : List Γ₅)) (r := ([] : List Γ₅)) (g := (0 : Γ₅)),
    d2_s19_step (A := A) (l := ([] : List Γ₅)) (r := ([] : List Γ₅)) (g := (0 : Γ₅)),
    d2_s20_step (A := A) (l := ([] : List Γ₅)) (r := ([] : List Γ₅)) (g := (0 : Γ₅))]
  simp [CodeBits.unary]

/-- **非空输入支**（`n = |x| ≥ 1`）：`2n² + 8n + 10` 步停在询问态。 -/
theorem d2_run_pos (A : List Bool → Bool) (b : Bool) (bs : List Bool) :
    d2Core.orun A (2 * (b :: bs).length * (b :: bs).length + 8 * (b :: bs).length + 10)
        (d2Core.oinit (b :: bs)) =
      ⟨⟨⟨14, by decide⟩, [], 0,
          List.replicate ((b :: bs).length - 1) cH ++ cH :: [0]⟩,
        CodeBits.unary (b :: bs).length ++ (b :: bs)
          ++ CodeBits.unary ((b :: bs).length * (b :: bs).length + 2)⟩ := by
  have hinit : d2Core.oinit (b :: bs) =
      (⟨⟨⟨0, by decide⟩, [], (blkOf (b :: bs)).headD 0, (blkOf (b :: bs)).tail⟩,
        ([] : List Bool)⟩ : OCfg (Fin 21) Γ₅) := by
    simp [OTM.oinit, TM.init, blkOf, d2Core]
  have hmapT : (blkOf (b :: bs)).map (fun _ => true)
      = List.replicate (b :: bs).length true := by
    rw [show (fun _ => true : Γ₅ → Bool) = Function.const Γ₅ true from rfl,
      List.map_const, blkOf_length]
  have hbuf2 : List.replicate ((b :: bs).length * (b :: bs).length) true
        ++ [true, true, false]
      = CodeBits.unary ((b :: bs).length * (b :: bs).length + 2) := by
    rw [CodeBits.unary, List.replicate_add, List.append_assoc]
    rfl
  have h := core_run A (blkOf (b :: bs)) (blkOf_ne_nil (by simp))
    (blkOf_ne_zero _) (blkOf_ne_cH _) ([] : List Bool)
  rw [blkOf_length] at h
  rw [hinit]
  refine h.trans ?_
  congr 1
  simp only [List.nil_append, hmapT, map_bitOf_blkOf, hbuf2, List.append_assoc, CodeBits.unary]

/-! ## §10 打包：`d2OTM = d2Core ∘ codeEmitOTM (codeTail s)` -/

theorem d2_ask_ne_accept : d2Core.ask ≠ d2Core.accept := by decide
theorem d2_ask_ne_reject : d2Core.ask ≠ d2Core.reject := by decide
theorem d2_accept_ne_reject : d2Core.accept ≠ d2Core.reject := by decide

/-- 核机器的步数函数（`|x| = 0` 走 5 步支路）。 -/
def d2T (n : ℕ) : ℕ := if n = 0 then 5 else 2 * n * n + 8 * n + 10

/-- **整段运行**：`d2T |x|` 步后停在询问态，缓冲 = `unary|x| ++ x ++ unary(|x|²+2)`。 -/
theorem d2_run (A : List Bool → Bool) (x : List Bool) :
    ∃ (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
      d2Core.orun A (d2T x.length) (d2Core.oinit x) =
        ⟨⟨d2Core.ask, l, a, r⟩,
          CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length * x.length + 2)⟩ := by
  cases x with
  | nil =>
    refine ⟨[], 0, [], ?_⟩
    rw [show d2T ([] : List Bool).length = 5 from by simp [d2T]]
    exact d2_run_nil A
  | cons b bs =>
    refine ⟨[], 0, List.replicate ((b :: bs).length - 1) cH ++ cH :: [0], ?_⟩
    rw [show d2T (b :: bs).length = 2 * (b :: bs).length * (b :: bs).length
        + 8 * (b :: bs).length + 10 from by
      have h0 : (b :: bs).length ≠ 0 := by simp
      simp [d2T, h0]]
    exact d2_run_pos A b bs

/-- 复合机：`d2Core` 交出 `unary ++ x ++ unary`，再串 `codeEmitOTM (codeTail s)`。 -/
abbrev d2OTM (s : SpaceDecider) : OTM (Fin 21 ⊕ Fin ((codeTail s).length + 3)) Γ₅ :=
  d2Core.oseq (codeEmitOTM (codeTail s))

theorem oseqD2_ask_ne_accept (C : List Bool) :
    (d2Core.oseq (codeEmitOTM C)).ask ≠ (d2Core.oseq (codeEmitOTM C)).accept := by
  intro h
  have h2 : (codeEmitOTM C).ask = (codeEmitOTM C).accept := by
    have := congrArg (fun q : Fin 21 ⊕ Fin (C.length + 3) =>
      match q with | Sum.inl _ => (codeEmitOTM C).ask | Sum.inr y => y) h
    simpa only [OTM.oseq] using this
  have h3 : ((codeEmitOTM C).ask).val = ((codeEmitOTM C).accept).val := congrArg Fin.val h2
  have h4 : C.length = C.length + 1 := h3
  omega

theorem oseqD2_ask_ne_reject (C : List Bool) :
    (d2Core.oseq (codeEmitOTM C)).ask ≠ (d2Core.oseq (codeEmitOTM C)).reject := by
  intro h
  have h2 : (codeEmitOTM C).ask = (codeEmitOTM C).reject := by
    have := congrArg (fun q : Fin 21 ⊕ Fin (C.length + 3) =>
      match q with | Sum.inl _ => (codeEmitOTM C).ask | Sum.inr y => y) h
    simpa only [OTM.oseq] using this
  have h3 : ((codeEmitOTM C).ask).val = ((codeEmitOTM C).reject).val := congrArg Fin.val h2
  have h4 : C.length = C.length + 2 := h3
  omega

theorem oseqD2_accept_ne_reject (C : List Bool) :
    (d2Core.oseq (codeEmitOTM C)).accept ≠ (d2Core.oseq (codeEmitOTM C)).reject := by
  intro h
  have h2 : (codeEmitOTM C).accept = (codeEmitOTM C).reject := by
    have := congrArg (fun q : Fin 21 ⊕ Fin (C.length + 3) =>
      match q with | Sum.inl _ => (codeEmitOTM C).accept | Sum.inr y => y) h
    simpa only [OTM.oseq] using this
  have h3 : ((codeEmitOTM C).accept).val = ((codeEmitOTM C).reject).val := congrArg Fin.val h2
  have h4 : C.length + 1 = C.length + 2 := h3
  omega

/-- **复合机运行**：`d2T |x| + 1 + |codeTail s|` 步停在询问态，缓冲 = `codeQuery s x (|x|²+2)`。 -/
theorem d2OTM_run (s : SpaceDecider) (x : List Bool) :
    ∃ (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
      (d2OTM s).orun codeOracle2 (d2T x.length + 1 + (codeTail s).length)
          ((d2OTM s).oinit x) =
        ⟨⟨(d2OTM s).ask, l, a, r⟩, codeQuery s x (x.length * x.length + 2)⟩ := by
  obtain ⟨l, a, r, hcore⟩ := d2_run codeOracle2 x
  have hstate : (d2Core.orun codeOracle2 (d2T x.length) (d2Core.oinit x)).cfg.state
      = d2Core.ask := by
    rw [hcore]
  have hgood := OTM.good_of_endpoint_ask d2Core codeOracle2
    d2_ask_ne_accept d2_ask_ne_reject rfl rfl hstate
  have hbl : d2Core.blank = (codeEmitOTM (codeTail s)).blank := rfl
  have hrun := OSeqProof.run_oseq (M := d2Core) (N := codeEmitOTM (codeTail s)) hbl
    codeOracle2 (d2Core.oinit x) (d2T x.length) hgood hstate (codeTail s).length
  rw [hcore] at hrun
  have hE := codeEmit_run (codeTail s) codeOracle2
    (CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length * x.length + 2)) l a r
  rw [hE] at hrun
  have hbuf : (CodeBits.unary x.length ++ x ++ CodeBits.unary (x.length * x.length + 2))
      ++ codeTail s = codeQuery s x (x.length * x.length + 2) := by rw [codeQuery]
  rw [hbuf] at hrun
  refine ⟨l, a, r, ?_⟩
  rw [oseq_oinit]
  exact hrun

/-- **`d = 2` 的精确打印机**：复合机在 `d2T n + 1 + |codeTail s|` 步内停在询问态，
缓冲逐字等于 `codeQuery s x (|x|²+2)`。 -/
theorem printsExactQueryAt_sq (s : SpaceDecider) :
    PrintsExactQueryAt s (fun n => n * n + 2) := by
  let K : ℕ := Fintype.card (Fin 21 ⊕ Fin ((codeTail s).length + 3))
  let e : (Fin 21 ⊕ Fin ((codeTail s).length + 3)) ≃ Fin K := Fintype.equivFin _
  let M : OTM (Fin K) (Fin 5) := (d2OTM s).reindex e
  refine ⟨K, 5, M, (fun n => d2T n + 1 + (codeTail s).length), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨20 + (codeTail s).length, 2, fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn
      show d2T 0 + 1 + (codeTail s).length ≤ (20 + (codeTail s).length) * (0 + 1) ^ 2
      simp [d2T]
    · show d2T n + 1 + (codeTail s).length ≤ (20 + (codeTail s).length) * (n + 1) ^ 2
      have hT : d2T n = 2 * n * n + 8 * n + 10 := by simp [d2T, hn]
      rw [hT]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hsq : 1 ≤ (n + 1) ^ 2 := by nlinarith
      have ht2 : (codeTail s).length ≤ (codeTail s).length * (n + 1) ^ 2 := by
        calc (codeTail s).length = (codeTail s).length * 1 := by ring
          _ ≤ (codeTail s).length * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
      have hkey : 2 * n * n + 8 * n + 10 + 1 ≤ 20 * (n + 1) ^ 2 := by nlinarith
      calc 2 * n * n + 8 * n + 10 + 1 + (codeTail s).length
          ≤ 20 * (n + 1) ^ 2 + (codeTail s).length := Nat.add_le_add_right hkey _
        _ ≤ 20 * (n + 1) ^ 2 + (codeTail s).length * (n + 1) ^ 2 :=
            Nat.add_le_add_left ht2 _
        _ = (20 + (codeTail s).length) * (n + 1) ^ 2 := by ring
  · intro h
    exact oseqD2_ask_ne_accept (codeTail s) (e.injective h)
  · intro h
    exact oseqD2_ask_ne_reject (codeTail s) (e.injective h)
  · rfl
  · rfl
  · intro h
    exact oseqD2_accept_ne_reject (codeTail s) (e.injective h)
  · intro x
    obtain ⟨l, a, r, hrun⟩ := d2OTM_run s x
    have h1 : M.orun codeOracle2 (d2T x.length + 1 + (codeTail s).length) (M.oinit x)
        = OCfg.reindex e ⟨⟨(d2OTM s).ask, l, a, r⟩,
            codeQuery s x (x.length * x.length + 2)⟩ := by
      rw [OTMProof.reindex_oinit, OTMProof.reindex_orun, hrun]
    exact ⟨by rw [h1]; rfl, by rw [h1]; rfl⟩

end D2Proof

/-- **义务 A 的 `d = 2` 分支**：`s.d = 2 ⇒ PrintsExactQuery s`（可直接塞进 `ExactGapSmallD`）。 -/
theorem ExactGapD2 (s : SpaceDecider) (hd : s.d = 2) : PrintsExactQuery s := by
  obtain ⟨k, m, M, T, hP, h1, h2, h3, h4, h5, hpt⟩ := D2Proof.printsExactQueryAt_sq s
  refine ⟨k, m, M, T, hP, h1, h2, h3, h4, h5, fun x => ?_⟩
  obtain ⟨hs, hb⟩ := hpt x
  refine ⟨hs, ?_⟩
  rw [hd]
  dsimp only
  rw [pow_two]
  exact hb

/-- `ExactGapSmallD` 的 `d = 2` 分支别名（喂 `Or.inr h2` 用）。 -/
theorem ExactGapSmallD_d2 (s : SpaceDecider) (h2 : s.d = 2) : PrintsExactQuery s :=
  ExactGapD2 s h2

end PvsNP

#print axioms PvsNP.D2Proof.d2_run_nil
#print axioms PvsNP.D2Proof.d2_run_pos
#print axioms PvsNP.D2Proof.core_run
#print axioms PvsNP.D2Proof.d2_run
#print axioms PvsNP.D2Proof.d2OTM_run
#print axioms PvsNP.D2Proof.printsExactQueryAt_sq
#print axioms PvsNP.ExactGapD2
#print axioms PvsNP.ExactGapSmallD_d2
