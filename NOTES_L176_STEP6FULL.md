# L176 · `step6` 总接口：选择段 + 三支 = **一条 `run`**

**文件**：`PvsNP/UniversalStep6FullL176.lean`（新文件，不改任何已存在 `.lean`）
**门**：`nice -n 10 lake env lean PvsNP/UniversalStep6FullL176.lean` → **EXIT=0**
（九条 `#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`；零 sorry/admit/新 axiom）

> ⚠️ **文件名**：任务写 `PvsNP/UniversalStep6Full.lean`，但**那个文件 L74 已占用**（`proj6` 投影同态 +
> `mkB` 判据 + 锚计数守恒，481 行）。按红线「不改任何已存在 `.lean`」，交付放 `UniversalStep6FullL176.lean`
> （与 L169 的处理一致）。
>
> ⚠️ **前置 olean**：`UniversalStep6SelectDone.olean` 原来缺，先跑了
> `nice -n 10 lake env lean -o .lake/build/lib/lean/PvsNP/UniversalStep6SelectDone.olean PvsNP/UniversalStep6SelectDone.lean`（EXIT=0）。

---

## §1 判词（先给结论）

| 项 | 结果 |
|---|---|
| `step6_full` 成没成 | ✅ **成**：一台机器、一条 `run`，`1 + K6steps d w n m` 步 |
| 选择段那 1 步与支内步数合上了吗 | ✅ 合上（`TM.run_add` + 一步派发引理 + `lift_run`） |
| 不停机合上了吗 | ✅ `step6_full_no_halt`：**整条 `run`** 沿途不停机（入口 1 步 + 支内全程） |
| 三支实例 | ✅ `step6_full_{right,left,stay}`，假设与 L169/L175 **逐字相同**（零重复证明） |
| 总步数 | `1 + K6steps d w n m`；界 `≤ 14d + 12` |
| 总状态数 | `K6b + 1`（新增入口 1 个）；修正账 `K6b + 3 ≤ 11d + 26` |

---

## §2 这台机器（为什么必须多 1 个状态）

```lean
noncomputable def step6FullTM {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) (d : Step6Dir) :
    TM (Option (Step6Q k)) Sym6 where
  start  := none
  accept := some (step6TM U w).accept
  reject := some (step6TM U w).reject
  blank  := (step6TM U w).blank
  inp    := (step6TM U w).inp
  δ := fun s a =>
    match s with
    | none   => (some (selTarget k d), a, Dir.stay)          -- 一步派发，带子不动
    | some q => (fun r => (some r.1, r.2.1, r.2.2)) ((step6TM U w).δ q a)   -- 之后逐字是 step6TM
```

**为什么不用「把入口态塞进 `Step6Q` 里某个空闲状态」**（那样状态增量就是 0）：
`step6TM` 的 δ 在 `Step6Q` 上是**全定义**的，改 δ 就必须证「支内 `run` 永不回到那个入口态」——
没有这条定理，`lift_run` 的 `hδ`（要求 `∀ q, L.δ q a = M.δ q a`）过不去。所以用一个**全新的 summand**
（`Option` 的 `none`）把入口隔开：`none` 只做派发、`some` 侧与 `step6TM` **逐字同步**，`hδ` 就是 `rfl`。

## §3 最终定理签名（逐字）

```lean
theorem step6_full {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    (l : List Sym6) (a : Sym6) (r : List Sym6) (n m : ℕ)
    {cout : Cfg (Step6Q k) Sym6}
    (hnh : ∀ i, i < K6steps d w n m → ¬ (step6TM U w).halted
      ((step6TM U w).run i ⟨selTarget k d, l, a, r⟩))
    (h : (step6TM U w).run (K6steps d w n m) ⟨selTarget k d, l, a, r⟩ = cout) :
    (step6FullTM U w d).run (1 + K6steps d w n m) ⟨none, l, a, r⟩
      = ⟨some cout.state, cout.left, cout.head, cout.right⟩
```

```lean
theorem step6_full_no_halt {k w : ℕ} (U : TM (Fin k) (Fin 3)) (d : Step6Dir)
    (l : List Sym6) (a : Sym6) (r : List Sym6) (n m : ℕ)
    (hnh : ∀ i, i < K6steps d w n m → ¬ (step6TM U w).halted
      ((step6TM U w).run i ⟨selTarget k d, l, a, r⟩)) :
    ∀ i, i < 1 + K6steps d w n m →
      ¬ (step6FullTM U w d).halted
        ((step6FullTM U w d).run i ⟨none, l, a, r⟩)
```

三支实例（`d` 定死；假设与 `step6TM_no_halt_*` / `step6_sel_run_*` 逐字相同，证明只有两行）：

| 定理 | 步数 | 入口 | 出口（`some` 里） |
|---|---|---|---|
| `step6_full_stay` | `1 + 7w+5` | `⟨none, pre.map f6, f6(some true), bits(e)ᵀ ++ f6 none :: post.map f6⟩` | `inr(inr(inr 1))`，带 `bits(e')ᵀ ++ pre.map f6`, `mkA`, `post.map f6` |
| `step6_full_right` | `1 + 2\|bs\|+m+7` | `⟨none, bs ++ mkA::rest, b, mkB::p0⟩` | `Sum.inl (Sum.inr 1)`, `c₂.left`, `mkA`, `c₂.right` |
| `step6_full_left` | `1 + 2\|bs\|+m+7` | `⟨none, mkA::p0, b, bs ++ mkB::rest⟩` | `inr(inl(inr 1))`, `c₂.left`, `mkA`, `c₂.right` |

辅助（通用机接着往下走要用）：

```lean
theorem step6Full_run_one   : (step6FullTM U w d).run 1 ⟨none, l, a, r⟩
                            = ⟨some (selTarget k d), l, a, r⟩
theorem step6Full_run_some  : (step6FullTM U w d).run n ⟨some q, l, a, r⟩
                            = ⟨some (run n ⟨q,l,a,r⟩).state, …⟩        -- lift_run 特化，需支内不停机
theorem step6Full_halted_some_iff : (step6FullTM U w d).halted ⟨some q, …⟩
                                  ↔ (step6TM U w).halted ⟨q, …⟩          -- 充要
theorem step6_full_end_not_halted  : ¬ (step6TM U w).halted cout → ¬ (step6FullTM U w d).halted ⟨some cout.state, …⟩
```

预算：`step6_full_steps_le : 1 + K6steps dir w L m ≤ 14d + 12`；
`step6_full_states_le : K6b k w d + 3 ≤ 11d + 26`（`k,w ≤ d`）。

---

## §4 入口/出口与「通用机的一步」对齐——如实说

* **入口**：`⟨none, l, a, r⟩`——**一个**新状态，带子就是通用机交给它的那条带子（`Sym6`）。
  通用机只要在自己的状态空间里给它留一个 summand（或直接用 `Option (Step6Q k)` 当一步的状态空间），
  把「进 step6」写成 `some`/`none` 的切换即可。
* **出口**：`⟨some q_exit, Lout, mkA, Rout⟩`，`q_exit` 三支各一个、都是**既有**状态
  （`Sum.inl (Sum.inr 1)` / `Sum.inr (Sum.inl (Sum.inr 1))` / `Sum.inr (Sum.inr (Sum.inr 1))`）。
  ⚠️ **出口带 `some` 壳**：调用方若工作在纯 `Step6Q k` 上，需要再嵌一层（或干脆把
  `Option (Step6Q k)` 当它的一步状态空间——推荐，省一次嵌入）。这一点是**如实交付**，不是缺口：
  `some` 壳就是「新入口态」的配对，状态账 `+1` 与之对应。
* `stay` 支出口恰好是 `step6TM.accept`（`inr(inr(inr 1))`）——即「模拟的 U 接受」信号；
  通用机在这一格上要**先读信号再继续**，不能靠「不停机」判断结束（`step6_full_no_halt` 只覆盖
  `i < 1+K6steps`，第 `1+K6steps` 步之后的状态由出口决定）。

---

## §5 踩坑（后人别再踩）

1. **`DecidableEq (Option (Step6Q k))` synthInstanceFailed**。`Step6Q` 是**带参数的 `abbrev`**：
   `#synth DecidableEq (Step6Q 3)` ✅，但套一层 `Option` ✗，套 `⊕ Unit` 也 ✗
   （`Option (WireQ ⊕ (DSt 3 ⊕ Fin 2))` ✅，`Option (Step6Q 3)` ✗——纯怪）。
   解法：显式 `noncomputable instance instDecEqOptStep6Q (k) : DecidableEq (Option (Step6Q k)) := Classical.decEq _`，
   并把 `step6FullTM` 标 `noncomputable def`（`Classical.choice` 本来就在 axiom 表里，无新增公理）。
2. **`simp at h` 不会展开 `step6FullTM` 的 `accept`/`reject` 投影**（`h : none = (step6FullTM …).accept`
   停在 `False` 前）。先 `show ¬ (none = some (step6TM U w).accept ∨ none = some …reject)`，再 `rintro (h|h) <;> simp at h`。
3. **`TM.run_add` 的 `M` 是显式第一参数**：写 `TM.run_add 1 K` 会把 `1` 当成 `M`（报
   `OfNat (TM ?m ?m) 1`）。要写 `TM.run_add (M := step6FullTM U w d) 1 K`。
4. **`step6_full` 的 `{cout}` 是隐式**：分支实例里必须 `(cout := ⟨…⟩)` 显式给，否则 `cout` 留成
   metavar，`refine … ?_` 的 `?_` 目标变成 `… = ?m`，`exact` 永远闭合不了。
5. **`step6Full_halted_some_iff` 的 `w` 推不出来**（`U : TM (Fin k) (Fin 3)` 里没有 `w`）：
   要写 `(w := w)`；在 `rw` 之后的形态里传 `_ _ _ _` 让 Lean 从 `h` 反推 `q/l/a/r`。
6. **`bitsList` 在 `PvsNP.UnivDelta`**（`def bitsList (w) (e : Ent)`），要 `open PvsNP.UnivDelta`。
7. `if_neg` 现在是 deprecated（只有 warning，不影响）；要消警告改 `ite_eq_right`。

---

## §6 复跑

```
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
nice -n 10 lake env lean PvsNP/UniversalStep6FullL176.lean; echo EXIT=$?
```
