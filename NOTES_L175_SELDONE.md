# L175 · `step6` 选择段收口：左支 + stay 支 + 派发器

**文件**：`PvsNP/UniversalStep6SelectDone.lean`（新文件，不改任何已存在 `.lean`）
**门**：`nice -n 10 lake env lean PvsNP/UniversalStep6SelectDone.lean` → **EXIT=0**
（`#print axioms` 八条全为 `propext, Classical.choice, Quot.sound`；零 sorry/admit/新 axiom）

依赖：`PvsNP.UniversalStep6Select`（L174）。先补了它的 olean：
`lean -o .lake/build/lib/lean/PvsNP/UniversalStep6Select.olean PvsNP/UniversalStep6Select.lean`（EXIT=0）。

---

## §1 最终接口（一句话）

```lean
def selEntry  (k : ℕ) : Step6Q k          -- 三支共用入口
def selTarget (k : ℕ) : Step6Dir → Step6Q k  -- .right/.left/.stay → 该支规范入口态
def selTM     (k : ℕ) (d : Step6Dir) : TM (Step6Q k) Sym6
```

`selTM k d`：入口 `selEntry k`，一步跳到 `selTarget k d`，**带子逐字不动**；接受态 = `selTarget k d`，
拒绝态 = `selDrain k`（不可达，仅保证入口不停机）。`d` 就是 δ 引擎算出的方向标签（状态 summand），
带子完全不参与判据（L174 `select_tape_ambiguous` 已证否纯带子判据）。

| `d` | 目标态 | 目标态逐字等于 |
|---|---|---|
| `.right` | `Sum.inl (Sum.inl (Sum.inl ⟨0:Fin 10⟩))` | L174 `selAcc` = `rw6` 入口 |
| `.left` | `Sum.inr (Sum.inl (Sum.inl (Sum.inl ⟨0:Fin 10⟩)))` | `lw6` 入口（`step6TM_run_left` 逐字） |
| `.stay` | `Sum.inr (Sum.inr (Sum.inl (DSt.go1 0)))` | `ea6` 入口 = `step6TM` 的 `start` |

## §2 主定理

```lean
theorem step6_sel_run (U) (d) (l a r) (n m) {cout}
  (h : (step6TM U w).run (K6steps d w n m) ⟨selTarget k d, l, a, r⟩ = cout) :
  (step6TM U w).run (K6steps d w n m) ((selTM k d).run 1 ⟨selEntry k, l, a, r⟩) = cout
```

三条 `d` 已定死的实例（选择 1 步 + 支内全程，一条 `run`）：

| 定理 | 步数 | 出口 |
|---|---|---|
| `step6_sel_run_stay` | `7w+5` | `⟨inr(inr(inr 1)), bits(e')ᵀ ++ pre, mkA, post⟩` |
| `step6_sel_run_right` | `2|bs|+m+7` | `⟨inl(inr 1), c₂.left, mkA, c₂.right⟩` |
| `step6_sel_run_left` | `2|bs|+m+7` | `⟨inr(inl(inr 1)), c₂.left, mkA, c₂.right⟩` |

（三支各自的 `selTM_into_*_run` 是「入口 → 支出口」的中间层，`*_run_*` 用 `step6_sel_run` 串成一条。）

## §3 步数增量

**选择段 = +1 步**，三支相同（`selTM_run_one` 只跑 1 步）。总步数
`1 + K6steps d w L m`。**状态增量**：`selEntry` / `selDrain` 复用 `WireQ` 的 `Fin 2` summand，
`selTarget` 全落在既有的三支入口态上 ⇒ 选择段**不新增状态**（`K6b` 预留的 `+2` 未被吃掉）。

## §4 踩坑

* `step6_sel_run` 参数顺序是 `(U)(d)(l)(a)(r)(n)(m)`——我第一版把 `l` 与 `r` 写反，报
  「`mkA :: p0` has type `List Sym6` but expected `ℕ`」，看类型就是参数位错。
* `selEntry_ne_selTarget` / `selEntry_ne_drain` 用结构区分（`Sum.inl_ne_inr` / `Sum.inr_ne_inl`）比 `decide` 稳。
* `selTarget_right_eq := rfl` 成立，因为定义了同一项（`⟨0, by omega⟩ : Fin 10` 是同一个 proof-irrelevant 项）。

## §5 复跑

```
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
nice -n 10 lake env lean PvsNP/UniversalStep6SelectDone.lean; echo EXIT=$?
```
