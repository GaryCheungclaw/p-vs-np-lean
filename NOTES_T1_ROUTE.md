# NOTES_T1_ROUTE — 两条接口装配（`nout` 标签 ↔ 子机真停机）

仓库 `frontier/p-vs-np-lean`，基线 HEAD `c2b6e67`（F19）。
新文件：`PvsNP/RouteBridge.lean`（namespace `PvsNP.RouteBridge`）。
验证：`lake env lean PvsNP/RouteBridge.lean` → **EXIT=0**。
公理实测：装配主引理 `{propext, Quot.sound}`；反向桥 `{propext, Classical.choice, Quot.sound}`；其余 `{propext}`。零 sorry / 零 admit。

## 0. 缝在哪

| 路线 | 代表定理 | 子机段前提 |
|---|---|---|
| 标签路线 | `AskRoundKStart.askRoundBK_from_init`（`t+k+b+7`） | `hnA`/`hnR`（`nout = none ⇒ 不是 accept/reject`）+ `hnone`/`hsome`（第 `b` 步 `nout` 给出 `Fin k` 标签） |
| 停机路线 | `AskSubSpec.hangHalt_run_at` | `hb`（前 `b` 步不停）+ `hbacc`（第 `b` 步真停 `S.accept`） |

两边的「子机跑 `b` 步」说的是同一件事，只是观察量不同：一边看 `nout (state)`，一边看 `state = accept`。

## 1. 契约（`HaltLabel`）——§1/§2

- `HaltState S qs := qs = S.accept ∨ qs = S.reject`
- `HaltLabel S nout := ∀ qs, nout qs = none ↔ (qs ≠ S.accept ∧ qs ≠ S.reject)`
- `hnA_of_haltLabel` / `hnR_of_haltLabel`：契约 ⇒ 标签路线的 `hnA`/`hnR`（**这就是 `hangHaltK` 的 `hnA`/`hnR` 契约**，同一份）。
- `haltState_of_haltLabel`：反向，`nout qs = some i ⇒ HaltState S qs`。

## 2. 具体 `Fin 2` 实例 `noutHalt`——§2

```lean
def noutHalt (S : TM Qs Γ) : Qs → Option (Fin 2) :=
  fun qs => if qs = S.accept then some 0 else if qs = S.reject then some 1 else none
```

- `noutHalt_acc : noutHalt S S.accept = some 0`（无条件）
- `noutHalt_rej (hAR : S.accept ≠ S.reject) : noutHalt S S.reject = some 1`（**需要 accept ≠ reject**）
- `noutHalt_eq_none` / `haltLabel_noutHalt : HaltLabel S (noutHalt S)`
- `noutHalt_hnA` / `noutHalt_hnR`：**`hangHaltK k M ask S (noutHalt S)` 的 `hnA`/`hnR` 契约成立**（`k = 2`）。

## 3. 两条桥——§3

- `halt_route_to_label_route S c b (hb) (hbacc)`：
  `(∀ j < b, noutHalt S (S.run j c).state = none) ∧ noutHalt S (S.run b c).state = some 0`
  —— 即 `askRoundBK_from_init` 的 `hnone`/`hsome`（`i = 0`）。
- `label_route_to_halt_route S (hAR) c b (hnone) (hsome)`：反向，给出 `hangHalt_run_at` 的 `hb`/`hbacc`。
  证明里 `some 1 ≠ some 0`（`Fin 2` 上 `decide`）负责排除 `reject` 分支。

## 4. 装配——§4（主交付）

```lean
theorem askRoundBK_from_init_of_halt (hbl) (x) (t) ... (hlen : ... = 2) ...
    (b : ℕ) (hb : ∀ j < b, (S.run j (c0 M S (zOf M x t))).state ≠ S.accept ∧ ... ≠ S.reject)
    (hbacc : (S.run b (c0 M S (zOf M x t))).state = S.accept) :
    (askRoundBK 2 M ask S (noutHalt S) v i0).run (t + 2 + b + 7) (...) = ⟨inr (0, inr pending), …⟩
```

即：**只吃停机路线事实**（`hb`/`hbacc`），直接得到 `askRoundBK`（`k = 2`、`noutHalt`、`i = 0`）
在 `t + 2 + b + 7` 步的整机结论。内部就是 `halt_route_to_label_route` + `askRoundBK_from_init`。
注意 `hlen` 必须是 `= 2`（`k = 2` 的固定值），`c0`/`zOf` 直接复用 `AskRoundKStart` 的定义。

## 5. `decide` 小例——§5

玩具机 `toy : TM (Fin 3) (Fin 2)`（`0 --一步--> 1 = accept`，`reject = 2`）：
- `noutHalt toy 1 = some 0`、`noutHalt toy 2 = some 1`、`noutHalt toy 0 = none`（全 `decide`）
- `toy.halted ⟨1,[],0,[]⟩`（`decide`）
- `halt_route_to_label_route toy (toy.init []) 1` 的实际输出 `.2 : noutHalt toy (toy.run 1 (toy.init [])).state = some 0`（`hb` 用 `omega` 把 `j<1` 归到 `j=0` 再 `decide`）

## 6. 还剩什么（精确）

1. **`hb` 的形状对齐**：`hangHalt_run_at` 的 `hb` 是 `r'` 泛化版（`S.run i ⟨S.start,[],M.blank,r'⟩`），`askRoundBK_from_init_of_halt` 要的是同一个 `z` 上的 `∀ j < b`。若要在 `hangHalt` 侧直接用，需要把 `hb` 从「`∀ r'`」特化到 `r' = z`——一行 `fun j hj => hb z j hj`，但两边带的类型 `Γ` 一致才成立（目前都抽象成同一个 `Γ`，OK）。
2. **`i0`/`v` 的语义约束**：装配引理对任意 `v : Fin 2 → Γ`、`i0 : Fin 2` 成立；但出口态是 `inr (0, inr pending)` 而 `askRoundBK` 的停机态是 `inr (i0, inr pending)`（见 `askRoundBK` 定义）。只有当 **`i0 = 0`** 时出口才真是整机停机态。真正要用的地方应取 `i0 := 0`；本引理把它当自由参数是为了通用，若下游要「出口即停机」，加一条 `h : i0 = 0` 的变体即可（一行 `subst`）。
3. **`k > 2` 的标签**：`noutHalt` 只覆盖 `Fin 2`。`k = 3+` 需要 `noutHaltK (w : Fin k → Qs)` 之类（`accept`/`reject` 各占一个标签），本文件没做。
4. **没做的事**：没有把 `hangHalt`（`AskSingle` 那台）与 `askRoundBK` 的带子/状态显式换算——两条桥都在「同一个 `S` 的状态标签」层面，这是两条路线唯一真正共享的对象，换算到整机是各自定理自己的事。
