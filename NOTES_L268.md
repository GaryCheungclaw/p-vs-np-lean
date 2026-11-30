# L268 · 收口工单 ①②：进度与踩坑（`|x| ≤ 1` 派发 / `d = 0`）

**结论先说**：工单①「`|x| ≤ 1` 派发」的**机器骨架已设计完并写成 Lean**，但本轮只闭合了
它最底层的那条通用引理（`emitRun`，已证、已 commit）。派发/发射的接线（3 段常数串 +
跳转态 + `PrintsExactQueryAt` 短输入版）草稿在 `scratch/wip_L268_small.lean`，卡在纯
索引重写，**没有假定理入账**。工单②（`d = 0`）本轮未动。

## 已 commit（`PvsNP/CollapseExactSmall.lean`）

```lean
theorem emitRun {N : ℕ} (M : OTM (Fin N) Γ₅) (A : List Bool → Bool) (C : List Bool)
    (i0 : ℕ) (hN : i0 + C.length < N)
    (hwr : ∀ j, j < C.length → ∀ g, M.wr ⟨i0+j⟩ g = C[j]?)
    (hδ  : ∀ j, j < C.length → ∀ g, M.δ ⟨i0+j⟩ g = (⟨i0+j+1⟩, g, Dir.stay))
    (hacc hrej hask : 非停机 / 非询问) :
    ∀ t ≤ C.length, M.orun A t ⟨⟨⟨i0⟩,l,a,r⟩,pre⟩
      = ⟨⟨⟨i0+t⟩,l,a,r⟩, pre ++ C.take t⟩
```
公理：`[propext, Quot.sound]`。**这条是 ①②③ 三张工单共用的骨架**（任何「常数段发射」
都是它的实例，`codeEmit_run` 是它的特例）。

## 工单① 的设计（已定稿，接线未完）

`smallOTM s`：状态布局 `0` 派发 / `1..L₀` 分支0 / 跳转 / 分支1 / 跳转 / 分支2 / 跳转 /
`ask = L₀+2L₁+4`，`accept/reject = ask+1 / ask+2`。

* 三段常数串：`q0 = codeQuery s [] s.d`（`|x|=0`：`0^d+d = d`，需 `1 ≤ d`）、
  `q1 = codeQuery s [true] (1+s.d)`、`q2 = codeQuery s [false] (1+s.d)`（`1^d+d = 1+d`）。
* 程序带 `sqProg = q0 ++ q1 ++ q2`，状态 `i ≥ 1` 吐 `sqProg[i-1]` → 三个分支共享一条查表。
* 步数 `T(0) = L₀+2`、`T(1) = L₁+2`（派发 1 + 发射 L + 跳转 1）。
* **每个分支块必须跟一个「跳转态」**：块末格的 `δ` 只能右走一格（否则 `emitRun` 的 `hδ`
  在 `j = L-1` 处失效），跳 `ask` 得单独一格。这是设计上唯一不显然的点。

## 三个 Lean 坑（下轮省时间用）

1. **匿名 binder 会让 `omega` 失明**：`∀ (j : ℕ), j < C.length → …` 里 `by omega` **看不到**
   `j < C.length`（inaccessible hyp 被 omega 跳过，`scratch/t2.lean` 最小复现）。
   ⇒ 定理签名里的 binder 必须**命名**：`(hj : j < C.length)`。
2. **`M.toTM.6` ≠ `M.δ`**：`OTM extends TM`，`simp only [OTM.ostep, …]` 之后目标里出现
   `M.toTM.6`（原始投影），`rw [hδ]`（讲的是 `M.δ`）匹配不上。先 `show` 把目标改成
   `M.δ …` 再 `rw`。
3. **`omega` 不展开 `def`**：`sqAsk s` 必须先 `rw [hA] at hv ⊢`（`hA : sqAsk s = … := rfl`）
   或塞进 `simp only`，否则约束集里它是自由变量。
4. 命名冲突：`PvsNP.q0/q1/q2` 已存在（`QTree` 那边），短名要加前缀（本文件用 `sq*`）。

## 下一轮的最短路径（估 60–90 分钟）

1. 把 `scratch/wip_L268_small.lean` 里 `qNext_lt` 之后的部分按上面坑 2/3 修完
   （`qNext_succ` 的 `rw [if_neg …]` 要 `simp only [sqNext, sqAsk]` 后 `split_ifs` 统一收）；
2. `small_run_nil` / `small_run_one`（各 ~60 行实例化，全走 `emitRun`）；
3. 打包 `PrintsExactQueryAt` 的短输入版 + `PolyBoundedSteps`（`T` 只依赖 `x.length`，
   `D = 1`、`C = |tail|+d+7` 够）；
4. 然后把「长输入走 `odo`、短输入走 `smallOTM`」的**长度派发**补上 —— 那是 `ExactGapBigD`
   真正闭合的最后一块（需要一个「长度 ≥ 2 检测」守卫）。
5. 工单②（`d = 0`）：`chain_emit_bits` 前半截已证；注意 `unary 1 = [true,false]`，
   尾巴是 `[true,false] ++ codeTail s`。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
