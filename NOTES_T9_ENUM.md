# T9 · 编码路线补 `hsem`：能拿到的和拿不到的

文件：`PvsNP/SelfRefEnum.lean`（新增，231 行）· HEAD `8a1f6bd` 之上
验证：`lake env lean PvsNP/SelfRefEnum.lean` → **EXIT=0**，零 `sorry`/`admit`，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（10 条 `#print axioms`，无新公理）。
注：`SelfRefSem.olean` 本机缺，已用 `lake env lean -o .lake/build/lib/lean/PvsNP/SelfRefSem.olean PvsNP/SelfRefSem.lean` 补（EXIT=0）；未改任何已存在 `.lean`。

## 一、判断（就是这一轮的答案）

问题：`hsem` 的枚举初值（`loopTM` 要的在家形 `homeAt (Sum.inl B.start) (0^m)`，
即 `left = [none]` + 候选区从位置 1 起）能不能用「编进输入」拿到？

**答：形状能、一步就能；但 `hsem` 字面那句拿不到。**

1. **T7 的悲观说法有一半是错的。** `no_free_init` 只说 `init x ≠ homeAt q bs`，
   T7 由此判「枚举初值必须另造前置机（≈ padTM 外循环，300–500 行）」。
   实际上**前置机只有一步**：把位置 0 抹成空白再右移（`eraseTM`），
   结果逐字是 `homeAt`（`eraseTM_step` / `eraseTM_run_cons` / `enumEnc_run`）。
   ⇒ 「`[none]` 拿不到」不是障碍，它只是「`init` 不给」，给一个 dummy 输入符号就到手。
2. **但抹掉的正是输入第一个符号。** `homeAt q bs` 的候选区必须紧贴 `left = [none]`，
   即从位置 1 起，而 `0^m` 只能**来自输入**：输入字母表是 `Bool`（`inp : Bool → some _`，
   永远写不出 `none`），机器写空白只能写在「自己走过的地方」，且写的过程就是
   移位/变长追加。⇒ 想同时要「`x` 本体」和「位置 1 起的 `0^(q.eval n)`」，
   必须把 `n` 格内容右移（或直接丢掉只留 `n`），这不是「编进输入」能给的。
   `hsem` 是 `∀ x, M.run (T x) (M.init x)` —— 字面吃 `x`，所以编码路线**不能**直接套。
3. **编码路线合法的准确形式**已证成定理：`hsem_of_encoding` —— 设备若在
   `init (false :: x)` 上跑通 `↔ x.tail ∈ sliceLang`，则同一台机（同步数函数）
   在 `false :: x` 上恰好决定 `x ∈ sliceLang`。账就是 `List.tail`，无损
   （`(false :: X).tail = X`）。根据是 `sliceLang_length_only`：成员资格只看 `|x|`。

## 二、交付清单（全绿）

| 定理 | 内容 |
|---|---|
| `sliceLang_length_only` | `|x| = |y| → (x ∈ sliceLang j q ↔ y ∈ sliceLang j q)`（编码路线合法的根） |
| `hsem_of_encoding` | 编码输入 `false :: x` 版 ⟺ 字面 `hsem`（差一个 `List.tail`） |
| `block_free_via_encoding` | `0^m` 那块：`T = 1` 的 `idTM` 就够（块编进输入 ⇒ 零成本） |
| `idTM_content_any` | `idTM` 一步不动就停 ⇒ 任意非空输入原样留在带上（引 `Materialize.init_content`） |
| `block_false_via_encoding` | 同上但候选区取 `0^m`（`loop_decides` 的初值形态） |
| `eraseTM` / `Erase.eraseTM_step` / `Erase.eraseTM_run_cons` | 一步「抹空白+右移」：`⟨q,[],some b,pack bs⟩ ↦ homeAt q bs` |
| **`enumEnc_run`** | `eraseTM` 用 1 步从 `init (false :: 0^m)` 落到 `homeAt (Sum.inl B.start) (0^m)` ⇒ `loop_decides` 可原样接上 |
| `init_head_not_blank` / `init_left_nil'` / `init_ne_home` | 输入头恒 `some _`、左文恒 `[]`、`init ≠ homeAt`（引 `Materialize`/`SelfRefSem`，不重证） |

## 三、还剩什么（精确）

1. **「n 格右移」机**（本轮把缺口从「materialize k 份」缩小到这里）：
   规格 = 一台机从 `init x`（`x ≠ []`）走到「位置 0 空白、位置 1 起是 `x`」，
   即整体右移一格。步数 `O(n)`，需要标记 + 一次往返 —— 比 T8 记的
   `O(k m^2)` 外循环机小一档，但仍是一个 n-循环（约 100–200 行量级）。
   有了它，`eraseTM` 那一步就不是吃输入而是吃空白，`hsem_of_encoding` 的 dummy 也就省了。
2. **`0^(q.eval n)` 的生产**：与 1 独立 —— 右移只保住 `x`，块还得长出来
   （`padTM` 是常数偏移；变长仍需外层循环）。除非改设计：既然 `sliceLang` 只看 `|x|`，
   可以让**输入直接是 `n` 本身**（`1^n`），块从 `1^n` 用「反复倍增」长成 `2^(q.eval n)`
   的**计数器**而不用真写 `q.eval n` 个 `1`（枚举只需二进制计数器，`Count` 那套已是二进制）。
3. `m = 1` 边角、`padTM_noHalt` 紧致版：仍在 T8 的剩余清单里，与本文无关。

## 四、踩坑

* `ℕ[X]` 记法必须 `open Polynomial`，否则报「failed to prove index is valid」（假报错，T7 已记，本轮又踩一次）。
* `Materialize.idTM_run_content` 只写了 `replicate m true` 那一个实例；要 `false` 形态得自己补
  （本轮 `idTM_content_any` 直接用 `Materialize.init_content`，一行到位，别重证 `run` 的归纳）。
* `TM.step` 展开后是 `let (s,a,d) := δ ...; move ...`；`rw [TM.step, if_neg hnh]` 后
  对 `pack bs` 直接 `cases bs <;> rfl` 最省事（`simp` 会在 `pack []` 上分不开）。
* `eraseTM` 的 `accept/reject` 必须与 `start` 不同，否则 `step` 一上来就 `halted` 不动了。
