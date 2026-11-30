# L140 · 右支重建段：`z0 :: bs.reverse ↦ ent6b w e`（内容重编码，不是走位）

日期：2026-11-30 · 交付：`PvsNP/UniversalRebuild6.lean`（**新文件，435 行，不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/UniversalRebuild6.lean` → **EXIT=0**（仅 `if_pos/if_neg` 弃用 warning + 一条未用变量提示，本仓他卡同款）。
`#print axioms`：全部主定理只依赖 `[propext, Classical.choice, Quot.sound]`。零 sorry / 零假定理。

---

## §0 判词（先给结论）

| 问题 | 答 |
|---|---|
| 选 A 还是 B？ | **A**（造重建机）。**B 被机检否掉**。 |
| 方案 B（换 `asymShift`）为什么不行？ | 它的落点头格恒是「输入块首格／垫格 `z0`」，块长 1 的输入上就是 `z0`；入口头格必须是 `phi true`（`ent6b_headD`）。`z0 ≠ phi true`（L137 `z0_ne_phi_true`）⇒ **换机子到不了入口**（`asymShift_landing_ne_ent6b_head`）。更根本：`asymShift` 的语义是「左移一格 = 丢块首格、右端垫 `z0`」，产出块**永远以 `z0` 结尾**，而 `ent6b` 全格都是 `f6 (some _)` 的像 ⇒ 内容永远对不上。 |
| 方案 A 成了吗？ | ✅ `rebuildTM : TM (ℕ × List Sym6) Sym6`，`rebuild_run`（块长恰 `5w`）与 `rebuild_run_pad`（块比 `5w` 长，余量清成 `z0`）均机检。 |
| 步数 | **`2|block| + 3`**（前段 `|block|+1` + 后段 `|block|+2`）。`|block| ≤ d+1` ⇒ `≤ 2d+5`。 |
| `K6b` 要不要改？ | **要**。`(d+1)` 导航项换不得回来：`d+1 < 2d+3`（`rebuild_exceeds_navbudget`）。但换成真的 `2d+3` 后总账仍是 `O(d)`：`K6b - (d+1) + (2d+3) ≤ 10d+26`（`K6b_rebuild_le`）。 |
| 还剩什么？ | **块比 `5w` 短**的情形需要把 `mkB` 右推（插入段），本文件没造。见 §5。 |

---

## §1 为什么先判 B：一句话的机检否证

`asymShift_run`（L97）输入 `⟨0, mkA :: p0, b, bs ++ (mkB :: rest)⟩`，`2|bs|+4` 步后
头 = `(bs ++ [z0]).headD z0`。取 `bs = []`（块长 1，合法输入）⇒ 头 = `z0`。
而 `symRecode_ent6b` 的入口头格 `= (ent6b w e).headD = phi true`（`ent6b_cons`：`ent6b` 恒非空且以 `phi true` 开头）。

```
asymShift_landing_head_z0      : 落点头格 = z0（bs = []）
asymShift_landing_ne_ent6b_head: 落点头格 ≠ ent6b 头格
```

B 的另一半（内容）同样死：`asymShift` 左移一格会**丢掉块首格、右端垫 `z0`**，
`ent6b` 的末格是 `f6 (some _)`，绝不可能是 `z0`。所以「落点天然是重编码入口」不成立。

## §2 方案 A：重建机

状态 = `(相位, 剩余待写目标)`，`Q = ℕ × List Sym6`，`blank = z0`：

| 相位 | 语义 |
|---|---|
| 0 | 读 `mkB` ⇒ 转相位 1（原地）；否则写 `剩余.first`（剩余空时写 `z0`，把旧块余量清空）、右移 |
| 1 | 读 `mkA` ⇒ 转接受、右移一格落定；否则左移 |
| 其它 | 规范化为接受态 `(2, [])` |

定理：

| 定理 | 内容 |
|---|---|
| `ent6b_cons` / `ent6b_headD` | `ent6b w e = phi true :: _`（恒非空，无需 `w ≥ 1`） |
| `rebuild_fwd` | 前段：右扫覆写整块（目标写完后写 `z0` 清余量），头停 `mkB`，`|cells|+2` 步 |
| `rebuild_walkL` | 左走 `|k|+1` 格到 `k` 之后的 `x` |
| `rebuild_back_run` | 后段：从 `mkB` 回到块首格并进入接受态，`|block|+2` 步 |
| **`rebuild_run`** | **主定理**：`2|block|+3` 步，落点 = `⟨(2,[]), mkA :: rest, (ent6b w e).headD z0, (ent6b w e).tailD [] ++ mkB :: p0⟩` —— **就是 `symRecode_ent6b` 的入口**（`l := mkA :: rest`、`a := mkB`、`rest := p0`）。前提 `hL : |block| = |ent6b w e|` |
| `rebuild_run_pad` | 块比 `5w` 长的版本：落点 = `ent6b` 本体 + `z0` 垫（余量已清）|
| **`rebuild_recode_run`** | **接到重编码**：`rebuild` 之后再 `symRecode` 跑 `12w+4` 步，落到 `(0,9)` 接受态 + 新的 `sym` 字段（`hav` 由 `w ≥ 4` 给出：`symIdx mkB = 2`） |

`recast` 用 `PvsNP.UnivStep6BC.recast`（`rebuild` 的状态类型 `ℕ × List Sym6` → `symRecode` 的 `ℕ × ℕ`，落点直贴 `(5w,0)`）。

## §3 步数账（要改 `K6b`）

```
rebuild  : 2|block| + 3     （前段 |block|+1 + 后段 |block|+2；rebuild_steps）
|block| ≤ d+1  ⇒  2d+5
```

* `(d+1)` 项**不可能**覆盖它：`rebuild_exceeds_navbudget : d+1 < 2d+3`；
* 但按 `(2d+3)` 重新记账**不破线性阶**：
  `K6b_rebuild_le : K6b k w d - (d+1) + (2d+3) ≤ 10d+26`（`k,w ≤ d`）⇒ 仍 `≤ 11d+23`（`d ≥ 3`）。
* 重编码 `12w+4` 那笔在 L135 `rw6` 里已单列（`m`），本文件不重复记。

## §4 与 L137 判词的关系

L137 `navGap` 说「走位落点头格 `z0` ≠ 入口 `phi true`」——本文件把它补上了：
`rebuildTM` 不需要走位，它**就地重写**块内每一格（含首格），所以落点首格直接是 `phi true`。
走位桥（`navBridge`）在这条路线上**不需要**；`(d+1)` 那笔也不再是导航预算，而是重建预算。

## §5 遗留（诚实记账）

1. **块比 `5w` 短**：重建只覆写/清空，不移动 `mkB`。块短于 `5w` 时要么把 `mkB` 右推（插入/移位段，
   独立一步），要么接受「邻格读成 `z0`/`mkB`」。目前 `rebuild_run` 明确要求 `|block| = 5w`。
   ⇒ 接线时移位落点的块长必须已经等于 `5w`（这一点要在组装时核）。
2. `if_pos` / `if_neg` 弃用 warning（本仓他卡同款，不影响 `EXIT=0`）。
3. `asymShift` 路线的完整否证可以更强（末格 `≠ z0` 的机检），目前只用了头格判据——已足够否掉 B。
