# L263 · 单轮六段整串 `land_round_run`（Cfg 级）——已闭合；折叠的精确配方

**文件**：`PvsNP/InterpBTranscribeFin4Induct.lean`（新；未改任何已存在 `.lean`）
**commit**：`5280b96`
**import**：`PvsNP.InterpBTranscribeFin4Final`（要用 L256 的 `sc_run_lastmark_cfg` / `lx_scan_to_chk_gen` / `expSeq_*` / `sc_pre_len`）

判据：零 `sorry`/`admit`；`#print axioms` 实测：
- `ret_run_cfg` → `[propext, Quot.sound]`
- `blkL_ne` → `[propext]`
- `land_round_run` → `[propext, Quot.sound]`
- `land_round_first` → `[propext, Quot.sound]`

`lake env lean PvsNP/InterpBTranscribeFin4Induct.lean` → `EXIT=0`（仅 2 条 unused-simp-arg 警告）。

---

## 0. 本轮交付

| 定理 | 内容 |
|---|---|
| `Cfg.castState_mk` | **关键工具**：`castState` 作用在**字面配置**上时直接换状态（`:= rfl`）。只对字面形开火，因此**不会**破坏 `ret_run_cfg` 里「`run` 形状」的那处接缝。有了它，5 处接缝不用手写 `show … from rfl`（那样会在 `rw` 匹配时因 metavariable 未定而失败）。 |
| `blkL` / `blkL_eq` / `blkL_reverse` / `blkL_ne` | 块 4 格的统一记号（`[ι c0, ι c1, ι c2, ι c3]`），避免 `toList.map` 与 `b1::b2::b3::b4` 两张皮。 |
| `R3f` / `preF` / `Bstep` / `seedCfg` | 轮几何的 4 个形状别名，**陈述与证明同一个词**。 |
| `ret_run_cfg` | **L256 `ret_run` 的 Cfg 版**（原版只给 `allCells`，丢了入口配置，无法折叠）。同上三段 `rw`（`go_run8` → `ins1_run`），目标是 Cfg。 |
| **`land_round_run`** | **单轮 6 段整串**（Cfg 等式）：`sc₁ → lx(2)+land_step → sc₂ → go(8)+ins1`，5 处 `castState` 接缝全钉死。 |
| **`land_round_first`** | `land_round_run (B := [])` 的实例（第 1 轮，左侧锚点即 `▷`）。 |

`roundNest`（def）把那一大坨嵌套打包成 `Cfg (ScSt Γ) Γ`，否则 `land_round_first` 的**陈述**在 4M heartbeats 下 elaboration 超时（实测）。这是个值得记的坑：**大嵌套陈述必须包成 def，否则类型 unify 每次都要 whnf 整棵树。**

## 1. 已证的轮几何（逐格核对，机器已经吐出来了）

一轮消耗一个符号 `s`，出口 = **下一轮入口的同一形状**：

```
入口  seedCfg … ws T B
      = ⟨⟨fix⟩, T.reverse ++ (regSeq sep ws).reverse ++ [mark] ++ B, pad, []⟩     (ws = s :: g :: rest)
出口  seedCfg … (g :: rest) (T ++ [sep, sep]) (Bstep s B)
      Bstep s B = [pad,pad,pad] ++ (blkL s).reverse ++ [mark] ++ B
```

`Bstep` 的含义：`B'.reverse ++ [mark] = B.reverse ++ [mark] ++ block(s) ++ [pad,pad,pad,mark]`，即
`B.reverse ++ [mark]` 始终等于 `[m] ++ expSeq ds`（`ds` = 已展开符号列）。所以
**`B` 就是「已展开区」的 C 级编码**，`ws` 是未展开区，`T` 是沉积尾 —— 与不变量一致。

## 2. 🔴 勘误（对 L256 NOTES §2 的第二处修正）

L256 §2 写「`T' = T ++ [sep]`，`|T|` 每轮 **+1**（不是 +2：`sc₁` 的 fix-`sep` 被 `land_step` 吃进块区）」。
**实测证明给出的是 `T ++ [sep, sep]`（每轮 +2）**：

- `sc₁` 的 `fix` 把**轮首**那个 `pad`（头格）写成 `sep` —— 这个 `sep` 在 `regSeq sep ws` **之后、
  未展开区最右端**，`land_step` 只吃 `s :: sep :: sep :: sep`（本符号那块），**碰不到它**；
- `land_step`（`exStep_run`）结束头又落在**新写的 `pad`** 上，于是段 4 `sc₂` 的 `fix` 再写一个 `sep`。

两处 `fix` 都留下，`T` 每轮 +2。⇒ **`t = |T| = 2k`（第 k 轮后）**。这与 L256 §1 的
`β = 4`（= `2t` 的两趟扫描）合起来给出**真实 β = 8** —— 正好是 L256 已经在用的「安全形状」
`land_multi_cost_true_tail (β=8)`。所以 §1 的总账**没被这处勘误推翻**，反而说明 β=8 才是真实值。

## 3. 每轮步数（按 `land_round_run` 里出现的四个 `run` 计数直接相加）

令 `R3 = R3f sep rest T`（`|R3| = 4|rest| + |T| + 4`）：

| 段 | 计数 |
|---|---|
| `sc₁` | `|T| + 4|ws| + 3` |
| lx(2)+land_step | `2 + (|R3| + 10)` |
| `sc₂` | `|R3| + 11` |
| go(8)+ins1 | `|R3| + 3` |

合计 = `16|ws| + 4|T| + 17`。代入 `|ws| = L − i`、`|T| = 2i`：

```
cost_i = 16(L−i) + 8i + 17      Σ_{i<L} = 12L² + 21L
transcribeCost L = 16L² + 16L   ⇒  12L²+21L ≤ 16L²+16L  ⟺  5L ≤ 4L²  ⟺  L ≥ 2
```

⇒ **`L ≥ 2` 一律闭合，不需要 `L=1/2` 特判**（与 L256 红字警告的结论相反：那条警告来自
`β=4,c=28` 的**错账**；真实常数是 `c = 17`，且 `|T|` 从第 0 轮起就从 0 走，`t₀ = 0`）。
⚠️ `L = 1` 仍是退化情形（`ws = [s]`，段 2/3 的 `s :: sep sep sep :: …` 前提不成立），
属于 `land_round_last`（junk 尾），**本卡不做**。

## 4. 下一步（折叠，预计 40–60 min，配方已定位）

唯一卡点：**「把一轮的 run 作用到一个 `Cfg` 上」**。`roundNest` 是闭项，内层入口是
**字面量**，所以不能把上一轮的出口塞进去。做法（已想清楚）：

1. 加 `roundStep (c : Cfg (ScSt Γ) Γ) blk ι mark pad sep s g rest T B :=`
   `roundNest` 的同一坨，但**最内层 `sc_run_lastmark_cfg` 的那个入口换成 `c`**。
2. 证 `land_round_step : c = seedCfg sep mark pad (s::g::rest) T B → roundStep c … = seedCfg … (T++[sep,sep]) (Bstep s B)`：
   证明 `intro hc; rw [hc]; simpa only [roundStep, roundNest, seedCfg] using land_round_run …`
   （两处字面量差一个 `seedCfg` 的 def-unfold，`simpa` 应当吃掉；若不行就 `simp only [seedCfg]` 后再 `exact`）。
3. `def foldRun : ℕ → List Γ → List Γ → List Γ → Cfg (ScSt Γ) Γ → Cfg (ScSt Γ) Γ`
   （**入口 Cfg 作最后一个参数**，这是关键）
   `| 0, _, _, _, c => c`
   `| k+1, s::g::rest, T, B, c => foldRun k (g::rest) (T++[sep,sep]) (Bstep s B) (Cfg.castState (roundStep c …) ⟨fix⟩)`
4. `def Bacc : ℕ → List Γ → List Γ → List Γ`（`B` 的累积，同 `foldRun` 的递归），
   证 `fold_spec (k) (ws) (T) (B) (c) (hc : c = seedCfg …) (hlen : k + 2 ≤ ws.length) :
   foldRun k ws T B c = seedCfg sep mark pad (ws.drop k) (T ++ replicate (2*k) sep) (Bacc k ws B)` —— `k` 上归纳，
   步用 2、基例 `k=0` 是 `rfl`（`drop 0 = id`、`replicate 0 = []`）。
5. `land_multi_run := fold_spec … rfl`，再配 §3 的 `Σ(16(L−i)+8i+17) ≤ transcribeCost L (L≥2)`
   （纯算术：先证 `= 12L²+21L`，再 `nlinarith`）。
6. `land_round_last`（`ws = [s]`）：junk 尾，出口 = `… ++ [mark, sep, …]`，交给 L251 `compact8TM` 压。

## 5. 教训（写进 code 注释也算的经验）

1. **大嵌套陈述必须包 def**（`roundNest`）：否则 elaboration 在 4M heartbeats 下超时。
2. **`rw [show A = B from rfl]` 会因 metavariable 未定而匹配失败**；改用
   **只对字面形开火的 `@[simp]` 引理**（`Cfg.castState_mk`）干净得多。
3. **`++` 在这份代码里是左结合**（`a ++ b ++ c = (a ++ b) ++ c`）：`R3f` 的成员账必须按
   `((regSeq rest ++ T) ++ [sep])` 拆，`List.mem_append` 的拆分顺序跟着变。
4. `List.not_mem_nil` 的参数是**成员证明**，不是元素；`exact absurd hx (by simp)` 更稳。
