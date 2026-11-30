# L225 · `blockSim4` 撞 pad 块的转移语义 + 四符号→块编码逐字转写

新文件：`PvsNP/MulVarBlockSim4Edge.lean`（namespace `PvsNP.BlockSim4Edge`）。
**未改任何已存在 `.lean`**；只 import `PvsNP.MulVarBlockSim4`。

> ⚠️ 原计划 §2 要 import `InterpBAlphabetWiden` / `InterpBRouteFinal` 直接接
> `four_marker_vals` / `ιlive`，但本机 **mathlib olean 缺失**（`.lake/build/.../Mathlib.olean`
> 不存在，`InterpBAlphabetWiden.olean` 也没有），编那条链 = 重编大半个 Mathlib。
> 故 §2 改为**在 `Fin 4` 层自足地**逐字转写（下界 4 / 双射 / 无损编码 / pack 引理），
> 与 L218/L220 的结论**口径一致**，接驳只需把 `Fin 4` 的 `ι4` 与目标的 4 个下标复合。

## 做了什么

### §1 pad 块的转移语义（L222 `padCfgLR` 的接茬）

| 名字 | 内容 |
|---|---|
| `padL` / `padR` | `LLLL = sL⁴` / `RRRR = sR⁴`；`padL ≠ padR`（`congrArg c0` + `decide`） |
| `padKind` | 转向约定 `Blk4f → Option Dir`：全 `sL ⇒ some left`、全 `sR ⇒ some right`、其余 `none` |
| `padKind_padL` / `padKind_padR` | 「撞 `sL` 块 ⇒ 左移」「撞 `sR` 块 ⇒ 右移」（`decide`） |
| `padKind_padL_ne_padR` | 两类边界**转向相反** |
| `dec_padL_of_enc_blank` | 契约 `e M.blank = padL` + `dec∘e = id` ⇒ `dec padL = M.blank` |
| `padR_ne_enc_blank` | `RRRR ≠ e M.blank`（`sR ≠ sL`）⇒ 右 pad 是**真边界**而非空白 |
| `read_run_three` | **读块 3 步与格值无关**（`r0→r1→r2`，暂存恰为前三格） |
| `pad_cost_const` | `11 = (3+1) + 3 + 4`（读 4 + 写 3 + 跨 4；每项都与内容无关） |
| `m_right_run_4` | 跨块 4 步：4 格**原样写回**、头部净右移 4 格（`m3→r0` 归位清暂存） |
| `cross_padR_block` | 撞 `RRRR` 的实例：pad 格不被污染、整块右移 |
| `cross_padL_block` | 撞 `LLLL` 的实例：同上，左向（4 步逐步移位后头部落在 pad 块最左格） |
| `hit_padL_run_11` | 撞 `sL` 块（= 空白块）整轮 11 步 = `M` 在空白上的那一步（接 `bz_step`） |
| `hit_padL_left_step` | 若 `M.δ q M.blank = (q',a',left)` ⇒ 11 步后 = `bz ⟨q', l'', b, a'::r⟩`，即头部**恰在左邻块块首** |

**关键澄清（不写假定理）**：`blockSim4` 里**没有**「撞 pad 就切相位」的硬件机制——
`δ` 是 L222 原样转写的 11 步相位机。所以「切到左/右移相位」在本卡被如实落成两层：
1. **约定层**：`padKind` 给出 sL/sR 块的转向分类（两向相反、padL≠padR）；
2. **机制层**：撞进 pad 块的真实行为 = `cross_padR_block` / `cross_padL_block`
   （格值原样写回、整块平移 4 格），加上 `hit_padL_*` 说明撞空白块就是走 `M` 的空白转移，
   方向由 `M` 定，左移则头部整块落到左邻块首。
**11 步账不破**：`read_run_three` 与 `pad_cost_const` —— 每块读代价 3(+1)、写 3、跨 4，
与格值（含 pad 的 `sL/sR`）无关，故 `bs4_step_run` 的 11 步账对 pad 配置照旧成立。

### §2 四符号→块编码逐字转写

| 名字 | 内容 |
|---|---|
| `syms_exhaustive` | `∀ i : Fin 4, i = sL ∨ i = sR ∨ i = sZ ∨ i = sO`（Fin 4 结构模式匹配） |
| `syms_pairwise_distinct` | 6 条两两互异（4 个不同格值 = L218 的下界恰为 4） |
| `ι4` | `Equiv (Fin 4) (Fin 4) := Equiv.refl _`（`ι := id`） |
| `ι4_bijective` | `Function.Bijective ι4` |
| `ι4_syms` / `ι4_padL_list` / `ι4_padR_list` | 不动四符号、不动两个 pad 块 |
| `toList_length` / `ofList` / `ofList_toList` / `toList_ofList` | 块 ⇄ 4 格**互逆** |
| `toList_injective` | `Blk4f.toList` **单射**（编码无损） |
| `encList4_append` | `encList4 e (l₁++l₂) = encList4 e l₁ ++ encList4 e l₂` |
| `encList4_padLR` | `encList4 e (l ++ [blank,blank]) = encList4 e l ++ [sL×8]`（`e blank = padL`） |
| `encList4_padLR_length` | `= 4 * l.length + 8`（与 `padCfgLR_cells` 的 `+8` 对齐） |

## 判据

- 零 `sorry` / 零 `admit`（grep 只命中文档字符串里这句话）
- `#print axioms`（已留在文件尾）：全部 ∈ `[propext]` / `[propext, Quot.sound]` /
  `ι4_bijective ∈ [Quot.sound]` —— ⊆ `{propext, Classical.choice, Quot.sound}` ✓
- gate：`lake env lean PvsNP/MulVarBlockSim4Edge.lean` → **EXIT=0**（仅 unusedSectionVars /
  `if_neg` 弃用 / unusedSimpArgs 告警）

## 剩下什么

1. **接回 L218/L220 的目标字母表**：需先编出 `InterpBAlphabetWiden` 链（本机缺 mathlib olean），
   再把 `ι4` 与 `blockCode := [wmL, wmR, bitEmbed false, bitEmbed true]`（下标 `m+2,m+3,m,m+1`）
   复合，证 `blockCode ∘ ι4` 单射。本卡已在 `Fin 4` 层把「4 个互异 ⇔ 双射」钉死。
2. **右 pad 的边界动作**：`padR_ne_enc_blank` 说明它不是空白；若要「撞 RRRR 就停机/回头」，
   那是对 `blockSim4` 的**新设计**（需改 δ 或加一层 `Edge` 机），本卡只给出现行机制的真实行为
   + 转向分类，未做该设计变更。
3. `SpaceDecider.m` 实例化（L220 判定「不破」），仍需代码层验证。
