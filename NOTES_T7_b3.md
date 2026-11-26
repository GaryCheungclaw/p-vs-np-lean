# T7 第三批（2026-11-26 晚）：把「真东西」接上来

分支 `t7_261126`，起点 `b40a55a`。文件 `PvsNP/EnumLoop.lean`（1314 行起）。

## 第 1 件：`initWorkTM` 前置机（§13）

**形状方案（先写死再动手）**

`init_ne_home` 说得很硬：`TM.init x` 的左文恒 `[]`，「在家」形状的左文恒 `[none]`，两者永不相等。
差的**不是**整条带子，只是那一格空白和头位置。从 `init x = ⟨start, [], inp b, pack bs⟩` 出发：

```
step 1：头左移 → ⟨inr 5→inr 1, [], none, pack (b::bs)⟩      -- 造出那格空白
step 2：头右移 → ⟨inl B.start, [none], some b, pack bs⟩      -- = homeAt (inl B.start) (b::bs)
```

于是前置机 = 两个状态的一台小机：

| 状态 | 动作 | 去向 |
|---|---|---|
| `inr 5`（start）| 左移 | `inr 1` |
| `inr 1` | 右移 | `Sum.inl B.start`（= **accept**）|

`accept := Sum.inl B.start` 是故意的：`TM.seq` 在 `M.accept` 处交接给 `N.start`，而
`loopTM B` 的 `start` 逐字就是 `Sum.inl B.start`，所以 `initWorkTM B ▸ loopTM B` 直接接得上，
不需要另做状态搬迁。`reject := inr 2`、`blank := none`、`inp := some` 都与 `loopTM` 一致。

**交付的定理**
- `initWorkTM_run`：`run 2 (init x) = homeAt (inl B.start) x`（空/非空都覆盖，正面接）
- `initWorkTM_run_one_cons` / `_nil`：第一步之后的显式形状（步数账的两半）
- `initWorkTM_nonhalt`：`∀ i < 2`，状态 ≠ 本机 accept ∧ ≠ reject（**安全半句一**）
- `initWorkTM_endpoint_ne_halt`：终点状态 ≠ `inr 4` ∧ ≠ `inr 2`（**安全半句二**，`loopTM` 接手真会动）
- `initWork_seq_loop`：`run (2+1+K)` = `seqWrap (homeAt (inr 4) s)`（前置 2 + 交接 1 + 循环 K）
- 辅助但通用：`init_state`、`homeAt_eta`、`loop_home_eta`、`seqWrap`

**`#eval`（`scratch/probe_b3_initwork.lean`，Bmix = probe_rev_run 那台）**
`init [1,0]` → `C5 | ⟨1⟩ 0` → 1 步 `C1 | ⟨_⟩ 10` → 2 步 `L0 | _ ⟨1⟩ 0`（= homeAt，真值 `true`）；
空输入 2 步 `L0 | _ ⟨_⟩`；全链路 `initWorkTM ▸ loopTM` 输入 `10`：第 6 步 `L3`（内层拒绝）、
第 7 步 `C4`（接受），与 `seqWrap (homeAt (inr 4) [true,false])` 真值相等。

## 第 2 件：表在带子上的字段布局（新模块 `PvsNP/EnumTable.lean`）

`EnumLoop.encInput m tab y` 里的 `tab` 原来是抽象的。现在接实：

```
tabBits s := CodeBits.encNats (tableFlat s)        -- 每项一段一元 1^n 0，共 3km 段
Tab. 事实上 tabBits s = Tape.dropHead s z S (codeBits s z S)   -- 就是 codeBits 去掉 A 段
```

**对齐定理（每条都逐字）**

| 定理 | 内容 |
|---|---|
| `encInput_segments` | `encInput m tab y = replicate m true ++ [false] ++ tab ++ y` |
| `tabBits_eq_dropHead` | 表段 = `codeBits` 去掉 `headPrefix` 之后**逐字**剩下的位串 |
| `encInput_realTable_segments` | 编码带子 = 候选长度段 + 终止符 + **真表段** + 候选段 |
| `decInput_realTable` | 解码原样还原 `(y.length, tabBits s, y)` |
| `tabBits_readTable` | 表段按 `k×m` 行主序读回 `tableList s` |
| `encInput_realTable_length` | `m + 1 + (Σentries + 3km) + m` |
| `encInput_tail` | 候选段就是编码的**最后 `m` 位**（= 计数器那几格） |
| `decInput_candidate_len` | `encInput` 的 `m` 是**候选位数**，不是表的 `s.m`；表段自带定界 |

**不许默认成立的两点（写进文件头了）**
1. `encInput` 的 `m` ≠ 表的 `s.m`（两套尺寸互不干扰，解码不依赖 `k`/`m`）。
2. **符号层差一个 `o`**：`LookupTM` 的一元段是 `o^(n+1) z`，`CodeBits.unary n` 实际是 `1^n 0`
   （搬到 ΓL 就是 `o^n z`）。`toΓL_unary_ne_encU` 证死「对所有 n 都不等」，
   `toΓL_unary_eq_encU_pred` 给出换算 `o^n z = encU (n-1)`（n ≥ 1）。
   顺带发现 `CodeBits.unary` 的文档注释写的是 `1^{n+1} 0`，与定义本身不符 —— 搬运时别照注释写。

**`#eval`（`scratch/probe_b3_table.lean`，具体 `SpaceDecider`：k=3, m=2, δ 全停）**

| 检查 | 实测 |
|---|---|
| `codeBits` 长度 / `headPrefix` 长度 / 表段长度 | 50 / 20 / 30 |
| 表段 == `tabBits` / `readTable` 读回 | `true` / `true` |
| `tableFlat` / `tableList` | 18 个数（全 `(0,0,2)`）/ 6 行 |
| 表段长度账 | 30 = Σentries 18 + 3·(3·2) |
| `encInput 2 tab [1,0]` 长度 | 35 = 2 + 1 + 30 + 2 |
| 候选段（最后 2 位） | `"10"` |
| `unary 1 ↦ ΓL` vs `encU 1` | `"oz"` vs `"ooz"`（不等）/ `unary 3 ↦ "oooz"` = `encU 2` |

## 第 3 件：内层验证器 `Bpar` + 修正性发现（`PvsNP/EnumInner.lean`，~590 行）

### §5 T3 那台接不上的账（为什么没搬 T3）

T3 的链是**带标记的**：`LookupTM.pos`/`goSep` 扫表时把 `o` 涂成 `x`，`bridge3` 再涂 `w`；
整条链没有「擦标记 → 把头送回第 0 格」的复位相位。而 `CleanHaltsB B m b` 要的是
**逐字回原位**（终点格局 = 起点格局，连左文那格空白都要一样）。`Link7` 的出口还写着
是 `bridge3` 出口、和 `stepB` 的入口形状对不上（见 `NOTES_T3_link_plan.md` §4/§6）。
⇒ 硬把 T3 当 `B` 只能 `admit` 复位；违反零 sorry。所以换成真干活、真复位的 `Bpar`。

### 修正性发现（这条比机器本身值钱）

**字面 `CleanHaltsB` 对「读满 `m` 位」的验证器不可满足。** 理由是 `TM.move` 的语义：
任何扫到候选**右端空白格**再回程的机器，那格 `none` 会永久留在 `right` 里 —— 终点必然
是比 `homeAt q bs` **多一格尾随空白**的形状。所以接口得放宽成：

```
homeBlanks q bs k := ⟨q, (homeAt q bs).left, (homeAt q bs).head,
                          (homeAt q bs).right ++ List.replicate k none⟩
CleanHaltsPT B m := ∀ s, s.length = m → ∃ t k, (B.run t (homeAt B.start s) = homeBlanks B.accept s k
                                              ∨ ... = homeBlanks B.reject s k) ∧ 安全半句
```

机器可验证的反例：`Bpar_not_cleanHaltsB (m) (hm : 1 ≤ m) : ¬ CleanHaltsB Bpar m (2*m+2)`
（靠 `homeAt_ne_homeBlanks_one` + `TM.run_of_halted` + `t ≤ 2*m+2`）。

**字面接口只容得下「只读有界前缀」的验证器**：`B1`（Fin 4，看第一格就停、全 `stay`）
满足字面 `CleanHaltsB B1 m 1`，一步都不动头 —— 所以 `InnerOK` 不是空壳，
只是容不下读满全串的机器。

### 机器与定理

`Bpar`（Fin 7）：`0/1` 右扫翻奇偶 → 撞右端空白转 `2/3` → 左扫（**从不写格子**，δ 写回恒为
读到的 `g`）→ 撞左边空白右移一格 → `5` accept（偶）/ `6` reject（奇）。

| 定理 | 内容 |
|---|---|
| `par_scan` | `run L (homeAt start bs) = ⟨sc p, pack bs.reverse ++ [none], none, []⟩` |
| `par_rewind` / `par_prehalt` / `par_prehalt'` | 回程把 `pack W.reverse` 逐字拼回 `right` |
| `par_halt_step` / `par_return` | 最后一步 = `homeBlanks (haltOf p) bs 1` |
| `Bpar_safe` | 前 `2m+2` 步都不在 accept/reject（三段 + `not_halted_run_add` 拼） |
| `Bpar_cleanHaltsPT (m)` | **修正接口的真实例**：`2m+2` 步，空候选 `k = 0`（严格回原位） |
| `Bpar_not_cleanHaltsB` | **机器可验证反例**：字面接口不成立（m ≥ 1） |
| `B1_cleanHaltsB (m)` | **字面接口的真实例**：一步、原地停 |
| `InnerOKPT` / `InnerOK.toPT` | 放宽版接口束 + 「字面 ⇒ 放宽」桥 |
| `B1_innerOK` / `Bpar_innerOKPT` | 两套接口束各自的实例（`InnerOK` 真的有实例，不是默认成立） |
| `loop_decides_B1` | 把 `B1` 代进 `loop_decides`（库内验证器上的完整判定链） |

### `#eval`（`scratch/probe_b3_inner.lean`）

| 检查 | 实测 |
|---|---|
| `Bpar.run 8` on `[1,0,1]` | `"5 | _ ⟨101_⟩"`（偶数个 1 → accept 态 5）/ `[1,0,0]`（1 个 1 → 奇）→ 拒绝态 6 |
| `run 8 == homeAt accept [1,0,1]` | `false`（**这就是修正性事实**） |
| `run 8 == homeBlanks accept [1,0,1] 1` | `true` |
| `run 7` 的状态是否已 == accept | `false`（还没停，安全半句撑到第 8 步） |
| 空候选 `run 2 == homeAt accept []` | `true`（`k = 0`） |
| 带子逐字 | `left = [none]`、`head :: right = 1 :: [0,1,none]`（一位没改） |
| `loopTM B1` (m=3) 5 / 10 / 20 步 | `"R0 | ⟨_100⟩"` → `"R4 | _ ⟨100⟩"` → 不变 |
| `run 20 == homeAt (inr 4) [1,0,0]` | `true`（20 步已停在本机接受态，`s = incN 1 000`） |
| `k=0..7` 里被 `B1` 拒的 | `[1,3,5,7]`（首格为 1 者）——RHS 的存在性证据 |
| `loopTM Bpar` m=3 跑 30 步 | `Sum.inr 4`（接得上，只是没走满回合） |

### 再一个实测：`CleanHaltsPT` 为什么接不进 loop（`scratch/probe_b3_inner2.lean`）

从 loop 的家形状出发（`m=2` 全 0，`Bpar` 当内层机），逐步打出来：

| 步数 | 形状 |
|---|---|
| 6 | `L5 \| _ ⟨00_⟩`（内层机停在 accept，**右端多一格空白**）|
| 7 | `R1 \| _ ⟨00_⟩`（交接进计数器）|
| 10 | `R0 \|  ⟨_10_⟩`（回程扫到左端空白）|
| 11 | `L0 \| _ ⟨10_⟩`（一轮结束：回到 `inl B.start`，但**那格空白跟着回来了**）|

两个判定：`run 11 == homeAt (inl start) [1,0]` → **false**；
`run 11 == homeBlanks (inl start) [1,0] 1` → **true**。也就是说这一格空白**一轮一轮传下去、
不会自己消掉**（`Cfg.right` 只在头上右踩时才会弹元素，而回程只会往右列表前面塞）。
这就是 `loop_decides` 一系（逐字 `homeAt`）套不上的实测面；两种修法（改成 `homeBlanks·1`
重述 / 引入「尾随空白等价」）写在 `EnumInner.lean` 模块文档 §7。

### 留账

`InnerOK` 里嵌的是字面 `CleanHaltsB`，所以 `Bpar` 只能进 `InnerOKPT`。若 T9 要用「读满
全串」的验证器，得先把 `loop_decides` 一系（`cleanHalts`/`clean_reject_of_run_reject`/
`loop_decides`）整体搬到 `CleanHaltsPT` 上 —— `CleanHaltsPT_of_CleanHaltsB` 只证了反方向，
正方向（放宽 ⇒ 字面）**不成立**（`Bpar_not_cleanHaltsB` 就是反例）。这条是搬运工作量，不是漏洞。
