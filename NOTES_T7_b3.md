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
