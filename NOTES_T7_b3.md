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
