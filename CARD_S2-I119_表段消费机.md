# CARD S2-I119 · 表段消费机（嵌套循环，不算乘积）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
开工前先 `git log --oneline -3` 拿当前 HEAD（不要照抄旧 hash）。
`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`。
纪律：零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`；不改已存在 `.lean`；单文件 gate。

## 1. 先读（只读，不许通读仓库）

- `PvsNP/FiniteDeckTM.lean`：`deckTM : TM (Fin 11) (Fin 4)` 的出口布局（前九段一元铺在左带，头停在表段起点），以及它的 §9 未完成清单
- `PvsNP/InlineCertCompiler.lean`：`Cert` / `encodeCert` / `WF`（表长 = `3*(k*m)`）
- `archive/20261202_I118_incomplete/README.md`：为什么**不做乘法**（`3·k·m` 用嵌套循环消费，不物化）
- `PvsNP/TapeDecoder.lean`：`readNat` / `readNats`（每段 `1^n 0` 自定界）

## 2. 目标

新建 `PvsNP/TableDeckTM.lean`，交一台有限状态单带机：

```lean
def tblTM : TM (Fin k) (Fin m)   -- k、m 取具体小数（建议 k ≤ 20，m = 5）
```

行为：输入带是 `deckTM` 跑完后的布局（左带：九个一元头 `k,m,d,st,ac,rj,bl,if0,if1`；头在表段起点）。

1. 从左侧头里读回 `k`、`m`（一元块，**原地读**，不要吃掉）；
2. 外层循环 `i < k`、内层循环 `j < m`，每对 `(i,j)` **消费恰好 3 个表项**（每项 `1^n 0`，`readNat` 同款编码）；
3. 循环全部走完后再看下一格：**必须是空白/结束**（不是 `1`、也不是 `0`）；是 ⇒ accept，否则 reject；
4. **禁止**把 `3*k*m` 算成一个数；计数器全用带上的 unary 块，状态数固定。

## 3. 语义定理（逐字，按你的布局谓词写）

给你自定的 `Layout` 谓词（把「左带九头 + 表段」写清楚），交一条：

```lean
theorem tblTM_spec (w : List Bool) :
    ∃ t, t ≤ C * (w.length + 1) ^ 2 ∧ tblTM.haltsWithin w t ∧
      (tblTM.run t (tblTM.init w)).state = tblTM.accept ↔
        -- 表段恰好是 3*k*m 个合法 `1^n 0` 段，且其后为空白
        TableExactly w
```

`C` 写具体数（二次界即可；不许写线性——单带回扫天然要二次）。如果 `↔` 形状不好写，可以拆成 accept 侧 / reject 侧两条定理，但两边都要有。

## 4. 明确不做（下一张卡）

- **不做** `tabOK` 的逐项界检查（`p.1 < k` 等），下一张卡单独做；
- **不做**乘法/比较库（I118 已废，见 archive README）；
- **不做**仿真（step 机是再下一张）。

## 5. 验收

- `lake env lean PvsNP/TableDeckTM.lean` → EXIT=0，零 error / 零 warning / 零 sorryAx
- `#print axioms` 覆盖 `tblTM_spec`，公理 ⊆ `{propext, Classical.choice, Quot.sound}`
- 一次 commit；不改已存在文件；不跑全库 build；不写 `SliceFinal`（不存在）

## 6. 汇报（一条消息）

1. commit + 文件 + 行数
2. `tblTM` 的 k/m 具体值 + 步数界
3. `tblTM_spec`（或拆开的 accept/reject 两条）逐字签名
4. gate：EXIT / error 数 / 公理集
5. 哪一段没做完、卡在哪
