# CARD L5t · 复核线（全库 build + 零洞审计）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- `export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 本卡**只有这一条线**允许跑全库 `lake build`（其他线禁）
- 🔴 不改任何已有文件；只允许写 `AUDIT_20261202.md`
- 🔴 不许 `git add`/`commit` 别人的文件（严禁 `git commit -a`）

## 1. 任务

### 1.1 全库构建
`lake build`（全库），记录：EXIT、jobs 数、耗时、**任何 error/warning 的前 3 条全文**

### 1.2 零洞扫描（整个 `PvsNP/` 目录）
```bash
grep -rn "sorry\|admit\b" PvsNP/ --include=*.lean
grep -rn "native_decide" PvsNP/ --include=*.lean
grep -rn "^axiom \|  axiom " PvsNP/ --include=*.lean
```
- 区分「注释里出现」和「真的用了」（看行首是否 `--` 或块注释内）
- 任何真命中都要单列，标明文件:行号

### 1.3 新模块清单
对以下文件逐个抓 `theorem` 名 + 行数，列成表：
`SimStep` `SimStepExact` `XCfgSize` `TapeL5g` `LayoutInv` `FindHeadTM` `SeekTM` `WriteTM`
`CmpStateTM` `WriteStateTM` `TableLayout` `MachineLayout` `SeqTM` `EnumTM` `Unary` `TapeV2`

（不存在标 `—`）

### 1.4 一致性抽查
- `git log --oneline -25` 列出最近提交
- `git status --porcelain` 列出未跟踪/未提交文件（`WriteStateTM.lean`、`PLAN_UNIV.md` 之类要标出来）
- 有无重复文件名（`TapeLayout` vs `TapeL5g` vs `TapeV2` 并存是否合理）

## 2. 产出 `AUDIT_20261202.md`（≤ 60 行）
分四节：构建结果 / 零洞扫描 / 模块清单表 / 未提交与风险

## 3. 判据
- 构建结果必须是**真实跑出来的**，不许照抄别人的报告
- 有 error 就如实写，不要「应该没问题」

## 4. 报告（≤ 15 行）
EXIT、jobs、error/warning 数、真命中数、未提交文件清单。
