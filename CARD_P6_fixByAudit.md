# CARD P6 — 按 P5 对抗审计的「致命 6 条」改稿（只动 paper_v1.md）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
可写文件：**只有 `paper_v1.md`**（不改 lean、不改 PAPER_OUTLINE.md、不新建文件）

## 背景（硬事实）
- `paper_v1.md`（33KB，commit `77aaf4d`）英文初稿，10 节 + 附录数字表。
- `AUDIT_paper_v1.md`（commit `6b3f079`，21KB）已给出：**致命 6 条 + 重要 11 条 + 抽查 52 处**，数字 `21 ≠ 3`（指：审计发现的实质问题 21 条，稿子里自称的 3 处 limitation 不够）。
- 之后又有新结果落地，**稿子已经对不上**：
  - L15ak（`PvsNP/ReadsWithinTheorem.lean`，commit `d884508`）：`ReadsWithin` 的反例 `offW 11 1023 = 11 > 10`，**`11 ≠ 10`** ⇒ §7 Limitations 里「读偏移 ≤ 10」这条必须改成「`w ≤ 10` 时成立、`w = 11` 就破」。
  - A46（`PvsNP/SavitchCellStep.lean`，commit `0afa5c6`）：带长非不变量 **`3 ≠ 2`** ⇒ 逐格对齐的说法必须降级（A48 在补，先写「窗口/相位粒度」）。
  - A47（三条控制边）可能同时在跑 —— 稿子里关于 Savitch 机器「边已闭合」的措辞按 `OPEN_GAPS.md` 现状写，**不许写「全部闭合」**。

## 要做
1. 打开 `AUDIT_paper_v1.md`，把「致命」那 6 条逐条摘出来（每条一行）。
2. 在 `paper_v1.md` 里逐条改掉，**每条注明改了哪一节**。改法只能是「说弱一点 / 加限定 / 把数字换对」，**不许加新结论、不许发明新定理名**。
3. 同步三处已知过期表述（上面背景里那三条）。
4. 附录数字表补两行（L15ak `11 ≠ 10`、A46 `3 ≠ 2`）。
5. 文末加一小节 `## Changelog (P6)`：`致命6 → 0`、逐条一行「原话 → 新话」的摘要。

## 硬规矩
- **只改 `paper_v1.md`**，`git add` 只加这一个文件，严禁 `git add -A`
- 不改任何 `.lean`；不改 `PAPER_OUTLINE.md`；不新建 md
- 对外口径不许变：只能说「用 Lean 4 形式化验证了一个 BGS 方向塌缩定理（一端无条件），并把三道屏障中的相对化、自然证明形式化为定理、代数化为条件式」；**绝不许出现「证明了 P ≠ NP」**
- 每个数字必须能在仓库里找到归属（commit 或文件名），找不到就删掉那个数字
- 改完 commit，message：`P6 按对抗审计改稿: 致命6->0, 补 L15ak 11!=10 与 A46 3!=2, 附录数字表+2行; 未改lean`

## 报告（≤10 行）
致命 6 条各一句「原来什么问题 → 怎么改的（哪节）」｜三处过期表述改了没｜附录加了几行｜还有哪条改不动（为什么）｜commit｜`wc -l paper_v1.md` 前后行数｜有没有出现「P ≠ NP」字样（必须 0）
