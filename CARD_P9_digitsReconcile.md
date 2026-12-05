# CARD P9 — 用 `DIGITS.md` 逐条核 `paper_v1.md`，把没定理支撑的数字降级（只改 `paper_v1.md`）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
可写文件：**只有 `paper_v1.md`**（不改 lean、不改 `DIGITS.md`、不新建文件）

## 背景（P7 刚查出来的实锤，别重新调研）
`DIGITS.md`（commit `d52115f`，65 行，24 条数字）建好后立刻查出论文里两类硬伤：
1. **无定理支撑的数字被当成已核事实**：`paper_v1.md:106` 与 `:142` 把 **`421 ≠ 160`**（`|Q24| ≠ |Q18|`）当既成事实写，但全库只有注释、**没有任何定理**（P7 标了 🔴）。
2. **悬空引用**：`paper_v1.md:136` 与 `:190` 引用 `PvsNP/ReadsWithinTheorem.lean`，而该文件在 `2f39fbb` 被移出仓库（现只在 `quarantine/broken_20261203_2350/`，另一条线正在修）。论文引了一个「仓库里不存在」的文件。

## 要做
1. 打开 `DIGITS.md`，按表逐条核 `paper_v1.md` 里出现的每个数字：
   - 表里有、且标注是「定理结论」→ 保留，并把定理名写进正文括号（格式：`(theorem_name, commit)`）
   - 表里有、但标注是「#eval 实测」→ 正文措辞必须降级成「实测（`#eval`）」，**不许写「proved」**
   - 表里没有 / 标 🔴 → **降级或删掉**：`421 ≠ 160` 改成「两码长度不同（未机检，见 DIGITS.md 🔴）」或直接删句，二选一，别留模糊话
2. **悬空引用处理**（两种都行，选一种并写清楚）：
   - ① 换成仓库里**确实存在**的等价定理（`widthMax 10 = 10` / `threshold_tight` / `ten_ne_eleven` 这些在 `ReadsWithinTheorem.lean` 被移出后是否还在别的文件里？查一下；**查不到就不许编**）
   - ② 保留结论但标注「机检文件待恢复（`quarantine/broken_20261203_2350/ReadsWithinTheorem.lean`）」，并把「已机检」降成「机检进行中」
3. 文末 `## Changelog (P9)`：每条一行「原话 → 新话 / 删除」，并写「共核 N 个数字，降级 X 个，删 Y 个」。
4. 全文再扫一遍：任何「proved / verified / formalized」后面跟的数字，必须能在 `DIGITS.md` 里找到对应行。

## 硬规矩
- **只改 `paper_v1.md`**；`git add` 只加它；不动任何 `.lean`、不改 `DIGITS.md`
- 不许新增任何结论；只许降级、加限定、换引用
- 不许出现「P ≠ NP」的断言式表述
- commit message：`P9 按 DIGITS 核稿: 421!=160 降级(无定理) + ReadsWithin 悬空引用改为待恢复/换定理; 核N条降级X删Y; 未改lean`

## 报告（≤10 行）
核了多少条数字｜降级了哪几条（各一句）｜`421 ≠ 160` 怎么处理的｜悬空引用选了①还是②，换成哪个定理（或标了待恢复）｜删了几处｜`wc -l` 前后｜有没有「proved + 无定理数字」残留（必须 0）｜commit
