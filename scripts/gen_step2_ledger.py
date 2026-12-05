#!/usr/bin/env python3
# 生成步骤二完整台账（不截断）：commit 全列 + 交接卡全文照录 + 交付节照录
import subprocess, os, re, datetime, json, sys

REPO = "/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean"
OUT = "/tmp/pnp3/STEP2_LEDGER_FULL.md"
os.chdir(REPO)

def sh(*args):
    return subprocess.run(args, capture_output=True, text=True).stdout

# ---------- 1. commits ----------
raw = sh("git", "log", "--since=2026-11-30 00:00", "--date=iso-strict",
         "--pretty=format:%H\x1f%ad\x1f%s\x1f%b\x1e")
commits = []
for rec in raw.split("\x1e"):
    rec = rec.strip("\n")
    if not rec.strip():
        continue
    parts = rec.split("\x1f")
    if len(parts) < 3:
        continue
    h, ad, subj = parts[0], parts[1], parts[2]
    body = parts[3] if len(parts) > 3 else ""
    commits.append({"h": h, "ad": ad, "subj": subj, "body": body.strip()})

by_date = {}
for c in commits:
    d = c["ad"][:10]
    by_date.setdefault(d, []).append(c)

# ---------- 2. 新增 .lean ----------
lean_added = [x for x in sh("git", "log", "--since=2026-11-30", "--diff-filter=A",
                            "--name-only", "--pretty=format:", "--", "PvsNP").splitlines() if x.endswith(".lean")]
lean_added = sorted(set(lean_added))

# ---------- 3. 交接卡 ----------
card_added = [x for x in sh("git", "log", "--since=2026-11-30", "--diff-filter=A",
                            "--name-only", "--pretty=format:").splitlines() if re.match(r"^CARD_.*\.md$", x)]
card_added = sorted(set(card_added))

def first_commit_of(path):
    out = sh("git", "log", "--diff-filter=A", "--date=short", "--pretty=format:%ad\x1f%H",
             "--", path).strip()
    if not out:
        return ("?", "?")
    d, h = out.split("\x1f")[0], out.split("\x1f")[1]
    return (d, h[:7])

cards_by_date = {}
for c in card_added:
    if not os.path.exists(c):
        continue
    d, h = first_commit_of(c)
    cards_by_date.setdefault(d, []).append((c, h))

# ---------- 4. RESULT_E3 各节 ----------
res = ""
if os.path.exists("/tmp/pnp3/RESULT_E3.md"):
    res = open("/tmp/pnp3/RESULT_E3.md", encoding="utf-8", errors="replace").read()

lines = []
A = lines.append
A("步骤二 · 完整台账（2026-11-30 → 2026-12-04）")
A("")
A("全文不截断。两部分：")
A("- 第一部分：这一阶段的全部 commit 与交付节（按日分组，逐条列出）")
A("- 第二部分：交接卡全文照录（按首次提交日期分组），以及按卡交付的正文")
A("")
A("=" * 70)
A("零、覆盖表")
A("=" * 70)
A("")
A(f"{'项':<20}{'数'}")
A(f"{'总 commit':<20}{len(commits)}")
A(f"{'起止':<20}{min(by_date)} → {max(by_date)}")
A(f"{'新增 .lean':<20}{len(lean_added)}")
A(f"{'交接卡':<20}{len(card_added)} 份")
A("")
A("— 每日 commit 数 —")
for d in sorted(by_date):
    A(f"  {d}  {len(by_date[d])}")
A("")
A("— 交接卡日期分布 —")
for d in sorted(cards_by_date):
    A(f"  {d}  {len(cards_by_date[d])} 份")
A("")
A("=" * 70)
A("第一部分 · 逐日 commit 与交付")
A("=" * 70)
for d in sorted(by_date):
    A("")
    A("")

    A(f"【{d}】 {len(by_date[d])} 条 commit")
    A("")
    for c in by_date[d]:
        t = c["ad"][11:16]
        A(f"- {c['h'][:7]} {t} —— {c['subj']}")
        if c["body"]:
            for ln in c["body"].splitlines():
                if ln.strip():
                    A(f"    {ln.strip()}")
    A("")
    if d in cards_by_date:
        A(f"  ▸ 当日首次提交的交接卡 {len(cards_by_date[d])} 份：")
        for path, h in sorted(cards_by_date[d]):
            A(f"    · {path}（{h}）")
    A("")
    A("-" * 66)

A("")
A("=" * 70)
A("第二部分 · 交接卡全文照录")
A("=" * 70)
for d in sorted(cards_by_date):
    A("")
    A(f"### {d}（{len(cards_by_date[d])} 份）")
    for path, h in sorted(cards_by_date[d]):
        A("")
        A(f"#### {path}　〔首次提交 {h}〕")
        A("")
        try:
            body = open(path, encoding="utf-8", errors="replace").read().strip()
        except Exception as e:
            body = f"(读取失败: {e})"
        A(body)
        A("")
        A("-" * 66)

A("")
A("=" * 70)
A("第三部分 · 各卡交付正文（RESULT_E3 全文，共 %d 节）" % res.count("\n## §"))
A("=" * 70)
A("")
A(res)

open(OUT, "w", encoding="utf-8").write("\n".join(lines))
print("written", OUT, os.path.getsize(OUT), "bytes", len(lines), "lines")
print("commits", len(commits), "lean", len(lean_added), "cards", len(card_added))
