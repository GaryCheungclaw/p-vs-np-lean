#!/usr/bin/env python3
"""核对文档里点名的定理/定义是否真的存在。

踩过的坑：模块文档里写了 `some_lemma`，代码里根本没有（2026-11-25 修了 6 处）。
用法：python3 tools/check_docs.py [--md]
退出码 1 = 有假声称。
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = sorted((ROOT / "PvsNP").glob("*.lean")) + [ROOT / "PvsNP.lean"]

decl_re = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([A-Za-z_][\w'.]*)",
    re.M,
)


def collect_names():
    names = set()
    for f in LEAN:
        for m in decl_re.finditer(f.read_text(encoding="utf-8", errors="ignore")):
            names.add(m.group(2))
    return names


def module_names():
    """`PvsNP/*.lean` 的文件名主干：文档里点名「`LookupTM`」指的是模块，不是声明。"""
    return {f.stem for f in (ROOT / "PvsNP").glob("*.lean")}


# 明说「还没证 / 待证」的行不算假声称
HONEST = ("还没证", "尚未证", "待证", "未证", "TODO", "要证", "需要", "计划", "下一步", "未做",
          "尚未存在", "尚不存在", "待建", "未建")


def backticks(text):
    for m in re.finditer(r"`([^`\n]{2,70})`", text):
        line_start = text.rfind("\n", 0, m.start()) + 1
        line_end = text.find("\n", m.end())
        line = text[line_start: line_end if line_end >= 0 else len(text)]
        if any(k in line for k in HONEST):
            continue
        yield m.group(1)


def main():
    names = collect_names()
    short = {n.split(".")[-1] for n in names}
    mods = module_names()
    mds = sorted(ROOT.glob("NOTES_*.md")) + sorted(ROOT.glob("HANDOFF_*.md"))
    targets = LEAN + (mds if "--md" in sys.argv else [])
    bad = []
    for f in targets:
        text = f.read_text(encoding="utf-8", errors="ignore")
        for frag in backticks(text):
            cand = frag.strip()
            if not re.fullmatch(r"[A-Za-z_][\w'.]*", cand):
                continue
            if cand.endswith(".md") or cand.endswith(".lean"):
                continue  # 文件名
            if "_" not in cand and not cand.endswith("TM"):
                continue
            if cand in names or cand.split(".")[-1] in short:
                continue
            if cand == f.stem + "TM" or cand == f.stem:
                continue  # 模块名
            if cand in mods:
                continue  # 点名的其它模块（如 `LookupTM` = PvsNP/LookupTM.lean）
            if re.fullmatch(r"[a-z]_[a-z]+", cand):
                continue  # 数学记法 d_i 之类
            bad.append((f.relative_to(ROOT), cand))
    if not bad:
        print("OK: %d files, no false claims" % len(targets))
        return 0
    print("%d suspicious identifiers (mentioned in docs, no such declaration):" % len(bad))
    for f, c in bad:
        print("  %s: `%s`" % (f, c))
    # .md 设计文档里点名的「计划要建的」机器算提示，不算失败
    return 0 if "--md" in sys.argv else 1


if __name__ == "__main__":
    sys.exit(main())
