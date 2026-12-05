#!/usr/bin/env python3
"""claim_check.py -- consistency gate for paper/manuscript.md.

Four checks. Exit code 0 only if all four pass. Never calls lake or lean.

  1. Name resolution. Every backticked Lean identifier that functions as a
     theorem/definition name in the manuscript is resolved against the
     declarations of PvsNP/*.lean. Anything unresolvable is reported.

  2. Forbidden names. The 13 identifiers of the do-not-write list
     (paper/OUTLINE.md §7: 2 vacuous + 1 tautology + 8 overclaims) must not
     occur anywhere in the manuscript, not even inside a code span.

  3. Forbidden phrases. `first`, `novel`, `improves on`, `beats`, `证明了`
     must not occur. Matching is case-insensitive and on word boundaries so
     that `first` does not fire inside `firstly` and `novel` not inside
     `novelty`; either way the words are barred from the manuscript.

  4. Word counts. Per-section counts, compared with the OUTLINE budget below
     (derived from the scope each OUTLINE section must cover) and with the
     word count of the corresponding section in the approved source drafts,
     so that a lost paragraph is caught. Bridging sentences and the added
     glossary/appendix are the only permitted deltas.
"""

import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MS = os.path.join(ROOT, "paper", "manuscript.md")
LEAN_GLOB = os.path.join(ROOT, "PvsNP", "*.lean")
DRAFTS = {  # section prefix -> source file
    "1 Introduction": "paper/draft_s1256.md",
    "2 Formal framework": "paper/draft_s1256.md",
    "3 Depth-2 counting": "paper/draft_s34.md",
    "4 Finite exact values": "paper/draft_s34.md",
    "5 Relation to prior work": "paper/draft_s1256.md",
    "6 Limitations and scope": "paper/draft_s1256.md",
}

# ---------------------------------------------------------------- check 2 data
# paper/OUTLINE.md §7 (11 items / 13 names). Never state these as results.
FORBIDDEN_NAMES = [
    # §7.1 vacuous (2)
    "depth2_parity_needs_wide_term",
    "depth2_parity_exponential",
    # §7.2 tautology (1)
    "restricted_vars_le",
    # §7.3 overclaims (8 items): dominated upper bounds at n = 9..13
    "cap9_le_84",
    "cap10_le_152",
    "cap11_le_278",
    "cap12_le_512",
    "cap13_le_944",
    # §7.3: restriction-chain items
    "fss_step",
    "iterated_kill",
    "badWeight_le_perTermSum",
    "badWeight_le_wideCount",
    "badWeight_le_widthMul",
]

FORBIDDEN_PHRASES = ["first", "novel", "improves on", "beats", "证明了"]

# ---------------------------------------------------------------- check 4 data
# OUTLINE budget: (min_words, max_words). The OUTLINE does not fix numbers; the
# ranges encode the scope each section must cover (e.g. §1 states object, three
# deliverables and the honesty boundary; §4 carries five subsections and two
# tables). They are deliberately wide; a section outside its range is a signal,
# not a style complaint.
BUDGET = {
    "Binding contribution statement": (30, 90),
    "Terminology and notation": (150, 320),
    "1 Introduction": (500, 820),
    "2 Formal framework": (600, 950),
    "3 Depth-2 counting": (700, 1100),
    "4 Finite exact values": (800, 1200),
    "5 Relation to prior work": (350, 650),
    "6 Limitations and scope": (350, 650),
    "Appendix A Reproducibility": (120, 300),
}
DRAFT_BUDGET = 60  # words a section may gain/lose relative to its source draft


def words(text):
    return sum(1 for tok in text.split() if re.search(r"[A-Za-z0-9]", tok))


def sections(text):
    """Split on level-2 headings; return [(title, body-with-heading)]."""
    parts = re.split(r"^## ", text, flags=re.M)[1:]
    return [(p.split("\n", 1)[0].strip(), p) for p in parts]


def lean_declarations():
    decl = {}
    pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*"
        r"(?:private\s+|protected\s+|noncomputable\s+|partial\s+)?"
        r"(theorem|lemma|def|abbrev|structure|inductive|instance)\s+"
        r"([A-Za-z_][A-Za-z0-9_']*)"
    )
    for path in sorted(glob.glob(LEAN_GLOB)):
        with open(path, encoding="utf-8", errors="ignore") as fh:
            for line in fh:
                m = pat.match(line)
                if m:
                    decl.setdefault(m.group(2), os.path.relpath(path, ROOT))
    return decl


def code_spans(text):
    return re.findall(r"`([^`\n]+)`", text)


def name_like(tok):
    """A backticked token that is meant as a Lean name, not as maths."""
    return (
        re.fullmatch(r"[a-z][A-Za-z0-9_']*", tok) is not None
        and "_" in tok
    )


def main():
    fails = []
    with open(MS, encoding="utf-8") as fh:
        text = fh.read()

    print("manuscript:", os.path.relpath(MS, ROOT))
    print("words     :", words(text))

    # ---- 1. name resolution ------------------------------------------------
    decls = lean_declarations()
    names = sorted({t for t in code_spans(text) if name_like(t)})
    missing = [n for n in names if n not in decls]
    print("\n[1] name resolution: %d backticked names, %d unresolved" % (len(names), len(missing)))
    for n in names:
        print("    %-36s %s" % (n, decls.get(n, "*** NOT FOUND ***")))
    if missing:
        fails.append("unresolved Lean names: " + ", ".join(missing))

    # ---- 2. forbidden names ------------------------------------------------
    hit2 = []
    for banned in FORBIDDEN_NAMES:
        for m in re.finditer(r"(?<![A-Za-z0-9_])" + re.escape(banned) + r"(?![A-Za-z0-9_])", text):
            line = text.count("\n", 0, m.start()) + 1
            hit2.append("%s (line %d)" % (banned, line))
    print("\n[2] forbidden names: %d/%d barred identifiers, %d hit(s)"
          % (len(FORBIDDEN_NAMES), len(FORBIDDEN_NAMES), len(hit2)))
    for h in hit2:
        print("    HIT", h)
    if hit2:
        fails.append("forbidden names present: " + ", ".join(hit2))

    # ---- 3. forbidden phrases ---------------------------------------------
    hit3 = []
    low = text.lower()
    for phrase in FORBIDDEN_PHRASES:
        pat = r"(?<![A-Za-z0-9_])" + re.escape(phrase.lower()) + r"(?![A-Za-z0-9_])"
        for m in re.finditer(pat, low):
            line = low.count("\n", 0, m.start()) + 1
            hit3.append("%s (line %d)" % (phrase, line))
    print("\n[3] forbidden phrases: %d scanned, %d hit(s)"
          % (len(FORBIDDEN_PHRASES), len(hit3)))
    for h in hit3:
        print("    HIT", h)
    if hit3:
        fails.append("forbidden phrases present: " + ", ".join(hit3))

    # ---- 4. word counts ----------------------------------------------------
    secs = sections(text)
    draft_words = {}
    for fname in sorted(set(DRAFTS.values())):
        with open(os.path.join(ROOT, fname), encoding="utf-8") as fh:
            for title, body in sections(fh.read()):
                draft_words[title] = words(body)

    def budget_for(title):
        for key, rng in BUDGET.items():
            if title.startswith(key):
                return rng
        return (0, 10 ** 9)

    print("\n[4] word counts (manuscript vs OUTLINE budget vs source draft)")
    print("    %-34s %6s %12s %12s %6s" % ("section", "words", "budget", "draft", "delta"))
    for title, body in secs:
        n = words(body)
        lo, hi = budget_for(title)
        src = draft_words.get(title)
        delta = "" if src is None else "%+d" % (n - src)
        flag = "" if lo <= n <= hi else "  OUT OF BUDGET"
        print("    %-34s %6d %5d-%-6d %12s %6s%s"
              % (title[:34], n, lo, hi, "-" if src is None else src, delta, flag))
        if not (lo <= n <= hi):
            fails.append("section %r outside OUTLINE budget (%d not in %d..%d)"
                         % (title, n, lo, hi))
        if src is not None and abs(n - src) > DRAFT_BUDGET:
            fails.append("section %r deviates from source draft by %+d words" % (title, n - src))
    print("    %-34s %6d" % ("TOTAL", words(text)))

    # ---- verdict -----------------------------------------------------------
    print()
    if fails:
        print("FAIL")
        for f in fails:
            print("  -", f)
        return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
