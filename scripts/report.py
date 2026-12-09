#!/usr/bin/env python3
"""Turn the curated data/findings.json into
  * LeanLeggi/Findings.lean – one theorem per faulty reference, proved by `decide`;
  * FINDINGS.md            – the report, quoting the official text.
Every reference listed in findings.json must be one the extractor found and the
Lean checker flagged; the script fails otherwise."""
import json, pathlib, re, sys, subprocess

ROOT = pathlib.Path(sys.argv[1])
F = json.loads((ROOT / "data/findings.json").read_text())
refs = json.loads((ROOT / "data/refs.json").read_text())
model = {f.stem: json.loads(f.read_text()) for f in (ROOT / "data/model").glob("*.json")}
ART = {s: {a["num"]: a for a in d["articles"]} for s, d in model.items()}
NAMES = {
 "tuir": "TUIR (DPR 917/1986)", "iva": "DPR 633/1972 (IVA)", "accertamento": "DPR 600/1973", "riscossione": "DPR 602/1973",
 "sanzioni_471": "D.Lgs. 471/1997", "sanzioni_472": "D.Lgs. 472/1997", "contenzioso_546": "D.Lgs. 546/1992",
 "statuto_contribuente": "L. 212/2000", "tu_sanzioni": "TU sanzioni (D.Lgs. 173/2024)",
 "tu_giustizia_trib": "TU giustizia tributaria (D.Lgs. 175/2024)", "tu_versamenti": "TU versamenti e riscossione (D.Lgs. 33/2025)",
 "tu_tributi_minori": "TU tributi erariali minori (D.Lgs. 174/2024)", "tu_registro": "TU registro (D.Lgs. 123/2025)",
 "tu_iva": "TU IVA (D.Lgs. 10/2026)", "tu_imposte_redditi": "TU imposte sui redditi (D.Lgs. 117/2026)",
 "tu_adempimenti": "TU adempimenti e accertamento (D.Lgs. 141/2026)"}
ORIG = {"tagged": "marcato", "parsed": "testuale", "parsed-same-article": "stessoArticolo", "parsed-external": "testualeEsterno"}
FAULT = {"articoloInesistente": "the article does not exist", "articoloAbrogato": "the article is repealed",
         "commaInesistente": "the comma does not exist", "commaAbrogato": "the comma is repealed"}

def q(s): return json.dumps(s, ensure_ascii=False)
def ident(slug): return "".join(p.capitalize() for p in slug.split("_"))

def find_ref(sa, sart, sc, ta, tart, tc):
    c = [r for r in refs if r["src_act"] == sa and r["src_art"] == sart and r["src_comma"] == sc
         and r["tgt_act"] == ta and r["tgt_art"] == tart and r["tgt_comma"] == tc]
    if not c: sys.exit(f"reference not found in data/refs.json: {sa} {sart}.{sc} -> {ta} {tart}.{tc}")
    return c[0]

END = re.compile(r"(?<!\bn)(?<!\bart)(?<!\bss)\.\)*\s+(?=\(*[A-Z«])|;\)*\s+")


def sentence(text, cite):
    t = " ".join(text.split()); c = " ".join(cite.split())
    i = t.find(c)
    if i < 0: return t[:400]
    starts = [m.end() for m in END.finditer(t, 0, i)]
    s = starts[-1] if starts else 0
    m = END.search(t, i + len(c))
    e = m.start() + 1 if m else len(t)
    out = t[s:e]
    if len(out) > 600:
        out = ("… " if i - s > 250 else "") + t[max(s, i - 250): min(e, i + len(c) + 250)] + " …"
    return out


def fault(r):
    a = ART[r["tgt_act"]].get(r["tgt_art"])
    if a is None: return "articoloInesistente", ""
    if a["abrogated"]: return "articoloAbrogato", a.get("note", "")
    cs = [c for c in a["commi"] if c["num"] == r["tgt_comma"]]
    if not cs: return "commaInesistente", "commi: " + ", ".join(c["num"] for c in a["commi"])
    return "commaAbrogato", " ".join(cs[0]["text"].split())

def site(act, art, comma):
    s = f"{NAMES[act]}, art. {art}"
    if comma: s += f", comma {comma}"
    return s

lean = ["import LeanLeggi.Corpus", "", "/-!", "# Confirmed findings",
        "", "Each theorem states that a reference found in the official text does not",
        "resolve in the model of the corpus, and is proved by `decide` (kernel",
        "reduction, no axioms). The quoted text and the reading behind each one are in",
        "`FINDINGS.md`.", "-/", "", "namespace LeanLeggi.Findings", "open LeanLeggi Corpus", "",
        "set_option maxRecDepth 100000", ""]
md = []
for f in F:
    md.append(f"### {f['id']}. {f['title']}\n")
    md.append(("**Applies from 1 January 2027.** " if f["scope"] == "new" else "") + f["note"] + "\n")
    if "gap" in f:
        act, art = f["gap"]
        a = ART[act][art]
        md.append(f"- {site(act, art, None)}: commi {', '.join(c['num'] for c in a['commi'])}. "
                  f"Lean: `{f['id'].lower()}_gap`.\n")
        lean += [f"/-- {f['id']}: {f['title']}. -/",
                 f"theorem {f['id'].lower()}_gap :",
                 f"    ({ident(act)}.articolo? {q(art)}).map (·.commi.map (·.num)) =",
                 f"      some [{', '.join(q(c['num']) for c in a['commi'])}] := by decide", ""]
    for i, (sa, sart, sc, ta, tart, tc) in enumerate(f.get("refs", [])):
        r = find_ref(sa, sart, sc, ta, tart, tc)
        k, tinfo = fault(r)
        src = ART[sa][sart]; cm = [c for c in src["commi"] if c["num"] == sc][0]
        quote = sentence(cm["text"], r["cite"])
        name = f"{f['id'].lower()}_{chr(97 + i)}"
        com = f"some {q(tc)}" if tc else "none"
        lean += [f"/-- {f['id']}: {site(sa, sart, sc)} → {site(ta, tart, tc)}. -/",
                 f"theorem {name} :",
                 f"    check corpus ⟨⟨{q(sa)}, {q(sart)}, {q(sc)}⟩, {q(ta)}, {q(tart)}, {com}, .{ORIG[r['how']]}⟩",
                 f"      = some .{k} := by decide", ""]
        tgt = site(ta, tart, tc)
        md.append(f"- **{site(sa, sart, sc)}** cites {tgt}: {FAULT[k]}"
                  + (f" ({re.sub(r'^[(]+|[).]+$', '', tinfo.strip())})" if k.endswith("Abrogato") and tinfo else "")
                  + (f" ({tinfo})" if k == "commaInesistente" else "") + f". Lean: `{name}`.\n"
                  + f"  > {quote}\n")
    md.append(f"*Fix:* {f['fix']}\n")
lean += ["end LeanLeggi.Findings", ""]
(ROOT / "LeanLeggi/Findings.lean").write_text("\n".join(lean))
(ROOT / "data/findings_body.md").write_text("\n".join(md))
print("theorems:", sum(1 for l in lean if l.startswith("theorem")))
