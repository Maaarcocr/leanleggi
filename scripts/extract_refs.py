#!/usr/bin/env python3
"""Extract cross-references from the structural model (data/model/*.json).

Two sources:
  * tagged  – Normattiva <ref href="/akn/..."> markup, resolved by href;
  * parsed  – untagged Italian citation chains ("articoli 56, comma 5, 65 e
              99, commi 1 e 3", "comma 3 dell'articolo 8", "di cui al comma 4")
              with no act designator after them, which therefore point inside
              the same act.
A chain followed by a designator of another act ("del decreto ...", "della
legge ...", "del codice ...") or by an anaphoric one ("del citato decreto",
"dello stesso", "del medesimo", ...) is not treated as internal. Citations
inside quotations, Normattiva editorial notes ("ha disposto (con l'art. ..."),
and upper-case editorial notes are ignored.

The script finds *candidates*. Every reference that fails to resolve is read
by hand before it is reported (see FINDINGS.md).
"""
import json, re, sys, pathlib
from collections import Counter

LAT = ("bis|ter|quater|quinquies|sexies|septies|octies|novies|nonies|decies|undecies|duodecies|"
       "terdecies|quaterdecies|quinquiesdecies|sexiesdecies|septiesdecies|octiesdecies")
NUM = rf"\d+(?:\s?-\s?[a-z]+\b|\s(?:{LAT})\b|(?:{LAT})\b)?(?:\.\d+(?![\d/]))?"
ORD = ["primo", "secondo", "terzo", "quarto", "quinto", "sesto", "settimo", "ottavo", "nono", "decimo",
       "undicesimo", "dodicesimo", "tredicesimo", "quattordicesimo", "quindicesimo", "sedicesimo",
       "diciassettesimo", "diciottesimo", "diciannovesimo", "ventesimo"]
ORDRE = "|".join(ORD)

def nn(s):
    s = s.strip().lower()
    m = re.match(r"(\d+)\s?-?\s?([a-z]+)?(\.\d+)?$", s)
    if not m: return s
    return m.group(1) + ("-" + m.group(2) if m.group(2) else "") + (m.group(3) or "")

R = lambda p, f=0: re.compile(p, re.I | f)
WS = r"\s*"
RE_NUM = R(rf"\s*({NUM})")
RE_SEP_ITEM = R(r"\s*(?:\)\))?\s*(?:,\s*)?(?:\be\b|\bed\b|\bo\b|\bod\b|\bnonche'|\bnonché|\ba\b|\bal\b)?\s*(?:\(\()?\s*(?:(?:dell'|degli|agli|all'|nell'|negli)\s*(?:articol[oi]|artt?\.)\s*)?(?:da\s+(?=\d))?")
RE_COMMA_SING = R(rf"\s*,?\s*(?:\(\(\s*,?\s*)?comma\s+({NUM})")
RE_COMMI = R(rf"\s*,?\s*(?:\(\(\s*,?\s*)?commi\s+(?:da\s+({NUM})\s+a(?:l)?\s+({NUM})|({NUM}(?:\s*,\s*{NUM})*(?:\s*,?\s*(?:\be\b|\bed\b|\bo\b)\s*{NUM})?))")
RE_ORDCOMMA = R(rf"\s*,?\s*((?:{ORDRE})(?:\s*(?:,|\be\b)\s*(?:{ORDRE}))*)\s+comm[ai]\b")
TAIL_ITEM = R(rf"""\s*,?\s*(?:
      (?:letter[ae]|lett\.)\s+[a-z](?:-?(?:{LAT}))?\)(?:\s*(?:,|\be\b|\bed\b|\bo\b|\ba\b)\s*[a-z](?:-?(?:{LAT}))?\))* |
      (?:numeri|numero|n\.)\s+\d+(?:-?(?:{LAT}))?\)?(?:\s*(?:,|\be\b|\bo\b)\s*\d+\)?)* |
      (?:(?:{ORDRE}|ultimo|penultimo)(?:\s*(?:,|\be\b)\s*(?:{ORDRE}|ultimo))*)\s+period[oi] |
      periodi\s+(?:{ORDRE})(?:\s*(?:,|\be\b)\s*(?:{ORDRE}))* |
      ultimo\s+comma | (?:e|ed|o)\s+(?:{ORDRE})\s+comma | e\s+seguiti | alinea | capoverso | e\s+seguenti | e\s+ss\. | \(\s*\d+\s*\) | \(\(|\)\) |
      nota\s+[IVX0-9]+\)? | parte\s+(?:prima|seconda|terza|I|II|III)\b | paragrafo\s+\d+ | (?:ad?|ed)\s+eccezione\s+(?:del|dei)\s+comm[ai]\s+[0-9a-z\-]+(?:\s*(?:,|\be\b)\s*[0-9a-z\-]+)* | periodi\s+dal\s+\w+\s+al\s+\w+ | periodi\s+da\s+\d+\s+a\s+\d+
    )""", re.X)
EXTERNAL = R(r"""^\s*,?\s*(?:\(\(\s*)?(?:(?:del|della|dello|dell'|dei|delle|degli|di|al|alla|n\.|ai\s+sensi\s+del)\s*(?!presente\b)|(?:legge|decreto|regio|codice|d\.\s?lgs|d\.\s?l\.|d\.\s?p\.\s?r)\b)""")
SELFQ = R(r"^\s*,?\s*(?:\(\(\s*)?(?:del|della|dello|dell')\s*present[ei]\s+(?:decreto|legge|testo|codice)")
THIS_ART = R(r"^\s*,?\s*(?:del|dello)\s+presente\s+articolo")
ANAPHOR_BEFORE = R(r"(?:n\.\s*\d+\s*,?\s*(?:a|ad)\s+eccezione\s+(?:degli|dell'|del)\s*$)|(?:medesim|stess|citat|predett|suddett|richiamat|menzionat|indicat|anzidett|precitat)[oaie]\s*(?:\(\()?\s*$")
START_ART = R(r"\b(?:articol[oi]|artt?\.)\s*(?=\d)")
START_COMMA = R(rf"\b(?:(?:commi|comma)\s+(?:da\s+{NUM}\s+a(?:l)?\s+{NUM}|{NUM}(?:\s*,\s*{NUM})*(?:\s*,?\s*(?:\be\b|\bed\b|\bo\b)\s*{NUM})?)|(?:{ORDRE})(?:\s*(?:,|\be\b)\s*(?:{ORDRE}))*\s+comm[ai]\b)")

def ords(s): return [str(ORD.index(x.lower()) + 1) for x in re.findall(ORDRE, s, re.I)]
def nums(s): return [nn(x) for x in re.findall(NUM, s, re.I)]

def skip_tail(t, p):
    while True:
        m = TAIL_ITEM.match(t, p)
        if not m or m.end() == p: return p
        p = m.end()

def parse_commi(t, p):
    m = RE_COMMA_SING.match(t, p)
    if m: return [nn(m.group(1))], m.end()
    m = RE_COMMI.match(t, p)
    if m:
        if m.group(1): return [nn(m.group(1)), nn(m.group(2))], m.end()
        return nums(m.group(3)), m.end()
    m = RE_ORDCOMMA.match(t, p)
    if m: return ords(m.group(1)), m.end()
    return None, p

def parse_art_chain(t, p):
    """p is just after 'articolo '. Returns ([(art, [commi]|None)], end)."""
    items = []
    while True:
        m = RE_NUM.match(t, p)
        if not m: break
        art = nn(m.group(1)); p = m.end()
        coms, p = parse_commi(t, p)
        p = skip_tail(t, p)
        items.append((art, coms))
        s = RE_SEP_ITEM.match(t, p)
        if s and (t[p:s.end()].strip() or t[:p].rstrip().endswith((",", "))", "(("))) and RE_NUM.match(t, s.end()) and not re.match(r"\s*(?:per\s+cento|%|euro|anni|giorni|mesi)", t[RE_NUM.match(t, s.end()).end():], re.I):
            # "e 2 del..." continues the chain only for plain numbers
            p = s.end(); continue
        break
    return items, p

def zones(t):
    z = []
    for m in re.finditer(r"«[^»]*»|\"[^\"]*\"|“[^”]*”", t): z.append((m.start(), m.end()))
    for m in re.finditer(r"ha\s+disposto\s*\((?:[^()]|\([^()]*\))*\)", t, re.I): z.append((m.start(), m.end()))
    for m in re.finditer(r"\(con\s+(?:l'art|gli\s+artt|l'articolo)[^)]*\)", t, re.I): z.append((m.start(), m.end()))
    for m in re.finditer(r"[A-Z0-9'\.,;\(\) ]{40,}", t):  # upper-case editorial notes
        if sum(ch.isalpha() for ch in m.group()) > 25: z.append((m.start(), m.end()))
    return z

def inside(a, b, spans): return any(s < b and a < e for s, e in spans)

def internal_after(t, p):
    p = skip_tail(t, p)
    rest = t[p:p + 160]
    if SELFQ.match(rest): return True
    if THIS_ART.match(rest): return True
    return not EXTERNAL.match(rest)

DESIG = R(r"""^\s*,?\s*(?:\(\(\s*)?(?:del|della|dello|dell')\s*
    (?:citato\s+|predetto\s+)?
    (?:testo\s+unico[^;]{0,160}?(?:approvato\s+con|di\s+cui\s+al)\s+)?
    (?:decreto\s+del\s+Presidente\s+della\s+Repubblica|d\.\s?p\.\s?r\.|decreto\s+legislativo|d\.\s?lgs\.|legge)\s+
    (?:(?:\d{1,2}°?\s+[a-z]+\s+(\d{4}),?\s*n\.\s*(\d+))|(?:n\.\s*(\d+)\s+del\s+(\d{4})))""", re.X)


def external_act(t, p, by_num):
    m = DESIG.match(t[skip_tail(t, p):][:260])
    if not m: return None
    year, num = (m.group(1), m.group(2)) if m.group(1) else (m.group(4), m.group(3))
    return by_num.get((num, year))


def act_key_from_href(h):
    m = re.match(r"/akn/it/act/([A-Za-z._]+)/stato/(\d{4})(?:-\d\d-\d\d)?/(\d+)/", h)
    if not m: return None
    t = m.group(1).lower().replace("_", "")
    t = {"decretodelpresidentedellarepubblica": "dpr", "decretolegislativo": "dlgs", "legge": "legge"}.get(t, t)
    return (t, m.group(2), m.group(3))

def frag(h):
    m = re.search(r"#art_([0-9]+)([a-z]*)((?:\.[0-9]+)?)(?:-com([0-9]+)([a-z]*)((?:\.[0-9]+)?))?(?:$|-|__)", h)
    if not m: return None, None
    art = m.group(1) + ("-" + m.group(2) if m.group(2) else "") + m.group(3)
    com = m.group(4) + ("-" + m.group(5) if m.group(5) else "") + m.group(6) if m.group(4) else None
    return art, com

def main():
    model = pathlib.Path(sys.argv[1]); out = pathlib.Path(sys.argv[2])
    acts, ACT_KEYS, BY_NUM = {}, {}, {}
    for f in sorted(model.glob("*.json")):
        d = json.loads(f.read_text()); acts[d["slug"]] = d
        m = re.match(r"urn:nir:[a-z.]+:([a-z.]+):(\d{4})-\d\d-\d\d;(\d+)", d["urn"])
        kind = {"decreto": "dpr", "decreto.del.presidente.della.repubblica": "dpr",
                "decreto.legislativo": "dlgs", "legge": "legge"}[m.group(1)]
        ACT_KEYS[(kind, m.group(2), m.group(3))] = d["slug"]
        BY_NUM[(m.group(3), m.group(2))] = d["slug"]
    refs, markup = [], []
    for slug, d in acts.items():
        for a in d["articles"]:
            if a["abrogated"]: continue
            # repeal lists ("Abrogazioni") enumerate provisions of *other* acts, often
            # without a preposition before the act ("articolo 4, comma 3, legge ..."):
            # they are not internal references.
            if re.search(r"abrogazion|norme abrogate|disposizioni abrogate", a["heading"], re.I): continue
            for c in a["commi"]:
                if c["abrogated"]: continue
                t = c["text"]
                tagged = [(r["start"], r["end"]) for r in c["refs"]]
                z = zones(t)
                def add(tact, tart, tcom, how, s, e):
                    refs.append({"src_act": slug, "src_art": a["num"], "src_comma": c["num"],
                                 "tgt_act": tact, "tgt_art": tart, "tgt_comma": tcom, "how": how,
                                 "cite": " ".join(t[s:e].split()),
                                 "snippet": " ".join(t[max(0, s - 100):e + 100].split())})
                for r in c["refs"]:
                    k = act_key_from_href(r["href"])
                    nm = re.findall(r"\bn\.\s*(\d+)", r["text"])
                    if k and nm and nm[-1] != k[2]:
                        markup.append({"act": slug, "art": a["num"], "comma": c["num"], "href": r["href"], "text": r["text"]})
                        continue
                    if k and k in ACT_KEYS and not inside(r["start"], r["end"], z):
                        art, com = frag(r["href"])
                        # Normattiva sometimes splits one citation over several <ref>s and
                        # gives the pieces wrong hrefs: keep a tagged reference only when
                        # its visible text starts by naming the same article.
                        vis = re.match(rf"\s*(?:\(\()?\s*(?:articol[oi]|artt?\.)\s*({NUM})", r["text"], re.I)
                        if art and vis and nn(vis.group(1)) == art:
                            add(ACT_KEYS[k], art, com, "tagged", r["start"], r["end"])
                        elif art:
                            markup.append({"act": slug, "art": a["num"], "comma": c["num"], "href": r["href"], "text": r["text"]})
                used = []
                # "comma X dell'articolo Y"
                for m in START_COMMA.finditer(t):
                    # "articolo 323, comma 9, dell'articolo 329, ..." : the comma belongs to
                    # the preceding article, not to the following one.
                    if re.search(rf"(?:articol[oi]|artt?\.)\s*{NUM}\s*,\s*(?:\(\(\s*)?$", t[max(0, m.start() - 40):m.start()], re.I):
                        continue
                    coms, p = parse_commi(t, m.start())
                    if coms is None: continue
                    q = skip_tail(t, p)
                    mm = re.compile(r"\s*,?\s*(?:dell'|del|dello)\s*(?:articolo|art\.)\s*", re.I).match(t, q)
                    if not mm: continue
                    items, e = parse_art_chain(t, mm.end())
                    if not items: continue
                    used.append((m.start(), e))
                    if inside(m.start(), e, tagged + z) or ANAPHOR_BEFORE.search(t[max(0, m.start() - 30):m.start()]): continue
                    if not internal_after(t, e): continue
                    for cn in coms: add(slug, items[0][0], cn, "parsed", m.start(), e)
                    for art, cc in items[1:]:
                        for cn in (cc or [None]): add(slug, art, cn, "parsed", m.start(), e)
                for m in START_ART.finditer(t):
                    if inside(m.start(), m.end(), used): continue
                    items, e = parse_art_chain(t, m.end())
                    if not items: continue
                    used.append((m.start(), e))
                    if inside(m.start(), e, tagged + z): continue
                    if ANAPHOR_BEFORE.search(t[max(0, m.start() - 30):m.start()]): continue
                    if not internal_after(t, e):
                        ext = external_act(t, e, BY_NUM)
                        if ext and ext != slug:
                            for art, cc in items:
                                for cn in (cc or [None]): add(ext, art, cn, "parsed-external", m.start(), e)
                        continue
                    for art, cc in items:
                        for cn in (cc or [None]): add(slug, art, cn, "parsed", m.start(), e)
                # bare "comma X" -> same article
                for m in START_COMMA.finditer(t):
                    if inside(m.start(), m.end(), used + tagged + z): continue
                    coms, p = parse_commi(t, m.start())
                    if coms is None: continue
                    rest = t[skip_tail(t, p):][:160]
                    if re.match(r"\s*,?\s*(?:\(\(\s*)?(?:dell'|del|dello|della|dei|delle|degli|di\s+cui|ai\s+sensi)", rest, re.I) and not THIS_ART.match(rest):
                        continue
                    if ANAPHOR_BEFORE.search(t[max(0, m.start() - 30):m.start()]): continue
                    for cn in coms: add(slug, a["num"], cn, "parsed-same-article", m.start(), p)
    out.write_text(json.dumps(refs, ensure_ascii=False, indent=1))
    (out.parent / "markup_issues.json").write_text(json.dumps(markup, ensure_ascii=False, indent=1))
    print("tagged refs whose href disagrees with the cited act number:", len(markup))
    print(len(refs), Counter(r["how"] for r in refs))

if __name__ == "__main__":
    main()
