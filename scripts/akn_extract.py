#!/usr/bin/env python3
"""Extract a uniform structural model from Normattiva Akoma Ntoso XML.

Output JSON per act:
  {slug, urn, articles: [{num, heading, abrogated, commi: [{num, abrogated, text, refs:[{href,text,start,end}]}]}]}

Text keeps <ref> elements as placeholders so that tagged references can be
resolved by href, while untagged ones are parsed later from plain text.
Only numbered paragraphs (eId ..__para_N) are kept: Normattiva's
"AGGIORNAMENTO" notes and "((" / "))" markers are unnumbered paragraphs.
The consolidated testi unici of 2024-2025 publish the whole text as an annex
of plain paragraphs, so those are segmented by regex.
"""
import json, re, sys, pathlib
import xml.etree.ElementTree as ET

NS = {"a": "http://docs.oasis-open.org/legaldocml/ns/akn/3.0"}
A = "{%s}" % NS["a"]
ABROG = re.compile(r"^\(*\s*(ARTICOLO|COMMA|CAPO|TITOLO|SEZIONE)\s+(ABROGATO|SOPPRESSO)", re.I)
ABROG_ART_ANY = re.compile(r"\(\(\s*ARTICOLO\s+(ABROGATO|SOPPRESSO)", re.I)


def text_with_refs(el):
    """Flatten element text; return (text, refs) with ref char offsets."""
    out, refs = [], []
    def walk(e):
        if e.tag == A + "ref":
            start = sum(map(len, out))
            t = "".join(e.itertext())
            out.append(t)
            refs.append({"href": e.get("href", ""), "text": t, "start": start, "end": start + len(t)})
        else:
            if e.text: out.append(e.text)
            for c in e:
                walk(c)
                if c.tail: out.append(c.tail)
    walk(el)
    txt = "".join(out)
    return txt, refs


def norm_num(s):
    s = s.strip().rstrip(".").strip()
    s = re.sub(r"^(Art\.|Articolo)\s*", "", s, flags=re.I)
    return s.replace(" ", "").lower()


ITEM = re.compile(r"^\s*(?:\(\(\s*)?(?:[a-z](?:-?[a-z]+)?\)|\d+(?:-?[a-z]+)?\)|-\s)")


def infer_commi(t, refs, heading_el):
    """Old acts (DPR 600/602/633) do not number their commi: the official text
    separates them by line breaks. Split on line breaks, keep list items
    ("a)", "1)") with the comma that introduces them, number sequentially."""
    lines, pos = [], 0
    for m in re.finditer(r"[^\n]+", t):
        lines.append((m.start(), m.end(), m.group()))
    # skip heading / article number lines
    hdr = "".join(heading_el.itertext()) if heading_el is not None else ""
    segs = []
    for s0, e0, ln in lines:
        st = ln.strip()
        if not st or re.fullmatch(r"\(\(|\)\)|Art\.\s*\S+\.?|(?:\(\(?\s*\d+[a-z]?\s*\)\)?\s*)+", st) or (hdr and st == " ".join(hdr.split())):
            continue
        if segs and ITEM.match(ln):
            segs[-1][1] = e0
        else:
            segs.append([s0, e0])
    out = []
    for i, (s0, e0) in enumerate(segs):
        seg = t[s0:e0]
        sref = [dict(r, start=r["start"] - s0, end=r["end"] - s0) for r in refs if s0 <= r["start"] < e0]
        out.append({"num": str(i + 1), "abrogated": bool(ABROG.match(seg.strip().lstrip("(").strip())), "text": seg, "refs": sref})
    return out or [{"num": "", "abrogated": False, "text": t, "refs": refs}]


def extract_body(root):
    arts = []
    body = root.find(".//a:act/a:body", NS)
    if body is None:
        return arts
    for art in body.iter(A + "article"):
        num = norm_num("".join(art.find("a:num", NS).itertext())) if art.find("a:num", NS) is not None else art.get("eId", "")
        h = art.find("a:heading", NS)
        heading = " ".join("".join(h.itertext()).split()) if h is not None else ""
        commi, alltext, inferred = [], [], False
        for p in art.findall("a:paragraph", NS):
            eid = p.get("eId", "")
            t, refs = text_with_refs(p)
            alltext.append(t)
            if "__para_" not in eid:
                continue
            n = p.find("a:num", NS)
            cnum = norm_num("".join(n.itertext())) if n is not None else eid.split("__para_")[1]
            body_t = t
            if n is not None:  # drop the leading number from text
                nt = "".join(n.itertext())
                k = body_t.find(nt)
                if k >= 0:
                    body_t = body_t[k + len(nt):]
                    shift = k + len(nt)
                    for r in refs: r["start"] -= shift; r["end"] -= shift
            stripped = body_t.strip()
            # Normattiva sometimes keeps sub-commi such as "1.1." or "15-bis.2." inside the
            # text of the parent paragraph: split them out as commi of their own.
            base = re.match(r"\d+", cnum).group() if re.match(r"\d+", cnum) else None
            subs = []
            if base:
                pat = r"(?:(?<=[\.;:\)])|(?<=\n))\s*(?:\(\(\s*)?(" + base + r"(?:-[a-z]+)?(?:\.\d+)?)\.\s*(?=\(\(|[A-Z«\"'])"
                subs = [m for m in re.finditer(pat, body_t) if m.group(1) != cnum]
            # Normattiva sometimes keeps sub-commi such as "6-bis." or "1.1." inside the text of the
            # parent paragraph: split them out as commi of their own.
            cuts = [(0, cnum, None)] + [(m.start(1), m.group(1), m.end()) for m in subs]
            for i, (s0, n_, bodystart) in enumerate(cuts):
                end = cuts[i + 1][0] if i + 1 < len(cuts) else len(body_t)
                st = 0 if bodystart is None else bodystart
                seg = body_t[st:end]
                srefs = [dict(r, start=r["start"] - st, end=r["end"] - st) for r in refs if st <= r["start"] < end]
                commi.append({"num": n_, "abrogated": bool(ABROG.match(seg.strip())), "text": seg, "refs": srefs})
        joined = " ".join(alltext)
        abrogated = (bool(ABROG_ART_ANY.search(joined)) and not any(not c["abrogated"] for c in commi)) or \
                    (bool(commi) and all(c["abrogated"] for c in commi) and bool(ABROG_ART_ANY.search(joined)))
        if not commi and ABROG_ART_ANY.search(joined):
            abrogated = True
        if not commi and not abrogated:
            # article without numbered commi: keep whole text as a single unnumbered comma
            t, refs = text_with_refs(art)
            cut = re.search(r"-{5,}|\bAGGIORNAMENTO\s*\(", t)  # drop Normattiva editorial notes
            if cut:
                t = t[:cut.start()]
                refs = [r for r in refs if r["end"] <= cut.start()]
            commi.extend(infer_commi(t, refs, h))
            inferred = True
        note = ""
        if abrogated:
            m = re.search(r"\(\(\s*ARTICOLO\s+(?:ABROGATO|SOPPRESSO)[^)]*\)\)", joined, re.I)
            note = " ".join(m.group(0).split()) if m else ""
        arts.append({"num": num, "heading": heading, "abrogated": abrogated, "note": note, "inferred": inferred, "commi": commi})
    return arts


ART_HEAD = re.compile(r"^(?:[^\n]*\n){0,8}?\s*Art\.\s*([0-9]+(?:\s?-\s?[a-z]+\b|\s(?:bis|ter|quater|quinquies|sexies|septies|octies|novies|decies)\b)?(?:\.[0-9]+)?)\s*\.?", re.I)
COMMA_START = re.compile(r"(?:(?<=\n)|(?<=\. )|(?<=\.\) )|(?<=: )|(?<=; )|(?<=^ ))\s*([0-9]+(?:-[a-z]+)?)\.\s+(?=[A-Z\(«\"'ÈÀ])")


GAPS = []


def extract_annex(root):
    """Testi unici 2024-2025: each article is a <doc> annex with plain text."""
    arts = []
    for doc in root.iter(A + "doc"):
        mb = doc.find(".//a:mainBody", NS)
        if mb is None:
            continue
        txt, refs = text_with_refs(mb)
        m = ART_HEAD.match(txt)
        if not m:
            continue
        num = re.sub(r"\s?-?\s?([a-z]+)", r"-\1", m.group(1).lower(), count=1) if re.search(r"[a-z]", m.group(1), re.I) else m.group(1)
        rest_start = m.end()
        # first comma "1." marks the end of heading + source note
        first = re.search(r"(?:^|\n|\s|(?<=\)))1\.?\s*(?=\(\(|[A-ZÀ-Ý«\"'])", txt[rest_start:])
        header = txt[rest_start: rest_start + (first.start() if first else 0)]
        heading = " ".join(re.sub(r"\(.*?\)\s*$", "", header.strip(), flags=re.S).split())
        src = re.search(r"\((.*)\)\s*$", header.strip(), flags=re.S)
        fonti = " ".join(src.group(1).split()) if src else ""
        abrog = bool(ABROG_ART_ANY.search(txt)) and not first
        commi = []
        if first:
            pos = rest_start + first.start()
            # sequential segmentation on expected numbers
            seg = []
            for mm in re.finditer(r"(?:(?<=\s)|(?<=\(\()|(?<=\))|^)([0-9]+(?:-[a-z]+)?(?:\.[0-9]+)?)(?:\.\s*|(?<=\b1)\s+)(?=\(\(|[A-ZÀ-Ý«\"']|[a-z])", txt[pos:]):
                seg.append((pos + mm.start(1), pos + mm.end(), mm.group(1).lower()))
            # keep only plausible comma starts: number sequence non-decreasing in base number
            kept, last = [], 0
            for s0, e0, n in seg:
                base = int(re.match(r"\d+", n).group())
                sub = "-" in n or "." in n
                lower = txt[e0:e0 + 1].islower()
                if lower and not (base == last + 1 and not sub):
                    continue
                if (base in (last + 1, last + 2) and not sub) or (base == last and sub) or (not kept and base == 1):
                    before = txt[max(0, s0 - 4):s0]
                    if kept and not re.search(r"[\.\):;]\s*(?:\(\()?\s*$|\n\s*$", before):
                        continue
                    if kept and base == last + 2:
                        GAPS.append((num, last + 1))
                    kept.append((s0, e0, n)); last = base
            for i, (s0, e0, n) in enumerate(kept):
                end = kept[i + 1][0] if i + 1 < len(kept) else len(txt)
                t = txt[e0:end]
                crefs = [dict(r, start=r["start"] - e0, end=r["end"] - e0) for r in refs if e0 <= r["start"] < end]
                commi.append({"num": n, "abrogated": bool(ABROG.match(t.strip())), "text": t, "refs": crefs})
        if not commi and not abrog and any(a["num"] == num for a in arts):
            continue  # annex tables after the articles (e.g. "Allegato 1")
        arts.append({"num": num, "heading": heading, "fonti": fonti, "abrogated": abrog or (bool(commi) and all(c["abrogated"] for c in commi)), "commi": commi})
    return arts


def main():
    src, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    for f in sorted(src.glob("*.xml")):
        root = ET.parse(f).getroot()
        urn = ""
        for al in root.iter(A + "FRBRalias"):
            if al.get("name") == "urn:nir":
                urn = al.get("value"); break
        arts = extract_body(root)
        annex = False
        if root.find(".//a:attachments", NS) is not None:
            ax = extract_annex(root)
            if len(ax) > len(arts):  # the testi unici publish the whole text as an annex
                arts, annex = ax, True
        (out / f"{f.stem}.json").write_text(json.dumps({"slug": f.stem, "urn": urn, "annex": annex, "articles": arts}, ensure_ascii=False, indent=1))
        nc = sum(len(a["commi"]) for a in arts)
        if GAPS: print("  numbering gaps (article, missing comma):", GAPS); GAPS.clear()
        print(f"{f.stem}: {len(arts)} articles ({sum(a['abrogated'] for a in arts)} abrogated), {nc} commi, annex={annex}")

if __name__ == "__main__":
    main()
