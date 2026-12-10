#!/usr/bin/env python3
"""Download the current consolidated text (Akoma Ntoso XML) of acts from Normattiva.

Usage: fetch_normattiva.py ACTS_FILE OUT_DIR [DATA_VIGENZA=YYYYMMDD]

ACTS_FILE lines: <slug> <urn>   e.g.  statuto_contribuente urn:nir:stato:legge:2000-07-27;212
"""
import http.cookiejar, re, sys, time, urllib.request, datetime, pathlib, html

BASE = "https://www.normattiva.it"

def opener():
    cj = http.cookiejar.CookieJar()
    o = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(cj))
    o.addheaders = [("User-Agent", "leanleggi-fetch/0.1")]
    return o

def fetch(slug, urn, outdir, vig):
    o = opener()
    page = o.open(f"{BASE}/uri-res/N2Ls?{urn}", timeout=120).read().decode("utf-8", "replace")
    m = re.search(r"caricaAKN\?dataGU=(\d{8})&(?:amp;)?codiceRedaz=([0-9A-Z]+)", page)
    if not m:
        raise RuntimeError(f"{slug}: no AKN link found for {urn}")
    dataGU, codice = m.groups()
    title = re.search(r"<title>([^<]*)</title>", page)
    xml = o.open(f"{BASE}/do/atto/caricaAKN?dataGU={dataGU}&codiceRedaz={codice}&dataVigenza={vig}", timeout=300).read()
    if not xml.lstrip().startswith(b"<?xml"):
        raise RuntimeError(f"{slug}: AKN download did not return XML")
    (outdir / f"{slug}.xml").write_bytes(xml)
    t = html.unescape(title.group(1).strip()) if title else "?"
    print(f"{slug}\t{urn}\t{codice}\t{dataGU}\t{len(xml)}\t{t}")

def main():
    acts = pathlib.Path(sys.argv[1]).read_text().split("\n")
    outdir = pathlib.Path(sys.argv[2]); outdir.mkdir(parents=True, exist_ok=True)
    vig = sys.argv[3] if len(sys.argv) > 3 else datetime.date.today().strftime("%Y%m%d")
    for line in acts:
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        slug, urn = line.split()
        try:
            fetch(slug, urn, outdir, vig)
        except Exception as e:
            print(f"{slug}\tERROR\t{e}", file=sys.stderr)
        time.sleep(1)

if __name__ == "__main__":
    main()
