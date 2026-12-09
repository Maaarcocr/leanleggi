#!/usr/bin/env python3
"""Map articles of the old acts to the articles of the 2024-2026 testi unici
that restate them, using the source note printed under each TU article
heading, e.g. "(articolo 7 decreto del Presidente della Repubblica 22 dicembre
1986, n. 917; ...)". Writes data/source_map.json: {"tuir:7": ["tu_imposte_redditi:7", ...]}."""
import json, re, sys, pathlib
from collections import defaultdict

ROOT = pathlib.Path(sys.argv[1])
OLD = {("917", "1986"): "tuir", ("633", "1972"): "iva", ("600", "1973"): "accertamento", ("602", "1973"): "riscossione",
       ("471", "1997"): "sanzioni_471", ("472", "1997"): "sanzioni_472", ("546", "1992"): "contenzioso_546",
       ("212", "2000"): "statuto_contribuente"}
LAT = r"(?:-?\s?(?:bis|ter|quater|quinquies|sexies|septies|octies|novies|decies)\b)?"
m = defaultdict(list)
for f in sorted((ROOT / "data/model").glob("tu_*.json")):
    d = json.loads(f.read_text())
    for a in d["articles"]:
        for part in re.split(r";", a.get("fonti", "")):
            arts = re.findall(rf"articol[oi]\s+((?:\d+{LAT}(?:\s*,\s*|\s+e\s+)?)+)", part)
            act = re.search(r"(\d{4}),?\s*n\.\s*(\d+)|n\.\s*(\d+)\s+del\s+(\d{4})", part)
            if not arts or not act: continue
            year, num = (act.group(1), act.group(2)) if act.group(1) else (act.group(4), act.group(3))
            old = OLD.get((num, year))
            if not old: continue
            for grp in arts:
                for n in re.findall(rf"\d+{LAT}", grp):
                    n = re.sub(r"\s?-?\s?([a-z]+)", r"-\1", n.strip())
                    m[f"{old}:{n}"].append(f"{d['slug']}:{a['num']}")
(ROOT / "data/source_map.json").write_text(json.dumps(m, ensure_ascii=False, indent=1, sort_keys=True))
print(len(m), "old articles mapped")
