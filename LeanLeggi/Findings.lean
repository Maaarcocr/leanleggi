import LeanLeggi.Corpus

/-!
# Confirmed findings

Each theorem states that a reference found in the official text does not
resolve in the model of the corpus, and is proved by `decide` (kernel
reduction, no axioms). The quoted text and the reading behind each one are in
`FINDINGS.md`.
-/

namespace LeanLeggi.Findings
open LeanLeggi Corpus

set_option maxRecDepth 100000

/-- E01: TU sanzioni (D.Lgs. 173/2024), art. 69-triciester, comma 1 → TU adempimenti e accertamento (D.Lgs. 141/2026), art. 149, comma 2-quinquies. -/
theorem e01_a :
    check corpus ⟨⟨"tu_sanzioni", "69-triciester", "1"⟩, "tu_adempimenti", "149", some "2-quinquies", .testualeEsterno⟩
      = some .commaInesistente := by decide

/-- E02: TU imposte sui redditi, art. 10: commi numbered 1, 2, 4, 5, 6 (no comma 3). -/
theorem e02_gap :
    (TuImposteRedditi.articolo? "10").map (·.commi.map (·.num)) =
      some ["1", "2", "4", "5", "6"] := by decide

/-- E03: TU versamenti e riscossione (D.Lgs. 33/2025), art. 65, comma 5 → TU versamenti e riscossione (D.Lgs. 33/2025), art. 65, comma 4. -/
theorem e03_a :
    check corpus ⟨⟨"tu_versamenti", "65", "5"⟩, "tu_versamenti", "65", some "4", .stessoArticolo⟩
      = some .commaAbrogato := by decide

/-- E04: TU giustizia tributaria (D.Lgs. 175/2024), art. 102, comma 1 → TU sanzioni (D.Lgs. 173/2024), art. 69-trices. -/
theorem e04_a :
    check corpus ⟨⟨"tu_giustizia_trib", "102", "1"⟩, "tu_sanzioni", "69-trices", none, .testualeEsterno⟩
      = some .articoloInesistente := by decide

/-- E05: TUIR (DPR 917/1986), art. 7, comma 3 → TUIR (DPR 917/1986), art. 16, comma 3. -/
theorem e05_a :
    check corpus ⟨⟨"tuir", "7", "3"⟩, "tuir", "16", some "3", .testuale⟩
      = some .commaInesistente := by decide

/-- E06: TUIR (DPR 917/1986), art. 30, comma 4 → TUIR (DPR 917/1986), art. 26, comma 5. -/
theorem e06_a :
    check corpus ⟨⟨"tuir", "30", "4"⟩, "tuir", "26", some "5", .testuale⟩
      = some .commaInesistente := by decide

/-- E06: TUIR (DPR 917/1986), art. 34, comma 4 → TUIR (DPR 917/1986), art. 25, comma 4-bis. -/
theorem e06_b :
    check corpus ⟨⟨"tuir", "34", "4"⟩, "tuir", "25", some "4-bis", .testuale⟩
      = some .commaInesistente := by decide

/-- E06: TUIR (DPR 917/1986), art. 164, comma 3 → TUIR (DPR 917/1986), art. 67, comma 7. -/
theorem e06_c :
    check corpus ⟨⟨"tuir", "164", "3"⟩, "tuir", "67", some "7", .testuale⟩
      = some .commaInesistente := by decide

/-- E06: TUIR (DPR 917/1986), art. 190, comma 2 → TUIR (DPR 917/1986), art. 40, comma 2. -/
theorem e06_d :
    check corpus ⟨⟨"tuir", "190", "2"⟩, "tuir", "40", some "2", .testuale⟩
      = some .commaInesistente := by decide

/-- E06: TUIR (DPR 917/1986), art. 190, comma 2 → TUIR (DPR 917/1986), art. 129, comma 2. -/
theorem e06_e :
    check corpus ⟨⟨"tuir", "190", "2"⟩, "tuir", "129", some "2", .testuale⟩
      = some .commaInesistente := by decide

/-- E07: TUIR (DPR 917/1986), art. 24-bis, comma 1 → TUIR (DPR 917/1986), art. 68, comma 3. -/
theorem e07_a :
    check corpus ⟨⟨"tuir", "24-bis", "1"⟩, "tuir", "68", some "3", .testuale⟩
      = some .commaAbrogato := by decide

/-- E07: TUIR (DPR 917/1986), art. 176, comma 3 → TUIR (DPR 917/1986), art. 68, comma 3. -/
theorem e07_b :
    check corpus ⟨⟨"tuir", "176", "3"⟩, "tuir", "68", some "3", .testuale⟩
      = some .commaAbrogato := by decide

/-- E07: TUIR (DPR 917/1986), art. 177, comma 1 → TUIR (DPR 917/1986), art. 68, comma 3. -/
theorem e07_c :
    check corpus ⟨⟨"tuir", "177", "1"⟩, "tuir", "68", some "3", .testuale⟩
      = some .commaAbrogato := by decide

/-- E07: TUIR (DPR 917/1986), art. 179, comma 4 → TUIR (DPR 917/1986), art. 68, comma 3. -/
theorem e07_d :
    check corpus ⟨⟨"tuir", "179", "4"⟩, "tuir", "68", some "3", .testuale⟩
      = some .commaAbrogato := by decide

/-- E08: TUIR (DPR 917/1986), art. 15, comma 1 → TUIR (DPR 917/1986), art. 168-bis. -/
theorem e08_a :
    check corpus ⟨⟨"tuir", "15", "1"⟩, "tuir", "168-bis", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E08: TUIR (DPR 917/1986), art. 132, comma 4 → TUIR (DPR 917/1986), art. 168-bis. -/
theorem e08_b :
    check corpus ⟨⟨"tuir", "132", "4"⟩, "tuir", "168-bis", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E08: DPR 600/1973, art. 27, comma 3 → TUIR (DPR 917/1986), art. 168-bis. -/
theorem e08_c :
    check corpus ⟨⟨"accertamento", "27", "3"⟩, "tuir", "168-bis", none, .testualeEsterno⟩
      = some .articoloAbrogato := by decide

/-- E09: TUIR (DPR 917/1986), art. 100, comma 2 → TUIR (DPR 917/1986), art. 154, comma 4. -/
theorem e09_a :
    check corpus ⟨⟨"tuir", "100", "2"⟩, "tuir", "154", some "4", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E10: TUIR (DPR 917/1986), art. 109, comma 3-quater → DPR 600/1973, art. 37-bis. -/
theorem e10_a :
    check corpus ⟨⟨"tuir", "109", "3-quater"⟩, "accertamento", "37-bis", none, .marcato⟩
      = some .articoloAbrogato := by decide

/-- E10: D.Lgs. 546/1992, art. 30, comma 2 → DPR 600/1973, art. 37-bis. -/
theorem e10_b :
    check corpus ⟨⟨"contenzioso_546", "30", "2"⟩, "accertamento", "37-bis", none, .testualeEsterno⟩
      = some .articoloAbrogato := by decide

/-- E11: TUIR (DPR 917/1986), art. 121, comma 1 → TUIR (DPR 917/1986), art. 123. -/
theorem e11_a :
    check corpus ⟨⟨"tuir", "121", "1"⟩, "tuir", "123", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E11: TUIR (DPR 917/1986), art. 124, comma 1 → TUIR (DPR 917/1986), art. 123. -/
theorem e11_b :
    check corpus ⟨⟨"tuir", "124", "1"⟩, "tuir", "123", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E11: TUIR (DPR 917/1986), art. 124, comma 1 → TUIR (DPR 917/1986), art. 97, comma 2. -/
theorem e11_c :
    check corpus ⟨⟨"tuir", "124", "1"⟩, "tuir", "97", some "2", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E11: TUIR (DPR 917/1986), art. 138, comma 1 → TUIR (DPR 917/1986), art. 97, comma 2. -/
theorem e11_d :
    check corpus ⟨⟨"tuir", "138", "1"⟩, "tuir", "97", some "2", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E11: TUIR (DPR 917/1986), art. 134, comma 1 → TUIR (DPR 917/1986), art. 98. -/
theorem e11_e :
    check corpus ⟨⟨"tuir", "134", "1"⟩, "tuir", "98", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E11: TUIR (DPR 917/1986), art. 43, comma 2 → TUIR (DPR 917/1986), art. 62, comma 1-bis. -/
theorem e11_f :
    check corpus ⟨⟨"tuir", "43", "2"⟩, "tuir", "62", some "1-bis", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E11: DPR 600/1973, art. 26-quater, comma 3 → TUIR (DPR 917/1986), art. 98. -/
theorem e11_g :
    check corpus ⟨⟨"accertamento", "26-quater", "3"⟩, "tuir", "98", none, .testualeEsterno⟩
      = some .articoloAbrogato := by decide

/-- E11: DPR 600/1973, art. 27, comma 3-bis → TUIR (DPR 917/1986), art. 98. -/
theorem e11_h :
    check corpus ⟨⟨"accertamento", "27", "3-bis"⟩, "tuir", "98", none, .testualeEsterno⟩
      = some .articoloAbrogato := by decide

/-- E12: TUIR (DPR 917/1986), art. 13, comma 5 → TUIR (DPR 917/1986), art. 13, comma 2. -/
theorem e12_a :
    check corpus ⟨⟨"tuir", "13", "5"⟩, "tuir", "13", some "2", .stessoArticolo⟩
      = some .commaAbrogato := by decide

/-- E12: TUIR (DPR 917/1986), art. 13, comma 5-bis → TUIR (DPR 917/1986), art. 13, comma 2. -/
theorem e12_b :
    check corpus ⟨⟨"tuir", "13", "5-bis"⟩, "tuir", "13", some "2", .stessoArticolo⟩
      = some .commaAbrogato := by decide

/-- E12: TUIR (DPR 917/1986), art. 21, comma 4 → TUIR (DPR 917/1986), art. 13, comma 2. -/
theorem e12_c :
    check corpus ⟨⟨"tuir", "21", "4"⟩, "tuir", "13", some "2", .testuale⟩
      = some .commaAbrogato := by decide

/-- E12: TUIR (DPR 917/1986), art. 114, comma 2 → TUIR (DPR 917/1986), art. 106, comma 5. -/
theorem e12_d :
    check corpus ⟨⟨"tuir", "114", "2"⟩, "tuir", "106", some "5", .testuale⟩
      = some .commaAbrogato := by decide

/-- E13: D.Lgs. 471/1997, art. 8, comma 3-quater → TUIR (DPR 917/1986), art. 167, comma 8-quater. -/
theorem e13_a :
    check corpus ⟨⟨"sanzioni_471", "8", "3-quater"⟩, "tuir", "167", some "8-quater", .testualeEsterno⟩
      = some .commaInesistente := by decide

/-- E13: DPR 602/1973, art. 25, comma 1 → TUIR (DPR 917/1986), art. 20. -/
theorem e13_b :
    check corpus ⟨⟨"riscossione", "25", "1"⟩, "tuir", "20", none, .testualeEsterno⟩
      = some .articoloAbrogato := by decide

/-- E13: DPR 600/1973, art. 61, comma 3 → TUIR (DPR 917/1986), art. 75, comma 4. -/
theorem e13_c :
    check corpus ⟨⟨"accertamento", "61", "3"⟩, "tuir", "75", some "4", .testualeEsterno⟩
      = some .commaInesistente := by decide

/-- E14: DPR 600/1973, art. 1, comma 4 → DPR 600/1973, art. 8, comma 1. -/
theorem e14_a :
    check corpus ⟨⟨"accertamento", "1", "4"⟩, "accertamento", "8", some "1", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 1, comma 4 → DPR 600/1973, art. 7-bis. -/
theorem e14_b :
    check corpus ⟨⟨"accertamento", "1", "4"⟩, "accertamento", "7-bis", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 1, comma 4 → DPR 600/1973, art. 12. -/
theorem e14_c :
    check corpus ⟨⟨"accertamento", "1", "4"⟩, "accertamento", "12", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 2, comma 1 → DPR 600/1973, art. 8, comma 1. -/
theorem e14_d :
    check corpus ⟨⟨"accertamento", "2", "1"⟩, "accertamento", "8", some "1", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 3, comma 3 → DPR 600/1973, art. 8. -/
theorem e14_e :
    check corpus ⟨⟨"accertamento", "3", "3"⟩, "accertamento", "8", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 4, comma 1 → DPR 600/1973, art. 8, comma 1. -/
theorem e14_f :
    check corpus ⟨⟨"accertamento", "4", "1"⟩, "accertamento", "8", some "1", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 5, comma 4 → DPR 600/1973, art. 8. -/
theorem e14_g :
    check corpus ⟨⟨"accertamento", "5", "4"⟩, "accertamento", "8", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 6, comma 5 → DPR 600/1973, art. 8. -/
theorem e14_h :
    check corpus ⟨⟨"accertamento", "6", "5"⟩, "accertamento", "8", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 12-bis, comma 1 → DPR 600/1973, art. 12, comma 11. -/
theorem e14_i :
    check corpus ⟨⟨"accertamento", "12-bis", "1"⟩, "accertamento", "12", some "11", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 39, comma 1 → DPR 600/1973, art. 7. -/
theorem e14_j :
    check corpus ⟨⟨"accertamento", "39", "1"⟩, "accertamento", "7", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E14: DPR 600/1973, art. 65, comma 3 → DPR 600/1973, art. 12, comma 2. -/
theorem e14_k :
    check corpus ⟨⟨"accertamento", "65", "3"⟩, "accertamento", "12", some "2", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E15: DPR 600/1973, art. 14, comma 3 → DPR 600/1973, art. 17. -/
theorem e15_a :
    check corpus ⟨⟨"accertamento", "14", "3"⟩, "accertamento", "17", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E15: DPR 600/1973, art. 20, comma 1 → DPR 600/1973, art. 17. -/
theorem e15_b :
    check corpus ⟨⟨"accertamento", "20", "1"⟩, "accertamento", "17", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E15: DPR 600/1973, art. 32, comma 3 → DPR 600/1973, art. 34. -/
theorem e15_c :
    check corpus ⟨⟨"accertamento", "32", "3"⟩, "accertamento", "34", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E15: DPR 600/1973, art. 68, comma 1 → DPR 600/1973, art. 45. -/
theorem e15_d :
    check corpus ⟨⟨"accertamento", "68", "1"⟩, "accertamento", "45", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E15: DPR 600/1973, art. 71, comma 3 → DPR 600/1973, art. 46. -/
theorem e15_e :
    check corpus ⟨⟨"accertamento", "71", "3"⟩, "accertamento", "46", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E15: DPR 600/1973, art. 71, comma 6 → DPR 600/1973, art. 9, comma 4. -/
theorem e15_f :
    check corpus ⟨⟨"accertamento", "71", "6"⟩, "accertamento", "9", some "4", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E15: DPR 600/1973, art. 73, comma 3 → DPR 600/1973, art. 54, comma 3. -/
theorem e15_g :
    check corpus ⟨⟨"accertamento", "73", "3"⟩, "accertamento", "54", some "3", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E15: DPR 600/1973, art. 68, comma 2 → DPR 602/1973, art. 12, comma 6. -/
theorem e15_h :
    check corpus ⟨⟨"accertamento", "68", "2"⟩, "riscossione", "12", some "6", .marcato⟩
      = some .commaInesistente := by decide

/-- E16: DPR 600/1973, art. 27-ter, comma 1 → DPR 600/1973, art. 4428. -/
theorem e16_a :
    check corpus ⟨⟨"accertamento", "27-ter", "1"⟩, "accertamento", "4428", none, .testuale⟩
      = some .articoloInesistente := by decide

/-- E17: D.Lgs. 546/1992, art. 6, comma 2 → D.Lgs. 546/1992, art. 13, comma 3. -/
theorem e17_a :
    check corpus ⟨⟨"contenzioso_546", "6", "2"⟩, "contenzioso_546", "13", some "3", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 30, comma 2 → DPR 633/1972 (IVA), art. 28. -/
theorem e18_a :
    check corpus ⟨⟨"iva", "30", "2"⟩, "iva", "28", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 36, comma 6 → DPR 633/1972 (IVA), art. 28, comma 1. -/
theorem e18_b :
    check corpus ⟨⟨"iva", "36", "6"⟩, "iva", "28", some "1", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 36, comma 6 → DPR 633/1972 (IVA), art. 33. -/
theorem e18_c :
    check corpus ⟨⟨"iva", "36", "6"⟩, "iva", "33", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 38, comma 1 → DPR 633/1972 (IVA), art. 33. -/
theorem e18_d :
    check corpus ⟨⟨"iva", "38", "1"⟩, "iva", "33", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 54, comma 2 → DPR 633/1972 (IVA), art. 33. -/
theorem e18_e :
    check corpus ⟨⟨"iva", "54", "2"⟩, "iva", "33", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 54, comma 2 → DPR 633/1972 (IVA), art. 51-bis. -/
theorem e18_f :
    check corpus ⟨⟨"iva", "54", "2"⟩, "iva", "51-bis", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 54-bis, comma 2 → DPR 633/1972 (IVA), art. 33, comma 1. -/
theorem e18_g :
    check corpus ⟨⟨"iva", "54-bis", "2"⟩, "iva", "33", some "1", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 55, comma 1 → DPR 633/1972 (IVA), art. 33. -/
theorem e18_h :
    check corpus ⟨⟨"iva", "55", "1"⟩, "iva", "33", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 55, comma 2 → DPR 633/1972 (IVA), art. 28. -/
theorem e18_i :
    check corpus ⟨⟨"iva", "55", "2"⟩, "iva", "28", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 55, comma 3 → DPR 633/1972 (IVA), art. 33. -/
theorem e18_j :
    check corpus ⟨⟨"iva", "55", "3"⟩, "iva", "33", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 60, comma 6 → DPR 633/1972 (IVA), art. 44. -/
theorem e18_k :
    check corpus ⟨⟨"iva", "60", "6"⟩, "iva", "44", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 64, comma 1 → DPR 633/1972 (IVA), art. 46, comma 5. -/
theorem e18_l :
    check corpus ⟨⟨"iva", "64", "1"⟩, "iva", "46", some "5", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 70, comma 2 → DPR 633/1972 (IVA), art. 46, comma 3. -/
theorem e18_m :
    check corpus ⟨⟨"iva", "70", "2"⟩, "iva", "46", some "3", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 74, comma 4 → DPR 633/1972 (IVA), art. 33. -/
theorem e18_n :
    check corpus ⟨⟨"iva", "74", "4"⟩, "iva", "33", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 74-bis, comma 2 → DPR 633/1972 (IVA), art. 33. -/
theorem e18_o :
    check corpus ⟨⟨"iva", "74-bis", "2"⟩, "iva", "33", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 77, comma 1 → DPR 633/1972 (IVA), art. 28. -/
theorem e18_p :
    check corpus ⟨⟨"iva", "77", "1"⟩, "iva", "28", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 81, comma 1 → DPR 633/1972 (IVA), art. 43, comma 5. -/
theorem e18_q :
    check corpus ⟨⟨"iva", "81", "1"⟩, "iva", "43", some "5", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 81, comma 2 → DPR 633/1972 (IVA), art. 31. -/
theorem e18_r :
    check corpus ⟨⟨"iva", "81", "2"⟩, "iva", "31", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 81, comma 2 → DPR 633/1972 (IVA), art. 33, comma 2. -/
theorem e18_s :
    check corpus ⟨⟨"iva", "81", "2"⟩, "iva", "33", some "2", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 86, comma 1 → DPR 633/1972 (IVA), art. 50, comma 4. -/
theorem e18_t :
    check corpus ⟨⟨"iva", "86", "1"⟩, "iva", "50", some "4", .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 88, comma 1 → DPR 633/1972 (IVA), art. 28. -/
theorem e18_u :
    check corpus ⟨⟨"iva", "88", "1"⟩, "iva", "28", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E18: DPR 633/1972 (IVA), art. 88, comma 1 → DPR 633/1972 (IVA), art. 31. -/
theorem e18_v :
    check corpus ⟨⟨"iva", "88", "1"⟩, "iva", "31", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E19: DPR 602/1973, art. 5-bis, comma 4 → DPR 602/1973, art. 93. -/
theorem e19_a :
    check corpus ⟨⟨"riscossione", "5-bis", "4"⟩, "riscossione", "93", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E19: DPR 602/1973, art. 100, comma 5 → DPR 602/1973, art. 18. -/
theorem e19_b :
    check corpus ⟨⟨"riscossione", "100", "5"⟩, "riscossione", "18", none, .testuale⟩
      = some .articoloAbrogato := by decide

/-- E19: DPR 602/1973, art. 103, comma 1 → DPR 602/1973, art. 23. -/
theorem e19_c :
    check corpus ⟨⟨"riscossione", "103", "1"⟩, "riscossione", "23", none, .testuale⟩
      = some .articoloAbrogato := by decide

end LeanLeggi.Findings
