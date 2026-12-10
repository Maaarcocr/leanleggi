import LeanLeggi.Codice.Dpr322.Art05
/-!
# D.P.R. 322/1998, artt. 8–9: annual VAT return; final and transitional
provisions

Art. 8 c. 6-quinquies («Resta ferma in ogni caso per il contribuente la
possibilita' di far valere … errori … di una minore eccedenza detraibile») is
in force but sits in an unnumbered paragraph of the Normattiva text, so the
comma model (`data/model/dpr_322_1998.json`) drops it; it is encoded below
(`erroreEccepibileIva`) without a coverage tag.

Art. 9 is printed by Normattiva together with the notes of the Gazzetta
Ufficiale, and the comma model splits the whole into 131 fake commi: JSON
commi 1–11 are the real commi 1–10 (real c. 2 is split over JSON 2 and 3),
JSON 12–131 are the quoted texts of the notes. Tags below use the JSON
numbering; docstrings give the real number.

@nonnormativo dpr_322_1998 9 1 expired transitional: filing channels for the year 1998 (real c. 1)
@nonnormativo dpr_322_1998 9 2 expired transitional: returns filed in 1999 only through banks or Poste (real c. 2, opening)
@nonnormativo dpr_322_1998 9 3 segmentation: continuation of real c. 2 (lettere a)–b)), expired 1999 rule
@nonnormativo dpr_322_1998 9 4 expired transitional: D.Lgs. 241/1997 artt. 1–3 and 8 c. 1 b)–c) apply to returns filed from 1 January 1998 (real c. 3)
@nonnormativo dpr_322_1998 9 5 repeal clause: D.Lgs. 241/1997 artt. 4–7, 8 c. 1 a), 11 c. 1 e), 12 c. 4 and D.Lgs. 313/1997 art. 4 c. 1 c) (real c. 4)
@nonnormativo dpr_322_1998 9 6 expired transitional: art. 6 (itself repealed by D.P.R. 435/2001) applies to returns filed from 1 January 1999 (real c. 5)
@nonnormativo dpr_322_1998 9 7 repeal clause: L. 413/1991 art. 78 cc. 11–12 from 1999 and L. 114/1977 art. 17 first comma (joint return) (real c. 6)
@nonnormativo dpr_322_1998 9 9 repeal clause and expired start date: DPR 600/1973 art. 7 repealed from 1 January 1999, from when art. 2 c. 5 (since repealed) and art. 4 apply (real c. 8)
@nonnormativo dpr_322_1998 9 10 repeal clause: DPR 600/1973 artt. 8, 9, 10, 12; DPR 633/1972 artt. 28, 37; L. 662/1996 art. 3 cc. 172 e), 178, 179; words of D.L. 512/1983 art. 5 c. 2 (real c. 9)
@nonnormativo dpr_322_1998 9 12 segmentation: quoted text of the notes to art. 9 — notes to art. 9 (heading of the quoted D.Lgs. 241/1997 artt. 1, 2, 3, 8)
@nonnormativo dpr_322_1998 9 13 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 1 (substituting DPR 600/1973 art. 3)
@nonnormativo dpr_322_1998 9 14 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 1 (substituting DPR 600/1973 art. 3)
@nonnormativo dpr_322_1998 9 15 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 1 (substituting DPR 600/1973 art. 3)
@nonnormativo dpr_322_1998 9 16 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 2 (substituting DPR 600/1973 art. 5)
@nonnormativo dpr_322_1998 9 17 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 2 (substituting DPR 600/1973 art. 5)
@nonnormativo dpr_322_1998 9 18 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 2 (substituting DPR 600/1973 art. 5)
@nonnormativo dpr_322_1998 9 19 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 2 (substituting DPR 600/1973 art. 5)
@nonnormativo dpr_322_1998 9 20 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 3 (substituting DPR 600/1973 art. 6)
@nonnormativo dpr_322_1998 9 21 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 3 (substituting DPR 600/1973 art. 6)
@nonnormativo dpr_322_1998 9 22 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 3 (substituting DPR 600/1973 art. 6)
@nonnormativo dpr_322_1998 9 23 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 3 (substituting DPR 600/1973 art. 6)
@nonnormativo dpr_322_1998 9 24 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 3 (substituting DPR 600/1973 art. 6)
@nonnormativo dpr_322_1998 9 25 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 3 (substituting DPR 600/1973 art. 6)
@nonnormativo dpr_322_1998 9 26 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 8 c. 1 (amending DPR 600/1973)
@nonnormativo dpr_322_1998 9 27 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 4 (substituting DPR 600/1973 art. 7), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 28 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 4 (substituting DPR 600/1973 art. 7), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 29 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 4 (substituting DPR 600/1973 art. 7), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 30 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 4 (substituting DPR 600/1973 art. 7), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 31 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 4 (substituting DPR 600/1973 art. 7), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 32 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 4 (substituting DPR 600/1973 art. 7), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 33 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 4 (substituting DPR 600/1973 art. 7), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 34 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 5 (substituting DPR 600/1973 art. 8), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 35 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 5 (substituting DPR 600/1973 art. 8), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 36 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 5 (substituting DPR 600/1973 art. 8), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 37 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 5 (substituting DPR 600/1973 art. 8), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 38 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 5 (substituting DPR 600/1973 art. 8), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 39 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 5 (substituting DPR 600/1973 art. 8), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 40 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 6 (substituting DPR 600/1973 art. 9), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 41 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 6 (substituting DPR 600/1973 art. 9), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 42 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 6 (substituting DPR 600/1973 art. 9), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 43 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 6 (substituting DPR 600/1973 art. 9), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 44 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 6 (substituting DPR 600/1973 art. 9), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 45 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 6 (substituting DPR 600/1973 art. 9), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 46 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 6 (substituting DPR 600/1973 art. 9), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 47 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 48 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 49 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 50 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 51 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 52 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 53 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 54 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 55 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 56 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 57 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 58 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 59 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 60 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 7 (substituting DPR 600/1973 art. 12), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 61 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 8 c. 1 a), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 62 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 11 c. 1 e) (DPR 633/1972 art. 28), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 63 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 11 c. 1 e) (DPR 633/1972 art. 28), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 64 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 11 c. 1 e) (DPR 633/1972 art. 28), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 65 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 11 c. 1 e) (DPR 633/1972 art. 28), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 66 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 12 c. 4, repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 67 segmentation: quoted text of the notes to art. 9 — D.Lgs. 241/1997 art. 12 c. 4, repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 68 segmentation: quoted text of the notes to art. 9 — notes to art. 9 (heading of the quoted D.Lgs. 313/1997 art. 4 c. 1 c))
@nonnormativo dpr_322_1998 9 69 segmentation: quoted text of the notes to art. 9 — D.Lgs. 313/1997 art. 4 c. 1 c) (DPR 633/1972 art. 28), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 70 segmentation: quoted text of the notes to art. 9 — D.Lgs. 313/1997 art. 4 c. 1 c) (DPR 633/1972 art. 28), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 71 segmentation: quoted text of the notes to art. 9 — D.Lgs. 313/1997 art. 4 c. 1 c) (DPR 633/1972 art. 28), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 72 segmentation: quoted text of the notes to art. 9 — D.Lgs. 313/1997 art. 4 c. 1 c) (DPR 633/1972 art. 28), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 73 segmentation: quoted text of the notes to art. 9 — D.Lgs. 313/1997 art. 4 c. 1 c) (DPR 633/1972 art. 28), repealed by art. 9 c. 4
@nonnormativo dpr_322_1998 9 74 segmentation: quoted text of the notes to art. 9 — L. 114/1977 art. 17 (joint return of spouses), first comma repealed by art. 9 c. 6
@nonnormativo dpr_322_1998 9 75 segmentation: quoted text of the notes to art. 9 — L. 114/1977 art. 17 (joint return of spouses), first comma repealed by art. 9 c. 6
@nonnormativo dpr_322_1998 9 76 segmentation: quoted text of the notes to art. 9 — L. 114/1977 art. 17 (joint return of spouses), first comma repealed by art. 9 c. 6
@nonnormativo dpr_322_1998 9 77 segmentation: quoted text of the notes to art. 9 — L. 114/1977 art. 17 (joint return of spouses), first comma repealed by art. 9 c. 6
@nonnormativo dpr_322_1998 9 78 segmentation: quoted text of the notes to art. 9 — L. 114/1977 art. 17 (joint return of spouses), first comma repealed by art. 9 c. 6
@nonnormativo dpr_322_1998 9 79 segmentation: quoted text of the notes to art. 9 — L. 114/1977 art. 17 (joint return of spouses), first comma repealed by art. 9 c. 6
@nonnormativo dpr_322_1998 9 80 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 7, repealed by art. 9 c. 8
@nonnormativo dpr_322_1998 9 81 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 7, repealed by art. 9 c. 8
@nonnormativo dpr_322_1998 9 82 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 7, repealed by art. 9 c. 8
@nonnormativo dpr_322_1998 9 83 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 7, repealed by art. 9 c. 8
@nonnormativo dpr_322_1998 9 84 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 7, repealed by art. 9 c. 8
@nonnormativo dpr_322_1998 9 85 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 7, repealed by art. 9 c. 8
@nonnormativo dpr_322_1998 9 86 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 8, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 87 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 8, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 88 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 8, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 89 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 8, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 90 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 8, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 91 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 8, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 92 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 9, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 93 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 9, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 94 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 9, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 95 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 9, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 96 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 9, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 97 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 9, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 98 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 9, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 99 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 10, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 100 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 10, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 101 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 10, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 102 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 10, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 103 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 10, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 104 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 10, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 105 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 106 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 107 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 108 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 109 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 110 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 111 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 112 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 113 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 114 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 115 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 116 segmentation: quoted text of the notes to art. 9 — DPR 600/1973 art. 12, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 117 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 28, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 118 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 28, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 119 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 28, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 120 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 28, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 121 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 37, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 122 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 37, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 123 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 37, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 124 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 37, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 125 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 37, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 126 segmentation: quoted text of the notes to art. 9 — DPR 633/1972 art. 37, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 127 segmentation: quoted text of the notes to art. 9 — L. 662/1996 art. 3 c. 172, lettera e) repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 128 segmentation: quoted text of the notes to art. 9 — L. 662/1996 art. 3 c. 172, lettera e) repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 129 segmentation: quoted text of the notes to art. 9 — L. 662/1996 art. 3 c. 178, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 130 segmentation: quoted text of the notes to art. 9 — L. 662/1996 art. 3 c. 179, repealed by art. 9 c. 9
@nonnormativo dpr_322_1998 9 131 segmentation: quoted text of the notes to art. 9 — D.L. 512/1983 art. 5 c. 2, amended by art. 9 c. 9
-/
namespace LeanLeggi.Codice.Dpr322
open LeanLeggi.Codice

/-! ## Art. 8 — Dichiarazione annuale IVA -/

/-- @fonte dpr_322_1998 8 1
The taxpayer files telematically the return for the VAT of the previous
calendar year: «per l'imposta sul valore aggiunto dovuta per il 2016, nel mese
di febbraio, e per l'imposta sul valore aggiunto dovuta a decorrere dal 2017,
tra il 1° febbraio e il 30 aprile». Window for the VAT of `annoImposta`. -/
def finestraIva (annoImposta : Nat) : Data × Data :=
  let y := annoImposta + 1
  if annoImposta == 2016 then (⟨y, 2, 1⟩, ⟨y, 2, giorniMese y 2⟩) else (⟨y, 2, 1⟩, ⟨y, 4, 30⟩)

/-- @fonte dpr_322_1998 8 1
The model is «approvato entro il 15 gennaio dell'anno in cui e' utilizzato». -/
def termineApprovazioneModelloIva (anno : Nat) : Data := ⟨anno, 1, 15⟩

/-- Facts for the VAT filing obligation. -/
structure FattiIva where
  /-- recorded in the previous year only operations exempt under art. 10 DPR
  633/1972 (now TU IVA art. 37) -/
  soloOperazioniEsenti : Bool := false
  /-- bound to the deduction adjustments of art. 19-bis2 DPR 633/1972 (now
  TU IVA art. 59) -/
  tenutoRettificheDetrazione : Bool := false
  /-- recorded intra-Community operations -/
  operazioniIntracomunitarie : Bool := false
  /-- exempt «ai sensi di specifiche disposizioni normative» (e.g. TU IVA
  artt. 133 c. 5, 136 c. 1) -/
  esoneratoNormaSpecifica : Bool := false
  deriving Repr

/-- @fonte dpr_322_1998 8 1
«La dichiarazione annuale e' presentata anche dai contribuenti che non hanno
effettuato operazioni imponibili. Sono esonerati … i contribuenti che
nell'anno solare precedente hanno registrato esclusivamente operazioni esenti
…, salvo che siano tenuti alle rettifiche delle detrazioni …, ovvero abbiano
registrato operazioni intracomunitarie, nonche' i contribuenti esonerati ai
sensi di specifiche disposizioni normative.» -/
def obbligoDichiarazioneIva (f : FattiIva) : Bool :=
  let esoneroEsenti := f.soloOperazioniEsenti && !f.tenutoRettificheDetrazione && !f.operazioniIntracomunitarie
  !(esoneroEsenti || f.esoneratoNormaSpecifica)

theorem iva_esempi : finestraIva 2026 = (⟨2027, 2, 1⟩, ⟨2027, 4, 30⟩) ∧ finestraIva 2016 = (⟨2017, 2, 1⟩, ⟨2017, 2, 28⟩) ∧
    obbligoDichiarazioneIva {} = true ∧ obbligoDichiarazioneIva { soloOperazioniEsenti := true } = false ∧
    obbligoDichiarazioneIva { soloOperazioniEsenti := true, operazioniIntracomunitarie := true } = true := by decide

/-- @fonte dpr_322_1998 8 2
The return states the data required by the model «esclusi quelli che
l'Agenzia delle entrate e' in grado di acquisire direttamente». -/
def datoDaIndicareIva (richiestoDalModello acquisibileDirettamente : Bool) : Bool :=
  richiestoDalModello && !acquisibileDirettamente

/-- @fonte dpr_322_1998 8 3
«Le detrazioni sono esercitate entro il termine stabilito dall'articolo 19,
comma 1, secondo periodo» DPR 633/1972 (now TU IVA art. 56 c. 1: the return
for the second year after the right arose). The term, as the last year whose
return may carry the deduction, is an input. -/
def detrazioneNeiTermini (ultimoAnnoDichiarazione : Nat → Nat) (annoNascitaDiritto annoDichiarazione : Nat) : Bool :=
  annoNascitaDiritto ≤ annoDichiarazione && annoDichiarazione ≤ ultimoAnnoDichiarazione annoNascitaDiritto

/-- @fonte dpr_322_1998 8 4
In bankruptcy or compulsory liquidation the return for the previous year,
«sempreche' i relativi termini di presentazione non siano ancora scaduti», is
filed by the curator or commissioner in the ordinary terms «ovvero entro
quattro mesi dalla nomina se quest'ultimo termine scade successivamente al
termine ordinario». `none`: the ordinary term had expired, the curator does
not file it. -/
def termineIvaAnnoPrecedenteProcedura (nomina : Data) : Option Data :=
  let ordinario := (finestraIva (nomina.anno - 1)).2
  if ordinario.ltB nomina then none
  else
    let quattroMesi := nomina.piuMesi 4
    some (if ordinario.ltB quattroMesi then quattroMesi else ordinario)

/-- @fonte dpr_322_1998 8 4
The return for the year in which the procedure is declared is filed in the
ordinary terms; for the operations of the part of the year before the
declaration a special return is filed, telematically, «entro quattro mesi
dalla nomina» for the proof of claim. Deadlines (year of the procedure,
special return). -/
def terminiIvaProcedura (nomina : Data) : Data × Data :=
  ((finestraIva nomina.anno).2, nomina.piuMesi 4)

theorem procedura_iva :
    termineIvaAnnoPrecedenteProcedura ⟨2027, 3, 10⟩ = some ⟨2027, 7, 10⟩ ∧
    termineIvaAnnoPrecedenteProcedura ⟨2027, 1, 10⟩ = some ⟨2027, 5, 10⟩ ∧
    termineIvaAnnoPrecedenteProcedura ⟨2027, 6, 1⟩ = none := by decide

/-- @fonte dpr_322_1998 8 6
Signature, filing and keeping of the VAT return follow art. 1 cc. 2, 3, 4,
«all'articolo 2, commi 7 e 9», and art. 3. Here art. 2 cc. 7 and 9 applied to
the VAT deadline: the Saturday roll-over and the ninety-day validity. -/
def esitoDichiarazioneIva (festivo : Data → Bool) (annoImposta : Nat) (presentazione : Option Data) :
    EsitoPresentazione :=
  esitoPresentazione (scadenzaProrogata festivo (finestraIva annoImposta).2) presentazione

/-- @fonte dpr_322_1998 8 6
Signature of the VAT return under art. 1 cc. 3–4 (natural persons; others). -/
def sottoscrizioneIvaValida (personaFisica haRappresentanteLegale : Bool) (f : Option Firmatario)
    (invito sottoscrizioneSuccessiva : Option Data) : Bool :=
  if personaFisica then sottoscrizionePersonaFisicaValida f invito sottoscrizioneSuccessiva
  else sottoscrizioneEnteValida haRappresentanteLegale f invito sottoscrizioneSuccessiva

/-- 30 April 2033 is a Saturday: the VAT return for 2032 is due Monday 2 May
2033; filed on 31 July 2033 it is still valid (ninety days). -/
theorem iva_sabato : esitoDichiarazioneIva (fun _ => false) 2032 (some ⟨2033, 7, 31⟩) = .tardivaValida := by decide

/-- @fonte dpr_322_1998 8 6-bis
VAT returns «possono essere integrate per correggere errori od omissioni» in
either direction, using the models of the period, «non oltre i termini
stabiliti dall'articolo 57» DPR 633/1972 (now TU adempimenti art. 293; the
deadline is an input). -/
def integrativaIvaAmmessa (presentazione termineAccertamento : Data) (modelloDelPeriodo : Bool) : Bool :=
  modelloDelPeriodo && entro presentazione termineAccertamento

/-- How a credit from a VAT supplementary return may be used. -/
inductive UsoCreditoIva
  /-- deducted in a periodic settlement or in the annual return -/
  | detrazione
  /-- offset under art. 17 D.Lgs. 241/1997 (now TU versamenti art. 3) -/
  | compensazione
  /-- refund, if the requirements of artt. 30 and 34 c. 9 DPR 633/1972 (now
  TU IVA art. 114 and the agricultural-regime rule) are met for the year -/
  | rimborso
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 8 6-ter
Supplementary return filed «entro il termine prescritto per la presentazione
della dichiarazione relativa al periodo d'imposta successivo»: the credit may
be deducted, offset or, with the refund requirements, refunded. -/
def usiCreditoIntegrativaTempestiva (requisitiRimborso : Bool) : List UsoCreditoIva :=
  [.detrazione, .compensazione] ++ (if requisitiRimborso then [.rimborso] else [])

/-- @fonte dpr_322_1998 8 6-quater
Filed later: refund (with the requirements) or offset «per eseguire il
versamento di debiti maturati a partire dal periodo d'imposta successivo a
quello in cui e' stata presentata la dichiarazione integrativa»; the credit
is stated in the return of the period of filing. Uses, and first period
whose debts may be offset. -/
def usiCreditoIntegrativaTardiva (requisitiRimborso : Bool) (periodoPresentazione : Nat) :
    List UsoCreditoIva × Nat :=
  ((if requisitiRimborso then [.rimborso] else []) ++ [.compensazione], periodoPresentazione + 1)

/-- Art. 8 c. 6-quinquies (in force, missing from the comma model): the
taxpayer may always raise, «anche in sede di accertamento o di giudizio»,
errors that increased the taxable amount or the tax, or reduced the
deductible excess. -/
def erroreEccepibileIva (incideSullObbligazione aSfavoreDelContribuente : Bool) : Bool :=
  incideSullObbligazione && aSfavoreDelContribuente

/-- @fonte dpr_322_1998 8 7
The suppliers of water, gas, electricity and the like and the operators of
votive lamps of art. 73 c. 1 e) DPR 633/1972 (now TU IVA art. 91 c. 1 e)) pay
VAT «secondo le modalita' e i termini indicati nel capo terzo del decreto
legislativo 9 luglio 1997, n. 241» (unified payment, now TU versamenti). -/
def versamentoUnificatoUtenze (soggettoArt73c1e : Bool) : Bool := soggettoArt73c1e

/-! ## Art. 9 — Disposizioni finali e transitorie -/

/-- @fonte dpr_322_1998 9 8
Real c. 7: «Qualora sia presentata dai coniugi dichiarazione separata essendo
stata presentata per l'anno precedente dichiarazione congiunta e,
conformemente alle risultanze di tale dichiarazione, sia stato omesso o
versato in misura inferiore l'acconto rispetto all'imposta dovuta da uno dei
coniugi, non si applicano le sanzioni e gli interessi previsti per l'omesso o
insufficiente versamento degli acconti.» Whether sanctions and interest on
the advance are excluded. -/
def esclusioneSanzioniAccontoConiugi (separataOra congiuntaAnnoPrecedente accontoInsufficiente
    conformeACongiunta : Bool) : Bool :=
  separataOra && congiuntaAnnoPrecedente && accontoInsufficiente && conformeACongiunta

/-- A provision cited by other acts. -/
structure Riferimento where
  atto : String
  articolo : String
  deriving DecidableEq, Repr

/-- The provisions repealed or replaced by the preceding commi of art. 9
(real cc. 4, 6, 8, 9). -/
def disposizioniSostituite : List Riferimento :=
  [⟨"dlgs_241_1997", "4"⟩, ⟨"dlgs_241_1997", "5"⟩, ⟨"dlgs_241_1997", "6"⟩, ⟨"dlgs_241_1997", "7"⟩,
   ⟨"dlgs_241_1997", "8"⟩, ⟨"dlgs_241_1997", "11"⟩, ⟨"dlgs_241_1997", "12"⟩, ⟨"dlgs_313_1997", "4"⟩,
   ⟨"l_413_1991", "78"⟩, ⟨"l_114_1977", "17"⟩,
   ⟨"accertamento", "7"⟩, ⟨"accertamento", "8"⟩, ⟨"accertamento", "9"⟩, ⟨"accertamento", "10"⟩,
   ⟨"accertamento", "12"⟩, ⟨"iva", "28"⟩, ⟨"iva", "37"⟩, ⟨"l_662_1996", "3"⟩]

/-- @fonte dpr_322_1998 9 11
Real c. 10: «I riferimenti alle disposizioni indicate nei commi precedenti,
contenuti in ogni atto normativo, si intendono fatti alle disposizioni del
presente regolamento.» Whether a reference found in another act is to be
read as a reference to this regulation (`accertamento` = DPR 600/1973, `iva`
= DPR 633/1972, as in the corpus).
@parziale the article-level correspondence (e.g. DPR 600 art. 9 → art. 2) is left to the reader -/
def rinvioAlRegolamento (r : Riferimento) : Bool := disposizioniSostituite.contains r

end LeanLeggi.Codice.Dpr322
