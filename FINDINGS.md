# Errori logici nel diritto tributario italiano: findings

Corpus: 16 Italian tax acts as in force (vigenza) on **9 December 2026**, downloaded from Normattiva in Akoma Ntoso format. Every finding below is stated as a Lean theorem in [`LeanLeggi/Findings.lean`](LeanLeggi/Findings.lean), proved by `decide` against the formal model of the text, and quoted verbatim from Normattiva.

## Summary

- **11,975** cross-references extracted (5,934 parsed from text, 4,853 within the same article, 972 to other acts in the corpus, 216 from Normattiva's own link markup).
- **141** references fail to resolve (missing or repealed article/comma). Each was triaged by hand: **80 references, grouped into 19 errors (E01–E19)**, are confirmed; the rest are extraction noise, historical references (e.g. "nel testo previgente"), or depend on comma numbers we had to infer (see *Excluded* below).
- **4 errors are in the new testi unici that apply from 1 January 2027** (E01–E04). These are the most useful: they can still be fixed by a corrective decree before or soon after they take effect.
- Most errors in the old codes (TUIR, DPR 600/602/633, D.Lgs. 546) were silently fixed by the testi unici drafters. E05, E06, E11 and E17 note the TU article that corrects them.

## Corpus

| slug | act | articles | of which repealed | commi |
|---|---|---|---|---|
| statuto_contribuente | L. 212/2000 | 37 | 0 | 126 |
| tuir | DPR 917/1986 | 236 | 13 | 969 |
| iva | DPR 633/1972 | 172 | 19 | 702 |
| accertamento | DPR 600/1973 | 107 | 22 | 398 |
| riscossione | DPR 602/1973 | 135 | 17 | 358 |
| sanzioni_471 | D.Lgs. 471/1997 | 17 | 1 | 121 |
| sanzioni_472 | D.Lgs. 472/1997 | 33 | 0 | 129 |
| contenzioso_546 | D.Lgs. 546/1992 | 94 | 4 | 321 |
| tu_sanzioni | D.Lgs. 173/2024 | 153 | 1 | 428 |
| tu_tributi_minori | D.Lgs. 174/2024 | 108 | 0 | 238 |
| tu_giustizia_trib | D.Lgs. 175/2024 | 141 | 1 | 512 |
| tu_versamenti | D.Lgs. 33/2025 | 244 | 0 | 877 |
| tu_registro | D.Lgs. 123/2025 | 205 | 0 | 571 |
| tu_iva | D.Lgs. 10/2026 | 171 | 1 | 750 |
| tu_imposte_redditi | D.Lgs. 117/2026 | 378 | 0 | 1,858 |
| tu_adempimenti | D.Lgs. 141/2026 | 370 | 0 | 1,353 |

The eight testi unici (riforma fiscale, L. 111/2023) apply from 1 January 2027 and replace the older acts.

## Method

1. **Fetch** (`scripts/fetch_normattiva.py`): Akoma Ntoso XML per act, vigenza 2026-12-09.
2. **Model** (`scripts/akn_extract.py`): articles and commi, with repeal status from Normattiva's `((ARTICOLO/COMMA ABROGATO ...))` markers. The testi unici are published as annex text and are segmented by `Art. N` headings. In DPR 600, 602 and 633 many articles have unnumbered paragraphs; comma numbers there are *inferred* from paragraph breaks and marked `desunti` in the model.
3. **References** (`scripts/extract_refs.py`): a tokenizer over phrases such as "articolo 16, comma 3", "commi 1 e 3", "del presente articolo", "del decreto legislativo ... n. 141". Quotations and editorial notes are excluded.
4. **Formal model** (`scripts/gen_lean.py`): the corpus and every reference become Lean data (`LeanLeggi/Corpus/`). `LeanLeggi.check` decides whether a reference resolves, returning `articoloInesistente`, `articoloAbrogato`, `commaInesistente` or `commaAbrogato`. Comma checks are skipped when the target article's commi are inferred.
5. **Lint** (`lake exe lint`): lists all unresolved references and numbering gaps.
6. **Triage and proof** (`data/findings.json`, `scripts/report.py`): confirmed findings become theorems such as

```lean
theorem e01_a :
    check corpus ⟨⟨"tu_sanzioni", "69-triciester", "1"⟩, "tu_adempimenti", "149", some "2-quinquies", .testualeEsterno⟩
      = some .commaInesistente := by decide
```

A theorem proves that *the model* has the fault. Whether the model matches the law is checked by the verbatim quote under each finding.

## Limits

- Only references to articles of acts in the corpus are checked. References to other laws are not.
- A reference to a repealed provision is not always an error: some acts keep a clause redirecting old references (noted in E10), and some deliberately cite "il testo previgente" (we excluded those).
- Comma numbers in DPR 600, 602 and 633 are inferred, so comma-level findings there were excluded unless the text itself names the comma by its number.
- E02 and E16 are text faults that may come from Normattiva's transcription rather than the Gazzetta Ufficiale; check against the GU before relying on them.

## Excluded after triage (need a check against the GU)

- IVA art. 74, commi 7–8 (rottami), and IVA art. 8 c. 3, 54 c. 4, 30 c. 1, 27 c. 7: depend on inferred comma numbers.
- DPR 600 art. 20: "lettera a), testo unico" (missing "del"); TU imposte sui redditi art. 205: "1 L'opzione" (missing dot). Wording only, no broken reference.

## Findings

### E01. TU sanzioni, art. 69-triciester, cites a comma 2-quinquies that art. 149 of the TU adempimenti does not have

**Applies from 1 January 2027.** Art. 149 of the TU adempimenti e accertamento (D.Lgs. 141/2026) has commi 1, 2, 2-bis, 2-ter, 2-quater and 3. The instalment rule that art. 69-triciester sanctions ("Le somme dovute in esecuzione della risposta dell'Agenzia delle entrate possono essere versate ... in forma rateale") is comma 2-quater. Both texts apply from 1 January 2027.

- **TU sanzioni (D.Lgs. 173/2024), art. 69-triciester, comma 1** cites TU adempimenti e accertamento (D.Lgs. 141/2026), art. 149, comma 2-quinquies: the comma does not exist (commi: 1, 2, 2-bis, 2-ter, 2-quater, 3). Lean: `e01_a`.
  > ((Nei casi di mancato pagamento di una delle rate diverse dalla prima entro il termine di pagamento della rata successiva, delle somme dovute in esecuzione della risposta dell'Agenzia delle entrate, ai sensi degli articoli 146, comma 5, e 149, comma 2-quinquies, del testo unico delle disposizioni legislative in materia di adempimenti e accertamento di cui al decreto legislativo 5 agosto 2026, n. 141, si applica la sanzione di cui all'articolo 38, comma 1, aumentata della meta' e applicata sul residuo importo dovuto a titolo di imposta.))

*Fix:* Replace "149, comma 2-quinquies" with "149, comma 2-quater".

*Origin (Gazzetta Ufficiale):* art. 69-triciester was inserted by D.Lgs. 7 agosto 2026, n. 148, art. 34 (GU n. 185 of 11 August 2026). The same decree's art. 16 added only commi 2-bis, 2-ter and 2-quater to art. 149. The error is in the published original and has not been corrected. A corrective decree (Atto del Governo n. 451, approved 3 December 2026, not yet published) may still change this.

### E02. TU imposte sui redditi, art. 10: commi numbered 1, 2, 4, 5, 6 (no comma 3)

**Applies from 1 January 2027.** In the Normattiva text the sentence that follows comma 2 ("Le somme di cui al comma 1, lettera e), se assoggettate a ritenuta, sono restituite al netto della ritenuta subita e non costituiscono oneri deducibili.") carries no number, and the next comma is numbered 4. Either the "3." label was lost, or two commi were merged. To check against the Gazzetta Ufficiale text.

- TU imposte sui redditi (D.Lgs. 117/2026), art. 10: commi 1, 2, 4, 5, 6. Lean: `e02_gap`.

*Fix:* Number the sentence as comma 3.

### E03. TU versamenti e riscossione, art. 65, comma 5, cites comma 4, repealed in August 2026

**Applies from 1 January 2027.** Comma 4 was repealed by D.Lgs. 5 agosto 2026, n. 141; comma 5 still says "ferma restando l'applicazione delle sanzioni previste dal comma 4".

- **TU versamenti e riscossione (D.Lgs. 33/2025), art. 65, comma 5** cites TU versamenti e riscossione (D.Lgs. 33/2025), art. 65, comma 4: the comma is repealed (COMMA ABROGATO DAL D.LGS. 5 AGOSTO 2026, N. 141). Lean: `e03_a`.
  > Nel caso in cui gli uffici accertino che gli intermediari di cui all'articolo 63, comma 4 non abbiano applicato in tutto o in parte l'imposta sostitutiva sugli interessi, premi e altri frutti, al pagamento della stessa nonche' degli interessi di cui al decreto del Ministro dell'economia e delle finanze adottato ai sensi dell'articolo 1, comma 150, della legge 27 dicembre 2007, n. 244, sono tenuti in solido sia l'intermediario che il contribuente, ferma restando l'applicazione delle sanzioni previste dal comma 4 nei confronti degli intermediari medesimi.

*Fix:* Point to the provision that now holds the intermediaries' sanctions, or drop the clause.

### E04. TU giustizia tributaria, art. 102: "articolo 69-trices" (typo for 69-tricies)

**Applies from 1 January 2027.** The TU sanzioni has arts. 69-tricies, 69-triciessemel, 69-triciesbis, 69-triciester, but no "69-trices". The conciliation reduction is art. 69-tricies.

- **TU giustizia tributaria (D.Lgs. 175/2024), art. 102, comma 1** cites TU sanzioni (D.Lgs. 173/2024), art. 69-trices: the article does not exist. Lean: `e04_a`.
  > ((In caso di perfezionamento della conciliazione, ferma restando la riduzione delle sanzioni prevista dall'articolo 69-trices del testo unico delle sanzioni tributarie amministrative e penali, di cui al decreto legislativo 5 novembre 2024, n. 173, il versamento delle somme dovute ovvero, in caso di rateizzazione, della prima rata, deve essere effettuato entro venti giorni dalla data di sottoscrizione dell'accordo conciliativo di cui all'articolo 99 o di redazione del processo verbale di cui agli articoli 100 e 101.))

*Fix:* Read "69-tricies".

*Origin (Gazzetta Ufficiale):* the typo is in the GU original of D.Lgs. 141/2026, art. 7, c. 1, lett. f), n. 2, which wrote this text into art. 102. It has not been corrected.

### E05. TUIR art. 7, comma 3: "comma 3 dell'articolo 16" points to the rent-deduction article

Art. 16 is "Detrazioni per canoni di locazione" (commi 01 to 1-sexies). The rule meant is art. 17 ("Tassazione separata"), comma 3. The new TU (art. 7, comma 3) reads "salvo il disposto dell'articolo 19, comma 3", art. 19 being its "Tassazione separata": the drafters fixed it.

- **TUIR (DPR 917/1986), art. 7, comma 3** cites TUIR (DPR 917/1986), art. 16, comma 3: the comma does not exist (commi: 01, 1, 1-bis, 1-ter, 1-quater, 1-quinquies, 1-quinquies.1, 1-sexies). Lean: `e05_a`.
  > In caso di morte dell'avente diritto i redditi che secondo le disposizioni relative alla categoria di appartenenza sono imputabili al periodo di imposta in cui sono percepiti, determinati a norma delle disposizioni stesse, sono tassati separatamente a norma degli articoli 17 e 18, salvo il disposto del comma 3 dell'articolo 16, anche se non rientrano tra i redditi indicati nello stesso articolo 16, nei confronti degli eredi e dei legatari che li hanno percepiti.

*Fix:* Already fixed in the new TU; for the TUIR, read art. 17.

### E06. TUIR: four more references to commi that do not exist

Art. 26 has three commi, art. 25 two, art. 67 commi 1 to 1-quater, arts. 40 and 129 one each. The new TU rewrote the first three: art. 32 cites art. 31, art. 36 cites art. 30, comma 5 (serre), art. 168 cites art. 111, comma 12 (leasing).

- **TUIR (DPR 917/1986), art. 30, comma 4** cites TUIR (DPR 917/1986), art. 26, comma 5: the comma does not exist (commi: 1, 2, 3). Lean: `e06_a`.
  > ((Le variazioni del reddito dominicale contemplate dal comma 5 dell'articolo 26 hanno effetto dall'anno successivo a quello di pubblicazione del decreto nella Gazzetta Ufficiale.)) ((115))

- **TUIR (DPR 917/1986), art. 34, comma 4** cites TUIR (DPR 917/1986), art. 25, comma 4-bis: the comma does not exist (commi: 1, 2). Lean: `e06_b`.
  > Per la determinazione del reddito agrario delle superfici adibite alle colture prodotte in serra o alla funghicoltura si applica la disposizione del comma 4- bis dell'articolo 25.

- **TUIR (DPR 917/1986), art. 164, comma 3** cites TUIR (DPR 917/1986), art. 67, comma 7: the comma does not exist (commi: 1, 1-bis, 1-ter, 1-quater). Lean: `e06_c`.
  > Ai fini della applicazione del comma 7 dell'articolo 67, il costo dei beni di cui al comma 1, lettera b), si assume nei limiti rilevanti ai fini della deduzione delle relative quote di ammortamento

- **TUIR (DPR 917/1986), art. 190, comma 2** cites TUIR (DPR 917/1986), art. 40, comma 2: the comma does not exist (commi: 1). Lean: `e06_d`.
  > Per i fabbricati siti nella citta' di Venezia centro e nelle isole della Giudecca, di Murano e di Burano la presente disposizione si applica con riferimento al canone di locazione ridotto di due quinti anziche' di un quarto per i fabbricati strumentali non suscettibili di diversa destinazione senza radicali trasformazioni, la presente disposizione si applica con riferimento al canone di locazione ridotto di un terzo, salvo il disposto del comma 2 dell'articolo 40.

- **TUIR (DPR 917/1986), art. 190, comma 2** cites TUIR (DPR 917/1986), art. 129, comma 2: the comma does not exist (commi: 1). Lean: `e06_e`.
  > Fino al termine medesimo le disposizioni del comma 2 dell'articolo 129 si applicano con riferimento alla rendita catastale aggiornata.

*Fix:* Fixed in the new TU (art. 190 was not carried over).

### E07. TUIR: four references to art. 68, comma 3, repealed by L. 205/2017

Art. 24-bis (flat tax for new residents) sends excluded foreign income to the "regime ordinario di imposizione di cui all'articolo 68, comma 3", a comma repealed by L. 27 dicembre 2017, n. 205.

- **TUIR (DPR 917/1986), art. 24-bis, comma 1** cites TUIR (DPR 917/1986), art. 68, comma 3: the comma is repealed (COMMA ABROGATO DALLA L. 27 DICEMBRE 2017, N. 205). Lean: `e07_a`.
  > L'imposta sostitutiva non si applica ai redditi di cui all'articolo 67, comma 1, lettera c), realizzati nei primi cinque periodi d'imposta di validita' dell'opzione, che rimangono soggetti al regime ordinario di imposizione di cui all'articolo 68, comma 3.

- **TUIR (DPR 917/1986), art. 176, comma 3** cites TUIR (DPR 917/1986), art. 68, comma 3: the comma is repealed (COMMA ABROGATO DALLA L. 27 DICEMBRE 2017, N. 205). Lean: `e07_b`.
  > Non rileva ai fini dell'articolo 10-bis della legge 27 luglio 2000, n. 212, il conferimento dell'azienda secondo i regimi di continuita' dei valori fiscali riconosciuti o di imposizione sostitutiva di cui al presente articolo e la successiva cessione della partecipazione ricevuta per usufruire dell'esenzione di cui all'articolo 87, o di quella di cui agli articoli 58 e 68, comma 3. (123) (133) (235)

- **TUIR (DPR 917/1986), art. 177, comma 1** cites TUIR (DPR 917/1986), art. 68, comma 3: the comma is repealed (COMMA ABROGATO DALLA L. 27 DICEMBRE 2017, N. 205). Lean: `e07_c`.
  > L'eventuale conguaglio in denaro concorre a formare il reddito del percipiente ferma rimanendo, ricorrendone le condizioni, l'esenzione totale di cui all'articolo 87 e quella parziale di cui agli articoli 58 e articolo 68, comma 3. (123) (132) (235)

- **TUIR (DPR 917/1986), art. 179, comma 4** cites TUIR (DPR 917/1986), art. 68, comma 3: the comma is repealed (COMMA ABROGATO DALLA L. 27 DICEMBRE 2017, N. 205). Lean: `e07_d`.
  > Gli eventuali conguagli concorrono a formare il reddito dei soci della societa' incorporata o fusa o dei soci della societa' scissa, fatta salva l'applicazione dell'articolo 47, comma 7, e, ricorrendone le condizioni, degli articoli 58 e 87, e dei percipienti nelle operazioni di scambio di partecipazioni mediante permuta o conferimento, ferma rimanendo, ricorrendone le condizioni, l'esenzione totale di cui all'articolo 87 e quella parziale di cui agli articoli 58 e 68, comma 3. (123)

*Fix:* Rewritten in the new TU (arts. 176 and 246).

### E08. References to the black-list decree of TUIR art. 168-bis, repealed in 2015

TUIR art. 168-bis was repealed by D.Lgs. 14 settembre 2015, n. 147.

- **TUIR (DPR 917/1986), art. 15, comma 1** cites TUIR (DPR 917/1986), art. 168-bis: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 14 SETTEMBRE 2015, N. 147). Lean: `e08_a`.
  > … ' ubicata nel territorio di uno Stato membro dell'Unione europea o in uno degli Stati aderenti all'Accordo sullo spazio economico europeo che sono inclusi nella lista di cui al decreto del Ministro dell'economia e delle finanze emanato ai sensi dell'articolo 168-bis; …

- **TUIR (DPR 917/1986), art. 132, comma 4** cites TUIR (DPR 917/1986), art. 168-bis: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 14 SETTEMBRE 2015, N. 147). Lean: `e08_b`.
  > Con lo stesso interpello di cui al comma 3 il soggetto controllante puo' a sua volta richiedere, oltre a quelle gia' previste, ulteriori semplificazioni per la determinazione del reddito imponibile fra le quali anche l'esclusione delle societa' controllate di dimensioni non rilevanti residenti negli Stati o territori di cui al decreto del Ministro dell'economia e delle finanze emanato ai sensi dell'articolo 168- bis. (133)

- **DPR 600/1973, art. 27, comma 3** cites TUIR (DPR 917/1986), art. 168-bis: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 14 SETTEMBRE 2015, N. 147). Lean: `e08_c`.
  > L'aliquota della ritenuta e` ridotta ((al 20 per cento)) sugli utili corrisposti ai fondi pensione istituiti negli Stati membri dell'Unione europea e negli Stati aderenti all'Accordo sullo spazio economico europeo inclusi nella lista di cui al decreto del Ministro dell'economia e delle finanze emanato ai sensi dell'articolo 168-bis del testo unico delle imposte sui redditi, di cui al decreto del Presidente della Repubblica 22 dicembre 1986, n. 917, e ai sottoconti esteri di prodotti pensionistici individuali paneuropei (PEPP) di cui al regolamento (UE) 2019/1238.

*Fix:* Rewritten in the new TU (art. 14 cites the list of the TU versamenti).

### E09. TUIR art. 100, comma 2, cites art. 154, comma 4, repealed in 2015

Art. 154 was repealed by D.Lgs. 147/2015. The new TU (art. 109, comma 2) cites art. 159, comma 6.

- **TUIR (DPR 917/1986), art. 100, comma 2** cites TUIR (DPR 917/1986), art. 154, comma 4: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 14 SETTEMBRE 2015, N. 147). Lean: `e09_a`.
  > … naturali, terrestri e marittimi, statali e regionali, e di ogni altra zona di tutela speciale paesistico-ambientale come individuata dalla vigente disciplina, statale e regionale, nonche' gestita dalle associazioni e fondazioni private indicate nell'articolo 154, comma 4, lettera a), effettuate per sostenere attivita' di conservazione, valorizzazione, studio, ricerca e sviluppo dirette al conseguimento delle finalita' di interesse generale cui corrispondono tali ambiti protetti. …

*Fix:* Fixed in the new TU.

### E10. References to DPR 600 art. 37-bis (anti-avoidance), repealed in 2015

Art. 37-bis was repealed by D.Lgs. 5 agosto 2015, n. 128, whose art. 1, comma 2, adds: "Le disposizioni che richiamano tale articolo si intendono riferite all'articolo 10-bis della legge 27 luglio 2000, n. 212". The meaning is saved by that clause, the text was never updated. The new TU (art. 118, comma 6) cites art. 10-bis.

- **TUIR (DPR 917/1986), art. 109, comma 3-quater** cites DPR 600/1973, art. 37-bis: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 5 AGOSTO 2015, N. 128). Lean: `e10_a`.
  > Resta ferma l'applicazione dell'articolo 37-bis del decreto del Presidente della Repubblica 29 settembre 1973, n. 600, anche con riferimento ai differenziali negativi di natura finanziaria derivanti da operazioni iniziate nel periodo d'imposta o in quello precedente sulle azioni, quote e strumenti finanziari similari alle azioni di cui al comma 3-bis. (122)

- **D.Lgs. 546/1992, art. 30, comma 2** cites DPR 600/1973, art. 37-bis: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 5 AGOSTO 2015, N. 128). Lean: `e10_b`.
  > Un'altra udienza per ogni mese e per ciascuna sezione e' comunque riservata alla trattazione di controversie nei confronti di societa' con personalita' giuridica, nonche' di controversie inerenti l'applicazione dell'articolo 37 -bis del decreto del Presidente della Repubblica 29 settembre 1973, n. 600.))

*Fix:* Fixed in the new TU.

### E11. References to TUIR arts. 62, 97, 98 and 123, repealed by L. 244/2007

All four articles were repealed by L. 24 dicembre 2007, n. 244. The new TU (arts. 130, 132 and 144) keeps the references to arts. 97 and 123 but adds "nel testo previgente alle modifiche apportate dalla legge 24 dicembre 2007, n. 244": the drafters treated the TUIR wording as stale and fixed it.

- **TUIR (DPR 917/1986), art. 121, comma 1** cites TUIR (DPR 917/1986), art. 123: the article is repealed (ARTICOLO ABROGATO DALLA L. 24 DICEMBRE 2007, N. 244). Lean: `e11_a`.
  > b) fornire alla societa' controllante i dati relativi ai beni ceduti ed acquistati secondo il regime di neutralita' fiscale di cui all'articolo 123, specificando la differenza residua tra valore di libro e valore fiscale riconosciuto;

- **TUIR (DPR 917/1986), art. 124, comma 1** cites TUIR (DPR 917/1986), art. 123: the article is repealed (ARTICOLO ABROGATO DALLA L. 24 DICEMBRE 2007, N. 244). Lean: `e11_b`.
  > b) alla residua differenza tra il valore di libro e quello fiscale riconosciuto dei beni acquisiti dalla stessa societa' o ente controllante o da altra societa' controllata secondo il regime di neutralita' fiscale di cui all'articolo 123.

- **TUIR (DPR 917/1986), art. 124, comma 1** cites TUIR (DPR 917/1986), art. 97, comma 2: the article is repealed (ARTICOLO ABROGATO DALLA L. 24 DICEMBRE 2007, N. 244). Lean: `e11_c`.
  > Se il requisito del controllo, cosi' come definito dall'articolo 117, cessa per qualsiasi motivo prima del compimento del triennio, il reddito della societa' o dell'ente controllante, per il periodo d'imposta in cui viene meno tale requisito, viene aumentato o diminuito per un importo corrispondente: a) agli interessi passivi dedotti o non dedotti nei precedenti esercizi del triennio per effetto di quanto previsto dall'articolo 97, comma 2;

- **TUIR (DPR 917/1986), art. 138, comma 1** cites TUIR (DPR 917/1986), art. 97, comma 2: the article is repealed (ARTICOLO ABROGATO DALLA L. 24 DICEMBRE 2007, N. 244). Lean: `e11_d`.
  > ((Salvo quanto previsto nel comma 2, nel caso in cui il requisito del controllo venga meno relativamente ad una o piu' societa' controllate non residenti prima del compimento del periodo di cui all'articolo 132, comma 1, il reddito complessivo viene aumentato in misura corrispondente agli interessi passivi dedotti per effetto della disposizione di cui all'articolo 97, comma 2, nei due esercizi precedenti rientranti nel periodo di cui allo stesso art. 132, comma 1.))

- **TUIR (DPR 917/1986), art. 134, comma 1** cites TUIR (DPR 917/1986), art. 98: the article is repealed (ARTICOLO ABROGATO DALLA L. 24 DICEMBRE 2007, N. 244). Lean: `e11_e`.
  > f) inapplicabilita' delle norme di cui agli articoli 95, commi 2, 3 e 5, 98, 99, comma 1, secondo periodo, 100, 102, commi 6 e 9, 108, comma 2, secondo periodo e 164;

- **TUIR (DPR 917/1986), art. 43, comma 2** cites TUIR (DPR 917/1986), art. 62, comma 1-bis: the article is repealed (ARTICOLO ABROGATO DALLA L. 24 DICEMBRE 2007, N. 244). Lean: `e11_f`.
  > Si considerano, altresi', strumentali gli immobili di cui all'ultimo periodo del comma 1-bis dell'articolo 62 per il medesimo periodo temporale ivi indicato)). ((115))

- **DPR 600/1973, art. 26-quater, comma 3** cites TUIR (DPR 917/1986), art. 98: the article is repealed (ARTICOLO ABROGATO DALLA L. 24 DICEMBRE 2007, N. 244). Lean: `e11_g`.
  > c) non si considerano interessi: 1) le remunerazioni dei finanziamenti eccedenti di cui all'articolo 98 del testo unico delle imposte sui redditi, di cui al decreto del Presidente della Repubblica 22 dicembre 1986, n. 917, direttamente erogati dal socio o dalle sue parti correlate;

- **DPR 600/1973, art. 27, comma 3-bis** cites TUIR (DPR 917/1986), art. 98: the article is repealed (ARTICOLO ABROGATO DALLA L. 24 DICEMBRE 2007, N. 244). Lean: `e11_h`.
  > I soggetti cui si applica l'articolo 98 del testo unico delle imposte sui redditi, di cui al decreto del Presidente della Repubblica 22 dicembre 1986, n. 917, sono tenuti ad operare, con obbligo di rivalsa, la ritenuta di cui ai commi 3 e 3-ter sulla remunerazione di finanziamenti eccedenti prevista dal citato articolo 98 direttamente erogati dal socio o da una sua parte correlata, non residenti nel territorio dello Stato.

*Fix:* Fixed in the new TU.

### E12. TUIR: references to art. 13, comma 2, and art. 106, comma 5, repealed by L. 147/2013

Both commi were repealed by L. 27 dicembre 2013, n. 147. Art. 13, comma 5, reads "non cumulabile con quelle previste ai commi 1, 2, 3 e 4 del presente articolo".

- **TUIR (DPR 917/1986), art. 13, comma 5** cites TUIR (DPR 917/1986), art. 13, comma 2: the comma is repealed (COMMA ABROGATO DALLA L. 27 DICEMBRE 2013, N. 147). Lean: `e12_a`.
  > Se alla formazione del reddito complessivo concorrono uno o piu' redditi di cui agli articoli 50, comma 1, lettere e), f), g), h) e i), ad esclusione di quelli derivanti dagli assegni periodici indicati nell'articolo 10, comma 1, lettera c), fra gli oneri deducibili, 53, 66 e 67, comma 1, lettere i) e l), spetta una detrazione dall'imposta lorda, non cumulabile con quelle previste ai commi 1, 2, 3 e 4 del presente articolo, pari a: a) 1.265 euro, se il reddito complessivo non supera 5.500 euro;

- **TUIR (DPR 917/1986), art. 13, comma 5-bis** cites TUIR (DPR 917/1986), art. 13, comma 2: the comma is repealed (COMMA ABROGATO DALLA L. 27 DICEMBRE 2013, N. 147). Lean: `e12_b`.
  > Se alla formazione del reddito complessivo concorrono redditi derivanti dagli assegni periodici indicati fra gli oneri deducibili nell'articolo 10, comma 1, lettera c), spetta una detrazione dall'imposta lorda, non cumulabile con quelle previste dai commi 1, 2, 3, 4 e 5, in misura pari a quelle di cui al comma 3, non rapportate ad alcun periodo nell'anno. (133)

- **TUIR (DPR 917/1986), art. 21, comma 4** cites TUIR (DPR 917/1986), art. 13, comma 2: the comma is repealed (COMMA ABROGATO DALLA L. 27 DICEMBRE 2013, N. 147). Lean: `e12_c`.
  > Per gli emolumenti arretrati di cui alla lettera b) del comma 1 dell'articolo 16 l'imposta determinata ai sensi dei precedenti commi e' ridotta di un importo pari a quello delle detrazioni previste nell'articolo 12 e nei commi 1 e 2 dell'articolo 13 se e nella misura in cui non siano state fruite per ciascuno degli anni cui gli arretrati si riferiscono.

- **TUIR (DPR 917/1986), art. 114, comma 2** cites TUIR (DPR 917/1986), art. 106, comma 5: the comma is repealed (COMMA ABROGATO DALLA L. 27 DICEMBRE 2013, N. 147. (161). Lean: `e12_d`.
  > ((Salvo quanto previsto al comma 1, si applicano le disposizioni di cui agli articoli 110, comma 2, terzo periodo, 106 commi 3, 4 e 5, e 112.)) ((123)) (115)

*Fix:* Rewritten in the new TU (arts. 13 and 123).

### E13. Cross-act references to TUIR provisions that no longer exist

TUIR art. 167 (CFC) has commi 1 to 13, with 4-bis to 4-quater, and no comma 8-quater; art. 20 was repealed by D.Lgs. 5 dicembre 2005, n. 252; art. 75 has two commi.

- **D.Lgs. 471/1997, art. 8, comma 3-quater** cites TUIR (DPR 917/1986), art. 167, comma 8-quater: the comma does not exist (commi: 1, 2, 3, 4, 4-bis, 4-ter, 4-quater, 5, 6, 7, 8, 9, 10, 11, 12, 13). Lean: `e13_a`.
  > Quando l'omissione o incompletezza riguarda la segnalazione prevista dall'articolo 167, comma 8-quater, terzo periodo, del testo unico sulle imposte sui redditi, approvato con decreto del Presidente della Repubblica 22 dicembre 1986, n. 917, si applica una sanzione amministrativa pari al dieci per cento del reddito conseguito dal soggetto estero partecipato e imputabile nel periodo d'imposta, anche solo teoricamente, al soggetto residente in proporzione alla partecipazione detenuta, con un minimo di 1.000 euro ed un massimo di 50.000 euro.

- **DPR 602/1973, art. 25, comma 1** cites TUIR (DPR 917/1986), art. 20: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 5 DICEMBRE 2005, N. 252). Lean: `e13_b`.
  > … sta dall'articolo 36-bis del decreto del Presidente della Repubblica 29 settembre 1973, n. 600, nonche' del quarto anno successivo a quello di presentazione della dichiarazione del sostituto d'imposta per le somme che risultano dovute ai sensi degli articoli 19 e 20 del testo unico di cui al decreto del Presidente della Repubblica 22 dicembre 1986, n. 917; …

- **DPR 600/1973, art. 61, comma 3** cites TUIR (DPR 917/1986), art. 75, comma 4: the comma does not exist (commi: 1, 2). Lean: `e13_c`.
  > ((Tuttavia e' ammessa la prova, sulla base di elementi certi e precisi, delle spese e degli oneri di cui all'articolo 75, comma 4, terzo periodo, del testo unico delle imposte sui redditi, approvato con decreto del Presidente della Repubblica 22 dicembre 1986, n. 917, ferma restando la disposizione del comma 6 dello stesso articolo.))

*Fix:* Update the citations.

### E14. DPR 600: references to the filing rules repealed by DPR 322/1998 and DPR 126/2003

Arts. 7, 8 and 12 were repealed by D.P.R. 22 luglio 1998, n. 322, art. 7-bis by D.P.R. 16 aprile 2003, n. 126. The sentence of art. 65 that cites art. 12 is marked "(( ))" in Normattiva, i.e. it was inserted or changed by a later amendment. The commi of DPR 600 are not numbered in the official text: the comma numbers here are counted from its line breaks.

- **DPR 600/1973, art. 1, comma 4** cites DPR 600/1973, art. 8, comma 1: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N. 322). Lean: `e14_a`.
  > Tuttavia detti contribuenti, ai fini della scelta della destinazione dell'8 per mille dell'imposta sul reddito delle persone fisiche prevista dall'articolo 47 della legge 20 maggio 1985, n. 222, e dalle leggi che approvano le intese con le confessioni religiose di cui all'articolo 8, comma 3, della Costituzione, possono presentare apposito modello, approvato con il decreto di cui all'articolo 8, comma 1, ovvero con il certificato di cui all'articolo 7-bis, con le modalita' previste dall'articolo 12 ed entro il termine stabilito per la presentazione della dichiarazione dei redditi;

- **DPR 600/1973, art. 1, comma 4** cites DPR 600/1973, art. 7-bis: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 16 APRILE 2003, N. 126). Lean: `e14_b`.
  > Tuttavia detti contribuenti, ai fini della scelta della destinazione dell'8 per mille dell'imposta sul reddito delle persone fisiche prevista dall'articolo 47 della legge 20 maggio 1985, n. 222, e dalle leggi che approvano le intese con le confessioni religiose di cui all'articolo 8, comma 3, della Costituzione, possono presentare apposito modello, approvato con il decreto di cui all'articolo 8, comma 1, ovvero con il certificato di cui all'articolo 7-bis, con le modalita' previste dall'articolo 12 ed entro il termine stabilito per la presentazione della dichiarazione dei redditi;

- **DPR 600/1973, art. 1, comma 4** cites DPR 600/1973, art. 12: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N.322 ). Lean: `e14_c`.
  > Tuttavia detti contribuenti, ai fini della scelta della destinazione dell'8 per mille dell'imposta sul reddito delle persone fisiche prevista dall'articolo 47 della legge 20 maggio 1985, n. 222, e dalle leggi che approvano le intese con le confessioni religiose di cui all'articolo 8, comma 3, della Costituzione, possono presentare apposito modello, approvato con il decreto di cui all'articolo 8, comma 1, ovvero con il certificato di cui all'articolo 7-bis, con le modalita' previste dall'articolo 12 ed entro il termine stabilito per la presentazione della dichiarazione dei redditi;

- **DPR 600/1973, art. 2, comma 1** cites DPR 600/1973, art. 8, comma 1: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N. 322). Lean: `e14_d`.
  > La dichiarazione delle persone fisiche, oltre quanto stabilito nel secondo comma dell'articolo 1, deve indicare i dati e gli elementi necessari per l'individuazione del contribuente, per la determinazione dei redditi e delle imposte dovute, nonche' per l'effettuazione dei controlli e gli altri elementi, esclusi quelli che l'Amministrazione finanziaria e' in grado di acquisire direttamente, richiesti nel modello di dichiarazione di cui all'articolo 8, primo comma, primo periodo.

- **DPR 600/1973, art. 3, comma 3** cites DPR 600/1973, art. 8: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N. 322). Lean: `e14_e`.
  > I contribuenti devono conservare, per il periodo previsto dall'articolo 43, le certificazioni dei sostituti di imposta, nonche' i documenti probatori dei crediti di imposta, dei versamenti eseguiti con riferimento alla dichiarazione dei redditi e degli oneri deducibili o detraibili ed ogni altro documento previsto dal decreto di cui all'articolo 8.

- **DPR 600/1973, art. 4, comma 1** cites DPR 600/1973, art. 8, comma 1: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N. 322). Lean: `e14_f`.
  > La dichiarazione dei soggetti all'imposta sul reddito delle persone giuridiche, oltre quanto stabilito nel secondo comma dell'articolo 1, deve indicare i dati e gli elementi necessari per l'individuazione del contribuente e di almeno un rappresentante, per la determinazione dei redditi e delle imposte dovute, nonche' per l'effettuazione dei controlli e gli altri elementi, esclusi quelli che l'Amministrazione finanziaria e' in grado di acquisire direttamente, richiesti nel modello di dichiarazione di cui all'articolo 8, primo comma, primo periodo.

- **DPR 600/1973, art. 5, comma 4** cites DPR 600/1973, art. 8: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N. 322). Lean: `e14_g`.
  > Le certificazioni dei sostituti d'imposta e i documenti probatori dei versamenti eseguiti con riferimento alle dichiarazioni dei redditi e degli oneri di cui agli articoli 110, 110-bis, 113 e 114 del testo unico delle imposte sui redditi, approvato con decreto del Presidente della Repubblica 22 dicembre 1986, n. 917, nonche' ogni altro documento previsto dal decreto di cui all'articolo 8 devono essere conservati per il periodo previsto dall'articolo 43.

- **DPR 600/1973, art. 6, comma 5** cites DPR 600/1973, art. 8: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N. 322). Lean: `e14_h`.
  > I soggetti di cui al comma 1 devono conservare, per il periodo previsto dall'articolo 43, le certificazioni dei sostituti di imposta, i documenti probatori dei crediti di imposta, dei versamenti eseguiti con riferimento alla dichiarazione dei redditi e degli oneri deducibili o detraibili, nonche' ogni altro documento previsto dal decreto di cui all'articolo 8.

- **DPR 600/1973, art. 12-bis, comma 1** cites DPR 600/1973, art. 12, comma 11: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N.322 ). Lean: `e14_i`.
  > Con il decreto di cui al comma 11 dell'articolo 12 sono individuate, altresi', le modalita' per inserire nei modelli di dichiarazione l'informativa all'interessato e l'espressione del consenso relativo ai trattamenti, da parte dei soggetti di cui al precedente periodo, dei dati personali di cui all'articolo 22, comma 1, della legge 31 dicembre 1996, n. 675, connessi alle dichiarazioni.

- **DPR 600/1973, art. 39, comma 1** cites DPR 600/1973, art. 7: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N. 322). Lean: `e14_j`.
  > c) se l'incompletezza, la falsita' o l'inesattezza degli elementi indicati nella dichiarazione e nei relativi allegati risulta in modo certo e diretto dai verbali e dai questionari di cui ai numeri 2) e 4) del primo comma dell'articolo 32, dagli atti, documenti e registri esibiti o trasmessi ai sensi del numero 3) dello stesso comma, dalle dichiarazioni di altri soggetti previste negli articoli 6 e 7, dai verbali relativi ad ispezioni eseguite nei confronti di altri contribuenti o da altri atti e documenti in possesso dell'ufficio;

- **DPR 600/1973, art. 65, comma 3** cites DPR 600/1973, art. 12, comma 2: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N.322 ). Lean: `e14_k`.
  > ((I soggetti incaricati dagli eredi, ai sensi del comma 2 dell'articolo 12, devono trasmettere in via telematica la dichiarazione entro il mese di gennaio dell'anno successivo a quello in cui e' scaduto il termine prorogato.))

*Fix:* Point to DPR 322/1998 (or to the TU adempimenti from 2027).

### E15. DPR 600: other references to repealed articles

Art. 17 was repealed in 1978, art. 34 in 1991, art. 45 in 2010, arts. 46 and 54 by D.Lgs. 471/1997, art. 9 by DPR 322/1998. DPR 602 art. 12 has commi 1 to 4 and 4-bis, so there is no "sesto comma". Arts. 71 and 73 are transitional rules of 1973-75.

- **DPR 600/1973, art. 14, comma 3** cites DPR 600/1973, art. 17: the article is repealed (ARTICOLO ABROGATO DAL D.L. 23 DICEMBRE 1977, N. 936, CONVERTITO CON MODIFICAZIONI DALLA L. 23 FEBBRAIO 1978, N. 38). Lean: `e15_a`.
  > I soggetti stessi devono inoltre tenere, in quanto ne ricorrano i presupposti, il registro dei beni ammortizzabili e il registro riepilogativo di magazzino di cui ai successivi articoli 16 e 17 e i libri sociali obbligatori di cui ai numeri 1 e seguenti dell'art. 2421 del codice civile.

- **DPR 600/1973, art. 20, comma 1** cites DPR 600/1973, art. 17: the article is repealed (ARTICOLO ABROGATO DAL D.L. 23 DICEMBRE 1977, N. 936, CONVERTITO CON MODIFICAZIONI DALLA L. 23 FEBBRAIO 1978, N. 38). Lean: `e15_b`.
  > Le disposizioni degli articoli 14, 15, 16, 17 e 18 si applicano, relativamente alle attivita' commerciali eventualmente esercitate, anche agli enti soggetti all'imposta sul reddito delle persone giuridiche che non hanno per oggetto esclusivo o principale l'esercizio di attivita' commerciali.

- **DPR 600/1973, art. 32, comma 3** cites DPR 600/1973, art. 34: the article is repealed (ARTICOLO ABROGATO DALLA L. 30 DICEMBRE 1991, N.413). Lean: `e15_c`.
  > (87) (130) 3) invitare i contribuenti, indicandone il motivo, a esibire o trasmettere atti e documenti rilevanti ai fini dell'accertamento nei loro confronti, compresi i documenti di cui al successivo art. 34.

- **DPR 600/1973, art. 68, comma 1** cites DPR 600/1973, art. 45: the article is repealed (ARTICOLO ABROGATO DAL D.L. 31 MAGGIO 2010, N. 78, CONVERTITO, CON MODIFICAZIONI, DALLA L. 30 LUGLIO 2010, N. 122). Lean: `e15_d`.
  > … previsti dalla legge, a persone estranee alle rispettive amministrazioni, diverse dal contribuente o da chi lo rappresenta, dal personale dell'amministrazione finanziaria e dalla guardia di finanza nonche' dai componenti delle commissioni di cui all'articolo 45, dai membri dei consigli comunali e dei consigli tributari, dai membri dei comitati che esercitano il controllo di legittimita' sugli atti dei comuni e dal personale dei comuni che partecipano all'accertamento. …

- **DPR 600/1973, art. 71, comma 3** cites DPR 600/1973, art. 46: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 18 DICEMBRE 1997, N.471). Lean: `e15_e`.
  > Le disposizioni degli articoli 46 e 56 si applicano anche per le dichiarazioni prescritte dal quarto comma dell'art. 27 del decreto indicato nel primo comma.

- **DPR 600/1973, art. 71, comma 6** cites DPR 600/1973, art. 9, comma 4: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N. 322). Lean: `e15_f`.
  > I sostituti d'imposta devono presentare la dichiarazione di cui al quarto comma dell'art. 9, relativamente ai pagamenti fatti e agli utili distribuiti nell'anno 1974, entro il 15 aprile 1975)).

- **DPR 600/1973, art. 73, comma 3** cites DPR 600/1973, art. 54, comma 3: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 18 DICEMBRE 1997, N.471). Lean: `e15_g`.
  > In caso di ritardo nelle comunicazioni previste dagli articoli 7, 8, 9 e 11 della legge 29 dicembre 1962, n. 1745, si applica il terzo comma dell'art. 54 del presente decreto.

- **DPR 600/1973, art. 68, comma 2** cites DPR 602/1973, art. 12, comma 6: the comma does not exist (commi: 1, 2, 3, 4, 4-bis). Lean: `e15_h`.
  > Qualora l'Amministrazione finanziaria si avvalga, delle facolta' previste nel successivo art. 69, quarto comma, nell'art. 12 della legge 13 giugno 1952, n. 693 e nell'art. 12, sesto comma, del decreto del Presidente della Repubblica 29 settembre 1973, n. 602, non sono considerate violazioni del segreto di ufficio la trasmissione al consorzio obbligatorio tra gli esattori delle imposte dirette in carica delle dichiarazioni presentate dai contribuenti e la comunicazione di dati e notizie necessari per l'esecuzione dei compiti affidati al consorzio.

*Fix:* Update or repeal.

### E16. DPR 600 art. 27-ter: "articolo 4428/11/031 del testo unico"

The consolidated text reads "strumenti finanziari similari alle azioni di cui all'articolo 4428/11/031 del testo unico delle imposte sui redditi". No article of any act has that number; the meaning is TUIR art. 44, comma 2, lettera a). This may be a corruption in Normattiva's consolidated text rather than in the law: to check against the Gazzetta Ufficiale.

- **DPR 600/1973, art. 27-ter, comma 1** cites DPR 600/1973, art. 4428: the article does not exist. Lean: `e16_a`.
  > Sugli utili derivanti dalle azioni e dagli strumenti finanziari similari alle azioni di cui all'articolo 4428/11/031 del testo unico delle imposte sui redditi, di cui al decreto del Presidente della Repubblica 22 dicembre 1986, n. 917, immessi nel sistema di deposito accentrato gestito dalla Monte Titoli S.p.A. ai sensi della legge 19 giugno 1986, n. 289, e' applicata, in luogo della ritenuta di cui ai ((commi 1, 3 e 3-ter)) dell'articolo 27, un'imposta sostitutiva delle imposte sui redditi con le stesse aliquote ed alle medesime condizioni previste dal predetto articolo.

*Fix:* Read "articolo 44, comma 2, lettera a)".

### E17. D.Lgs. 546/1992 art. 6, comma 2: abstention of tax judges tied to art. 13, comma 3, repealed in 2002

Art. 13 was repealed by D.P.R. 30 maggio 2002, n. 115. The TU giustizia tributaria (art. 51, comma 2) cites "articolo 139, comma 2, del decreto del Presidente della Repubblica 30 maggio 2002, n. 115".

- **D.Lgs. 546/1992, art. 6, comma 2** cites D.Lgs. 546/1992, art. 13, comma 3: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 30 MAGGIO 2002, N. 115). Lean: `e17_a`.
  > Il giudice tributario ha l'obbligo di astenersi e puo' essere ricusato anche nel caso di cui all'art. 13, comma 3, e in ogni caso in cui abbia o abbia avuto rapporti di lavoro autonomo ovvero di collaborazione con una delle parti.

*Fix:* Fixed in the TU.

### E18. DPR 633 (IVA): references to articles repealed between 1982 and 1999

Art. 28 (annual return) was repealed by DPR 322/1998, art. 33 (quarterly payments) by DPR 542/1999, arts. 31 and 51-bis by L. 413/1991, arts. 43, 44 and 46 by D.Lgs. 471/1997, art. 50 in 1982. Art. 30, comma 2, the VAT refund rule, still computes the credit from "l'ammontare detraibile di cui al n. 3) dell'articolo 28". The commi of DPR 633 are not numbered in the official text: the comma numbers here are counted from its line breaks.

- **DPR 633/1972 (IVA), art. 30, comma 2** cites DPR 633/1972 (IVA), art. 28: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N.322). Lean: `e18_a`.
  > Se dalla dichiarazione annuale risulta che l'ammontare detraibile di cui al n. 3) dell'articolo 28, aumentato delle somme versate mensilmente, e' superiore a quello dell'imposta relativa alle operazioni imponibili di cui al n. 1) dello stesso articolo, il contribuente ha diritto di computare l'importo dell'eccedenza in detrazione nell'anno successivo, ovvero di chiedere il rimborso nelle ipotesi di cui ai commi successivi e comunque in caso di cessazione di attivita'.

- **DPR 633/1972 (IVA), art. 36, comma 6** cites DPR 633/1972 (IVA), art. 28, comma 1: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N.322). Lean: `e18_b`.
  > La dichiarazione annuale deve essere presentata su un unico modello per tutte le attivita' secondo le modalita' stabilite nel decreto di cui al primo comma dell'art. 28 e i versamenti di cui agli articoli 27, 30 e 33 devono essere eseguiti per l'ammontare complessivo dovuto, al netto delle eccedenze detraibili. (20) (21) (23) (27)

- **DPR 633/1972 (IVA), art. 36, comma 6** cites DPR 633/1972 (IVA), art. 33: the article is repealed (ARTICOLO SOPPRESSO DAL D.P.R. 14 OTTOBRE 1999, N. 542). Lean: `e18_c`.
  > La dichiarazione annuale deve essere presentata su un unico modello per tutte le attivita' secondo le modalita' stabilite nel decreto di cui al primo comma dell'art. 28 e i versamenti di cui agli articoli 27, 30 e 33 devono essere eseguiti per l'ammontare complessivo dovuto, al netto delle eccedenze detraibili. (20) (21) (23) (27)

- **DPR 633/1972 (IVA), art. 38, comma 1** cites DPR 633/1972 (IVA), art. 33: the article is repealed (ARTICOLO SOPPRESSO DAL D.P.R. 14 OTTOBRE 1999, N. 542). Lean: `e18_d`.
  > I versamenti previsti dagli articoli 27, 30 e 33 devono essere eseguiti al competente ufficio dell'imposta sul valore aggiunto mediante delega del contribuente ad una delle aziende di credito di cui all'articolo 54 del regolamento per l'amministrazione del patrimonio e per la contabilita' generale dello Stato, approvato con regio decreto 23 maggio 1924, n. 827, ovvero ad una delle casse rurali e artigiane di cui al regio decreto 26 agosto 1937, n. 1706, modificato con la legge 4 agosto 1955, n. 707, avente un patrimonio non inferiore a lire cento milioni.

- **DPR 633/1972 (IVA), art. 54, comma 2** cites DPR 633/1972 (IVA), art. 33: the article is repealed (ARTICOLO SOPPRESSO DAL D.P.R. 14 OTTOBRE 1999, N. 542). Lean: `e18_e`.
  > L'infedelta' della dichiarazione, qualora non emerga o direttamente dal contenuto di essa o dal confronto con gli elementi di calcolo delle liquidazioni di cui agli articoli 27 e 33 e con le precedenti dichiarazioni annuali, deve essere accertata mediante il confronto tra gli elementi indicati nella dichiarazione e quelli annotati nei registri di cui agli articoli 23, 24 e 25 e mediante il controllo della completezza, esattezza …

- **DPR 633/1972 (IVA), art. 54, comma 2** cites DPR 633/1972 (IVA), art. 51-bis: the article is repealed (ARTICOLO ABROGATO DALLA L. 30 DICEMBRE 1991, N. 413). Lean: `e18_f`.
  > … 24 e 25 e mediante il controllo della completezza, esattezza e veridicita' delle registrazioni sulla scorta delle fatture ed altri documenti, delle risultanze di altre scritture contabili e degli altri dati e notizie raccolti nei modi previsti negli articoli 51 e 51-bis . …

- **DPR 633/1972 (IVA), art. 54-bis, comma 2** cites DPR 633/1972 (IVA), art. 33, comma 1: the article is repealed (ARTICOLO SOPPRESSO DAL D.P.R. 14 OTTOBRE 1999, N. 542). Lean: `e18_g`.
  > c) controllare la rispondenza con la dichiarazione e la tempestivita' dei versamenti dell'imposta risultante dalla dichiarazione annuale a titolo di acconto e di conguaglio nonche' dalle liquidazioni periodiche di cui agli articoli 27, 33, comma 1, lettera a), e 74, quarto comma.

- **DPR 633/1972 (IVA), art. 55, comma 1** cites DPR 633/1972 (IVA), art. 33: the article is repealed (ARTICOLO SOPPRESSO DAL D.P.R. 14 OTTOBRE 1999, N. 542). Lean: `e18_h`.
  > In tal caso l'ammontare imponibile complessivo e l'aliquota applicabile sono determinati induttivamente sulla base dei dati e delle notizie comunque raccolte o venuti a conoscenza dell'ufficio e sono computati in detrazione soltanto i versamenti eventualmente eseguiti dal contribuente e le imposte detraibili ai sensi dell'art. 19 risultanti dalle liquidazioni prescritte dagli articoli 27 e 33.

- **DPR 633/1972 (IVA), art. 55, comma 2** cites DPR 633/1972 (IVA), art. 28: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N.322). Lean: `e18_i`.
  > Le disposizioni del precedente comma si applicano anche se la dichiarazione ((...)) reca le indicazioni di cui ai numeri 1) e 3) dell'art. 28 senza le distinzioni e specificazioni ivi richieste, sempreche' le indicazioni stesse non siano state regolarizzate entro il mese successivo a quello di presentazione della dichiarazione.

- **DPR 633/1972 (IVA), art. 55, comma 3** cites DPR 633/1972 (IVA), art. 33: the article is repealed (ARTICOLO SOPPRESSO DAL D.P.R. 14 OTTOBRE 1999, N. 542). Lean: `e18_j`.
  > Se vi e' pericolo per la riscossione dell'imposta l'ufficio puo' procedere all'accertamento induttivo, per la frazione di anno solare gia' decorsa, senza attendere la scadenza del termine stabilito per la dichiarazione annuale e con riferimento alle liquidazioni prescritte dagli articoli 27 e 33. (20)

- **DPR 633/1972 (IVA), art. 60, comma 6** cites DPR 633/1972 (IVA), art. 44: the article is repealed (ARTICOLO ABROGATO DAL D. LGS. 18 DICEMBRE 1997, N. 471). Lean: `e18_k`.
  > L'imposta non versata, risultante dalla dichiarazione annuale, e' iscritta direttamente nei ruoli a titolo definitivo unitamente ai relativi interessi e alla sopratassa di cui all'articolo 44.

- **DPR 633/1972 (IVA), art. 64, comma 1** cites DPR 633/1972 (IVA), art. 46, comma 5: the article is repealed (ARTICOLO ABROGATO DAL D. LGS. 18 DICEMBRE 1997, N. 471). Lean: `e18_l`.
  > ((Gli uffici doganali eseguono i controlli necessari per l'accertamento delle violazioni di cui al quinto comma dell'art. 46 e ne riferiscono ai competenti uffici dell'imposta sul valore aggiunto.

- **DPR 633/1972 (IVA), art. 70, comma 2** cites DPR 633/1972 (IVA), art. 46, comma 3: the article is repealed (ARTICOLO ABROGATO DAL D. LGS. 18 DICEMBRE 1997, N. 471). Lean: `e18_m`.
  > Per le importazioni effettuate senza pagamento di imposta, di cui alla lettera c) dell'art. 8, all'importatore che attesti falsamente di trovarsi nelle condizioni richieste per fruire del trattamento ivi previsto o ne benefici oltre i limiti consentiti si applica la pena pecuniaria di cui al terzo comma dell'art. 46, salvo che il fatto costituisca reato a norma della legge doganale. (36)

- **DPR 633/1972 (IVA), art. 74, comma 4** cites DPR 633/1972 (IVA), art. 33: the article is repealed (ARTICOLO SOPPRESSO DAL D.P.R. 14 OTTOBRE 1999, N. 542). Lean: `e18_n`.
  > Non si applicano le disposizioni di cui all'articolo 33 per le liquidazioni ed i versamenti trimestrali effettuati dagli esercenti impianti di distribuzione di carburante per uso di autotrazione e dagli autotrasportatori iscritti nell'albo sopra indicato, nonche' per le liquidazioni ed i versamenti trimestrali disposti con decreti del Ministro delle finanze, emanati a norma dell'articolo 73, primo comma, lettera e), e del primo periodo del presente comma.

- **DPR 633/1972 (IVA), art. 74-bis, comma 2** cites DPR 633/1972 (IVA), art. 33: the article is repealed (ARTICOLO SOPPRESSO DAL D.P.R. 14 OTTOBRE 1999, N. 542). Lean: `e18_o`.
  > Le fatture devono essere emesse entro trenta giorni dal momento di effettuazione delle operazioni e le liquidazioni periodiche di cui agli articoli 27 e 33 devono essere eseguite solo se nel mese o trimestre siano state registrate operazioni imponibili. (20)

- **DPR 633/1972 (IVA), art. 77, comma 1** cites DPR 633/1972 (IVA), art. 28: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N.322). Lean: `e18_p`.
  > In questo caso l'imposta generale sull'entrata e' ammessa in detrazione, a norma degli articoli 19, 27 e 28, per la determinazione dell'imposta sul valore aggiunto dovuta dal cessionario o dal committente.

- **DPR 633/1972 (IVA), art. 81, comma 1** cites DPR 633/1972 (IVA), art. 43, comma 5: the article is repealed (ARTICOLO ABROGATO DAL D. LGS. 18 DICEMBRE 1997, N. 471). Lean: `e18_q`.
  > I contribuenti che hanno intrapreso l'esercizio della impresa, arte o professione o hanno istituito una stabile organizzazione nel territorio dello Stato anteriormente alla data di entrata in vigore del presente decreto devono indicare gli elementi di cui al secondo comma dell'art. 35 in allegato alla prima dichiarazione da presentare a norma degli articoli 27 e seguenti, sotto pena delle sanzioni stabilite nel quinto comma dello art. 43.

- **DPR 633/1972 (IVA), art. 81, comma 2** cites DPR 633/1972 (IVA), art. 31: the article is repealed (ARTICOLO ABROGATO DALLA L. 30 DICEMBRE 1991, N.413). Lean: `e18_r`.
  > Ai fini dell'applicazione, nell'anno 1973, degli articoli 31, 32 terzo comma, 33 secondo comma e 34 quarto comma il volume d'affari dell'anno 1972 e' costituito: a) per le attivita' gia' soggette all'imposta generale sull'entrata nei modi e termini normali, compresi i trasporti di cose, dall'ammontare risultante dalle fatture emesse;

- **DPR 633/1972 (IVA), art. 81, comma 2** cites DPR 633/1972 (IVA), art. 33, comma 2: the article is repealed (ARTICOLO SOPPRESSO DAL D.P.R. 14 OTTOBRE 1999, N. 542). Lean: `e18_s`.
  > Ai fini dell'applicazione, nell'anno 1973, degli articoli 31, 32 terzo comma, 33 secondo comma e 34 quarto comma il volume d'affari dell'anno 1972 e' costituito: a) per le attivita' gia' soggette all'imposta generale sull'entrata nei modi e termini normali, compresi i trasporti di cose, dall'ammontare risultante dalle fatture emesse;

- **DPR 633/1972 (IVA), art. 86, comma 1** cites DPR 633/1972 (IVA), art. 50, comma 4: the article is repealed (ARTICOLO ABROGATO DAL D.L. 10 LUGLIO 1982, N.429, CONVERTITO CON MODIFICAZIONI DALLA L. 7 AGOSTO 1982, N.516). Lean: `e18_t`.
  > Il contribuente che detrae dall'imposta somme superiori di oltre un decimo a quelle spettanti secondo gli articoli 82 e 83 e' punito con la pena pecuniaria da una a due volte la somma indebitamente detratta, salva la applicazione della sanzione prevista nel quarto comma dell'art. 50 se l'indebita detrazione sia dipesa dalla indicazione di dati non corrispondenti al vero negli elenchi, nei prospetti o negli inventari e salva l'applicazione delle sanzioni previste negli altri commi dello stesso articolo se ne ricorrano i presupposti.

- **DPR 633/1972 (IVA), art. 88, comma 1** cites DPR 633/1972 (IVA), art. 28: the article is repealed (ARTICOLO ABROGATO DAL D.P.R. 22 LUGLIO 1998, N.322). Lean: `e18_u`.
  > I contribuenti che si avvalgono dell'autorizzazione devono tenere ugualmente i registri previsti dagli articoli 23, 24 e 25 ed eseguire su di essi entro l'ultimo giorno di ogni mese, relativamente alle operazioni registrate durante il mese stesso, le annotazioni di cui al settimo comma dello art. 27, ai numeri 1), 2) e 3) dell'art. 28 e al n. 3) dello art. 31.

- **DPR 633/1972 (IVA), art. 88, comma 1** cites DPR 633/1972 (IVA), art. 31: the article is repealed (ARTICOLO ABROGATO DALLA L. 30 DICEMBRE 1991, N.413). Lean: `e18_v`.
  > I contribuenti che si avvalgono dell'autorizzazione devono tenere ugualmente i registri previsti dagli articoli 23, 24 e 25 ed eseguire su di essi entro l'ultimo giorno di ogni mese, relativamente alle operazioni registrate durante il mese stesso, le annotazioni di cui al settimo comma dello art. 27, ai numeri 1), 2) e 3) dell'art. 28 e al n. 3) dello art. 31.

*Fix:* Replaced by the TU IVA from 2027 (e.g. art. 114 for art. 30).

### E19. DPR 602: references to repealed articles

Art. 93 was repealed by D.Lgs. 471/1997, arts. 18 and 23 by D.Lgs. 26 febbraio 1999, n. 46.

- **DPR 602/1973, art. 5-bis, comma 4** cites DPR 602/1973, art. 93: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 18 DICEMBRE 1997, N. 471). Lean: `e19_a`.
  > ((Nelle ipotesi di cui ai commi precedenti si applica la sanzione di cui all'art. 93)).

- **DPR 602/1973, art. 100, comma 5** cites DPR 602/1973, art. 18: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 26 FEBBRAIO 1999, N. 46). Lean: `e19_b`.
  > La riscossione dei tributi di cui al secondo comma iscritti nei ruoli principali e suppletivi e' ripartita in ((due rate consecutive)) con le scadenze indicate nell'art. 18.

- **DPR 602/1973, art. 103, comma 1** cites DPR 602/1973, art. 23: the article is repealed (ARTICOLO ABROGATO DAL D.LGS. 26 FEBBRAIO 1999, N. 46). Lean: `e19_c`.
  > Le disposizioni di cui agli articoli 11 e 23 del presente decreto, concernenti rispettivamente la specie dei ruoli e l'esecutorieta' dei medesimi, si applicano anche ai ruoli formati dagli enti locali per la riscossione dei tributi di propria pertinenza nonche' ai ruoli di altri enti autorizzati per legge alla riscossione delle proprie entrate con tale procedura ((ferma restando l'autonomia degli enti impositori che affidano per legge la riscossione delle proprie entrate agli esattori circa la ripartizione in rate dei carichi in riscossione)).

*Fix:* Update or repeal.
